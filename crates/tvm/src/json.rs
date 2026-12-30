//! Just enough JSON for the two servers.

use std::fmt;

#[derive(Clone, Debug, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    Int(i64),
    Float(f64),
    Str(String),
    List(Vec<Json>),
    Map(Vec<(String, Json)>),
}

/// `map! { "key": value, .. }`; values are anything that turns into `Json`.
#[macro_export]
macro_rules! map {
    ($($key:literal : $value:expr),* $(,)?) => {
        $crate::json::Json::Map(vec![$(($key.to_string(), $crate::json::Json::from($value))),*])
    };
}

macro_rules! from {
    ($($t:ty: $x:ident => $e:expr),* $(,)?) => {
        $(impl From<$t> for Json { fn from($x: $t) -> Json { $e } })*
    };
}
from! {
    bool: x => Json::Bool(x), i64: x => Json::Int(x), i32: x => Json::Int(x as i64), u32: x => Json::Int(x as i64),
    usize: x => Json::Int(x as i64), &str: x => Json::Str(x.into()), String: x => Json::Str(x),
}
impl<T: Into<Json>> From<Vec<T>> for Json {
    fn from(x: Vec<T>) -> Json {
        Json::List(x.into_iter().map(Into::into).collect())
    }
}
impl<T: Into<Json>> From<Option<T>> for Json {
    fn from(x: Option<T>) -> Json {
        x.map_or(Json::Null, Into::into)
    }
}

const NOTHING: Json = Json::Null;

/// A missing key is `Null`, so a path can be followed without checks.
impl std::ops::Index<&str> for Json {
    type Output = Json;
    fn index(&self, key: &str) -> &Json {
        self.get(key).unwrap_or(&NOTHING)
    }
}
impl std::ops::Index<usize> for Json {
    type Output = Json;
    fn index(&self, i: usize) -> &Json {
        self.list().get(i).unwrap_or(&NOTHING)
    }
}

#[allow(dead_code)] // each server and test uses its part
impl Json {
    pub fn get(&self, key: &str) -> Option<&Json> {
        match self {
            Json::Map(m) => m.iter().find(|(k, _)| k == key).map(|(_, v)| v),
            _ => None,
        }
    }
    pub fn str(&self) -> Option<&str> {
        match self {
            Json::Str(s) => Some(s),
            _ => None,
        }
    }
    pub fn int(&self) -> Option<i64> {
        match self {
            Json::Int(n) => Some(*n),
            // 3.0 is the same number as 3.
            Json::Float(x) if x.fract() == 0.0 && x.abs() < 9e15 => Some(*x as i64),
            _ => None,
        }
    }
    pub fn list(&self) -> &[Json] {
        match self {
            Json::List(l) => l,
            _ => &[],
        }
    }
    pub fn is_null(&self) -> bool {
        *self == Json::Null
    }

    pub fn parse(text: &str) -> Result<Json, String> {
        let mut p = Parser { text, at: 0 };
        let v = p.value(0)?;
        p.space();
        if p.at < text.len() { Err(p.error("the end")) } else { Ok(v) }
    }
}

impl fmt::Display for Json {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        fn quoted(f: &mut fmt::Formatter, s: &str) -> fmt::Result {
            f.write_str("\"")?;
            for c in s.chars() {
                match c {
                    '"' => f.write_str("\\\"")?,
                    '\\' => f.write_str("\\\\")?,
                    '\n' => f.write_str("\\n")?,
                    c if c < ' ' => write!(f, "\\u{:04x}", c as u32)?,
                    c => write!(f, "{c}")?,
                }
            }
            f.write_str("\"")
        }
        match self {
            Json::Null => f.write_str("null"),
            Json::Bool(b) => write!(f, "{b}"),
            Json::Int(n) => write!(f, "{n}"),
            Json::Float(x) if x.is_finite() => write!(f, "{x}"),
            Json::Float(_) => f.write_str("null"),
            Json::Str(s) => quoted(f, s),
            Json::List(l) => {
                for (i, x) in l.iter().enumerate() {
                    write!(f, "{}{x}", if i == 0 { "[" } else { "," })?;
                }
                f.write_str(if l.is_empty() { "[]" } else { "]" })
            }
            Json::Map(m) => {
                f.write_str("{")?;
                for (i, (k, v)) in m.iter().enumerate() {
                    f.write_str(if i == 0 { "" } else { "," })?;
                    quoted(f, k)?;
                    write!(f, ":{v}")?;
                }
                f.write_str("}")
            }
        }
    }
}

struct Parser<'a> {
    text: &'a str,
    at: usize,
}

/// Messages come from other programs, so nesting must not exhaust the stack.
const MAX_DEPTH: u32 = 200;

impl Parser<'_> {
    fn error(&self, wanted: &str) -> String {
        format!("bad JSON at byte {}: expected {wanted}", self.at)
    }
    fn peek(&self) -> u8 {
        self.text.as_bytes().get(self.at).copied().unwrap_or(0)
    }
    fn space(&mut self) {
        while matches!(self.peek(), b' ' | b'\n' | b'\r' | b'\t') {
            self.at += 1;
        }
    }
    fn eat(&mut self, c: u8) -> bool {
        self.space();
        let hit = self.peek() == c;
        self.at += hit as usize;
        hit
    }
    fn value(&mut self, depth: u32) -> Result<Json, String> {
        if depth > MAX_DEPTH {
            return Err(self.error("less nesting"));
        }
        self.space();
        match self.peek() {
            b'"' => self.string().map(Json::Str),
            b'[' => {
                self.at += 1;
                let mut out = Vec::new();
                if self.eat(b']') {
                    return Ok(Json::List(out));
                }
                loop {
                    out.push(self.value(depth + 1)?);
                    if self.eat(b']') {
                        return Ok(Json::List(out));
                    }
                    if !self.eat(b',') {
                        return Err(self.error("a comma or ]"));
                    }
                }
            }
            b'{' => {
                self.at += 1;
                let mut out = Vec::new();
                if self.eat(b'}') {
                    return Ok(Json::Map(out));
                }
                loop {
                    self.space();
                    let key = self.string()?;
                    if !self.eat(b':') {
                        return Err(self.error("a colon"));
                    }
                    out.push((key, self.value(depth + 1)?));
                    if self.eat(b'}') {
                        return Ok(Json::Map(out));
                    }
                    if !self.eat(b',') {
                        return Err(self.error("a comma or }"));
                    }
                }
            }
            b'-' | b'0'..=b'9' => {
                let from = self.at;
                while matches!(self.peek(), b'-' | b'+' | b'.' | b'e' | b'E' | b'0'..=b'9') {
                    self.at += 1;
                }
                let s = &self.text[from..self.at];
                let float = || s.parse().map(Json::Float).map_err(|_| self.error("a number"));
                s.parse().map(Json::Int).or_else(|_| float())
            }
            _ => {
                for (word, v) in [("null", Json::Null), ("true", Json::Bool(true)), ("false", Json::Bool(false))] {
                    if self.text[self.at..].starts_with(word) {
                        self.at += word.len();
                        return Ok(v);
                    }
                }
                Err(self.error("a value"))
            }
        }
    }
    fn hex(&mut self) -> Result<u32, String> {
        let digits = self.text.get(self.at..self.at + 4).ok_or_else(|| self.error("four digits"))?;
        let n = u32::from_str_radix(digits, 16).map_err(|_| self.error("four digits"))?;
        self.at += 4;
        Ok(n)
    }
    fn string(&mut self) -> Result<String, String> {
        if self.peek() != b'"' {
            return Err(self.error("a string"));
        }
        self.at += 1;
        let mut out = String::new();
        loop {
            let rest = &self.text[self.at..];
            let n = rest.find(['"', '\\']).ok_or_else(|| self.error("a closing quote"))?;
            out.push_str(&rest[..n]);
            self.at += n + 1;
            if rest.as_bytes()[n] == b'"' {
                return Ok(out);
            }
            let c = self.peek();
            self.at += 1;
            out.push(match c {
                b'n' => '\n',
                b't' => '\t',
                b'r' => '\r',
                b'b' => '\u{8}',
                b'f' => '\u{c}',
                b'"' | b'\\' | b'/' => c as char,
                b'u' => {
                    let mut n = self.hex()?;
                    if (0xD800..0xDC00).contains(&n) && self.text[self.at..].starts_with("\\u") {
                        let back = self.at;
                        self.at += 2;
                        let low = self.hex()?;
                        if (0xDC00..0xE000).contains(&low) {
                            n = 0x10000 + ((n - 0xD800) << 10) + (low - 0xDC00);
                        } else {
                            self.at = back;
                        }
                    }
                    char::from_u32(n).unwrap_or('\u{FFFD}')
                }
                _ => return Err(self.error("an escape")),
            });
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn json_goes_there_and_back() {
        for t in [
            r#"{"a":[1,-2,{"b":null}],"c":"\"\\\n\u0001я😀","d":true,"e":[],"f":{},"g":1.5}"#,
            "-9223372036854775808", "[[],[[]]]", "\"\"",
        ] {
            assert_eq!(Json::parse(t).unwrap().to_string(), t);
        }
        assert_eq!(Json::parse(r#" [ "\ud83d\ude00\u0416\/" , 3.0 , 1e2 ] "#).unwrap().to_string(), r#"["😀Ж/",3,100]"#);
        assert_eq!(Json::parse(r#""\ud83dx""#).unwrap(), Json::from("\u{FFFD}x"));
        for bad in ["", "[1", "{\"a\" 1}", "[1 2]", "\"a", "\"\\q\"", "\"\\u12", "nul", "1 2", "-", "{1:2}", "\"\\u00ж\"", &"[".repeat(1000)] {
            assert!(Json::parse(bad).is_err(), "{bad}");
        }
    }
}
