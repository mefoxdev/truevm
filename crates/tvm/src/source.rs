//! A script as an editor sees it: possibly unfinished, so nothing here may fail.
//! The tree says what stands where; types come from the compiler.

use truelisp::Pos;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Kind {
    List,
    Word,
    Text,
}

#[derive(Clone, Debug)]
pub struct Node {
    pub kind: Kind,
    /// Bytes of the source. An unclosed list ends with its last token.
    pub start: usize,
    pub end: usize,
    pub up: Option<usize>,
    pub items: Vec<usize>,
}

/// How a client counts columns.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Units {
    Utf8,
    Utf16,
}

pub struct Source {
    pub text: String,
    lines: Vec<usize>,
    pub nodes: Vec<Node>,
    /// Forms that are not inside any other.
    pub top: Vec<usize>,
    /// Pieces of source that the compiler cannot read, with its reasons. No other
    /// mistakes are worth reporting there.
    pub broken: Vec<(usize, usize, truelisp::Error)>,
    /// The source with brackets and quotes closed, everything else in its place.
    pub repaired: String,
}

/// A variable or function that a word stands for.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Def {
    /// The `type:name` or `name` that introduces a variable.
    Var(usize),
    /// The whole form `(fn:name ..)` or `(extern type:name ..)`.
    Fn(usize),
    /// The whole form `(struct:name ..)`.
    Struct(usize),
    /// The `type:name` in a struct.
    Field(usize),
}

impl Source {
    pub fn new(text: &str) -> Source {
        let mut s = Source {
            text: text.into(),
            lines: std::iter::once(0).chain(text.match_indices('\n').map(|(i, _)| i + 1)).collect(),
            nodes: vec![], top: vec![], broken: vec![], repaired: text.into(),
        };
        match truelisp::reader::read(text) {
            Ok(_) => drop(s.scan(0, text.len())),
            Err(_) => {
                // An unclosed form would swallow the rest of the file. A bracket at
                // the start of a line most likely begins the next form.
                let mut starts = vec![0];
                starts.extend(text.match_indices("\n(").map(|(i, _)| i + 1));
                starts.push(text.len());
                s.repaired.clear();
                for piece in starts.windows(2) {
                    s.piece(piece[0], piece[1]);
                }
            }
        }
        s
    }

    fn piece(&mut self, from: usize, to: usize) {
        let first = self.nodes.len();
        let extra = self.scan(from, to);
        let piece = &self.text[from..to];
        let Err(mut e) = truelisp::reader::read(piece) else {
            self.repaired.push_str(piece);
            return;
        };
        e.pos.line += self.line(from) as u32;
        // Blank brackets that close nothing, then close what is open.
        let mut fixed: Vec<u8> = piece.bytes().collect();
        extra.iter().for_each(|i| fixed[i - from] = b' ');
        let last = self.nodes[first..].iter().map(|n| n.end).max().unwrap_or(from);
        let mut tail = String::new();
        if self.nodes[first..].iter().any(|n| n.kind == Kind::Text && n.end == last && !self.closed(n)) {
            tail.push('"');
        }
        let unclosed = self.nodes[first..].iter().filter(|n| n.kind == Kind::List && !self.closed(n)).count();
        tail.push_str(&")".repeat(unclosed));
        fixed.splice(last - from..last - from, tail.bytes());
        let fixed = String::from_utf8(fixed).unwrap_or_default();
        self.broken.push((from, to, e));
        if truelisp::reader::read(&fixed).is_ok() {
            self.repaired.push_str(&fixed);
        } else {
            // Beyond repair: keep only the shape.
            self.repaired.extend(piece.chars().map(|c| if c == '\n' { '\n' } else { ' ' }));
        }
    }

    /// Whether a list or a string has its closing bracket or quote.
    fn closed(&self, n: &Node) -> bool {
        let s = &self.text[n.start..n.end];
        match n.kind {
            Kind::Word => true,
            // The last bracket may belong to an inner list.
            Kind::List => {
                s.ends_with(')') && s.len() > 1 && n.items.last().is_none_or(|&i| self.nodes[i].end < n.end)
            }
            Kind::Text => {
                let inner = s.strip_suffix('"').filter(|s| !s.is_empty());
                inner.is_some_and(|s| s.bytes().rev().take_while(|&b| b == b'\\').count() % 2 == 0)
            }
        }
    }

    /// Adds the forms between two places to the tree. Returns brackets that close
    /// nothing.
    fn scan(&mut self, from: usize, to: usize) -> Vec<usize> {
        let (mut open, mut extra): (Vec<usize>, Vec<usize>) = (vec![], vec![]);
        let mut last = from;
        let text = std::mem::take(&mut self.text);
        let mut chars = text[from..to].char_indices().map(|(i, c)| (i + from, c)).peekable();
        while let Some((start, c)) = chars.next() {
            let (kind, end) = match c {
                c if c.is_whitespace() => continue,
                ';' => {
                    while chars.next_if(|(_, c)| *c != '\n').is_some() {}
                    continue;
                }
                ')' => {
                    match open.pop() {
                        Some(i) => self.nodes[i].end = start + 1,
                        None => extra.push(start),
                    }
                    last = start + 1;
                    continue;
                }
                '(' => (Kind::List, start + 1),
                '"' => {
                    let mut end = start + 1;
                    while let Some((i, c)) = chars.next_if(|(_, c)| *c != '\n') {
                        end = i + c.len_utf8();
                        if c == '"' {
                            break;
                        }
                        if c == '\\' {
                            end = chars.next_if(|(_, c)| *c != '\n').map_or(end, |(i, c)| i + c.len_utf8());
                        }
                    }
                    (Kind::Text, end)
                }
                c => {
                    let mut end = start + c.len_utf8();
                    let part = |c: char| !c.is_whitespace() && !matches!(c, '(' | ')' | ';' | '"');
                    while let Some((i, c)) = chars.next_if(|(_, c)| part(*c)) {
                        end = i + c.len_utf8();
                    }
                    (Kind::Word, end)
                }
            };
            let i = self.nodes.len();
            self.nodes.push(Node { kind, start, end, up: open.last().copied(), items: vec![] });
            match open.last() {
                Some(&up) => self.nodes[up].items.push(i),
                None => self.top.push(i),
            }
            last = end;
            if kind == Kind::List {
                open.push(i);
            }
        }
        open.iter().for_each(|&i| self.nodes[i].end = last);
        self.text = text;
        extra
    }

    pub fn str(&self, i: usize) -> &str {
        &self.text[self.nodes[i].start..self.nodes[i].end]
    }
    /// The word that a list begins with.
    pub fn head(&self, i: usize) -> &str {
        let first = self.nodes[i].items.first().filter(|&&w| self.nodes[w].kind == Kind::Word);
        first.map_or("", |&w| self.str(w))
    }

    /// The innermost node at or right before a place.
    pub fn at(&self, place: usize) -> Option<usize> {
        // Nodes stand in the order they begin, so the last hit is the innermost.
        let before = self.nodes.partition_point(|n| n.start <= place);
        let hit = |i: &usize| {
            let n = &self.nodes[*i];
            place < n.end || (place == n.end && n.kind != Kind::List)
        };
        // Go up from the nearest node instead of looking at all of them.
        let mut i = before.checked_sub(1)?;
        loop {
            if hit(&i) {
                return Some(i);
            }
            i = self.nodes[i].up?;
        }
    }

    /// The node that begins exactly at a place.
    pub fn starting(&self, place: usize) -> Option<usize> {
        self.nodes.binary_search_by_key(&place, |n| n.start).ok()
    }

    /// Lists around a place, the innermost first. An unclosed list reaches as far
    /// as the piece of source it stands in.
    pub fn around(&self, place: usize) -> Vec<usize> {
        let mut out = Vec::new();
        let limit = self.broken.iter().find(|b| (b.0..=b.1).contains(&place));
        let inside = |i: usize| {
            let n = &self.nodes[i];
            let open = !self.closed(n) && limit.is_some_and(|b| (b.0..=b.1).contains(&n.start));
            n.kind == Kind::List && n.start < place && (place < n.end || open)
        };
        let mut level = &self.top;
        while let Some(&i) = level.iter().rev().find(|&&i| inside(i)) {
            out.insert(0, i);
            level = &self.nodes[i].items;
        }
        out
    }

    /// `(name, start of the name)` in `type:name`, `fn:name` or `name`.
    pub fn name(&self, i: usize) -> (&str, usize) {
        let s = self.str(i);
        let skip = s.rfind(':').map_or(0, |i| i + 1);
        (&s[skip..], self.nodes[i].start + skip)
    }

    /// Structs: the form and the name.
    pub fn structs(&self) -> impl Iterator<Item = (usize, &str)> {
        let heads = self.top.iter().filter_map(|&i| Some((i, self.head(i).strip_prefix("struct:")?)));
        heads.filter(|(_, n)| !n.is_empty())
    }
    /// The `type:field` words of a struct.
    pub fn fields(&self, form: usize) -> impl Iterator<Item = usize> + '_ {
        self.nodes[form].items[1..].iter().copied().filter(|&i| self.nodes[i].kind == Kind::Word)
    }

    /// Functions the script defines or wants, in order.
    pub fn functions(&self) -> impl Iterator<Item = (usize, &str)> {
        self.top.iter().filter_map(|&i| self.function_name(i).map(|w| (i, self.name(w).0)))
    }
    /// The word with the name of a function that form `i` introduces.
    pub fn function_name(&self, i: usize) -> Option<usize> {
        let items = &self.nodes[i].items;
        let w = *if self.head(i) == "extern" { items.get(1)? } else { items.first().filter(|_| self.head(i).starts_with("fn:"))? };
        (self.nodes[w].kind == Kind::Word && !self.name(w).0.is_empty()).then_some(w)
    }
    pub fn params(&self, form: usize) -> &[usize] {
        let items = &self.nodes[form].items;
        let from = if self.head(form) == "extern" { 2 } else { 1 }.min(items.len());
        let n = items[from..].iter().take_while(|&&i| self.nodes[i].kind == Kind::Word && self.str(i).contains(':'));
        &items[from..from + n.count()]
    }
    /// `(requires ..)` and `(ensures ..)` of a function.
    pub fn contracts(&self, form: usize) -> impl Iterator<Item = usize> + '_ {
        let after = 1 + self.params(form).len();
        let rest = self.nodes[form].items.iter().skip(after).copied();
        rest.take_while(|&i| matches!(self.head(i), "requires" | "ensures"))
    }
    /// Comment lines right above a form.
    pub fn comment(&self, form: usize) -> String {
        let mut lines: Vec<&str> = Vec::new();
        for line in self.text[..self.nodes[form].start].lines().rev() {
            match line.trim_start().strip_prefix(';') {
                Some(c) => lines.insert(0, c.trim_start_matches(';').trim()),
                None => break,
            }
        }
        lines.join("\n")
    }

    /// Variables that can be used at a place, the nearest first.
    pub fn scope(&self, place: usize) -> Vec<usize> {
        let mut out = Vec::new();
        for form in self.around(place) {
            let items = &self.nodes[form].items;
            let past = |i: usize| self.nodes[i].end < place;
            match self.head(form) {
                "let" => {
                    let binds = items.get(1).map_or(&[][..], |&b| &self.nodes[b].items);
                    let done = binds.as_chunks::<2>().0.iter().filter(|p| past(p[1])).map(|p| p[0]);
                    out.extend(done.collect::<Vec<_>>().into_iter().rev());
                }
                "for" => out.extend(items.get(1).filter(|_| items.get(3).is_some_and(|&to| past(to)))),
                h if h.starts_with("fn:") => out.extend(self.params(form)),
                _ => {}
            }
        }
        out.retain(|&i| self.nodes[i].kind == Kind::Word);
        out
    }

    /// What the word at node `i` stands for.
    pub fn definition(&self, i: usize) -> Option<Def> {
        let node = &self.nodes[i];
        if node.kind != Kind::Word {
            return None;
        }
        // The word may introduce something itself.
        if let Some(up) = node.up {
            let items = &self.nodes[up].items;
            let place = items.iter().position(|&x| x == i)?;
            let head = self.head(up);
            if self.function_name(up) == Some(i) && self.nodes[up].up.is_none() {
                return Some(Def::Fn(up));
            }
            let in_let = self.nodes[up].up.is_some_and(|l| self.head(l) == "let" && self.nodes[l].items.get(1) == Some(&up));
            if self.params(up).contains(&i) && (head == "extern" || head.starts_with("fn:"))
                || (head == "for" && place == 1)
                || (in_let && place % 2 == 0)
            {
                return Some(Def::Var(i));
            }
        }
        let word = self.str(i);
        // `at:field`, and a struct as a type: `player:p`, `player[8]:team`, `type:player`.
        let structure = |name: &str| self.structs().find(|(_, n)| *n == name.split('[').next().unwrap_or(name)).map(|(f, _)| f);
        if let Some(field) = word.strip_prefix("at:") {
            let mut all = self.structs().flat_map(|(f, _)| self.fields(f));
            return all.find(|&f| self.name(f).0 == field).map(Def::Field);
        }
        if let Some(f) = word.strip_prefix("type:").or(word.strip_prefix("struct:")).and_then(structure) {
            return Some(Def::Struct(f));
        }
        let var = self.scope(node.end).into_iter().find(|&v| self.name(v).0 == word);
        let function = || self.functions().find(|(_, n)| *n == word).map(|(f, _)| Def::Fn(f));
        let is_call = node.up.is_some_and(|up| self.nodes[up].items.first() == Some(&i));
        var.filter(|_| !is_call).map(Def::Var).or_else(function)
    }

    fn line(&self, place: usize) -> usize {
        self.lines.partition_point(|&l| l <= place) - 1
    }
    fn line_text(&self, line: usize) -> &str {
        let from = self.lines[line];
        let to = self.lines.get(line + 1).map_or(self.text.len(), |l| l - 1);
        self.text[from..to].trim_end_matches('\r')
    }
    /// Line and column from zero, as the protocol counts them.
    pub fn position(&self, place: usize, units: Units) -> (usize, usize) {
        let line = self.line(place);
        let before = &self.text[self.lines[line]..place];
        (line, match units {
            Units::Utf8 => before.len(),
            Units::Utf16 => before.encode_utf16().count(),
        })
    }
    /// The opposite; places outside the text move to the nearest one inside.
    pub fn place(&self, line: usize, column: usize, units: Units) -> usize {
        if line >= self.lines.len() {
            return self.text.len();
        }
        let mut seen = 0;
        let text = self.line_text(line);
        for (i, c) in text.char_indices() {
            seen += if units == Units::Utf8 { c.len_utf8() } else { c.len_utf16() };
            if seen > column {
                return self.lines[line] + i;
            }
        }
        self.lines[line] + text.len()
    }
    /// Where the compiler points to.
    pub fn find(&self, pos: Pos) -> usize {
        let line = (pos.line as usize - 1).min(self.lines.len() - 1);
        let rest = &self.text[self.lines[line]..];
        self.lines[line] + rest.char_indices().nth(pos.col as usize - 1).map_or(rest.len(), |(i, _)| i)
    }
    pub fn pos(&self, place: usize) -> Pos {
        let line = self.line(place);
        Pos { line: line as u32 + 1, col: self.text[self.lines[line]..place].chars().count() as u32 + 1 }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Cutting a program anywhere must leave something the compiler can read, and
    /// a tree that covers it.
    #[test]
    fn any_beginning_of_a_program_can_be_repaired() {
        let text = include_str!("../../../examples/text.tl");
        for (cut, _) in text.char_indices().step_by(3) {
            for rest in ["", "\n(fn:last uint8:x (+ x 1))\n"] {
                let s = Source::new(&format!("{}{rest}", &text[..cut]));
                truelisp::reader::read(&s.repaired).unwrap_or_else(|e| panic!("{cut}: {e}\n{}", s.repaired));
                assert!(rest.is_empty() || s.functions().any(|(_, n)| n == "last"), "{cut}");
                for place in (0..s.text.len()).filter(|&p| s.text.is_char_boundary(p)).step_by(17) {
                    let (line, column) = s.position(place, Units::Utf16);
                    assert_eq!(s.place(line, column, Units::Utf16), place);
                    assert_eq!(s.find(s.pos(place)), place);
                    let node = s.at(place);
                    node.and_then(|n| s.definition(n));
                    s.scope(place);
                }
            }
        }
    }

    #[test]
    fn names_lead_to_what_they_stand_for() {
        let text = "(fn:f int8:a (let (b a int8:a 2 c a) (for i 0 a (g a b i)) a)) (extern nil:g int8:a) (f 1) b";
        let s = Source::new(text);
        let def = |at: usize| s.definition(s.at(at).unwrap()).map(|d| match d {
            Def::Var(i) => s.nodes[i].start,
            Def::Fn(i) => 1000 + s.nodes[i].start,
            Def::Struct(i) => 2000 + s.nodes[i].start,
            Def::Field(i) => 3000 + s.nodes[i].start,
        });
        let find = |what: &str, skip: usize| text.match_indices(what).nth(skip).unwrap().0;
        let (outer, inner) = (find("int8:a", 0), find("int8:a", 1));
        assert_eq!(def(find("b a ", 0) + 2), Some(outer));
        assert_eq!(def(find("c a)", 0) + 2), Some(inner));
        assert_eq!(def(find("0 a ", 0) + 2), Some(inner));
        assert_eq!(def(find("b i)", 0)), Some(find("b a", 0)));
        assert_eq!(def(find("b i)", 0) + 2), Some(find("i 0", 0)));
        assert_eq!(def(find("(g a", 0) + 1), Some(1000 + find("(extern", 0)));
        assert_eq!(def(find("(f 1", 0) + 1), Some(1000));
        assert_eq!((def(outer), def(find("fn:f", 0)), def(text.len() - 1)), (Some(outer), Some(1000), None));
    }
}
