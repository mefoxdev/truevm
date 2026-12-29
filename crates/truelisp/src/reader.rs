use crate::{err, Error, Pos};

#[derive(Clone, Debug)]
pub enum Node {
    Int(i64),
    Str(String),
    Sym(String),
    List(Vec<Expr>),
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub pos: Pos,
    pub node: Node,
}

impl Expr {
    pub fn sym(&self) -> Option<&str> {
        match &self.node {
            Node::Sym(s) => Some(s),
            _ => None,
        }
    }
    pub fn list(&self) -> Option<&[Expr]> {
        match &self.node {
            Node::List(l) => Some(l),
            _ => None,
        }
    }
    /// The head symbol and the remaining items of a list form.
    pub fn form(&self) -> Option<(&str, &[Expr])> {
        let (head, rest) = self.list()?.split_first()?;
        Some((head.sym()?, rest))
    }
}

impl std::fmt::Display for Expr {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match &self.node {
            Node::Int(n) => write!(f, "{n}"),
            Node::Str(s) => {
                let s = s.replace('\\', "\\\\").replace('"', "\\\"").replace('\n', "\\n").replace('\t', "\\t");
                write!(f, "\"{s}\"")
            }
            Node::Sym(s) => write!(f, "{s}"),
            Node::List(l) => {
                write!(f, "(")?;
                for (i, e) in l.iter().enumerate() {
                    write!(f, "{}{e}", if i > 0 { " " } else { "" })?;
                }
                write!(f, ")")
            }
        }
    }
}

/// The compiler recurses over the tree, so nesting must be bounded.
const MAX_DEPTH: usize = 100;

pub fn read(src: &str) -> Result<Vec<Expr>, Error> {
    let mut done = Vec::new();
    let mut open: Vec<(Pos, Vec<Expr>)> = Vec::new();
    let mut pos = Pos { line: 1, col: 1 };
    let mut chars = src.chars().peekable();
    while let Some(c) = chars.next() {
        let at = pos;
        if c == '\n' {
            pos = Pos { line: pos.line + 1, col: 1 };
        } else {
            pos.col += 1;
        }
        let expr = match c {
            c if c.is_whitespace() => continue,
            ';' => {
                while chars.next_if(|&c| c != '\n').is_some() {}
                continue;
            }
            '(' => {
                if open.len() == MAX_DEPTH {
                    return err(at, format!("nesting is deeper than {MAX_DEPTH}"));
                }
                open.push((at, Vec::new()));
                continue;
            }
            ')' => match open.pop() {
                Some((pos, items)) => Expr { pos, node: Node::List(items) },
                None => return err(at, "unexpected )"),
            },
            '"' => {
                let mut s = String::new();
                loop {
                    let Some(c) = chars.next_if(|&c| c != '\n') else {
                        return err(at, "this \" is never closed; a new line inside is written \\n");
                    };
                    let here = pos;
                    pos.col += 1;
                    s.push(match c {
                        '"' => break,
                        '\\' => {
                            pos.col += 1;
                            match chars.next_if(|&c| c != '\n') {
                                Some('n') => '\n',
                                Some('t') => '\t',
                                Some(c @ ('"' | '\\')) => c,
                                _ => return err(here, "after \\ in a string comes \", \\, n or t"),
                            }
                        }
                        c => c,
                    });
                }
                if chars.peek().is_some_and(|&c| !c.is_whitespace() && !matches!(c, ')' | ';')) {
                    return err(pos, "expected a space after the string");
                }
                Expr { pos: at, node: Node::Str(s) }
            }
            c => {
                let mut s = String::from(c);
                while let Some(c) =
                    chars.next_if(|&c| !c.is_whitespace() && !matches!(c, '(' | ')' | ';' | '"'))
                {
                    s.push(c);
                    pos.col += 1;
                }
                let digits = s.strip_prefix('-').unwrap_or(&s);
                let node = if !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()) {
                    match s.parse() {
                        Ok(n) => Node::Int(n),
                        Err(_) => return err(at, format!("{s} does not fit in int64")),
                    }
                } else {
                    Node::Sym(s)
                };
                Expr { pos: at, node }
            }
        };
        open.last_mut().map_or(&mut done, |(_, items)| items).push(expr);
    }
    match open.pop() {
        Some((pos, _)) => err(pos, "this ( is never closed"),
        None => Ok(done),
    }
}
