//! TrueLispBook inside the program: the servers explain things in its words.

macro_rules! chapters {
    ($($name:literal),* $(,)?) => {
        /// File name and text, in the order of the table of contents.
        pub const CHAPTERS: &[(&str, &str)] = &[$(($name, include_str!(concat!("../../../book/src/", $name, ".md")))),*];
    };
}
chapters!(
    "introduction", "start", "types", "flow", "functions", "proofs", "contracts", "unproved", "arrays", "text", "structs", "host",
    "tools", "embedding", "embedding-go", "embedding-c", "embedding-rust", "embedding-other", "host-arrays", "safety",
    "reference", "errors",
);

fn chapter(name: &str) -> &'static str {
    CHAPTERS.iter().find(|(n, _)| *n == name).map_or("", |(_, t)| t)
}

/// A heading with everything up to the next heading of any level.
pub struct Section {
    pub chapter: &'static str,
    pub title: &'static str,
    pub text: &'static str,
}

pub fn sections() -> impl Iterator<Item = Section> {
    CHAPTERS.iter().flat_map(|(chapter, text)| {
        let mut starts = Vec::new();
        let (mut at, mut code) = (0, false);
        for line in text.split_inclusive('\n') {
            code ^= line.starts_with("```");
            if line.starts_with('#') && !code {
                starts.push(at);
            }
            at += line.len();
        }
        starts.push(text.len());
        let sections: Vec<_> = starts.windows(2).map(|w| &text[w[0]..w[1]]).collect();
        sections.into_iter().map(|text| {
            let (title, text) = text.split_once('\n').unwrap_or((text, ""));
            Section { chapter, title: title.trim_start_matches('#').trim(), text: text.trim() }
        })
    })
}

/// Text from the book without its links, which lead nowhere outside of it.
pub fn plain(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some((before, after)) = rest.split_once('[') {
        out += before;
        rest = match after.split_once("](").and_then(|(label, r)| Some((label, r.split_once(')')?.1))) {
            Some((label, r)) if !label.contains('[') => {
                out += label;
                r
            }
            _ => {
                out.push('[');
                after
            }
        };
    }
    out + rest
}

/// The sections that say most about the words of a query, the best first.
pub fn search(query: &str) -> Vec<Section> {
    let query = query.to_lowercase();
    // Russian words change their endings, so long ones are cut.
    let words: Vec<String> = query
        .split(|c: char| c.is_whitespace() || matches!(c, ',' | '?' | '"' | '`'))
        .filter(|w| !w.is_empty())
        .map(|w| w.chars().take(if w.is_ascii() { 99 } else { 5 }).collect())
        .collect();
    let mut hits: Vec<(usize, Section)> = sections()
        .filter_map(|s| {
            let (title, text) = (s.title.to_lowercase(), s.text.to_lowercase());
            let score = |w: &String| 10 * title.contains(w.as_str()) as usize + text.matches(w.as_str()).count().min(5);
            // A section with all the words beats one that repeats a single one.
            let found = words.iter().filter(|w| score(w) > 0).count();
            let exact = 1000 * (title == query) as usize;
            (found > 0).then(|| (exact + found * 100 + words.iter().map(score).sum::<usize>(), s))
        })
        .collect();
    hits.sort_by_key(|h| std::cmp::Reverse(h.0));
    hits.into_iter().map(|(_, s)| s).collect()
}

/// Cells of the table rows in a chapter.
fn rows(name: &str) -> impl Iterator<Item = Vec<&'static str>> {
    chapter(name).lines().filter_map(|l| l.strip_prefix("| `")).map(|l| {
        let mut cells: Vec<_> = l.trim_end_matches('|').split(" | ").map(str::trim).collect();
        cells[0] = cells[0].trim_end_matches('`');
        cells
    })
}

/// What a message of the compiler or the VM means, and what to do about it, from
/// the tables in the chapter on errors.
pub fn explain(message: &str) -> Option<(&'static str, Option<&'static str>)> {
    rows("errors").find_map(|cells| {
        // A row may list several messages, or the fixed parts of one.
        let hit = cells[0].split("`, `").all(|part| message.contains(part))
            || (!cells[0].starts_with(' ') && cells[0].split("`, `").any(|part| message.contains(part)));
        // Messages of a running script have their names in Go and C instead.
        hit.then(|| (cells[1], cells.get(2).copied().filter(|_| cells.len() == 3)))
    })
}

/// Lines of the reference about a built-in form: how it is written, what it does.
pub fn form(name: &str) -> Vec<(&'static str, String)> {
    let all: Vec<_> = rows("reference").collect();
    let hits = all.iter().filter(|cells| {
        cells[0].split("` `").any(|f| match f.strip_prefix('(') {
            Some(f) => f.split([' ', ')']).next().is_some_and(|w| w == name || (name.ends_with(':') && w.starts_with(name))),
            None => f.split(' ').any(|w| w == name),
        })
    });
    hits.map(|cells| (cells[0], cells[1..].join(". "))).collect()
}

/// The built-in forms, for completion. A colon at the end asks for a type.
pub const FORMS: &[&str] = &[
    "fn:", "extern", "struct:", "let", "set", "if", "while", "for", "do", "at", "at:", "len", "slice", "type:", "check:", "clamp:", "wrap:",
    "requires", "ensures", "invariant", "prove", "and", "or", "not", "+", "-", "*", "/", "%", "=", "!=", "<", "<=", ">", ">=",
];

pub const TYPES: &[&str] = &[
    "bool", "str", "int8", "int16", "int32", "int64", "uint8", "uint16", "uint32", "uint63", "int[0..100]", "uint8[]", "nil",
];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_whole_book_is_here() {
        let toc = include_str!("../../../book/src/SUMMARY.md");
        let listed: Vec<&str> = toc.split("](").skip(1).map(|l| l.split(".md)").next().unwrap()).collect();
        assert_eq!(listed, CHAPTERS.iter().map(|(n, _)| *n).collect::<Vec<_>>());
        assert!(sections().all(|s| !s.title.is_empty()) && sections().count() > 80);
    }

    #[test]
    fn forms_are_in_the_reference() {
        for f in FORMS {
            assert!(!form(f).is_empty(), "{f}");
        }
    }

    #[test]
    fn messages_are_explained() {
        for (message, word) in [
            ("cannot prove the divisor is not 0; guard it: ..", "делитель"),
            ("x is uint8, but this value can be int9 [0..256]", "не помещается"),
            ("ensures: cannot prove: (> a 0)", "контракта"), ("this ( is never closed", "скобки"),
            ("cannot prove the index is inside xs: ..", "индекс"), ("out of fuel", "топливо"),
            ("value 300 is out of range", "check"), ("host did not grant show", "хост"),
        ] {
            let (what, _) = explain(message).unwrap_or_else(|| panic!("{message}"));
            assert!(what.contains(word), "{message}: {what}");
        }
        assert!(explain("nonsense").is_none());
        assert_eq!(plain("a [b](c.md) [d] x[1] [e](f)."), "a b [d] x[1] e.");
    }

    #[test]
    fn search_finds_sections() {
        for (query, chapter, title) in [
            ("Сравнить и найти", "text", "Сравнить и найти"), ("инварианты циклов", "contracts", "Циклы"),
            ("выбрать лимиты", "safety", "Как выбрать лимиты"),
        ] {
            let best = search(query);
            assert!(best.iter().take(3).any(|s| (s.chapter, s.title) == (chapter, title)), "{query}: {}", best[0].title);
        }
        assert!(search("qwertyuiop").is_empty() && search(" ").is_empty());
    }
}
