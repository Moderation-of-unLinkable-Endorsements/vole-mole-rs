// Copyright 2026 The vole-mole Authors
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

//! Parsing and comparison helpers for the known-answer tests.

use std::fmt::Write as _;

pub use crate::voleith::params::Layout;

pub type Record = Vec<(String, String)>;

/// Parse a KAT file into records of key/value lines separated by blank lines.
pub fn records(text: &str) -> Vec<Record> {
    let mut out = vec![];
    let mut cur: Record = vec![];
    for line in text.lines() {
        if line.starts_with('#') {
            continue;
        }
        if line.trim().is_empty() {
            if !cur.is_empty() {
                out.push(std::mem::take(&mut cur));
            }
            continue;
        }
        let (k, v) = line.split_once(' ').unwrap_or((line, ""));
        cur.push((k.to_string(), v.to_string()));
    }
    if !cur.is_empty() {
        out.push(cur);
    }
    out
}

pub fn unhex(s: &str) -> Vec<u8> {
    assert!(s.len().is_multiple_of(2));
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

pub fn get<'a>(r: &'a Record, k: &str) -> &'a str {
    &r.iter().find(|(key, _)| key == k).unwrap_or_else(|| panic!("missing {k}")).1
}

pub fn all<'a>(r: &'a Record, k: &str) -> Vec<&'a str> {
    r.iter().filter(|(key, _)| key == k).map(|(_, v)| v.as_str()).collect()
}

pub fn arr<const N: usize>(s: &str) -> [u8; N] {
    unhex(s).try_into().unwrap()
}

/// The name of the proof field at an offset, for locating mismatches.
fn field(p: &Layout, off: usize) -> String {
    let fields = [
        ("corrections", p.off_corrections),
        ("cmult", p.off_cmult),
        ("vole_check", p.off_vole_check),
        ("correction", p.off_correction),
        ("qs_proof", p.off_qs_proof),
        ("open", p.off_open),
        ("delta", p.off_delta),
        ("iv_pre", p.off_iv_pre),
        ("ctr", p.off_ctr),
    ];
    let (name, start) = fields.iter().rev().find(|(_, s)| *s <= off).unwrap();
    format!("{name}+{}", off - start)
}

/// Assert that a request (prefix || proof) matches, naming the first differing proof field.
pub fn check_request(what: &str, got: &[u8], want: &[u8], prefix: usize, layout: Layout) {
    assert_eq!(got.len(), want.len(), "{what}: length");
    if let Some(i) = got.iter().zip(want).position(|(a, b)| a != b) {
        let loc = if i < prefix { format!("prefix+{i}") } else { field(&layout, i - prefix) };
        panic!("{what}: first difference at byte {i} ({loc})");
    }
}

pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().fold(String::with_capacity(2 * bytes.len()), |mut s, b| {
        write!(s, "{b:02x}").unwrap();
        s
    })
}

/// The bytes `start, start + 1, ...` (mod 256).
pub fn filled<const N: usize>(start: u8) -> [u8; N] {
    core::array::from_fn(|i| start.wrapping_add(i as u8))
}

/// Check that `generated` matches `testdata/<name>`, or overwrite the file with it if the
/// environment variable `VOLE_MOLE_REGENERATE_KATS` is set.
pub fn check_or_regenerate(name: &str, generated: &str) {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("testdata").join(name);
    if std::env::var_os("VOLE_MOLE_REGENERATE_KATS").is_some() {
        std::fs::write(&path, generated).unwrap();
        return;
    }
    let want = std::fs::read_to_string(&path).unwrap();
    if let Some((i, (got, want))) = generated.lines().zip(want.lines()).enumerate().find(|(_, (got, want))| got != want)
    {
        let key = |l: &str| l.split(' ').next().unwrap_or("").to_string();
        panic!(
            "{name}: line {} differs (generated {:?}, expected {:?}); run with VOLE_MOLE_REGENERATE_KATS=1 to regenerate",
            i + 1,
            key(got),
            key(want)
        );
    }
    assert!(
        generated == want,
        "{name}: generated file differs in length; run with VOLE_MOLE_REGENERATE_KATS=1 to regenerate"
    );
}
