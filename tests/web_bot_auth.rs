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

//! End-to-end integration prototype for VOLE-IHAT over Web Bot Auth (RFC 9421 HTTP Message
//! Signatures) and bridging from Web Bot Auth into MOLE:
//!
//! 1. **VOLE-IHAT as a request-only HTTP Message Signature** (`Signature` + `Signature-Input`,
//!    optional cohort-wide `Signature-Agent`), binding `challenge_digest = SHA-256(Signature-Base)`
//!    with `max_shows`-bounded nullifiers and no response headers.
//! 2. **Pre-verification fast path** checking `created`/`expires` and the nullifier store via
//!    `ihat::parse_unverified_redeem_request` *before* running VOLEitH verification.
//! 3. **Web Bot Auth to MOLE bridge:** authenticating a `POST /mole/issue` carrying a MOLE
//!    `act::issue_request` body (bound via `Content-Digest`) with a VOLE-IHAT HTTP Message
//!    Signature to bootstrap a stateful MOLE ACT credential, after which the client speaks MOLE
//!    natively.
//! 4. **Multiple-signature composition** pairing a prononymous operator signature (`platform`)
//!    with an anonymous VOLE-IHAT presentation (`user`) on one HTTP request, enforcing the
//!    union-of-components rule from `draft-ietf-webbotauth-httpsig-protocol`.
//!
//! Implemented with zero extra dependencies beyond `vole-mole` and its existing dev-dependencies.

use std::collections::{BTreeMap, HashSet};

use getrandom::{SysRng, rand_core::UnwrapErr};
use vole_mole::{act, ihat};

const TAG_WEB_BOT_AUTH: &str = "web-bot-auth";
const ALG_VOLE_IHAT: &str = "mole-vole-ihat";
const ALG_DEMO_OPERATOR: &str = "demo-prononymous-mac";

// ---------------------------------------------------------------------------
// Minimal FIPS 180-4 SHA-256 and RFC 4648 base64 (zero extra crate deps).
// ---------------------------------------------------------------------------

fn sha256(msg: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98,
        0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786,
        0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8,
        0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
        0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819,
        0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a,
        0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0xc67178f2,
    ];
    let mut h: [u32; 8] =
        [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];

    let bit_len = (msg.len() as u64).checked_mul(8).unwrap();
    let mut padded = Vec::with_capacity(msg.len() + 72);
    padded.extend_from_slice(msg);
    padded.push(0x80);
    while padded.len() % 64 != 56 {
        padded.push(0);
    }
    padded.extend_from_slice(&bit_len.to_be_bytes());

    for block in padded.as_chunks::<64>().0 {
        let mut w = [0u32; 64];
        for (slot, chunk) in w[..16].iter_mut().zip(block.as_chunks::<4>().0) {
            *slot = u32::from_be_bytes(*chunk);
        }
        for i in 16..64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
        }
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh] = h;
        for i in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let t1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let t2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(t1);
            d = c;
            c = b;
            b = a;
            a = t1.wrapping_add(t2);
        }
        for (acc, delta) in h.iter_mut().zip([a, b, c, d, e, f, g, hh]) {
            *acc = acc.wrapping_add(delta);
        }
    }

    let mut out = [0u8; 32];
    for (chunk, word) in out.as_chunks_mut::<4>().0.iter_mut().zip(h) {
        *chunk = word.to_be_bytes();
    }
    out
}

fn base64_encode(input: &[u8], url_safe: bool) -> String {
    let table: &[u8; 64] = if url_safe {
        b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"
    } else {
        b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
    };
    let mut out = String::with_capacity(input.len().div_ceil(3) * 4);
    for chunk in input.chunks(3) {
        let b0 = chunk[0] as u32;
        let b1 = if chunk.len() > 1 { chunk[1] as u32 } else { 0 };
        let b2 = if chunk.len() > 2 { chunk[2] as u32 } else { 0 };
        let n = (b0 << 16) | (b1 << 8) | b2;
        out.push(table[((n >> 18) & 63) as usize] as char);
        out.push(table[((n >> 12) & 63) as usize] as char);
        if chunk.len() > 1 {
            out.push(table[((n >> 6) & 63) as usize] as char);
        } else if !url_safe {
            out.push('=');
        }
        if chunk.len() > 2 {
            out.push(table[(n & 63) as usize] as char);
        } else if !url_safe {
            out.push('=');
        }
    }
    out
}

fn base64_decode_std(input: &str) -> Result<Vec<u8>, WbaError> {
    let bytes = input.as_bytes();
    if !bytes.len().is_multiple_of(4) {
        return Err(WbaError::MalformedHeader);
    }
    let val = |b: u8| -> Result<u32, WbaError> {
        match b {
            b'A'..=b'Z' => Ok((b - b'A') as u32),
            b'a'..=b'z' => Ok((b - b'a' + 26) as u32),
            b'0'..=b'9' => Ok((b - b'0' + 52) as u32),
            b'+' => Ok(62),
            b'/' => Ok(63),
            _ => Err(WbaError::MalformedHeader),
        }
    };
    let mut out = Vec::with_capacity(bytes.len() / 4 * 3);
    for (idx, chunk) in bytes.as_chunks::<4>().0.iter().enumerate() {
        let is_last = (idx + 1) * 4 == bytes.len();
        let a = val(chunk[0])?;
        let b = val(chunk[1])?;
        if chunk[2] == b'=' {
            if !is_last || chunk[3] != b'=' {
                return Err(WbaError::MalformedHeader);
            }
            let n = (a << 18) | (b << 12);
            out.push((n >> 16) as u8);
        } else if chunk[3] == b'=' {
            if !is_last {
                return Err(WbaError::MalformedHeader);
            }
            let c = val(chunk[2])?;
            let n = (a << 18) | (b << 12) | (c << 6);
            out.push((n >> 16) as u8);
            out.push(((n >> 8) & 0xff) as u8);
        } else {
            let c = val(chunk[2])?;
            let d = val(chunk[3])?;
            let n = (a << 18) | (b << 12) | (c << 6) | d;
            out.push((n >> 16) as u8);
            out.push(((n >> 8) & 0xff) as u8);
            out.push((n & 0xff) as u8);
        }
    }
    Ok(out)
}

// ---------------------------------------------------------------------------
// Minimal RFC 9421 / RFC 9651 HTTP Message Signatures model.
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq)]
enum WbaError {
    MalformedHeader,
    MissingSignatureLabel,
    MissingComponent(String),
    WrongTag,
    WrongAlgorithm,
    UnknownKeyId,
    ExpiredOrNotYetValid,
    ContentDigestMismatch,
    ReplayedNullifier,
    InvalidProof,
    InvalidOuterComposition(&'static str),
}

/// An RFC 9421 component identifier (derived, field, or dictionary-member `;key="..."`).
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
struct ComponentId {
    name: String,
    key: Option<String>,
}

impl ComponentId {
    fn derived_or_field(name: &str) -> Self {
        Self { name: name.to_ascii_lowercase(), key: None }
    }

    fn dict_member(field: &str, key: &str) -> Self {
        Self { name: field.to_ascii_lowercase(), key: Some(key.to_string()) }
    }

    fn serialize(&self) -> String {
        match &self.key {
            Some(k) => format!("\"{}\";key=\"{}\"", self.name, k),
            None => format!("\"{}\"", self.name),
        }
    }

    fn parse(raw: &str) -> Result<Self, WbaError> {
        let s = raw.trim();
        if let Some((left, right)) = s.split_once(";key=") {
            let name = unquote(left)?;
            let key = unquote(right)?;
            Ok(Self::dict_member(&name, &key))
        } else {
            let name = unquote(s)?;
            Ok(Self::derived_or_field(&name))
        }
    }
}

fn unquote(s: &str) -> Result<String, WbaError> {
    let s = s.trim();
    if s.len() >= 2 && s.starts_with('"') && s.ends_with('"') {
        Ok(s[1..s.len() - 1].to_string())
    } else {
        Err(WbaError::MalformedHeader)
    }
}

/// Parameters in an RFC 9421 `Signature-Input` member (`@signature-params`).
#[derive(Debug, Clone, PartialEq, Eq)]
struct SignatureParams {
    components: Vec<ComponentId>,
    created: u64,
    expires: u64,
    alg: Option<String>,
    keyid: String,
    tag: String,
    nonce: Option<String>,
}

impl SignatureParams {
    /// Serialize the `@signature-params` inner-list value (RFC 9421 Section 2.3).
    fn serialize(&self) -> String {
        let comps: Vec<String> = self.components.iter().map(ComponentId::serialize).collect();
        let mut out = format!("({});created={};expires={}", comps.join(" "), self.created, self.expires);
        if let Some(alg) = &self.alg {
            out.push_str(&format!(";alg=\"{alg}\""));
        }
        out.push_str(&format!(";keyid=\"{}\"", self.keyid));
        if let Some(nonce) = &self.nonce {
            out.push_str(&format!(";nonce=\"{nonce}\""));
        }
        out.push_str(&format!(";tag=\"{}\"", self.tag));
        out
    }

    fn parse(raw: &str) -> Result<Self, WbaError> {
        let s = raw.trim();
        let rest = s.strip_prefix('(').ok_or(WbaError::MalformedHeader)?;
        let (comp_str, params_str) = rest.split_once(')').ok_or(WbaError::MalformedHeader)?;

        let mut components = Vec::new();
        if !comp_str.trim().is_empty() {
            for token in comp_str.split_whitespace() {
                components.push(ComponentId::parse(token)?);
            }
        }

        let mut created = None;
        let mut expires = None;
        let mut alg = None;
        let mut keyid = None;
        let mut tag = None;
        let mut nonce = None;

        for part in params_str.split(';').skip(1) {
            let (k, v) = part.split_once('=').ok_or(WbaError::MalformedHeader)?;
            match k.trim() {
                "created" => created = Some(v.trim().parse::<u64>().map_err(|_| WbaError::MalformedHeader)?),
                "expires" => expires = Some(v.trim().parse::<u64>().map_err(|_| WbaError::MalformedHeader)?),
                "alg" => alg = Some(unquote(v)?),
                "keyid" => keyid = Some(unquote(v)?),
                "tag" => tag = Some(unquote(v)?),
                "nonce" => nonce = Some(unquote(v)?),
                _ => {}
            }
        }

        Ok(Self {
            components,
            created: created.ok_or(WbaError::MalformedHeader)?,
            expires: expires.ok_or(WbaError::MalformedHeader)?,
            alg,
            keyid: keyid.ok_or(WbaError::MalformedHeader)?,
            tag: tag.ok_or(WbaError::MalformedHeader)?,
            nonce,
        })
    }
}

/// Minimal HTTP request representation supporting RFC 9421 derived components and dictionary fields.
#[derive(Debug, Clone)]
struct HttpRequest {
    method: String,
    authority: String,
    path: String,
    headers: BTreeMap<String, String>,
    body: Vec<u8>,
    signature_agent: BTreeMap<String, String>,
    signature_input: BTreeMap<String, String>,
    signature: BTreeMap<String, String>,
}

impl HttpRequest {
    fn new(method: &str, authority: &str, path: &str) -> Self {
        Self {
            method: method.to_string(),
            authority: authority.to_string(),
            path: path.to_string(),
            headers: BTreeMap::new(),
            body: Vec::new(),
            signature_agent: BTreeMap::new(),
            signature_input: BTreeMap::new(),
            signature: BTreeMap::new(),
        }
    }

    fn set_header(&mut self, name: &str, value: &str) {
        self.headers.insert(name.to_ascii_lowercase(), value.to_string());
    }

    fn set_body_with_content_digest(&mut self, body: Vec<u8>) {
        let digest = sha256(&body);
        self.body = body;
        self.set_header("content-digest", &format!("sha-256=:{}:", base64_encode(&digest, false)));
    }

    fn verify_content_digest(&self) -> Result<(), WbaError> {
        let expected = format!("sha-256=:{}:", base64_encode(&sha256(&self.body), false));
        match self.headers.get("content-digest") {
            Some(actual) if actual == &expected => Ok(()),
            _ => Err(WbaError::ContentDigestMismatch),
        }
    }

    fn set_signature_agent(&mut self, label: &str, url: &str) {
        self.signature_agent.insert(label.to_string(), format!("\"{url}\""));
    }

    /// Resolve a component value per RFC 9421 Section 2.1 / 2.2.
    fn resolve_component(&self, comp: &ComponentId) -> Result<String, WbaError> {
        match (comp.name.as_str(), comp.key.as_deref()) {
            ("@method", None) => Ok(self.method.clone()),
            ("@authority", None) => Ok(self.authority.clone()),
            ("@path", None) => Ok(self.path.clone()),
            ("@target-uri", None) => Ok(format!("https://{}{}", self.authority, self.path)),
            ("signature-agent", Some(k)) => {
                self.signature_agent.get(k).cloned().ok_or_else(|| WbaError::MissingComponent(comp.serialize()))
            }
            ("signature-input", Some(k)) => {
                self.signature_input.get(k).cloned().ok_or_else(|| WbaError::MissingComponent(comp.serialize()))
            }
            ("signature", Some(k)) => {
                self.signature.get(k).cloned().ok_or_else(|| WbaError::MissingComponent(comp.serialize()))
            }
            (field, None) => {
                self.headers.get(field).cloned().ok_or_else(|| WbaError::MissingComponent(comp.serialize()))
            }
            _ => Err(WbaError::MissingComponent(comp.serialize())),
        }
    }

    /// Build the canonical RFC 9421 Section 2.5 Signature Base (no trailing newline).
    fn signature_base(&self, params: &SignatureParams) -> Result<String, WbaError> {
        let mut lines = Vec::with_capacity(params.components.len() + 1);
        for comp in &params.components {
            let val = self.resolve_component(comp)?;
            lines.push(format!("{}: {val}", comp.serialize()));
        }
        lines.push(format!("\"@signature-params\": {}", params.serialize()));
        Ok(lines.join("\n"))
    }

    fn attach_signature(&mut self, label: &str, params: &SignatureParams, sig_bytes: &[u8]) {
        self.signature_input.insert(label.to_string(), params.serialize());
        self.signature.insert(label.to_string(), format!(":{}:", base64_encode(sig_bytes, false)));
    }

    fn parse_signature(&self, label: &str) -> Result<(SignatureParams, Vec<u8>), WbaError> {
        let raw_input = self.signature_input.get(label).ok_or(WbaError::MissingSignatureLabel)?;
        let raw_sig = self.signature.get(label).ok_or(WbaError::MissingSignatureLabel)?;
        let params = SignatureParams::parse(raw_input)?;
        let sig_bytes = decode_sf_byte_sequence(raw_sig)?;
        Ok((params, sig_bytes))
    }

    fn format_signature_input_header(&self) -> String {
        self.signature_input.iter().map(|(k, v)| format!("{k}={v}")).collect::<Vec<_>>().join(", ")
    }

    fn format_signature_header(&self) -> String {
        self.signature.iter().map(|(k, v)| format!("{k}={v}")).collect::<Vec<_>>().join(", ")
    }
}

fn decode_sf_byte_sequence(raw: &str) -> Result<Vec<u8>, WbaError> {
    let trimmed = raw.trim();
    let inner = trimmed.strip_prefix(':').and_then(|s| s.strip_suffix(':')).ok_or(WbaError::MalformedHeader)?;
    base64_decode_std(inner)
}

fn has_required_wba_authority_coverage(params: &SignatureParams) -> bool {
    params.components.iter().any(|c| c.key.is_none() && (c.name == "@authority" || c.name == "@target-uri"))
}

// ---------------------------------------------------------------------------
// VOLE-IHAT over Web Bot Auth (draft-schlesinger-webbotauth-mole)
// ---------------------------------------------------------------------------

struct IhatPolicy<'a> {
    config: ihat::RedeemConfig<'a>,
    keyid: String,
    cohort_url: Option<String>,
}

impl<'a> IhatPolicy<'a> {
    fn new(
        anchor_keys: &'a [ihat::PublicKey],
        anchors: &'a ihat::AnchorSet<'a>,
        ctx_iss: ihat::Context,
        ctx_red: ihat::Context,
        max_shows: ihat::ShowCount,
        cohort_url: Option<&str>,
    ) -> Self {
        let config = ihat::RedeemConfig::new(anchors, ctx_iss, ctx_red, max_shows).unwrap();
        // Canonical configuration thumbprint bound into Signature-Input's `keyid`.
        let mut buf = Vec::new();
        buf.extend_from_slice(ALG_VOLE_IHAT.as_bytes());
        buf.extend_from_slice(&ctx_iss);
        buf.extend_from_slice(&ctx_red);
        buf.extend_from_slice(&max_shows.to_le_bytes());
        buf.extend_from_slice(&(anchor_keys.len() as u32).to_le_bytes());
        for pk in anchor_keys {
            buf.extend_from_slice(pk.as_bytes());
        }
        if let Some(url) = cohort_url {
            buf.extend_from_slice(url.as_bytes());
        }
        let keyid = base64_encode(&sha256(&buf), true);
        Self { config, keyid, cohort_url: cohort_url.map(str::to_string) }
    }

    #[allow(clippy::too_many_arguments)]
    fn sign_request(
        &self,
        req: &mut HttpRequest,
        label: &str,
        token: &ihat::Token,
        show_index: ihat::ShowIndex,
        covered: Vec<ComponentId>,
        created: u64,
        expires: u64,
        rng: &mut (impl rand_core::CryptoRng + ?Sized),
    ) -> Result<(), WbaError> {
        let mut components = covered;
        if let Some(url) = &self.cohort_url {
            req.set_signature_agent(label, url);
            let sa_comp = ComponentId::dict_member("signature-agent", label);
            if !components.contains(&sa_comp) {
                components.push(sa_comp);
            }
        }
        let params = SignatureParams {
            components,
            created,
            expires,
            alg: Some(ALG_VOLE_IHAT.to_string()),
            keyid: self.keyid.clone(),
            tag: TAG_WEB_BOT_AUTH.to_string(),
            nonce: None,
        };
        let sig_base = req.signature_base(&params)?;
        let challenge_digest: ihat::ChallengeDigest = sha256(sig_base.as_bytes());
        let proof_bytes = token
            .redeem_request(&self.config, &challenge_digest, show_index, rng)
            .map_err(|_| WbaError::InvalidProof)?;
        req.attach_signature(label, &params, &proof_bytes);
        Ok(())
    }

    /// Verify a request-only VOLE-IHAT HTTP Message Signature with the pre-verification fast path.
    /// When `require_content_digest` is true (e.g., for bootstrapping a MOLE Credential), the
    /// verifier also enforces that `content-digest` is covered and matches `req.body`.
    fn verify_request(
        &self,
        req: &HttpRequest,
        label: &str,
        now: u64,
        require_content_digest: bool,
        seen_nullifiers: &mut HashSet<ihat::Nullifier>,
        zk_verify_calls: &mut usize,
    ) -> Result<ihat::Nullifier, WbaError> {
        let (params, sig_bytes) = req.parse_signature(label)?;
        if params.tag != TAG_WEB_BOT_AUTH {
            return Err(WbaError::WrongTag);
        }
        if params.alg.as_deref() != Some(ALG_VOLE_IHAT) {
            return Err(WbaError::WrongAlgorithm);
        }
        if params.keyid != self.keyid {
            return Err(WbaError::UnknownKeyId);
        }
        if now < params.created || now > params.expires {
            return Err(WbaError::ExpiredOrNotYetValid);
        }
        if !has_required_wba_authority_coverage(&params) {
            return Err(WbaError::MissingComponent("@authority".to_string()));
        }
        if require_content_digest {
            let cd_comp = ComponentId::derived_or_field("content-digest");
            if !params.components.contains(&cd_comp) {
                return Err(WbaError::MissingComponent(cd_comp.serialize()));
            }
            req.verify_content_digest()?;
        }
        if let Some(expected_url) = &self.cohort_url {
            let sa_comp = ComponentId::dict_member("signature-agent", label);
            if !params.components.contains(&sa_comp) {
                return Err(WbaError::MissingComponent(sa_comp.serialize()));
            }
            if req.signature_agent.get(label).map(String::as_str) != Some(format!("\"{expected_url}\"").as_str()) {
                return Err(WbaError::UnknownKeyId);
            }
        }

        // Pre-verification fast path: check nullifier BEFORE paying VOLEitH verification CPU.
        let unverified_nf =
            ihat::parse_unverified_redeem_request(&self.config, &sig_bytes).map_err(|_| WbaError::InvalidProof)?;
        if seen_nullifiers.contains(&unverified_nf) {
            return Err(WbaError::ReplayedNullifier);
        }

        let sig_base = req.signature_base(&params)?;
        let challenge_digest: ihat::ChallengeDigest = sha256(sig_base.as_bytes());

        *zk_verify_calls += 1;
        let verified_nf =
            ihat::finalize_redeem(&self.config, &sig_bytes, &challenge_digest).map_err(|_| WbaError::InvalidProof)?;
        debug_assert_eq!(verified_nf, unverified_nf);

        // Record nullifier only AFTER proof verification succeeds.
        if !seen_nullifiers.insert(verified_nf) {
            return Err(WbaError::ReplayedNullifier);
        }
        Ok(verified_nf)
    }
}

// ---------------------------------------------------------------------------
// Composed prononymous + anonymous multiple-signature verifier (Section 4.3).
// ---------------------------------------------------------------------------

/// Toy keyed MAC stand-in for a prononymous Ed25519 / ML-DSA operator signature in tests.
/// Production deployments use standard RFC 9421 asymmetric algorithms (e.g., Ed25519, ML-DSA).
fn demo_operator_sign(secret: &[u8; 32], sig_base: &str) -> [u8; 32] {
    let mut buf = Vec::with_capacity(64 + sig_base.len());
    buf.extend_from_slice(b"demo-wba-operator-sig-v0:");
    buf.extend_from_slice(secret);
    buf.extend_from_slice(sig_base.as_bytes());
    sha256(&buf)
}

/// Enforce `draft-ietf-webbotauth-httpsig-protocol` multiple-signature composition rules:
/// if an outer signature covers `"signature";key=<inner>`, it MUST also cover
/// `"signature-input";key=<inner>` and every component identifier listed in `<inner>`.
fn validate_outer_covers_inner(
    outer: &SignatureParams,
    inner_label: &str,
    inner: &SignatureParams,
) -> Result<(), WbaError> {
    let covers_inner_sig = outer.components.contains(&ComponentId::dict_member("signature", inner_label));
    if !covers_inner_sig {
        return Ok(());
    }
    if !outer.components.contains(&ComponentId::dict_member("signature-input", inner_label)) {
        return Err(WbaError::InvalidOuterComposition("outer covers inner signature without signature-input"));
    }
    for comp in &inner.components {
        if !outer.components.contains(comp) {
            return Err(WbaError::InvalidOuterComposition(
                "outer covers inner signature without covering union of inner components",
            ));
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[test]
fn rfc_primitives_kats() {
    // NIST FIPS 180-4 SHA-256 test vectors.
    let hex = |b: &[u8]| b.iter().map(|x| format!("{x:02x}")).collect::<String>();
    assert_eq!(hex(&sha256(b"")), "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855");
    assert_eq!(hex(&sha256(b"abc")), "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad");
    assert_eq!(
        hex(&sha256(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );

    // RFC 4648 Section 10 base64 test vectors.
    for (raw, enc) in [("", ""), ("f", "Zg=="), ("fo", "Zm8="), ("foo", "Zm9v"), ("foobar", "Zm9vYmFy")] {
        assert_eq!(base64_encode(raw.as_bytes(), false), enc);
        assert_eq!(base64_decode_std(enc).unwrap(), raw.as_bytes());
    }

    // RFC 9421 Section 2.5 canonical Signature Base layout (no trailing newline).
    let mut req = HttpRequest::new("POST", "example.com", "/foo");
    req.set_header("content-type", "application/json");
    let params = SignatureParams {
        components: vec![
            ComponentId::derived_or_field("@method"),
            ComponentId::derived_or_field("@path"),
            ComponentId::derived_or_field("@authority"),
            ComponentId::derived_or_field("content-type"),
        ],
        created: 1618884473,
        expires: 1618884773,
        alg: None,
        keyid: "test-key-rsa-pss".to_string(),
        tag: TAG_WEB_BOT_AUTH.to_string(),
        nonce: None,
    };
    let expected = concat!(
        "\"@method\": POST\n",
        "\"@path\": /foo\n",
        "\"@authority\": example.com\n",
        "\"content-type\": application/json\n",
        "\"@signature-params\": (\"@method\" \"@path\" \"@authority\" \"content-type\");",
        "created=1618884473;expires=1618884773;keyid=\"test-key-rsa-pss\";tag=\"web-bot-auth\""
    );
    assert_eq!(req.signature_base(&params).unwrap(), expected);
    assert_eq!(SignatureParams::parse(&params.serialize()).unwrap(), params);
}

#[test]
fn wba_vole_ihat_end_to_end_and_security() {
    let mut rng = UnwrapErr(SysRng);
    let ctx_iss: ihat::Context = *b"epoch-2026-12-12";
    let ctx_red: ihat::Context = *b"origin.example  ";
    let max_shows: ihat::ShowCount = 2;

    // 4-anchor AnchorSet (Anchor #2 issues the client's endorsement).
    let sks: Vec<ihat::SecretKey> = (0..4).map(|_| ihat::SecretKey::generate(&mut rng)).collect();
    let pks: Vec<ihat::PublicKey> = sks.iter().map(|sk| ihat::PublicKey::new(sk.public_key().as_bytes())).collect();
    let anchors = ihat::AnchorSet::new(&pks).unwrap();
    let policy = IhatPolicy::new(&pks, &anchors, ctx_iss, ctx_red, max_shows, None);

    // Issuance (out-of-band Anchor <-> Client).
    let (pending, issue_req) = ihat::issue_request(&ctx_iss, &mut rng);
    let issue_resp = ihat::issue_response(&sks[2], &issue_req, &ctx_iss).unwrap();
    let token = pending.finalize_issue(&pks[2], &issue_resp).unwrap();

    // Request 0 (show_index = 0) with Content-Digest covered.
    let mut req0 = HttpRequest::new("POST", "origin.example.com", "/api/query");
    req0.set_body_with_content_digest(br#"{"q":"mole"}"#.to_vec());
    let covered = vec![
        ComponentId::derived_or_field("@authority"),
        ComponentId::derived_or_field("@method"),
        ComponentId::derived_or_field("@path"),
        ComponentId::derived_or_field("content-digest"),
    ];
    let created = 1765500000;
    let expires = 1765500300;
    let now = 1765500050;
    policy.sign_request(&mut req0, "anon", &token, 0, covered, created, expires, &mut rng).unwrap();

    assert_eq!(ihat::redeem_request_bytes(pks.len()), 12379);
    assert_eq!(req0.format_signature_header().len(), 16515);

    let mut seen = HashSet::new();
    let mut verify_calls = 0usize;

    // Request substitution attacks fail verification and MUST NOT pollute the nullifier store.
    for mutate in [
        (|r: &mut HttpRequest| r.path = "/api/admin".to_string()) as fn(&mut HttpRequest),
        |r| r.method = "DELETE".to_string(),
        |r| r.authority = "other.example.com".to_string(),
        |r| r.set_body_with_content_digest(br#"{"q":"evil"}"#.to_vec()),
    ] {
        let mut tampered = req0.clone();
        mutate(&mut tampered);
        assert_eq!(
            policy.verify_request(&tampered, "anon", now, true, &mut seen, &mut verify_calls),
            Err(WbaError::InvalidProof)
        );
        assert!(seen.is_empty(), "failed verification must not record nullifier");
    }

    // Expired timestamp rejected BEFORE paying VOLEitH verification CPU.
    let calls_before = verify_calls;
    assert_eq!(
        policy.verify_request(&req0, "anon", expires + 1, true, &mut seen, &mut verify_calls),
        Err(WbaError::ExpiredOrNotYetValid)
    );
    assert_eq!(verify_calls, calls_before);

    // Valid verification succeeds and records nullifier.
    let nf0 = policy.verify_request(&req0, "anon", now, true, &mut seen, &mut verify_calls).unwrap();
    assert_eq!(verify_calls, calls_before + 1);
    assert!(seen.contains(&nf0));

    // Replaying req0 is rejected on the pre-verification fast path (0 additional ZK verifications).
    let calls_after_accept = verify_calls;
    assert_eq!(
        policy.verify_request(&req0, "anon", now, true, &mut seen, &mut verify_calls),
        Err(WbaError::ReplayedNullifier)
    );
    assert_eq!(verify_calls, calls_after_accept, "replay must be caught before VOLEitH verify");

    // Second show (show_index = 1) produces a distinct unlinkable nullifier and verifies cleanly.
    let mut req1 = HttpRequest::new("GET", "origin.example.com", "/articles/latest");
    policy
        .sign_request(
            &mut req1,
            "anon",
            &token,
            1,
            vec![
                ComponentId::derived_or_field("@authority"),
                ComponentId::derived_or_field("@method"),
                ComponentId::derived_or_field("@path"),
            ],
            created,
            expires,
            &mut rng,
        )
        .unwrap();
    let nf1 = policy.verify_request(&req1, "anon", now, false, &mut seen, &mut verify_calls).unwrap();
    assert_ne!(nf0, nf1);

    // Cohort-wide Signature-Agent discovery mode (Section 4.2 option 2).
    let cohort_policy = IhatPolicy::new(
        &pks,
        &anchors,
        ctx_iss,
        ctx_red,
        max_shows,
        Some("https://cohort.example/.well-known/mole-anchor-set"),
    );
    let mut req_cohort = HttpRequest::new("GET", "origin.example.com", "/public");
    cohort_policy
        .sign_request(
            &mut req_cohort,
            "anon",
            &token,
            0,
            vec![ComponentId::derived_or_field("@authority")],
            created,
            expires,
            &mut rng,
        )
        .unwrap();
    let mut cohort_seen = HashSet::new();
    let mut cohort_calls = 0usize;
    assert!(cohort_policy.verify_request(&req_cohort, "anon", now, false, &mut cohort_seen, &mut cohort_calls).is_ok());

    // Tampering cohort Signature-Agent URL fails verification.
    let mut bad_cohort = req_cohort.clone();
    bad_cohort.set_signature_agent("anon", "https://evil.example/.well-known/mole-anchor-set");
    cohort_seen.clear();
    assert_eq!(
        cohort_policy.verify_request(&bad_cohort, "anon", now, false, &mut cohort_seen, &mut cohort_calls),
        Err(WbaError::UnknownKeyId)
    );
}

#[test]
fn wba_ihat_bootstraps_mole_act_credential() {
    let mut rng = UnwrapErr(SysRng);

    // 1. Setup AnchorSet (IHAT endorsement) and Moderator (ACT credentials).
    let ihat_ctx_iss: ihat::Context = *b"anchor-2026-12  ";
    let ihat_ctx_red: ihat::Context = *b"mod.example/iss ";
    let anchor_sks: Vec<ihat::SecretKey> = (0..3).map(|_| ihat::SecretKey::generate(&mut rng)).collect();
    let anchor_pks: Vec<ihat::PublicKey> =
        anchor_sks.iter().map(|sk| ihat::PublicKey::new(sk.public_key().as_bytes())).collect();
    let anchors = ihat::AnchorSet::new(&anchor_pks).unwrap();
    let ihat_policy = IhatPolicy::new(&anchor_pks, &anchors, ihat_ctx_iss, ihat_ctx_red, 1, None);

    let (pend_ihat, ireq) = ihat::issue_request(&ihat_ctx_iss, &mut rng);
    let iresp = ihat::issue_response(&anchor_sks[1], &ireq, &ihat_ctx_iss).unwrap();
    let endorsement = pend_ihat.finalize_issue(&anchor_pks[1], &iresp).unwrap();

    let act_ctx_iss: act::Context = *b"mod-credits-2026";
    let act_sk = act::SecretKey::generate(&mut rng);
    let act_pk = act::PublicKey::new(act_sk.public_key().as_bytes());
    let initial_credits: act::Credits = 100;

    // 2. Bridge request: POST /mole/issue carries MOLE ACT IssueRequest in body, authenticated
    //    by a VOLE-IHAT RFC 9421 HTTP Message Signature covering Content-Digest.
    let (pending_act, act_issue_req) = act::issue_request(initial_credits, &act_ctx_iss, &mut rng).unwrap();
    let mut bootstrap_req = HttpRequest::new("POST", "moderator.example.com", "/mole/issue");
    bootstrap_req.set_body_with_content_digest(act_issue_req);

    let created = 1765500000;
    let expires = 1765500300;
    let now = 1765500010;
    ihat_policy
        .sign_request(
            &mut bootstrap_req,
            "anon",
            &endorsement,
            0,
            vec![
                ComponentId::derived_or_field("@authority"),
                ComponentId::derived_or_field("@method"),
                ComponentId::derived_or_field("@path"),
                ComponentId::derived_or_field("content-digest"),
            ],
            created,
            expires,
            &mut rng,
        )
        .unwrap();

    let mut ihat_seen = HashSet::new();
    let mut verify_calls = 0usize;

    // Body substitution attack A: attacker swaps body without updating Content-Digest -> caught
    // before paying VOLEitH verification CPU.
    let (_, attacker_act_req) = act::issue_request(initial_credits, &act_ctx_iss, &mut rng).unwrap();
    let mut swapped_raw = bootstrap_req.clone();
    swapped_raw.body = attacker_act_req.clone();
    assert_eq!(
        ihat_policy.verify_request(&swapped_raw, "anon", now, true, &mut ihat_seen, &mut verify_calls),
        Err(WbaError::ContentDigestMismatch)
    );
    assert_eq!(verify_calls, 0);

    // Body substitution attack B: attacker also recomputes Content-Digest -> IHAT proof fails
    // because challenge_digest commits to the original Content-Digest.
    let mut swapped_rehashed = bootstrap_req.clone();
    swapped_rehashed.set_body_with_content_digest(attacker_act_req);
    assert_eq!(
        ihat_policy.verify_request(&swapped_rehashed, "anon", now, true, &mut ihat_seen, &mut verify_calls),
        Err(WbaError::InvalidProof)
    );
    assert_eq!(verify_calls, 1);
    assert!(ihat_seen.is_empty());

    // 3. Legitimate Moderator verifies the WBA IHAT signature and issues the MOLE ACT credential.
    let ihat_nf =
        ihat_policy.verify_request(&bootstrap_req, "anon", now, true, &mut ihat_seen, &mut verify_calls).unwrap();
    assert_eq!(verify_calls, 2);
    assert!(ihat_seen.contains(&ihat_nf));
    let act_issue_resp = act::issue_response(&act_sk, &bootstrap_req.body, initial_credits, &act_ctx_iss).unwrap();

    // Replaying the bootstrap POST is blocked on the pre-verification fast path (0 extra ZK calls).
    assert_eq!(
        ihat_policy.verify_request(&bootstrap_req, "anon", now, true, &mut ihat_seen, &mut verify_calls),
        Err(WbaError::ReplayedNullifier)
    );
    assert_eq!(verify_calls, 2);

    // 4. Client finalizes the ACT credential and speaks MOLE natively thereafter (no WBA headers).
    let act_token = pending_act.finalize_issue(&act_pk, &act_issue_resp).unwrap();
    assert_eq!(act_token.balance(), Some(100));

    let mole_challenge_digest: act::ChallengeDigest = sha256(b"native-mole-spend-challenge-1");
    let (pending_spend, spend_req) =
        act_token.spend_request(&act_pk, 30, &act_ctx_iss, &mole_challenge_digest, &mut rng).unwrap();
    let spend_res = act::spend_response(&act_sk, &spend_req, &act_ctx_iss, &mole_challenge_digest, 5).unwrap();
    assert_eq!(spend_res.d, 30);
    let next_token = pending_spend.finalize_spend(&act_pk, &spend_res.response).unwrap();
    assert_eq!(next_token.balance(), Some(75));
}

#[test]
fn wba_composed_prononymous_and_anonymous_signatures() {
    let mut rng = UnwrapErr(SysRng);
    let ctx_iss: ihat::Context = *b"user-epoch-2026 ";
    let ctx_red: ihat::Context = *b"shop.example.com";

    // Inner anonymous user credential (VOLE-IHAT, no per-user Signature-Agent).
    let sks: Vec<ihat::SecretKey> = (0..2).map(|_| ihat::SecretKey::generate(&mut rng)).collect();
    let pks: Vec<ihat::PublicKey> = sks.iter().map(|sk| ihat::PublicKey::new(sk.public_key().as_bytes())).collect();
    let anchors = ihat::AnchorSet::new(&pks).unwrap();
    let ihat_policy = IhatPolicy::new(&pks, &anchors, ctx_iss, ctx_red, 1, None);

    let (pend, ireq) = ihat::issue_request(&ctx_iss, &mut rng);
    let iresp = ihat::issue_response(&sks[0], &ireq, &ctx_iss).unwrap();
    let user_token = pend.finalize_issue(&pks[0], &iresp).unwrap();

    let created = 1765500000;
    let expires = 1765500300;
    let now = 1765500020;

    let mut req = HttpRequest::new("GET", "shop.example.com", "/items/42");
    let user_covered = vec![
        ComponentId::derived_or_field("@authority"),
        ComponentId::derived_or_field("@method"),
        ComponentId::derived_or_field("@path"),
    ];
    ihat_policy
        .sign_request(&mut req, "user", &user_token, 0, user_covered.clone(), created, expires, &mut rng)
        .unwrap();

    // Outer prononymous platform signature with its own Signature-Agent directory URL,
    // covering signature-agent;key="platform", signature;key="user", signature-input;key="user",
    // AND the union of `user`'s covered components.
    let platform_secret = [0x42u8; 32];
    let platform_url = "https://agent-platform.example/.well-known/http-message-signatures-directory";
    let platform_keyid = "platform-key-thumbprint-v1";
    req.set_signature_agent("platform", platform_url);

    let mut platform_covered = user_covered.clone();
    platform_covered.push(ComponentId::dict_member("signature-agent", "platform"));
    platform_covered.push(ComponentId::dict_member("signature", "user"));
    platform_covered.push(ComponentId::dict_member("signature-input", "user"));

    let platform_params = SignatureParams {
        components: platform_covered,
        created,
        expires,
        alg: Some(ALG_DEMO_OPERATOR.to_string()),
        keyid: platform_keyid.to_string(),
        tag: TAG_WEB_BOT_AUTH.to_string(),
        nonce: None,
    };
    let platform_base = req.signature_base(&platform_params).unwrap();
    let platform_sig = demo_operator_sign(&platform_secret, &platform_base);
    req.attach_signature("platform", &platform_params, &platform_sig);

    // Verify both signatures independently AND validate union-of-components composition.
    let (parsed_user_params, _) = req.parse_signature("user").unwrap();
    let (parsed_platform_params, parsed_platform_sig) = req.parse_signature("platform").unwrap();
    assert_eq!(parsed_platform_params.tag, TAG_WEB_BOT_AUTH);
    assert_eq!(parsed_platform_params.keyid, platform_keyid);
    assert!(!req.signature_agent.contains_key("user"), "anonymous user signature must not carry Signature-Agent");
    assert_eq!(req.signature_agent.get("platform").map(String::as_str), Some(format!("\"{platform_url}\"").as_str()));

    validate_outer_covers_inner(&parsed_platform_params, "user", &parsed_user_params).unwrap();
    let recomputed_platform_sig =
        demo_operator_sign(&platform_secret, &req.signature_base(&parsed_platform_params).unwrap());
    assert_eq!(parsed_platform_sig.as_slice(), &recomputed_platform_sig);

    let mut seen = HashSet::new();
    let mut verify_calls = 0usize;
    ihat_policy.verify_request(&req, "user", now, false, &mut seen, &mut verify_calls).unwrap();
    assert_eq!(verify_calls, 1);

    // Negative check: omitting an inner covered component (`@path`) from the outer signature
    // violates the union-of-components rule and MUST be rejected.
    let mut bad_outer = parsed_platform_params.clone();
    bad_outer.components.retain(|c| c.name != "@path");
    assert!(matches!(
        validate_outer_covers_inner(&bad_outer, "user", &parsed_user_params),
        Err(WbaError::InvalidOuterComposition(_))
    ));

    // Negative check: omitting `signature-input;key="user"` while covering `signature;key="user"`
    // MUST also be rejected.
    let mut bad_outer_no_input = parsed_platform_params;
    bad_outer_no_input.components.retain(|c| !(c.name == "signature-input" && c.key.as_deref() == Some("user")));
    assert!(matches!(
        validate_outer_covers_inner(&bad_outer_no_input, "user", &parsed_user_params),
        Err(WbaError::InvalidOuterComposition(_))
    ));

    let sig_input_hdr = req.format_signature_input_header();
    assert!(sig_input_hdr.contains("platform=(") && sig_input_hdr.contains("user=("));
}
