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

//! The witness holds a single intermediate state after round 7 (`s7`, 100 bytes):
//!
//! ```text
//! s0 ──[R_0..R_3 (deg 16)]──▶  meet before chi_4  ◀──[R_6^-1..R_4^-1 (deg 27)]── s7
//!                                                                                │
//!                                         out (n_out bits, deg 32) ◀──[R_7..R_11]┘
//! ```
//!
//! Constraints are
//!
//!   R_3(R_2(R_1(R_0(s0)))) = R_4^-1(R_5^-1(R_6^-1(s7)))   (degree 16 vs 27)
//!   out = R_11(R_10(R_9(R_8(R_7(s7)))))                   (degree 32, first n_out bits only)
//!
//! meeting just before chi of round 4. Putting the single degree-32 round at R_11 restricts the
//! most expensive 16x16 polynomial products to the `n_out` output bits rather than all 800 bits.
//!

use super::*;

impl Params<32> for Small {
    const COMMITTED_STATES: &'static [usize] = &[7];
    const QS_DEGREE: usize = 32;

    fn qs_keccak<Q: Qs>(q: &mut Q, state: &[Q::Bit<1>], wit_off: usize, n_out: usize) -> Vec<Q::Bit<32>> {
        // Segment 0: 4 forward (degree 16), 3 backward (degree 27).
        let s7 = load_state(q, 8 * wit_off);
        {
            let f1 = round::<Q, 1, 2>(q, state, 0, STATE_BITS);
            let f2 = round::<Q, 2, 4>(q, &f1, 1, STATE_BITS);
            let f3 = round::<Q, 4, 8>(q, &f2, 2, STATE_BITS);
            let f4 = round::<Q, 8, 16>(q, &f3, 3, STATE_BITS);
            let bwd = backward3(q, &s7, Self::COMMITTED_STATES[0]);
            meet::<Q, 16, 27>(q, &f4, &bwd);
        }
        // Segment 1: 5 forward (degree 32, final round only for the first n_out bits).
        let f1 = round::<Q, 1, 2>(q, &s7, 7, STATE_BITS);
        let f2 = round::<Q, 2, 4>(q, &f1, 8, STATE_BITS);
        let f3 = round::<Q, 4, 8>(q, &f2, 9, STATE_BITS);
        let f4 = round::<Q, 8, 16>(q, &f3, 10, STATE_BITS);
        round::<Q, 16, 32>(q, &f4, 11, n_out)
    }
}
