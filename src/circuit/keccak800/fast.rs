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

//! Two committed states (s5 and s9) keep the maximum constraint degree at nine.

use super::*;

impl Params<8> for Fast {
    const COMMITTED_STATES: &'static [usize] = &[5, 9];
    const QS_DEGREE: usize = 9;

    fn qs_keccak<Q: Qs>(q: &mut Q, state: &[Bit<Q, 1>], wit_off: usize, n_out: usize) -> Vec<Bit<Q, 8>> {
        // Segment 0: 3 forward, 2 backward.
        let s5 = load_state(q, 8 * wit_off);
        {
            let f1 = round::<Q, 1, 2>(q, state, 0, STATE_BITS);
            let f2 = round::<Q, 2, 4>(q, &f1, 1, STATE_BITS);
            let f3 = round::<Q, 4, 8>(q, &f2, 2, STATE_BITS);
            let bwd = backward2(q, &s5, Self::COMMITTED_STATES[0]);
            meet::<Q, 8, 9>(q, &f3, &bwd);
        }
        // Segment 1: 2 forward, 2 backward.
        let s9 = load_state(q, 8 * (wit_off + STATE_BYTES));
        {
            let f1 = round::<Q, 1, 2>(q, &s5, 5, STATE_BITS);
            let f2 = round::<Q, 2, 4>(q, &f1, 6, STATE_BITS);
            let bwd = backward2(q, &s9, Self::COMMITTED_STATES[1]);
            meet::<Q, 4, 9>(q, &f2, &bwd);
        }
        let f1 = round::<Q, 1, 2>(q, &s9, 9, STATE_BITS);
        let f2 = round::<Q, 2, 4>(q, &f1, 10, STATE_BITS);
        round::<Q, 4, 8>(q, &f2, 11, n_out)
    }
}
