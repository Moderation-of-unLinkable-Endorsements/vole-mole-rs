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

// Generate testdata/voleith_kat.txt from upstream's VOLEitH (cloudflareresearch/vole-mole,
// src/voleith.hpp). Built and run by tools/gen_voleith_kat.py; see there for usage.
//
// The vectors cover the features vole-mole adds on top of FAEST: delayed instance binding, partial
// witness binding, challenge binders, and challenge-dependent constraints. They use a toy relation,
// which src/voleith/mod.rs implements too: knowledge of a 32-byte witness w such that
// w[2k] * w[2k+1] = x[k] in GF(256) for each byte x[k] of the 16-byte instance x.

#include "voleith.hpp" // internal

#include "qs_bit.hpp"       // internal
#include "uov/circuit.hpp"  // internal

#include "test.hpp"

#include "hash.hpp"        // from faest-arch-opt
#include "parameters.hpp"  // from faest-arch-opt
#include "polynomials.hpp" // from faest-arch-opt

#include <array>
#include <cstddef>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <span>
#include <string>
#include <vector>

namespace {

constexpr size_t WITNESS_BYTES = 32;
constexpr size_t WITNESS_BITS = 8 * WITNESS_BYTES;
constexpr size_t INSTANCE_BYTES = WITNESS_BYTES / 2;
constexpr size_t QS_DEGREE = 9;
constexpr size_t NUM_CONSTRAINTS = WITNESS_BITS + 2;

constexpr faest::owf OWF_TOY =
    static_cast<faest::owf>((0x74u << 8) | 0b10'0000 /* owf_flag_witness_bits_check */);

} // namespace

template <> struct faest::OWF_CONSTANTS<faest::secpar::s128, OWF_TOY> {
    constexpr static size_t WITNESS_BITS = ::WITNESS_BITS;
    constexpr static size_t QS_DEGREE = ::QS_DEGREE;
    constexpr static bool REUSE_CRT_WITNESS = true;
    constexpr static bool valid = true;
};

namespace {

using faest::poly1;
using vole_mole::test::filled;
using vole_mole::test::to_hex;

// FAEST-EM-128f and FAEST-EM-128s, except for the OWF.
template <size_t TAU, size_t W_GRIND, size_t T_OPEN>
using ToyParams =
    faest::parameter_set<faest::secpar::s128, TAU, OWF_TOY, faest::prg::aes_ctr,
                         faest::prg::aes_ctr, faest::leaf_hash::aes_ctr, W_GRIND,
                         {faest::bavc::one_tree, T_OPEN}, true, true>;
using Toy128f = ToyParams<17, 8, 105>;
using Toy128s = ToyParams<11, 7, 103>;

constexpr std::array<uint8_t, 7> DST = {'v', 'o', 'l', 'e', 't', 'o', 'y'};
constexpr std::array<uint8_t, 4> COMBINATION_DST = {'c', 'o', 'm', 'b'};

uint8_t gf256_mul(uint8_t a, uint8_t b) {
    uint8_t r = 0;
    while (b != 0) {
        if (b & 1) {
            r ^= a;
        }
        a = static_cast<uint8_t>((a << 1) ^ ((a & 0x80) ? 0x1b : 0));
        b >>= 1;
    }
    return r;
}

template <typename P, size_t PREFIX> struct ToyRelation {
    using params = P;

    struct instance {
        std::array<uint8_t, INSTANCE_BYTES> x;
    };

    static constexpr size_t NUM_CONSTRAINTS = ::NUM_CONSTRAINTS;
    static constexpr size_t WITNESS_PREFIX_BYTES = PREFIX;
    static constexpr std::span<const uint8_t> DST = ::DST;

    static void hash_instance(faest::hash_state& hasher, const instance& inst) {
        hasher.update(inst.x);
    }

    template <typename QS>
    static void constraints(QS* qs, const instance& inst,
                            std::span<const uint8_t, P::CONSTS::QS::CHALLENGE_BYTES> chal2) {
        using poly = faest::poly_secpar<QS::secpar_v>;
        using qs_2 = faest::quicksilver_gfsecpar<QS, 2>;
        static_assert(QS::max_degree == QS_DEGREE);

        // Every witness bit is a bit.
        for (size_t i = 0; i < WITNESS_BITS; ++i) {
            vole_mole::detail::qs_add_bit_constraint(qs, qs->get_witness_bit(i));
        }

        // The products, as one random linear combination with coefficients derived from chal2.
        std::array<uint8_t, 16 * INSTANCE_BYTES> l;
        faest::hash_state hasher;
        hasher.init(QS::secpar_v);
        hasher.update(chal2);
        hasher.update(COMBINATION_DST);
        hasher.finalize(l);
        std::array<qs_2, INSTANCE_BYTES> e;
        qs_2 sum(poly1(0), qs);
        for (size_t k = 0; k < INSTANCE_BYTES; ++k) {
            const auto a = qs->load_witness_8_bits_and_combine(8 * (2 * k));
            const auto b = qs->load_witness_8_bits_and_combine(8 * (2 * k + 1));
            e[k] = a * b + qs_2(vole_mole::uov::detail::embed<QS>(inst.x[k]), qs);
            sum += poly::load(&l[16 * k]) * e[k];
        }
        qs->add_constraint(sum);

        // A degree-3 constraint: bit 17 times the first product.
        qs->add_constraint(vole_mole::detail::qs_mul<QS, 1, 2>(qs->get_witness_bit(17), e[0]));
    }
};

struct Case {
    bool delayed_instance;
    bool partial_witness;
    std::vector<uint8_t> chal1_binder;
    std::vector<uint8_t> chal2_binder;
};

template <typename R>
std::vector<uint8_t> prove(const Case& c, const typename R::instance& inst,
                           const std::array<uint8_t, WITNESS_BYTES>& w,
                           const vole_mole::detail::ProveSeed<R>& rho) {
    using namespace vole_mole::detail;
    std::vector<uint8_t> proof(PROOF_BYTES<R>);
    const std::span<uint8_t, PROOF_BYTES<R>> pf(proof);
    const witness_span<R> ws(w);
    auto pending = voleith_vole_gen<R>(pf, c.delayed_instance ? nullptr : &inst,
                                       ws.template first<WITNESS_PREFIX_BYTES<R>>(), rho,
                                       c.chal1_binder);
    voleith_prove_commit<R>(pf, inst, ws.template last<WITNESS_SUFFIX_BYTES<R>>(),
                            std::move(pending), c.chal2_binder);

    const std::span<const uint8_t, PROOF_BYTES<R>> cpf(proof);
    auto pv = voleith_vole_reconstruct<R>(cpf, c.delayed_instance ? nullptr : &inst,
                                          c.chal1_binder);
    if (!pv || !voleith_verify_commit<R>(cpf, inst, std::move(*pv), c.chal2_binder)) {
        std::cerr << "Generated proof failed verification\n";
        std::exit(1);
    }
    return proof;
}

template <typename P>
void write_cases(std::ostream& out, const char* name, const std::vector<Case>& cases) {
    for (size_t i = 0; i < cases.size(); ++i) {
        const Case& c = cases[i];
        const auto w = filled<WITNESS_BYTES>(static_cast<uint8_t>(0x20 * i + 0x11));
        const auto rho = filled<16>(static_cast<uint8_t>(0x10 * i));
        typename ToyRelation<P, WITNESS_BYTES>::instance inst;
        for (size_t k = 0; k < INSTANCE_BYTES; ++k) {
            inst.x[k] = gf256_mul(w[2 * k], w[2 * k + 1]);
        }
        const auto proof =
            c.partial_witness
                ? prove<ToyRelation<P, 16>>(c, {inst.x}, w, rho)
                : prove<ToyRelation<P, WITNESS_BYTES>>(c, inst, w, rho);
        const auto field = [&](const char* key, std::span<const uint8_t> v) {
            out << key;
            if (!v.empty()) {
                out << ' ' << to_hex(v);
            }
            out << '\n';
        };
        out << "\nparams " << name << "\ndelayed_instance " << c.delayed_instance
            << "\nwitness_prefix_bytes " << (c.partial_witness ? 16 : WITNESS_BYTES) << '\n';
        field("rho", rho);
        field("witness", w);
        field("instance", inst.x);
        field("chal1_binder", c.chal1_binder);
        field("chal2_binder", c.chal2_binder);
        field("proof", proof);
    }
}

std::vector<uint8_t> bytes(const std::string& s) { return {s.begin(), s.end()}; }

} // namespace

int main(int argc, char** argv) {
    if (argc != 2) {
        std::cerr << "Usage: gen_voleith_kat OUTPUT_FILE\n";
        return 1;
    }
    std::ofstream out(argv[1]);
    if (!out) {
        std::cerr << "Can't open " << argv[1] << '\n';
        return 1;
    }
    out << "# VOLEitH KATs, generated from cloudflareresearch/vole-mole by "
           "tools/gen_voleith_kat.py.\n"
           "# The relation is the toy relation of src/voleith/mod.rs (DST \"voletoy\"), proven "
           "with VOLE generation\n"
           "# (with the instance unless delayed_instance is 1, the first witness_prefix_bytes of "
           "the witness, and\n"
           "# chal1_binder), then commit-and-prove (with the instance, the rest of the witness, "
           "and chal2_binder).\n"
           "# Fields are hex bytes, except params, delayed_instance and witness_prefix_bytes. "
           "Empty binders have no value.\n";
    const std::vector<Case> cases = {
        {false, false, {}, {}},
        {true, false, {}, {}},
        {false, true, {}, {}},
        {false, false, bytes("chal1 binder"), bytes("a longer chal2 binder")},
        {true, true, bytes("chal1 binder"), bytes("a longer chal2 binder")},
    };
    write_cases<Toy128f>(out, "128f", cases);
    write_cases<Toy128s>(out, "128s", cases);
    out.close();
    if (!out) {
        std::cerr << "Failed to write " << argv[1] << '\n';
        return 1;
    }
}
