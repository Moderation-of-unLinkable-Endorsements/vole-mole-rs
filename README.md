# vole-mole

Post-quantum anonymous credentials for MOLE, built from the [MAYO] signature
scheme and the VOLE-in-the-Head (VOLEitH) proof system of [FAEST].

> [!NOTE]
> This is the `poc` branch, a prototype that swaps UOV for MAYO_2 (NIST Round 3)
> to inform the discussion of whether to make the switch. Unlike MAYO, the linear
> term Lambda is derived from the public key rather than from the target, since
> the targets are hidden in zero-knowledge proofs. See `src/mayo` and
> `src/circuit/mayo.rs`.

- [`ihat`](src/ihat): [VOLE-IHAT], an issuer-hiding anonymous token, used as a
  MOLE Endorsement.
 
- [`act`](src/act): [VOLE-ACT], an anonymous credit token, used as a MOLE
  Credential.
 
- [`blind_sign`](src/blind_sign): the [PoMFRIT] blind  signature, a building
  block for Privacy Pass or a simple MOLE Credential.

> [!WARNING]
> This software is under development and we are working on a security analysis.
> Expect breaking changes in the mean time.

## Performance

Each protocol uses a 2,928-byte MAYO verification key. `Party` is who runs the
step, `Sends` is how many bytes that party sends, and `Time` is the step's
runtime. `N` is the number of Anchors in the Anchor Set during VOLE-IHAT
redemption. Timings were measured on an Apple M1 Pro with `cargo bench --bench protocols`.

### Default parameters

The VOLEitH proofs use the FAEST-EM-128f parameters, which favor speed over
proof size. VOLE-IHAT and VOLE-ACT use the `Small` Keccak-p[800, 12] circuit.

| Protocol  | Step                      | Party     | Sends   | Time     |
| --------- | ------------------------- | --------- | ------- | -------- |
| PoMFRIT   | `issue_request`           | Client    | 32 B    | 0.35 ms  |
|           | `issue_response`          | Issuer    | 215 B   | 0.127 ms |
|           | `finalize_issue`          | Client    | 7022 B  | 0.24 ms  |
|           | `verify`                  | Verifier  | —       | 0.37 ms  |
| VOLE-IHAT | `issue_request`           | Client    | 32 B    | 594 ns   |
|           | `issue_response`          | Anchor    | 231 B   | 0.126 ms |
|           | `finalize_issue`          | Client    | —       | 0.062 ms |
|           | `redeem_request` (N = 1)  | Client    | 14256 B | 2.77 ms  |
|           | `redeem_request` (N = 8)  | Client    | 14256 B | 3.94 ms  |
|           | `redeem_request` (N = 64) | Client    | 14375 B | 13.3 ms  |
|           | `finalize_redeem` (N = 1) | Moderator | —       | 0.801 ms |
|           | `finalize_redeem` (N = 8) | Moderator | —       | 1.17 ms  |
|           | `finalize_redeem` (N = 64)| Moderator | —       | 4.27 ms  |
| VOLE-ACT  | `issue_request`           | Client    | 32 B    | 604 ns   |
|           | `issue_response`          | Moderator | 239 B   | 0.127 ms |
|           | `finalize_issue`          | Client    | —       | 0.062 ms |
|           | `spend_request`           | Client    | 15333 B | 2.94 ms  |
|           | `verify_spend`            | Moderator | —       | 0.859 ms |
|           | `issue_refund`            | Moderator | 239 B   | 0.128 ms |
|           | `finalize_spend`          | Client    | —       | 0.062 ms |

## License

Apache-2.0. See [LICENSE](LICENSE).

[MAYO]: https://pqmayo.org/assets/specs/mayo-round3.pdf
[FAEST]: https://faest.info
[PoMFRIT]: https://ia.cr/2026/109
[VOLE-IHAT]: https://moderation-of-unlinkable-endorsements.github.io/internet-drafts/draft-authors-mole-vole-ihat.html
[VOLE-ACT]: https://moderation-of-unlinkable-endorsements.github.io/internet-drafts/draft-authors-mole-vole-act.html
