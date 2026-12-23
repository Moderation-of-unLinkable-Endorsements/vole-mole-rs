# vole-mole

Post-quantum anonymous credentials for MOLE, built from the [UOV] signature
scheme and the VOLE-in-the-Head (VOLEitH) proof system of [FAEST].

- [`ihat`](src/ihat): [VOLE-IHAT], an issuer-hiding anonymous token, used as a
  MOLE Endorsement.
 
- [`act`](src/act): [VOLE-ACT], an anonymous credit token, used as a MOLE
  Credential.
 
- [`blind_sign`](src/blind_sign): the [PoMFRIT] blind  signature, a building
  block for Privacy Pass or a simple MOLE Credential.

- [`vrf`](src/vrf): a prototype AES-128-based VRF inspired by the Key
  Transparency "Post-Quantum Updates" thread, proved with VOLEitH.

> [!WARNING]
> This software is under development and we are working on a security analysis.
> Expect breaking changes in the mean time.

## Performance

Each protocol uses a 46,591-byte UOV verification key. `Party` is who runs the
step, `Sends` is how many bytes that party sends, and `Time` is the step's
runtime. `N` is the number of Anchors in the Anchor Set during VOLE-IHAT
redemption. Timings were measured on an Apple M1 Pro with `cargo bench --bench protocols`.

### Default parameters

The VOLEitH proofs use the FAEST-EM-128f parameters, which favor speed over
proof size. VOLE-IHAT and VOLE-ACT use the `Small` Keccak-p[800, 12] circuit.

| Protocol  | Step                      | Party     | Sends   | Time     |
| --------- | ------------------------- | --------- | ------- | -------- |
| PoMFRIT   | `issue_request`           | Client    | 45 B    | 0.30 ms  |
|           | `issue_response`          | Issuer    | 119 B   | 0.014 ms |
|           | `finalize_issue`          | Client    | 5611 B  | 0.24 ms  |
|           | `verify`                  | Verifier  | —       | 0.42 ms  |
| VOLE-IHAT | `issue_request`           | Client    | 32 B    | 617 ns   |
|           | `issue_response`          | Anchor    | 135 B   | 0.015 ms |
|           | `finalize_issue`          | Client    | —       | 0.006 ms |
|           | `redeem_request` (N = 1)  | Client    | 12624 B | 2.76 ms  |
|           | `redeem_request` (N = 8)  | Client    | 12624 B | 3.77 ms  |
|           | `redeem_request` (N = 64) | Client    | 12743 B | 12.1 ms  |
|           | `finalize_redeem` (N = 1) | Moderator | —       | 0.842 ms |
|           | `finalize_redeem` (N = 8) | Moderator | —       | 1.75 ms  |
|           | `finalize_redeem` (N = 64)| Moderator | —       | 9.26 ms  |
| VOLE-ACT  | `issue_request`           | Client    | 32 B    | 600 ns   |
|           | `issue_response`          | Moderator | 143 B   | 0.015 ms |
|           | `finalize_issue`          | Client    | —       | 0.006 ms |
|           | `spend_request`           | Client    | 13701 B | 2.83 ms  |
|           | `verify_spend`            | Moderator | —       | 0.891 ms |
|           | `issue_refund`            | Moderator | 143 B   | 0.016 ms |
|           | `finalize_spend`          | Client    | —       | 0.006 ms |

## License

Apache-2.0. See [LICENSE](LICENSE).

[UOV]: https://csrc.nist.gov/csrc/media/Projects/pqc-dig-sig/documents/UOV_Specification_R3.pdf
[FAEST]: https://faest.info
[PoMFRIT]: https://ia.cr/2026/109
[VOLE-IHAT]: https://moderation-of-unlinkable-endorsements.github.io/internet-drafts/draft-authors-mole-vole-ihat.html
[VOLE-ACT]: https://moderation-of-unlinkable-endorsements.github.io/internet-drafts/draft-authors-mole-vole-act.html
