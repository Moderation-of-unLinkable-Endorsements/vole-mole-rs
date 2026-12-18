# vole-mole

Post-quantum anonymous credentials for MOLE, built from the [UOV] signature
scheme and the VOLE-in-the-Head (VOLEitH) proof system of [FAEST].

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
| VOLE-IHAT | `issue_request`           | Client    | 6338 B  | 1.10 ms  |
|           | `issue_response`          | Anchor    | 119 B   | 0.36 ms  |
|           | `finalize_issue`          | Client    | —       | 0.006 ms |
|           | `redeem_request` (N = 1)  | Client    | 10108 B | 1.97 ms  |
|           | `redeem_request` (N = 8)  | Client    | 10108 B | 3.02 ms  |
|           | `redeem_request` (N = 64) | Client    | 10227 B | 11.5 ms  |
|           | `finalize_redeem` (N = 1) | Moderator | —       | 0.68 ms  |
|           | `finalize_redeem` (N = 8) | Moderator | —       | 1.61 ms  |
|           | `finalize_redeem` (N = 64)| Moderator | —       | 9.19 ms  |
| VOLE-ACT  | `issue_request`           | Client    | 32 B    | 597 ns   |
|           | `issue_response`          | Moderator | 127 B   | 0.014 ms |
|           | `finalize_issue`          | Client    | —       | 0.006 ms |
|           | `spend_request`           | Client    | 13837 B | 2.81 ms  |
|           | `verify_spend`            | Moderator | —       | 0.92 ms  |
|           | `issue_refund`            | Moderator | 127 B   | 0.015 ms |
|           | `finalize_spend`          | Client    | —       | 0.006 ms |

## License

Apache-2.0. See [LICENSE](LICENSE).

[UOV]: https://csrc.nist.gov/csrc/media/Projects/pqc-dig-sig/documents/UOV_Specification_R3.pdf
[FAEST]: https://faest.info
[PoMFRIT]: https://ia.cr/2026/109
[VOLE-IHAT]: https://moderation-of-unlinkable-endorsements.github.io/internet-drafts/draft-authors-mole-vole-ihat.html
[VOLE-ACT]: https://moderation-of-unlinkable-endorsements.github.io/internet-drafts/draft-authors-mole-vole-act.html
