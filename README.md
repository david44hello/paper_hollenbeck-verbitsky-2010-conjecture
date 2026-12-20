# The Hollenbeck–Verbitsky (2010) conjecture is false

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Release:** `v7` (December 20, 2026; 14 pages — Page-1 Lean verification summary update, mathematics and Lean source unchanged; first version October 30, 2026)

## Preprint and Persistent Identifiers

- **Preprint PDF (14 pages, `v7`):** [paper/Goel_Hollenbeck_Verbitsky_conjecture_false.pdf](paper/Goel_Hollenbeck_Verbitsky_conjecture_false.pdf) (MD5 `89d370f8463dc97fc97ddb64e3b585e2`)
- **Public LaTeX source (single file, Figure 1 inlined, `v7`):** [tex/main.tex](tex/main.tex) (MD5 `f704a670283b65c8bd4f62f3749080a3`)
- **Zenodo (`v7`):** https://doi.org/10.5281/zenodo.25459319
- **Zenodo (all versions / concept DOI):** https://doi.org/10.5281/zenodo.23728902
- **Timestamp proofs:** [`timestamps/` on `main`](https://github.com/david44hello/paper_hollenbeck-verbitsky-2010-conjecture/tree/main/timestamps)

## Lean 4 Formalization, Palomar Registration & Programs

- **Palomar Registry Entry (`PALOMAR-2026-12-06-000060`, version 1):** https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000060&version=1
  - Checked with `lake comparator` using `nanoda 0.4.32` at immutable tag [`v5.73/lean`](https://github.com/david44hello/paper_hollenbeck-verbitsky-2010-conjecture/tree/v5.73/lean) (annotated tag `v5.73`, branch `palomar/v5.73`): the 9 compared declarations on tag `v5.73` prove Theorems A and B, Lemma 2, Propositions 4, 5, 7, and 14, Corollary 9, and the violation implication of Proposition 8 (given the computer enclosure condition) from Lean's three standard axioms with zero custom axioms plus five cited results passed as explicit hypotheses (Cole's theorem as in Hollenbeck–Kalton–Verbitsky, the Riesz projection bound, Melentijević (37), Jaguzović (2), and the Melentijević–Marković lower bound).
  - The companion library also proves the upper failure points of Proposition 10 and reductions for Propositions 11 and 13.
  - The explicit numerical quadrature enclosure for Proposition 8, the six certified numerical lower bounds for `s_0(p)` in Proposition 10, and exploratory linear-programming computations are computer checks recorded in [`programs/`](programs/) and lie outside independent Lean certification.
- **[lean/](lean/)** — the Lean 4 formalization on `main` (`v5.72` snapshot; see tag `v5.73` above for the Palomar-registered formalization).
- **[programs/](programs/)** — the paper's programs and their logs. Click it to see which statement each one checks and how to run it.
- **`SHA256SUMS`** — SHA-256 checksums for repository files (excluding `timestamps/`).

## License

- Preprint manuscript (PDF and LaTeX source under `paper/` and `tex/`): Copyright (C) Dave Goel 2026–present. All rights reserved.
- Lean 4 formalization and programs (`lean/`, `programs/`): Copyright (C) Dave Goel 2026–present. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v7`** — [`timestamps/v7/TIMESTAMP_PROOF.md`](timestamps/v7/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v7/SHA256SUMS.txt`](timestamps/v7/SHA256SUMS.txt) (105 files: PDF, source archive, lean/) | RFC 3161 (DigiCert): `2026-12-20 18:43:48 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980968** (`2026-12-20 18:49:28 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
