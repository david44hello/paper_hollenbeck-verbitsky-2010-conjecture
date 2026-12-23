# The Hollenbeck–Verbitsky (2010) conjecture is false

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v8  
**Permanent record:** https://mathpreprints.org/LCTMJ.LJJIH  
**Preprint (Zenodo, v8):** https://doi.org/10.5281/zenodo.25551574  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.23728902

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_hollenbeck-verbitsky-2010-conjecture/tree/v5.73/lean (checked with `lake comparator` using `nanoda` 0.4.32; registered on Palomar at https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000060&version=1 ). 3 of 9 checked statements are proved unconditionally (Lemma 2, Proposition 5 without its values at p = 3/2, with Remark 6, and the enclosure in Proposition 7), and 6 (Theorems A and B, Propositions 4 and 14, Corollary 9, and the violation in Proposition 8) are proved from the value of one integral that the programs of this paper enclose, for Proposition 8, and, for the other five, from Cole's theorem in the form of Theorem 2.1 of Hollenbeck, Kalton, and Verbitsky, the only input of Theorem A, Proposition 4, and Corollary 9, from the bounds of Hollenbeck and Verbitsky and of Melentijević and Marković, for Proposition 14 and Theorem B, and from Equation 37 of Melentijević and Equation 2 of Jaguzović, for the threshold in Theorem B, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Lemmas 1 and 3, Propositions 10, 11, and 13, and the certified bounds for s₀(p) are not formalized as stated.

The companion library at tag `v5.73` also proves the upper failure points of Proposition 10 and reductions for Propositions 11 and 13.

## What is in this repository

- **[paper/](paper/)** — the preprint, `Goel_Hollenbeck_Verbitsky_conjecture_false_v8.pdf` (14 pages).
- **[tex/](tex/)** — its LaTeX source, `Goel_Hollenbeck_Verbitsky_conjecture_false_v8.tex` (one file).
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
- **`v8`** — [`timestamps/v8/TIMESTAMP_PROOF.md`](timestamps/v8/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v8/SHA256SUMS.txt`](timestamps/v8/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 04:20:47 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981275** (`2026-12-23 04:34:38 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
