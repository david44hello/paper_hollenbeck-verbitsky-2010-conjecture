<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-06-000060](https://palomar-registry.org/entry?id=PALOMAR-2026-12-06-000060&version=1).**

The formalized main theorems are proved, given cited theorems from the literature and named external computer checks (inputs and scope exceptions listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 6, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hollenbeck-verbitsky-2010-conjecture/
<!-- LIVE-LINKS-END -->

# The Hollenbeck–Verbitsky (2010) conjecture is false — Lean 4 proof

The paper: https://doi.org/10.5281/zenodo.23728903

This folder is a Lean 4 proof of the paper's results.

## Directions to Reproduce

Install Git, Lean (https://lean-lang.org/install/), Python 3 and ripgrep, then run:

```bash
git clone https://github.com/david44hello/paper_hollenbeck-verbitsky-2010-conjecture.git
cd paper_hollenbeck-verbitsky-2010-conjecture/lean
./check.sh
```

Its last line looks like:

```
AUDIT: 150 paper claims (+ 3 Lean-only helpers, 3 retired rows). PROVED: 104, PROVED (LEAN-ONLY HELPER): 3, PROVED (RETIRED): 3, PROVED GIVEN A COMPUTER CHECK: 6, PROVED-FROM-CITED: 29, PROVED-FROM-CITED GIVEN A COMPUTER CHECK: 3, NOT PROVED (computer-checked): 7, NOT PROVED by itself; PROVED GIVEN C13c (row C13m_given_C13c; C13c is checked by computer): 1 (+ 3 box parts). Table: .../AUDIT.md
```

29 claims are proved from results that the paper cites. 17 rest on the computer checks in
[../programs/](../programs/): 9 are proved given them, and 8 are stated in Lean but not proved by themselves.
[AUDIT.md](AUDIT.md) names them, claim by claim. The logs that the Lean files name (`logs/...`) are in
[../programs/logs/](../programs/logs/).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
