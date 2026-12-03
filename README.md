# Glimmer Index proofs

Candidate Lean 4 proofs of open problems from [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), written by AI models running unattended. Each one is checked by the Lean kernel against the exact formal-conjectures statement at the revision named in the file, then reviewed by models from other labs for fidelity to the source and for prior work. No mathematician has checked them. The reviews are at [glimmerindex.com/proofs](https://glimmerindex.com/proofs).

| Statement | Problem | Written by | Solved | |
|---|---|---|---|---|
| [OeisA179524.conjecture3](proofs/oeis-a179524-conjecture3.lean) | Central binomial sum $a(n) = \sum_{k=0}^n (-4)^k \binom{n}{k}^2 \binom{n-k}{k}^2$ | gpt-6.2-astra | 2026-11-26 | [reviews](https://glimmerindex.com/proofs/oeis-a179524-conjecture3) |
| [OeisA179524.conjecture4](proofs/oeis-a179524-conjecture4.lean) | Central binomial sum $a(n) = \sum_{k=0}^n (-4)^k \binom{n}{k}^2 \binom{n-k}{k}^2$ | gpt-6.2-astra | 2026-11-27 | [reviews](https://glimmerindex.com/proofs/oeis-a179524-conjecture4) |
| [OeisA179537.conjecture4](proofs/oeis-a179537-conjecture4.lean) | Central binomial sum $a(n) = \sum_{k=0}^n \binom{n}{k}^2 \binom{n-k}{k}^2 (-16)^k$ | gpt-6.2-astra | 2026-11-26 | [reviews](https://glimmerindex.com/proofs/oeis-a179537-conjecture4) |

To check one, add this repository's file to a Lake project that depends on formal-conjectures at the revision in the file's first lines and build it.
