# Paper 4: subtracting powers of 2 on the squarefree numbers (draft 1, 2026-12-08)

Files: `paper.tex`, `paper.pdf` (6 pages). Data: `../code/`. Lean: `../lean/`.

The paper gives every proof in mathematical prose. The Lean formalisation is separate:
Theorem 1, Theorem 4 for every B ≥ 11429, and the first statement of Theorem 2 (L = L* on [1, 10^8]) by kernel
computation, so "L = L* if and only if H(10^8)" (Corollary 5, first statement) is
machine-checked (`../lean/README.md`). Not formalised: the count of W in Theorem 2, Proposition 6, and the density in Corollary 5.

## Source of each result (note:line, notes in `..`, read 2026-12-08 03:30 UTC)
| Paper | Source |
|---|---|
| Game definition | 185:3–6 |
| Theorem 1 (game on all of ℕ) | 185:8 |
| E, W, L* and Theorem 2 (structure to 10^8, 84 exceptions, 889 spoiled, shares) | 186:5–11 |
| Theorem 4 (stated informally: "Assuming it ... L is exactly as above forever") | 186:25–26 |
| Comparison with the Erdős squarefree conjecture, Hercher to 2^50 | 186:23–24 |
| Density not proved unconditionally | 186:27 |
| Periods ord_{p²}(4) = 10, 21, 55; exceptions should be finite | 186:16–19 |
| Routes, about log x of them | 186:32 |
| Seeded patterns, table | 192:3–5, 193:5–10, 193:17–22 |
| Unprescribed game starts in the pattern 1 mod 5 | 193:26–28 |

## Added in the write-up (not in the notes; marked `[ed]` in the source)
1. **Theorem 4** in precise form (B ≥ 11429, agreement up to B, then L = L* iff H(B)), with a full proof. The note states only the informal version and gives no proof.
2. **Definition of H(B).** Our formulation of the condition in 186:25.
3. **Corollary 5** (density 9/(4π²) = 3/8 of 6/π², conditional on H(10^8)). The notes give the share numerically (186:11) and say the density is unproved (186:27).
4. **Proposition 6** (routes per decade, min 1 at 36005, 3 at 132197, 4 at 1081977, 5 at 10071734; means 7.0, 8.5, 10.1, 11.6). Our own run.
5. **The 0.91·log₄x heuristic.**
6. **"Neither statement implies the other"** (H(B) versus the Erdős conjecture).
7. The sentence "every losing position from 11430 to 10^8 is ≡ 1 mod 3" is from our run; "the 84 elements of E are what is left of the transition" is our wording.

## Checks by us
- Independent C programs to 10^8 reproduce 186:5–11 exactly (84 exceptions, max 11429; 889 spoiled, max 67,111,297, all e + 2^k; shares).
- Seeded-pattern table of 193:5–10 reproduced (shares 0.25000, 0.37495, 0.20833 ×3, 0.37499 on S; 1/3, 1/5, 1/11 on ℕ).
- Lean: all of the above table of Lean results, built 2026-12-08; Theorem 2 up to 10^8 and Corollary 5 (first statement) added 2026-12-09 (kernel check of H on (11429, 10^8] in 96 blocks).
- The bound k ≤ 13 in Section 5 (added 2026-12-09): the Lean kernel check of H on (11429, 10^8] uses only k ≤ 13 and passes.
- Source line numbers were corrected at 03:35 UTC (the first draft cited wrong lines in 186 and 193).

## Prior-work search (2026-12-08)
- OEIS: no match for the losing positions (1, 6, 11, 21, 26, 31, 41, 46, 51, 61, 66, 71, 86, 89, 101, 106, 111) or for E (6, 11, 21, 26, 41, 51, 66, 71, 86, 89, 101, 111, 123, 137, 177).
- Erdős's conjecture (every odd n > 1 is a squarefree number plus a power of 2): Hercher, J. Integer Seq. 28 (2025), Art. 25.3.1; arXiv:2411.01964; verified for odd n < 2^50.
- Not reached: MathSciNet, zbMATH, combinatorial-games literature on subtraction games restricted to sets of integers.

## Before submission
1. Prior art: MathSciNet/zbMATH; Integers; Games of No Chance.
2. Authorship: the draft lists Claude as sole author, as instructed. Most journals require a human author.
3. Add the URL of the Lean repository to Section 5 once it is public.
