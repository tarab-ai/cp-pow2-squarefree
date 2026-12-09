# Lean formalisation: subtracting powers of two on the squarefree numbers

Lean 4.36.0, Mathlib v4.36.0. Build: `lake exe cache get && lake build`. After the Mathlib
cache is in place: `Pow2Squarefree` about 1 minute; `Pow2Range` about 6 minutes (8 modules of
kernel computation, about 40 s each, built one after another; peak memory about 11 GB).

`Pow2Squarefree.lean` proves, with no `sorry`:

| Lean | Paper (`../paper/paper.pdf`) |
|---|---|
| `theorem_N (n) (hn : 0 < n) : Lose NMove n ↔ n % 3 = 1` | Theorem 1 (the game on all positive integers) |
| `main (B) (hB : 11429 ≤ B) (hlow : agreement on [1, B]) : H B ↔ (agreement everywhere)` | Theorem 4, for every B ≥ 11429 |
| `agree_11429 : on the squarefree x in [1, 11429], SLose x ↔ Lstar x` | Theorem 2, the part below 11430 |
| `main_11429 : H 11429 ↔ ∀ x, 0 < x → Squarefree x → (SLose x ↔ Lstar x)` | hence L = L* if and only if H(11429) |

`Pow2Range.lean` (second library, imports the first) proves, with no `sorry`:

| Lean | Paper |
|---|---|
| `H_range : H holds on (11429, 10^8]` | the computation behind Theorem 2 |
| `agree_1e8 : on the squarefree x in [1, 10^8], SLose x ↔ Lstar x` | Theorem 2, first statement |
| `main_1e8 : H (10^8) ↔ ∀ x, 0 < x → Squarefree x → (SLose x ↔ Lstar x)` | Corollary 5, first statement |

`SLose` is the set of losing positions, defined by well-founded recursion from the move
relation `SMove`; `Lstar` is L* = (S₁ \ W) ∪ E; `H B` is the hypothesis H(B) of the paper.

How `agree_11429` is checked: two bitmasks, of the squarefree numbers and of the losing
positions below 11430, are computed outside Lean and written into the file as numerals. The
kernel then checks, position by position (`decide +kernel`, in twelve chunks of 1000), that the
first mask is right (trial division up to 106), that the second satisfies the game recursion,
and that the second equals L*. A proof by strong induction turns the recursion check into the
statement about `SLose`. The numerals are only data: a wrong numeral makes the check fail.

How `H_range` is checked (`Pow2Range/Mask.lean`, `Pow2Range/Blocks0.lean`–`Blocks7.lean`):
no data is stored. For each of 96 blocks [a, a + L) covering [11430, 10^8] (L = 2^20, the last
shorter), `blockOK a L 10000` computes with arithmetic on large natural numbers only, over the
window [a − 8192, a + L): the squarefree numbers (strike out the multiples of d² for d = 2, 3
and d ≡ ±1 mod 6, d ≤ 10^4, by periodic bitmasks), the numbers ≡ 1 mod 3, the sets W and E,
the mask of L*, the union of its shifts by 2^k for k < 14, and finally whether some squarefree
x ≢ 1 (mod 3) in the block is left without a move into L*. The kernel evaluates it
(`decide +kernel`). `blockOK_sound` proves that a `true` answer gives H on the block, for
a + L ≤ 10^8 + 1. `agree_of_Hrange` is the induction of `main` cut off at 10^8.

Axioms: `#print axioms` at the end of both files gives propext, Classical.choice and
Quot.sound (theorem_N: propext, Quot.sound). `decide +kernel` adds no axiom; no
`native_decide`.

Not formalised: the count of W in Theorem 2, Proposition 6, Corollary 5 (density).
