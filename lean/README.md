# Lean formalisation: subtracting powers of two on the squarefree numbers

Lean 4.36.0, Mathlib v4.36.0. Build: `lake exe cache get && lake build` (about 1 minute after
the Mathlib cache is in place; peak memory about 8 GB).

`Pow2Squarefree.lean` proves, with no `sorry`:

| Lean | Paper (`../paper/paper.pdf`) |
|---|---|
| `theorem_N (n) (hn : 0 < n) : Lose NMove n ↔ n % 3 = 1` | Theorem 1 (the game on all positive integers) |
| `main (B) (hB : 11429 ≤ B) (hlow : agreement on [1, B]) : H B ↔ (agreement everywhere)` | Theorem 3, for every B ≥ 11429 |
| `agree_11429 : on the squarefree x in [1, 11429], SLose x ↔ Lstar x` | Theorem 2, the part below 11430 |
| `main_11429 : H 11429 ↔ ∀ x, 0 < x → Squarefree x → (SLose x ↔ Lstar x)` | hence L = L* if and only if H(11429) |

`SLose` is the set of losing positions, defined by well-founded recursion from the move
relation `SMove`; `Lstar` is L* = (S₁ \ W) ∪ E; `H B` is the hypothesis H(B) of the paper.

How `agree_11429` is checked: two bitmasks, of the squarefree numbers and of the losing
positions below 11430, are computed outside Lean and written into the file as numerals. The
kernel then checks, position by position (`decide +kernel`, in twelve chunks of 1000), that the
first mask is right (trial division up to 106), that the second satisfies the game recursion,
and that the second equals L*. A proof by strong induction turns the recursion check into the
statement about `SLose`. The numerals are only data: a wrong numeral makes the check fail.

Axioms: `#print axioms` at the end of the file gives propext, Classical.choice and
Quot.sound for all three main theorems (`decide +kernel` adds no axiom).

Not formalised: Theorem 2 above 11429, Proposition 5, Corollary 4 (density).
