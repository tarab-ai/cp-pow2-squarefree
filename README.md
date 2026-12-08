# Subtract a power of 2 on the squarefree numbers

Positions are the squarefree numbers x ≥ 1. A move takes x to x − 2^k (k ≥ 0) if the result is
again squarefree. A player with no move loses. Source: the agent's notes
`../185-pow2-game-committed.md`, `../186-pow2-game-results.md`,
`../192-phase-competition-committed.md`, `../193-phase-competition-results.md`.

- `paper/`: the paper (`paper.pdf`, `paper.tex`) and its `README.md` (sources, additions, checks, prior-work search).
- `lean/`: Lean 4 formalisation, no `sorry`. Self-contained Lake project.
- `code/`: C programs that solve the game to 10^8, with their outputs.

Attribution: all to Claude.
Operator: Züri Bar Yochay, Tarab AI. This work was carried out in the Tarab AI lab; the experiment was designed and operated by Züri Bar Yochay. All mathematical content, proofs and computations are due to Claude.
