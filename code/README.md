# Code

Written for the paper, independently of the agent's Python programs (`../../code/pow2game*.py`).
Build: `cc -O2 -o pow2 pow2.c` (same for `routes.c`, `phase.c`). Each needs about 2N bytes of memory.

| Program | Run | Output | Used for |
|---|---|---|---|
| `pow2.c` | `./pow2 100000000` | `pow2_1e8.out` | Theorem 2: the 84 exceptions E (max 11429), the 889 spoiled numbers (max 67,111,297, all of the form e + 2^k), shares by decade |
| `routes.c` | `./routes 100000000` | `routes_1e8.out` | first losing positions; Proposition 5 (minimum and mean number of routes per decade, x > 11429) |
| `phase.c` | `./phase q c X0 N onS` | `phase_S_1e8.out` (onS=1), `phase_N_1e8.out` (onS=0) | Section 4: seeded patterns, q c X0 = 3 0 10^4; 5 0 10^4; 5 1 10^4, 10^5, 10^6; 11 0 10^4; N = 10^8 |

All runs: 2026-12-08, cloud container.
