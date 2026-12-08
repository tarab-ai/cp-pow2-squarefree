/* Subtract a power of 2 on the squarefree numbers: solve to N, report structure.
   Positions: squarefree x >= 1. Move: x -> x - 2^k (k >= 0), landing on a squarefree number >= 1.
   A position with no move is losing. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc, char **argv) {
    long N = argc > 1 ? atol(argv[1]) : 100000000L;
    unsigned char *sf = malloc(N + 1), *lose = calloc(N + 1, 1);
    memset(sf, 1, N + 1); sf[0] = 0;
    for (long p = 2; p * p <= N; p++) for (long m = p * p; m <= N; m += p * p) sf[m] = 0;
    for (long x = 1; x <= N; x++) {
        if (!sf[x]) continue;
        int win = 0;
        for (long d = 1; d < x; d <<= 1) if (lose[x - d]) { win = 1; break; }
        lose[x] = !win;
    }
    /* exceptions: losing, not = 1 mod 3 */
    long nE = 0, maxE = 0; long *E = malloc(100000 * sizeof(long));
    for (long x = 1; x <= N; x++) if (lose[x] && x % 3 != 1) { if (nE < 100000) E[nE] = x; nE++; maxE = x; }
    printf("N=%ld exceptions=%ld max=%ld\nE:", N, nE, maxE);
    for (long i = 0; i < nE && i < 100000; i++) printf(" %ld", E[i]);
    printf("\n");
    /* spoiled: squarefree, = 1 mod 3, winning; check each is E + 2^k */
    long nW = 0, maxW = 0, expl = 0;
    for (long x = 1; x <= N; x += 3) if (sf[x] && !lose[x]) {
        nW++; maxW = x; int ok = 0;
        for (long d = 1; d < x && !ok; d <<= 1) { long y = x - d; if (y % 3 != 1 && lose[y]) ok = 1; }
        expl += ok;
    }
    printf("spoiled class-1 winners=%ld max=%ld explained_as_E_plus_pow2=%ld\n", nW, maxW, expl);
    /* x not = 1 mod 3, squarefree, with no squarefree class-1 target at all */
    long none = 0;
    for (long x = 1; x <= N; x++) if (sf[x] && x % 3 != 1) {
        int any = 0;
        for (long d = 1; d < x && !any; d <<= 1) { long y = x - d; if (y % 3 == 1 && sf[y]) any = 1; }
        if (!any) { none++; if (none <= 10) printf("no class-1 squarefree target: %ld\n", x); }
    }
    printf("count with no class-1 squarefree target=%ld\n", none);
    /* shares by decade */
    for (long a = 1; a < N; a *= 10) {
        long b = a * 10 > N ? N : a * 10, s = 0, l = 0, l1 = 0;
        for (long x = a; x < b; x++) { s += sf[x]; l += lose[x]; if (lose[x] && x % 3 == 1) l1++; }
        printf("[%ld,%ld): squarefree=%ld losing=%ld share=%.6f inclass1=%ld\n", a, b, s, l, (double)l / s, l1);
    }
    /* Grundy-free statistic: number of class-1 squarefree targets not spoiled, minimum over x not in E beyond 11429 */
    long minroutes = 1000, argmin = 0;
    for (long x = 11430; x <= N; x++) if (sf[x] && x % 3 != 1) {
        int r = 0;
        for (long d = 1; d < x; d <<= 1) { long y = x - d; if (y % 3 == 1 && lose[y]) r++; }
        if (r < minroutes) { minroutes = r; argmin = x; }
    }
    printf("min number of losing class-1 targets over squarefree x != 1 mod 3, x > 11429: %ld at x=%ld\n", minroutes, argmin);
    return 0;
}
