/* Seeded phases of the power-of-2 game.  usage: phase q c X0 N onS
   For x <= X0 the outcome is set by fiat: losing iff x = c mod q (and x a position).
   Beyond X0 the game rule decides.  onS=1: positions are the squarefree numbers; onS=0: all n >= 1. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc, char **argv) {
    long q = atol(argv[1]), c = atol(argv[2]), X0 = atol(argv[3]), N = atol(argv[4]); int onS = atoi(argv[5]);
    unsigned char *sf = malloc(N + 1), *lose = calloc(N + 1, 1);
    memset(sf, 1, N + 1); sf[0] = 0;
    if (onS) for (long p = 2; p * p <= N; p++) for (long m = p * p; m <= N; m += p * p) sf[m] = 0;
    for (long x = 1; x <= N; x++) {
        if (!sf[x]) continue;
        if (x <= X0) { lose[x] = (x % q == c); continue; }
        int win = 0;
        for (long d = 1; d < x; d <<= 1) if (lose[x - d]) { win = 1; break; }
        lose[x] = !win;
    }
    for (long a = X0 > 0 ? X0 : 1; a < N; a *= 10) {
        long b = a * 10 > N ? N : a * 10, s = 0, l = 0, lq = 0, l3 = 0;
        for (long x = a; x < b; x++) { s += sf[x]; if (lose[x]) { l++; lq += (x % q == c); l3 += (x % 3 == 1); } }
        printf("q=%ld c=%ld X0=%ld %s [%ld,%ld): share=%.5f in-seed-class=%.4f in-class-1-mod-3=%.4f\n",
               q, c, X0, onS ? "S" : "N", a, b, (double)l / s, l ? (double)lq / l : 0, l ? (double)l3 / l : 0);
    }
    return 0;
}
