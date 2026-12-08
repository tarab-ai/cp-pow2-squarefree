/* Per-decade minimum of the number of "good routes" for the power-of-2 game on squarefrees:
   for squarefree x not = 1 mod 3, the number of k with x - 2^k losing and = 1 mod 3. */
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
    printf("first losing positions:");
    for (long x = 1; x <= 120; x++) if (lose[x]) printf(" %ld", x);
    printf("\n");
    for (long a = 10; a < N; a *= 10) {
        long b = a * 10 > N ? N : a * 10, minr = 1000, arg = 0, c1 = 0, c2 = 0, tot = 0; double sum = 0;
        for (long x = (a > 11430 ? a : 11430); x < b; x++) if (sf[x] && x % 3 != 1) {
            int r = 0;
            for (long d = 1; d < x; d <<= 1) { long y = x - d; if (y % 3 == 1 && lose[y]) r++; }
            if (r < minr) { minr = r; arg = x; }
            c1 += (r == 1); c2 += (r == 2); tot++; sum += r;
        }
        if (tot) printf("[%ld,%ld) x>11429: n=%ld min_routes=%ld at %ld, #1-route=%ld, #2-route=%ld, mean=%.2f\n", a, b, tot, minr, arg, c1, c2, sum / tot);
    }
    return 0;
}
