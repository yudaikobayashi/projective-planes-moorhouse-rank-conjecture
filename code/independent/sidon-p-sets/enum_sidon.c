/* Independent enumeration of all Sidon sets of size p in F_p^2 that contain (0,0), (1,0), (0,1).
   Usage: enum_sidon p        (single thread, 3 <= p <= 13)
   For every set found it records: whether T = V \ (S - S) is a line through 0, whether the sum of
   the points is 0, and whether S has three collinear points.
   Points are coded as x*p + y; after the three frame points the others are chosen in increasing
   code order. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int p, P2;
static int S[16];
static unsigned char used[169];   /* used[d] = 1 if d = 0 or d is a difference of two chosen points */
static long long nodes = 0, found = 0, nonline = 0, nonzero_sum = 0, with3 = 0;

static int sub(int a, int b) {
    int x = (a / p - b / p + p) % p, y = (a % p - b % p + p) % p;
    return x * p + y;
}

/* add c to S[0..n-1] if all 2n new differences are new and distinct; return 1 on success */
static int try_add(int n, int c) {
    int i, j;
    for (i = 0; i < n; i++) {
        int d = sub(c, S[i]), e = sub(S[i], c);
        if (used[d] || used[e]) break;      /* d = 0 (c already chosen) is caught by used[0] = 1 */
        used[d] = 1; used[e] = 1;           /* d != e because d != 0 and p is odd */
    }
    if (i < n) {
        for (j = 0; j < i; j++) { used[sub(c, S[j])] = 0; used[sub(S[j], c)] = 0; }
        return 0;
    }
    return 1;
}

static void remove_pt(int n, int c) {
    int i;
    for (i = 0; i < n; i++) { used[sub(c, S[i])] = 0; used[sub(S[i], c)] = 0; }
}

static void report(void) {
    int i, j, k, sx = 0, sy = 0, tcount = 0, T[169], isline = 1, three = 0;
    found++;
    for (i = 1; i < P2; i++) if (!used[i]) T[tcount++] = i;   /* nonzero points of T */
    if (tcount != p - 1) { printf("ERROR |T| - 1 = %d\n", tcount); exit(1); }
    for (i = 1; i < tcount; i++) {
        int det = (T[i] / p) * (T[0] % p) - (T[i] % p) * (T[0] / p);
        if (det % p != 0) isline = 0;
    }
    for (i = 0; i < p; i++) { sx += S[i] / p; sy += S[i] % p; }
    for (i = 0; i < p && !three; i++) for (j = i + 1; j < p && !three; j++) for (k = j + 1; k < p; k++) {
        int ax = S[j] / p - S[i] / p, ay = S[j] % p - S[i] % p;
        int bx = S[k] / p - S[i] / p, by = S[k] % p - S[i] % p;
        if ((ax * by - ay * bx) % p == 0) { three = 1; break; }
    }
    if (!isline) nonline++;
    if (sx % p || sy % p) nonzero_sum++;
    if (three) with3++;
}

static void dfs(int n, int start) {
    int c;
    nodes++;
    if (n == p) { report(); return; }
    for (c = start; c <= P2 - (p - n); c++) {
        if (try_add(n, c)) {
            S[n] = c;
            dfs(n + 1, c + 1);
            remove_pt(n, c);
        }
    }
}

int main(int argc, char **argv) {
    if (argc < 2) { printf("usage: enum_sidon p\n"); return 1; }
    p = atoi(argv[1]); P2 = p * p;
    if (p < 3 || p > 13) { printf("p out of range\n"); return 1; }
    memset(used, 0, sizeof used);
    used[0] = 1;
    S[0] = 0;                                  /* (0,0) */
    if (!try_add(1, 1)) return 1; S[1] = 1;    /* (0,1) */
    if (!try_add(2, p)) return 1; S[2] = p;    /* (1,0) */
    dfs(3, 2);                                 /* the frame points themselves are rejected via used[0] */
    printf("p=%d  sets=%lld  T_not_a_line=%lld  sum_nonzero=%lld  with_3_collinear=%lld  nodes=%lld\n",
           p, found, nonline, nonzero_sum, with3, nodes);
    return 0;
}
