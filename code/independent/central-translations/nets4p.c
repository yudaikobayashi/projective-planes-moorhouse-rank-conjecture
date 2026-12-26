/* nets4p.c -- nets of difference matrices over groups of order n = 4p.

   Groups:  ab  = Z_p x Z_2^2   (index 4z + e, e in 0..3 with XOR)
            dih = dihedral group of order 4p (r^i s^j, index 2i + j, i mod 2p)

   nets4p gen  <ab|dih> <p> <rows> <count> <seed> <nodelimit> <seconds>
       writes <count> random normalised difference matrices with <rows> rows
       (row 0 constant 1, row 1 identity, further rows found by randomised
       depth-first search with restarts) to stdout, one matrix per line:
       rows*n integers.
   nets4p rank <ab|dih> <p> <rows>     (matrices on stdin, same format)
       for every matrix first re-checks the difference-matrix property, then
       prints d(S) = dim of the F_p-relation space for every non-empty set S
       of classes (bit 0 = centre class, bit 1+i = row i), computed by
       Gaussian elimination on the incidence matrix, followed by the number
       of violations of  d(S) - d(S minus i) <= |S| - 1.

   Build: gcc -O2 -o nets4p nets4p.c
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>

#define MAXN 52
#define MAXROWS 6
static int n, p, mul[MAXN][MAXN], inv[MAXN];

static void build_group(const char *name) {
    int a, b, c;
    for (a = 0; a < n; a++) for (b = 0; b < n; b++) {
        if (!strcmp(name, "ab")) mul[a][b] = 4 * ((a / 4 + b / 4) % p) + ((a % 4) ^ (b % 4));
        else if (!strcmp(name, "dih")) {
            int i = a / 2, j = a % 2, i2 = b / 2, j2 = b % 2;
            mul[a][b] = 2 * ((i + (j ? 2 * p - i2 : i2)) % (2 * p)) + (j ^ j2);
        } else { fprintf(stderr, "unknown group\n"); exit(1); }
    }
    for (a = 0; a < n; a++) {
        inv[a] = -1;
        for (b = 0; b < n; b++) if (mul[a][b] == 0) inv[a] = b;
        if (inv[a] < 0 || mul[0][a] != a || mul[a][0] != a) { fprintf(stderr, "group fails\n"); exit(1); }
    }
    for (a = 0; a < n; a++) for (b = 0; b < n; b++) for (c = 0; c < n; c++)
        if (mul[mul[a][b]][c] != mul[a][mul[b][c]]) { fprintf(stderr, "assoc fails\n"); exit(1); }
}

/* ---------- random generation ---------- */
static uint64_t rs;
static unsigned rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return (unsigned)(rs >> 11); }

static int rows[MAXROWS][MAXN];
static long nodes, nodelimit;
static int order_x[MAXN];

/* fill row r (rows 0..r-1 fixed); position k in order_x */
static int fill(int r, int k, uint64_t usedd[MAXROWS]) {
    int perm[MAXN], i, t, x;
    if (k == n) return 1;
    if (++nodes > nodelimit) return 0;
    x = order_x[k];
    for (i = 0; i < n; i++) perm[i] = i;
    for (i = n - 1; i > 0; i--) { int j = rnd() % (i + 1); t = perm[i]; perm[i] = perm[j]; perm[j] = t; }
    for (i = 0; i < n; i++) {
        int v = perm[i], l, ok = 1;
        uint64_t save[MAXROWS];
        for (l = 0; l < r; l++) {
            int d = mul[v][inv[rows[l][x]]];
            if (usedd[l] >> d & 1) { ok = 0; break; }
        }
        if (!ok) continue;
        for (l = 0; l < r; l++) { save[l] = usedd[l]; usedd[l] |= 1ull << mul[v][inv[rows[l][x]]]; }
        rows[r][x] = v;
        if (fill(r, k + 1, usedd)) return 1;
        for (l = 0; l < r; l++) usedd[l] = save[l];
        if (nodes > nodelimit) return 0;
    }
    return 0;
}

static int gen_one(int nrows) {
    int r, x, i, t;
    for (x = 0; x < n; x++) { rows[0][x] = 0; rows[1][x] = x; }
    for (r = 2; r < nrows; r++) {
        uint64_t usedd[MAXROWS]; int l;
        /* column 0 fixed to the identity element; random order of the others */
        order_x[0] = 0;
        for (i = 1; i < n; i++) order_x[i] = i;
        for (i = n - 1; i > 1; i--) { int j = 1 + rnd() % i; t = order_x[i]; order_x[i] = order_x[j]; order_x[j] = t; }
        rows[r][0] = 0;
        for (l = 0; l < r; l++) usedd[l] = 1ull << mul[0][inv[rows[l][0]]];
        nodes = 0;
        if (!fill(r, 1, usedd)) return 0;
    }
    return 1;
}

/* ---------- ranks ---------- */
static int is_dm(int nrows) {
    int i, l, x;
    for (i = 0; i < nrows; i++) for (l = i + 1; l < nrows; l++) {
        uint64_t used = 0;
        for (x = 0; x < n; x++) {
            int d = mul[rows[i][x]][inv[rows[l][x]]];
            if (used >> d & 1) return 0;
            used |= 1ull << d;
        }
    }
    return 1;
}

static unsigned char *M;      /* lines x points */
static int pinv[64];

static int reldim(int nrows, unsigned S) {
    int np = n * n, nl = 0, c, g, x, y, rank = 0, i, j, col;
    static int *pivcol = NULL;
    if (!M) { M = malloc((size_t)(MAXROWS + 1) * MAXN * MAXN * MAXN); pivcol = malloc(sizeof(int) * (MAXROWS + 1) * MAXN); }
    for (c = 0; c <= nrows; c++) if (S >> c & 1) for (g = 0; g < n; g++) {
        unsigned char *row = M + (size_t)nl * np;
        memset(row, 0, np);
        for (x = 0; x < n; x++) {
            if (c == 0) { if (x == g) for (y = 0; y < n; y++) row[n * x + y] = 1; }
            else { y = mul[g][rows[c - 1][x]]; row[n * x + y] = 1; }
        }
        nl++;
    }
    for (i = 0; i < nl; i++) {
        unsigned char *row = M + (size_t)i * np;
        for (j = 0; j < rank; j++) {
            unsigned char *pr = M + (size_t)j * np;   /* pivot rows are kept in the first `rank' slots */
            int e = row[pivcol[j]];
            if (e) { int f = p - e, k; for (k = 0; k < np; k++) row[k] = (unsigned char)((row[k] + f * pr[k]) % p); }
        }
        for (col = 0; col < np; col++) if (row[col]) break;
        if (col < np) {
            int f = pinv[row[col]], k;
            unsigned char *dst = M + (size_t)rank * np;
            for (k = 0; k < np; k++) dst[k] = (unsigned char)((row[k] * f) % p);
            pivcol[rank++] = col;
        }
    }
    return nl - rank;
}

int main(int argc, char **argv) {
    int nrows, a;
    if (argc < 5) { fprintf(stderr, "usage: see the head of nets4p.c\n"); return 1; }
    p = atoi(argv[3]); n = 4 * p;
    if (n > MAXN) { fprintf(stderr, "p too large\n"); return 1; }
    build_group(argv[2]);
    nrows = atoi(argv[4]);
    if (nrows > MAXROWS) { fprintf(stderr, "too many rows\n"); return 1; }
    for (a = 1; a < p; a++) { int b; for (b = 1; b < p; b++) if (a * b % p == 1) pinv[a] = b; }
    if (!strcmp(argv[1], "gen")) {
        int count = atoi(argv[5]), found = 0, r, x;
        long tries = 0;
        rs = 88172645463325252ull ^ ((uint64_t)atoll(argv[6]) * 0x9E3779B97F4A7C15ull);
        double maxsec = argc > 8 ? atof(argv[8]) : 60.0;
        clock_t t0 = clock();
        nodelimit = atol(argv[7]);
        while (found < count && (double)(clock() - t0) / CLOCKS_PER_SEC < maxsec) {
            tries++;
            if (!gen_one(nrows)) continue;
            if (!is_dm(nrows)) { fprintf(stderr, "generator error\n"); return 1; }
            for (r = 0; r < nrows; r++) for (x = 0; x < n; x++) printf("%d ", rows[r][x]);
            printf("\n"); fflush(stdout);
            found++;
        }
        fprintf(stderr, "generated %d matrices in %ld tries\n", found, tries);
    } else {
        long nm = 0, bad = 0, viol = 0;
        for (;;) {
            int r, x, d[1 << (MAXROWS + 1)], v = 0;
            unsigned S;
            for (r = 0; r < nrows; r++) for (x = 0; x < n; x++) if (scanf("%d", &rows[r][x]) != 1) goto done;
            nm++;
            if (!is_dm(nrows)) { bad++; printf("NOT A DIFFERENCE MATRIX\n"); continue; }
            d[0] = 0;
            for (S = 1; S < (1u << (nrows + 1)); S++) {
                int c;
                d[S] = reldim(nrows, S);
                printf("%d ", d[S]);
                for (c = 0; c <= nrows; c++) if ((S >> c & 1) && d[S] - d[S & ~(1u << c)] > __builtin_popcount(S) - 1) v++;
            }
            printf("| %d\n", v); fflush(stdout);
            viol += v;
        }
done:
        fprintf(stderr, "%ld matrices, %ld not difference matrices, %ld violations\n", nm, bad, viol);
    }
    return 0;
}
