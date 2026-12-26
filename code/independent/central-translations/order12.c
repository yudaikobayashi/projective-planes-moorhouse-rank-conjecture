/* order12.c -- independent recomputation for the note
   "Nets of order 4p with a central translation group of order 4p".

   For each group G of order 12 this program
     1. enumerates all normalised orthomorphisms t of G
        (t bijective, t(1) = 1, x -> t(x) x^{-1} bijective),
     2. enumerates all cliques of pairwise orthogonal ones
        (x -> t(x) u(x)^{-1} bijective),
     3. for every normalised difference matrix (rows: constant 1, identity,
        and a clique) builds the net with the centre class and computes, for
        EVERY non-empty set S of parallel classes, d(S) = dim of the space of
        F_3-relations = (number of lines) - rank_3, by Gaussian elimination
        on the line-by-point incidence matrix (no use of the theory),
     4. checks every increment d(S) - d(S \ i) <= |S| - 1 (all stages, all
        subnets), and prints the histogram of d(S) by (number of rows in S,
        centre class in S or not).

   Usage: order12 <group>     group = ab | z12 | a4 | d6 | dic3
   Build: gcc -O2 -o order12 order12.c
*/
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define N 12
#define NP (N*N)
#define MAXORTH 20000
#define MAXROWS 8

static int mul[N][N], inv[N];

static int f4mul(int a, int b) {
    static const int t[4][4] = {{0,0,0,0},{0,1,2,3},{0,2,3,1},{0,3,1,2}};
    return t[a][b];
}

static void build_group(const char *name) {
    int a, b;
    for (a = 0; a < N; a++) for (b = 0; b < N; b++) {
        int r = -1;
        if (!strcmp(name, "ab")) {           /* Z_3 x Z_2^2: index 4z + e */
            r = 4 * ((a / 4 + b / 4) % 3) + ((a % 4) ^ (b % 4));
        } else if (!strcmp(name, "z12")) {
            r = (a + b) % 12;
        } else if (!strcmp(name, "d6")) {    /* dihedral of order 12: r^i s^j, index 2i + j */
            int i = a / 2, j = a % 2, i2 = b / 2, j2 = b % 2;
            r = 2 * ((i + (j ? 6 - i2 : i2)) % 6) + (j ^ j2);
        } else if (!strcmp(name, "dic3")) {  /* a^i x^j, x^2 = a^3, x a x^-1 = a^-1 */
            int i = a / 2, j = a % 2, i2 = b / 2, j2 = b % 2;
            int e = i + (j ? 6 - i2 : i2) + ((j && j2) ? 3 : 0);
            r = 2 * (e % 6) + (j ^ j2);
        } else if (!strcmp(name, "a4")) {    /* F_4 : Z_3, (v,t)(v',t') = (v + w^t v', t + t'), index 4t + v */
            int v = a % 4, t = a / 4, v2 = b % 4, t2 = b / 4, k;
            int w = v2;
            for (k = 0; k < t; k++) w = f4mul(2, w);
            r = 4 * ((t + t2) % 3) + (v ^ w);
        } else { fprintf(stderr, "unknown group\n"); exit(1); }
        mul[a][b] = r;
    }
    /* check the group axioms */
    for (a = 0; a < N; a++) {
        if (mul[0][a] != a || mul[a][0] != a) { fprintf(stderr, "identity fails\n"); exit(1); }
        inv[a] = -1;
        for (b = 0; b < N; b++) if (mul[a][b] == 0) inv[a] = b;
        if (inv[a] < 0 || mul[inv[a]][a] != 0) { fprintf(stderr, "inverse fails\n"); exit(1); }
    }
    {
        int c;
        for (a = 0; a < N; a++) for (b = 0; b < N; b++) for (c = 0; c < N; c++)
            if (mul[mul[a][b]][c] != mul[a][mul[b][c]]) { fprintf(stderr, "assoc fails\n"); exit(1); }
    }
}

/* ---------- orthomorphisms ---------- */
static signed char orth[MAXORTH][N];
static int north = 0;
static int cur[N];

static void dfs(int x, unsigned usedv, unsigned usedd) {
    int v;
    if (x == N) {
        if (north >= MAXORTH) { fprintf(stderr, "too many\n"); exit(1); }
        for (v = 0; v < N; v++) orth[north][v] = (signed char)cur[v];
        north++;
        return;
    }
    for (v = 0; v < N; v++) {
        int d;
        if (usedv >> v & 1) continue;
        d = mul[v][inv[x]];
        if (usedd >> d & 1) continue;
        cur[x] = v;
        dfs(x + 1, usedv | 1u << v, usedd | 1u << d);
    }
}

static int orthogonal(int i, int j) {
    unsigned used = 0; int x;
    for (x = 0; x < N; x++) {
        int d = mul[(int)orth[i][x]][inv[(int)orth[j][x]]];
        if (used >> d & 1) return 0;
        used |= 1u << d;
    }
    return 1;
}

/* adjacency lists (only j > i stored) */
static int *adjstart, *adjlist; static long nadj = 0;

/* ---------- GF(3) vectors of length 144, bit-sliced ---------- */
typedef struct { uint64_t p[3], n[3]; } vec3;   /* p: entries +1, n: entries -1 */

static inline void vadd(vec3 *a, const vec3 *b) {  /* a += b */
    int k;
    for (k = 0; k < 3; k++) {
        uint64_t ap = a->p[k], an = a->n[k], bp = b->p[k], bn = b->n[k];
        uint64_t az = ~(ap | an), bz = ~(bp | bn);
        a->p[k] = (ap & bz) | (az & bp) | (an & bn);
        a->n[k] = (an & bz) | (az & bn) | (ap & bp);
    }
}
static inline void vsub(vec3 *a, const vec3 *b) {  /* a -= b */
    vec3 t; int k;
    for (k = 0; k < 3; k++) { t.p[k] = b->n[k]; t.n[k] = b->p[k]; }
    vadd(a, &t);
}
static inline int vget(const vec3 *a, int pos) {   /* 0, 1 or 2 (= -1) */
    if (a->p[pos >> 6] >> (pos & 63) & 1) return 1;
    if (a->n[pos >> 6] >> (pos & 63) & 1) return 2;
    return 0;
}
static inline int vlead(const vec3 *a) {           /* first non-zero position or -1 */
    int k;
    for (k = 0; k < 3; k++) {
        uint64_t w = a->p[k] | a->n[k];
        if (w) return 64 * k + __builtin_ctzll(w);
    }
    return -1;
}

/* lines of the net: class 0 = centre, class 1 + i = row i */
static vec3 lines[MAXROWS + 1][N];

static void build_lines(int nrows, signed char rows[][N]) {
    int x, y, i;
    memset(lines, 0, sizeof lines);
    for (x = 0; x < N; x++) for (y = 0; y < N; y++) {
        int pt = N * x + y;
        lines[0][x].p[pt >> 6] |= 1ull << (pt & 63);
        for (i = 0; i < nrows; i++) {
            int g = mul[y][inv[(int)rows[i][x]]];   /* (x,y) lies on l_{i,g}, y = g s_i(x) */
            lines[1 + i][g].p[pt >> 6] |= 1ull << (pt & 63);
        }
    }
}

/* dimension of the relation space of the classes in the bit mask S */
static int reldim(int nclasses, unsigned S) {
    static vec3 piv[(MAXROWS + 1) * N]; static int pivpos[(MAXROWS + 1) * N];
    int npiv = 0, nlines = 0, c, g, k;
    for (c = 0; c < nclasses; c++) if (S >> c & 1) for (g = 0; g < N; g++) {
        vec3 v = lines[c][g];
        nlines++;
        for (k = 0; k < npiv; k++) {
            int e = vget(&v, pivpos[k]);
            if (e) { if (e == vget(&piv[k], pivpos[k])) vsub(&v, &piv[k]); else vadd(&v, &piv[k]); }
        }
        k = vlead(&v);
        if (k >= 0) { piv[npiv] = v; pivpos[npiv] = k; npiv++; }
    }
    return nlines - npiv;
}

/* statistics */
static long hist[MAXROWS + 1][2][64];   /* [rows in S][centre in S][d] */
static long nviol = 0, nmat[MAXROWS + 1], nsub = 0;
static long maxslack_viol = 0;
static int abelian_flag = 0;
static long coll_mismatch = 0, ncoll = 0;
/* for 4-nets (3 rows + centre): [d][number of special 3-subnets] */
static long hist4[16][5];

static void process(int nrows, signed char rows[][N]) {
    int ncl = nrows + 1, d[1 << (MAXROWS + 1)];
    unsigned S;
    build_lines(nrows, rows);
    nmat[nrows]++;
    d[0] = 0;
    for (S = 1; S < (1u << ncl); S++) {
        int r = __builtin_popcount(S >> 1), c;
        d[S] = reldim(ncl, S);
        nsub++;
        hist[r][S & 1][d[S]]++;
        for (c = 0; c < ncl; c++) if (S >> c & 1) {
            int inc = d[S] - d[S & ~(1u << c)];
            if (inc > __builtin_popcount(S) - 1) { nviol++; }
        }
        /* abelian group Z_3 x Z_2^2: compare "collinear" with d for 3 rows */
        if (abelian_flag && r == 3 && !(S & 1)) {
            int idx[3], k = 0, x, s0 = -1, coll = 1;
            for (c = 1; c < ncl; c++) if (S >> c & 1) idx[k++] = c - 1;
            for (x = 0; x < N; x++) {
                int s = (rows[idx[0]][x] / 4 + rows[idx[1]][x] / 4 + rows[idx[2]][x] / 4) % 3;
                if (s0 < 0) s0 = s; else if (s != s0) coll = 0;
            }
            ncoll += coll;
            if (d[S] != 2 + coll) coll_mismatch++;
        }
        if (r == 3 && (S & 1) && nrows == 3) {
            int nsp = 0;
            for (c = 0; c < ncl; c++) if (d[S & ~(1u << c)] == 3) nsp++;
            hist4[d[S]][nsp]++;
        }
    }
}

static signed char grows[MAXROWS][N];
static long ncliq[MAXROWS];

static void extend(int size, int *cand, int ncand) {
    int a, b, x;
    ncliq[size]++;
    process(size + 2, grows);
    if (size + 2 >= MAXROWS) { if (ncand) { fprintf(stderr, "MAXROWS too small\n"); exit(1); } return; }
    for (a = 0; a < ncand; a++) {
        int v = cand[a];
        int *nc = malloc((ncand + 1) * sizeof(int)), nn = 0;
        for (b = a + 1; b < ncand; b++) {
            int w = cand[b], k, found = 0;
            for (k = adjstart[v]; k < adjstart[v + 1]; k++) if (adjlist[k] == w) { found = 1; break; }
            if (found) nc[nn++] = w;
        }
        for (x = 0; x < N; x++) grows[size + 2][x] = orth[v][x];
        extend(size + 1, nc, nn);
        free(nc);
    }
}

int main(int argc, char **argv) {
    int i, j, x, r, c, d;
    int *all;
    if (argc < 2) { fprintf(stderr, "usage: order12 ab|z12|a4|d6|dic3\n"); return 1; }
    build_group(argv[1]);
    abelian_flag = !strcmp(argv[1], "ab");
    cur[0] = 0;
    dfs(1, 1u, 1u);
    printf("group %s: %d normalised orthomorphisms\n", argv[1], north);

    adjstart = malloc((north + 1) * sizeof(int));
    {
        long cap = 1 << 20; adjlist = malloc(cap * sizeof(int));
        for (i = 0; i < north; i++) {
            adjstart[i] = (int)nadj;
            for (j = i + 1; j < north; j++) if (orthogonal(i, j)) {
                if (nadj == cap) { cap *= 2; adjlist = realloc(adjlist, cap * sizeof(int)); }
                adjlist[nadj++] = j;
            }
        }
        adjstart[north] = (int)nadj;
    }
    for (x = 0; x < N; x++) { grows[0][x] = 0; grows[1][x] = (signed char)x; }
    all = malloc((north + 1) * sizeof(int));
    for (i = 0; i < north; i++) all[i] = i;
    extend(0, all, north);

    printf("cliques of orthomorphisms by size:");
    for (i = 0; i < MAXROWS; i++) if (ncliq[i]) printf(" %d:%ld", i, ncliq[i]);
    printf("\ndifference matrices by number of rows:");
    for (i = 0; i <= MAXROWS; i++) if (nmat[i]) printf(" %d:%ld", i, nmat[i]);
    printf("\nsubnets examined (with repetitions): %ld\n", nsub);
    printf("violations of d(S) - d(S minus i) <= |S| - 1: %ld\n", nviol);
    printf("histogram  rows  centre  d : count\n");
    for (r = 0; r <= MAXROWS; r++) for (c = 0; c < 2; c++) for (d = 0; d < 64; d++)
        if (hist[r][c][d]) printf("  %d %d %2d : %ld\n", r, c, d, hist[r][c][d]);
    if (abelian_flag) printf("3-row sets: collinear %ld, mismatches of d = 2 + collinear: %ld\n", ncoll, coll_mismatch);
    printf("4-nets (3-row matrices with centre): d, number of 3-subnets with d = 3 : count\n");
    for (d = 0; d < 16; d++) for (c = 0; c < 5; c++) if (hist4[d][c]) printf("  %d %d : %ld\n", d, c, hist4[d][c]);
    return 0;
}
