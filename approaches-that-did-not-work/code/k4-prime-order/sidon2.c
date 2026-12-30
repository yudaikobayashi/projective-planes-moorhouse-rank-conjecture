// all Sidon p-sets in F_p^2 containing (0,0),(1,0),(0,1), sum 0, further elements in increasing index order.
// usage: sidon2 p   -> prints one set per line (indices x + p*y)
#include <stdio.h>
#include <stdlib.h>
int p, n, A[64], used[4096]; long long cnt = 0, nodes = 0;
static inline int sub(int a, int b) { int x = (a % p - b % p + p) % p, y = (a / p - b / p + p) % p; return x + p * y; }
int lo4 = 0, hi4 = 1 << 30;
void rec(int k, int lo) {
    nodes++;
    if (k == p) {
        int sx = 0, sy = 0; for (int i = 0; i < p; i++) { sx += A[i] % p; sy += A[i] / p; }
        if (sx % p == 0 && sy % p == 0) { cnt++; for (int i = 0; i < p; i++) printf("%d ", A[i]); printf("\n"); }
        return;
    }
    for (int c = lo; c < n; c++) {
        if (k == 3 && (c < lo4 || c >= hi4)) continue;
        int nd[128], m = 0, ok = 1;
        for (int i = 0; i < k && ok; i++) {
            if (A[i] == c) { ok = 0; break; }
            int d = sub(c, A[i]), e = sub(A[i], c);
            if (used[d] || used[e]) { ok = 0; break; }
            used[d] = used[e] = 1; nd[m++] = d; nd[m++] = e;
        }
        if (ok) { A[k] = c; rec(k + 1, c + 1); }
        for (int i = 0; i < m; i++) used[nd[i]] = 0;
    }
}
int main(int argc, char **argv) {
    p = atoi(argv[1]); n = p * p;
    if (argc > 3) { lo4 = atoi(argv[2]); hi4 = atoi(argv[3]); }
    A[0] = 0; A[1] = 1; A[2] = p;
    for (int i = 0; i < 3; i++) for (int j = 0; j < 3; j++) if (i != j) used[sub(A[i], A[j])] = 1;
    rec(3, 2);
    fprintf(stderr, "p=%d range %d-%d sets=%lld nodes=%lld\n", p, lo4, hi4, cnt, nodes);
    return 0;
}
