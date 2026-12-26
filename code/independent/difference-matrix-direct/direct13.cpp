// Theory-free check, tidy2 2026-12-27: all k x p difference matrices over Z_p (k = 4, 5) in normal form
// rows 0, id, s3 < s4 (< s5), s_i(0) = 0; direct p-ranks of the net and of all (k-1)-subnets.
// usage: direct13 p
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <array>
#include <map>
#include <algorithm>
using namespace std;
int p;
vector<vector<int>> orth;
vector<int> cur; vector<char> uv, ud;
void gen() {
    int l = cur.size();
    if (l == p) { orth.push_back(cur); return; }
    for (int v = 0; v < p; v++) {
        int d = ((v - l) % p + p) % p;
        if (!uv[v] && !ud[d]) { uv[v] = ud[d] = 1; cur.push_back(v); gen(); cur.pop_back(); uv[v] = ud[d] = 0; }
    }
}
int inv[64];
// rank over F_p of the incidence matrix (lines x points) of classes given by rows (omit = index to skip, -1 none)
int rankNet(const vector<const int*>& rows, int omit) {
    int k = rows.size(), R = 0, C = p * p;
    static vector<vector<unsigned char>> M;
    M.assign(0, {});
    for (int j = 0; j < k; j++) if (j != omit)
        for (int t = 0; t < p; t++) {
            vector<unsigned char> row(C, 0);
            for (int l = 0; l < p; l++) { int m = ((t - rows[j][l]) % p + p) % p; row[l * p + m] = 1; }
            M.push_back(row);
        }
    int n = M.size();
    for (int c = 0; c < C && R < n; c++) {
        int piv = -1;
        for (int i = R; i < n; i++) if (M[i][c]) { piv = i; break; }
        if (piv < 0) continue;
        swap(M[R], M[piv]);
        int iv = inv[M[R][c]];
        for (int x = c; x < C; x++) M[R][x] = M[R][x] * iv % p;
        for (int i = R + 1; i < n; i++) if (M[i][c]) {
            int f = M[i][c];
            for (int x = c; x < C; x++) M[i][x] = (M[i][x] + (p - f) * M[R][x]) % p;
        }
        R++;
    }
    return R;
}
int main(int argc, char** argv) {
    p = atoi(argv[1]);
    for (int a = 1; a < p; a++) for (int b = 1; b < p; b++) if (a * b % p == 1) inv[a] = b;
    uv.assign(p, 0); ud.assign(p, 0); uv[0] = ud[0] = 1; cur = {0}; gen();
    int n = orth.size();
    printf("p=%d orthomorphisms fixing 0: %d\n", p, n); fflush(stdout);
    vector<vector<int>> adj(n);
    long long pairs = 0;
    for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) {
        unsigned mask = 0; bool ok = true;
        for (int l = 1; l < p; l++) { int d = orth[j][l] - orth[i][l]; if (d < 0) d += p; if (d == 0 || (mask >> d & 1)) { ok = false; break; } mask |= 1u << d; }
        if (ok) { adj[i].push_back(j); pairs++; }
    }
    printf("4 x p matrices: %lld\n", pairs); fflush(stdout);
    vector<int> zero(p, 0), id(p); for (int l = 0; l < p; l++) id[l] = l;
    if (argc < 3) {
    map<array<int,2>, long long> st4; int min4 = 1000; // k = 4 (skipped when a second argument is given)
    for (int i = 0; i < n; i++) for (int j : adj[i]) {
        vector<const int*> rows = { zero.data(), id.data(), orth[i].data(), orth[j].data() };
        int f = rankNet(rows, -1), cyc = 0;
        for (int o = 0; o < 4; o++) { int s = rankNet(rows, o); if (f - s < min4) min4 = f - s; if (s == 3 * p - 3) cyc++; }
        st4[{4 * (p - 1) + 1 - f, cyc}]++;
    }
    printf("k=4: min rank difference %d (p-3 = %d). (d, #cyclic 3-subnets) -> count:", min4, p - 3);
    for (auto& e : st4) printf(" (%d,%d):%lld", e.first[0], e.first[1], e.second);
    printf("\n"); fflush(stdout);
    }
    long long c5 = 0; int min5 = 1000; map<array<int,5>, long long> st5;
    for (int i = 0; i < n; i++) for (int j : adj[i]) {
        for (int l : adj[j]) if (binary_search(adj[i].begin(), adj[i].end(), l)) {
            c5++;
            vector<const int*> rows = { zero.data(), id.data(), orth[i].data(), orth[j].data(), orth[l].data() };
            int f = rankNet(rows, -1); array<int,5> d;
            for (int o = 0; o < 5; o++) { d[o] = f - rankNet(rows, o); if (d[o] < min5) min5 = d[o]; }
            sort(d.begin(), d.end()); st5[d]++;
        }
    }
    printf("k=5: matrices %lld, min rank difference %d (p-4 = %d). patterns:", c5, min5, p - 4);
    for (auto& e : st5) { printf(" ("); for (int x : e.first) printf("%d ", x); printf("):%lld", e.second); }
    printf("\n");
}
