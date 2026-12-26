# Independent re-implementations

These programs were written for the re-check, without reading the author's programs. They start from the definitions (nets, relation spaces, incidence matrices). Python 3, `numpy`, `scipy`, `ortools`; `net12_sat.py` also needs `python-sat`, and `sieve_b.py` needs `mpmath`. Run every command from this folder.

| program | what it checks | note | log |
|---|---|---|---|
| `duality_check.py` | from incidence matrices of PG(2, q), q = 2, 3, 4, 5, 7, 8, 9, the Hall plane of order 9 and its dual: d(K), d'(K), dim N_K; the general duality d'(K^c) − d(K) = (n+1−k)n − dim H; N_K = d'(K) for k ≤ n; for p ∥ n the formula of Theorem 1.3 | codes.md, Lemma 1.2, Thm. 1.3 | `duality_check.log` |
| `chk_ag.py` | W_i(J^c) = W_i(J)^⊥ and dim W_i(J) = \|J\| in AG(2, 5), AG(2, 7) | nets.md, Lemma 2.2 | `chk_ag.log` |
| `chk_net_orth.py` | Lemma 2.2(a) in nets not known to lie in a plane (group nets of orders 12, 20, 28), and its failure when p² divides n (7 classes of AG(2, 9), p = 3) | nets.md, Lemma 2.2 | `chk_net_orth.log` |
| `chk.py p seed N1 N2` | group nets (x, y, x+y, x+θ(y)) over Z_p × Z_2²: dimensions, special 3-subnets, balancedness, type | nets.md, §2.5 | `chk_p5.log` |
| `chk2.py` | Z_5 × F_4: three pairwise coherent classes (the bound of Lemma 2.3 is attained), a² ∈ W_0(J), dim N of the 5-net = 10 | nets.md, Lemma 2.3, Remark 2.4 | `chk2.log` |
| `supp_check.py` | rule (R): all support patterns for types I and II, p = 3, 5, 7, built from the quotient maps F_p³ → F_p³/⟨t_i⟩ | lemma_x.md, Prop. 3.2 | `supp_check.log` |
| `glp.py p m` | the LP of §3.3 without any normalisation (all quadruples passing the convolution filter) | lemma_x.md, Prop. 3.3 | `glp.log` |
| `gint.py` | the 3625 quadruples of `glp.py 5 4` again with integer q (CP-SAT) | lemma_x.md, Prop. 3.3 | `gint.log` |
| `net_sat.py main` | n = 20: the four line labels of §3.4, "every pair of labels at most once" for all six pairs, all 256 parameter tuples (CP-SAT) | lemma_x.md, Prop. 3.5 | `main.log` |
| `net_sat.py ctrl25` | control: order 25 (ψ in all of F_5); found assignments are verified to be 4-nets | lemma_x.md, §3.5 | `ctrl25.log` |
| `net_sat.py ctrldrop` | control: order 20 with one pair condition (or two) removed | lemma_x.md, §3.5 | `ctrldrop.log` |
| `drop2.py` | control: more conditions removed, also the condition ψ_4 ≠ 0 | lemma_x.md, §3.5 | `drop2.log` |
| `supp3.py` | rule (R) again, written differently (directions as classes w ∼ cw + st_i), p = 3, 5; also checks that w* is unique | lemma_x.md, Prop. 3.2 | `supp3.log` |
| `qcheck.py p m [nofilter]` | the LP of §3.3 with an exact rational Farkas certificate for every infeasible quadruple; `3 4 nofilter` (all 20736 quadruples), `7 4`, and `5 3`, `7 3`, `5 4` | lemma_x.md, Prop. 3.3 | `qcheck_3_4_nf.log`, `qcheck_7_4.log`, `qcheck_small.log`, `qcheck_*.json` |
| `qfix.py 7 4` | the 2 quadruples of `qcheck.py 7 4` whose rounded certificate failed: integer CP-SAT and a certificate with larger denominators | lemma_x.md, Prop. 3.3 | `qfix_7_4.log` |
| `net12.py main` | n = 12: labels (a, c, e), 144 points, every pair of labels at most once, all 16 parameter tuples (and u_4 = 1, 2: 48 in all), CP-SAT | lemma_x.md, Prop. 3.6 | `net12_main.log` |
| `net12.py ctrl9`, `net12.py ctrldrop` | controls: order 9 with g = J (found assignments verified as 4-nets); order 12 with pair conditions removed | lemma_x.md, §3.6 | `net12_ctrl9.log`, `net12_ctrldrop.log` |
| `net12_sat.py` | the n = 12 model and the order-9 control with hand-written clauses, CaDiCaL (needs `python-sat`) | lemma_x.md, Prop. 3.6 | `net12_sat.log` |
| `prodnet.py` | the product of 4 classes of AG(2, 4) and 4 classes of AG(2, 3) (order 12): dimensions over F_3 and the type | lemma_x.md, §3.6 | `prodnet.log` |
| `scan4p.py B\|noB\|full p…` | m = 4 (order 4p): g_1 up to AGL(1, p), g_2..g_4 over the whole homometric class, convolution identities, LP with exact Farkas certificates; with (B) or without (noB) the Lemma B prefilter; `full` = no normalisation at all (controls p = 3, 5, 7) | order_4p.md, §5.3 | `scanB.log`, `scan_ctrl.log` |
| `bonly.py p_from p_to` | for each prime, the minimum over multisets {0, 1, a, b} of max_{t≠0} \|ĝ(ζ^t)\|², compared with 16/3 (Lemma B) | order_4p.md, §5.3 | `bonly.log` |
| `range4p.py` | for each prime 17 ≤ p ≤ 131 and each multiset {0, 1, a, b}, a scaling r with p² − Q(r) not a square and integer lifts for all homometric multisets | order_4p.md, §5.5 | `range4p.log` |
| `dfs_check.py`, `dfs_all.py` | the same model as `net_sat.py` with a hand-written DFS with forward checking (no SAT solver); all 256 tuples, and the order-25 control | lemma_x.md, Prop. 3.5 | `dfs_check.log`, `dfs_all.log` |
| `supp_enum.py p` | independent type: all support patterns satisfying (F1), (F2), (R), without normalisation; orbits under the torus and under torus × S_4; writes `supp_orbits_p.json` | theorem_u.md, Prop. 6.2 | `supp_enum_p.log`, `supp_orbits_p.json` |
| `lin_check.py` | for every linear pattern (p = 3, 5, 7): T is one projective line and δ ↦ [δ^{(i)}] maps T onto S_i; also the counts of the earlier version of Cor. 6.8 (58, 133, 366; superseded by counts.md) | theorem_u.md, Prop. 6.3, Cor. 6.8 | `lin_check.log` |
| `proj_count.py` | the LP for (3, 4) again (all ordered quadruples); multisets of 4 points of F_p² whose projections in all p + 1 directions have the shape allowed by the LP (p = 3, 5) | theorem_u.md, §6.5 | `proj_count.log` |
| `k23_check.py` | p = 7, m = 4: flat h (sum 28) that are permutations mod 7; flat h constant mod 7; Cauchy–Davenport by brute force (k = 3); all planar candidates for k = 2 without assuming flatness | theorem_u.md, §6.5 | `k23_check.log` |
| `k2_lp.py` | k = 2: the four components of a word of T for the cross and the parallel pair, all 7 alignments each: LP and integer CP-SAT | theorem_u.md, §6.5 | `k2_lp.log` |
| `k2_farkas.py`, `k2_farkas2.py` | exact rational Farkas certificates for the 14 LPs of `k2_lp.py` (the second for the 2 cases where rounding failed) | theorem_u.md, §6.5 | `k2_farkas.log`, `k2_farkas2.log` |
| `k2_bessel.py` | the Bessel inequality and the convolution identities for the same 14 cases | theorem_u.md, §6.5 | `k2_bessel.log` |
| `control_coherent.py` | control: a coherent group 4-net of order 12 (Z_3 × Z_2²); dimensions, (F1), (F2), (R), supports, T, and constancy of the components on T | theorem_u.md, §6.5 | `control_coherent.log` |
| `valuation_check.py p m [limit]` | all h : F_p → Z_{≥0} with Σh = pm, h mod p of degree ≤ k − 1, ĥ(c) ≠ 0, \|ĥ(c)\|² invariant under ⟨H, −1⟩: v_π(ĥ(1)) computed exactly in Z[ζ], compared with p − k; E compared with (p − 1)p^{1−1/d}; every k \| p − 1 with p^k ≤ limit (default 10⁵) | theorem_d.md, Lemmas 7.2, 7.3 | `valuation_check.log` |
| `hlevel.py p k…` | m = 4: all h ≥ 0 on F_p (sum 4p) with h mod p of degree ≤ k − 2 and not constant, H-invariant autocorrelation, kE ≤ 16p(p − 1), R ≤ 16p²/3: degree of h mod p, shapes for degree 0, the relations of §8.6 for degree k/2, and the top-degree identity of Prop. 8.2 over one h per direction | theorem_u_4p.md, Lemma 8.1, Prop. 8.2 | `hlevel.log` |
| `eps_check.py` | ε : H → {±1} with Σ ε_h h^i = 0 for i = 0..k/2 (none), control i = 0..k/2 − 1; 11 ≤ p < 400, even 4 ≤ k ≤ 18 | theorem_u_4p.md, Prop. 8.2 | `eps_check.log` |
| `plane2d.py p k` | all N ≥ 0 on F_p² (sum 4p) with Fourier support on the origin and the k lines of H, filtered by (N4), without flatness (CP-SAT), up to translation | theorem_u_4p.md, Prop. 8.3 | `plane2d_11_2.log`, `plane2d_13_2.log` |
| `gmin.py` | minimal \|G\| ⊂ aH × bH covering all s, t and ratios (k = 2, 4); the primes for which the three counting inequalities hold | theorem_u_4p.md, Prop. 8.3 | `gmin.log` |
| `sieve_b.py` | the one-direction sieve of §8.6, written without reading the author's `sieve7.py`, `cand7.py` | theorem_u_4p.md, §8.6 (control) | `sieve_b.log` |
| `wm.py` | for m = 2..30, the bounds (H) (Hermite) and (Mk) (Minkowski) of Theorem 9.5 over all multiplicity types, with the base point at the largest multiplicity and, for comparison, at the smallest; written without reading the author's `thresholds.py` | thresholds.md, §9.4 | `wm.log` |
| `scan5.py p_from p_to` | m = 5: Lemma B on g_1 = {0, 1, a, b, c} (up to AGL(1, p)), then all multisets passing Lemma B, homometric classes (g_2..g_4 not normalised), convolution identities, LP with an exact rational Farkas certificate (`cert.py`) for every infeasible quadruple; uses helpers from `scan4p.py`; written without reading the author's `mscan.py` | thresholds.md, Prop. 9.9 | `scan5_7_31.log` |
| `stage1only.py p_from p_to` | the Lemma B stage of `scan5.py` alone | thresholds.md, Prop. 9.9 | `stage1_37_179.log` |
| `cert.py` | exact Farkas certificates for the LP of §3.3 (float LP, rounding, then an exact solve on the active set; every certificate is checked in rational arithmetic) | used by `scan5.py` | — |
| `linesum_check.py p m k` | all N on F_p² built from tuples (h_s)_{s∈H} (h_s mod p of degree ≤ k − 2, common G-invariant \|ĥ_s\|²) with N integer and 0 ≤ N ≤ m, up to translation; whether N is a sum of lines, the m_s | theorem_d.md, Prop. 7.5 | `linesum_check.log` |
| `count_check.py` | both forms of the counting bound for every s, exact; Prop. 10.2 by exhaustive search over the sets of missing triples | counts.md, Thm. 10.3, Prop. 10.2 | `count_check.log` |
| `count_check2.py` | a second check, written without reading `count_check.py`: x(k) for all configurations of a 4-set, s_max, the admissible s form an interval | counts.md, Thm. 10.3, Cor. 10.5 | `count_check2.log` |
| `theorem_v_lp.py` | n = 20, three special 3-subnets, independent relations: the 3 cases k = 2 (LP, integer, exact Farkas certificates), the words for k = 1 (LP and integer), the last case k = 1 (integer) | theorem_v.md, Thm. 12.1 | `theorem_v_lp.log` |
| `theorem_v_ctrl.py` | controls: real nets of order 20, 25, 5, 7 satisfy the equations used, with dim V as stated | theorem_v.md, §12.4 | `theorem_v_ctrl.log` |
| `theorem_v_local.py` | least number of non-special triples on 6, 7 (and 8) points under the two rules (CP-SAT) | theorem_v.md, Cor. 12.5, Remark 12.6 | `theorem_v_local.log` |
| `theorem_v_ext8.cpp` | the same by exhaustive extension 6 → 7 → 8 points, no solver (C++17) | theorem_v.md, Cor. 12.5, Remark 12.6 | `theorem_v_ext8.log` |
| `theorem_v4p_words.py x` | the word systems for p = 3 (all 20736), 5, 7 (k = 1, 2), and as a control the shapes X, Π, IV for p = 11, 13; exact Farkas certificate for every unsolvable system | theorem_v.md, §12.5 | `theorem_v4p_words.log` |
| `theorem_v4p_net3.py label\|main [cp]\|ctrl9\|drop` | p = 3, order 12: the labels in integers (CP-SAT), the net on the level of lines (CaDiCaL, or CP-SAT with `cp`), controls: order 9, one pair condition removed. The log has the last line of each run | theorem_v.md, §12.5 | `theorem_v4p_net3.log` |
| `theorem_v4p_misc.py` | the possible (k, (m_s)) for small p; p = 7, k = 3; group nets of order 12, 20, 28; AG(2, 9), AG(2, 25); the values of Cor. 12.11 | theorem_v.md, §12.5–12.7 | `theorem_v4p_misc.log` |
| `theorem_v4p_local.py` | largest number of special triples on 5, 6, 7 points, c = 2, 3 (exhaustive for 5, 6; CP-SAT) | theorem_v.md, Cor. 12.11 | `theorem_v4p_local.log` |

Results:

- `duality_check.log`: failures 0 for all planes.
- `supp_check.log`: every pattern has one direction per class; type I: 0, 6, 20 patterns, type II: 2, 12, 30 (p = 3, 5, 7).
- `glp.log`, `gint.log`: for (5, 4), 125 of 3625 quadruples remain, all g_i = J − x^{u_i} with Σ u_i ≡ 0; LP and integer versions agree.
- `main.log`: contradiction in all 256 cases. `dfs_all.log`: contradiction in all 256 cases (`(κ_1 = κ_2, found?)` counts).
- `qcheck_3_4_nf.log`: 27 quadruples remain, all J + x^u with Σu ≡ 0; 0 infeasible quadruples without exact certificate. `qcheck_7_4.log` + `qfix_7_4.log`: no quadruple remains; all 23667 have exact certificates.
- `net12_main.log`, `net12_sat.log`: contradiction in all cases for n = 12; the order-9 control finds 4-nets in 12 of 16 cases. `prodnet.log`: four special 3-subnets, dim N = 6, coherent type.
- `scanB.log`, `scan_ctrl.log`: no solvable quadruple for p = 7, 11, 13, 17, 19, 23, with or without the Lemma B prefilter; all certificates exact. Controls: 27 (p = 3), 125 (p = 5), 0 (p = 7). `bonly.log`: no multiset passes Lemma B for 23 ≤ p ≤ 223 (minimum 6.713 > 5.333).
- `ctrl25.log`: for κ_1 ≠ κ_2 assignments are found and verified to be 4-nets (`net ok`); κ_1 = κ_2 gives a contradiction.

- Theorem U (theorem_u.md): `supp_enum_*.log`: 8, 192, 1142 solutions, 1, 3, 8 torus orbits (p = 3, 5, 7), as the author's `supp4.py`. `lin_check.log`: every linear pattern has T = one line, onto every S_i. `proj_count.log`: 27 quadruples remain for (3, 4), all (2, 1, 1); 0 multisets for p = 3 and p = 5. `k23_check.log`: 0 of 378 flat h are permutations mod 7; Cauchy–Davenport: 0 of 49392 configurations; k = 2: 196 candidates = 49 crosses + 3 × 49 parallel pairs, of which 49 are flat. `k2_lp.log`: all 14 cases infeasible (LP) and `INFEASIBLE` (CP-SAT). `k2_farkas.log` + `k2_farkas2.log`: an exact certificate for every case (in `k2_farkas.log` the rounded certificate fails for `cross 0` and `pair 5`; `k2_farkas2.log` gives those two). `control_coherent.log`: span of the t_j is 2 (coherent), (F1), (F2), (R) hold, and on T all components are constant.

- Theorem D (theorem_d.md): `valuation_check.log` (p = 7, 11 with m = 2, 3, 4; p = 13 with m = 2, 4; p = 17 with m = 2): no violation of Lemma 7.2 or 7.3; the valuation bound is attained at p = 7, k = 2. `linesum_check.log` (runs of `linesum_check.py` for (p, m, k) = (7, 4, 2), (7, 4, 3), (11, 4, 2), (13, 4, 2), (13, 4, 3), (13, 4, 4), (11, 4, 5), (7, 3, 3), (13, 3, 3), (7, 3, 2), (7, 2, 2), (13, 2, 2), (13, 6, 2), (13, 6, 3)): every N found has h_s constant mod p and is a sum of lines with Σm_s = m; no N for k ∤ m. These p do not satisfy p > 8m⁴; the checks only test the intermediate statements.

- Theorem U for every 4p (theorem_u_4p.md): `hlevel.log`: for (11, 2), (11, 5), (13, 2), (13, 3), (13, 4), (17, 2), (17, 4) every h has degree 0; for (13, 6), 65 of degree 0 and 312 of degree 3 = k/2, in 12 autocorrelation classes, and 0 tuples satisfy the top-degree identity. `eps_check.log`: 0 of 148 cases have a ±1 solution; the control has solutions in all 148. `plane2d_11_2.log`, `plane2d_13_2.log`: 1 cross and 5 (p = 11), 6 (p = 13) parallel pairs, all h_s constant mod p. `gmin.log`: minimal \|G\| = 3 (k = 2), 5 (k = 4); the inequalities hold only for p = 2 (X), p ≤ 8 (Π), p ≤ 12 (IV). `sieve_b.log`: 32 pairs, then 17, with the same (i, M) as the author's `cand7.py`.

- Thresholds (thresholds.md): `wm.log`: W_H(m) = 4.8, 18.0, 56.4, 174.5, 478.1, 1371.8, 3845.9, 11602.4 (m = 2, …, 9) and W_M(m) = 4.8, 19.8, 76.2, 282.9, 1027.7, 3678.2, 13023.8, 45738.1, as in the author's `thresholds.txt`; for every m ≤ 30 and both bounds the maximum over types is the set, also with the base point at the smallest multiplicity. `scan5_7_31.log`: for p = 7, 11, 13, 17, 19, 23, 29, 31: 490, 1936, 3211, 6069, 6498, 6348, 2523, 2883 quadruples (29,958 in all), 0 feasible, 0 without exact certificate; AGL orbits passing Lemma B: 4, 6, 7, 7, 6, 4, 1, 1, as the author's. `stage1_37_179.log`: no multiset passes Lemma B for any prime 37 ≤ p ≤ 179.

- Counts (counts.md): `count_check.log`: first form 69, 321, 911; Theorem 10.3: s_max = 208, 956, 2571, so at least **78, 374, 1083** non-special triples (n = 12, 20, 28); Prop. 10.2: minima 2 (t = 5, c = 2), 4 (t = 6), 7 (t = 7), the last attained by the Fano plane, as the author's `local_counts.log`. `count_check2.log`: x(k) = 0, 3, 1, 0, 0 ≤ 3k − k(k − 1); the same s_max and bounds.

- Theorem V (theorem_v.md): `theorem_v_lp.log`: k = 2: no solution in the 3 cases, exact certificates; k = 1: 1 of 345 quadruples remains and has no integer solution. `theorem_v_ctrl.log`: all real nets pass; dim V = 2 for orders 20, 5, 7, and dim V = 3 occurs for order 25. `theorem_v_local.log`, `theorem_v_ext8.log`: at most 14, 21, 31 special triples on 6, 7, 8 points.
- Theorem V for every 4p (§12.5–12.7): `theorem_v4p_words.log`: 27 of 20736 quadruples for p = 3, one up to translation for p = 5, none for p = 7. The words of shape IV for p = 13 are solvable in one alignment, so that shape needs the count of Prop. 8.3. `theorem_v4p_net3.log`: no net for p = 3 (LP feasible, no integer solution); order 9 has solutions. `theorem_v4p_local.log`: 7, 12, 21 (c = 2) and 10, 14, 21 (c = 3).

`chk.py`, `chk_ag.py` and `chk2.py` read parts of `chk.py` with `exec`, so run them from this folder.

## Difference-matrix nets (notes/difference-matrix-nets.md)

- `difference-matrix/` and `difference-matrix-k5/`: the second set of programs for that note, written without reading the first set, with their output files (`vd.cpp`, `vd2.cpp`, `t2check.py`; `vsrch.cpp`, `vbf.py`, `vgb.py`, `vsym.py`).
- `difference-matrix-direct/`: the third set, direct rank computations with no theory. `direct13.cpp` (usage `direct13 p`, or `direct13 13 skip4` to skip k = 4): all 4 × p and 5 × p difference matrices, p = 7, 11, 13 (`direct11.log`, `direct13.log`). `chk.py p`: the same in Python for p = 7, 11 (`chk11.log`). `chkB.py p [cases]`: the matrices of Theorem B(a) (`chkB.log`).

C++ (e.g. `g++ -O2`; `vsrch.cpp` uses `windows.h` for timing and priority) and Python 3 with `numpy` (`vgb.py`, `vsym.py` need `sympy`). Run every program from its own folder. The whole search of Section 8.2(b) (`vsrch p type 4 0 100000 600` for p = 7, …, 23 and type = 0, 1, 2, 3) takes less than a minute.
