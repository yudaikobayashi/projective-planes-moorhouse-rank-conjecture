# Author's programs

Python 3 (tested with 3.12), `numpy`, `scipy` (HiGHS LP), `ortools` (CP-SAT); `cand7.py` and `cand7b.py` also need `mpmath` and `sympy`. Run every command from this folder. Each run takes seconds to a few minutes on one core. The solver status names in the logs (`INFEASIBLE`, `OPTIMAL`) are those of the solvers: `INFEASIBLE` means that the constraints give a contradiction.

| program | what it does | note | log |
|---|---|---|---|
| `chk_dual.py` | control for the duality: in AG(2, p), p = 3, 5, 7, computes d(K) for all initial segments and random K and checks d(K) = C(k, 2) and d(K^c) − d(K) = n(n+1−2k)/2 | codes.md, Thm. 1.3 | `chk_dual.log` |
| `supp1.py p` | type I: enumerates the support patterns allowed by rule (R) | lemma_x.md, Prop. 3.2 | `supp1_p.log` |
| `supp2.py p` | type II_4: the same | lemma_x.md, Prop. 3.2 | `supp2.log` |
| `qlp.py p m` | the LP of §3.3: which quadruples (g_1, …, g_4) admit q ≥ 0 with the six marginals p² g_i g_j | lemma_x.md, Prop. 3.3 | `qlp_p_m.log` |
| `qint.py p m` | the same with integer q (CP-SAT) | lemma_x.md, Prop. 3.3 | `qint_p_m.log` |
| `star20.py [k1 k2 l1 l2]` | n = 20, g = J − x^0: CP-SAT search for F in the coordinates of §3.4; with no arguments runs all 192 tuples with k1 ≠ k2 (κ_1 = κ_2 is covered by `starg.py` and by the independent programs) | lemma_x.md, Prop. 3.5 | `star20_results.txt` |
| `starg.py p g` | a second encoding for a general multiplicity g (state (c_3, e_3, e_4) per point); runs all (κ_1, κ_2, λ_1, λ_2) ∈ (F_p^*)⁴ | lemma_x.md, Prop. 3.5; assembly.md §4.3 | `starg_p_g.txt` |
| `star_gen.py p S fams k1 k2 l1 l2 [tl] [check]` | `star20.py` with a chosen value set S of ψ and a chosen subset of the constraint families; used for controls (order 25 with S = 01234, and R + C only) | lemma_x.md, §3.5 controls | `star_gen_controls.log` |
| `mscan.py m p_from p_to [--nofilter]` | order pm, scan over primes: g_1 up to AGL(1, p), Lemma B prefilter, homometric g_2..g_4, convolution identities, small LP | order_4p.md, §5.3; thresholds.md, Prop. 9.9 (m = 5) | `mscan_4.txt`, `mscan_4_nofilter.txt`, `mscan_5.txt` |
| `supp4.py p` | independent type (dim V = 4): all support patterns (S_1, …, S_4) allowed by (F1), (F2), (R), torus fixed by three normalisations (CP-SAT); writes `supp4_p.txt` | theorem_u.md, Prop. 6.2 | `supp4_p.log`, `supp4_p.txt` |
| `supp4_an.py p` | re-checks each pattern in `supp4_p.txt` by a plain loop over all δ; sizes, k on the coordinate lines, whether S_i is a line | theorem_u.md, Prop. 6.2 | appended to `supp4_p.log` |
| `flat2d.py p m` | flat distributions on F_p² with Fourier support on k lines: all h with constant autocorrelation, then all k-tuples, integrality and N ≥ 0 | theorem_u.md, §6.5 (p = 7, k = 2, 3) | `flat2d_7_4.log` |
| `sieve7.py` | m = 4, 11 ≤ p ≤ 2048: the pairs (p, k), k even, allowed for degree k/2 by k² ≤ 16(p − 1) and "each residue at most k/2 times" | theorem_u_4p.md, §8.6 (control) | `sieve7.log` |
| `cand7.py` | for the pairs of `sieve7.py`: all (i, b, β) with r² = −pΣβ_jη_j positive in every conjugate and ≤ 16p²/3 (60 digits); writes `cand7.pkl` | theorem_u_4p.md, §8.6 (control) | `cand7.log` |
| `thresholds.py` | thresholds of §9: for m = 2..20, the bounds (H) (Hermite) and (Mk) (Minkowski) of Theorem 9.5 maximised over all multiplicity types (base point at the largest multiplicity), and p_ind(m) of Theorem 9.4 | thresholds.md, §9.3, §9.4 | `thresholds.txt` |
| `cand7b.py` | reads `cand7.pkl` (run `cand7.py` first) and sorts the survivors by the factorisation of M | theorem_u_4p.md, §8.6 (control) | `cand7b.log` |
| `count_bound.py` | the first form of the counting bound (exact rationals): largest number of special triples, n = 12, 20, 28 | counts.md, Remark 10.4 | `count_bound.log` |
| `local_counts.py t c [tl]` | the least number of non-special triples among t classes under the closure rules (a), (b) (CP-SAT) | counts.md, Prop. 10.2 | `local_counts.log` |
| `v_lp3.py` | Theorem V, k = 1 and k = 2: LP for the distributions of ψ_1, …, ψ_4, no normalisation (also writes `lp3_feasible.txt`, not included) | theorem_v.md, Thm. 12.1 | `v_lp3.log` |
| `v_verify_k.py` | the support triples (cosets of H), homometric pairs, k = 2 with integers | theorem_v.md, Thm. 12.1 | `v_verify_k.log` |
| `v_k1_sat.py [25]`, `v_k1_sat2.py [25]` | the last case k = 1: search in two encodings (CP-SAT; CaDiCaL, needs `python-sat`); 25: control of order 25 | theorem_v.md, Thm. 12.1 | `v_k1_sat.log` |
| `v_ctrl_real.py` | control: group nets on Z_5 × Z_2² | theorem_v.md, §12.4 | `v_ctrl_real.log` |
| `v_maxspecial.py m`, `v_aab_check.py` | largest number of special triples on m points under the two rules; the configuration with 657 | theorem_v.md, §12.3 | `v_counts.log` |
| `v4p_lp_word.py 3`, `7`, `7 star` | Theorem V for p = 3, 7: LP for the words (all 20736 quadruples for p = 3; k = 2 and the difference-set case for p = 7; `7 star`: the structure (*), output not included: 735 of 12005 quadruples pass the convolution identities, none is solvable) | theorem_v.md, §12.5 | `v4p_lp_word.log` |
| `v4p_net3.py [9]`, `v4p_net3b.py [9]` | p = 3: search for the net of order 12 in two encodings (CP-SAT; CaDiCaL, needs `python-sat`); 9: control of order 9 | theorem_v.md, §12.5 | `v4p_net3.log` |
| `v4p_ctrl_real.py seed nth p` | control: group nets on Z_p × Z_2² | theorem_v.md, §12.7 | `v4p_ctrl_real.log` |
| `v4p_maxspecial.py m c` | largest number of special triples on m points under the two rules, c = 2 or 3 | theorem_v.md, §12.6 | `v4p_maxspecial.log` |

Results:

- `supp1_*.log`, `supp2.log`: every allowed pattern is one direction per class; type I has 0, 6, 20 patterns for p = 3, 5, 7.
- n = 20: `qlp_5_4.log`, `qint_5_4.log`: 13 classes remain, all g_i = J − x^{u_i}. `star20_results.txt`: contradiction in all 192 cases; `starg_5_01111.txt`: contradiction in all 256 cases. `star_gen_controls.log`: order 25 (S = F_5): an assignment is found and checked to be a 4-net; order 20 with only families R + C: an assignment is found; with all families: contradiction.
- n = 12: `qlp_3_4.log`, `qint_3_4.log`: 5 classes remain, all g_i = J + x^{u_i}. `starg_3_211.txt`: contradiction in all 16 cases. Control `starg_3_111.txt` (p = 3, g = J, order 9): assignments found in 12 of 16 cases.
- n = 28: `qlp_7_4.log`: none of the 1135 classes remains.
- m = 4: `mscan_4.txt` (5 ≤ p ≤ 223): no solvable case for p ≥ 7; for p ≥ 23 no orbit passes Lemma B. `mscan_4_nofilter.txt`: the same without the Lemma B prefilter (5 ≤ p ≤ 17). These were not re-run for this repository.
- Side remarks (assembly.md §4.3, not re-run): `qlp_5_3.log` (n = 15), `qlp_7_3.log` (n = 21), `qlp_7_5.log` (n = 35); `qlp_3_5.log`, `qlp_3_7.log`, `qlp_3_8.log`, `qlp_5_6.log`, `qlp_5_8.log` are LP data for the guess in assembly.md §4.3.

- Theorem U (theorem_u.md): `supp4_3.log`, `supp4_5.log`, `supp4_7.log`: 1, 3, 8 patterns, all re-checked (`ok True`); for p = 7, 5 linear, 2 with |S_i| = 14 (k = 2), 1 with |S_i| = 18 (k = 3). `flat2d_7_4.log`: k = 3: no N; k = 2: 49 N, all twice a cross. This program assumes flatness, which is justified only for k = 3 (theorem_u.md, Lemma 6.4); k = 2 without flatness is in the independent `k23_check.py` and `k2_lp.py`. `supp4_11.*` (p = 11: 9 linear patterns, 1 with k = 5) is a side computation, not used.

- Thresholds (thresholds.md): `thresholds.txt`: columns `Mink(sets)`, `Mink(max,shape)` = W_M(m) and the maximising type, `Herm(sets)`, `Herm(max,shape)` = W_H(m) (for m ≥ 10 with Blichfeldt's upper bound for γ_r, not used in any statement), `indep` = p_ind(m), and 7^{m−1}. For every m ≤ 20 the maximum is attained by a set. `mscan_5.txt` (`python mscan.py 5 7 179`): no solvable case for 7 ≤ p ≤ 179; orbits passing Lemma B: 4, 6, 7, 7, 6, 4, 1, 1 for p = 7, …, 31 and 0 for p ≥ 37.

- Theorem U for every 4p (theorem_u_4p.md, §8.6, control only): `sieve7.log`: 32 pairs; `cand7.log`: survivors in 17 pairs, none for p ≥ 79 and none for d = 4 with p ≥ 73; `cand7b.log`: the same survivors sorted by M. The proof of §8 does not use these programs.

- Counts (counts.md): `count_bound.log`: at least 69, 321, 911 non-special triples (first form). `local_counts.log` (runs `5 2`, `6 2`, `6 3`, `7 2`, `7 3`): minima 2, 4, 4, 7, 7, all `OPTIMAL`; for t = 7 the non-special triples of the optimum are the lines of a Fano plane. (t = 8 did not finish in 900 s and is not used.)

`starg_run.log` and `star20_run.log` are the console output of the runs.

## Difference-matrix nets (notes/difference-matrix-nets.md)

The folders `difference-matrix/` (k = 4 and Theorem B) and `difference-matrix-k5/` (k = 5) hold the first set of programs for that note, with their output files. C++ (any C++11 compiler, e.g. `g++ -O2`) and Python 3 with `numpy`; `gbcount.py`, `gbcount2.py` and `symcheck.py` need `sympy`. Run every program from its own folder; each has a usage line at the top. Section 8 of the note says what each program establishes. The input lists for p = 17 used by `check_r.py` (`e17.txt`, `r17.txt`, 5 MB) are not included; `enum4b.cpp` and `rankds.cpp` regenerate them.
