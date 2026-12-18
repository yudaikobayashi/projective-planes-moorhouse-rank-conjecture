# Author's programs

Python 3 (tested with 3.12), `numpy`, `scipy` (HiGHS LP), `ortools` (CP-SAT). Run every command from this folder. Each run takes seconds to a few minutes on one core. The solver status names in the logs (`INFEASIBLE`, `OPTIMAL`) are those of the solvers: `INFEASIBLE` means that the constraints give a contradiction.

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
| `mscan.py m p_from p_to [--nofilter]` | order pm, scan over primes: g_1 up to AGL(1, p), Lemma B prefilter, homometric g_2..g_4, convolution identities, small LP | order_4p.md, §5.3 | `mscan_4.txt`, `mscan_4_nofilter.txt` |

Results:

- `supp1_*.log`, `supp2.log`: every allowed pattern is one direction per class; type I has 0, 6, 20 patterns for p = 3, 5, 7.
- n = 20: `qlp_5_4.log`, `qint_5_4.log`: 13 classes remain, all g_i = J − x^{u_i}. `star20_results.txt`: contradiction in all 192 cases; `starg_5_01111.txt`: contradiction in all 256 cases. `star_gen_controls.log`: order 25 (S = F_5): an assignment is found and checked to be a 4-net; order 20 with only families R + C: an assignment is found; with all families: contradiction.
- n = 12: `qlp_3_4.log`, `qint_3_4.log`: 5 classes remain, all g_i = J + x^{u_i}. `starg_3_211.txt`: contradiction in all 16 cases. Control `starg_3_111.txt` (p = 3, g = J, order 9): assignments found in 12 of 16 cases.
- n = 28: `qlp_7_4.log`: none of the 1135 classes remains.
- m = 4: `mscan_4.txt` (5 ≤ p ≤ 223): no solvable case for p ≥ 7; for p ≥ 23 no orbit passes Lemma B. `mscan_4_nofilter.txt`: the same without the Lemma B prefilter (5 ≤ p ≤ 17). These were not re-run for this repository.
- Side remarks (assembly.md §4.3, not re-run): `qlp_5_3.log` (n = 15), `qlp_7_3.log` (n = 21), `qlp_7_5.log` (n = 35); `qlp_3_5.log`, `qlp_3_7.log`, `qlp_3_8.log`, `qlp_5_6.log`, `qlp_5_8.log` are LP data for the guess in assembly.md §4.3.

`starg_run.log` and `star20_run.log` are the console output of the runs.
