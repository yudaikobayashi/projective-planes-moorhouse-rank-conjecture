# 2. Special 3-nets, coherent classes and the types of 4-nets

Notation. A k-net of order n has n² points and k parallel classes of n lines each; lines of different classes meet in exactly one point. For a class i, X_i is its set of lines and L_i(P) the line of class i through the point P. For any two classes i ≠ j, P ↦ (L_i(P), L_j(P)) is a bijection from the points to X_i × X_j. A *relation* of the net is a tuple (f_i)_i, f_i : X_i → F = F_p, with Σ_i f_i(L_i(P)) = 0 for every point P; N denotes the space of relations. n = pm with p ∤ m.

For f : X → F_p put S(f) = Σ_{x∈X} ζ^{f(x)}, ζ = e^{2πi/p}. A function f : X_i → F_p is **balanced** if it takes every value exactly n/p = m times; equivalently S(cf) = 0 for all c ∈ F_p^*.

## 2.1 Relations of 3-nets

**Lemma 2.1** (for prime order: Moorhouse 2010, Theorem 3.3 and its proof; for general order it also follows from Moorhouse 1991, Theorem 4.2)**.** Let (f_1, f_2, f_3) be a relation of a 3-net of order n. Either all three f_i are constant, or all three are balanced.

*Proof.* If f_1 is constant, then f_2(L_2 P) + f_3(L_3 P) is constant; the points of one class-2 line meet every class-3 line, so f_3 is constant, and likewise f_2. Now suppose none is constant. Summing ζ^{f_1 + f_2} over the points (a bijection with X_1 × X_2) gives S(f_1)S(f_2) = Σ_P ζ^{−f_3(L_3 P)} = n·conj(S(f_3)), and cyclically. Taking absolute values, |S_1||S_2| = n|S_3| and |S_1||S_3| = n|S_2|; multiplying, |S_1|²|S_2||S_3| = n²|S_2||S_3|. Since f_1 is not constant, |S_1| < n, so S_2 S_3 = 0, and then the three equations force S_1 = S_2 = S_3 = 0. The same holds for the relation c(f_1, f_2, f_3), c ∈ F_p^*, so all S(cf_i) = 0 and each f_i is balanced. ∎

The constant relations form a 2-dimensional subspace of N. We call a 3-net **special** (over F_p) if dim N = 3, i.e. it has a nonconstant relation, unique up to scalars and constant relations. Under (E) ([`codes.md`](codes.md), Prop. 1.5) every 3-subnet of the affine plane is special. In a special 3-net {i, j, l} we write the nonconstant relation as (a, b, c) and call a its *X_i-component*; by Lemma 2.1 it is balanced, and it is determined up to a nonzero scalar and an additive constant.

## 2.2 Orthogonality (not used for the main theorem)

Let 𝒩 be a net of order n = pm with p ∤ m, and I its set of classes. For i ∈ I and J ⊂ I ∖ {i} let

W_i(J) = { g|_{X_i} : g ∈ N_{J∪{i}} } ⊂ F^{X_i}.

**Lemma 2.2.**
(a) (Any net.) If J, J' ⊂ I ∖ {i} are disjoint, then W_i(J) ⊥ W_i(J') for the standard inner product on F^{X_i}.
(b) (Inside a plane.) Let 𝒩 be an affine plane 𝒜 of order n. Under (E), for 1 ≤ |J| ≤ n − 1: dim W_i(J) = |J|, the constants lie in W_i(J), every element of W_i(J) has sum 0, and W_i(J^c) = W_i(J)^⊥, where J^c = I ∖ ({i} ∪ J).

*Proof.* (a) W_i(∅) = 0, so let J and J' be non-empty. Let g ∈ N_{J∪{i}} and g' ∈ N_{J'∪{i}}, and put K' = J' ∪ {i}.

*The class sums of g' vanish.* Let s_l = Σ_{x∈X_l} g'_l(x) for l ∈ K'. Adding the relation g' over the n points of a line of a class j ∈ J (every line of a class l ∈ K' meets it once) gives Σ_{l∈K'} s_l = 0. Adding it over the n points of a line ℓ of a class l_0 ∈ K' gives n g'_{l_0}(ℓ) + Σ_{l≠l_0} s_l = 0, so Σ_{l≠l_0} s_l = 0 because p | n. Hence s_{l_0} = 0 for every l_0 ∈ K'.

*An integer lift.* Choose G_l : X_l → ℤ with G_l ≡ g'_l (mod p) and Σ_{x∈X_l} G_l(x) = 0 exactly (change one value by a multiple of p). For every point P, Σ_{l∈K'} G_l(L_l(P)) ≡ 0 (mod p); let h(P) ∈ ℤ be this sum divided by p. For a line ℓ of a class j ∈ J, every line of each class of K' meets ℓ once, so

p Σ_{P∈ℓ} h(P) = Σ_{l∈K'} Σ_{x∈X_l} G_l(x) = 0, i.e. Σ_{P∈ℓ} h(P) = 0.

For a line ℓ ∈ X_i the class i contributes n G_i(ℓ) and the other classes of K' contribute 0, so

Σ_{P∈ℓ} h(P) = (n/p) G_i(ℓ) = m G_i(ℓ) ≡ m g'_i(ℓ) (mod p).

*The inner product.* Working modulo p and using the relation g_i(L_i(P)) = −Σ_{j∈J} g_j(L_j(P)):

m Σ_{ℓ∈X_i} g_i(ℓ) g'_i(ℓ) = Σ_{ℓ∈X_i} g_i(ℓ) Σ_{P∈ℓ} h(P) = Σ_P h(P) g_i(L_i(P)) = −Σ_{j∈J} Σ_{ℓ∈X_j} g_j(ℓ) Σ_{P∈ℓ} h(P) = 0.

Since p ∤ m, Σ_{ℓ∈X_i} g_i(ℓ) g'_i(ℓ) = 0.

(b) The kernel of the restriction N_{J∪{i}} → F^{X_i} is N_J, so dim W_i(J) = C(|J|+1, 2) − C(|J|, 2) = |J|. Constants: (1 on X_i, −1 on one class of J). Sum 0: [`codes.md`](codes.md), Lemma 1.2. The complementary statement follows from (a) and dim W_i(J) + dim W_i(J^c) = n, the form being nondegenerate. ∎

(Inside a plane, (a) for J ∪ J' ∪ {i} ≠ I also follows from Lemma 1.2 and H ⊂ H^⊥: both relations are words of H whose supports meet only in X_i.)

The inner product of a balanced function with itself is m Σ_{s∈F_p} s² = m(p−1)p(2p−1)/6 ≡ 0 for p ≥ 5.

So the orthogonality (a) is a property of nets; what needs the plane, and (E), is the equality in (b), through the dimension count. The assumption p ∤ m cannot be dropped in (a): among 7 parallel classes of AG(2, 9) with p = 3 there are triples (i, J, J') with W_i(J) not orthogonal to W_i(J').

Checked in AG(2, 5) and AG(2, 7) for i = 0 and all J (30 and 126 sets): [`code/independent/chk_ag.py`](../code/independent/chk_ag.py). Lemma 2.2(a) for nets that are not known to lie in a plane (the group nets on Z_5 × F_4 and Z_7 × F_4 with 5 classes, orders 20 and 28: all 125 triples (i, J, J') each), and its failure for 7 classes of AG(2, 9) with p = 3 (70 of 2107 triples): [`code/independent/chk_net_orth.py`](../code/independent/chk_net_orth.py).

## 2.3 Coherent classes

Let a net of order n = pm (p ∤ m, **m ≥ 2**) contain classes 1, 2 and further classes j ∈ J_0 such that every 3-subnet {1, 2, j} (j ∈ J_0) is special. Let (a_j, b_j, γ_j) be its nonconstant relation (on X_1, X_2, X_j). Two classes j, j' ∈ J_0 are **coherent** (with respect to 1, 2) if

a_{j'} = λ a_j + const on X_1 and b_{j'} = μ b_j + const on X_2

for some λ, μ ∈ F_p (they are then nonzero, as the a's and b's are not constant). Coherence is an equivalence relation.

**Lemma 2.3.** If the classes in J_0 are pairwise coherent, then |J_0| ≤ min(p, m) − 1.

*Proof.* Fix j_0 ∈ J_0 and put a = a_{j_0}, b = b_{j_0}. Rescaling each relation and moving constants into γ_j, we may write, for each j ∈ J_0 and every point P,

λ_j a(L_1 P) + μ_j b(L_2 P) + γ_j(L_j P) = 0, with λ_j, μ_j ∈ F_p^*.

(i) |J_0| ≤ p − 1. For j ≠ j' in J_0, P ↦ (L_j P, L_{j'} P) is a bijection onto X_j × X_{j'} and γ_j, γ_{j'} are balanced, so (γ_j(L_j P), γ_{j'}(L_{j'} P)) takes every value of F_p² exactly m² times. If μ_j/λ_j = μ_{j'}/λ_{j'}, then γ_{j'}(L_{j'}P) is a fixed multiple of γ_j(L_j P) for all P, which is impossible. So the ratios μ_j/λ_j are distinct elements of F_p^*.

(ii) |J_0| ≤ m − 1. Fix s, t ∈ F_p and let B = {P : a(L_1 P) = s, b(L_2 P) = t}; it has m² points (m lines of X_1 with a = s, m lines of X_2 with b = t, each pair meeting once). A line of class 1 with a = s meets B in m points, and so does a line of class 2 with b = t. For j ∈ J_0, the class-j lines through points of B are those with γ_j = u := −(λ_j s + μ_j t); there are m of them. Such a line meets the m class-1 lines with a = s in m points, and at each of them the relation forces b = t (μ_j ≠ 0), so it meets B in exactly m points. Two of these lines from different classes meet in a point of the net, and that point lies in B: for classes 1 and j (or 2 and j) by the relation as above, and for j ≠ j' in J_0 because the two equations λ_j a + μ_j b = λ_j s + μ_j t and λ_{j'} a + μ_{j'} b = λ_{j'} s + μ_{j'} t have the unique solution (a, b) = (s, t), the ratios μ_j/λ_j being distinct by (i). Hence B, with the restrictions of the lines of classes 1, 2 and J_0, is a (|J_0| + 2)-net of order m. A k-net of order m ≥ 2 has k ≤ m + 1. ∎

For n = 12, 20, 28 (p = 3, 5, 7, m = 4) the bound is |J_0| ≤ 2, 3, 3. The bound is attained for n = 20: on Z_5 × F_4 the classes x, y and x + φ_j(y) with φ_j = (multiplication by λ_j on Z_5, by 1, ω, ω² on F_4) give three pairwise coherent classes, and the 5-net has dim N = 10 = C(5, 2) ([`code/independent/chk2.py`](../code/independent/chk2.py)); and for n = 12 by the product of AG(2, 4) and AG(2, 3) ([`code/independent/prodnet.py`](../code/independent/prodnet.py)).

**Remark 2.4 (not used).** If {1} ∪ J is pairwise coherent with |J| = d + 1 ≤ p (in the sense that all the X_1-components are affine images of one function a), then a^d ∈ W_1(J): the d-th powers of d + 2 distinct linear forms in two variables are dependent, with all coefficients nonzero since C(d, k) ≢ 0 (mod p). Combined with Lemma 2.2 this rules out two disjoint coherent families J, J' sharing the same a with |J| + |J'| ≥ p + 1, because Σ_x a(x)^{p−1} = −m ≢ 0.

## 2.4 The types of a 4-net with four special 3-subnets

Let K = {1, 2, 3, 4} be a 4-net of order n with p ∥ n (any prime p) such that

- each of its four 3-subnets is special, and
- dim N = 6 (the constant relations have dimension 3, so dim N/const = 3).

Under (E) both hold for every 4 classes of the affine plane. Let t_i ∈ N be the nonconstant relation of the 3-subnet *without* class i, extended by 0 on X_i. We work in N/const.

**Proposition 2.5.**
(a) t_1, …, t_4 are pairwise linearly independent in N/const; they span a subspace of dimension 2 or 3.
(b) If they span dimension 2 (**coherent type**), then classes 3 and 4 are coherent with respect to 1 and 2 in the sense of §2.3 (and, by symmetry, any two classes are coherent with respect to the other two).
(c) If they span dimension 3, there is exactly one linear relation Σ γ_i t_i ≡ 0 (mod constants), and at most one γ_i is 0. We say the net is of **type I** if all γ_i ≠ 0 and of **type II_v** if γ_v = 0.
(d) For distinct i, j, l, v: the X_i-components of t_j and t_l are proportional modulo constants iff there is a relation γ_i t_i + γ_j t_j + γ_l t_l ≡ 0 with γ_j, γ_l not both zero (i.e. a relation with γ_v = 0). So in type I the three components on each X_i are pairwise non-proportional, and in type II_v the components of t_j, t_l on X_i (i, j, l ≠ v) are proportional.

*Proof.* (a) t_i is 0 on X_i, while for j ≠ i the X_i-component of t_j is non-constant (Lemma 2.1). If t_i ≡ c t_j then on X_i, 0 ≡ c·(non-constant), so c = 0, a contradiction. The span lies in the 3-dimensional N/const.
(b) t_4 = (a_3, b_3, γ_3, 0) and t_3 = (a_4, b_4, 0, γ_4) (notation of §2.3) are independent, so t_1 ≡ αt_4 + βt_3. On X_1 this reads αa_3 + βa_4 ≡ 0 (mod constants). If β = 0 then α = 0, impossible; so a_4 ≡ (−α/β)a_3. The same with t_2 on X_2 gives b_4 ≡ μ b_3.
(c) If two coefficients were 0, two of the t's would be dependent, contradicting (a).
(d) If αt_j + βt_l has constant X_i-component, then (after moving the constant) it is a relation of the 3-subnet without i, so it is ≡ c t_i. Conversely, restrict the relation to X_i, where t_i = 0. ∎

The point of the main argument is to show that, for n = 4p (p any odd prime), types I and II cannot occur ([`lemma_x.md`](lemma_x.md), [`order_4p.md`](order_4p.md)). Then every 4 classes are of coherent type, and Lemma 2.3 gives a contradiction ([`assembly.md`](assembly.md)).

## 2.5 Models (not used for the main theorem)

- **Generalized Hadamard model of type I.** If every X_i-component a^i_{jl} of the 3-net {i, j, l} is v_j − v_l for the rows v_j of a generalized Hadamard matrix GH(p, m) (rows pairwise "difference balanced"), all 4-subnets are of type I and the components on X_i span a totally isotropic subspace (p ≥ 5) of dimension n − 2 inside the nondegenerate space 1^⊥/⟨1⟩ of dimension n − 2, which is impossible. This rules out only the most symmetric type-I configuration; the general case needs [`lemma_x.md`](lemma_x.md).
- **Group nets.** For G = Z_p × E (|E| = m, p ∤ m) and an orthomorphism θ of G, the 4-net with classes x, y, x + y, x + θ(y) has four special 3-subnets only if π∘θ = λπ + const (π : G → Z_p), and then it is of coherent type. Computations on Z_5 × Z_2² (n = 20): 10 random orthomorphisms give dim N = 5 with exactly the 3-net (x, x + y, x + θy) not special; 6 orthomorphisms with π∘θ = λπ and a non-linear E-part give dim N = 6, four special 3-subnets and coherent type ([`code/independent/chk.py`](../code/independent/chk.py), log `chk_p5.log`). So types I and II do not arise from such group nets; they would need a construction without a group.
