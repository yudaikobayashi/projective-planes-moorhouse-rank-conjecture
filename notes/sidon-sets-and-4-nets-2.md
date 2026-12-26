# Sidon sets and 4-nets of prime order II: two equal classes and two scalar multiples

This note continues `sidon-sets-and-4-nets.md`, cited as [SN]. Its sections are numbered 9–16 so that
references do not collide with §1–§8 of [SN]; "Lemma 1.1", "(S1)", "Corollary 2.1", "Theorem M" always refer
to [SN], and results of this note are Proposition P, Theorem S, Lemma G, Lemma T and the statements
numbered 12.1–14.1.

Notation is that of [SN]. Throughout, p ≥ 5 is prime, V = F_p^d, ζ = e^{2πi/p}, ψ(x) = ζ^x, A ⊂ V is a set with
|A| = p, S(u) = S_A(u) = Σ_{a∈A} ψ(u·a), ρ = |S|², R_X(v) = #{(x, x′) ∈ X² : x + x′ = v}, and σ_t (t ∈ F_p^*) is the
automorphism ζ ↦ ζ^t of Q(ζ), so that σ_t(S(u)) = S(tu) and σ_{−1} is complex conjugation. χ is the quadratic
character of F_p, Q ⊂ F_p^* the group of nonzero squares, g := Σ_{j∈F_p^*} χ(j)ζ^j the quadratic Gauss sum, and
p* := χ(−1)p. For λ ∈ F_p^*, λA := {λa : a ∈ A}.

[SN, Theorem M] treats zero-sum orthogonal arrays on (A, A, A, B) with A Sidon: then B = −3A, and A lies in a
plane if ord_p(−3) = (p − 1)/2. Here the configuration is (A, A, μA, νA) up to translations, with arbitrary
μ, ν ∈ F_p^*; the case of [SN] is {μ, ν} = {1, −3}.

---

## 9. Statements

For μ, ν ∈ F_p^* and c ∈ V consider the multiset identity

  (E) A + A = (−μ)A + (−ν)A + c,  equivalently  S(u)² = ψ(u·c)·S(−μu)·S(−νu) for all u ∈ V.

(The second form is the Fourier transform of the first.) It holds trivially for μ = ν = −1, c = 0.

**Proposition P.** If there is a zero-sum orthogonal array on (A + t₁, A + t₂, μA + t₃, νA + t₄), then (E) holds
with c = −(t₁ + t₂ + t₃ + t₄).

**Theorem S.** Let p ≥ 5 be prime, A ⊂ F_p^d with |A| = p, μ, ν ∈ F_p^*, (μ, ν) ≠ (−1, −1), c ∈ V, and assume (E).
Put H := ⟨−μ, −ν⟩ ⊂ F_p^*.

 (a) If μ + ν ≠ −2, then (−μ)A = A + w₁ and (−ν)A = A + w₂, where
   w₁ = −(1 + μ)c/(2 + μ + ν), w₂ = −(1 + ν)c/(2 + μ + ν).
   (Conversely, (−μ)A = A + w₁ and (−ν)A = A + w₂ imply (E) with c = −w₁ − w₂, for any A.)

From now on let A be a Sidon set.

 (b) If μ + ν = −2, then c = 0. For every u ∈ V with S(u) ≠ 0 there are a unique γ(u) ∈ F_p and a
   homomorphism ξ_u : H → {±1} with ξ_u(−μ) = ξ_u(−ν), such that R := ζ^{−γ(u)} S(u) satisfies σ_h(R) = ξ_u(h)R for all
   h ∈ H. The fibre sizes n_j := #{a ∈ A : u·a = γ(u) + j} (j ∈ F_p) satisfy:
   if ξ_u = 1, then n_{hj} = n_j for all h ∈ H;
   if ξ_u ≠ 1, then n₀ = 1, all n_j ∈ {0, 1, 2}, and e_j := n_j − 1 satisfies e_{hj} = ξ_u(h)e_j for all h ∈ H.
 (c) If μ + ν = −2 and H ⊇ Q, then A is contained in a 2-dimensional affine subspace Π, there are affine
   coordinates on Π in which A = {(t, t²) : t ∈ F_p}, and χ(μν) = 1.
 (d) Conversely, the parabola A = {(t, t²)} ⊂ F_p² satisfies (E) for some c if and only if (μ, ν) = (−1, −1), or
   μ + ν = −2 and χ(μν) = 1; in both cases c = 0.

The proof of (c) is by hand for every p ≥ 5; no computation is used. For p = 5 no pair (μ, ν) has μ + ν = −2 and
χ(μν) = 1, so for p = 5 part (c) says that (E) with μ + ν = −2 has no Sidon solution at all.

**Corollary (nets).** Let a 4-net of prime order p ≥ 5 be embedded as a zero-sum orthogonal array on
(A₁, …, A₄) ⊂ F_p^d by d relations that are independent modulo constant tuples [SN, §1.4]. Assume A₁ is a Sidon
set, A₂ is a translate of A₁, and A₃, A₄ are translates of μA₁, νA₁ (μ, ν ∈ F_p^*). Then μ + ν = −2, μ ≠ −1, and the
four translation vectors can be removed simultaneously: after translating the classes the configuration
is (A, A, μA, νA) with zero-sum rows. If moreover ⟨−μ, −ν⟩ ⊇ Q, then d = 2, A is an affine image of the
parabola {(t, t²)}, and χ(μν) = 1.

*Coverage.* With {μ, ν} = {1, −3}, (E) is identity (b) of [SN, Theorem M], and part (c) contains
[SN, Theorem M (d)] and extends it to the primes with ord_p(−3) = (p − 1)/4, p ≡ 5 (mod 8)
(p = 37, 157, 349, 373, 397 for p < 400; Lemma 14.1), with the sharper conclusion that A is a parabola; the
conclusion χ(μν) = χ(−3) = 1 is p ≡ 1 (mod 3), which is [SN, Theorem M (a)] in the covered cases. For a fixed prime, most pairs (μ, −2 − μ) with χ(μν) = 1 satisfy the
hypothesis of (c): for p < 60 the only exceptions are (p, μ) = (29, 5), (37, 6), (41, 16), (43, 2), (53, 11), up to
μ ↔ ν. Not covered are the pairs for which ⟨−μ, −ν⟩ has index ≥ 3 in F_p^*; for {μ, ν} = {1, −3} these are
p = 61, 67, 73, 103, 151, 193, 271, 307, 313, 367 among the primes p ≡ 1 (mod 3), p < 400.

*Parabolas.* For the parabola A = {(t, t²)} one has λA = {(t, t²/λ)}. So four parabolas {(t, α_i t²)} are
(λ₁A, …, λ₄A) with λ_i = 1/α_i, and by (a) and the Corollary, when two of the α_i are equal a zero-sum orthogonal
array on them forces Σ_i λ_i = 0.

*Where the hypotheses are used.* Lemma G and part (a) use only (E) and |A| = p. The Sidon property is used
in (b) for c = 0, in Lemma T, and throughout (c). p ≥ 5 is used in Lemma 13.1 (3(p − 1)/2 > p); the heavy
directions of §13 occur only for H = Q, which forces p ≥ 11 (Lemma 13.2), and the count in Proposition 13.3
uses (3p − 9)/2 > p, i.e. p ≥ 11. In (b) and (c), μ ≠ ν and μ ≠ −1 ≠ ν hold automatically (μ = ν or μ = −1 with
μ + ν = −2 gives (μ, ν) = (−1, −1)).

---

## 10. Proof of Proposition P; the Galois lemma

*Proof of Proposition P.* Write the rows as (a₁ + t₁, a₂ + t₂, μa₃ + t₃, νa₄ + t₄) with a_i ∈ A; then
a₁ + a₂ = c − μa₃ − νa₄ with c = −Σ t_i. By strength 2 the pairs (a₁, a₂) run over A² exactly once, and so do the
pairs (a₃, a₄). Hence
S(u)² = Σ_rows ψ(u·(a₁ + a₂)) = ψ(u·c) Σ_rows ψ(−μ u·a₃) ψ(−ν u·a₄) = ψ(u·c) S(−μu) S(−νu). ∎

**Lemma G.** Let A ⊂ V with |A| = p satisfy (E), let H := ⟨−μ, −ν⟩, and let u ∈ V with s := S(u) ≠ 0. Then there
are ε ∈ {±1} and j₁, j₂ ∈ F_p such that

  σ_{−μ}(s) = ε ζ^{j₁} s,  σ_{−ν}(s) = ε ζ^{j₂} s,  j₁ + j₂ = −u·c,  (1 + μ) j₂ = (1 + ν) j₁.

*Proof.* Put s_t := σ_t(s) = S(tu) for t ∈ F_p^*; these are the Galois conjugates of s, so all are nonzero.
(E) at the point tu reads

  s_t² = ζ^{t u·c} s_{−μt} s_{−νt}  for all t ∈ F_p^*.   (10.1)

We use twice the following remark: *if M is a nonempty subset of a finite group Γ, x₁, x₂ ∈ Γ, and
Mx₁ ∪ Mx₂ ⊂ M, then M is a union of left cosets of ⟨x₁, x₂⟩* (in a finite group the semigroup generated by
x₁, x₂ is the subgroup they generate).

*Absolute values.* Let x_t := log |s_t|. By (10.1), 2x_t = x_{−μt} + x_{−νt}. Fix a coset tH and let M ⊂ tH be the set
of points where x is maximal on tH. For t₀ ∈ M, x_{−μt₀} and x_{−νt₀} are ≤ x_{t₀} and average to x_{t₀}, so both are
equal to it; thus M(−μ) ∪ M(−ν) ⊂ M and M = tH. Hence |s_{ht}| = |s_t| for all h ∈ H, t ∈ F_p^*.

*Valuations.* For a nonzero prime ideal 𝔓 of Z[ζ] let f(𝔓) := v_𝔓(s) ≥ 0. As v_𝔓(σ(s)) = f(σ⁻¹𝔓) and ζ is a unit,
(E) at u gives 2f(𝔓) = f(σ_{−μ}⁻¹𝔓) + f(σ_{−ν}⁻¹𝔓). Fix 𝔓, and let Γ := {σ_h : h ∈ H}. The set of σ ∈ Γ at which
σ ↦ f(σ𝔓) is maximal is closed under right multiplication by σ_{−μ}⁻¹ and σ_{−ν}⁻¹ (same averaging argument,
applied to the prime σ𝔓), so it is all of Γ. Thus v_𝔓(σ_h(s)) = f(σ_h⁻¹𝔓) = f(𝔓) for every 𝔓 and h ∈ H: the ideals
(σ_h(s)) and (s) of the Dedekind domain Z[ζ] are equal.

*Units.* So η_h := σ_h(s)/s is a unit of Z[ζ] for h ∈ H. Its conjugates σ_t(η_h) = s_{ht}/s_t have absolute value 1.
By Kronecker's theorem [K] η_h is a root of unity, and the roots of unity of Q(ζ) are ±ζ^j. Write
σ_{−μ}(s) = ε₁ζ^{j₁}s and σ_{−ν}(s) = ε₂ζ^{j₂}s. Then (E) reads s² = ε₁ε₂ ζ^{u·c + j₁ + j₂} s²; as −1 is not a power of ζ,
ε₁ = ε₂ =: ε and j₁ + j₂ = −u·c. Finally σ_{−ν}(σ_{−μ}(s)) = ε ζ^{−νj₁} σ_{−ν}(s) = ζ^{j₂ − νj₁} s and, symmetrically,
σ_{−μ}(σ_{−ν}(s)) = ζ^{j₁ − μj₂} s; the two automorphisms commute, so j₂ − νj₁ = j₁ − μj₂. ∎

---

## 11. Proof of Theorem S (a), (b)

*(a).* Let μ + ν ≠ −2 and S(u) ≠ 0. The linear system j₁ + j₂ = −u·c, (1 + ν)j₁ − (1 + μ)j₂ = 0 has determinant
−(2 + μ + ν) ≠ 0 and solution j₁ = u·w₁, j₂ = u·w₂ with w₁, w₂ as in the statement. Thus
S(−μu) = ε(u) ψ(u·w₁) S(u); if S(u) = 0 both sides vanish, since S(−μu) = σ_{−μ}(S(u)) for u ≠ 0 (and S(0) = p ≠ 0).
Squaring, S(−μu)² = ψ(2u·w₁) S(u)² for all u. The left side is the Fourier transform of R_{(−μ)A}, the right side
that of R_{A+w₁}; so R_{(−μ)A} = R_{A+w₁}. For a p-point set X, R_X(v) is odd iff v ∈ 2X [SN, proof of
Corollary 2.1 (ii)]. Hence 2(−μ)A = 2(A + w₁), i.e. (−μ)A = A + w₁. In the same way (−ν)A = A + w₂. The converse
is immediate: (−μ)A + (−ν)A = A + A + w₁ + w₂. ∎

*(b).* Let μ + ν = −2 and μ ≠ −1, so 1 + ν = −(1 + μ) ≠ 0. For S(u) ≠ 0 Lemma G gives (1 + μ)j₂ = −(1 + μ)j₁, so
j₁ + j₂ = 0 and u·c = 0. Thus S vanishes outside the hyperplane c^⊥ if c ≠ 0, and then
1_A(x) = p^{−d} Σ_u S(u)ψ(−u·x) is invariant under x ↦ x + c, i.e. A = A + c and Δ_A(c) = p > 1, contradicting the
Sidon property. So c = 0.

Define γ = γ(u) by (1 + μ)γ = −j₁ and put R := ζ^{−γ}s. Then
σ_{−μ}(R) = ζ^{μγ}·εζ^{j₁}s = ε ζ^{(1+μ)γ + j₁} R = εR, and σ_{−ν}(R) = ε ζ^{(1+ν)γ + j₂} R = εR because
(1 + ν)γ + j₂ = −(1 + μ)γ + j₂ = j₁ + j₂ = 0. The set {h ∈ F_p^* : σ_h(R) = ±R} is a subgroup containing −μ and −ν, hence
H, and h ↦ σ_h(R)/R is a homomorphism ξ_u : H → {±1} with ξ_u(−μ) = ξ_u(−ν) = ε. Uniqueness of γ: if ζ^{−γ′}s also
satisfies σ_{−μ}(R′) = ±R′, then R′ = ζ^{γ−γ′}R gives σ_{−μ}(R′) = ±ζ^{−(1+μ)(γ−γ′)}R′, so (1 + μ)(γ − γ′) = 0.

Now R = Σ_j n_j ζ^j and σ_h(R) = Σ_j n_{j/h} ζ^j. Recall that Σ_j b_j ζ^j = 0 (b_j ∈ Q, j ∈ F_p) iff all b_j are equal.
If ξ_u(h) = 1, then n_{j/h} − n_j is a constant with sum 0, so n_{j/h} = n_j for all j. If ξ_u(h) = −1, then n_{j/h} + n_j is a
constant κ with pκ = 2p; so κ = 2, n₀ = 1 (take j = 0) and e_{j/h} = −e_j. Hence e_{hj} = ξ_u(h)e_j for all h ∈ H in
both cases. If ξ_u ≠ 1, choose h with ξ_u(h) = −1: e_j = −e_{hj} ≤ 1 and e_j ≥ −1, so n_j ∈ {0, 1, 2}. ∎

---

## 12. The three-term-progression identity

**Lemma T.** For every Sidon set A ⊂ F_p^d with |A| = p,

  Σ_{u∈V} S(u)² conj S(2u) = p^{d+1},  hence  Σ_{u≠0} Λ(u) = p³(p^{d−2} − 1),  where Λ(u) := S(u)² conj S(2u).

*Proof.* Σ_u S(u)² conj S(2u) = Σ_{a,b,m∈A} Σ_u ψ(u·(a + b − 2m)) = p^d · #{(a, b, m) ∈ A³ : a + b = 2m}, and by (S1)
a + b = m + m forces a = b = m; so the number is p. The term u = 0 is p³. ∎

For u ≠ 0 and t ∈ F_p^*, Λ(tu) = σ_t(Λ(u)); so the line F_p u contributes Tr Λ(u) := Σ_{t∈F_p^*} Λ(tu) ∈ Z to the sum,
and this number depends only on the line. For u ≠ 0, c ∈ F_p, n_j := #{a ∈ A : u·a = c + j}, E₁ := Σ_j n_j² and
E₂ := Σ_x (Σ_j n_j n_{j+x})², orthogonality of characters gives

  X(u) := Σ_{t≠0} ρ(tu) = p(E₁ − p),  Y(u) := Σ_{t≠0} ρ(tu)² = pE₂ − p⁴,   (12.1)

and both formulas hold for every real sequence (n_j)_{j∈F_p} with Σ n_j = p and the sums Σ_j n_j ζ^{tj} in place of
S(tu). Recall Σ_{u≠0} ρ(u) = p^{d+1} − p² and, for Sidon A, Σ_{u≠0} ρ(u)² = p^d(2p² − p) − p⁴ [SN, §1.1, (S2)].

**Lemma 12.1.** Let u ≠ 0, c ∈ F_p, R := ζ^{−c} S(u). If σ_h(R) = −R for some h ∈ F_p^*, or if S(u) = 0, then Tr Λ(u) = 0.

*Proof.* S(2u) = σ₂(ζ^c R) = ζ^{2c}σ₂(R), so Λ(u) = R²·conj σ₂(R), and σ_h(Λ(u)) = σ_h(R)²·conj σ₂(σ_h(R)) = −Λ(u). But
Σ_t σ_t(σ_h(x)) = Σ_t σ_t(x). If S(u) = 0 then S(tu) = 0 for all t ≠ 0. ∎

*The Gauss sum.* σ_t(g) = χ(t)g, conj g = χ(−1)g, and |g|² = p: the sequence n₀ = 1, n_j = 1 + χ(j) has
Σ_j n_j ζ^j = g and E₁ = 2p − 1, so (12.1) gives (p − 1)|g|² = p(p − 1). Hence g² = χ(−1)|g|² = p*.

---

## 13. Proof of Theorem S (c), (d)

Assume μ + ν = −2, μ ≠ −1, H = ⟨−μ, −ν⟩ ⊇ Q, A Sidon, and (E); c = 0 by (b). (E) with c = 0 is invariant under
affine bijections x ↦ Lx + t, because (−μ − ν)t = 2t. So we may translate A to contain 0 and replace V by the
linear span of A; d now denotes the dimension of the affine hull of A, and u·a is not constant on A for u ≠ 0.
d ≥ 2 by (S3).

**Lemma 13.1** (types). Let u ≠ 0 with S(u) ≠ 0, and γ(u), ξ_u, R, n_j as in (b). Exactly one of the following
holds.

 (O) ξ_u ≠ 1. Then all n_j ≤ 2 and Tr Λ(u) = 0.
 (G) ξ_u = 1, H = Q, n₀ = 1, and n_j is 2 on one of the two cosets of Q in F_p^* and 0 on the other. Then R = ±g,
   ρ(tu) = p for all t ≠ 0, and Tr Λ(u) = 0.
 (W) ξ_u = 1, H = Q, n₀ = (p + 1)/2, and n_j is 1 on one coset of Q and 0 on the other. Then Tr Λ(u) = κ, where
   κ = (p − 1)p(p² + 3p*)/8 if χ(−2) = 1 and κ = (p − 1)p(p² − p*)/8 if χ(−2) = −1.
   In both cases 0 < κ ≤ (p − 1)p²(p + 3)/8.

*Proof.* (O): by (b) and Lemma 12.1. Let ξ_u = 1; then n_j is constant on the cosets of H in F_p^*. If H = F_p^*, then
n_j = n′ for j ≠ 0 and n₀ + (p − 1)n′ = p, so n′ = 1 (then all n_j = 1 and S(u) = 0) or n′ = 0 (u·a constant on A); both
are excluded. So H = Q, n_j = n₊ on Q and n₋ on the non-squares, and n₀ + (n₊ + n₋)(p − 1)/2 = p; as 3(p − 1)/2 > p,
n₊ + n₋ ∈ {0, 1, 2}. The value 0 is excluded (u·a constant), and so is (n₊, n₋) = (1, 1) (S(u) = 0). This leaves
(2, 0), (0, 2) with n₀ = 1, which is (G), and (1, 0), (0, 1) with n₀ = (p + 1)/2, which is (W).
(G): R = Σ_j (1 ± χ(j))ζ^j = ±g. For a non-square h, σ_h(R) = −R, and Lemma 12.1 applies.
(W): Σ_{j∈Q} ζ^j = (g − 1)/2, so R = (p + g)/2 or (p − g)/2. Hence σ_t(R) = (p + s)/2 with s = ±χ(t)g, and
conj σ_{2t}(R) = (p + χ(−2)s)/2, so Λ(tu) = (p + s)²(p + χ(−2)s)/8. As t runs over F_p^*, s takes each of the values ±g for
(p − 1)/2 values of t, and s² = p*. If χ(−2) = 1, (p + g)³ + (p − g)³ = 2p³ + 6p·p*. If χ(−2) = −1,
(p + g)²(p − g) + (p − g)²(p + g) = 2p(p² − p*). Multiply by (p − 1)/2 · 1/8. Positivity and the upper bound follow
from p* = ±p. ∎

Call u (and the line F_p u) *heavy* in case (W); its *central hyperplane* P_u := {x : u·x = γ(u)} contains exactly
(p + 1)/2 points of A, and every other hyperplane u·x = const contains at most one. The type, and P_u, depend
only on the line F_p u (γ(tu) = tγ(u), n_j(tu) = n_{j/t}(u)).

**Lemma 13.2.** If H ⊂ Q, then p ≥ 11. (So for p = 5, 7 the hypothesis H ⊇ Q means H = F_p^*.)

*Proof.* H ⊂ Q requires squares a = −μ, b = −ν with a + b = 2 and (a, b) ≠ (1, 1). For p = 5, Q = {1, 4} and
1 + 4 = 0, 4 + 4 = 3. For p = 7, Q = {1, 2, 4} and the sums of two elements other than 1 + 1 are 3, 5, 4, 6, 1. ∎

**Proposition 13.3.** d = 2.

*Proof.* Suppose d ≥ 3. By Lemmas T, 12.1 and 13.1, the number N_W of heavy lines satisfies
N_W κ = Σ_{u≠0} Λ(u) = p³(p^{d−2} − 1) ≥ p³(p − 1) > 0. So heavy lines exist, H = Q, and p ≥ 11 by Lemma 13.2. Moreover
N_W ≥ 8p/(p + 3) > 2, so N_W ≥ 3.

*Claim: for heavy lines F_p u₁ ≠ F_p u₂, |P_{u₁} ∩ P_{u₂} ∩ A| ≤ 2.* F := P_{u₁} ∩ P_{u₂} is an affine subspace of codimension
2, since u₁, u₂ are linearly independent. Let f := |F ∩ A| and suppose f ≥ 3. Every u ≠ 0 in W := ⟨u₁, u₂⟩ is
constant on F, so the hyperplane {u·x = const} containing F contains at least 3 points of A. This excludes
S(u) = 0 (all fibres of size 1) and the types (O), (G) (all n_j ≤ 2). So u is heavy, and the hyperplane of u
through F is the central one, because the others contain at most one point of A. The p + 1 lines of W thus
give the p + 1 hyperplanes containing F, each with exactly (p + 1)/2 points of A. These hyperplanes partition
V ∖ F, so p − f = (p + 1)((p + 1)/2 − f), i.e. 2pf = p² + 1, which is impossible because p ∤ p² + 1.

Three heavy lines therefore give three hyperplanes whose union contains at least
3(p + 1)/2 − 3·2 = (3p − 9)/2 > p points of A (as p ≥ 11), a contradiction. ∎

**Lemma 13.4.** Let d = 2. Then exactly one of the p + 1 lines F_p u has S(u) = 0, and every other line has
R = ±g, i.e. S(u) = ±ζ^{γ(u)} g.

*Proof.* No line is heavy: a line of F_p² contains at most m points of A with m(m − 1) ≤ p − 1 by (S3), and
(p + 1)/2 is larger. Let b be the number of lines with S = 0 (for these X = Y = 0). By §12 with d = 2,
Σ_lines X = p²(p − 1) and Σ_lines Y = p³(p − 1), so Σ_lines (Y − pX) = 0.

*Types (O).* ξ_u is a non-trivial character of H with values ±1, e₀ = 0, and R = Σ_j (1 + e_j)ζ^j = Σ_j e_j ζ^j.
 If H = F_p^*, then ξ_u = χ, e_j = e₁χ(j), e₁ = ±1 (e₁ = 0 would give S(u) = 0), and R = e₁g. So ρ(tu) = p for all t ≠ 0,
 X = p(p − 1), Y − pX = 0, exactly as for type (G).
 If H = Q and p ≡ 3 (mod 4), Q has odd order and type (O) does not occur.
 If H = Q and p ≡ 1 (mod 4), ξ_u is the unique character ξ₀ of order 2 of the cyclic group Q. Let K := ker ξ₀
 (of index 4 in F_p^*) and fix a non-square ν₀. Then e_h = e₁ξ₀(h) and e_{ν₀h} = e_{ν₀}ξ₀(h) for h ∈ Q, with
 e₁, e_{ν₀} ∈ {−1, 0, 1} not both 0. Put θ_x := Σ_{h∈Q} ξ₀(h)ζ^{xh} for x ∈ F_p^*; then R = e₁θ₁ + e_{ν₀}θ_{ν₀}, θ_x ≠ 0 (the ζ^j,
 1 ≤ j ≤ p − 1, are linearly independent over Q), σ_t(θ_x) = θ_{tx}, θ_{xh} = ξ₀(h)θ_x for h ∈ Q, and
 conj θ_x = θ_{−x} = ξ₀(−1)θ_x (−1 ∈ Q). Since ν₀K generates the cyclic group F_p^*/K of order 4, ν₀² ∈ Q ∖ K and
 θ_{ν₀²} = −θ₁. So θ₁ = ωα, θ_{ν₀} = ωβ with ω ∈ {1, i} and α, β real and nonzero; and for t in the cosets
 K, ν₀K, ν₀²K, ν₀³K the pair (σ_tθ₁, σ_tθ_{ν₀})/ω is (α, β), (β, −α), (−α, −β), (−β, α), each for (p − 1)/4 values of t.
  *Single* (exactly one of e₁, e_{ν₀} is 0): ρ(tu) takes the values α², β², α², β². E₁ − p = Σ_j e_j² = (p − 1)/2 (note
  Σ_j e_j = 0), so X = p(p − 1)/2 by (12.1), whence α² + β² = p; and Y = (p − 1)(α⁴ + β⁴)/2, so
  Y − pX = −(p − 1)α²β².
  *Double* (e₁e_{ν₀} ≠ 0): ρ(tu) takes the values (α + β)² and (α − β)², each for (p − 1)/2 values of t;
  X = (p − 1)(α² + β²) = p(p − 1) and Y = (p − 1)((α + β)⁴ + (α − β)⁴)/2 = (p − 1)(p² + 4α²β²), so Y − pX = 4(p − 1)α²β².

*Counting.* Let g₀ be the number of lines with R = ±g (type (G), or (O) with H = F_p^*), and x₁, x₂ the numbers
of single and double lines. Then g₀ + b + x₁ + x₂ = p + 1, and

  Σ X = p²(p − 1): g₀ + x₁/2 + x₂ = p;   Σ (Y − pX) = 0: (−x₁ + 4x₂)(p − 1)α²β² = 0, so x₁ = 4x₂.

So g₀ + 3x₂ = p; subtracting from g₀ + b + 5x₂ = p + 1 gives b + 2x₂ = 1, hence x₂ = 0, x₁ = 0, b = 1, g₀ = p. ∎

*Proof of Theorem S (c).* By Proposition 13.3 the affine hull of A is a plane; identify it with F_p². By
Lemma 13.4 there is u₀ ≠ 0 such that x := u₀·a takes every value exactly once on A. Complete x to linear
coordinates (x, y); then A = {(x, f(x)) : x ∈ F_p}. For δ ≠ 0 the differences (δ, f(x + δ) − f(x)), x ∈ F_p, are
pairwise distinct by the Sidon property, so x ↦ f(x + δ) − f(x) is a bijection for every δ ≠ 0: f is a planar
function, and by the theorem of Gluck, Hiramine and Rónyai–Szőnyi [G, H, RS] f(x) = αx² + βx + γ with α ≠ 0.
The affine map (x, y) ↦ (x, (y − βx − γ)/α) sends A to the parabola {(t, t²)}.
For A = {(t, t²)} and u = (u₁, u₂) with u₂ ≠ 0, completing the square gives S(u) = ζ^{−u₁²/(4u₂)} χ(u₂) g. Then
S(−μu)S(−νu) = ζ^{(μ+ν)u₁²/(4u₂)} χ(μν) g² = χ(μν) S(u)², and S(u) ≠ 0. Identity (E) therefore forces χ(μν) = 1. ∎

*Remark 13.5* (a second route to the parabola). By Lemma 13.4 and (b), every line of F_p² not parallel to
ℓ₀ := {u₀·x = 0} meets A in at most 2 points, and the lines parallel to ℓ₀ meet A in exactly one point. So A
together with the point at infinity of ℓ₀ is an oval of PG(2, p), tangent to the line at infinity; by Segre's
theorem [Se] it is a conic, hence A is a parabola. This is the argument of [M10, Lemma 2.2].

*Proof of Theorem S (d).* Let A = {(t, t²)}. If μ + ν = −2 and χ(μν) = 1, the computation above gives
S(u)² = S(−μu)S(−νu) for u₂ ≠ 0; for u = (u₁, 0), u₁ ≠ 0, both sides are 0, and for u = 0 both are p². So (E)
holds with c = 0. Conversely assume (E), (μ, ν) ≠ (−1, −1). If μ + ν = −2, then c = 0 by (b) and χ(μν) = 1 by the
computation above. If μ + ν ≠ −2, (a) gives λA = A + (x₀, y₀) for some λ ∈ {−μ, −ν}, λ ≠ 1 and some
(x₀, y₀) ∈ F_p²; but λA = {(s, s²/λ)} and A + (x₀, y₀) = {(s, (s − x₀)² + y₀)}, and s²/λ = (s − x₀)² + y₀ for all s ∈ F_p
forces λ = 1. ∎

*Proof of the Corollary.* Put A := A₁, t₁ := 0. By Proposition P, (E) holds with c = −Σ t_i. If
(μ, ν) = (−1, −1) the configuration is (A, A + t₂, −A + t₃, −A + t₄), which is impossible by Corollary 2.1 (i). If
μ + ν ≠ −2, Theorem S (a) gives μA = −A − w₁ and νA = −A − w₂, again a configuration excluded by Corollary 2.1 (i).
So μ + ν = −2, μ ≠ −1, and c = 0 by (b), i.e. Σ t_i = 0; translating the i-th class by −t_i keeps the rows
zero-sum. If ⟨−μ, −ν⟩ ⊇ Q, part (c) shows that A lies in an affine plane Π and is a parabola there, and
χ(μν) = 1. A vector u ≠ 0 vanishing on the direction space of Π would be constant on A, hence on all four
classes, which is excluded for an embedding by relations independent modulo constants [SN, §1.4].
Hence d = 2. ∎

---

## 14. Remarks

**Lemma 14.1.** Let p ≡ 1 (mod 3) and k := ord_p(−3). Then ⟨−1, 3⟩ ⊇ Q if and only if k = (p − 1)/2, or k = (p − 1)/4
and p ≡ 5 (mod 8).

*Proof.* −3 ∈ Q, so k | (p − 1)/2, and ⟨−1, 3⟩ = ⟨−3⟩·{±1}. If p ≡ 3 (mod 4), −1 ∉ Q, ⟨−1, 3⟩ ∩ Q = ⟨−3⟩, and the
condition is k = (p − 1)/2. If p ≡ 1 (mod 4), ⟨−3⟩·{±1} ⊂ Q has order k if k is even (then −1 = (−3)^{k/2}) and 2k
if k is odd; it equals Q iff k = (p − 1)/2, or k = (p − 1)/4 with k odd. ∎

1. *Part (a) is not vacuous.* In F₁₃⁴ let A := {0} ∪ {3^i e_j : 0 ≤ i ≤ 2, 1 ≤ j ≤ 4}. Then |A| = 13, 3A = A, and A is
   a Sidon set (on each coordinate axis the points 0, 1, 3, 9 have the 12 differences ±1, ±3, ±9, ±2, ±8, ±6,
   which are all nonzero residues mod 13; differences between different axes have two nonzero
   coordinates and determine the pair). So (E) holds with c = 0 for all −μ, −ν ∈ {1, 3, 9}, e.g. A + A = 3A + A.
   Such sets do not occur in the Corollary, by Corollary 2.1 (i).
2. *What Lemma T sees.* For every d and every Sidon p-point set, Σ_lines Tr Λ = p³(p^{d−2} − 1) and
   Σ_lines (Y − pX) = p³(p − 1)(p^{d−2} − 1). In the situation of (b), lines with ξ_u ≠ 1 contribute 0 to the first
   sum; so d ≥ 3 requires directions with ξ_u = 1 and Tr Λ(u) > 0 somewhere.
3. *Pairs not covered.* If [F_p^* : H] ≥ 3, the list of types in (b) is longer (for ξ_u = 1: a multiplicity n_i on
   each coset of H and n₀ = p − |H| Σ n_i), and Lemma T together with the two energy identities does not
   determine the numbers of lines of each type. Part (c) is not proved for such pairs; in particular the
   case {μ, ν} = {1, −3} of [SN] remains open for the primes listed in §9.
4. *Two facts valid in the situation of (b) for all H.* For S(u) ≠ 0 the hyperplane {x : u·x = γ(u)} contains a
   point of A (n₀ = 1 if ξ_u ≠ 1; n₀ ≡ p ≡ 1 mod |H| if ξ_u = 1). And if −1 ∈ H, γ is not linear: there is no a* ∈ V
   with γ(u) = u·a* for all u with S(u) ≠ 0. (Otherwise A′ := A − a* has S_{A′}(u) = R, so conj S_{A′}(u) = ±S_{A′}(u) and
   S_{A′}(u)² is real for all u; then R_{A′}(v) = R_{A′}(−v) for all v, and comparing the points where this is odd
   gives A′ = −A′, contradicting (S4).)
5. *Four different multiples.* For a configuration (λ₁A, …, λ₄A) with pairwise different λ_i the identities of
   Lemma 1.1 relate four different conjugates of S(u), and the averaging argument of Lemma G does not
   apply to them as it stands. We have no result in that case.

---

## 15. Numerical checks

Four scripts (Python 3 with numpy; `search_s.py` also needs numba; single thread; `search_s.py` takes about
four minutes, the others seconds). They were written independently of the proofs above and of an
earlier set of scripts by a different author, with which their results agree.

* `check_identities.py`: Lemma T (floating point on the full grid, and exactly as Σ_lines Tr Λ), Σ_lines X and
  Σ_lines Y, for p = 5, 7, 11, 13, 17, 19, 23, 29, 31: parabola and a random affine image (d = 2), moment curve
  {(t, t², t³)} and a random affine image, the parabola inside F_p³, three random Sidon p-point sets (d = 3);
  for p ≤ 19 also {(t, t², t³, t⁴)} and two random Sidon sets in F_p⁴.
* `check_types.py`: X, Y, Tr Λ for the distributions of types (G), (W) and (O) with H = F_p^* (5 ≤ p < 100), and
  for the eight distributions of type (O) with H = Q (p ≡ 1 mod 4, p < 200): Tr Λ = 0 and Y − pX = −(p − 1)P for
  singles, 4(p − 1)P for doubles, with the same P > 0 (and P = b²p/4, where p = a² + b², b even). Lemma 13.2;
  the list of exceptional pairs for p < 60; Lemma 14.1 and the two lists of primes for p < 400.
* `search_s.py`: (i) parabola, p = 5, …, 31, all (μ, ν), all c: (E) holds exactly as in Theorem S (d), and for the
  pairs where it holds, γ(u) is unique and the fibres have the symmetry of (b) in every direction.
  (ii) Exhaustive: all Sidon p-point sets in F_p^e containing 0, e₁, …, e_e (every p-point set of affine
  dimension e is affinely equivalent to one of these), all pairs μ ≤ ν other than (−1, −1), all c.
  p = 5, e = 2, 3, 4: 3, 91, 1 sets, (E) never holds. p = 7, e = 2, …, 6: 5, 3462920, 2675700, 16696, 1 sets (the
  numbers of [SN, §7]); (E) holds only for e = 2, (μ, ν) = (1, 4), c = 0, for all 5 sets. This agrees with (a)–(d).
  (iii) The set of §14, Remark 1: it is Sidon, 3A = A, and (E) holds exactly for −μ, −ν ∈ {1, 3, 9}, with c = 0.
* `check_net.py net.json`: for the 4-net of order 13 with no cyclic 3-subnet of [SN, §7] (`twoplane13.json`):
  d = 2; the four embedded classes are Sidon; three are translates of one set A and the fourth is a
  translate of 10A = −3A; μ + ν = −2; the translation vectors sum to 0; (E) holds with c = 0; exactly one
  direction is bijective on A; A is the graph of a quadratic function over it; χ(μν) = 1. Here H = Q.

---

## 16. Related work

See also [SN, §8].

* Moorhouse [M10] proves the case k = 4 of his conjecture for 4-nets of prime order with at least one cyclic
  3-subnet [M10, Theorems 3.7–3.9], using the identities of Lemma 1.1 and results on functions f with
  |S_{f(X)+cX}| ∈ {0, √p} [M10, Lemmas 2.1–2.6]. He remarks that one may compare the factorisations of the
  principal ideals generated by these exponential sums in Z[ζ]; Lemma G does this for the identity (E). No
  cyclic 3-subnet is assumed here. The end of the proof of (c) can be read as an instance of [M10, Lemma 2.2]
  (Remark 13.5).
* The argument of Lemma G is of the same kind as the proofs of multiplier theorems for difference sets
  [SN, references BJL, P, L]: ideal equality from valuations, then Kronecker's theorem.
* Planar functions over F_p are quadratic [G, H, RS]. The classification of p-point Sidon sets in F_p² without
  an identity such as (E) is an open problem [SN, §8].
* That a Sidon set contains no non-trivial three-term arithmetic progression is immediate from the
  definition; Lemma T is its Fourier transform. We did not find Theorem S, or the use of Lemma T made in
  §13, in the literature on nets, Sidon sets or planar functions.

## References

[SN] `sidon-sets-and-4-nets.md` (this repository): Sidon sets and 4-nets of prime order: three obstructions.
[G] D. Gluck, A note on permutation polynomials and finite geometries, Discrete Math. 80 (1990), no. 1, 97–100.
[H] Y. Hiramine, A conjecture on affine planes of prime order, J. Combin. Theory Ser. A 52 (1989), no. 1, 44–50.
[K] L. Kronecker, Zwei Sätze über Gleichungen mit ganzzahligen Coefficienten, J. reine angew. Math. 53 (1857), 173–175.
[M10] G. E. Moorhouse, Codes of nets and projective planes, in: Error-Correcting Codes, Finite Geometries and Cryptography, Contemp. Math. 523, Amer. Math. Soc., 2010, 207–216.
[RS] L. Rónyai, T. Szőnyi, Planar functions over finite fields, Combinatorica 9 (1989), no. 3, 315–320.
[Se] B. Segre, Ovals in a finite projective plane, Canad. J. Math. 7 (1955), 414–416.
