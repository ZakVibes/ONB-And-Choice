# Every σ-complete Hilbert space has an orthonormal basis in Cohen's basic model

*Draft note, 2026-11-29; small clarifications 2026-12-16. AI-generated and AI-checked; no human expert has read it.*

**Abstract.** We use Hilbert spaces in the sense of Blackadar, Farah and Karagila [BFK]: complex inner product spaces
that are σ-complete. We show that in Cohen's basic symmetric model every Hilbert space has an orthonormal basis.
Countable choice fails in that model. So ZF + "every Hilbert space has an orthonormal basis" proves neither countable
choice nor the axiom of choice, even together with the Boolean prime ideal theorem.

## 1. Introduction
In ZFC every Hilbert space has an orthonormal basis (ONB): an orthonormal set whose linear span is dense. In a
σ-complete space this is equivalent in ZF to being a maximal orthonormal set (by (H2) below; [BFK Cor. 2.0.5]). Write
**ONB** for the statement "every Hilbert space has an ONB".

BFK study Hilbert spaces in ZF, and they show that ONB is not a theorem of ZF [BFK Thm 6.2.3, under assumption 6.2.2,
which is consistent by their Prop. 10.0.2]. Their definition of a Hilbert space is a complex inner product space that
is *σ-complete* [BFK Def. 1.0.1, 2.0.1]: every decreasing sequence of nonempty closed sets with diameters tending to 0
has nonempty intersection. In ZF this implies Cauchy completeness, and without countable choice it can be strictly
stronger [BFK Thm 1.0.2, Ex. 6.0.6].

The vector-space analogue is Blass's theorem that "every vector space has a basis" implies AC in ZF [Blass 1984].
**Whether ONB implies AC has been asked before:**
- Pietsch's history of Banach space theory lists it as unknown whether (B_orth) ⇒ (AC), where (B_orth) says every
  real or complex Hilbert space has an orthonormal basis [Pietsch §7.5.18, p. 586]. He defines Hilbert spaces as
  complete in the norm (§1.5.5), with completeness via Cauchy sequences (§1.3.4), so read literally in ZF his question
  is the Cauchy-complete one.
- The question was asked on Math.StackExchange in 2014 [MSE]. A comment there by Karagila suggests it is open and
  guesses that it is equivalent to AC.
- Farah and Marshall-Milne [FMM, §5] explicitly adopt BFK's σ-complete definition. After their Thm 5.1 they ask a
  related question: whether a failure of "countable unions of finite sets are countable" yields a Hilbert space
  without an ONB.

BFK argue that σ-completeness is the right definition without countable choice. In ZF it is equivalent to
convergence of every Cauchy net, and to being closed in every metric space into which the space embeds isometrically
[BFK Thm 1.0.2]. It also gives the nearest-point and projection theorems. **We answer the σ-complete formulation:**
for it, ONB does not even imply countable choice.

*The Cauchy-complete formulation.* Cohen's model is **not** a witness for it. It contains a Cauchy-complete inner
product space with no ONB, namely the space H₀ of Remark 8.1, which gives the short proof. Brunner, Svozil and Baaz
[BSB96 §2.1] use this sequential notion. This argument therefore leaves the Cauchy-complete formulation unresolved; a second note, [theorem-hs.md](theorem-hs.md), treats it.
Under countable choice the two notions agree, so any model of DC (or CC) + ONB + ¬AC would settle it as well.

**Theorem CM.** In Cohen's basic model N, every σ-complete Hilbert space has an ONB. Consequently ZF + BPI + ONB proves none of
CC (countable choice), DC, MC or AC.

The proof has three parts.
- **Lemma O (independence).** Vectors that are "new" at disjoint finite sets of Cohen reals are orthogonal.
  - The proof averages: it takes the least-norm point of a closed convex hull, which needs σ-completeness.
  - It also uses that distinct Cohen reals are mutually generic.
- **Corollary CS (commuting squares).** This turns Lemma O into a lattice of commuting projections indexed by finite
  sets of Cohen reals.
- **Canonical order.** Within one level, vectors can be well-ordered canonically, because finite sets of reals are
  canonically ordered. Transfinite Gram–Schmidt then runs uniformly.

Remark 8.1 shows that the σ-completeness is essential: Lemma O fails for the Cauchy-complete, non-σ-complete space of
[BFK Ex. 6.0.6].

## 2. Hilbert spaces in ZF
Work in ZF, and let H be a Hilbert space (σ-complete). The following facts are standard and use no choice.

- **(H1) Nearest points** [BFK Lemma 2.0.3, Thm 2.0.4]. Let C ⊆ H be nonempty, closed and convex, and let y ∈ H. Then
  C has a unique point nearest to y.
  - Proof. Let d = inf{‖x − y‖ : x ∈ C} and C_n = {x ∈ C : ‖x − y‖² ≤ d² + 1/n}.
  - The C_n are closed, nested and nonempty, and the parallelogram law gives diam C_n ≤ 2/√n.
  - σ-completeness gives a point of ⋂C_n, and that point is unique.
- **(H2) Projections** [BFK Cor. 2.0.5]. For a closed subspace L, the nearest-point map P_L is the orthogonal
  projection: it is linear, self-adjoint and idempotent, with range L and kernel L^⊥. In particular H = L ⊕ L^⊥.
- **(H3) Closed subsets.** Closed subsets of H are σ-complete.
- **(H4) Transfinite Gram–Schmidt** (cf. [BFK Def. 4.1.4, Lemma 4.1.5]). Let (w_ξ)_{ξ<θ} be a family indexed by an
  ordinal.
  - Let M_ξ = cl span{w_η : η < ξ}, and let u_ξ = (w_ξ − P_{M_ξ}w_ξ)/‖w_ξ − P_{M_ξ}w_ξ‖ whenever the denominator is
    nonzero.
  - Then {u_ξ} is orthonormal and cl span{u_ξ} = cl span{w_ξ}. The proof is by induction on ξ; at limit stages, M_ξ is
    the closure of the union.
- **(H5) Commuting projections.** If P and Q are projections with PQ = QP, then PQ is the projection onto
  ran P ∩ ran Q.

"Closure" always means topological closure: x ∈ cl S iff every ball around x meets S. This needs no sequences, and it
is absolute between N and V[G] for S ∈ N.

## 3. Cohen's basic model
We follow [Jech §5.3]. As usual, take V to be a countable transitive model of ZFC (or read everything Boolean-valued).

- **Forcing.** ℙ is the set of finite partial functions p: ω × ω → 2, ordered by reverse inclusion.
  - G is ℙ-generic over V, and a_n = {m : p(n, m) = 1 for some p ∈ G}.
  - The a_n are pairwise distinct, and A = {a_n : n ∈ ω}.
- **The group.** π ∈ Sym(ω) acts by (πp)(π(n), m) = p(n, m), and on names by πẋ = {(πẏ, πp) : (ẏ, p) ∈ ẋ}.
  - Let fix(E) = {π : π↾E = id}. The normal filter is generated by the fix(E) with E ⊆ ω finite.
  - We use all of Sym(ω). Using only finitary permutations, as BFK do, gives the same model, and every permutation
    below can be taken finitary.
- **The model.** HS is the class of hereditarily symmetric names, and N = {ẋ^G : ẋ ∈ HS}.
- **Canonical names.**
  - ȧ_n = {(m̌, p) : p(n, m) = 1}, and πȧ_n = ȧ_{π(n)}.
  - Ȧ = {(ȧ_n, 1)} is fixed by every π, and so is every check name x̌.
- **Forcing relation.** ⊩ denotes the symmetric forcing relation (formulas relativized to N). It is definable in V and
  satisfies the truth lemma.
- **Membership in G.** p ∈ G iff for every n, a_n agrees with p(n, ·) on its domain ("every row of p is matched").

We use the following facts.
- **(F1) Symmetry.** For every π ∈ Sym(ω) and all names in HS: p ⊩ φ(ẋ₁, …) ⇔ πp ⊩ φ(πẋ₁, …). (π maps HS onto HS.)
- **(F2) Restriction** [Jech Lemma 5.24]. Suppose every name in φ is in HS and fixed by fix(E), and p ⊩ φ. Then
  p↾(E × ω) ⊩ φ.
  - Proof. Otherwise some q ≤ p↾(E×ω) forces ¬φ. Let π be a product of transpositions moving each first coordinate of
    dom q outside E to a fresh coordinate, one outside E and outside the first coordinates of dom p and of dom q.
  - Then π ∈ fix(E) and πq ⊩ ¬φ by (F1).
  - πq agrees with q on E × ω, and elsewhere its rows avoid the rows of p. So πq is compatible with p, a contradiction.
- **(F3) Definability.** Suppose N ⊨ ∃!y φ(y, ẋ^G), where the names ẋ are in HS and fixed by fix(E). Then that y has
  a name in HS fixed by fix(E).
  - Proof. Pick an ordinal β ≥ ω² such that every element of y has a name in HS of rank < β. By §4.1 (which uses
    nothing from here), every π maps {ż ∈ HS : rk ż < β} onto itself.
  - Put ẏ = {(ż, p) : ż ∈ HS, rk ż < β, p ⊩ ∃y(φ(y, ẋ) ∧ ż ∈ y)}. This is a set in V, since ⊩ is definable.
  - By (F1) and the invariance of the rank cutoff, σẏ = ẏ for every σ ∈ fix(E), so ẏ ∈ HS.
  - By the truth lemma and the uniqueness of y in N, ẏ^G = y.
- **(F4) Density.** Let F ⊆ ω be finite, and let s_1, …, s_k be finite partial functions ω → 2. Then there are
  distinct n_1, …, n_k ∉ F such that each a_{n_i} agrees with s_i on dom s_i.
  - Proof. The conditions that contain s_1, …, s_k as the rows of k distinct coordinates outside F are dense below any
    condition, since rows outside a condition's domain are free.
- **(F5) Failure of choice.** A is infinite and Dedekind-finite in N [Jech Lemma 5.15, Problem 5.18], so CC fails, and
  with it DC and AC. MC fails too, because MC ⇔ AC in ZF [Lévy 1962; Jech Thm 9.1]. Finally N ⊨ BPI [Halpern–Lévy
  1971; stated in Jech §7.1].

A ⊆ P(ω) is linearly ordered in ZF by the lexicographic order: x <_lex y iff min(x Δ y) ∈ y. For a finite e ⊆ A,
ē denotes e listed in <_lex-increasing order.

## 4. Supports, templates and the levels S_e
Fix a Hilbert space H ∈ N, together with names for H and its operations and inner product (together, Ḣ). These names
are in HS and fixed by fix(E₀) for some finite E₀ ⊆ ω. Throughout, E, E′ and D range over finite subsets of ω that
contain E₀.

**Definition.** S_E = {h ∈ H : h = ẋ^G for some ẋ ∈ HS fixed by fix(E)}. (Section 4.3 shows S_E ∈ N.)

**4.1 Ranks.** For each name ẋ and each π, rk(πẋ) ≤ ω + rk ẋ.
- Proof: by induction, using rk πp < ω for conditions p.
- Hence, if β ≥ ω² and θ = β + ω, then V_θ is closed under the action of Sym(ω) on names.
- This holds because ω + α = α for α ≥ ω², and so ω + (β + n) = β + n.

**Lemma 4.2 (rank bound).** There is θ = β + ω with β ≥ ω² such that, for every finite E ⊆ ω, every h ∈ S_E has a
name in HS ∩ V_θ fixed by fix(E).

*Proof.*
- Pick β ≥ ω² such that every element of every element of H has a name in HS of rank < β.
- Given h ∈ S_E with a fix(E)-fixed name ẋ, let ẋ′ = {(ż, p) : ż ∈ HS, rk ż < β, p ⊩ ż ∈ ẋ}.
- By (F1) and §4.1 (the cutoff rk ż < β is permutation-invariant since β ≥ ω²), ẋ′ is fixed by fix(E). Also
  ẋ′ ∈ HS, ẋ′^G = h, and rk ẋ′ < β + ω. ∎

**4.3 Templates.**
- For k ∈ ω let T_k = {τ ∈ HS ∩ V_θ : τ is fixed by fix(k)}, where k = {0, …, k−1}. Then T_k ∈ V.
- For an injection ι: k → ω, let ι·τ = πτ for any π ∈ Sym(ω) extending ι. This does not depend on π, since two
  extensions differ by an element of fix(k). By 4.1, ι·τ ∈ V_θ.
- Let ȧ_ι be the canonical name for the tuple (a_{ι(0)}, …, a_{ι(k−1)}), and put
  Ėv = {(op(op(ȧ_ι, τ̌), ι·τ), 1) : k ∈ ω, ι: k → ω injective, τ ∈ T_k}.

**Lemma 4.3.**
- **(a)** Ėv ∈ HS is fixed by every σ ∈ Sym(ω). So Ev := Ėv^G ∈ N, with support ∅.
- **(b)** Ev is a function, and Ev(ā_ι, τ) = (ι·τ)^G.
- **(c)** For every bijection ι: k → E (where k = |E|): S_E = H ∩ {Ev(ā_ι, τ) : τ ∈ T_k}.
- **(d)** Hence S_E ∈ N, with a name fixed by fix(E). If E ⊇ E₀, then S_E is an additive subgroup closed under
  ℚ(i)-scalars, and L_E := cl S_E is a closed complex subspace with a name fixed by fix(E). Moreover E ⊆ E′ ⇒
  S_E ⊆ S_E′, and ⋃_E S_E = H.

*Proof.*
- **(a)** We have σȧ_ι = ȧ_{σι}, σ(ι·τ) = (σι)·τ and στ̌ = τ̌, and ι ↦ σι is a bijection of the injections k → ω.
- **(b)** n ↦ a_n is injective, so the tuple ā_ι determines ι.
- **(c), "⊇".** ι·τ = πτ (π ⊇ ι) is fixed by π·fix(k)·π⁻¹ = fix(E).
- **(c), "⊆".** Let h ∈ S_E, and take a fix(E)-fixed name ẋ ∈ HS ∩ V_θ for it (Lemma 4.2).
  - Let τ = π⁻¹ẋ for some π ⊇ ι. Then τ ∈ V_θ by 4.1, τ ∈ HS, and τ is fixed by π⁻¹fix(E)π = fix(k).
  - So τ ∈ T_k and ι·τ = ẋ.
- **(d)** By (c), S_E is definable in N from Ev, H, the tuple ā_ι and T_k. Its names are fixed by fix(E), so (F3)
  applies.
  - For E ⊇ E₀: h + h′ and qh (q ∈ ℚ(i), named by q̌) are definable from h, h′ and Ḣ, and fix(E) ⊆ fix(E₀).
  - The closure of a ℚ(i)-subspace is a ℂ-subspace, by continuity and the density of ℚ(i) in ℂ.
  - The last two claims are immediate, because every name in HS is fixed by some fix(E). ∎

**Corollary 4.4 (uniform levels and well-orders).** For finite e ⊆ A with e ⊇ e₀ = {a_n : n ∈ E₀}, write
S_e = S_E, where e = {a_n : n ∈ E}.
- In N, S_e = H ∩ {Ev(ē, τ) : τ ∈ T_{|e|}}. So the map e ↦ S_e is in N, defined from Ev, H, A, e₀ and ⟨T_k⟩.
- Let ◁ be a well-order of V_θ in V. In N, h ↦ (the ◁-least τ with Ev(ē, τ) = h) is an injection S_e → V_θ,
  defined uniformly in e. So the family ⟨W_e⟩ of induced well-orders of S_e is in N.
- Consequently ⟨L_e⟩, ⟨P_e⟩ (where P_e = P_{L_e}) and everything defined from them below are in N.
- The translation E ↔ e goes through n ↦ a_n, which is not in N. It is used only in V[G], to verify statements about
  these families.

This is the only place where the linear order of A is used.

## 5. Lemma O
**Lemma O.** Let D ⊇ E₀, and let F, Γ ⊆ ω ∖ D be finite and disjoint. If v ∈ S_{D∪Γ} and v ⊥ L_D, then v ⊥ u for
every u ∈ S_{D∪F}.

*Proof.* Suppose u ∈ S_{D∪F} and ⟨u, v⟩ ≠ 0.
- Replace u by λu for a suitable λ ∈ {±1, ±i}, so that Re⟨u, v⟩ > 0. (λu ∈ S_{D∪F} by 4.3(d).)
- Fix rationals c > 0 and ε > 0 with Re⟨u, v⟩ > c and ‖u‖·ε < c.
- Fix names u̇, v̇ ∈ HS fixed by fix(D∪F) and fix(D∪Γ) respectively. Let L̇_D be a name for L_D fixed by fix(D)
  (4.3(d)).

*Step 1 (conditions).*
- "v̇ ∈ Ḣ ∧ v̇ ⊥ L̇_D" holds in N, and all its names are fixed by fix(D∪Γ). By (F2), some q₁ ∈ G with
  dom q₁ ⊆ (D∪Γ)×ω forces it.
- Similarly, some q₂ ∈ G with dom q₂ ⊆ (D∪F∪Γ)×ω forces "u̇ ∈ Ḣ ∧ v̇ ∈ Ḣ ∧ Re⟨u̇, v̇⟩ > č".
- Let q = q₁ ∪ q₂ ∈ G, and write q_X = q↾(X × ω). Then q_D ∪ q_Γ ⊇ q₁, so it forces v̇ ∈ Ḣ ∧ v̇ ⊥ L̇_D.

*Step 2 (an orbit of names).*
- Let K̇ = {(πv̇, πq_Γ) : π ∈ fix(D)}. It is in HS and fixed by fix(D).
- K := K̇^G = {(πv̇)^G : π ∈ fix(D), πq_Γ ∈ G}, and v ∈ K.
- Let π ∈ fix(D) with πq_Γ ∈ G. Then π(q_D ∪ q_Γ) = q_D ∪ πq_Γ ∈ G. Since π fixes Ḣ and L̇_D, this condition forces
  πv̇ ∈ Ḣ ∧ πv̇ ⊥ L̇_D (F1).
- So K ⊆ H ∩ L_D^⊥.

*Step 3 (the least-norm point is 0).*
- Let C be the closed convex hull of K in H (nonempty, since v ∈ K), and z₀ its point of least norm (H1, applied in N).
- z₀ is definable from K and Ḣ, so it has a name fixed by fix(D) (F3). So z₀ ∈ S_D ⊆ L_D.
- Also z₀ ∈ C ⊆ L_D^⊥, since L_D^⊥ is a closed subspace containing K. Hence z₀ = 0.

*Step 4 (a small convex combination).*
- inf{‖x‖ : x ∈ C} = 0, and the convex hull of K is dense in C. Perturbing coefficients, there are π_1, …, π_m ∈
  fix(D) with π_jq_Γ ∈ G, and rationals λ_j ≥ 0 with Σλ_j = 1, such that ‖Σ_j λ_j(π_jv̇)^G‖ < ε.
- Let R = ⋃_j π_j[Γ]. R is finite and disjoint from D.
- Consider "each π_jv̇ ∈ Ḣ, and ‖Σλ_j π_jv̇‖ < ε̌". It holds in N, and its names are fixed by fix(D ∪ R). By (F2),
  some r₀ ∈ G with dom r₀ ⊆ (D∪R)×ω forces it.
- Put r = r₀ ∪ ⋃_j π_jq_Γ. Then r ∈ G and dom r ⊆ (D∪R)×ω.

*Step 5 (move the combination off F).*
- By (F4), choose for each i ∈ R a distinct n′_i ∉ D ∪ F ∪ Γ ∪ R such that a_{n′_i} agrees with r(i, ·).
- Let ρ be the product of the disjoint transpositions (i n′_i), i ∈ R, a finite product and so in V. Then ρ ∈ fix(D), and ρ[R] = R′ := {n′_i} is
  disjoint from D ∪ F.
  - ρ may move points of F. That is harmless, since u̇ is not used in this step.
- Every row of ρr is matched by G:
  - rows in D are unchanged;
  - row n′_i is r(i, ·);
  - rows in R are empty.
  So ρr ∈ G.
- By (F1), ρr ⊩ ‖Σλ_j ρπ_jv̇‖ < ε̌. So the vectors v_j := (ρπ_jv̇)^G lie in H and satisfy ‖Σλ_jv_j‖ < ε.
- Also ρπ_jq_Γ ⊆ ρr, so ρπ_jq_Γ ∈ G.

*Step 6 (each v_j still sees u).*
- Fix j. Let σ_j be the identity on D ∪ F and equal to ρπ_j on Γ.
  - This is injective, because ρπ_j[Γ] ⊆ R′ and Γ are both disjoint from D ∪ F. Extend σ_j to a
    finitary permutation of ω, which is in V.
- σ_j ∈ fix(D∪F), so σ_ju̇ = u̇ and σ_jḢ = Ḣ.
- (ρπ_j)⁻¹σ_j fixes D ∪ Γ pointwise, so σ_jv̇ = ρπ_jv̇.
- σ_jq₂ = q₂↾((D∪F)×ω) ∪ σ_j(q₂↾(Γ×ω)). The second part is contained in ρπ_jq_Γ ∈ G, so σ_jq₂ ∈ G.
- By (F1), σ_jq₂ ⊩ Re⟨u̇, ρπ_jv̇⟩ > č. So Re⟨u, v_j⟩ > c.

*Step 7.* On one hand Re⟨u, Σλ_jv_j⟩ = Σλ_j Re⟨u, v_j⟩ > c. On the other,
|⟨u, Σλ_jv_j⟩| ≤ ‖u‖‖Σλ_jv_j‖ < ‖u‖ε < c. Contradiction. ∎

## 6. Commuting squares
**Corollary CS.** For finite E, E′ ⊇ E₀: P_E P_{E′} = P_{E∩E′} = P_{E′}P_E.

*Proof.*
- Let D = E ∩ E′, F = E ∖ D and Γ = E′ ∖ D, and let v ∈ S_{E′}.
- P_Dv is definable from v and L_D, and fix(E′) ⊆ fix(D). So P_Dv ∈ S_{E′} (F3), w := v − P_Dv ∈ S_{E′}, and
  w ⊥ L_D.
- By Lemma O, w ⊥ S_E, so w ⊥ L_E. Hence P_Ev = P_EP_Dv + P_Ew = P_Dv, since L_D ⊆ L_E.
- By continuity, P_E = P_D on L_{E′}. So for any x, P_EP_{E′}x = P_DP_{E′}x = P_Dx, since L_D ⊆ L_{E′}.
- Taking adjoints gives P_{E′}P_E = P_D. ∎

## 7. The basis
For finite E ⊇ E₀, put Q_E = Σ_{E₀⊆E″⊆E} (−1)^{|E∖E″|} P_{E″}.

**Lemma 7.1.**
- **(a)** Q_E = P_E ∏_{n∈E∖E₀}(I − P_{E∖{n}}), where the factors commute. Q_E is the projection onto
  N_E := L_E ∩ ⋂_{n∈E∖E₀} L_{E∖{n}}^⊥.
- **(b)** P_E = Σ_{E₀⊆E″⊆E} Q_{E″}.
- **(c)** N_E ⊥ N_{E′} for E ≠ E′.
- **(d)** N_E = cl Q_E[S_E].

*Proof.*
- **(a)** By CS, all the P's commute and P_E∏_{n∈S}P_{E∖{n}} = P_{E∖S} for every S ⊆ E∖E₀ (for S = ∅ this reads
  P_E = P_E); expand the product. Then iterate (H5).
- **(b)** Möbius inversion on the Boolean lattice [E₀, E].
- **(c)** Say n ∈ E ∖ E′. Then n ∉ E₀, since E₀ ⊆ E′. For x ∈ N_E and y ∈ N_{E′}:
  ⟨x, y⟩ = ⟨P_Ex, P_{E′}y⟩ = ⟨x, P_{E∩E′}y⟩ = 0, because L_{E∩E′} ⊆ L_{E∖{n}} ⊥ x.
- **(d)** Q_E = Q_EP_E, so N_E = Q_E[L_E]. Q_E is continuous and S_E is dense in L_E. ∎

**Theorem CM.** H has an ONB in N.

*Proof.*
- For each finite e ⊇ e₀ of A, let B_e be the Gram–Schmidt family (H4) of ⟨Q_eh : h ∈ S_e⟩, enumerated by W_e.
  - Q_e[S_e] is a ℚ(i)-subspace, so its closed span is its closure, N_e (7.1(d)). So B_e is an ONB of N_e.
- The construction is uniform in e (Cor. 4.4), so ⟨B_e⟩ ∈ N and B = ⋃_e B_e ∈ N.
- B is orthonormal by 7.1(c).
- Its span is dense: for h ∈ S_E, h = P_Eh = Σ_{E₀⊆E″⊆E} Q_{E″}h ∈ cl span B by 7.1(b), and ⋃_E S_E = H. ∎

**Corollary.** In N: ONB + BPI + ¬CC. So over ZF, ONB (even with BPI) implies none of CC, DC, MC, AC, or "every
Dedekind-finite set is finite". The same proof works for real Hilbert spaces.

## 8. Remarks
**8.1 σ-completeness is essential.** In N, A is Cohen-finite [BFK §10]. So every vector of ℓ²(A) has finite support
[BFK Prop. 6.0.3]. Let H₀ = {f ∈ ℓ²(A) : Σf = 0}: Cauchy complete but dense in ℓ²(A), hence not σ-complete [BFK
Ex. 6.0.6].

Lemma O fails in H₀:
- Take E₀ = ∅, D = {1}, Γ = {2}, F = {3}, v = δ_{a₂} − δ_{a₁} and u = δ_{a₃} − δ_{a₁}.
- L_D = 0. A vector of H₀ with support {1} has finite support, and that support is a finite subset of A with a name
  fixed by fix({1}).
- Such a set is contained in {a₁}: if it contained a_n with n ≠ 1, then by (F2) and (F4) it would contain infinitely
  many a_m. Its sum is 0, so the vector is 0.
- ⟨u, v⟩ = 1.

The failure is exactly at Step 3:
- K = {δ_{a_n} − δ_{a₁} : n ≠ 1, a_n agrees with q_Γ}, which is infinite by (F4).
- Every convex combination has norm² = 1 + Σλ_j² > 1. The infimum 1 is approached only towards −δ_{a₁} ∉ H₀, so
  there is no least-norm point.

**H₀ has no ONB** (so Cauchy completeness is not enough for Theorem CM). Suppose B ⊆ H₀ is orthonormal with dense
span in H₀. Then its span is also dense in ℓ²(A).
- Fix a ∈ A and let s_n = Σ{⟨δ_a, b⟩b : b ∈ B, |⟨δ_a, b⟩| ≥ 1/n}. By Bessel each sum is finite, and the threshold
  defines it without choices.
- s_n → δ_a in ℓ²(A), in ZF (no Parseval needed): given ε > 0, density gives a finite F ⊆ B with
  dist(δ_a, span F) < ε. The projection of δ_a onto span F involves only the b ∈ F with ⟨δ_a, b⟩ ≠ 0, which all lie
  in {b : |⟨δ_a, b⟩| ≥ 1/n} for large n, and s_n is the projection onto the span of that finite set. So
  ‖δ_a − s_n‖ < ε. In particular the s_n are Cauchy.
- Each s_n ∈ H₀, and H₀ is Cauchy complete, so δ_a ∈ H₀. But δ_a has coordinate sum 1. Contradiction.

**8.2 The other two ingredients.** (Heuristic; not needed for the theorem.)
- **Independence (Step 6).** In an ordered permutation model (Mostowski's), σ_j would also have to preserve the order
  type of ρπ_j[Γ] over F, so Step 6 breaks there.
- **Canonical order (Cor. 4.4).** In Fraenkel's basic permutation model, supports have no canonical listing.

**8.3 Representation-theoretic analogue.** Lemma O and CS are the forcing analogue of a fact about continuous unitary
representations of S_∞ [Lieberman 1972; Tsankov]: the projections onto the fix(E)-invariant vectors satisfy
P_EP_F = P_{E∩F}.

**8.4 Scope (not checked).** The proof seems to use only three things:
- full Sym(ω)-homogeneity of a finite-support product of Cohen forcings;
- a definable linear order on the generics;
- σ-completeness.

So it may extend to other models of this kind.

## Acknowledgements
This note was worked out with substantial help from AI language models: Claude Opus 5.5 (Anthropic), Gemini 4 Neon
(Google) and GPT-6.2 Astra (OpenAI), which also checked drafts. The short argument in Remark 8.1 that H₀ has no ONB was suggested by one of
them. It has not yet been read by a human expert. A version of Theorem CM for complex spaces (without BPI) is formalized in
Lean 4 in [`lean/`](../lean).

## References
- [BFK] B. Blackadar, I. Farah, A. Karagila, *Hilbert spaces without countable AC*, arXiv:2304.09602 (v3; to appear in
  Münster J. Math.).
- [Blass 1984] A. Blass, *Existence of bases implies the axiom of choice*, in: Axiomatic Set Theory (Boulder, 1983),
  Contemp. Math. 31, AMS, 1984, pp. 31–33.
- [BSB96] N. Brunner, K. Svozil, M. Baaz, *The axiom of choice in quantum theory*, Math. Logic Quart. 42 (1996)
  319–340.
- [FMM] I. Farah, J. Marshall-Milne, *Chain conditions and the axiom of choice*, arXiv:2308.11826.
- [Halpern–Lévy 1971] J. D. Halpern, A. Lévy, *The Boolean prime ideal theorem does not imply the axiom of choice*,
  in: Axiomatic Set Theory, Proc. Sympos. Pure Math. 13, Part I, AMS, 1971, pp. 83–134.
- [Jech] T. Jech, *The Axiom of Choice*, North-Holland 1973: §5.3 (the basic Cohen model), Lemma 5.15, Problem 5.18,
  Lemma 5.24, §7.1, Thm 9.1.
- [Lévy 1962] A. Lévy, *Axioms of multiple choice*, Fund. Math. 50 (1962) 475–483.
- [Lieberman 1972] A. Lieberman, *The structure of certain unitary representations of infinite symmetric groups*,
  Trans. Amer. Math. Soc. 164 (1972) 189–198.
- [MSE] *Over ZF, does "every Hilbert space have a basis" imply AC?*, Math.StackExchange question 951846 (2014),
  https://math.stackexchange.com/questions/951846.
- [Pietsch] A. Pietsch, *History of Banach Spaces and Linear Operators*, Birkhäuser 2007 (§§1.3.4, 1.5.5, 7.5.18).
- [Tsankov] T. Tsankov, *Unitary representations of oligomorphic groups*, arXiv:1101.2194.
