# Every Cauchy-complete inner-product space has an orthonormal basis in Holy–Schilhan's model

*Draft note, 2026-12-06. Written with AI workers (Claude, Gemini Neon, GPT-6.2 Sol via Codex) and refereed by them;
no human expert has checked it yet.*

**Abstract.** Pietsch asked whether "every real or complex Hilbert space has an orthonormal basis" implies the axiom
of choice. Read literally in ZF, his Hilbert spaces are Cauchy-complete. We show that in Holy and Schilhan's symmetric
model of ZF + DC + OP + ¬AC every σ-complete real or complex inner-product space has an orthonormal basis. Since DC
makes Cauchy completeness and σ-completeness the same, the answer to Pietsch's question is no: ZF + DC + OP + ONB_C does
not prove AC (it does not even prove DC_{ω₁}).

## 1. Introduction

In ZFC every Hilbert space has an orthonormal basis (ONB): an orthonormal set whose linear span is dense. Without
choice there are two natural meanings of "Hilbert space":
- **Cauchy-complete:** every Cauchy sequence converges. This is Pietsch's definition [Pietsch §1.3.4, §1.5.5].
- **σ-complete** [BFK Def. 1.0.1, 2.0.1]: every decreasing sequence of nonempty closed sets with diameters tending to 0
  has nonempty intersection.

σ-complete spaces are Cauchy-complete in ZF, and the converse holds under countable choice (Cor. 7.6 below); without
it the converse can fail [BFK Ex. 6.0.6]. Write ONB_σ and ONB_C for "every σ-complete (resp. Cauchy-complete) real or
complex inner-product space has an ONB".

**The question.** Pietsch lists as unknown whether his (B_orth), "every real or complex Hilbert space has an orthonormal
basis", implies AC [Pietsch §7.5.18, p. 586]. It was also asked on Math.StackExchange [MSE 951846].

**What was known.** In an earlier note [CM] we showed that in Cohen's basic model every σ-complete space has an ONB
(Theorem CM), so ONB_σ does not imply countable choice. Cohen's model does not answer the Cauchy-complete question,
because it contains a Cauchy-complete space without an ONB [CM, Remark 8.1]. Any model of DC + ONB_σ + ¬AC would answer
it, and that is what we provide.

**Theorem HS.** *proved (in the forcing over V), see Theorem 7.5 and Corollary 7.6.* Let 𝒩 be Holy and Schilhan's model of ZF + DC + OP + ¬AC [H–S], built over L. In 𝒩 every σ-complete
real or complex inner-product space has an orthonormal basis. Consequently Con(ZF) implies
Con(ZF + DC + OP + ONB_C + ¬AC), and Pietsch's question has answer "no".

**Why this model.** Earlier attempts with models of DC failed. In countable-support Cohen models the supports of
vectors form no well-founded lattice, and test spaces built from trees or irrational twists have no ONB there
(in unpublished working notes). Holy and Schilhan build their model in ω₁ stages. Stage 0 adds ω Cohen reals, and each
later stage α adds ω generic surjections from ω onto all earlier generics; supports stay finite. The key structural facts
are:
- every element of 𝒩 has a unique minimal support, and it lives at a single stage (Lemma 3.7);
- within one stage the supports form a Boolean lattice exactly as in Cohen's model, but with the "bottom" being
  everything from earlier stages;
- Holy–Schilhan's injection F : 𝒩 → Ord × A^{<ω}, whose second coordinate lists the generics in the minimal support (Lemma 5.1), gives
  canonical well-orders of each level.

**The proof** runs Theorem CM's method stage by stage.
- **Lemma O_α (§6).** Vectors that are new at disjoint finite sets of stage-α generics are orthogonal, once their
  earlier-stage parts are removed. As in [CM], the proof averages over permutations and takes the least-norm point of a
  closed convex hull, which uses σ-completeness. The permutations that transport row patterns act only at stage α.
- **Commuting squares and Möbius inversion (§7)** split each stage's new part D_α into pairwise orthogonal pieces
  N_{α,c}, one for each finite set c of stage-α generics.
- **Stage decomposition (Lemma 2.1, Lemma 7.3)** puts the stages together; it needs σ-completeness at limit stages.
- **Canonical well-orders (Lemma 5.6)** let transfinite Gram–Schmidt run uniformly in (α, c), so the union of the
  resulting bases is one set in 𝒩.

**What we take from the literature.** We use [H–S] with five repairs. These are forcing-name height in place of rank (Lemma 3.1), the exclusion set in H–S Lemma 21 (Lemma 3.5), the order coding in H–S Lemma 24 (§3.1), the countable covering argument in H–S Proposition 28 (Lemma 3.1), and the row choice in H–S Proposition 30 (§3.1).
We use only full ℙ-generics. For ZF and the symmetric forcing theorem with full generics, see also [Kar19]. We follow [H–S] for the iteration framework, where [KS] is cited for the general form of Fact 4 and for Lemma 8 on normality of the two-step filter.

**Labels.** Every claim carries one label: *proved (ZF)*, *proved (in the forcing over V)*, or *standard fact, check*
(taken from the literature, with a citation).

## 2. Hilbert spaces in ZF

Work in ZF. Let H be a real or complex inner-product space. We call H σ-complete if every decreasing sequence of nonempty closed subsets of H whose diameters tend to zero has nonempty intersection. An orthonormal basis is an orthonormal set with dense linear span. Write cl for topological closure and use the convention that the inner product is linear in its first variable.

**(H1) Nearest points.** *proved (ZF)*. Suppose H is σ-complete, C ⊆ H is nonempty, closed and convex, and y ∈ H. Put d = inf{‖x − y‖ : x ∈ C}. For n ≥ 1 let C_n = {x ∈ C : ‖x − y‖² ≤ d² + 1/n}. Each C_n is closed and nonempty by continuity and the defining property of the infimum. The sets are decreasing. For x,z ∈ C_n their midpoint belongs to C, so the parallelogram identity gives
‖x − z‖² = 2‖x − y‖² + 2‖z − y‖² − 4‖(x + z)/2 − y‖² ≤ 4/n.
By σ-completeness the intersection contains a point, and the diameter bound makes it unique. Membership in every C_n is equivalent to attaining distance d. In particular, a nonempty closed convex set has a unique least-norm point.

**(H2) Projections.** *proved (ZF)*. Let L be a closed subspace of σ-complete H. By (H1), for x ∈ H there is a nearest point p ∈ L. For v ∈ L and real t, the inequality ‖x − p − tv‖² ≥ ‖x − p‖² says that t²‖v‖² − 2t Re⟨x − p,v⟩ ≥ 0. If v ≠ 0, set t = Re⟨x − p,v⟩/‖v‖² to obtain Re⟨x − p,v⟩ = 0. In the complex case apply the same result to iv to get the imaginary part. Thus x − p ∈ L^⊥. Such a decomposition is unique since L ∩ L^⊥ = {0}. Uniqueness gives linearity of P_Lx = p, and P_L is the identity on L and zero on L^⊥. It is idempotent, with range L and kernel L^⊥. Orthogonality gives ⟨P_Lx,y⟩ = ⟨P_Lx,P_Ly⟩ = ⟨x,P_Ly⟩ and ‖P_Lx‖ ≤ ‖x‖. Thus P_L is self-adjoint and continuous, and H = L ⊕ L^⊥.

**(H3) Closed subsets.** *proved (ZF)*. A sequence of nonempty relatively closed subsets of a closed subset of H consists of closed subsets of H. Diameters are the same for the subspace metric. Thus every closed subset of a σ-complete space is σ-complete.

**(H4) Transfinite Gram–Schmidt.** *proved (ZF)*. For an ordinal-indexed family ⟨w_ξ : ξ < θ⟩ in σ-complete H let M_ξ = cl span{w_η : η < ξ} for ξ ≤ θ. For ξ < θ put r_ξ = w_ξ − P_{M_ξ}w_ξ. When r_ξ ≠ 0 include u_ξ = r_ξ/‖r_ξ‖. Each such u_ξ is a unit vector in M_{ξ+1} orthogonal to M_ξ by (H2). This gives orthogonality to all earlier included vectors. The closed span of the included u_η with η < ξ equals M_ξ, by induction. At zero both are {0}. At a successor w_ξ is the sum of a vector of M_ξ and r_ξ, and r_ξ belongs to the span of the new unit vector when it is nonzero. Conversely every new unit vector is in M_{ξ+1}. At a nonzero limit both closed spans are closures of the unions of the earlier spans, since a finite linear combination uses only finitely many indices. In particular the included vectors have closed span M_θ. Each step is a unique operation on sets, so the construction is uniform and needs no choice.

**(H5) Commuting projections.** *proved (ZF)*. For commuting orthogonal projections P and Q, the product PQ is idempotent and self-adjoint. Its values are fixed by both P and Q, and it fixes every vector in ran P ∩ ran Q. A self-adjoint idempotent is orthogonal because x − PQx is orthogonal to every fixed vector. Thus PQ is the projection onto ran P ∩ ran Q. The same argument applies by finite induction to a product of pairwise commuting projections.

**Closure in the two models.** *proved (ZF)*. For S ⊆ H, x ∈ cl S iff for every positive rational r there is s ∈ S with ‖x − s‖ < r. For fixed H,S ∈ 𝒩 this is absolute between 𝒩 and V[G], with the given operations and norm on H. The span in this argument uses the scalar field carried by the structure H. In particular the argument never requires H to be complete in V[G].

**Lemma 2.1 (stage chains).** *proved (ZF)*. Let H be σ-complete and let ⟨L_β : β < θ⟩ be an increasing family of closed subspaces with dense union. Put L_{<β} = cl ⋃_{γ<β} L_γ for β > 0 and L_{<0} = {0}. Then D_β = L_β ⊖ L_{<β} = L_β ∩ L_{<β}^⊥ are pairwise orthogonal and have dense span.

*Proof.* For β > 0 the increasing union is a subspace, so its closure is a closed subspace contained in L_β. At β = 0 the containment holds by definition. If γ < β, D_γ ⊆ L_γ ⊆ L_{<β}, so D_γ ⊥ D_β. By (H2), for x ∈ L_β the vectors P_{L_{<β}}x and x − P_{L_{<β}}x belong to L_{<β} and D_β respectively, and sum to x. Let M be the closed span of the D_β. Induct on β to show L_β ⊆ M. The previous inclusions put L_{<β} in M by closedness, including at a limit. The displayed decomposition puts L_β in M. Now M contains the dense union, so M = H. ∎

**Remark.** *proved (ZF)*. At a nonzero limit β one can have L_{<β} ⊊ L_β, for instance in the chain in the real line that is zero up to ω and the whole line at ω. The projection hypothesis matters. In the incomplete inner-product space c₀₀ of finitely supported scalar sequences with the ℓ² norm, let a_n = 2^{−n−1} and take K = {x : Σ_n x_n a_n = 0}. The functional is bounded by Cauchy–Schwarz and is nonzero, so K is closed and proper. If y ⊥ K, use the vectors a_0 e_n − a_n e_0 for n > 0 to get y_n = (a_n/a_0)y_0. Finite support forces y_0 = 0 and then y = 0. For the two-stage chain K ⊆ c₀₀ the differences are K and {0}, whose span is not dense.

## 3. The model and supports

We work over a ground model V of ZFC with a definable global well-order ◁ — for concreteness, V = L (as in a countable transitive model, or read formally via forcing over V). All citations to Holy–Schilhan below refer to [H–S] (arXiv:2504.02744, HTML version).

### 3.1 The Holy–Schilhan iteration

We summarize the construction and main properties of Holy–Schilhan's symmetric extension (*standard fact, check*: [H–S, §§2–7], with the repairs below).
The five source repairs are forcing-name height in place of rank (Lemma 3.1), the exclusion set in H–S Lemma 21 (Lemma 3.5), the order coding in H–S Lemma 24 (§3.1), the countable covering argument in H–S Proposition 28 (Lemma 3.1), and the row choice in H–S Proposition 30 (§3.1).

- **Symmetric systems and finite-support iterations** ([H–S, §2, Def. 7, Lemma 8, Def. 9]). A *symmetric system* is a triple 𝒮 = (ℙ, 𝒢, ℱ), where ℙ is a forcing preorder with top element 𝟙 = 1_ℙ, 𝒢 is a group of automorphisms of ℙ, and ℱ is a normal filter of subgroups of 𝒢. Every π ∈ 𝒢 acts on ℙ-names by π(ẋ) = {(π(p), π(u̇)) : (p, u̇) ∈ ẋ}, with stabilizer sym(ẋ) = {π ∈ 𝒢 : π(ẋ) = ẋ}. For a set X of ℙ-names we write X^• := {(𝟙, u̇) : u̇ ∈ X}, op(u̇, v̇) := ({{u̇}^•, {u̇, v̇}^•})^• for the canonical Kuratowski ordered-pair name (also written (u̇, v̇)^•, and similarly for finite tuples ⟨u̇_i : i < k⟩^•). The class HS = HS_𝒮 of *hereditarily symmetric names* (or *𝒮-names*) consists of those ℙ-names ẋ with sym(ẋ) ∈ ℱ whose elements (p, u̇) ∈ ẋ all satisfy u̇ ∈ HS.
  - Given 𝒮 and an 𝒮-name 𝒯̇ = (ℚ̇, ℋ̇, ℰ̇)^• for a symmetric system with sym(𝒯̇) = 𝒢, the two-step iteration 𝒮 * 𝒯̇ = (ℙ *_𝒮 ℚ̇, 𝒢 *_𝒮 ℋ̇, ℱ *_𝒮 ℰ̇) ([H–S, Def. 7]) has conditions (p, q̇) (p ∈ ℙ, q̇ an 𝒮-name for an element of ℚ̇), automorphisms (π, σ̇) acting by (p, q̇) ↦ (π(p), σ̇(π(q̇))), and filter generated by (H₀, Ḣ₁) with H₀ ∈ ℱ and H₀ ≤ sym(Ḣ₁). To make ℙ *_𝒮 ℚ̇ a set (and make σ̇(π(q̇)) canonical), [H–S, Def. 7, footnote 3] identifies (p, q̇) with the minimal-cutoff equivalence class of pairs (p, ṙ) with ⊩_𝒮 q̇ = ṙ (repaired using forcing-name height in Lemma 3.1 below).
  - Iterating with finite supports through an ordinal δ ([H–S, Def. 9]) produces ⟨𝒮_α, 𝒯̇_α : α < δ⟩ with 𝒮_α = (ℙ_α, 𝒢_α, ℱ_α), where conditions p̄ = ⟨ṗ(β) : β < α⟩, automorphisms π̄ = ⟨π̇(β) : β < α⟩, and filter generators H̄ = ⟨Ḣ(β) : β < α⟩ each have finite *stage support*:
    supp(p̄) := {β < α : ¬(⊩_{𝒮_β} ṗ(β) = 𝟙̇_β)}, and similarly for supp(π̄) and supp(H̄).
- **Basic product iterands** ([H–S, Def. 14]). For a forcing poset ℝ, 𝒯(ℝ) = (ℚ, ℋ, ℰ) is the symmetric system where ℚ = Fin(ω, ℝ) is the finite-support product of ω copies of ℝ (finite partial functions p : ω ⇀ ℝ, ordered by q ≤ p iff dom(p) ⊆ dom(q) and ∀n ∈ dom(p), q(n) ≤ p(n)), ℋ = Sym_fin(ω) is the group of finitary permutations of ω acting by (π · q)(π(n)) = q(n) (equivalently (π · q)(m) = q(π⁻¹(m))), and ℰ is generated by the pointwise stabilizers fix(e) = {π ∈ ℋ : π↾e = id} for finite e ⊆ ω.
- **The ω₁-iteration and indexing** ([H–S, §5]). We build a finite-support iteration of length ω₁, where ω₁ denotes the ground ω₁, preserved by ccc, and put 𝒮 = 𝒮_{ω₁} = (ℙ, 𝒢, ℱ).
  - *Stage 0:* Cohen's basic system 𝒯(ℂ), where ℂ = Fin(ω, 2) is Cohen forcing (finite partial functions ω ⇀ 2 ordered by reverse inclusion).
  - *Stage α (0 < α < ω₁):* 𝒯̇_α is a 𝒢_α-invariant 𝒮_α-name for 𝒯(Coll(ω, Ȧ_α)), where Coll(ω, A_α) is the poset of finite partial functions ω ⇀ A_α ordered by reverse inclusion, and Ȧ_α is the canonical name for the set of all earlier generics (defined below).
  - *Comparison with Holy–Schilhan's indexing:* [H–S, §5 and footnote 5] write ⟨𝒮_α, 𝒯̇_α : 1 ≤ α ≤ ω₁⟩ with 𝒮₁ = 𝒯(ℂ) and 𝒮_{α+1} = 𝒮_α * 𝒯̇_α (noting in footnote 5 that one may equivalently start with a trivial 𝒮₀ and 𝒯̇₀ = 𝒯(ℂ) so that 𝒮₁ = 𝒮₀ * 𝒯̇₀). In both conventions, the stage-0 generics are g_{0,n} (added by 𝒮₁), the stage-α generics for 0 < α < ω₁ are g_{α,n} (added by 𝒯̇_α in passing from 𝒮_α to 𝒮_{α+1}), A₀ = ∅, A₁ = {g_{0,n} : n < ω}, A_α = {g_{β,n} : β < α, n < ω}, and A = A_{ω₁} = {g_{α,n} : α < ω₁, n < ω}. We write C_α := A_{α+1} ∖ A_α for the set of stage-α generics.
- **Full generics and the model 𝒩** ([H–S, Fact 4]). Every symmetrically generic extension equals V[G]_𝒮 = {ẋ^G : ẋ ∈ HS} for a *full* ℙ-generic filter G over V, satisfies ZF, and obeys the symmetric forcing theorem with respect to the symmetric forcing relation ⊩ := ⊩_𝒮 (which quantifies over HS). We fix a full ℙ-generic filter G over V throughout, and set 𝒩 := V[G]_𝒮. Note that for ẋ, ẏ ∈ HS and p̄ ∈ ℙ, p̄ ⊩_ℙ ẋ = ẏ iff p̄ ⊩_𝒮 ẋ = ẏ: if p̄ ⊩_𝒮 ẋ = ẏ then every full ℙ-generic G ∋ p̄ is symmetrically generic so ẋ^G = ẏ^G; conversely, if p̄ ⊮_𝒮 ẋ = ẏ then some q̄ ≤ p̄ forces_𝒮 ẋ ≠ ẏ, and any full ℙ-generic G ∋ q̄ gives ẋ^G ≠ ẏ^G, so p̄ ⊮_ℙ ẋ = ẏ.
- **Structural facts on the iteration** ([H–S, Lemma 10]). For every α ≤ ω₁:
  - (10.1) Every p̄ ∈ ℙ_α, π̄ ∈ 𝒢_α, and generator H̄ ∈ ℱ_α has finite stage support.
  - (10.2) supp(π̄(p̄)) = supp(p̄).
  - (10.3) π̄(p̄)↾β = (π̄↾β)(p̄↾β) for all β ≤ α.
  - (10.4) Any p̄ ∈ ℙ_β (β ≤ α) pads to p̄ ⌢ ⟨𝟙̇_γ : γ ∈ [β, α)⟩ ∈ ℙ_α, and similarly for π̄ (with iḋ_γ) and H̄ (with ℋ̇_γ). Via this padding, every 𝒮_β-name is canonically an 𝒮_α-name.
  - (10.5) Composition is given by π̄ ∘ σ̄ = ⟨π̇(β) ∘ (π̄↾β)(σ̇(β)) : β < α⟩, with (π̄ ∘ σ̄)↾β = (π̄↾β) ∘ (σ̄↾β).
  - (10.6) Inverse is given by π̄⁻¹ = ⟨(π̄↾β)⁻¹(π̇(β)⁻¹) : β < α⟩, with (π̄⁻¹)↾β = (π̄↾β)⁻¹.
  - (10.10) ℙ_α is a dense subposet of the usual finite-support iteration ℙ'_α of ⟨ℚ̇_β : β < α⟩.
- **Coordinate stabilizers and check permutations** ([H–S, §5]).
  - For finite e ⊆ ω₁ × ω, write e_β := {n < ω : (β, n) ∈ e} and fix(e) := ⟨fix(e_β)ˇ : β < ω₁⟩ ∈ ℱ. By Def. 9(3)(c) and Def. 7(3), π̄ ∈ fix(e) iff for every β < ω₁ and n ∈ e_β, ⊩_{𝒮_β} π̇(β)(ň) = ň. Consequently, for finite e₁, e₂ ⊆ ω₁ × ω, fix(e₁) ∩ fix(e₂) = fix(e₁ ∪ e₂), e₁ ⊆ e₂ implies fix(e₂) ≤ fix(e₁), and fix(∅) = 𝒢.
  - For a function f : ω₁ → Sym_fin(ω) with finite support {β : f(β) ≠ id}, let τ_f := ⟨f(β)ˇ : β < ω₁⟩ ∈ 𝒢 be the corresponding *check permutation* (or *reduced automorphism*), and set 𝒢' := {τ_f}. Because every automorphism fixes check names, Lemma 10(5)–(6) gives τ_f ∘ τ_h = τ_{f∘h} and τ_f⁻¹ = τ_{f⁻¹}; in particular, check permutations supported at disjoint sets of stages commute. Writing f · (β, n) = (β, f(β)(n)), we have τ_f fix(e) τ_f⁻¹ = fix(f · e) ([H–S, §5]).
  - For α < ω₁ and D ⊆ ω, let Π_α := {τ_f ∈ 𝒢' : f(β) = id for all β ≠ α} (the *stage-α-only* check permutations) and Π_{α,D} := {τ_f ∈ Π_α : f(α)↾D = id}.
- **Key iteration lemmas from [H–S]** (*standard fact, check*, modulo Lemma 3.1):
  - *[H–S, Lemma 15] (coordinate supports).* For any ẋ ∈ HS and p̄ ∈ ℙ, there are q̄ ≤ p̄, ẏ ∈ HS, and finite e ⊆ ω₁ × ω such that fix(e) ≤ sym(ẏ) and q̄ ⊩_ℙ ẋ = ẏ.
  - *[H–S, Lemma 17] (density of reduced automorphisms).* For any π̄ ∈ 𝒢, p̄ ∈ ℙ, and *arbitrary* ℙ-name ẋ (not necessarily in HS), there are q̄ ≤ p̄ and a finite-support f : ω₁ → Sym_fin(ω) such that q̄ ⊩_ℙ π̄(ẋ) = τ_f(ẋ). Moreover, whenever π̄ ∈ fix(e), we may take τ_f ∈ fix(e) as well. (Proof in [H–S]: extend p̄ finitely often to decide π̇(β) for each β ∈ supp(π̄), then apply [H–S, Lemma 12].)
  - *[H–S, Lemma 18] (dropping the tail).* Let α < ω₁, ẋ₀, …, ẋ_{k−1} ∈ HS, and finite e_i ⊆ α × ω with fix(e_i) ≤ sym(ẋ_i) (i < k). For any formula φ(v₀, …, v_{k−1}) and any p̄, q̄ ∈ ℙ with p̄↾α = q̄↾α, p̄ ⊩_𝒮 φ(ẋ⃗) iff q̄ ⊩_𝒮 φ(ẋ⃗).
  - *[H–S, Lemma 20] (name collapse).* If p̄ ∈ ℙ, ẋ ∈ HS, and e ⊆ ω₁ × ω is finite and nonempty with fix(e) ≤ sym(ẋ) and β = max dom(e), then there are q̄ ≤ p̄ and ẏ ∈ HS with fix({β} × e_β) ≤ sym(ẏ) and q̄ ⊩_ℙ ẏ = ẋ.
  - *[H–S, Lemma 21] (name intersection).* If α < ω₁, p̄ ∈ ℙ, a₀, a₁ ⊆ ω are finite, ẋ, ẏ ∈ HS with fix({α} × a₀) ≤ sym(ẋ), fix({α} × a₁) ≤ sym(ẏ), and p̄ ⊩_ℙ ẋ = ẏ, then there are q̄ ≤ p̄, finite e ⊆ (α + 1) × ω with e_α = a₀ ∩ a₁, and ż ∈ HS with fix(e) ≤ sym(ż) and q̄ ⊩_ℙ ż = ẋ.
- **Axioms holding in 𝒩** (*standard fact, check*):
  - ℙ is ccc ([H–S, Lemma 27]).
  - 𝒩 ⊨ ZF + DC ([H–S, Fact 4, Prop. 28, Cor. 29], via σ-covering between 𝒩 and V[G]).
  - 𝒩 ⊨ OP ([H–S, Lemma 24, Prop. 25, Claim 26]). (*proved (in the forcing over V)* for the repair below) Order the row filters by stage. Within stage 0 order their unions lexicographically under 0 < 1. At a later stage order the unions lexicographically using the already constructed linear order on A_α. Distinct unions differ at a least natural number. At a limit take the union of the previous orders. The recursion takes place in 𝒩. It is unique from the invariant strata sequence (§3.3), so Fact 5 gives an invariant name for the order. Proposition 25 and Claim 26 use only its being an invariant linear order. They give the invariant class injection F : 𝒩 → Ord × A^{<ω}. Ordering the target by ordinal and then by a linear order of finite tuples gives OP by restriction to each set.
  - 𝒩 ⊨ ¬DC_{ω₁}, hence 𝒩 ⊨ ¬AC ([H–S, Prop. 30]). (*proved (in the forcing over V)* for the repair below) In Proposition 30 take any row n forced to occur as an image at a stage α above every stage in the support of the injection name (any stage is allowed when the support is empty). Normalize and truncate the condition at α+1. Swap n with an unused row m distinct from n. The original and moved conditions are compatible by their common prefix and agreeing overlap, as in Lemma 3.7(c). Distinctness prevents the two forced values from agreeing. Thus every image must lie among the countably many ground labels below a fixed stage in V[G], where ω₁ is preserved by ccc.

---

### 3.2 Height repair, symmetry, and definability

In [H–S, §2], the class HS is stratified into sets HS_γ of 𝒮-names of rank < γ. Several proofs use invariance of these sets under automorphisms. If rank means literal set rank, cutoff invariance already fails in the basic Cohen product. Moving the only occupied row of p from 0 to a sufficiently large integer raises the rank of the HS name {(p,∅)}. A cutoff between the ranks distinguishes the two names. We use forcing-name height throughout. This repairs cutoff invariance. Each application still needs its own witness bound.

For any ℙ-name ẋ, define its **height** by ∈-recursion:
- ht(ẋ) := sup{ht(u̇) + 1 : ∃p̄ ∈ ℙ ((p̄, u̇) ∈ ẋ)} (with sup ∅ = 0).

For each ordinal γ, set HS^ht_γ := {ẋ ∈ HS : ht(ẋ) < γ}.

**Lemma 3.1 (height repair).** *proved (in the forcing over V).*
- **(a)** For every poset automorphism π of ℙ and every ℙ-name ẋ, ht(π(ẋ)) = ht(ẋ).
- **(b)** For every ordinal γ, HS^ht_γ is a set in V, and π̄[HS^ht_γ] = HS^ht_γ for every π̄ ∈ 𝒢.
- **(c)** Replacing HS_γ (and "minimal rank") by HS^ht_γ (and "minimal height") in [H–S] and using the witness bounds and row guard below justifies the following constructions: Fact 5 (extended also to formulas with class 𝒮-name parameters), Prop. 6, Def. 7 footnote 3, Lemma 15, the definition of ġ_{α,n} in §5, Lemma 20, and Prop. 28.

*Proof.*
- **(a)** By ∈-induction on ẋ: since (q̄, ẇ) ∈ π(ẋ) iff (q̄, ẇ) = (π(p̄), π(u̇)) for some (p̄, u̇) ∈ ẋ, the induction hypothesis gives ht(π(u̇)) = ht(u̇), so
  ht(π(ẋ)) = sup{ht(π(u̇)) + 1 : (p̄, u̇) ∈ ẋ} = sup{ht(u̇) + 1 : (p̄, u̇) ∈ ẋ} = ht(ẋ).
- **(b)** Define sets Name_γ in V by recursion on γ: Name₀ = ∅, Name_{α+1} = 𝒫(ℙ × Name_α), and Name_λ = ⋃_{α < λ} Name_α for limit λ. By induction on γ, Name_γ = {ẋ : ẋ is a ℙ-name and ht(ẋ) < γ}:
  - at γ = 0, both are empty;
  - at γ = α + 1, ẋ ∈ Name_{α+1} ⇔ ∀(p̄, u̇) ∈ ẋ (u̇ ∈ Name_α) ⇔ ∀(p̄, u̇) ∈ ẋ (ht(u̇) + 1 ≤ α) ⇔ ht(ẋ) < α + 1;
  - at limit λ, ht(ẋ) < λ iff ht(ẋ) < α for some α < λ.
  Since ℙ is a set in V, each Name_γ is a set in V, and so is HS^ht_γ = HS ∩ Name_γ. Next, every π̄ ∈ 𝒢 maps HS onto HS: by induction on ht(ẋ), if ẋ ∈ HS then sym(π̄(ẋ)) = π̄ sym(ẋ) π̄⁻¹ ∈ ℱ (because ℱ is normal) and all children π̄(u̇) lie in HS, so π̄[HS] ⊆ HS; applying the same to π̄⁻¹ gives π̄[HS] = HS. Combined with (a), π̄[HS^ht_γ] = HS^ht_γ.
- **(c)** The height pools are invariant sets, they exhaust HS, and each pool contains the children of its members. Use them as follows.
  - *Def. 7 footnote 3:* In a two-step iteration, {(p, ṙ) : ṙ ∈ HS^ht_γ, ⊩_𝒮 q̇ = ṙ} (for least γ making it nonempty) is a set, and every π ∈ 𝒢 maps the class of (p, q̇) bijectively onto the class of (π(p), π(q̇)) with the exact same least height γ; in a Def. 9 iteration sequence ⟨ṗ(β) : β < α⟩, each coordinate is correspondingly the minimal-height forced-equality class {ṙ ∈ HS^ht_{𝒮_β, γ} : ⊩_{𝒮_β} q̇ = ṙ} (and likewise for π̇(β), Ḣ(β)).
     For a named iterand ℚ̇ with sym(ℚ̇) = 𝒢, take B to be the set of immediate children of all candidate element names occurring in ℚ̇; then B ⊆ HS is 𝒢-invariant. For any total HS name q̇ forced to belong to ℚ̇, the name q̇' := {(p, u̇) : u̇ ∈ B and p ⊩_𝒮 u̇ ∈ q̇} belongs to HS (with sym(q̇') ≥ sym(q̇) ∈ ℱ by 𝒢-invariance of B and symmetry), has height ≤ ht(ℚ̇), and equals q̇ in every generic (an evaluated candidate in ℚ̇ gives every member of q̇, and the truth lemma supplies its membership condition). This gives a uniform height bound and hence a set of coordinate classes. The same argument applies to total factor names for ℝ̇_α (since sym(ℝ̇_α) = 𝒢_α). Use ground check names directly at stage 0. A coordinate class is determined by global forced equality; compute any action on a representative and recanonicalize at the least height cutoff, so equality of resulting class coordinates is literal.
  - *Fact 5 (with class parameters):* Suppose p̄ ⊩_𝒮 ∃!y φ(y, ẋ₀, …, ẋ_k, Ṗ₁, …, Ṗ_m) where ẋ_i ∈ HS and Ṗ_j are class 𝒮-names (over (V, Def(V)) ⊨ GB). By Collection in V over the set ℙ, there is an ordinal γ₀ such that whenever q̄ ≤ p̄ forces φ(ẇ, ẋ⃗, Ṗ⃗) for some ẇ ∈ HS, it does so for some ẇ ∈ HS^ht_{γ₀}; hence p̄ ⊩_𝒮 ∃y ∈ (HS^ht_{γ₀})^• φ(y, ẋ⃗, Ṗ⃗). Let γ be the least such ordinal, and define
    ẏ := {(q̄, ż) ∈ ℙ × HS^ht_γ : q̄ ⊩_𝒮 ∀y (φ(y, ẋ⃗, Ṗ⃗) → ż ∈ y)}.
    This is a set in V with children in HS. By (b) and Fact 3.2 below (which uses only (b) for 𝒢-invariance of HS, not Fact 5), every π̄ ∈ (⋂_i sym(ẋ_i)) ∩ (⋂_j sym(Ṗ_j)) satisfies π̄(ẏ) = ẏ, so ẏ ∈ HS with sym(ẏ) ≥ (⋂_i sym(ẋ_i)) ∩ (⋂_j sym(Ṗ_j)). For any full ℙ-generic H ∋ p̄, the unique y₀ with V[H]_𝒮 ⊨ φ(y₀, ẋ⃗^H, Ṗ⃗^H) has a name ẇ ∈ HS^ht_γ; if z ∈ ẏ^H then some q̄ ∈ H forces ż ∈ y₀ so z ∈ y₀, and conversely if z ∈ y₀ = ẇ^H then z = ż^H for some (s̄, ż) ∈ ẇ, where ht(ż) < ht(ẇ) < γ puts ż ∈ HS^ht_γ, so some q̄ ∈ H forces ∀y (φ(y, ẋ⃗, Ṗ⃗) → ż ∈ y), giving z ∈ ẏ^H. Thus ẏ^H = y₀ for every H ∋ p̄, and hence p̄ ⊩_𝒮 φ(ẏ, ẋ⃗, Ṗ⃗) (using the same ⊩_ℙ vs ⊩_𝒮 argument as in §3.1).
  - *Prop. 6 (Collection):* Use the HS children of the HS domain name ȧ (reading [H–S]'s "ℙ-name ȧ" as an HS-name). For each fixed pair (q̄, ẋ) with ẋ ∈ ran(ȧ) and with a forced witness under q̄, take the least height of an HS name ẏ such that q̄ ⊩_𝒮 φ(ẋ, ẏ, Ẋ). Over (V, Def(V)), the class name Ẋ is definable in V from set parameters, so these predicates are definable in V and Collection bounds these minima over the set ℙ × ran(ȧ). The name of all such (q̄, ẏ) using the least heights for each pair is therefore a set and is fixed by sym(Ẋ) ∩ sym(ȧ), by (a), (b), and symmetry. The truth lemma gives witnesses densely below any condition forcing the premise of Collection.
  - *Lemmas 15 and 20:* Take the cutoff γ := ht(ẋ), strictly above the heights of the original immediate subnames of ẋ. In Lemma 20, extend p̄ to q̄ ≤ p̄ deciding the finitely many inputs in ω at which the retained stage-α collapse row recovers the earlier generics of e. Then q̄ forces the membership characterization ẋ = {z : φ(z, Γ̇, ⟨ġ_{α,n} : n ∈ e_α⟩^•, v̌⃗)}. Form ẏ from all pairs (r̄, ż) in ℙ × HS^ht_γ with r̄ ⊩_ℙ φ(ż, Γ̇, ⟨ġ_{α,n} : n ∈ e_α⟩^•, v̌⃗). The comprehension ranges over all of ℙ, so fix({α} × e_α) ≤ sym(ẏ). In any generic containing q̄, the characterization gives ẏ^G ⊆ ẋ^G, and each element of ẋ^G is evaluated from an immediate subname of ẋ of height < γ. The truth lemma then gives the reverse inclusion. Thus q̄ ⊩_ℙ ẏ = ẋ.
  - *Row names in [H–S, §5]:* Bound representatives of all total factor names, including totalized row values, by the iterand-pool argument. The guarded row formula is displayed in §3.3 and verified in Lemma 4.4(a).
  - *Prop. 28:* Work over any ZFC ground V. The empty set is covered by ∅. For a nonempty countable x ⊆ 𝒩 in V[G], pick a ℙ-name ḟ for a surjection ω → x in V[G] and p̄ ∈ G forcing that ḟ has domain ω. For each n < ω let D_n be the set of q̄ ≤ p̄ forcing ḟ(ň) = ż for some ż ∈ HS. Take a maximal antichain A_n in D_n and choose a witness ż_{n,q̄} for each q̄ ∈ A_n. These choices are made in V, using Collection to bound candidate witness heights. Since ḟ^G(n) ∈ 𝒩, the truth lemma gives some s̄ ∈ G ∩ D_n by strengthening below p̄. The antichain A_n is predense below s̄, because every extension of s̄ belongs to D_n. Hence G meets A_n. By ccc, c₀ := {ż_{n,q̄} : n < ω, q̄ ∈ A_n} is countable in V, and its evaluations cover x in the actual G. For each candidate ż ∈ c₀, choose a maximal antichain of local rewrites from Lemma 15. Each antichain is countable by ccc, and the resulting countable set c of replacement names still covers x in G. Choose α with 0 < α < ω₁ above all their supports and take γ > sup{ht(ẏ) : ẏ ∈ c} so that HS^ht_γ contains all children of members of c. The countable family constructed in Proposition 28 then covers x. ∎

**Fact 3.2 (symmetry lemma).** *proved (in the forcing over V), extending [H–S, Fact 2 and Prop. 6].*
Let π̄ ∈ 𝒢, p̄ ∈ ℙ, ẋ₀, …, ẋ_k ∈ HS, and let Ṗ₁, …, Ṗ_m be class 𝒮-names (in particular, any class 𝒮-names with sym(Ṗ_j) = 𝒢). For any formula φ(v₀, …, v_k, X₁, …, X_m) in the language of set theory with class predicates,
- p̄ ⊩_𝒮 φ(ẋ₀, …, ẋ_k, Ṗ₁, …, Ṗ_m)  iff  π̄(p̄) ⊩_𝒮 φ(π̄(ẋ₀), …, π̄(ẋ_k), π̄(Ṗ₁), …, π̄(Ṗ_m)).

In particular, when sym(Ṗ_j) = 𝒢 for all j, p̄ ⊩_𝒮 φ(ẋ⃗, Ṗ⃗) iff π̄(p̄) ⊩_𝒮 φ(π̄(ẋ⃗), Ṗ⃗). Moreover, [H–S, Lemma 18] extends verbatim to formulas φ(ẋ⃗, Ṗ⃗) with 𝒢-invariant class 𝒮-names Ṗ⃗.

*Proof.*
[H–S, Fact 2] states the corresponding equivalence for full forcing ⊩_ℙ and any automorphism of ℙ without class parameters; [H–S, Prop. 6] extends ⊩_𝒮 to class 𝒮-names. For ⊩_𝒮 and π̄ ∈ 𝒢, proceed by induction on the complexity of φ (and ∈-rank of names for atomic formulas):
- Atomic formulas ẋ ∈ ẏ and ẋ = ẏ are verified by mutual induction on the heights of ẋ, ẏ using only that π̄ is an order automorphism of ℙ; atomic formulas ẋ ∈ Ṗ_j use the forcing definition (p̄ ⊩_𝒮 ẋ ∈ Ṗ_j iff densely below p̄ there is q̄ and (r̄, u̇) ∈ Ṗ_j with q̄ ≤ r̄ and q̄ ⊩_𝒮 ẋ = u̇), which is preserved because (r̄, u̇) ∈ Ṗ_j ⇔ (π̄(r̄), π̄(u̇)) ∈ π̄(Ṗ_j).
- Boolean connectives (¬, ∧) follow immediately from the induction hypothesis and the fact that π̄ is an order automorphism of ℙ.
- For existential quantification ∃v ψ(v, ẋ⃗, Ṗ⃗): p̄ ⊩_𝒮 ∃v ψ(v, ẋ⃗, Ṗ⃗) iff densely below p̄ there are q̄ ≤ p̄ and u̇ ∈ HS with q̄ ⊩_𝒮 ψ(u̇, ẋ⃗, Ṗ⃗); because π̄ is an order automorphism of ℙ and maps HS bijectively onto HS (Lemma 3.1(b)), this holds iff densely below π̄(p̄) there are q̄' ≤ π̄(p̄) and u̇' ∈ HS with q̄' ⊩_𝒮 ψ(u̇', π̄(ẋ⃗), π̄(Ṗ⃗)), i.e., π̄(p̄) ⊩_𝒮 ∃v ψ(v, π̄(ẋ⃗), π̄(Ṗ⃗)).

For the extension of [H–S, Lemma 18]: the proof in [H–S] constructs an automorphism π̄ ∈ ⋂_i fix(e_i) ≤ 𝒢 with π̄(r̄) compatible with p̄ and applies symmetry; since sym(Ṗ_j) = 𝒢, every such π̄ also fixes every Ṗ_j, so the exact same proof gives p̄ ⊩_𝒮 φ(ẋ⃗, Ṗ⃗) iff q̄ ⊩_𝒮 φ(ẋ⃗, Ṗ⃗) whenever p̄↾α = q̄↾α and e_i ⊆ α × ω. ∎

**Lemma 3.3 (definability ⇒ support).** *proved (in the forcing over V).*
Suppose x ∈ 𝒩 is the unique y ∈ 𝒩 such that 𝒩 ⊨ φ(y, x₁, …, x_k, P₁, …, P_m), where each x_i ∈ 𝒩 has support e_i (a finite subset of ω₁ × ω) and each P_j is a set or class with a 𝒢-invariant 𝒮-name Ṗ_j (such as ground sets via check names, ⟨A_α : α ≤ ω₁⟩, <, or the class F). Then x has support ⋃_{i=1}^k e_i.

*Proof.*
For each i, choose ẋ_i ∈ HS with ẋ_i^G = x_i and fix(e_i) ≤ sym(ẋ_i). By [H–S, Prop. 6] (symmetric forcing theorem with class parameters), there is p̄ ∈ G such that p̄ ⊩_𝒮 ∃!y φ(y, ẋ₁, …, ẋ_k, Ṗ₁, …, Ṗ_m). By height-bounded Fact 5 (Lemma 3.1(c)), there is ẏ ∈ HS with
- sym(ẏ) ≥ (⋂_{i=1}^k sym(ẋ_i)) ∩ (⋂_{j=1}^m sym(Ṗ_j)) ≥ ⋂_{i=1}^k fix(e_i) = fix(⋃_{i=1}^k e_i)
and p̄ ⊩_𝒮 φ(ẏ, ẋ₁, …, ẋ_k, Ṗ₁, …, Ṗ_m). Since p̄ ∈ G, we have 𝒩 ⊨ φ(ẏ^G, x₁, …, x_k, P₁, …, P_m). By uniqueness of x, ẏ^G = x, so ẏ witnesses that x has support ⋃_{i=1}^k e_i. ∎

---

### 3.3 Value supports and the minimal support supp(x)

Recall that x ∈ 𝒩 *has support e* (for a finite set e ⊆ ω₁ × ω) if there exists ẋ ∈ HS with ẋ^G = x and fix(e) ≤ sym(ẋ).

**Lemma 3.4 (collapse, value form).** *proved (in the forcing over V), from [H–S, Lemma 20].*
If x ∈ 𝒩 has a nonempty finite support e ⊆ ω₁ × ω and β = max dom(e), then x has support {β} × e_β.

*Proof.*
Pick ẋ ∈ HS with ẋ^G = x and fix(e) ≤ sym(ẋ). Let
D := {q̄ ∈ ℙ : ∃ẏ ∈ HS (fix({β} × e_β) ≤ sym(ẏ) ∧ q̄ ⊩_ℙ ẏ = ẋ)}.
By [H–S, Lemma 20] (with Lemma 3.1(c)), D is dense in ℙ. The set D belongs to V by Separation and the forcing theorem. Since G is full ℙ-generic over V, pick q̄ ∈ G ∩ D and the corresponding ẏ ∈ HS. Then ẏ^G = ẋ^G = x and fix({β} × e_β) ≤ sym(ẏ), so x has support {β} × e_β. ∎

**Lemma 3.5 (intersection, value form).** *proved (in the forcing over V), from [H–S, Lemma 21].*
Let α < ω₁ and let a, b ⊆ ω be finite. If x ∈ 𝒩 has both supports {α} × a and {α} × b, then:
- if a ∩ b ≠ ∅, then x has support {α} × (a ∩ b);
- if a ∩ b = ∅, then x has some finite support e ⊆ α × ω (hence, by Lemma 3.4, either support ∅ or a support {β} × c for some β < α and nonempty finite c ⊆ ω).

*Proof.*
Pick ẋ, ẏ ∈ HS with ẋ^G = ẏ^G = x, fix({α} × a) ≤ sym(ẋ), and fix({α} × b) ≤ sym(ẏ). Since G is full ℙ-generic and ẋ^G = ẏ^G, pick p̄ ∈ G with p̄ ⊩_ℙ ẋ = ẏ. By [H–S, Lemma 21], the set
D := {q̄ ≤ p̄ : ∃e ∈ [(α + 1) × ω]^{<ω} ∃ż ∈ HS (e_α = a ∩ b ∧ fix(e) ≤ sym(ż) ∧ q̄ ⊩_ℙ ż = ẋ)}
is dense below p̄. In the proof of [H–S, Lemma 21], use a₀ = a and a₁ = b. At α = 0, ṗ(0) is a ground condition, so take e′ = ∅. For α > 0, apply Lemma 15 at the prefix stage 𝒮_α to ṗ(α) below p̄↾α. This gives q̄₀ ≤ p̄↾α, a finite e′ ⊆ α × ω, and an 𝒮_α-name ṙ with fix(e′) ≤ sym_{𝒮_α}(ṙ) and q̄₀ ⊩_{ℙ_α} ṙ = ṗ(α). Apply height-bounded Fact 5 in 𝒮_α to the operation that takes ṙ when it belongs to ℚ̇_α and takes the top condition 𝟙̇_α otherwise. The resulting name is forced globally to belong to ℚ̇_α and is still fixed by fix(e′), since ℚ̇_α and its top are invariant. It agrees with ṗ(α) below q̄₀. Use its forced-equality class for q̇(α) in the strengthened condition q̄ ≤ p̄.

Require the fresh targets of the swap σ to avoid all of a₁∖a₀ as well as the exclusion set d in [H–S, Lemma 21]. Match the patterns on the occupied source rows of a₁∖a₀ and assign fresh targets to the unused source rows as well. These choices make the swaps disjoint. In the final paragraph of [H–S, Lemma 21], invoke Lemma 18 only on the HS-equalities ẋ = τ_h(ẏ) and τ_f(ẋ) = τ_h(ẏ). The equality τ_f(ẋ)^G = τ_f(ẏ′)^G follows by evaluating the transported equality at τ_f(q̄) ∈ G, even though ẏ′ can fail to be HS.

Since p̄ ∈ G and G is full ℙ-generic, pick q̄ ∈ G ∩ D, giving e ⊆ (α + 1) × ω with e_α = a ∩ b and ż ∈ HS with fix(e) ≤ sym(ż) and ż^G = ẋ^G = x.
- If a ∩ b ≠ ∅, then max dom(e) = α and e_α = a ∩ b, so Lemma 3.4 gives that x has support {α} × (a ∩ b).
- If a ∩ b = ∅, then e ⊆ α × ω (in particular, if α = 0 then e = ∅). If e ≠ ∅, setting β = max dom(e) < α and applying Lemma 3.4 gives support {β} × e_β. ∎

**Lemma 3.6 (inclusions).** *proved (in the forcing over V).*
Let α < ω₁ and let a, b ⊆ ω be finite with a ≠ ∅ in (a).
- **(a)** If x ∈ 𝒩 has support ∅ or a support {β} × c with β < α (c ⊆ ω finite), then x has support {α} × a.
- **(b)** If x ∈ 𝒩 has support {α} × a and a ⊆ b, then x has support {α} × b.

*Proof.*
- **(a)** If x has support ∅, then some ẋ ∈ HS with ẋ^G = x has fix(∅) = 𝒢 ≤ sym(ẋ), so fix({α} × a) ≤ 𝒢 ≤ sym(ẋ). If x has support {β} × c with β < α, let ẋ ∈ HS witness this and set e := ({β} × c) ∪ ({α} × a). Then fix(e) ≤ fix({β} × c) ≤ sym(ẋ), so x has support e. Since a ≠ ∅ and β < α, max dom(e) = α and e_α = a, so Lemma 3.4 gives that x has support {α} × a.
- **(b)** Since a ⊆ b, fix({α} × b) ≤ fix({α} × a), so any name witnessing support {α} × a also witnesses support {α} × b. ∎

Let 𝒞 := {∅} ∪ {{α} × a : α < ω₁, a ∈ [ω]^{<ω} ∖ {∅}} be the set of *canonical supports*. Define a partial order ⊴ on 𝒞 by:
- ∅ ⊴ s for every s ∈ 𝒞;
- {β} × b ⊴ {α} × a iff either β < α, or (β = α and b ⊆ a).

Note that (𝒞, ⊴) is well-founded (mapping ∅ ↦ (0, 0) and {α} × a ↦ (α + 1, |a|) is strictly order-preserving into ω₁ × ω with the lexicographic order).

Read the row-name construction and the proof of Lemma 4.4(a) by induction on the stage. The canonical patterns there use the earlier orbit description of A_α and require no uniqueness of patterns. Once the row generic is identified, distinctness gives uniqueness. Padding a name recursively pads its conditions. It commutes with automorphisms by [H–S, Lemma 10(3)–(4)], so the stabilizer of the padded name contains the preimage of the earlier stabilizer.

**Generics and strata** (*proved (in the forcing over V)*, from [H–S, §5]).
- *Guarded row name:* For α > 0, choose a cutoff γ_α above the uniform height bound for representatives of total factor names for ℝ̇_α from Lemma 3.1(c). Here HS^ht_{𝒮_α, γ_α} denotes the height pool at stage α. Interpret q̇(α) using any representative of its forced-equality class. With subnames padded to stage α + 1, put

  ġ_{α,n} := {(q̄, ṙ) ∈ ℙ_{α+1} × HS^ht_{𝒮_α, γ_α} : q̄↾α ⊩_{𝒮_α} (ň ∈ dom(q̇(α)) ∧ ṙ = q̇(α)(ň))}.

  At stage 0 put ġ_{0,n} := {(q̄, ǔ) : q̄ ∈ ℙ₁ has ground coordinate s, n ∈ dom(s), and u = s(n)}. The names are then padded to the full iteration.

- For each (α, n) ∈ ω₁ × ω, the canonical name ġ_{α,n} ∈ HS ([H–S, §5], with Lemma 3.1(c)) evaluates to the generic filter g_{α,n} on ℝ̇_α^{G_α} (ℂ for α = 0, Coll(ω, A_α) for α > 0), satisfies fix({(α, n)}) ≤ sym(ġ_{α,n}) (note [H–S, §5] prints "{α,n}" for "{(α,n)}"), and satisfies τ_f(ġ_{α,n}) = ġ_{α, f(α)(n)} for every τ_f ∈ 𝒢'. Its union ⋃ g_{α,n} is the induced generic function (ω → 2 for α = 0; onto ω → A_α for α > 0), and g_{α,n} and ⋃ g_{α,n} are mutually definable with no parameters (g_{α,n} = {s : s ⊆ ⋃ g_{α,n} finite}).
- *Pairwise distinctness:* For β < α and any m, n < ω, g_{β,m} ∈ A_α; by density in Coll(ω, A_α), g_{β,m} lies in the range of some condition in g_{α,n}, so g_{β,m} ∈ TC(g_{α,n}), whence g_{α,n} ≠ g_{β,m} by Foundation. Within one stage α, for n ≠ m, ℝ̇_α^{G_α} has at least two incompatible extensions of ∅ (as 2 and A_α each have size ≥ 2), so by density in ℚ̇_α^{G_α} we have g_{α,n} ≠ g_{α,m}. Consequently, C_α := A_{α+1} ∖ A_α = {g_{α,n} : n < ω} for every α < ω₁, and n ↦ g_{α,n} is a bijection ω → C_α in V[G].
- *𝒢-invariant names for the strata:* For each δ ≤ ω₁, [H–S, §5] defines Ȧ_δ := {π̄(ġ_{α,n}) : π̄ ∈ 𝒢_δ, (α, n) ∈ δ × ω}^• ∈ HS, at stage δ. It is fixed by 𝒢_δ and is then padded to the full iteration, where sym(Ȧ_δ) = 𝒢. By [H–S, Lemma 17], ⊩_ℙ Ȧ_δ = {ġ_{α,n} : (α, n) ∈ δ × ω}^•, so Ȧ_δ^G = A_δ. Hence {(𝟙, op(δ̌, Ȧ_δ)) : δ ≤ ω₁} is a 𝒢-invariant 𝒮-name for the sequence ⟨A_δ : δ ≤ ω₁⟩. Likewise, each C_α has the 𝒢-invariant name Ċ_α obtained by padding {π̄(ġ_{α,n}) : π̄ ∈ 𝒢_{α+1}, n < ω}^• from stage α+1 (and ⟨C_α : α < ω₁⟩ has a 𝒢-invariant 𝒮-name by Lemma 3.3).

**Lemma 3.7 (minimal support, value form).** *proved (in the forcing over V), matching [H–S, Def. 22 and Cor. 23].*
- **(a)** Every x ∈ 𝒩 has a unique ⊴-least support in 𝒞, denoted supp(x) (not to be confused with the finite stage support supp(p̄) ⊆ ω₁ of a forcing condition p̄ from §3.1).
- **(b)** Write stage(x) = 0, c(x) = ∅ when supp(x) = ∅, and stage(x) = α, c(x) = {g_{α,n} : n ∈ a} when supp(x) = {α} × a (a ≠ ∅). Then:
  - x has support ∅ iff supp(x) = ∅;
  - for every α < ω₁ and every nonempty finite b ⊆ ω, x has support {α} × b iff supp(x) ⊴ {α} × b iff supp(x) = ∅, or stage(x) < α, or (stage(x) = α and c(x) ⊆ {g_{α,n} : n ∈ b}).
- **(c)** For every (α, n) ∈ ω₁ × ω, supp(g_{α,n}) = {(α, n)}.
- **(d)** *(Connection to [H–S, Def. 22 and Cor. 23].)* If q̄ ∈ G, ẏ ∈ HS with ẏ^G = x, α < ω₁, and a ∈ [ω]^{<ω} are such that {α} × a is a minimal support for ẏ below q̄ in the sense of [H–S, Def. 22], then supp(x) = {α} × a (with α = 0 whenever a = ∅, so {0} × ∅ = ∅).
Read the missing stabilizer symbols in [H–S, Definition 22 and Corollary 23] as stabilizers of the indicated names.

*Proof.*
- **(a)** *Existence of a support in 𝒞:* Let x = ẋ^G with ẋ ∈ HS. By [H–S, Lemma 15], {q̄ ∈ ℙ : ∃e ∈ [ω₁ × ω]^{<ω} ∃ẏ ∈ HS (fix(e) ≤ sym(ẏ) ∧ q̄ ⊩_ℙ ẋ = ẏ)} is dense in ℙ; taking q̄ ∈ G yields a finite support e of x. If e = ∅ then ∅ ∈ 𝒞 is a support of x; if e ≠ ∅ then Lemma 3.4 collapses e to {max dom(e)} × e_{max dom(e)} ∈ 𝒞.
  - *Existence and uniqueness of a ⊴-least element:* If x has support ∅, then ∅ is ⊴-below every element of 𝒞, hence the unique ⊴-least support. Otherwise, x does not have support ∅. Let α < ω₁ be the least ordinal for which x has a support {α} × a with a ≠ ∅, and among all nonempty finite a with {α} × a a support of x, choose a₀ of minimal cardinality (hence ⊆-minimal). We claim {α} × a₀ ⊴ s for every support s ∈ 𝒞 of x. Since s ≠ ∅, write s = {β} × b with b ≠ ∅. By minimality of α, β ≥ α. If β > α then {α} × a₀ ⊴ {β} × b by definition. If β = α, then x has both supports {α} × a₀ and {α} × b. By Lemma 3.5, a₀ ∩ b cannot be empty (otherwise x would have support ∅ or a support at a stage < α, contradicting our choices), so x has support {α} × (a₀ ∩ b). By ⊆-minimality of a₀, a₀ ⊆ b, so {α} × a₀ ⊴ {α} × b. Uniqueness follows from antisymmetry of ⊴.
- **(b)** The first equivalence is immediate since ∅ is the bottom of (𝒞, ⊴). For the second, if x has support {α} × b (b ≠ ∅), then {α} × b ∈ 𝒞 so supp(x) ⊴ {α} × b by (a); conversely, if supp(x) ⊴ {α} × b then x has support {α} × b by Lemma 3.6(a)–(b). Because n ↦ g_{α,n} is injective, for supp(x) = {α} × a (a ≠ ∅) we have a ⊆ b iff c(x) ⊆ {g_{α,n} : n ∈ b}.
- **(c)** Since fix({(α, n)}) ≤ sym(ġ_{α,n}), g_{α,n} has support {(α, n)}, so supp(g_{α,n}) ⊴ {(α, n)}. The only elements of 𝒞 strictly ⊴-below {(α, n)} are ∅ and supports {β} × b with β < α; all of these are subsets of α × ω. Suppose for contradiction that g_{α,n} = ẋ^G for some ẋ ∈ HS with fix(e) ≤ sym(ẋ) and e ⊆ α × ω. Pick p̄ ∈ G with p̄ ⊩_𝒮 ġ_{α,n} = ẋ. By [H–S, Lemma 18] at α + 1 (since e ∪ {(α, n)} ⊆ (α + 1) × ω), p̄' := p̄↾(α+1) ⌢ ⟨𝟙̇_γ : γ > α⟩ also forces_𝒮 ġ_{α,n} = ẋ. Extending p̄'↾α inside ℙ_α (not necessarily inside G), pick q̄ ≤ p̄' with supp(q̄) ⊆ α + 1 such that q̄↾α decides the finite set dom(q̇(α)) = ď (for α = 0, take q̄ = p̄' and d = dom(q̄(0))). Choose m ∈ ω ∖ (d ∪ {n}) and let τ_f ∈ Π_α have f(α) = (n m). Then τ_f ∈ fix(e) ≤ sym(ẋ) and τ_f(ġ_{α,n}) = ġ_{α,m}, so Fact 3.2 gives τ_f(q̄) ⊩_𝒮 ġ_{α,m} = ẋ. Now q̄ and τ_f(q̄) have the same prefix q̄↾α, are trivial above α, and at stage α, q̄↾α forces that the domains d and (n m)[d] of q̇(α) and (n m)ˇ(q̇(α)) intersect only on d ∖ {n}, where (n m) is the identity (so the two conditions agree there). By height-bounded Fact 5 (Lemma 3.1(c)), choose an 𝒮_α-name ṙ(α) forced everywhere to equal q̇(α) ∪ (n m)ˇ(q̇(α)) whenever dom(q̇(α)) = ď and 𝟙̇_α otherwise (for α = 0, simply take r(0) = q(0) ∪ (n m)·q(0)). Then r̄ := q̄↾α ⌢ ṙ(α) ⌢ ⟨𝟙̇_γ : γ > α⟩ ∈ ℙ extends both q̄ and τ_f(q̄), so r̄ ⊩_𝒮 ġ_{α,n} = ẋ = ġ_{α,m}, contradicting pairwise distinctness of g_{α,n} and g_{α,m}.
- **(d)** Since fix({α} × a) ≤ sym(ẏ) and ẏ^G = x, x has support {α} × a. Note that if a = ∅, then α = 0: if α > 0, then fix({0} × ∅) = fix({α} × ∅) ≤ sym(ẏ) and q̄ ⊩ ẏ = ẏ would violate that α is a minimal index for ẏ below q̄ ([H–S, Def. 22]). Thus {α} × a ∈ 𝒞, so supp(x) ⊴ {α} × a. Conversely, let ẇ ∈ HS witness supp(x) (ẇ^G = x), and pick r̄ ∈ G with r̄ ≤ q̄ and r̄ ⊩_ℙ ẇ = ẏ. If supp(x) = ∅, then fix({0} × ∅) = 𝒢 ≤ sym(ẇ), so [H–S, Def. 22] below q̄ forces α = 0 and a ⊆ ∅, giving {α} × a = ∅ = supp(x). If supp(x) = {β} × b (b ≠ ∅), then [H–S, Def. 22] below q̄ gives β ≥ α (else r̄ ≤ q̄ would contradict minimal index α), and since {β} × b ⊴ {α} × a we must have β = α; then [H–S, Def. 22] below q̄ gives a ⊆ b, hence b = a and supp(x) = {α} × a. ∎

**Lemma 3.8 (invariance).** *proved (in the forcing over V).*
If x, y ∈ 𝒩 are each uniquely definable in 𝒩 from the other using ground parameters and/or 𝒢-invariant set or class parameters, then supp(x) = supp(y).

*Proof.*
By Lemma 3.3, every support of x in 𝒞 is a support of y, and every support of y in 𝒞 is a support of x. Hence supp(y) ⊴ supp(x) and supp(x) ⊴ supp(y) by Lemma 3.7(a), so supp(x) = supp(y). ∎

---

## 4. Conditions, restriction, saturation

To average over stage-α permutations in §6 without disturbing earlier stages, we work on a dense set of *normalized* conditions whose coordinates are explicit canonical names built from ground finite partial functions. Throughout this section, we use the height-repaired footnote-3 equivalence classes of Lemma 3.1(c) for coordinates of conditions in ℙ_δ.

### 4.1 Normalized conditions and their symmetries

**Definition 4.1 (canonical pattern names, normalized conditions, label sets).** Use the global forced-equality classes of Lemma 3.1(c). Write 1_{ℙ_β} for the top of the prefix forcing.
- **Stage-0 patterns.** A *stage-0 pattern* is a condition s ∈ ℚ₀, i.e., a finite partial function s : ω ⇀ (ω ⇀ 2) in V. For uniformity of notation we write ṡ*_0 := s.
- **Stage-β patterns (0 < β < ω₁).** A *stage-β pattern* is a ground finite partial function s : ω ⇀ (ω ⇀ β × ω), meaning dom(s) ⊆ ω is finite and for each n ∈ dom(s), s(n) is a finite partial function ω ⇀ β × ω. Write L(s) := ⋃_{n ∈ dom(s)} ran(s(n)) ⊆ β × ω (a finite set of earlier labels). Viewing each ġ_{γ,m} ((γ, m) ∈ β × ω) as an 𝒮_β-name via padding (Lemma 10(4)), define canonical 𝒮_β-names:
  - for each n ∈ dom(s), ṡ*_β(n) := {(1_{ℙ_β}, op(ǩ, ġ_{s(n)(k)})) : k ∈ dom(s(n))}, where B_β(X) = {(1_{ℙ_β}, ẋ) : ẋ ∈ X} and op(u̇,v̇) = B_β({B_β({u̇}), B_β({u̇,v̇})}) is the canonical Kuratowski pair name;
  - ṡ*_β := {(1_{ℙ_β}, op(ň, ṡ*_β(n))) : n ∈ dom(s)}.
  Since every π̄ ∈ fix(L(s)) ≤ 𝒢_β fixes every ġ_{γ,m} with (γ, m) ∈ L(s) and satisfies π̄(op(u̇, v̇)) = op(π̄(u̇), π̄(v̇)), we have fix(L(s)) ≤ sym_{𝒮_β}(ṡ*_β), so ṡ*_β ∈ HS_{𝒮_β}. Moreover, in every 𝒮_β-generic extension, (ṡ*_β)^{G_β} maps each n ∈ dom(s) to the finite partial function {(k, g_{s(n)(k)}) : k ∈ dom(s(n))} ∈ Coll(ω, A_β), so ⊩_{𝒮_β} ṡ*_β ∈ ℚ̇_β. When s = ∅, the raw name ∅ denotes the empty product condition. Its quotient class is the trivial coordinate at stage β.
- **Uniqueness of the pattern** (*proved (in the forcing over V)*). If s, t are stage-β patterns with ⊩_{𝒮_β} ṡ*_β = ṫ*_β, then s = t literally: evaluating in any full ℙ_β-generic extension gives dom(s) = dom(t), then dom(s(n)) = dom(t(n)) for each n ∈ dom(s), and finally g_{s(n)(k)} = g_{t(n)(k)} for each k ∈ dom(s(n)), which forces s(n)(k) = t(n)(k) by pairwise distinctness of the generics (§3.3). Thus the pattern s is uniquely determined by the footnote-3 equivalence class of ṡ*_β.
- **Normalized conditions.** For 1 ≤ δ ≤ ω₁, a condition p̄ = ⟨ṗ(β) : β < δ⟩ ∈ ℙ_δ is **normalized** if supp(p̄) is finite, ṗ(0) = s₀ ∈ ℚ₀, and for every β ∈ (0, δ), ṗ(β) is the height-repaired footnote-3 equivalence class of ṡ*_β for some stage-β pattern s_β (with s_β = ∅ whenever β ∉ supp(p̄)). When supp(p̄) ⊆ α + 1 (so s_γ = ∅ for all γ > α), we write
  p̄ = p̄_{<α} ⌢ ṡ*_α
  (with padding by 𝟙̇_γ for γ > α understood; when α = 0, p̄_{<0} is empty and p̄ = s₀ padded by 𝟙̇_γ for γ > 0).
- **Label set.** For a normalized p̄ ∈ ℙ_δ with coordinate patterns ⟨s_β : β < δ⟩, define the finite set lab(p̄) ⊆ δ × ω by
  lab(p̄) := {(β, n) : β ∈ supp(p̄), n ∈ dom(s_β)} ∪ ⋃_{β ∈ supp(p̄) ∖ {0}} L(s_β).
  By uniqueness of the patterns s_β above, lab(p̄) depends only on p̄ itself.

**Lemma 4.2 (density of normalized conditions).** *proved (in the forcing over V).*
For every δ with 1 ≤ δ ≤ ω₁, the set of normalized conditions is dense in ℙ_δ.

*Proof.*
By induction on δ (1 ≤ δ ≤ ω₁).
- **Base δ = 1.** Every condition in ℙ₁ = ℚ₀ is a stage-0 pattern, hence normalized.
- **Successor δ = β + 1 (β ≥ 1).** Let p̄ = p̄↾β ⌢ ṗ(β) ∈ ℙ_{β+1}. Because ṗ(β) is an 𝒮_β-name for an element of ℚ̇_β = Fin(ω, Coll(ω, Ȧ_β)), we have ⊩_{ℙ_β} "dom(ṗ(β)) is a finite subset of ω̌, each ṗ(β)(n) is a finite partial function ω̌ ⇀ Ȧ_β", and by [H–S, §5] (via Lemma 17), ⊩_{ℙ_β} Ȧ_β = {ġ_{γ,m} : (γ, m) ∈ β × ω}^•.
  - First, since every finite subset of ω lies in V, extend p̄↾β to r̄₀ ∈ ℙ_β deciding dom(ṗ(β)) = ď for some finite d ⊆ ω.
  - Next, extend r̄₀ finitely many times (once for each n ∈ d) to r̄₁ ∈ ℙ_β deciding dom(ṗ(β)(n)) = ď_n for finite sets d_n ⊆ ω.
  - Next, for each of the finitely many pairs (n, k) with n ∈ d and k ∈ d_n, in any full ℙ_β-generic extension containing the current condition we have ṗ(β)(n)(k) ∈ A_β = {g_{γ,m} : (γ, m) ∈ β × ω}, so we may extend the condition in ℙ_β to force ṗ(β)(n)(k) = ġ_{γ,m} for a specific ground pair s(n)(k) := (γ, m) ∈ β × ω.
  - Doing this for all finitely many (n, k) yields q̄₀ ≤ p̄↾β in ℙ_β and a stage-β pattern s with dom(s) = d, dom(s(n)) = d_n, such that q̄₀ ⊩_{ℙ_β} ṗ(β) = ṡ*_β.
  - By the induction hypothesis for β, pick a normalized q̄₁ ≤ q̄₀ in ℙ_β. Since ṗ(β), ṡ*_β ∈ HS_{𝒮_β} and equality is absolute between ⊩_{ℙ_β} and ⊩_{𝒮_β} (§3.1), we have q̄₁ ⊩_{𝒮_β} ṡ*_β = ṗ(β), hence q̄₁ ⊩_{𝒮_β} ṡ*_β ≤ ṗ(β). Thus q̄ := q̄₁ ⌢ ṡ*_β ∈ ℙ_{β+1} is normalized and satisfies q̄ ≤ p̄.
- **Limit δ.** Given p̄ ∈ ℙ_δ, supp(p̄) is finite (Lemma 10(1)), so supp(p̄) ⊆ β for some β < δ (with β ≥ 1). By the induction hypothesis, take a normalized q̄₀ ≤ p̄↾β in ℙ_β. Padding by 𝟙̇_γ for γ ∈ [β, δ) (Lemma 10(4)) gives a normalized q̄ ∈ ℙ_δ with q̄ ≤ p̄. ∎

**Lemma 4.3 (action of check permutations on normalized conditions).** *proved (in the forcing over V).*
- **(a)** If p̄ ∈ ℙ_δ (1 ≤ δ ≤ ω₁) is normalized and τ_f ∈ 𝒢'_δ ∩ fix(lab(p̄)), then τ_f(p̄) = p̄ literally.
- **(b)** If p̄ = p̄_{<α} ⌢ ṡ*_α ∈ ℙ (padded by 𝟙̇ above α) is normalized and τ_f ∈ Π_α has f(α) = π ∈ Sym_fin(ω), then
  τ_f(p̄_{<α} ⌢ ṡ*_α) = p̄_{<α} ⌢ (π · s)*_α  (padded by 𝟙̇ above α)
  literally, where π · s is the stage-α pattern with dom(π · s) = π[dom(s)] and (π · s)(π(n)) = s(n) for all n ∈ dom(s).

*Proof.*
Recall that by [H–S, Def. 7(2) and Def. 9], the β-th coordinate of τ_f(p̄) is the height-repaired footnote-3 equivalence class of f(β)ˇ((τ_f↾β)(ṗ(β))). Global forced equality gives literal equality of these coordinates, even when the raw representatives differ.
- **(a)** Let ⟨s_β : β < δ⟩ be the patterns of p̄. We check each coordinate β < δ:
  - For β = 0: {0} × dom(s₀) ⊆ lab(p̄), so f(0) fixes dom(s₀) pointwise, hence f(0) · s₀ = s₀ literally.
  - For β ∈ (0, δ) ∖ supp(p̄): ṗ(β) is the equivalence class of 𝟙̇_β, and ⊩_{𝒮_β} f(β)ˇ((τ_f↾β)(𝟙̇_β)) = 𝟙̇_β, so the coordinate is unchanged.
  - For β ∈ supp(p̄) ∖ {0}: ṗ(β) is the equivalence class of ṡ*_β. Every (γ, m) ∈ L(s_β) belongs to lab(p̄), so f(γ)(m) = m, hence (τ_f↾β)(ġ_{γ,m}) = ġ_{γ, f(γ)(m)} = ġ_{γ,m}. Consequently (τ_f↾β)(ṡ*_β) = ṡ*_β literally, and by Lemma 3.1(c) the equivalence class of ṡ*_β is fixed by τ_f↾β. Next, {β} × dom(s_β) ⊆ lab(p̄), so f(β) fixes dom(s_β) pointwise, giving ⊩_{𝒮_β} f(β)ˇ(ṡ*_β) = ṡ*_β. Thus the footnote-3 equivalence class at coordinate β is unchanged.
  Hence τ_f(p̄) = p̄ literally.
- **(b)** Since τ_f ∈ Π_α, f(β) = id for all β ≠ α.
  - For β < α: τ_f↾α = id, so (τ_f(p̄))↾α = p̄_{<α} literally (vacuously when α = 0).
  - At stage α: when α = 0, (τ_f(p̄))(0) = π · s₀ literally. When α > 0, τ_f↾α = id fixes ṡ*_α, and in ℚ̇_α the permutation π̌ moves each row n ∈ dom(s) to π(n) with the same entry ṡ*_α(n) (Def. 14: (π · q)(π(n)) = q(n)), so ⊩_{𝒮_α} π̌(ṡ*_α) = (π · s)*_α; hence the footnote-3 equivalence class at coordinate α is that of (π · s)*_α.
  - For γ > α: ṗ(γ) is the equivalence class of 𝟙̇_γ and f(γ) = id, so the coordinate remains the equivalence class of 𝟙̇_γ.
  Therefore τ_f(p̄) = p̄_{<α} ⌢ (π · s)*_α (padded by 𝟙̇ above α) literally. ∎

---

### 4.2 Row membership, restriction, and fresh rows

For each α < ω₁, set G_α := {r̄↾α : r̄ ∈ G} (with G₀ = {∅}) and H_α := {ṙ(α)^{G_α} : r̄ ∈ G} (for α = 0, H₀ = {r̄(0) : r̄ ∈ G}).

**Lemma 4.4 (row membership and restriction notation).** *proved (in the forcing over V).*
- **(a)** For every α < ω₁, G_α is full ℙ_α-generic over V (for α ≥ 1), H_α is full ℚ̇_α^{G_α}-generic over V[G_α], and for each n < ω the generic filter g_{α,n} equals {t(n) : t ∈ H_α, n ∈ dom(t)}.
- **(b)** Let p̄ = p̄_{<α} ⌢ ṡ*_α ∈ ℙ (padded by 𝟙̇ above α) be normalized. Then
  p̄ ∈ G  iff  p̄_{<α} ∈ G_α  and  ∀n ∈ dom(s), (ṡ*_α(n))^{G_α} ∈ g_{α,n}
  (equivalently, p̄_{<α} ∈ G_α and ∀n ∈ dom(s), (ṡ*_α(n))^{G_α} ⊆ ⋃ g_{α,n}; for α = 0, drop the vacuous clause p̄_{<0} ∈ G₀, and (ṡ*_0(n))^{G_0} = s(n)).
- **(c)** For any normalized p̄ ∈ ℙ with stage-α pattern s_α and any finite E ⊆ ω, define the **stage-α restriction**
  p̄↾(α, E) := p̄↾α ⌢ (s_α↾E)*_α  (padded by 𝟙̇ above α).
  Then p̄↾(α, E) is normalized and p̄ ≤ p̄↾(α, E); in particular, p̄ ∈ G implies p̄↾(α, E) ∈ G.

*Proof.*
- **(a)** Let ℙ' = ℙ'_{ω₁} be the usual finite-support iteration of ⟨ℚ̇_β : β < ω₁⟩, and let G' be the upward closure of G in ℙ'. Use [H–S, Lemma 10(10)] with the compatible quotient presentation in which the dense embedding respects truncation and padding. Evaluate each coordinate using any representative, translated as a forcing name along the earlier dense embeddings. It has the same value in the two corresponding prefix generics. Since ℙ is dense in ℙ' ([H–S, Lemma 10(10)]) and G is full ℙ-generic over V, G' is full ℙ'-generic over V with G = G' ∩ ℙ. By standard finite-support iteration factorization for ℙ', G'_α := {r̄↾α : r̄ ∈ G'} is full ℙ'_α-generic over V and H'_α := {ṙ(α)^{G'_α} : r̄ ∈ G'} is full ℚ̇_α^{G'_α}-generic over V[G'_α].
  - Check G_α = G'_α ∩ ℙ_α (for α ≥ 1): clearly G_α ⊆ G'_α ∩ ℙ_α; conversely, if ū ∈ G'_α ∩ ℙ_α, then ū ⌢ ⟨𝟙̇_γ : γ ≥ α⟩ ∈ ℙ (Lemma 10(4)) lies above some r̄ ∈ G' with r̄↾α = ū, so ū ⌢ ⟨𝟙̇_γ⟩ ∈ G' ∩ ℙ = G, hence ū ∈ G_α. Since ℙ_α is dense in ℙ'_α (Lemma 10(10)), G_α is full ℙ_α-generic over V and V[G_α] = V[G'_α].
  - Check H_α = H'_α: clearly H_α ⊆ H'_α. Conversely, let t ∈ H'_α ⊆ ℚ̇_α^{G_α}. Since A_α = {g_{γ,m} : (γ, m) ∈ α × ω} (for α > 0; and ℚ₀ ⊆ V for α = 0), every element of ℚ̇_α^{G_α} equals (ṡ*_α)^{G_α} for some stage-α pattern s. Pick r̄ ∈ G' with ṙ(α)^{G_α} = t. Because ℙ is dense in ℙ', pick w̄ ∈ G with w̄ ≤ r̄ in ℙ'; then ẇ(α)^{G_α} ≤ t = (ṡ*_α)^{G_α}, so some ū ∈ G_α forces ẇ(α) ≤ ṡ*_α. Pick w̄₁ ∈ G with w̄₁↾α = ū, and take a common extension w̄₂ ∈ G of w̄ and w̄₁. Then w̄₂ ≤ ū ⌢ ṡ*_α ⌢ ⟨𝟙̇_γ : γ > α⟩ ∈ ℙ, so ū ⌢ ṡ*_α ⌢ ⟨𝟙̇_γ⟩ ∈ G, giving t = (ṡ*_α)^{G_α} ∈ H_α. Thus H_α = H'_α is full ℚ̇_α^{G_α}-generic over V[G_α].
  - The row projection is a filter. Directedness follows from directedness of H_α. For upward closure, weaken the entry at n in a member of H_α and retain the other rows. The weakened product condition still belongs to H_α and realizes the weaker row.
  - For α > 0, if t = ṙ(α)^{G_α} with r̄ ∈ G and n ∈ dom(t), choose an HS representative ṙ₀ ∈ HS^ht_{𝒮_α, γ_α} for the totalized row name (equal to ṙ(α)(ň) when ň ∈ dom(ṙ(α)) and to ∅ otherwise). By the truth lemma, pick ū ∈ G_α below r̄↾α forcing ň ∈ dom(ṙ(α)) (hence forcing ṙ₀ = ṙ(α)(ň)). Take a common extension w̄ ∈ G of r̄ and a condition in G with prefix ū. Then w̄↾(α+1) ≤ ū ⌢ ṙ(α) (since w̄↾α ≤ ū and w̄ ≤ r̄ gives w̄↾α ⊩_{𝒮_α} ẇ(α) ≤ ṙ(α)), so p̄ := ū ⌢ ṙ(α) ∈ G_{α+1} by upward closure; its padding lies in G, and the pair (p̄, ṙ₀), padded as in §3.3, witnesses t(n) ∈ ġ_{α,n}^G. Conversely, any pair contributing a value to ġ_{α,n}^G gives by the two forced assertions a condition t ∈ H_α with n ∈ dom(t) and that value equal to t(n). At stage 0 the displayed check-name formula gives both inclusions directly.
- **(b)** First note that for any finite partial function f ∈ ℝ̇_α^{G_α} (either ℂ or Coll(ω, A_α)), f ∈ g_{α,n} iff f ⊆ ⋃ g_{α,n}: the forward direction is immediate, and conversely if f ⊆ ⋃ g_{α,n} then for each pair (k, y) ∈ f we pick u_{k,y} ∈ g_{α,n} containing (k, y); since f is finite and g_{α,n} is a filter, a common extension u ∈ g_{α,n} of these u_{k,y} satisfies u ⊇ f (i.e. u ≤ f), so f ∈ g_{α,n}.
  - *(⇒)* If p̄ ∈ G, then p̄_{<α} = p̄↾α ∈ G_α and t := (ṡ*_α)^{G_α} ∈ H_α, so for every n ∈ dom(s), (ṡ*_α(n))^{G_α} = t(n) ∈ g_{α,n} by (a).
  - *(⇐)* Assume p̄_{<α} ∈ G_α and (ṡ*_α(n))^{G_α} ∈ g_{α,n} for every n ∈ dom(s). By (a), for each n ∈ dom(s) there is t_n ∈ H_α with n ∈ dom(t_n) and t_n(n) = (ṡ*_α(n))^{G_α}. Since dom(s) is finite and H_α is a filter on ℚ̇_α^{G_α}, take a common extension t ∈ H_α of all t_n (if dom(s) = ∅, pick any t ∈ H_α). Then t ≤ (ṡ*_α)^{G_α} in ℚ̇_α^{G_α}, so (ṡ*_α)^{G_α} ∈ H_α. By definition of H_α, there is r̄ ∈ G with ṙ(α)^{G_α} = (ṡ*_α)^{G_α}. Since G_α is full ℙ_α-generic over V, pick ū ∈ G_α extending r̄↾α and p̄_{<α} (for α > 0; vacuous for α = 0) such that ū ⊩_{ℙ_α} ṙ(α) = ṡ*_α. Pick w̄₁ ∈ G with w̄₁↾α = ū, and let w̄ ∈ G be a common extension of w̄₁ and r̄. Then w̄↾α ≤ ū ≤ p̄_{<α}, w̄↾α forces ẇ(α) ≤ ṙ(α) = ṡ*_α, and p̄ is trivial above α; hence w̄ ≤ p̄, so p̄ ∈ G.
- **(c)** Immediate from the definitions: p̄↾(α, E) has the same coordinates below α, restricts the stage-α pattern s_α to E (so dom(s_α↾E) = dom(s_α) ∩ E ⊆ dom(s_α) and ⊩_{𝒮_α} (s_α)*_α ≤ (s_α↾E)*_α), and has 𝟙̇_γ above α. ∎

**Lemma 4.5 (Restriction R_α).** *proved (in the forcing over V).*
Let α < ω₁, let E ⊆ ω be finite, and let ẋ₀, …, ẋ_{k−1} ∈ HS satisfy fix(e_i) ≤ sym(ẋ_i) with e_i ⊆ (α + 1) × ω and (e_i)_α ⊆ E for each i < k. Let Ṗ₁, …, Ṗ_m be 𝒢-invariant class 𝒮-names (possibly none), and let φ(v₀, …, v_{k−1}, X₁, …, X_m) be a formula. If p̄ ∈ ℙ is normalized and p̄ ⊩_𝒮 φ(ẋ⃗, Ṗ⃗), then
p̄↾(α, E) ⊩_𝒮 φ(ẋ⃗, Ṗ⃗).

*Proof.*
Let s := s_α be the stage-α pattern of p̄ (with s = ∅ if α ∉ supp(p̄)). Since e_i ⊆ (α + 1) × ω for every i < k, Fact 3.2's class-parameter extension of [H–S, Lemma 18] applied at α + 1 shows that
p̄₁ := p̄↾α ⌢ ṡ*_α  (padded by 𝟙̇ above α)
also satisfies p̄₁ ⊩_𝒮 φ(ẋ⃗, Ṗ⃗).

Suppose for contradiction that p̄↾(α, E) ⊮_𝒮 φ(ẋ⃗, Ṗ⃗). Then there is r̄ ≤ p̄↾(α, E) such that r̄ ⊩_𝒮 ¬φ(ẋ⃗, Ṗ⃗). By Lemma 4.2, pick a normalized r̄₀ ≤ r̄ in ℙ. Then r̄₀ ⊩_𝒮 ¬φ(ẋ⃗, Ṗ⃗), and applying [H–S, Lemma 18] (with Fact 3.2) at α + 1 gives that
r̄' := r̄₀↾α ⌢ ṫ*_α  (padded by 𝟙̇ above α)
satisfies r̄' ⊩_𝒮 ¬φ(ẋ⃗, Ṗ⃗), where t is the stage-α pattern of r̄₀. Moreover, r̄' ≤ p̄↾(α, E) because p̄↾(α, E) is trivial above α and r̄'↾(α + 1) = r̄₀↾(α + 1) ≤ (p̄↾(α, E))↾(α + 1).

Choose a finitary permutation π ∈ Sym_fin(ω) (in V) such that π↾E = id and π[dom(t) ∖ E] ∩ (dom(s) ∪ dom(t)) = ∅ (for example, swap each n ∈ dom(t) ∖ E with a distinct fresh integer outside E ∪ dom(s) ∪ dom(t)). Let τ_f ∈ Π_{α,E} be the stage-α-only check permutation with f(α) = π. Because e_i ⊆ (α + 1) × ω and (e_i)_α ⊆ E, we have τ_f ∈ fix(e_i) ≤ sym(ẋ_i) for all i < k, and τ_f ∈ 𝒢 = sym(Ṗ_j) for all j. Hence Fact 3.2 yields
τ_f(r̄') ⊩_𝒮 ¬φ(ẋ⃗, Ṗ⃗).
By Lemma 4.3(b), τ_f(r̄') = r̄'_{<α} ⌢ (π · t)*_α (padded by 𝟙̇ above α).

We now construct a common extension of p̄₁ and τ_f(r̄') in ℙ. Since r̄' ≤ p̄↾(α, E), we have r̄'_{<α} ≤ p̄_{<α} and r̄'_{<α} ⊩_{𝒮_α} ṫ*_α ≤ (s↾E)*_α (for α = 0, simply t ≤ s↾E in ℚ₀). Evaluating in any generic containing r̄'_{<α} gives dom(s) ∩ E = dom(s↾E) ⊆ dom(t), and for every n ∈ dom(s) ∩ E, r̄'_{<α} ⊩_{𝒮_α} ṫ*_α(n) ≤ ṡ*_α(n). Because π fixes E and sends dom(t) ∖ E off dom(s), the intersection dom(π · t) ∩ dom(s) equals dom(s) ∩ E. Define the stage-α pattern w with dom(w) = dom(π · t) ∪ dom(s) by
- w(n) = (π · t)(n) for n ∈ dom(π · t) (so w(n) = t(n) for n ∈ dom(s) ∩ E), and
- w(n) = s(n) for n ∈ dom(s) ∖ E.

Set w̄ := r̄'_{<α} ⌢ ẇ*_α (padded by 𝟙̇ above α). Then:
- w̄ ≤ τ_f(r̄'), since w extends π · t with identical entries on dom(π · t);
- w̄ ≤ p̄₁, since r̄'_{<α} ≤ p̄_{<α}, for n ∈ dom(s) ∩ E we have r̄'_{<α} ⊩_{𝒮_α} ẇ*_α(n) = ṫ*_α(n) ≤ ṡ*_α(n), and for n ∈ dom(s) ∖ E we have w(n) = s(n).

Thus w̄ forces both φ(ẋ⃗, Ṗ⃗) and ¬φ(ẋ⃗, Ṗ⃗), a contradiction. ∎

**Lemma 4.6 (fresh rows).** *proved (in the forcing over V).*
Let α < ω₁, let p₁, …, p_k ∈ ℝ̇_α^{G_α} be finitely many conditions in the stage-α factor poset evaluated in V[G_α] (in particular, any evaluated canonical row patterns (ṫ*_α(i))^{G_α}; for α = 0, p_i ∈ ℂ; for α > 0, p_i ∈ Coll(ω, A_α)), and let X ⊆ ω be finite. Then there exist pairwise distinct n₁, …, n_k ∈ ω ∖ X such that for every i = 1, …, k, p_i ∈ g_{α, n_i} (equivalently, ⋃ g_{α, n_i} extends p_i).

*Proof.*
Work in V[G_α]. Consider the set
D := {r ∈ ℚ̇_α^{G_α} : ∃ pairwise distinct n₁, …, n_k ∈ dom(r) ∖ X such that ∀i (r(n_i) ≤ p_i)}.
D is dense in ℚ̇_α^{G_α}: given any q ∈ ℚ̇_α^{G_α}, its domain dom(q) is finite, so pick pairwise distinct n₁, …, n_k ∈ ω ∖ (X ∪ dom(q)) and set r := q ∪ {(n_i, p_i) : 1 ≤ i ≤ k} ∈ ℚ̇_α^{G_α}; then r ≤ q and r ∈ D. By Lemma 4.4(a), H_α is full ℚ̇_α^{G_α}-generic over V[G_α], so there is r ∈ H_α ∩ D, yielding pairwise distinct n₁, …, n_k ∈ ω ∖ X with r(n_i) ≤ p_i. By Lemma 4.4(a), r(n_i) ∈ g_{α, n_i}, and since g_{α, n_i} is a filter on ℝ̇_α^{G_α}, p_i ∈ g_{α, n_i} (equivalently p_i ⊆ ⋃ g_{α, n_i} as in Lemma 4.4(b)). ∎

---

### 4.3 Full-group saturation

To construct symmetric names from orbits under check permutations 𝒢', we do not need to prove that the reduced system 𝒮' = (ℙ, 𝒢', ℱ') gives the same symmetric extension; the following saturation lemma directly upgrades any 𝒢' ∩ fix(e)-invariant raw name into a full HS-name with the exact same evaluation.

**Lemma 4.7 (saturation).** *proved (in the forcing over V).*
Let e ⊆ ω₁ × ω be finite, and let K̇₀ be a ℙ-name (not assumed to be in HS) such that:
1. for every (p̄, u̇) ∈ K̇₀, u̇ ∈ HS; and
2. τ(K̇₀) = K̇₀ literally for every τ ∈ 𝒢' ∩ fix(e).

Set K̇ := ⋃_{π̄ ∈ fix(e)} π̄(K̇₀). Then K̇ ∈ HS, fix(e) ≤ sym(K̇), and ⊩_ℙ K̇ = K̇₀ (in particular, K̇^G = K̇₀^G).

*Proof.*
Because ℙ is a set in V (via height-repaired footnote 3, Lemma 3.1(c)), the group 𝒢 ≤ Aut(ℙ) is a set in V, so fix(e) is a set and K̇ = ⋃_{π̄ ∈ fix(e)} π̄(K̇₀) is a well-defined ℙ-name in V.
- *Hereditary symmetry:* Every element of K̇ has the form (π̄(p̄), π̄(u̇)) for some π̄ ∈ fix(e) ≤ 𝒢 and (p̄, u̇) ∈ K̇₀. By (1) and Lemma 3.1(b), π̄(u̇) ∈ HS. For every σ̄ ∈ fix(e), since fix(e) is a subgroup of 𝒢,
  σ̄(K̇) = ⋃_{π̄ ∈ fix(e)} (σ̄ ∘ π̄)(K̇₀) = ⋃_{π̄' ∈ fix(e)} π̄'(K̇₀) = K̇.
  Thus fix(e) ≤ sym(K̇) ∈ ℱ, and hence K̇ ∈ HS.
- *Forced equality ⊩_ℙ K̇ = K̇₀:* Let H be an arbitrary full ℙ-generic filter over V.
  - Since id ∈ fix(e), K̇₀ = id(K̇₀) ⊆ K̇, so K̇₀^H ⊆ K̇^H.
  - Conversely, let x ∈ K̇^H. Then x ∈ (π̄(K̇₀))^H for some π̄ ∈ fix(e). By [H–S, Lemma 17] (which applies to *arbitrary* ℙ-names, including K̇₀), the set
    D := {q̄ ∈ ℙ : ∃τ_f ∈ 𝒢' ∩ fix(e) (q̄ ⊩_ℙ π̄(K̇₀) = τ_f(K̇₀))}
    is dense in ℙ. Since H is full ℙ-generic over V, pick q̄ ∈ H ∩ D and the corresponding τ_f ∈ 𝒢' ∩ fix(e). Using (2), we obtain
    (π̄(K̇₀))^H = (τ_f(K̇₀))^H = K̇₀^H,
    so x ∈ K̇₀^H.
  Therefore K̇^H = K̇₀^H for every full ℙ-generic H over V, i.e., ⊩_ℙ K̇ = K̇₀. ∎

---

## 5. The injection F, internal levels, and well-orders

**Lemma 5.1 (the second coordinate of F).** *proved (in the forcing over V)*. Write F(x) = (ξ_x, t_x) for the injection of Holy–Schilhan, Proposition 25. Then t_x is the <-increasing enumeration of c(x). In particular t_x is empty exactly when supp(x) is empty.

*Proof.* Use the following facts about this construction.

- *standard fact, check*. Use the invariant linear order < of A constructed in §3.1 from the strata. Proposition 25 gives an invariant class name for an injection into Ord × A^{<ω}. In its full-forcing construction of Ḟ, let Ġ be the full generic-filter name and let Γ be the set of values of πĠ for π ∈ 𝒢, evaluated at G. The ordinal ξ_x indexes the ◁-least tuple (p̄, ż, α, a, h) satisfying the following conditions. The name ż has minimal support {α}×a below p̄ in the sense of Definition 22. The finite tuple h enumerates a, and p̄ forces that ṫ = ⟨ġ_{α,h(i)} : i < |a|⟩ enumerates its range in the order <. Some generic filter J ∈ Γ contains p̄ and gives ż^J = x. The second coordinate is ṫ^J. Claim 26 says that for any two filters in Γ containing p̄, their values of ż agree exactly when their values of ṫ agree. [H–S, Proposition 25 and Claim 26](https://arxiv.org/html/2504.02744#S6)
- *standard fact, check*. The two minimality clauses of Definition 22 apply to a name fixed by fix({α}×a). First, p̄ forces inequality with every HS name supported on a single earlier stage. Second, if q̄ ≤ p̄ forces equality with an HS name supported on {α}×b, then a ⊆ b. Corollary 23 supplies such minimal names locally on a dense set. For the reduced permutations, τ_f fix(e) τ_f⁻¹ = fix(f·e), where f·(β,n) = (β,f(β)(n)). By Lemma 17, for a full automorphism and any name, densely many conditions force that its action on that name agrees with the action of some τ_f. In particular this applies to Ġ. [H–S, Definition 22, Corollary 23 and Lemma 17 with its preceding conjugation identity](https://arxiv.org/html/2504.02744#S5)

Take a witness J for the tuple defining F(x). Apply Lemma 17 to Ġ and the full automorphism giving J. Since the conditions witnessing agreement are dense, some τ_f satisfies J = (τ_f Ġ)^G = τ_f⁻¹[G]. In fact for every name ẇ one has ẇ^J = (τ_f ẇ)^G. By induction on name height, each pair (q̄, u̇) of ẇ contributes u̇^J on the left just when τ_f q̄ ∈ G and then contributes (τ_f u̇)^G on the right.

Put p̄′ = τ_f p̄, ż′ = τ_f ż and a′ = f(α)[a]. Then p̄′ ∈ G and (ż′)^G = x. The conjugation identity gives fix({α}×a′) ≤ sym(ż′). A condition below p̄′ forcing equality of ż′ with an earlier-supported name would transport by τ_f⁻¹ to a condition below p̄ forcing equality with a name supported at the same earlier stage. This would contradict the first clause of Definition 22. If a condition below p̄′ forces equality with a name supported on {α}×b, its inverse image forces the corresponding equality for ż with a name supported on {α}×f(α)⁻¹[b]. The second clause gives a ⊆ f(α)⁻¹[b], hence a′ ⊆ b. Thus {α}×a′ is a minimal support for ż′ below p̄′.

Now compare with any support of the value x. If it is nonempty, Lemma 3.4 gives a witness of support {β}×b at the largest stage of that support. If it is empty, use β = 0 and b = ∅. The witnessing name is forced equal to ż′ by a condition in G by the forcing truth lemma. Take a common strengthening in G with p̄′. The first clause rules out β < α, and the second gives a′ ⊆ b if β = α. Since {α}×a′ itself supports x, this identifies supp(x) by Lemma 3.7.

By symmetry, p̄′ forces τ_f ṫ to enumerate the transported tuple of generics in the order τ_f(<̇) = <̇. Its value in G is ṫ^J = t_x. Distinct labels yield distinct generics (§3.3), so the entries of t_x are pairwise distinct and its range is exactly {g_{α,n} : n ∈ a′} = c(x). If a = ∅, the stabilizer is all of 𝒢 and represents the same support at stage 0, so minimality forces α = 0. In this case every filter in Γ gives the same value of ż, and the tuple stays empty. Conversely an empty support of x forces α = 0 and a′ = ∅ by the comparison with β = 0, b = ∅. ∎

Fix a σ-complete real or complex inner-product space H ∈ 𝒩 with minimal support supp(H) = {α₀}×e₀. If supp(H) = ∅, take α₀ = 0 and e₀ = ∅. For α < ω₁ and finite a ⊆ ω, define the name-based levels as follows.

- S_{α,a} = {h ∈ H : h has support {α}×a} for a ≠ ∅.
- S_{<α} = {h ∈ H : supp(h) = ∅ or stage(h) < α} for α > 0.
- S_{0,∅} = {h ∈ H : supp(h) = ∅}, and S_{α,∅} = S_{<α} for α > 0.
- S_{≤α} = ⋃_{a ∈ [ω]^{<ω}} S_{α,a}.

Write L_{α,a} = cl S_{α,a}, L_{<α} = cl S_{<α}, and L_{≤α} = cl S_{≤α}. Write P_{…} for the corresponding orthogonal projections when these closures are subspaces, as supplied by (H2). The admissible pairs are
J(H) = {(α₀,a) : e₀ ⊆ a ⊆ ω, a finite} ∪ {(α,a) : α₀ < α < ω₁, a ⊆ ω finite}.

**Lemma 5.2 (the restriction of F).** *proved (in the forcing over V)*. Let Ḣ be an HS name for the structure H with fix({α₀}×e₀) ≤ sym(Ḣ). Then f_H = F↾H is in 𝒩 and has a name fixed by sym(Ḣ). As usual F↾H denotes restriction to the carrier of H.

*Proof.* *standard fact, check*. H–S Fact 5 gives a name for a uniquely defined set below a condition with stabilizer containing the common stabilizer of the input names. Proposition 6 gives the symmetric forcing theorem for formulas with class names, and class Collection in the symmetric extension. Use the height-bounded versions from Lemma 3.1. The symmetry lemma is Fact 3.2. [H–S, Fact 5 and Proposition 6](https://arxiv.org/html/2504.02744#S3)

Let U̇ be an HS name for the carrier, with sym(Ḣ) ≤ sym(U̇), obtained by applying height-bounded Fact 5 to taking the carrier from the structure. For this application the operation can be totalized by taking ∅ for a malformed structure. Let β = ht(U̇), so every member of U̇^G has a name from HS^ht_β occurring as a child of U̇. In V, for each (p̄, ẋ) in the set ℙ × HS^ht_β for which there exist q̄ ≤ p̄ and ẏ ∈ HS with
q̄ ⊩_𝒮 (ẋ ∈ U̇ ∧ (ẋ, ẏ) ∈ Ḟ),
take the least possible ht(ẏ). By Replacement in V take an ordinal γ strictly above all these least heights.

Form the set name of all pairs (q̄, (ẋ, ẏ)^•) satisfying that conjunction under q̄, with ẋ ∈ HS^ht_β and ẏ ∈ HS^ht_γ. The superscript • denotes the canonical ordered-pair name. Its children are HS. Both height classes are invariant by Lemma 3.1. Since Ḟ is invariant, symmetry of forcing makes the set name fixed by sym(U̇), hence by sym(Ḣ). Every evaluated pair is in F↾H by soundness. For the reverse inclusion fix x ∈ H and take a child ẋ of U̇ evaluating to x. Choose p̄ ∈ G forcing ẋ ∈ U̇ and that Ḟ has an image at ẋ. Below p̄, conditions forcing a particular witness image via a name of height < γ are dense. Indeed below any r̄ ≤ p̄ there is some condition with a witness by the symmetric forcing theorem, and the minimum used for (r̄, ẋ) gives such a condition and a witness below the height bound. Thus G contains a condition contributing (x, F(x)). The name evaluates to f_H. ∎

**Definition 5.3 (internal levels).** *proved (ZF) for existence of the sets.* Use ⟨A_α⟩ from §3, let C_α = A_{α+1} ∖ A_α, and use the graph f_H of Lemma 5.2. In 𝒩 put

- S_{α,c} = {h ∈ H : ran t_h ⊆ A_α ∪ c} for finite nonempty c ⊆ C_α;
- S_{<α} = {h ∈ H : ran t_h ⊆ A_α} for α > 0;
- S_{0,∅} = {h ∈ H : t_h = ⟨⟩};
- S_{α,∅} = S_{<α} for α > 0.

Here t_h is the second coordinate of f_H(h). Separation gives each set. Let L denote the corresponding closure in H.

**Lemma 5.4 (agreement and support bounds).** *proved (in the forcing over V)*. For finite a ⊆ ω and c = {g_{α,n} : n ∈ a}, the internal level S_{α,c} equals the name-based level S_{α,a}. Both S_{α,c} and L_{α,c} have support {α₀}×e₀ ∪ {α}×a. The before-stage sets S_{<α}, L_{<α} for α > 0 have support {α₀}×e₀. The whole family ⟨S_{α,c}⟩ on the internal finite-set indices is in 𝒩 with support {α₀}×e₀.

*Proof.* By Lemma 5.1 the tuple range is either empty or a nonempty subset of exactly one stage. For c ≠ ∅ the internal predicate therefore says that supp(h) is empty, or stage(h) < α, or stage(h) = α and c(h) ⊆ c. This is exactly the criterion in Lemma 3.7 for support {α}×a. For α > 0 membership of every tuple entry in A_α means that the support is empty or earlier. At stage 0 the empty tuple characterizes empty support. This proves agreement, including the empty-set conventions.

The finite set c has a name fixed by fix({α}×a), using the individual generic names. Each ordinal α is a ground parameter. The strata sequence has an invariant name. Use the formulas of Definition 5.3, the name of Lemma 5.2, and Lemma 3.3 to obtain the union of the support bounds for H and c. Taking closure is uniquely definable from H and the level, so it has the same bound. For the before-stage formulas there is no c parameter. Finally the family on all pairs (α,c) with α < ω₁ and c a finite subset of C_α is constructed by Separation and Replacement from H, f_H and the strata sequence, without choosing any c. It is uniquely defined by these parameters and hence has support {α₀}×e₀ by Lemma 3.3. The same argument gives the family of closures. ∎

**Lemma 5.5 (linearity and preservation of a level).** *proved (in the forcing over V)*. Each S_{α,a} for (α,a) ∈ J(H), each S_{<α} for α > α₀, and each S_{≤α} for α ≥ α₀ is a ℚ(i)-linear subspace for complex H and a ℚ-linear subspace for real H. Moreover, S_{≤α} = ⋃_{(α,a)∈J(H)} S_{α,a} for every α ≥ α₀. Their closures are closed subspaces over the scalar field of H. If (α,E′), (α,D) ∈ J(H), D ⊆ E′, and E′ ≠ ∅ or α = α₀, then P_{α,D}[S_{α,E′}] ⊆ S_{α,E′}.

*Proof.* Put 𝕂₀ = ℚ(i) in the complex case and 𝕂₀ = ℚ in the real case. Each member of 𝕂₀ has an empty-supported name, using the canonical rationals and the distinguished imaginary unit in the usual complex field. Zero is uniquely definable from H and has support {α₀}×e₀. For nonempty a in an admissible pair, addition and multiplication by any given scalar in 𝕂₀ have support bounded by {α₀}×e₀ ∪ {α}×a by Lemma 3.3. At α₀ this union equals {α₀}×a. At a later stage it collapses to {α}×a by Lemma 3.4. The same inclusion or collapse puts zero into the level. At the initial empty pair (0,∅), H and all the vector and scalar parameters have empty support, so zero and the results of the operations have empty support. For S_{<α} with α > α₀, all the supports used in the operations, including H's, lie below α. Their finite union is empty or collapses to a stage below α by Lemma 3.4. This also puts zero into S_{<α}. These are the required subspace properties.

For α ≥ α₀ the admissible a at α are directed by finite union, and their levels are nested under inclusion of indices. For the inclusion from an empty index at a positive stage into a nonempty one, use Lemma 3.6. Every index at the initial stage is contained in an admissible nonempty one, by adjoining e₀ and, if needed, one row. The level for an empty index is also included by Lemma 3.6, including at stage 0. Hence the admissible union equals S_{≤α}, which is a subspace over 𝕂₀. All of these unions can equally be taken over the internal finite sets of generics. The closure of a 𝕂₀-subspace is closed under addition by continuity. To see closure under a scalar z of the full field, approximate z by q ∈ 𝕂₀ and x in the closure by s in the subspace. The estimate ‖zx − qs‖ ≤ |z − q|‖x‖ + |q|‖x − s‖ gives an approximation to any prescribed positive error by first choosing q, then s. This proves the claim about closures.

For preservation, P_{α,D}v is uniquely definable from v, H and L_{α,D}, using (H2). By Lemmas 3.3 and 5.4 it has support {α₀}×e₀ ∪ {α}×E′, since D ⊆ E′. If α > α₀ this collapses to {α}×E′ because E′ is nonempty. If α = α₀, the union already equals {α₀}×E′, and at the initial empty pair it is empty. This puts P_{α,D}v in S_{α,E′}. ∎

**Remark on the range of Lemma 5.5.** *proved (in the forcing over V)*. The before-stage and after-stage subspace assertions need the indicated restrictions. For example let H be the zero space with carrier the singleton {g_{1,0}}, obtained by transporting the usual one-point space. H and g_{1,0} are interdefinable, so by Lemmas 3.8 and 3.7(c) the support of H is {1}×{0}. Its only vector has this same support. Both S_{<1} and S_{≤0} are empty, so they do not contain the zero of H. The projections in the sequel are taken only where Lemma 5.5 gives subspaces.

**Lemma 5.6 (uniform well-orders).** *proved (in the forcing over V)*. Let c₀ = c(H). For each internal admissible (α,c) with c ≠ ∅ or (α,c) = (0,∅), there is a uniform well-order W_{α,c} of S_{α,c}. The family of well-orders is a set in 𝒩.

*Proof.* Internally, admissibility means α = α₀ and c₀ ⊆ c, or α > α₀, in both cases with c a finite subset of C_α. At positive α and nonempty c take g_* = min_< c. By the stage-generic property of §3, ⋃g_* is a surjection from ω onto A_α. This is an internal assertion, since its graph, domain and target are sets in 𝒩 and the assertion is absolute for those sets. Order A_α by the least preimages under ⋃g_*. Follow this well-order by the finite <-order of c. At stage 0 take just the <-order of c since A_0 = ∅. In either case this well-orders A_α ∪ c. Order finite tuples from it by length, then lexicographically among tuples of the same length. This is a well-order: in a nonempty set of tuples, first minimize length, then successively minimize each coordinate among the tuples with the previously chosen coordinates. At (0,∅) the only tuple is empty.

Pull back the order on codes (ξ_h,t_h) given by comparing ordinal coordinates first and tuple coordinates second. Every nonempty subset of the level has a least ordinal coordinate, then a least tuple among vectors of that ordinal coordinate, and that code represents one vector by injectivity. These orders are defined using only H, f_H, ⟨A_α⟩, <, α₀ and c₀. All are sets in 𝒩. The domain of indices is a set, and Replacement in 𝒩 collects the uniquely specified W_{α,c}. The construction supplies no well-order of the later empty levels, which are used only as lower subspaces in §7. ∎

**Remark 5.7 (selectors).** *proved (in the forcing over V)*. On any set X whose elements share a minimal support, the second coordinate of F is constant by Lemma 5.1. The ordinal coordinates are therefore injective on X. The restriction of F to X is a set by the height-bounded restriction argument of Lemma 5.2, with X in place of the carrier. Thus X is well-ordered by its ordinal coordinates. More generally if a set is partitioned into classes with constant support on each class, one restriction of F to the whole set selects the least ordinal coordinate in each class, by Replacement.

For E₀ on 2^ω the points in a class differ by finitely many bit flips. Such a flip has a ground parameter and is its own inverse, so Lemma 3.8 gives equal supports. For translation of ℝ by ℚ, translation by a rational and its inverse have ground parameters, so the selector is a Vitali set. Let H_tw be the Hilbert direct sum of twisted lines over 𝕋^ω/⊕_ω ℤ. Here n ∈ ⊕_ω ℤ acts by rotating coordinate k by n_k√2 turns. The action is free. For x and y in one orbit c, let Δ(x,y) = Σ_k n_k for the unique n with y = n·x. The line over c consists of the functions f : c → ℂ satisfying f(y) = exp(2πi√2 Δ(x,y))f(x), with norm |f(x)|. Each move n is coded in the ground and has inverse −n, so Lemma 3.8 again applies. If s is the selected point of c, the function y ↦ exp(2πi√2 Δ(s,y)) is the unique vector in the line taking value 1 at s. Indeed the cocycle identity yields the line relation and the relation with x = s gives uniqueness. Its norm is 1, and it defines a vector of H_tw by zero on all other orbits. One per orbit gives a set by Replacement and is orthonormal by disjoint coordinates. Finite orbit sums are dense: for any vector, the squared norm is the supremum of the finite sums of squared coordinate norms, so a finite restriction can leave squared norm smaller than any prescribed positive bound. Each such restriction is in the span of the selected vectors. In the realification the same construction uses the two unit vectors given by this function and its multiple by i, viewed as real vectors in the two-dimensional fibre. They are real-orthogonal and span the fibre, and the finite restriction argument is identical. ∎

## 6. Lemma O_α

### 6.1 Statement and proof of Lemma O_α

Fix a σ-complete real or complex inner-product space H ∈ 𝒩 with minimal support supp(H) = {α₀} × e₀ (using the convention supp(H) = ∅ ⇒ α₀ = 0, e₀ = ∅). Recall the admissible index pairs
J(H) = {(α₀, a) : a ⊇ e₀ finite} ∪ {(α, a) : α₀ < α < ω₁, a ⊆ ω finite (∅ allowed)},
and the convention S_{α, ∅} := S_{<α}, L_{α, ∅} := L_{<α} for α > α₀. From §5 (**Lemma 5.4**), we have names Ḣ ∈ HS for H (its underlying set, vector-space operations, and inner product) fixed by fix({α₀} × e₀), and L̇_{α, D} ∈ HS for L_{α, D} fixed by fix(({α₀} × e₀) ∪ ({α} × D)) for every (α, D) ∈ J(H) (in particular, for α > α₀ and D = ∅, L̇_{<α} is fixed by fix({α₀} × e₀)). In the forcing formulas, membership in Ḣ means membership in its carrier. The operations and scalar field of Ḣ interpret the formulas.

**Lemma 6.1 (Lemma O_α).** *proved (in the forcing over V), using Fact 3.2, Lemmas 3.3–3.4, 4.2–4.7, 5.4 and (H1).*
Let (α, D) ∈ J(H), and let F, Γ ⊆ ω ∖ D be finite and disjoint. If v ∈ S_{α, D ∪ Γ}, v ⊥ L_{α, D}, and u ∈ S_{α, D ∪ F}, then ⟨u, v⟩ = 0. (When D = ∅ and α > α₀, S_{α, ∅} = S_{<α} and L_{α, ∅} = L_{<α}.)

*Proof.*
If F = ∅ then u ∈ S_{α, D} ⊆ L_{α, D}, and if Γ = ∅ then v ∈ S_{α, D} ⊆ L_{α, D}; in either case v ⊥ L_{α, D} gives ⟨u, v⟩ = 0 immediately. Assume therefore that F ≠ ∅ and Γ ≠ ∅. In particular, D ∪ F ≠ ∅ and D ∪ Γ ≠ ∅, so by definition of the levels S_{α, a} (for nonempty a), u has support {α} × (D ∪ F) and v has support {α} × (D ∪ Γ).

Suppose for contradiction that ⟨u, v⟩ ≠ 0.
- *Scalar normalization (real and complex).* In the complex case, pick λ ∈ {±1, ±i} such that Re⟨λu, v⟩ > 0; in the real case, pick λ ∈ {±1} such that ⟨λu, v⟩ > 0 (and read Re⟨·, ·⟩ as ⟨·, ·⟩ throughout). Since λ is a ground constant, λu is uniquely definable in 𝒩 from u, H, and λ, so by Lemma 3.3, λu has support ({α₀} × e₀) ∪ ({α} × (D ∪ F)). When α = α₀, e₀ ⊆ D gives support {α₀} × (D ∪ F); when α > α₀, D ∪ F ≠ ∅ gives max dom = α with stage-α section D ∪ F, so Lemma 3.4 collapses the support to {α} × (D ∪ F). Replacing u by λu, we still have u ∈ S_{α, D ∪ F} and now Re⟨u, v⟩ > 0.
- Since Re⟨u, v⟩ > 0, we have u ≠ 0 and ‖u‖ > 0. Pick ground rationals c > 0 and ε > 0 such that Re⟨u, v⟩ > c and ‖u‖ · ε < c.
- Fix names Ḣ, L̇_{α, D} ∈ HS as given by Lemma 5.4, together with u̇, v̇ ∈ HS evaluating to u, v with fix({α} × (D ∪ F)) ≤ sym(u̇) and fix({α} × (D ∪ Γ)) ≤ sym(v̇).

*Step 1 (normalized and restricted conditions).*
Consider the two formulas holding in 𝒩:
- Ψ₁ := "v̇ ∈ Ḣ ∧ v̇ ⊥ L̇_{α, D}", whose parameters have supports contained in ({α₀} × e₀) ∪ ({α} × (D ∪ Γ)) ⊆ (α + 1) × ω, with stage-α section ⊆ D ∪ Γ (even when α = α₀, since e₀ ⊆ D);
- Ψ₂ := "u̇ ∈ Ḣ ∧ v̇ ∈ Ḣ ∧ Re⟨u̇, v̇⟩ > č", whose parameters have supports contained in ({α₀} × e₀) ∪ ({α} × (D ∪ F ∪ Γ)) ⊆ (α + 1) × ω, with stage-α section ⊆ D ∪ F ∪ Γ.

By [H–S, Fact 4] (symmetric forcing theorem) and Lemma 4.2 (density of normalized conditions), pick normalized conditions q̄₁, q̄₂ ∈ G forcing Ψ₁ and Ψ₂ respectively under ⊩_𝒮, and take a common normalized strengthening q̄₀ ∈ G with q̄₀ ≤ q̄₁, q̄₂. Set:
- q̄ := q̄₀↾(α, D ∪ F ∪ Γ) = q̄_{<α} ⌢ ṡ*_α (padded by 𝟙̇ above α);
- q̄₁' := q̄↾(α, D ∪ Γ) = q̄_{<α} ⌢ (s↾(D ∪ Γ))*_α (padded by 𝟙̇ above α);
- q̄₂' := q̄;
- q̄_Γ' := q̄↾(α, Γ) = q̄_{<α} ⌢ (s↾Γ)*_α (padded by 𝟙̇ above α).

All four conditions are normalized and lie in G (Lemma 4.4(c)), with dom(s) ⊆ D ∪ F ∪ Γ and the same normalized lower prefix q̄_{<α} ∈ G_α. Because q̄₀ ⊩_𝒮 Ψ₁ and q̄₁' = q̄₀↾(α, D ∪ Γ), Lemma 4.5 (Restriction R_α) gives q̄₁' ⊩_𝒮 Ψ₁. Likewise, q̄₂' = q̄₀↾(α, D ∪ F ∪ Γ) gives q̄₂' ⊩_𝒮 Ψ₂.

*Step 2 (orbit name, reduced symmetry, and saturation).*
Recall Π_{α, D} = {τ_f ∈ 𝒢' : f(β) = id for β ≠ α, and f(α)↾D = id}, the group of stage-α-only check permutations fixing D pointwise. Form the raw orbit name
K̇₀ := {(τ(q̄_Γ'), τ(v̇)) : τ ∈ Π_{α, D}}.
Every child τ(v̇) belongs to HS (Lemma 3.1(b)). Let
e' := lab(q̄_Γ') ∩ (α × ω),   e := e' ∪ ({α} × D).
Note that e' is finite (and e' = ∅ when α = 0), and lab(q̄_Γ') ⊆ e' ∪ ({α} × Γ).

We check that τ_h(K̇₀) = K̇₀ literally for every τ_h ∈ 𝒢' ∩ fix(e). Factor h = h_α ∘ h_{≠α} where h_α(α) = h(α) (and id elsewhere) and h_{≠α}(α) = id (and h_{≠α}(β) = h(β) for β ≠ α). By [H–S, Lemma 10(5)] for check names, τ_h = τ_{h_α} ∘ τ_{h_{≠α}} = τ_{h_{≠α}} ∘ τ_{h_α}.
- Because τ_h ∈ fix(e), we have τ_{h_{≠α}} ∈ fix(e') and h_{≠α}(α) = id, so τ_{h_{≠α}} ∈ 𝒢' ∩ fix(lab(q̄_Γ')), whence τ_{h_{≠α}}(q̄_Γ') = q̄_Γ' literally by Lemma 4.3(a). Also τ_{h_{≠α}} ∈ fix({α} × (D ∪ Γ)) ≤ sym(v̇), so τ_{h_{≠α}}(v̇) = v̇. Moreover, τ_{h_{≠α}} has stage support disjoint from {α}, so it commutes with every τ ∈ Π_{α, D}.
- Because τ_h ∈ fix(e) and {α} × D ⊆ e, h_α(α) = h(α) fixes D pointwise, so τ_{h_α} ∈ Π_{α, D}.

Therefore
τ_h(K̇₀) = {(τ_{h_α} τ τ_{h_{≠α}}(q̄_Γ'), τ_{h_α} τ τ_{h_{≠α}}(v̇)) : τ ∈ Π_{α, D}} = {((τ_{h_α} τ)(q̄_Γ'), (τ_{h_α} τ)(v̇)) : τ ∈ Π_{α, D}} = K̇₀,
since τ ↦ τ_{h_α} τ permutes Π_{α, D} bijectively.

Now apply Lemma 4.7 (saturation) to K̇₀ and e: letting K̇ := ⋃_{π̄ ∈ fix(e)} π̄(K̇₀), we have K̇ ∈ HS, fix(e) ≤ sym(K̇), and ⊩_ℙ K̇ = K̇₀. Set
K := K̇^G = K̇₀^G = {(τ(v̇))^G : τ ∈ Π_{α, D}, τ(q̄_Γ') ∈ G} ∈ 𝒩.

We verify v ∈ K ⊆ H ∩ L_{α, D}^⊥:
- Taking τ = id ∈ Π_{α, D}, q̄_Γ' ∈ G gives v = v̇^G ∈ K.
- Let τ ∈ Π_{α, D} satisfy τ(q̄_Γ') ∈ G, and write π ∈ Sym_fin(ω) for the stage-α permutation of τ (so π↾D = id). By Lemma 4.3(b), τ(q̄₁') = q̄_{<α} ⌢ (π · (s↾(D ∪ Γ)))*_α (padded by 𝟙̇ above α). Its lower prefix is q̄_{<α} ∈ G_α. Since D and Γ are disjoint and π fixes D pointwise, the rows of τ(q̄₁') split into two disjoint sets:
  - for n ∈ dom(s) ∩ D, π(n) = n and the row pattern is (ṡ*_α(n))^{G_α}, which lies in g_{α, n} because q̄ ∈ G (Lemma 4.4(b));
  - for n ∈ dom(s) ∩ Γ, row π(n) has pattern (ṡ*_α(n))^{G_α}, which equals row π(n) of τ(q̄_Γ') and thus lies in g_{α, π(n)} because τ(q̄_Γ') ∈ G (Lemma 4.4(b)).
  Hence τ(q̄₁') ∈ G by Lemma 4.4(b). Furthermore, τ ∈ Π_{α, D} fixes every coordinate below α and fixes D at stage α, so τ ∈ fix(({α₀} × e₀) ∪ ({α} × D)) ≤ sym(Ḣ) ∩ sym(L̇_{α, D}) (using e₀ ⊆ D when α = α₀). Applying Fact 3.2 to q̄₁' ⊩_𝒮 Ψ₁ gives τ(q̄₁') ⊩_𝒮 (τ(v̇) ∈ Ḣ ∧ τ(v̇) ⊥ L̇_{α, D}), and since τ(q̄₁') ∈ G we obtain (τ(v̇))^G ∈ H ∩ L_{α, D}^⊥.

*Step 3 (the least-norm point z₀ is 0).*
Inside 𝒩, let C := cl conv(K) ⊆ H. Since v ∈ K, C is nonempty, closed, and convex. Because H is σ-complete in 𝒩, (H1) yields a unique point z₀ ∈ C of least norm (nearest to 0). Since L_{α, D}^⊥ is a closed subspace containing K, we have C ⊆ L_{α, D}^⊥, so z₀ ∈ L_{α, D}^⊥.

On the other hand, z₀ is uniquely definable in 𝒩 from K and H. Since K has support e = e' ∪ ({α} × D) and H has support {α₀} × e₀, Lemma 3.3 gives that z₀ has support
e* := e' ∪ ({α₀} × e₀) ∪ ({α} × D).
We check all four cases of (α, D) ∈ J(H):
1. *α > α₀ and D ≠ ∅:* Since e' ∪ ({α₀} × e₀) ⊆ α × ω, we have max dom(e*) = α and (e*)_α = D. By Lemma 3.4, z₀ has support {α} × D, so z₀ ∈ S_{α, D} ⊆ L_{α, D}.
2. *α > α₀ and D = ∅:* Here e* = e' ∪ ({α₀} × e₀) ⊆ α × ω. If e* = ∅, then z₀ has support ∅; if e* ≠ ∅, let β := max dom(e*) < α, and Lemma 3.4 gives that z₀ has support {β} × (e*)_β. Either way, z₀ ∈ S_{<α} = S_{α, ∅} ⊆ L_{α, ∅} = L_{<α}.
3. *α = α₀ and D ≠ ∅ (with D ⊇ e₀):* Since e' ⊆ α₀ × ω and e₀ ⊆ D, we have max dom(e*) = α₀ and (e*)_{α₀} = D. By Lemma 3.4, z₀ has support {α₀} × D, so z₀ ∈ S_{α₀, D} ⊆ L_{α₀, D}.
4. *α = α₀ and D = ∅ (with D ⊇ e₀):* Then e₀ = ∅, so by our convention (supp(H) = ∅ ⇒ α₀ = 0) we have α = α₀ = 0. Hence e' ⊆ 0 × ω = ∅, so e* = ∅ and z₀ has support ∅, giving z₀ ∈ S_{0, ∅} ⊆ L_{0, ∅}.

In all four cases, z₀ ∈ L_{α, D} ∩ L_{α, D}^⊥ = {0}, and therefore z₀ = 0.

*Step 4 (a small rational convex combination, restricted to D ∪ R).*
Since 0 = z₀ ∈ cl conv(K), there is a real convex combination ∑_{j=1}^m μ_j k_j ∈ conv(K) of norm < ε/2. Putting M := 1 + max_j ‖k_j‖ and perturbing the coefficients μ_j to rationals λ_j ≥ 0 with ∑_{j=1}^m λ_j = 1 and ∑_j |λ_j − μ_j| < ε / (2M), we obtain ‖∑_{j=1}^m λ_j k_j‖ < ε by the triangle inequality. To obtain the rationals, round the first m−1 coefficients down using a sufficiently large common denominator and assign the remainder to the last coefficient. By definition of K, pick π₁, …, π_m ∈ Π_{α, D} with π_j(q̄_Γ') ∈ G and (π_j(v̇))^G = k_j for each j = 1, …, m. Write π_{j,0} ∈ Sym_fin(ω) for the stage-α permutation of π_j, and set
R := ⋃_{j=1}^m π_{j,0}[Γ].
Then R is a finite subset of ω ∖ D (since Γ ⊆ ω ∖ D and each π_{j,0} fixes D). For each j,
fix({α} × (D ∪ R)) ≤ fix({α} × (D ∪ π_{j,0}[Γ])) = π_j fix({α} × (D ∪ Γ)) π_j⁻¹ ≤ sym(π_j(v̇)).

Consider the formula Φ := "⋀_{j=1}^m π_j(v̇) ∈ Ḣ ∧ ‖∑_{j=1}^m λ̌_j π_j(v̇)‖ < ε̌", which holds in 𝒩. All its parameters have supports contained in ({α₀} × e₀) ∪ ({α} × (D ∪ R)) ⊆ (α + 1) × ω, with stage-α section ⊆ D ∪ R (using e₀ ⊆ D when α = α₀). By [H–S, Fact 4] and Lemma 4.2, pick a normalized r̄₀ ∈ G with r̄₀ ⊩_𝒮 Φ. Since r̄₀, π₁(q̄_Γ'), …, π_m(q̄_Γ') all lie in the filter G, take a common normalized strengthening r̄₁ ∈ G (Lemma 4.2), and define
r̄ := r̄₁↾(α, D ∪ R) = r̄_{<α} ⌢ ṫ*_α  (padded by 𝟙̇ above α).

We check three properties of r̄:
1. r̄ ∈ G (by Lemma 4.4(c), as r̄₁ ∈ G), and dom(t) ⊆ D ∪ R;
2. r̄ ⊩_𝒮 Φ (by Lemma 4.5 applied to r̄₁ ⊩_𝒮 Φ);
3. r̄ ≤ π_j(q̄_Γ') for every j = 1, …, m: indeed, r̄_{<α} = (r̄₁)_{<α} ≤ (π_j(q̄_Γ'))_{<α} = q̄_{<α}, the stage-α domain of π_j(q̄_Γ') = q̄_{<α} ⌢ (π_{j,0} · (s↾Γ))*_α is π_{j,0}[dom(s) ∩ Γ] ⊆ R ⊆ D ∪ R (so restricting r̄₁ to D ∪ R retains every row needed to extend π_j(q̄_Γ')), and π_j(q̄_Γ') is trivial above α. The retained entries still extend the corresponding entries of π_j(q̄_Γ'), as forced by the unchanged prefix of r̄₁.

*Step 5 (fresh rows and moving the combination off F).*
For each i ∈ R, let p_i := (ṫ*_α(i))^{G_α} if i ∈ dom(t), and p_i := ∅ if i ∉ dom(t). Apply Lemma 4.6 (fresh rows) with the finite excluded set X := D ∪ F ∪ Γ ∪ R to obtain pairwise distinct fresh indices n'_i ∈ ω ∖ (D ∪ F ∪ Γ ∪ R) (i ∈ R) such that p_i ∈ g_{α, n'_i} for every i ∈ R. Put R' := {n'_i : i ∈ R}; then R' is disjoint from D ∪ F ∪ Γ ∪ R.

In V, let ρ₀ := ∏_{i ∈ R} (i  n'_i) ∈ Sym_fin(ω) (a product of disjoint transpositions; it lies in V because R and R' are finite sets of ground integers), and let ρ ∈ Π_{α, D} be the stage-α-only check permutation with stage-α permutation ρ₀ (ρ₀ fixes D because D ∩ (R ∪ R') = ∅; ρ₀ may move elements of F, which is harmless since u̇ does not appear in Φ).

We verify ρ(r̄) ∈ G using Lemmas 4.3(b) and 4.4(b):
- ρ(r̄) = r̄_{<α} ⌢ (ρ₀ · t)*_α (padded by 𝟙̇ above α), so its lower prefix is r̄_{<α} ∈ G_α.
- Since dom(t) ⊆ D ∪ R, its stage-α rows are:
  - n ∈ dom(t) ∩ D, where ρ₀(n) = n and the pattern (ṫ*_α(n))^{G_α} lies in g_{α, n} because r̄ ∈ G;
  - n'_i = ρ₀(i) for i ∈ dom(t) ∩ R, where the pattern is (ṫ*_α(i))^{G_α} = p_i ∈ g_{α, n'_i} by choice of n'_i.
Hence ρ(r̄) ∈ G. Two consequences follow immediately:
- Because ρ ∈ Π_{α, D} fixes Ḣ, λ̌_j, ε̌, Fact 3.2 gives ρ(r̄) ⊩_𝒮 "⋀_j ρπ_j(v̇) ∈ Ḣ ∧ ‖∑_j λ̌_j ρπ_j(v̇)‖ < ε̌". Setting v_j := (ρπ_j(v̇))^G, we have v_j ∈ H and ‖∑_{j=1}^m λ_j v_j‖ < ε.
- Because r̄ ≤ π_j(q̄_Γ') (Step 4) and ρ is an automorphism of ℙ, we have ρ(r̄) ≤ ρπ_j(q̄_Γ'), and since ρ(r̄) ∈ G we get ρπ_j(q̄_Γ') ∈ G for every j = 1, …, m.

*Step 6 (each v_j still sees u; same-generic transport).*
Fix j ∈ {1, …, m}. Since (D ∪ F) ∩ Γ = ∅ and ρ₀π_{j,0}[Γ] ⊆ ρ₀[R] = R' is also disjoint from D ∪ F, the map equal to the identity on D ∪ F and to ρ₀ ∘ π_{j,0} on Γ is an injection from D ∪ F ∪ Γ into ω. In V extend it to a permutation of the union of its domain and image by matching the two finite complements. Extend by the identity outside that union to get σ_{j,0} ∈ Sym_fin(ω). Let σ_j ∈ Π_{α, D ∪ F} be the corresponding stage-α-only check permutation.
- *Action on names:* σ_j ∈ Π_{α, D ∪ F} ≤ fix(({α₀} × e₀) ∪ ({α} × (D ∪ F))) ≤ sym(Ḣ) ∩ sym(u̇), so σ_j(Ḣ) = Ḣ and σ_j(u̇) = u̇. Meanwhile (ρπ_j)⁻¹ σ_j is stage-α-only and its stage-α permutation (ρ₀ π_{j,0})⁻¹ σ_{j,0} fixes both D and Γ pointwise, so (ρπ_j)⁻¹ σ_j ∈ fix({α} × (D ∪ Γ)) ≤ sym(v̇), giving σ_j(v̇) = ρπ_j(v̇).
- *Membership σ_j(q̄₂') ∈ G:* Recall q̄₂' = q̄_{<α} ⌢ ṡ*_α (padded by 𝟙̇ above α) with dom(s) ⊆ D ∪ F ∪ Γ. By Lemma 4.3(b), σ_j(q̄₂') = q̄_{<α} ⌢ (σ_{j,0} · s)*_α (padded by 𝟙̇ above α). We check Lemma 4.4(b):
  - Its lower prefix is q̄_{<α} ∈ G_α. The stage-α-only permutation fixes the prefix and every earlier label used in the row patterns. Each row is evaluated at this same G_α, including when the prefix chosen in Step 4 extends q̄_{<α} strictly.
  - For n ∈ dom(s) ∩ (D ∪ F), σ_{j,0}(n) = n and row n has pattern (ṡ*_α(n))^{G_α}, which lies in g_{α, n} because q̄₂' = q̄ ∈ G.
  - For n ∈ dom(s) ∩ Γ, σ_{j,0}(n) = ρ₀(π_{j,0}(n)), and row ρ₀(π_{j,0}(n)) of σ_j(q̄₂') has the exact same pattern (ṡ*_α(n))^{G_α} as row ρ₀(π_{j,0}(n)) of ρπ_j(q̄_Γ') = q̄_{<α} ⌢ ((ρ₀π_{j,0}) · (s↾Γ))*_α. Since ρπ_j(q̄_Γ') ∈ G (Step 5), Lemma 4.4(b) gives (ṡ*_α(n))^{G_α} ∈ g_{α, ρ₀(π_{j,0}(n))}.
  Hence σ_j(q̄₂') ∈ G!

Applying Fact 3.2 to q̄₂' ⊩_𝒮 Ψ₂ gives σ_j(q̄₂') ⊩_𝒮 (u̇ ∈ Ḣ ∧ ρπ_j(v̇) ∈ Ḣ ∧ Re⟨u̇, ρπ_j(v̇)⟩ > č). Since σ_j(q̄₂') ∈ G, we conclude Re⟨u, v_j⟩ > c for every j = 1, …, m.

*Step 7 (contradiction).*
By real linearity of Re⟨u, ·⟩ and ∑_{j=1}^m λ_j = 1 (λ_j ≥ 0), Step 6 gives
Re⟨u, ∑_{j=1}^m λ_j v_j⟩ = ∑_{j=1}^m λ_j Re⟨u, v_j⟩ > c.
On the other hand, Cauchy–Schwarz and Step 5 give
Re⟨u, ∑_{j=1}^m λ_j v_j⟩ ≤ |⟨u, ∑_{j=1}^m λ_j v_j⟩| ≤ ‖u‖ · ‖∑_{j=1}^m λ_j v_j‖ < ‖u‖ · ε < c,
a contradiction. Therefore ⟨u, v⟩ = 0. ∎

---

### 6.2 Row transport and a worked example

**Why this row-transport argument uses stage-α-only permutations.**
Suppose in Step 2 we allowed permutations π_j acting nontrivially below stage α — say at stage 0, swapping coordinates 5 and 6. If q̄_Γ' imposes a stage-α collapse constraint such as "(⋃ g_{α,i})(0) = g_{0,5}", then π_j(q̄_Γ') imposes "(⋃ g_{α, π_j(i)})(0) = g_{0,6}" (because π_j renames the stage-0 label inside ṡ*_α). Step 6 as written extends the identity below α and prescribes σ_j on the stage-α row labels. This extension must carry the Γ-pattern of q̄₂′ into agreement with ρπ_j(q̄_Γ′) ∈ G. If σ_j fixes stage 0, then σ_j(q̄₂') demands "(⋃ g_{α, ρπ_j(i)})(0) = g_{0,5}" while ρπ_j(q̄_Γ') ∈ G already enforces "(⋃ g_{α, ρπ_j(i)})(0) = g_{0,6}" — an outright contradiction, so σ_j(q̄₂') ∉ G. Restricting Π_{α, D}, ρ, and σ_j to stage-α-only permutations leaves q̄_{<α} and every lower generic label inside ṡ*_α untouched, making Step 6's same-generic verification work cleanly.

**Worked example (mixed stages 0 and 1; why e' lands in L_{<1}).** *proved (in the forcing over V).*
Write a_k := g_{0,k} and b_m := g_{1,m}. Then A₁ = {a_k : k < ω} and C₁ = {b_m : m < ω}. Externally write ε_m := ⋃ b_m : ω → A₁ for the induced surjections.
In 𝒩, DC makes ℓ²(A₁ ∪ C₁) σ-complete. For b ∈ C₁ let w(b) = δ_{(⋃b)(0)} + δ_b and set H = cl span{w(b) : b ∈ C₁}. This uses only the invariant strata as parameters. Externally write w_m = w(b_m).
Then H is σ-complete by (H3) and has empty support by Lemma 3.3 (α₀ = 0, e₀ = ∅).

Suppose ε₀(0) = ε₁(0) = a₇ (which occurs whenever G contains a condition forcing those values; in any generic G, Lemma 4.6 gives infinitely many m with ε_m(0) = a₇). Then w₀ ∈ S_{1, {0}} and w₁ ∈ S_{1, {1}} have disjoint stage-1 supports {0} and {1}, yet ⟨w₀, w₁⟩ = 1 ≠ 0! Why does this not contradict Lemma O₁ with D = ∅, Γ = {0}, F = {1}? Because w₀ is *not* orthogonal to L_{<1}, and Step 3's averaging explicitly extracts its projection onto L_{<1}:
- Take q̄_Γ′ with trivial prefix and tail and exactly the entry s(0)(0) = (0,7). Under the given assumption it belongs to G by Lemma 4.4(b). Its lower label set is e′ = {(0,7)}.
- The stage-1 orbit over q̄_Γ′ is K = {w_m : m < ω, ε_m(0) = a₇}. Indeed the moved row must have value a₇ at 0. In 𝒩 this is the set of w(b) with b ∈ C₁ and (⋃b)(0) = a₇. It is infinite by Lemma 4.6.
- Averaging N distinct vectors w_{m₁}, …, w_{m_N} ∈ K gives
  x_N := (1/N) ∑_{i=1}^N w_{m_i} = δ_{a₇} + (1/N) ∑_{i=1}^N δ_{b_{m_i}},
  with ‖x_N − δ_{a₇}‖ = 1/√N. Each finite average belongs to 𝒩, and for every positive rational radius there is such an average within that radius.
- Hence δ_{a₇} belongs to the closed convex hull of K. Evaluation at a₇ is continuous and has value 1 throughout that hull. Every vector there therefore has norm at least 1, and the only one of norm 1 is δ_{a₇}. The vector and a₇ are interdefinable using the invariant index set A₁ ∪ C₁. Lemmas 3.7(c) and 3.8 give its minimal support {(0,7)}, which puts it in L_{<1}.
- Consequently δ_{b₀} = w₀ − δ_{a₇} ∈ H. Take any y ∈ S_{<1} with support contained in {0}×d. For rational η > 0, the set T_η = {b ∈ C₁ : |y(b)| ≥ η} is finite since y ∈ ℓ²(A₁ ∪ C₁). Choose a name Ṫ_η fixed by fix({0}×d), using Lemma 3.3. If b_m ∈ T_η, take a normalized condition in G forcing ġ_{1,m} ∈ Ṫ_η and restrict it to (1,{m}) by Lemma 4.5. Copy the evaluated row pattern to arbitrarily many distinct fresh rows by Lemma 4.6, using the empty pattern if row m is absent. For each fresh row m′, swap m and m′ at stage 1. The moved condition has the same prefix in G₁ and belongs to G by Lemma 4.4(b). The swap fixes Ṫ_η, so it forces ġ_{1,m′} ∈ Ṫ_η. This contradicts finiteness. Thus y(b) = 0 for all b ∈ C₁. It follows that ⟨y, δ_{b₀}⟩ = 0, and continuity gives δ_{b₀} ⊥ L_{<1}.
- Therefore **P_{<1} w₀ = δ_{a₇}**. Subtracting this lower-stage projection leaves v := w₀ − P_{<1} w₀ = δ_{b₀} ∈ S_{1, {0}} ∩ L_{<1}^⊥, which indeed satisfies ⟨w₁, v⟩ = ⟨δ_{a₇} + δ_{b₁}, δ_{b₀}⟩ = 0, just as Lemma O₁ asserts.

---

## 7. Projections, decomposition, and the basis

**Corollary 7.1 (commuting squares).** *proved (in the forcing over V), using Lemma 6.1.* If (α,E), (α,E′) ∈ J(H), then
P_{α,E}P_{α,E′} = P_{α,E∩E′} = P_{α,E′}P_{α,E}.
For α > α₀, P_{α,∅} = P_{<α}. If β < α and the two pairs are admissible, then L_{β,E} ⊆ L_{α,E′}; hence projections at different stages commute as well.

*Proof.* At a single stage the levels are increasing in their row sets, including the empty row set by Lemma 3.6 and the empty-level conventions. Their closures inherit the inclusions. For closed subspaces M ⊆ N the projections satisfy P_N P_M = P_M because P_N fixes M. Also P_M P_N = P_M since x − P_Nx ∈ N^⊥ ⊆ M^⊥.

If either E or E′ is empty, its level is contained in the other. At a later stage this is the before-stage level. At the initial stage an empty row set is admissible only when α₀ = 0 and e₀ = ∅, and its level is the empty-support level. The nested-projection identity proves the formula in all these cases.

Now suppose E and E′ are nonempty, and put D = E ∩ E′. If α = α₀, then D contains e₀. Thus (α,D) is admissible. If D = ∅ and α > α₀, L_{α,D} is L_{<α}, whose support is bounded by {α₀}×e₀. For v ∈ S_{α,E′}, the support bound for P_{α,D}v is then {α₀}×e₀ ∪ {α}×E′, and it collapses to {α}×E′. If D = ∅ and α = α₀, then α = 0 and e₀ = ∅. Now L_{α,D} has empty support, so P_{α,D}v has support {0}×E′. For D ≠ ∅, preservation of S_{α,E′} under P_{α,D} is exactly Lemma 5.5. In each case w = v − P_{α,D}v belongs to S_{α,E′} by Lemma 5.5 and w ⊥ L_{α,D} by (H2).

Let F = E ∖ D and Γ = E′ ∖ D. These are disjoint and avoid D. Apply Lemma 6.1 to w and each u ∈ S_{α,E}. It gives w ⊥ S_{α,E}, hence w ⊥ L_{α,E} by continuity of the inner product. Since L_{α,D} ⊆ L_{α,E}, we have P_{α,E}v = P_{α,D}v. The two projections are continuous by (H2), so they agree on L_{α,E′}, the closure of S_{α,E′}. For any x ∈ H it follows that
P_{α,E}P_{α,E′}x = P_{α,D}P_{α,E′}x = P_{α,D}x,
where the second equality uses L_{α,D} ⊆ L_{α,E′}. By self-adjointness of each projection, the adjoint product gives P_{α,E′}P_{α,E} = P_{α,D}. Equivalently one obtains that identity by reversing the two indices.

For β < α, every h ∈ S_{β,E} has empty support or a support at stage ≤ β, by Lemma 3.7 and the definitions for empty indices. If E′ ≠ ∅, Lemma 3.6 gives h ∈ S_{α,E′}. If E′ = ∅, admissibility of the earlier pair implies α > α₀, and h ∈ S_{<α} = S_{α,∅}. Taking closures proves the inclusion, and nested projections commute as above. ∎

**Proposition 7.2 (Möbius decomposition).** *proved (ZF) from the projection identities and internal levels above.* Use internal finite sets c ⊆ C_α in the formulas below. By Lemma 5.4 and the bijection in V[G] between stage rows and their generics, Corollary 7.1 also holds for these labels.

At α > α₀ set P_{α,∅} = P_{<α}. For finite nonempty c ⊆ C_α define
Q_{α,c} = P_{α,c} ∏_{g∈c}(I − P_{α,c∖{g}}).
Here g ranges over the row generics in c, and I denotes the identity operator. The Q_{α,c} are orthogonal projections onto pairwise orthogonal ranges N_{α,c} and, for every finite E ⊆ C_α,
P_{α,E} = P_{<α} + Σ_{∅≠c⊆E} Q_{α,c}.
Moreover N_{α,c} = cl Q_{α,c}[S_{α,c}], and the closed span of the N_{α,c} for nonempty c is D_α = L_{≤α} ⊖ L_{<α}.

At α = α₀ let c₀ = c(H). For finite c₀ ⊆ c ⊆ C_{α₀}, use
Q_{α₀,c} = P_{α₀,c} ∏_{g∈c∖c₀}(I − P_{α₀,c∖{g}}).
With the empty product equal to the identity, Q_{α₀,c₀} = P_{α₀,c₀}. The ranges are pairwise orthogonal and equal cl Q_{α₀,c}[S_{α₀,c}]. For every finite E with c₀ ⊆ E ⊆ C_{α₀}, P_{α₀,E} = Σ_{c₀⊆c⊆E} Q_{α₀,c}. The closed orthogonal sum over this interval is L_{≤α₀}.

*Proof.* Fix α, and temporarily omit it from the subscripts. Put b = c₀ at the initial stage and b = ∅ at a later stage. In the latter case write Q_b = P_b as a temporary term in the finite identities. For b ⊆ c, all factors in Q_c are commuting orthogonal projections by Corollary 7.1 and (H2). By (H5),
N_c = L_c ∩ ⋂_{g∈c∖b} L_{c∖{g}}^⊥.
For c = b this says N_b = L_b. If c and c′ differ, interchange them if necessary and take g ∈ c ∖ c′. Then g ∉ b. For x ∈ N_c and y ∈ N_{c′}, self-adjointness and Corollary 7.1 give
⟨x,y⟩ = ⟨P_c x,P_{c′}y⟩ = ⟨x,P_{c∩c′}y⟩.
The last pairing is zero, because L_{c∩c′} ⊆ L_{c∖{g}} and x ⊥ L_{c∖{g}}.

Expand the finite product defining Q_c. For A ⊆ c ∖ b, Corollary 7.1 gives P_c ∏_{g∈A} P_{c∖{g}} = P_{c∖A}, by finite induction, also for A = ∅. Thus
Q_c = Σ_{b⊆s⊆c} (−1)^{|c∖s|} P_s.
In Σ_{b⊆c⊆E} Q_c the coefficient of P_s is Σ_{s⊆c⊆E} (−1)^{|c∖s|}. If s ≠ E, toggle a fixed element of E ∖ s to pair terms of opposite signs, giving zero. If s = E, the coefficient is 1. This proves both finite formulas. At a later stage the term Q_b is P_{<α}. At the initial stage the term Q_b is already included in the displayed sum.

The operator Q_c is continuous and Q_c P_c = Q_c, so its range equals Q_c[L_c]. Since S_c is dense in L_c, each point in Q_c[L_c] is in the closure of Q_c[S_c], by continuity. The range is closed by (H5) and the intersection formula, so equality follows.

At a later stage, each nonempty c gives N_c ⊆ L_{≤α}. For any g ∈ c, L_{<α} ⊆ L_{c∖{g}} by same-stage inclusion. Thus N_c ⊆ D_α. Let M be the closed span of these ranges. For x ∈ D_α and ε > 0, choose h ∈ S_{≤α} with ‖x − h‖ < ε. Then h belongs to S_E for some finite E. Apply the finite formula to h = P_Eh. The vector h − P_{<α}h is the sum of the Q_ch for ∅ ≠ c ⊆ E, and is zero if E = ∅. It belongs to M and its distance to x is at most ‖h − x‖ since I − P_{<α} is an orthogonal projection and fixes x. Therefore x ∈ M, and M = D_α.

At the initial stage every h ∈ S_{≤α₀} belongs to some S_E with E ⊇ c₀, by Lemma 5.5. The finite formula writes h as a sum of Q_ch in the initial ranges. All the ranges lie in L_{≤α₀}. Taking closed spans gives exactly L_{≤α₀}, with its bottom range included once. ∎

**Lemma 7.3 (stage decomposition).** *proved (in the forcing over V) for identification of the levels, and in ZF for the decomposition.* The increasing chain of L_{≤α} for α₀ ≤ α < ω₁ has dense union in H. Its differences in Lemma 2.1 are D_{α₀} = L_{≤α₀} and D_α = L_{≤α} ⊖ L_{<α} for α > α₀. They are pairwise orthogonal and have dense span.

*Proof.* For every α, the set S_{≤α} is exactly {h ∈ H : ran t_h ⊆ A_{α+1}}. One inclusion follows from Definition 5.3. For the other, take c = ran t_h ∩ C_α, which is finite. If c ≠ ∅ then h belongs to S_{α,c}. If c = ∅ then ran t_h ⊆ A_α, which puts h in S_{α,∅}, also at α = 0. This gives the characterization and the increasing chain. Every h belongs to some S_{≤α} for α ≥ α₀, since its support is empty or occurs at a single stage. Thus the union of the S_{≤α} is H. The L_{≤α} for α ≥ α₀ are closed subspaces by Lemma 5.5 and by (H2) can be used in Lemma 2.1. The chain itself is in 𝒩 by the tuple characterization and Replacement.

At a successor stage the predicate for S_{<β+1} and that for S_{≤β} are the same, hence L_{<β+1} = L_{≤β}. At a nonzero limit λ, A_λ = ⋃_{β<λ} A_{β+1}. Every finite tuple all of whose entries lie in A_λ has all its entries in some A_{β+1} with β < λ: take the maximum of the finitely many entry stages, or take β = 0 if the tuple is empty. Thus
S_{<λ} = ⋃_{β<λ} S_{≤β},   L_{<λ} = cl ⋃_{β<λ} L_{≤β}.
For the closure identity, each L_{≤β} is contained in the closure of the union of the S_{≤β}, and each S_{≤β} is contained in L_{≤β}. For λ > α₀, the union can start at α₀ by the increasing property. The same before-stage closure identity starting at α₀ holds for each successor β+1 > α₀ by the successor equality.

Apply Lemma 2.1 in 𝒩 to the chain indexed by the interval [α₀,ω₁), reindexed by its ordinal order type. Its first before-stage space is {0}, so the first difference is all of L_{≤α₀}. At each later α its before-stage space is L_{<α} by the equalities just proved. In particular the argument at a nonzero limit uses the closure of the union of earlier after-stage spaces as the before-stage space. The after-stage space L_{≤α} may be larger. Lemma 2.1 now gives the asserted orthogonality and density. ∎

**7.4 Assembly.** *proved (ZF) from the internal families and their verified properties.* In 𝒩 use the index set
I = {(α₀,c) : c₀ ⊆ c ⊆ C_{α₀}, c finite} ∪ {(α,c) : α₀ < α < ω₁, ∅ ≠ c ⊆ C_α, c finite}.
Each family of projections P used in Proposition 7.2 is obtained in 𝒩 by Replacement on the corresponding levels from Lemma 5.4, using the unique projection of (H2). In particular this includes P_{<α} for α > α₀. The finite products of Proposition 7.2 define the family of Q on I. This construction uses only internal labels. In V[G], translating between a finite set of row numbers and the corresponding finite set of generics preserves inclusion and deletion of elements. That translation verifies the internal identities, and requires no enumeration of the generics as a set in 𝒩.

For (α,c) ∈ I let ⟨h_ξ : ξ < θ_{α,c}⟩ be the unique enumeration of S_{α,c} in the order W_{α,c} from Lemma 5.6, where θ_{α,c} is the order type. Define B_{α,c} by (H4) applied to ⟨Q_{α,c}h_ξ : ξ < θ_{α,c}⟩. The latter family may have repetitions and zero entries, which (H4) allows. The operator is linear, so Q_{α,c}[S_{α,c}] is a subspace over ℚ in the real case and over ℚ(i) in the complex case. By Lemma 5.5's closure argument and Proposition 7.2, its closed span over the whole field equals its closure N_{α,c}. Thus B_{α,c} is an orthonormal basis of N_{α,c}, including the empty basis if the range is zero.

The construction of B_{α,c} is a single definition from the indexed families of levels, projections and well-orders. By Replacement in 𝒩 the entire indexed family ⟨B_{α,c} : (α,c) ∈ I⟩ is a set there. Its union B is also in 𝒩. Within each stage the ranges for distinct c are orthogonal by Proposition 7.2. Across stages they lie in the mutually orthogonal D_α of Lemma 7.3. Therefore B is orthonormal. Its closed span contains each N_{α,c}, hence each D_α by Proposition 7.2, including the whole first after-stage space. It is H by Lemma 7.3. These verifications use topological closure and finite linear combinations in the given H, as in §2. Orthonormality and the density condition are absolute between 𝒩 and V[G], because they quantify over the given sets and their finite tuples with the given field operations. All projections and Gram–Schmidt steps were formed using the σ-completeness of H in 𝒩.

**Theorem 7.5 (Theorem HS).** *proved (in the forcing over V)*. In the Holy–Schilhan model 𝒩 over V = L every σ-complete real or complex inner-product space has an orthonormal basis.

*Proof.* For arbitrary such H, Lemmas 5.1–5.6 supply its internal levels and the required well-orders. Lemma 6.1 gives Corollary 7.1, and Proposition 7.2 and Lemma 7.3 give the orthogonal decomposition. The set B of §7.4 is the required basis. The real case uses ℚ in Lemma 5.5, real orthogonal projections in (H2), and the real case of Lemma 6.1. All the products and finite sums of projections have real coefficients in both cases, and (H4) applies over either scalar field. ∎

**Corollary 7.6.** *proved (ZF), using the cited symmetric-model facts.* If ZF is consistent, then so is ZF + DC + OP + ONB_C + ¬DC_{ω₁} (hence ¬AC), where ONB_C is the orthonormal basis assertion for Cauchy-complete real and complex inner-product spaces. In this relative-consistency sense, Pietsch's question from §1 has answer “no.”

*Proof.* In ZF, σ-completeness implies Cauchy completeness. For a Cauchy sequence take the closures of its successive tails. They are nonempty, nested and have diameters tending to zero, so there is a point in their intersection. The diameter bound shows that the sequence converges to that point. Conversely, under countable choice CC (and in particular under DC, which yields CC by applying DC to the tree of finite partial selections on initial segments), a sequence of nonempty closed sets C_n as in the definition of σ-completeness admits points x_n ∈ C_n. Nestedness and the diameter bound make (x_n) Cauchy. If it converges then its limit lies in every C_n, since the tail starting at n lies in C_n and C_n is closed. This proves equivalence under CC (hence under DC) for real and complex spaces.

*standard fact, check*. The symmetric extension satisfies ZF by H–S Fact 4. H–S Proposition 25 gives OP, Corollary 29 gives DC, and Proposition 30 gives ¬DC_{ω₁} and hence ¬AC, with the repairs in §3.1 and Lemma 3.1. The construction for OP is over a ZFC ground with a definable global well-order, in particular the constructible universe. [H–S, Fact 4](https://arxiv.org/html/2504.02744#S2) [H–S, Proposition 25](https://arxiv.org/html/2504.02744#S6) [H–S, Corollary 29 and Proposition 30](https://arxiv.org/html/2504.02744#S7)

Apply Theorem 7.5 and the equivalence just proved in that extension. For the relative-consistency conclusion over ZF, work in L and use the symmetric forcing interpretation of the resulting theory. A hypothetical contradiction uses a finite fragment. Its forcing translation requires only finitely many ground-theory instances, including the instances of Collection and Replacement used in Lemmas 3.1(c) and 5.2. Each is available in the interpretation of ZFC + V = L in ZF. ∎

## 8. Remarks

**8.1 Two test spaces.**
- *Trees.* *from unpublished working notes; not proved here*. The notes define H_tree(A) and the countable-support DC models N₁ and N_{ω₁}, where this tree-germ space has no ONB. In 𝒩 that proof breaks because the minimal supports are well-founded. The notes show that every tree has a cone whose sub-cones share a support and apply Theorem HS to obtain an ONB for H_tree(A).
- *Irrational twists.* The twisted space H of [measurability.md](measurability.md) has no ONB in any model of ZF + CC(ℝ) where all sets of reals have the Baire property, or where all are Lebesgue measurable. The working notes (not included) use the selector principle of Remark 5.7 in 𝒩 to obtain an ONB for H and a Vitali set.

**8.2 What fails and what remains.** As a consequence of Corollary 7.6 and §3.1, 𝒩 satisfies DC but not DC_{ω₁}. So ONB_C + DC does not imply DC_{ω₁}. Whether
ONB_C implies countable choice in ZF was left open here. *Added 2026-12-21:* it does not, see [theorem-cc.md](theorem-cc.md).
Whether ONB_C implies BPI is open: OP holds in
𝒩, but we do not know whether BPI does.

**8.3 Formalization.** The consequence "ZF + DC + ONB_C does not prove AC" is formalized in Lean 4 for complex spaces, in
[`lean/`](../lean). The Lean model is a one-step symmetric extension designed after 𝒩. Lean does not prove that it equals
𝒩, and it does not cover OP, ¬DC_{ω₁} or real spaces. The Cohen-model version [CM] is formalized there too.

## References
- [BFK] B. Blackadar, I. Farah, A. Karagila, *Hilbert spaces without countable AC*, arXiv:2304.09602.
- [CM] *Every σ-complete Hilbert space has an orthonormal basis in Cohen's basic model*, draft note,
  [theorem-cm.md](theorem-cm.md).
- [H–S] P. Holy, J. Schilhan, arXiv:2504.02744 (v2), https://arxiv.org/html/2504.02744.
- [Kar19] A. Karagila, *Iterating symmetric extensions*, Journal of Symbolic Logic 84 (2019).
- [KS] A. Karagila and J. Schilhan, *Towards a theory of symmetric extensions*, unpublished 2024 draft, cited via [H–S].
- [MSE] https://math.stackexchange.com/questions/951846.
- [Pietsch] A. Pietsch, *History of Banach Spaces and Linear Operators*, Birkhäuser 2007.
