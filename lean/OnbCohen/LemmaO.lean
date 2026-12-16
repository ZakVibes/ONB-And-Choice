import OnbCohen.Interface

/-!
# Lemma O and Corollary CS (Stage 1, Push 6)

Proved from the `SymmetricSystem` interface (no new assumptions), following the note
`onb-cohen.tex`, Lemma 4.1 (Steps 1–7) and Corollary 5.1.

* `step7`: the Cauchy–Schwarz contradiction; `exists_ratComb_lt`: rational convex weights
  (Step 4's gap: density of the convex hull gives real weights, a forced statement needs rational
  ones; we round up, so `Σ λⱼ ≥ 1` instead of `= 1`, which is all Step 7 needs).
* `Cond.bigUnion`: the finite union `r₀ ∪ ⋃ⱼ πⱼ q_Γ` of Step 4.
* `step5_Gr`, `step6_Gr`: the permutations `ρ`, `σⱼ` of Steps 5–6 taken in `Gr` (ground model).
* `step2`, `step3`, `step6`: the forcing steps; `lemmaO_core` assembles Steps 1–7 and `lemmaO`
  rotates `u` by `±1, ±i`.
* `corollaryCS`: `P_E P_{E'} = P_{E ∩ E'} = P_{E'} P_E` (the second equation by symmetry
  instead of adjoints).
-/

namespace OnbCohen

open Equiv

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Step 7 (Cauchy–Schwarz).** Nonnegative weights with sum `≥ 1`, each `Re⟪u, vⱼ⟫ > c ≥ 0`, and
`‖u‖ ‖Σ λⱼ vⱼ‖ < c` are contradictory. -/
theorem step7 {m : ℕ} (l : Fin m → ℝ) (v : Fin m → H) (u : H) {c : ℝ} (hc : 0 ≤ c)
    (hl : ∀ i, 0 ≤ l i) (hsum : 1 ≤ ∑ i, l i) (hv : ∀ i, c < (inner ℂ u (v i)).re)
    (hn : ‖u‖ * ‖∑ i, (l i : ℂ) • v i‖ < c) : False := by
  have h1 : (inner ℂ u (∑ i, (l i : ℂ) • v i)).re = ∑ i, l i * (inner ℂ u (v i)).re := by
    simp [Complex.re_sum]
  have h2 : c ≤ ∑ i, l i * (inner ℂ u (v i)).re := by
    calc c ≤ c * ∑ i, l i := by nlinarith
      _ = ∑ i, l i * c := by rw [Finset.mul_sum]; simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hv i).le (hl i)
  have h3 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) u (∑ i, (l i : ℂ) • v i))
  linarith

/-- **Step 4 (rational coefficients).** If `0` lies in the closed convex hull of `K`, then for every
`δ > 0` there are finitely many points `kⱼ ∈ K` and *rational* weights `λⱼ ≥ 0` with `Σ λⱼ ≥ 1`
and `‖Σ λⱼ kⱼ‖ < δ`. (Round the real convex weights up to rationals.) -/
theorem exists_ratComb_lt {K : Set H} (h0 : (0 : H) ∈ closure (convexHull ℝ K)) {δ : ℝ}
    (hδ : 0 < δ) : ∃ (m : ℕ) (l : Fin m → ℚ) (k : Fin m → H), (∀ i, 0 ≤ l i) ∧
      1 ≤ ∑ i, (l i : ℝ) ∧ (∀ i, k i ∈ K) ∧ ‖∑ i, (l i : ℂ) • k i‖ < δ := by
  obtain ⟨w, hw, hdw⟩ := Metric.mem_closure_iff.1 h0 (δ / 2) (by linarith)
  rw [dist_zero_left] at hdw
  obtain ⟨ι, _, μ, z, hμ, hμ1, hz, rfl⟩ := mem_convexHull_iff_exists_fintype.1 hw
  set M := ∑ i, ‖z i‖ + 1 with hMdef
  have hM : 0 < M := by positivity
  set η := δ / (2 * M) with hηdef
  have hη : 0 < η := by positivity
  have hq : ∀ i, ∃ r : ℚ, μ i < r ∧ (r : ℝ) < μ i + η := fun i ↦ exists_rat_btwn (by linarith)
  choose q hq1 hq2 using hq
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun j ↦ q (e.symm j), fun j ↦ z (e.symm j), fun j ↦ ?_, ?_,
    fun j ↦ hz _, ?_⟩
  · exact_mod_cast (hμ _).trans (hq1 _).le
  · rw [Equiv.sum_comp e.symm (fun i ↦ ((q i : ℚ) : ℝ)), ← hμ1]
    exact Finset.sum_le_sum fun i _ ↦ (hq1 i).le
  · rw [Equiv.sum_comp e.symm (fun i ↦ ((q i : ℚ) : ℂ) • z i)]
    have hsplit : ∑ i, ((q i : ℚ) : ℂ) • z i =
        ∑ i, μ i • z i + ∑ i, (((q i : ℝ) - μ i : ℝ) : ℂ) • z i := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Complex.coe_smul, ← add_smul]
      congr 1
      push_cast
      ring
    have hsmall : ‖∑ i, (((q i : ℝ) - μ i : ℝ) : ℂ) • z i‖ ≤ η * ∑ i, ‖z i‖ := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [hq1 i])]
      exact mul_le_mul_of_nonneg_right (by linarith [hq2 i]) (norm_nonneg _)
    have hηM : η * ∑ i, ‖z i‖ < δ / 2 := by
      have : η * M = δ / 2 := by rw [hηdef]; field_simp
      nlinarith
    rw [hsplit]
    exact (norm_add_le _ _).trans_lt (by linarith)

end Hilbert

/-! ### Finite unions of conditions -/

/-- The union of a list of conditions. -/
def Cond.bigUnion {X : Type*} : List (Cond X) → Cond X
  | [] => Cond.empty
  | p :: l => p ∪ Cond.bigUnion l

lemma inG_bigUnion {X : Type*} {a : ℕ → ℕ → X} : ∀ {l : List (Cond X)}, (∀ p ∈ l, InG a p) →
    InG a (Cond.bigUnion l)
  | [], _ => inG_empty a
  | p :: l, h => (h p (by simp)).union (inG_bigUnion fun q hq ↦ h q (by simp [hq]))

lemma rows_bigUnion_subset {X : Type*} {S : Finset ℕ} :
    ∀ {l : List (Cond X)}, (∀ p ∈ l, p.rows ⊆ S) → (Cond.bigUnion l).rows ⊆ S
  | [], _ => by
    intro n hn
    obtain ⟨m, hm⟩ := Cond.mem_rows.1 hn
    exact absurd rfl hm
  | p :: l, h => by
    rw [Cond.bigUnion, Cond.rows_union]
    exact Finset.union_subset (h p (by simp)) (rows_bigUnion_subset fun q hq ↦ h q (by simp [hq]))

lemma subset_bigUnion {X : Type*} {a : ℕ → ℕ → X} : ∀ {l : List (Cond X)}, (∀ p ∈ l, InG a p) →
    ∀ p ∈ l, p ⊆ Cond.bigUnion l
  | [], _, _, hp => by simp at hp
  | p :: l, h, q, hq => by
    have hl : ∀ q ∈ l, InG a q := fun q hq ↦ h q (by simp [hq])
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Cond.subset_union_left _ _
    · exact Cond.subset_trans (subset_bigUnion hl q hq)
        (Cond.subset_union_right ((h p (by simp)).compatible (inG_bigUnion hl)))

namespace SymmetricSystem

variable {X : Type*} {a : ℕ → ℕ → X} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {E₀ : Finset ℕ} {VN SN : Type*}
  [MulAction (Perm ℕ) VN] [MulAction (Perm ℕ) SN] (𝔖 : SymmetricSystem a H E₀ VN SN)

/-! ### Steps 5 and 6 with ground-model permutations -/

/-- **Step 5 in `Gr`.** As `step5`, but with `ρ` a ground-model permutation (it agrees with the
`ρ` of `step5` on `D ∪ R`, which contains the rows of `r`). -/
theorem step5_Gr (hd : Dense a) {D R : Finset ℕ} (S : Finset ℕ)
    (hRD : Disjoint R D) {r : Cond X} (hr : r.rows ⊆ D ∪ R) (hG : InG a r) :
    ∃ ρ ∈ 𝔖.Gr, ρ ∈ fix D ∧ InG a (ρ • r) ∧ Disjoint (R.image ρ) (D ∪ S) := by
  obtain ⟨ρ, hρD, hρG, hdisj⟩ := step5 hd S hRD hr hG
  obtain ⟨ρ', hρ'Gr, hρ'⟩ := 𝔖.exists_mem_Gr_eqOn ρ (D ∪ R)
  refine ⟨ρ', hρ'Gr, fun n hn ↦ (hρ' n (Finset.mem_union_left _ hn)).trans (hρD n hn), ?_, ?_⟩
  · rwa [Cond.smul_congr fun n hn ↦ hρ' n (hr hn)]
  · rwa [Finset.image_congr fun n hn ↦ hρ' n (Finset.mem_union_right _ hn)]

/-- **Step 6 in `Gr`.** If `Γ` and `τ[Γ]` are disjoint from `K`, some ground-model `σ ∈ fix(K)`
agrees with `τ` on `Γ`. -/
theorem step6_Gr {K Γ : Finset ℕ} (τ : Perm ℕ) (hΓK : Disjoint Γ K)
    (hτΓK : Disjoint (Γ.image τ) K) : ∃ σ ∈ 𝔖.Gr, σ ∈ fix K ∧ ∀ γ ∈ Γ, σ γ = τ γ := by
  obtain ⟨σ, hσK, hσ⟩ := exists_mem_fix_eqOn K Γ τ hΓK hτΓK
  obtain ⟨σ', hG, h'⟩ := 𝔖.exists_mem_Gr_eqOn σ (K ∪ Γ)
  exact ⟨σ', hG, fun n hn ↦ (h' n (Finset.mem_union_left _ hn)).trans (hσK n hn),
    fun γ hγ ↦ (h' γ (Finset.mem_union_right _ hγ)).trans (hσ γ hγ)⟩

/-! ### Steps 2, 3 and 6 of Lemma O -/

/-- **Step 2.** Let `q₁ ∈ G` have rows in `D ∪ Γ` and force `ẋ ⊥ L̇_D`, and `q₁ ⊆ q`. If
`π ∈ fix(D)` is a ground-model permutation with `π (q_Γ) ∈ G`, then `(π ẋ)^G ∈ H` and
`(π ẋ)^G ⊥ L_D`. (So the orbit set `K` of Step 2 lies in `L_D^⊥`.) -/
theorem step2 {D Γ : Finset ℕ} (hD : E₀ ⊆ D) {x : VN} (hxHS : 𝔖.vHS x) {Ld : SN}
    (hLHS : 𝔖.sHS Ld) (hLfix : Fixed 𝔖.Gr D Ld) (hLval : 𝔖.sval Ld = 𝔖.L D ∩ 𝔖.inN)
    {q₁ q : Cond X}
    (hq₁G : InG a q₁) (hq₁rows : q₁.rows ⊆ D ∪ Γ) (hq₁ : 𝔖.Forces q₁ (.orth x Ld))
    (hq₁q : q₁ ⊆ q) {π : Perm ℕ} (hπD : π ∈ fix D) (hπG : π ∈ 𝔖.Gr)
    (hπq : InG a (π • q.restrict Γ)) :
    ∃ h, 𝔖.vval (π • x) = some h ∧ ∀ y ∈ 𝔖.L D, inner ℂ y h = 0 := by
  have hf := 𝔖.forces_smul hπG (fix_anti hD hπD)
    (show 𝔖.AllHS (.orth x Ld) from ⟨hxHS, hLHS⟩) hq₁
  rw [Stmt.smul_orth, hLfix π hπD hπG] at hf
  have hsplit : π • q₁ = q₁.restrict D ∪ π • q₁.restrict Γ := by
    conv_lhs => rw [← Cond.restrict_union_restrict hq₁rows]
    rw [Cond.smul_union, smul_eq_self_of_mem_fix hπD
      fun n hn ↦ (Finset.mem_inter.1 (Cond.rows_restrict_subset _ _ hn)).1]
  have hG : InG a (π • q₁) := by
    rw [hsplit]
    exact (hq₁G.restrict D).union
      (hπq.mono (Cond.smul_subset_smul (Cond.restrict_mono hq₁q Γ)))
  obtain ⟨h, hh, horth⟩ := 𝔖.truth (φ := .orth (π • x) Ld)
    ⟨𝔖.vHS_smul π hπG x hxHS, hLHS⟩ hG hf
  -- `S_D ⊆ L_D ∩ H^N = sval Ld`, and orthogonality to `S_D` passes to its closure `L_D`.
  exact ⟨h, hh, 𝔖.orth_L_of_orth_S fun y hy ↦ horth y (hLval ▸ 𝔖.S_subset_L_inter_inN D hy)⟩

/-- **Step 3.** If the nonempty set `K` has an HS name fixed by `fix(D)` and `K ⊥ L_D`, then `0`
lies in the closed convex hull `C` of `K`: the least-norm point `z₀` of `C` lies in `S_D ⊆ L_D`
(H1 + F3) and in `C ⊆ L_D^⊥`, so `z₀ = 0`. -/
theorem step3 {D : Finset ℕ} (hD : E₀ ⊆ D) {Kn : SN} (hHS : 𝔖.sHS Kn)
    (hfix : Fixed 𝔖.Gr D Kn) (hne : (𝔖.sval Kn).Nonempty)
    (horth : ∀ h ∈ 𝔖.sval Kn, ∀ y ∈ 𝔖.L D, inner ℂ y h = 0) :
    (0 : H) ∈ closure (convexHull ℝ (𝔖.sval Kn)) := by
  obtain ⟨z, hzC, -, hzS⟩ := 𝔖.exists_leastNorm hD hHS hfix hne
  set P := 𝔖.Lsub D hD
  have hsub : closure (convexHull ℝ (𝔖.sval Kn)) ⊆ (Pᗮ : Set H) :=
    closure_minimal (convexHull_min (fun h hh ↦ (Submodule.mem_orthogonal P h).2 (horth h hh))
      (Pᗮ.restrictScalars ℝ).convex) (Submodule.isClosed_orthogonal P)
  have hz : z = 0 :=
    inner_self_eq_zero.1 ((Submodule.mem_orthogonal P z).1 (hsub hzC) z (𝔖.S_subset_L D hzS))
  exact hz ▸ hzC

/-- **Step 6.** Let `q₂ ∈ G` have rows in `D ∪ F ∪ Γ` and force `Re⟪u̇, v̇⟫ > c`, with `u̇` fixed
by `fix(D ∪ F)` and `v̇` by `fix(D ∪ Γ)`. If `τ ∈ fix(D)` is a ground-model permutation with
`τ[Γ] ∩ (D ∪ F) = ∅` and `τ (q₂)_Γ ∈ G`, then `(τ v̇)^G ∈ H` and `Re⟪u, (τ v̇)^G⟫ > c`. -/
theorem step6 {D F Γ : Finset ℕ} (hD : E₀ ⊆ D) (hΓ : Disjoint Γ (D ∪ F)) {xu xv : VN}
    (huHS : 𝔖.vHS xu) (hvHS : 𝔖.vHS xv) (hufix : Fixed 𝔖.Gr (D ∪ F) xu)
    (hvfix : Fixed 𝔖.Gr (D ∪ Γ) xv) {u : H} (hu : 𝔖.vval xu = some u) {c : ℚ}
    {q₂ : Cond X}
    (hq₂G : InG a q₂) (hq₂rows : q₂.rows ⊆ D ∪ F ∪ Γ) (hq₂ : 𝔖.Forces q₂ (.reIpGt xu xv c))
    {τ : Perm ℕ} (hτG : τ ∈ 𝔖.Gr) (hτD : τ ∈ fix D) (hτΓ : Disjoint (Γ.image τ) (D ∪ F))
    (hτq : InG a (τ • q₂.restrict Γ)) :
    ∃ w, 𝔖.vval (τ • xv) = some w ∧ (c : ℝ) < (inner ℂ u w).re := by
  obtain ⟨σ, hσG, hσK, hστ⟩ := 𝔖.step6_Gr τ hΓ hτΓ
  have hσu : σ • xu = xu := hufix σ hσK hσG
  have hσv : σ • xv = τ • xv := by
    have h := hvfix _ (inv_mul_mem_fix_union Finset.subset_union_left hσK hτD hστ)
      (𝔖.Gr.mul_mem (𝔖.Gr.inv_mem hτG) hσG)
    rw [mul_smul, inv_smul_eq_iff] at h
    exact h
  have hG : InG a (σ • q₂) := inG_smul_of_eqOn hσK hστ hΓ hq₂rows hq₂G hτq
  have hf := 𝔖.forces_smul hσG (fix_anti (hD.trans Finset.subset_union_left) hσK)
    (show 𝔖.AllHS (.reIpGt xu xv c) from ⟨huHS, hvHS⟩) hq₂
  rw [Stmt.smul_reIpGt, hσu, hσv] at hf
  obtain ⟨hx, hy, hhx, hhy, hlt⟩ := 𝔖.truth (φ := .reIpGt xu (τ • xv) c)
    ⟨huHS, 𝔖.vHS_smul τ hτG xv hvHS⟩ hG hf
  rw [hu, Option.some.injEq] at hhx
  subst hhx
  exact ⟨hy, hhy, hlt⟩

/-! ### Lemma O -/

/-- **Lemma O, core.** Under the hypotheses of Lemma O, `Re⟪u, v⟫ > c` for a rational `c > 0` is
impossible. (Steps 1–7 of the paper.) -/
theorem lemmaO_core (hd : Dense a) {D F Γ : Finset ℕ} (hD : E₀ ⊆ D) (hFΓ : Disjoint F Γ)
    (hΓD : Disjoint Γ D) {u v : H} (hv : v ∈ 𝔖.S (D ∪ Γ))
    (hvL : ∀ y ∈ 𝔖.L D, inner ℂ y v = 0) (hu : u ∈ 𝔖.S (D ∪ F)) {c : ℚ} (hc : 0 < c)
    (huv : (c : ℝ) < (inner ℂ u v).re) : False := by
  obtain ⟨xv, hvHS, hvfix, hvval⟩ := hv
  obtain ⟨xu, huHS, hufix, huval⟩ := hu
  obtain ⟨Ld, hLHS, hLfix, hLval⟩ := 𝔖.exists_name_closure hD
  -- Step 1: the conditions `q₁`, `q₂` and `q = q₁ ∪ q₂`.
  obtain ⟨q₁, hq₁G, hq₁rows, hq₁⟩ := 𝔖.exists_forces_rows (E := D ∪ Γ)
    (hD.trans Finset.subset_union_left) (φ := .orth xv Ld) ⟨hvHS, hLHS⟩
    (Stmt.fixed_orth hvfix (hLfix.mono Finset.subset_union_left))
    ⟨v, hvval, fun y hy ↦ hvL y (hLval ▸ hy).1⟩
  obtain ⟨q₂, hq₂G, hq₂rows, hq₂⟩ := 𝔖.exists_forces_rows (E := D ∪ F ∪ Γ)
    (hD.trans (fun x hx ↦ by simp [hx])) (φ := .reIpGt xu xv c) ⟨huHS, hvHS⟩
    (Stmt.fixed_reIpGt (hufix.mono fun x hx ↦ by simp at hx ⊢; tauto)
      (hvfix.mono fun x hx ↦ by simp at hx ⊢; tauto) c) ⟨u, v, huval, hvval, huv⟩
  set q := q₁ ∪ q₂ with hqdef
  have hqG : InG a q := hq₁G.union hq₂G
  have hq₁q : q₁ ⊆ q := Cond.subset_union_left _ _
  have hq₂q : q₂ ⊆ q := Cond.subset_union_right (hq₁G.compatible hq₂G)
  -- Step 2: the orbit `K ⊆ L_D^⊥`, `v ∈ K`.
  obtain ⟨Kn, hKHS, hKfix, hKval⟩ := 𝔖.exists_orbit_name hvHS D (q.restrict Γ)
  have hKorth : ∀ h ∈ 𝔖.sval Kn, ∀ y ∈ 𝔖.L D, inner ℂ y h = 0 := by
    intro h hh
    rw [hKval] at hh
    obtain ⟨π, hπD, hπG, hπq, hπv⟩ := hh
    obtain ⟨h', hh', horth⟩ := 𝔖.step2 hD hvHS hLHS hLfix hLval hq₁G hq₁rows hq₁ hq₁q hπD hπG hπq
    rw [hπv, Option.some.injEq] at hh'
    exact hh' ▸ horth
  have hvK : v ∈ 𝔖.sval Kn := by
    rw [hKval]
    exact ⟨1, one_mem _, one_mem _, by rw [one_smul]; exact hqG.restrict Γ,
      by rw [one_smul]; exact hvval⟩
  -- Step 3: `0 ∈ C`.
  have h0 := 𝔖.step3 hD hKHS hKfix ⟨v, hvK⟩ hKorth
  -- Step 4: a small rational combination `Σ λᵢ (πᵢ v̇)^G`, and the condition `r`.
  set δ : ℝ := c / (2 * (‖u‖ + 1)) with hδdef
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hδ : 0 < δ := by positivity
  obtain ⟨m, l, k, hl0, hl1, hkK, hlk⟩ := exists_ratComb_lt h0 hδ
  have hk : ∀ i, ∃ π ∈ fix D, π ∈ 𝔖.Gr ∧ InG a (π • q.restrict Γ) ∧
      𝔖.vval (π • xv) = some (k i) := fun i ↦ by
    have := hkK i
    rw [hKval] at this
    exact this
  choose π hπD hπG hπq hπv using hk
  obtain ⟨ε, hε1, hε2⟩ := exists_rat_btwn hlk
  set R : Finset ℕ := Finset.univ.biUnion fun i ↦ Γ.image (π i) with hRdef
  have hmemR : ∀ i, ∀ γ ∈ Γ, π i γ ∈ R := fun i γ hγ ↦
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hγ⟩
  have hRD : Disjoint R D := by
    rw [Finset.disjoint_left]
    intro x hx hxD
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hi
    have h1 : π i (π i γ) = π i γ := hπD i _ hxD
    rw [(π i).injective h1] at hxD
    exact Finset.disjoint_left.1 hΓD hγ hxD
  set φ : Stmt VN SN := .normCombLt (List.ofFn fun i ↦ (l i, π i • xv)) ε with hφdef
  have hφHS : 𝔖.AllHS φ := by
    intro t ht
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ht
    exact 𝔖.vHS_smul _ (hπG i) _ hvHS
  have hφfix : Fixed 𝔖.Gr (D ∪ R) φ := by
    refine Stmt.fixed_normCombLt (fun t ht ↦ ?_) ε
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ht
    refine (hvfix.smul (hπG i)).mono fun x hx ↦ ?_
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    rcases Finset.mem_union.1 hy with hy | hy
    · rw [hπD i y hy]; exact Finset.mem_union_left _ hy
    · exact Finset.mem_union_right _ (hmemR i y hy)
  have hφ : 𝔖.Holds φ := by
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ht
      exact ⟨k i, hπv i⟩
    · simp only [List.map_ofFn, Function.comp_def, hπv, Option.getD_some, List.sum_ofFn]
      exact hε1
  obtain ⟨r₀, hr₀G, hr₀rows, hr₀⟩ :=
    𝔖.exists_forces_rows (hD.trans Finset.subset_union_left) hφHS hφfix hφ
  set lq : List (Cond X) := List.ofFn fun i ↦ π i • q.restrict Γ with hlqdef
  have hlqG : ∀ p ∈ lq, InG a p := by
    intro p hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
    exact hπq i
  set r := r₀ ∪ Cond.bigUnion lq with hrdef
  have hrG : InG a r := hr₀G.union (inG_bigUnion hlqG)
  have hr₀r : r₀ ⊆ r := Cond.subset_union_left _ _
  have hπr : ∀ i, π i • q.restrict Γ ⊆ r := fun i ↦
    Cond.subset_trans (subset_bigUnion hlqG _ (List.mem_ofFn.2 ⟨i, rfl⟩))
      (Cond.subset_union_right (hr₀G.compatible (inG_bigUnion hlqG)))
  have hrrows : r.rows ⊆ D ∪ R := by
    rw [hrdef, Cond.rows_union]
    refine Finset.union_subset hr₀rows (rows_bigUnion_subset fun p hp ↦ ?_)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
    intro x hx
    rw [Cond.rows_smul] at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_union_right _
      (hmemR i y (Finset.mem_inter.1 (Cond.rows_restrict_subset _ _ hy)).1)
  -- Step 5: move the combination off `F`.
  obtain ⟨ρ, hρG, hρD, hρr, hρR⟩ := 𝔖.step5_Gr hd F hRD hrrows hrG
  have hf := 𝔖.forces_smul hρG (fix_anti hD hρD) hφHS (𝔖.forces_mono hr₀r hr₀)
  obtain ⟨-, hnorm⟩ := 𝔖.truth (𝔖.allHS_smul hρG hφHS) hρr hf
  -- Step 6: each `vⱼ = (ρ πⱼ v̇)^G` still sees `u`.
  have hw : ∀ i, ∃ w, 𝔖.vval (ρ • π i • xv) = some w ∧ (c : ℝ) < (inner ℂ u w).re := by
    intro i
    have hΓ : Disjoint Γ (D ∪ F) := Finset.disjoint_union_right.2 ⟨hΓD, hFΓ.symm⟩
    have hτΓ : Disjoint (Γ.image (ρ * π i)) (D ∪ F) := by
      rw [Finset.disjoint_left]
      intro x hx
      obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.disjoint_left.1 hρR
        (Finset.mem_image_of_mem ρ (hmemR i γ hγ))
    have hτq : InG a ((ρ * π i) • q₂.restrict Γ) := by
      refine hρr.mono ?_
      rw [mul_smul]
      exact Cond.smul_subset_smul (Cond.subset_trans
        (Cond.smul_subset_smul (Cond.restrict_mono hq₂q Γ)) (hπr i))
    have := 𝔖.step6 hD hΓ huHS hvHS hufix hvfix huval hq₂G hq₂rows hq₂
      (𝔖.Gr.mul_mem hρG (hπG i)) ((fix D).mul_mem hρD (hπD i)) hτΓ hτq
    rwa [mul_smul] at this
  choose w hwv hwc using hw
  -- Step 7: Cauchy–Schwarz.
  simp only [List.map_ofFn, Function.comp_def, hwv,
    Option.getD_some, List.sum_ofFn] at hnorm
  refine step7 (fun i ↦ (l i : ℝ)) w u hc'.le (fun i ↦ by exact_mod_cast hl0 i) hl1 hwc ?_
  have hnorm' : ‖∑ i, ((l i : ℝ) : ℂ) • w i‖ < ε := by
    simpa only [Complex.ofReal_ratCast] using hnorm
  have hu1 : ‖u‖ * δ < c := by
    rw [hδdef, mul_div_assoc']
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg u]
  calc ‖u‖ * ‖∑ i, ((l i : ℝ) : ℂ) • w i‖ ≤ ‖u‖ * δ :=
        mul_le_mul_of_nonneg_left (hnorm'.le.trans hε2.le) (norm_nonneg u)
    _ < c := hu1

/-- **Lemma O (Lemma 4.1).** Let `E₀ ⊆ D`, and let `F`, `Γ` be finite with `F ∩ Γ = Γ ∩ D = ∅`
(the paper's `F ∩ D = ∅` is not needed: apply it to `F ∖ D`). If `v ∈ S_{D ∪ Γ}` and `v ⊥ L_D`,
then `v ⊥ S_{D ∪ F}`. -/
theorem lemmaO (hd : Dense a) {D F Γ : Finset ℕ} (hD : E₀ ⊆ D) (hFΓ : Disjoint F Γ)
    (hΓD : Disjoint Γ D) {v : H} (hv : v ∈ 𝔖.S (D ∪ Γ))
    (hvL : ∀ y ∈ 𝔖.L D, inner ℂ y v = 0) : ∀ u ∈ 𝔖.S (D ∪ F), inner ℂ u v = 0 := by
  intro u hu
  have key : ∀ u' ∈ 𝔖.S (D ∪ F), ¬ 0 < (inner ℂ u' v).re := by
    intro u' hu' hpos
    obtain ⟨c, hc0, hc⟩ := exists_rat_btwn hpos
    exact 𝔖.lemmaO_core hd hD hFΓ hΓD hv hvL hu' (by exact_mod_cast hc0) hc
  have hE : E₀ ⊆ D ∪ F := hD.trans Finset.subset_union_left
  have h1 := key u hu
  have h2 := key _ (𝔖.ratSmul_mem_level hE (-1) hu)
  have h3 := key _ (𝔖.I_smul_mem_level hE hu)
  have h4 := key _ (𝔖.ratSmul_mem_level hE (-1) (𝔖.I_smul_mem_level hE hu))
  simp [inner_smul_left] at h2 h3 h4
  apply Complex.ext <;> simp <;> linarith

/-! ### Corollary CS -/

/-- Corollary CS, first step: for `v ∈ S_{E'}`, `P_E v = P_D v` where `D = E ∩ E'`. (`w = P_D v`
lies in `S_{E'}` by `exists_proj`; Lemma O with `F = E ∖ D`, `Γ = E' ∖ D` gives `v - w ⊥ S_E`,
hence `v - w ⊥ L_E`, and `w ∈ L_D ⊆ L_E`.) -/
theorem starProjection_eq_of_mem_S (hd : Dense a) {E E' D : Finset ℕ} (hE : E₀ ⊆ E)
    (hE' : E₀ ⊆ E') (hD : E₀ ⊆ D) (hDeq : E ∩ E' = D) {v : H} (hv : v ∈ 𝔖.S E') :
    (𝔖.Lsub E hE).starProjection v = (𝔖.Lsub D hD).starProjection v := by
  subst hDeq
  set D := E ∩ E'
  obtain ⟨w, hwS, hwL, hperp⟩ := 𝔖.exists_proj hD Finset.inter_subset_right v hv
  have hvw : v - w ∈ 𝔖.S E' := by
    have := 𝔖.add_mem_level hE' hv (𝔖.ratSmul_mem_level hE' (-1) hwS)
    simpa [sub_eq_add_neg] using this
  have hFΓ : Disjoint (E \ D) (E' \ D) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [D, Finset.mem_sdiff, Finset.mem_inter] at hx hx'
    exact hx.2 ⟨hx.1, hx'.1⟩
  have hΓ : D ∪ (E' \ D) = E' := Finset.union_sdiff_of_subset Finset.inter_subset_right
  have hF : D ∪ (E \ D) = E := Finset.union_sdiff_of_subset Finset.inter_subset_left
  have hO := 𝔖.lemmaO hd (F := E \ D) (Γ := E' \ D) hD hFΓ Finset.sdiff_disjoint
    (by rw [hΓ]; exact hvw) hperp
  rw [hF] at hO
  have hO' : ∀ u ∈ 𝔖.L E, inner ℂ u (v - w) = 0 := 𝔖.orth_L_of_orth_S hO
  have h1 : (𝔖.Lsub E hE).starProjection v = w :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero (𝔖.L_mono Finset.inter_subset_left hwL)
      fun y hy ↦ by rw [inner_eq_zero_symm]; exact hO' y hy
  have h2 : (𝔖.Lsub D hD).starProjection v = w :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero hwL
      fun y hy ↦ by rw [inner_eq_zero_symm]; exact hperp y hy
  rw [h1, h2]

/-- Corollary CS, second step (continuity): `P_E = P_{E ∩ E'}` on `L_{E'}`. -/
theorem starProjection_eq_of_mem_L (hd : Dense a) {E E' D : Finset ℕ} (hE : E₀ ⊆ E)
    (hE' : E₀ ⊆ E') (hD : E₀ ⊆ D) (hDeq : E ∩ E' = D) {x : H} (hx : x ∈ 𝔖.L E') :
    (𝔖.Lsub E hE).starProjection x = (𝔖.Lsub D hD).starProjection x :=
  closure_minimal (fun _ hv ↦ 𝔖.starProjection_eq_of_mem_S hd hE hE' hD hDeq hv)
    (isClosed_eq (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _)) hx

/-- **Corollary CS (5.1), first half:** `P_E P_{E'} = P_{E ∩ E'}`. -/
theorem corollaryCS_left (hd : Dense a) {E E' D : Finset ℕ} (hE : E₀ ⊆ E) (hE' : E₀ ⊆ E')
    (hD : E₀ ⊆ D) (hDeq : E ∩ E' = D) :
    (𝔖.Lsub E hE).starProjection ∘L (𝔖.Lsub E' hE').starProjection =
      (𝔖.Lsub D hD).starProjection := by
  have hle : 𝔖.Lsub D hD ≤ 𝔖.Lsub E' hE' := fun x hx ↦
    𝔖.L_mono (hDeq ▸ Finset.inter_subset_right) hx
  ext x
  rw [ContinuousLinearMap.comp_apply, 𝔖.starProjection_eq_of_mem_L hd hE hE' hD hDeq
    ((𝔖.Lsub E' hE').starProjection_apply_mem x), ← ContinuousLinearMap.comp_apply,
    Submodule.starProjection_comp_starProjection_of_le hle]

/-- **Corollary CS (5.1):** `P_E P_{E'} = P_{E ∩ E'} = P_{E'} P_E`. -/
theorem corollaryCS (hd : Dense a) {E E' D : Finset ℕ} (hE : E₀ ⊆ E) (hE' : E₀ ⊆ E')
    (hD : E₀ ⊆ D) (hDeq : E ∩ E' = D) :
    (𝔖.Lsub E hE).starProjection ∘L (𝔖.Lsub E' hE').starProjection =
        (𝔖.Lsub D hD).starProjection ∧
      (𝔖.Lsub E' hE').starProjection ∘L (𝔖.Lsub E hE).starProjection =
        (𝔖.Lsub D hD).starProjection :=
  ⟨𝔖.corollaryCS_left hd hE hE' hD hDeq,
    𝔖.corollaryCS_left hd hE' hE hD ((Finset.inter_comm E' E).trans hDeq)⟩

end SymmetricSystem

end OnbCohen
