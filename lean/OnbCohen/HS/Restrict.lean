import OnbCohen.HS.TailDrop

/-!
# L4: restriction to `(α, E)` (Push H3a, checkpoint 1)

Design `hs-design.md` §4, L4 (= Note Lemma 4.5; the staged analogue of `Cohen/Restrict.lean`'s
`frc_restrict`). A V-level statement about `hsData.Frc`, proved from L3 (`frc_restrictLT`) at
`Order.succ α`, F1 (`frc_actName_iff`), and a stage-`α` fresh-row mover in `stagePermFix α E`.

## Main results
* `exists_stagePermFix_compatible`: for conditions `p`, `c` with stages `≤ α` and
  `p↾(α, E) ⊆ c`, there is `π ∈ stagePermFix α E` making `p` and `π • c` compatible.
* `frc_restrictAt`: **L4.** If every parameter name is fixed by
  `fix (lowLabels α ∪ ({α} ×ˢ (E : Set ℕ)))` and `code p ⊩ φ`, then `code (p↾(α, E)) ⊩ φ`.
* `frc_restrictAt_of_fix`: the same when each parameter is fixed by `fix e` for some set `e` of
  labels with `∀ ℓ ∈ e, ℓ.1 < α ∨ (ℓ.1 = α ∧ ℓ.2 ∈ E)`.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData

/-- **Stage-`α` fresh-row mover (the combinatorial core of L4).** If `p` and `c` use only stages
`≤ α` and `p↾(α, E) ⊆ c`, some `π ∈ stagePermFix α E` makes `p` and `π • c` compatible. -/
theorem exists_stagePermFix_compatible {α : Stage} (E : Finset ℕ) {p c : HCond}
    (hp : ∀ β ∈ p.supp, β ≤ α) (hc : ∀ β ∈ c.supp, β ≤ α) (hsub : p.restrictAt α E ⊆ c) :
    ∃ π ∈ stagePermFix α (E : Set ℕ), HCond.Compatible p (π • c) := by
  classical
  obtain ⟨σ, hσE, hdisj⟩ :=
    exists_perm_fix_fresh E (c.rows α \ E) (p.rows α) fun _ hn ↦ (Finset.mem_sdiff.1 hn).2
  refine ⟨single α σ, single_mem_stagePermFix_of_mem_fix hσE, ?_⟩
  have hπ : single α σ ∈ stagePerm α := single_mem_stagePerm α σ
  rintro ⟨β, n, k⟩ v w hv hw
  rw [HCond.smul_apply_of_mem_stagePerm hπ hc] at hw
  have hβα : β ≤ α := hp β (HCond.mem_supp_of_apply hv)
  rcases hβα.lt_or_eq with hlt | rfl
  · rw [single_apply_of_ne hlt.ne] at hw
    have hres : p.restrictAt α E (β, n, k) = some v := by
      rwa [HCond.restrictAt_apply_of_lt p E hlt]
    exact Option.some_injective _ ((hsub _ _ hres).symm.trans hw)
  · rw [single_apply_self] at hw
    have hn_p : n ∈ p.rows β := HCond.mem_rows_of_apply hv
    have hm_c : σ⁻¹ n ∈ c.rows β := HCond.mem_rows_of_apply hw
    by_cases hE : σ⁻¹ n ∈ E
    · have hfix : σ (σ⁻¹ n) = σ⁻¹ n := hσE _ hE
      rw [perm_apply_inv] at hfix
      have hnE : n ∈ E := hfix ▸ hE
      have hres : p.restrictAt β E (β, n, k) = some v := by
        rwa [HCond.restrictAt_apply_self p β hnE]
      rw [← hfix] at hw
      exact Option.some_injective _ ((hsub _ _ hres).symm.trans hw)
    · have hmem : n ∈ (c.rows β \ E).image σ :=
        Finset.mem_image.2 ⟨σ⁻¹ n, Finset.mem_sdiff.2 ⟨hm_c, hE⟩, perm_apply_inv σ n⟩
      exact absurd hn_p (Finset.disjoint_left.1 hdisj hmem)

/-- `p↾(α, E)` is unchanged by cutting above `α`. -/
lemma restrictAt_restrictLT_of_gt (p : HCond) {α γ : Stage} (hαγ : α < γ) (E : Finset ℕ) :
    (p.restrictLT γ).restrictAt α E = p.restrictAt α E := by
  rw [HCond.restrictAt, HCond.restrictLT, HCond.filter_filter]
  refine HCond.filter_congr p fun β n ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rcases h with hlt | ⟨rfl, _⟩
  · exact hlt.trans hαγ
  · exact hαγ

/-- **L4, restriction to `(α, E)`.** For names `v`, `xs` literally fixed by
`fix (lowLabels α ∪ ({α} ×ˢ (E : Set ℕ)))`: if `code p ⊩ φ[v, xs]`, then
`code (p↾(α, E)) ⊩ φ[v, xs]`. -/
theorem frc_restrictAt {ι : Type*} {n : ℕ} {p : HCond} {α : Stage} {E : Finset ℕ}
    {φ : Lset.BoundedFormula ι n} {v : ι → ZFSet.{0}} {xs : Fin n → ZFSet.{0}}
    (hv : ∀ a, hsData.IsName (v a)) (hxs : ∀ i, hsData.IsName (xs i))
    (hv_fix : ∀ a, fix (lowLabels α ∪ ({α} ×ˢ (E : Set ℕ))) ≤ hsData.sym (v a))
    (hxs_fix : ∀ i, fix (lowLabels α ∪ ({α} ×ˢ (E : Set ℕ))) ≤ hsData.sym (xs i))
    (hp : hsData.Frc (code p) φ v xs) :
    hsData.Frc (code (p.restrictAt α E)) φ v xs := by
  obtain ⟨γ, hαγ, hγ⟩ := exists_succ_stage α
  have htail : tailPerm γ ≤ fix (lowLabels α ∪ ({α} ×ˢ (E : Set ℕ))) :=
    tailPerm_le_fix fun ℓ hℓ ↦ by
      rcases hℓ with hlt | ⟨h1, _⟩
      · exact lt_trans hlt hαγ
      · exact h1 ▸ hαγ
  have hstage : stagePermFix α (E : Set ℕ) ≤ fix (lowLabels α ∪ ({α} ×ˢ (E : Set ℕ))) :=
    stagePermFix_le_fix fun m hm ↦ by
      rcases hm with hlt | ⟨_, hmE⟩
      · exact absurd hlt (lt_irrefl α)
      · exact hmE
  have hv_tail : ∀ a, tailPerm γ ≤ hsData.sym (v a) := fun a ↦ htail.trans (hv_fix a)
  have hxs_tail : ∀ i, tailPerm γ ≤ hsData.sym (xs i) := fun i ↦ htail.trans (hxs_fix i)
  let p' : HCond := p.restrictLT γ
  have hp' : hsData.Frc (code p') φ v xs := frc_restrictLT hv hxs hv_tail hxs_tail hp
  have hp'_supp : ∀ β ∈ p'.supp, β ≤ α :=
    fun β hβ ↦ hγ β (HCond.supp_restrictLT_lt p γ β hβ)
  by_contra hnot
  have hnd : ¬ hsData.DenseBelow (fun r ↦ hsData.Frc r φ v xs) (code (p.restrictAt α E)) :=
    fun hd ↦ hnot (hsData.frc_of_denseBelow (code_mem_hsP _) φ v xs hd)
  simp only [SymForcingData.DenseBelow, not_forall, not_exists, not_and] at hnd
  obtain ⟨q, hqP, hqle, hqnot⟩ := hnd
  obtain ⟨c, rfl⟩ := mem_hsP.1 hqP
  have hce : p.restrictAt α E ⊆ c := le_code_iff.1 hqle
  have hc_not : hsData.Frc (code c) φ.not v xs := by
    rw [SymForcingData.frc_not]
    exact fun r hr hrc ↦ hqnot r hr hrc
  let c' : HCond := c.restrictLT γ
  have hc'_not : hsData.Frc (code c') φ.not v xs := frc_restrictLT hv hxs hv_tail hxs_tail hc_not
  have hc'_supp : ∀ β ∈ c'.supp, β ≤ α :=
    fun β hβ ↦ hγ β (HCond.supp_restrictLT_lt c γ β hβ)
  have hsub : p'.restrictAt α E ⊆ c' := by
    rw [restrictAt_restrictLT_of_gt p hαγ E]
    have hres_eq : (p.restrictAt α E).restrictLT γ = p.restrictAt α E :=
      HCond.restrictLT_eq_self fun β hβ ↦ lt_of_le_of_lt (HCond.supp_restrictAt_le p α E β hβ) hαγ
    rw [← hres_eq]
    exact HCond.restrictLT_mono hce γ
  obtain ⟨π, hπ, hcompat⟩ := exists_stagePermFix_compatible E hp'_supp hc'_supp hsub
  have hπ_not : hsData.Frc (code (π • c')) φ.not v xs := by
    have h1 := (hsData.frc_actName_iff π (code_mem_hsP c') φ.not hv hxs).1 hc'_not
    have hv_eq : hsData.actName π ∘ v = v :=
      funext fun a ↦ (hsData.mem_sym π _).1 (hv_fix a (hstage hπ))
    have hxs_eq : hsData.actName π ∘ xs = xs :=
      funext fun i ↦ (hsData.mem_sym π _).1 (hxs_fix i (hstage hπ))
    simpa only [hsData_act, hact_code, hv_eq, hxs_eq] using h1
  let r : HCond := p' ∪ (π • c')
  have hr_phi : hsData.Frc (code r) φ v xs :=
    hsData.frc_mono (code_mem_hsP p') (code_mem_hsP r)
      (le_code_iff.2 (HCond.subset_union_left p' (π • c'))) φ v xs hp'
  have hr_not : hsData.Frc (code r) φ.not v xs :=
    hsData.frc_mono (code_mem_hsP (π • c')) (code_mem_hsP r)
      (le_code_iff.2 (HCond.subset_union_right hcompat)) φ.not v xs hπ_not
  exact hsData.not_frc_and_frc_not (code_mem_hsP r) φ v xs ⟨hr_phi, hr_not⟩

/-- **L4 with supports.** If each parameter name is fixed by `fix e` for a set `e` of labels
whose stages are `< α` or at stage `α` with row in `E`, and `code p ⊩ φ`, then
`code (p↾(α, E)) ⊩ φ`. -/
theorem frc_restrictAt_of_fix {ι : Type*} {n : ℕ} {p : HCond} {α : Stage} {E : Finset ℕ}
    {φ : Lset.BoundedFormula ι n} {v : ι → ZFSet.{0}} {xs : Fin n → ZFSet.{0}}
    (hv : ∀ a, hsData.IsName (v a)) (hxs : ∀ i, hsData.IsName (xs i))
    (hv_fix : ∀ a, ∃ e : Set Label,
      (∀ ℓ ∈ e, ℓ.1 < α ∨ (ℓ.1 = α ∧ ℓ.2 ∈ E)) ∧ fix e ≤ hsData.sym (v a))
    (hxs_fix : ∀ i, ∃ e : Set Label,
      (∀ ℓ ∈ e, ℓ.1 < α ∨ (ℓ.1 = α ∧ ℓ.2 ∈ E)) ∧ fix e ≤ hsData.sym (xs i))
    (hp : hsData.Frc (code p) φ v xs) :
    hsData.Frc (code (p.restrictAt α E)) φ v xs := by
  have sub_of : ∀ {e : Set Label}, (∀ ℓ ∈ e, ℓ.1 < α ∨ (ℓ.1 = α ∧ ℓ.2 ∈ E)) →
      e ⊆ lowLabels α ∪ ({α} ×ˢ (E : Set ℕ)) := fun he ℓ hℓ ↦ by
    rcases he ℓ hℓ with hlt | ⟨h1, h2⟩
    · exact Or.inl hlt
    · exact Or.inr ⟨h1, h2⟩
  exact frc_restrictAt hv hxs
    (fun a ↦ let ⟨_, he, h⟩ := hv_fix a; (fix_anti (sub_of he)).trans h)
    (fun i ↦ let ⟨_, he, h⟩ := hxs_fix i; (fix_anti (sub_of he)).trans h) hp

end OnbCohen.HS
