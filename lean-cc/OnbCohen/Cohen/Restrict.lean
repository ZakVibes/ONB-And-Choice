import OnbCohen.Cohen.Group

/-!
# V-level restriction lemma F2 (`forces_restrict`)

Push 22 (Stage 4 design §4 row `forces_restrict`, audit O12 §6).

## Main results
* `exists_perm_fix_compatible`: for `p.restrict E ⊆ c`, there is `π ∈ fix E` moving `c.rows \ E`
  to fresh rows above `E ∪ p.rows`, making `p` and `π • c` compatible.
* `frc_restrict`: **V-level F2.** If `v` and `xs` are names literally fixed by `fix E` and
  `code p ⊩ φ[v, xs]`, then `code (p.restrict E) ⊩ φ[v, xs]`.
* `frc_restrict_of_fixed_GrS`: same conclusion when `v` and `xs` are HS names fixed by
  `GrS S ∩ fix E` (for `CohenHull3 S`, combining A6 with `frc_restrict`).
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.Cohen

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData

/-- For `p.restrict E ⊆ c`, some `π ∈ fix E` makes `π • c` compatible with `p` (by moving
`c.rows \ E` to fresh rows above `E ∪ p.rows`). -/
theorem exists_perm_fix_compatible (E : Finset ℕ) {p c : Cond Bool} (hc : p.restrict E ⊆ c) :
    ∃ π ∈ fix E, Cond.Compatible p (π • c) := by
  classical
  let M : ℕ := (E ∪ p.rows).sup id + 1
  have hM_gt : ∀ n ∈ E ∪ p.rows, n < M := fun n hn ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
  obtain ⟨π, hπE, hπ⟩ := exists_perm_fix_extend E (c.rows \ E) (fun k ↦ M + k)
    (fun k₁ _ k₂ _ h ↦ Nat.add_left_cancel h)
    (fun γ hγ ↦ (Finset.mem_sdiff.1 hγ).2)
    (fun γ _ hE ↦ Nat.not_lt_of_ge (Nat.le_add_right M γ) (hM_gt _ (Finset.mem_union_left _ hE)))
  refine ⟨π, hπE, ?_⟩
  rintro ⟨n, m⟩ b b' hpb hcb'
  rw [Cond.smul_apply] at hcb'
  have hn_p : n ∈ p.rows := Cond.mem_rows_of_apply hpb
  have hinv_c : π⁻¹ n ∈ c.rows := Cond.mem_rows_of_apply hcb'
  by_cases hE : π⁻¹ n ∈ E
  · have h1 : π (π⁻¹ n) = π⁻¹ n := hπE _ hE
    rw [perm_apply_inv] at h1
    have hnE : n ∈ E := h1 ▸ hE
    have hres : p.restrict E (n, m) = some b := by simpa [Cond.restrict_apply, hnE] using hpb
    have hcn := hc (n, m) b hres
    rw [← h1] at hcb'
    exact Option.some_injective _ (hcn.symm.trans hcb')
  · have hmem : π⁻¹ n ∈ c.rows \ E := Finset.mem_sdiff.2 ⟨hinv_c, hE⟩
    have h2 := hπ _ hmem
    rw [perm_apply_inv] at h2
    have hlt := hM_gt n (Finset.mem_union_right _ hn_p)
    omega

/-- **V-level F2 (restriction lemma).** For `p : Cond Bool`, finite `E`, an `Lset`-formula `φ`
and
names `v`, `xs` literally fixed by every `π ∈ fix E`: if `code p ⊩ φ[v, xs]`, then
`code (p.restrict E) ⊩ φ[v, xs]`. -/
theorem frc_restrict {α : Type*} {n : ℕ} {p : Cond Bool} {E : Finset ℕ}
    {φ : Lset.BoundedFormula α n} {v : α → ZFSet.{0}} {xs : Fin n → ZFSet.{0}}
    (hv : ∀ a, cohenData.IsName (v a)) (hxs : ∀ i, cohenData.IsName (xs i))
    (hv_fix : ∀ a, fix E ≤ cohenData.sym (v a))
    (hxs_fix : ∀ i, fix E ≤ cohenData.sym (xs i))
    (hp : cohenData.Frc (code p) φ v xs) :
    cohenData.Frc (code (p.restrict E)) φ v xs := by
  by_contra hnot
  have hnd : ¬ cohenData.DenseBelow (fun r ↦ cohenData.Frc r φ v xs) (code (p.restrict E)) :=
    fun hd ↦ hnot (cohenData.frc_of_denseBelow (code_mem_cohenP _) φ v xs hd)
  simp only [SymForcingData.DenseBelow, not_forall, not_exists, not_and] at hnd
  obtain ⟨q, hqP, hqle, hqnot⟩ := hnd
  obtain ⟨c, rfl⟩ := mem_cohenP.1 hqP
  have hce : p.restrict E ⊆ c := le_code_iff.1 hqle
  have hc_not : cohenData.Frc (code c) φ.not v xs := by
    rw [SymForcingData.frc_not]
    exact fun r hr hrc ↦ hqnot r hr hrc
  obtain ⟨π, hπE, hcompat⟩ := exists_perm_fix_compatible E hce
  have hπ_not : cohenData.Frc (code (π • c)) φ.not v xs := by
    have h1 := (cohenData.frc_actName_iff π (code_mem_cohenP c) φ.not hv hxs).1 hc_not
    have hv_eq : cohenData.actName π ∘ v = v :=
      funext fun a ↦ (cohenData.mem_sym π _).1 (hv_fix a hπE)
    have hxs_eq : cohenData.actName π ∘ xs = xs :=
      funext fun i ↦ (cohenData.mem_sym π _).1 (hxs_fix i hπE)
    simpa only [cohenData_act, cact_code, hv_eq, hxs_eq] using h1
  let r : Cond Bool := p ∪ (π • c)
  have hr_phi : cohenData.Frc (code r) φ v xs :=
    cohenData.frc_mono (code_mem_cohenP p) (code_mem_cohenP r)
      (le_code_iff.2 (Cond.subset_union_left p (π • c))) φ v xs hp
  have hr_not : cohenData.Frc (code r) φ.not v xs :=
    cohenData.frc_mono (code_mem_cohenP (π • c)) (code_mem_cohenP r)
      (le_code_iff.2 (Cond.subset_union_right hcompat)) φ.not v xs hπ_not
  exact cohenData.not_frc_and_frc_not (code_mem_cohenP r) φ v xs ⟨hr_phi, hr_not⟩

/-- **V-level F2 for HS names fixed by `GrS S ∩ fix E`** (combining A6 with `frc_restrict`). -/
theorem frc_restrict_of_fixed_GrS
    {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} (hS : CohenHull3 S)
    {α : Type*} {n : ℕ} {p : Cond Bool} {E : Finset ℕ}
    {φ : Lset.BoundedFormula α n} {v : α → ZFSet.{0}} {xs : Fin n → ZFSet.{0}}
    (hv : ∀ a, cohenData.IsName (v a) ∧ cohenData.HS (v a))
    (hxs : ∀ i, cohenData.IsName (xs i) ∧ cohenData.HS (xs i))
    (hv_fix : ∀ a, ∀ π, π ∈ fix E → π ∈ GrS S → cohenData.actName π (v a) = v a)
    (hxs_fix : ∀ i, ∀ π, π ∈ fix E → π ∈ GrS S → cohenData.actName π (xs i) = xs i)
    (hp : cohenData.Frc (code p) φ v xs) :
    cohenData.Frc (code (p.restrict E)) φ v xs :=
  frc_restrict (fun a ↦ (hv a).1) (fun i ↦ (hxs i).1)
    (fun a ↦ (fixed_GrS_iff_of_hs hS (hv a).2).1 (hv_fix a))
    (fun i ↦ (fixed_GrS_iff_of_hs hS (hxs i).2).1 (hxs_fix i)) hp

end OnbCohen.Cohen
