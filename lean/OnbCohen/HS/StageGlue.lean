import OnbCohen.HS.StageCore
import OnbCohen.HS.Strata

/-!
# Glue between `hsCore`'s levels and the strata/level sets (Push H4c; audit H3 D3(i))

Connects the levels `HasSupp (lowLabels α ∪ {α} × E)` of `hsCore` (`HS/StageCore.lean`) to the
single-stage levels `levSet S G Xd α E` (`HS/LevelFam.lean`, for `E ≠ ∅`) and the strata
`ltSet S G Xd α`, `leSet S G Xd α` (`HS/Strata.lean`, for `E = ∅` and the union over `E`).

## Main results
* `hasSupp_low_union_iff`: for `E ≠ ∅`, support `lowLabels α ∪ {α} × E` equals support `{α} × E`.
* `hasSupp_lowLabels_iff_mem_ltSet`: for `y ∈ hval S G Xd.1`, support `lowLabels α` equals
  membership in `ltSet S G Xd α`.
* `hsCore_level_empty_iff`: level `∅` of `hsCore` is `ltSet S G Xd α` embedded in
  `HilbCompletion`.
* `hsCore_level_nonempty_iff`: for `E ≠ ∅`, level `E` of `hsCore` is `levSet S G Xd α E`
  embedded in `HilbCompletion`.
* `hsCore_exists_level_iff`: the union of the levels of `hsCore` is `leSet S G Xd α` embedded
  in `HilbCompletion`.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Hilbert

section Glue

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- For `E ≠ ∅` the level of the core is the single-stage level. -/
theorem hasSupp_low_union_iff (hS : HSHull S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    {E : Finset ℕ} (hE : E.Nonempty) {y : ZFSet.{0}} :
    HasSupp S G (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E : Set ℕ))) y ↔
      HasSupp S G (({α} : Set Stage) ×ˢ (E : Set ℕ)) y := by
  classical
  refine ⟨fun h ↦ ?_, fun h ↦ h.mono Set.subset_union_right⟩
  obtain ⟨σ, h1, h2, h3, h4⟩ := h
  obtain ⟨e, -, he⟩ := exists_finset_fix_le_sym σ h2
  let e' : Finset Label := (e.filter fun ℓ ↦ ℓ.1 < α) ∪ ({α} : Finset Stage) ×ˢ E
  have hfix : fix (e' : Set Label) ≤ hsData.sym σ.1 := by
    intro π hπ
    let τ : HPerm := fun β ↦ if β < α then 1 else π β
    let ρ : HPerm := fun β ↦ if β < α then π β else 1
    have hmul : π = τ * ρ := by
      funext β
      change π β = (if β < α then 1 else π β) * (if β < α then π β else 1)
      by_cases hβ : β < α <;> simp [hβ]
    have hτ : τ ∈ fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E : Set ℕ))) := by
      rw [mem_fix']
      rintro β n (hβ | ⟨hβ, hn⟩)
      · have hlt : β < α := hβ
        simp only [τ, hlt, ↓reduceIte]
        rfl
      · have heq : β = α := hβ
        subst heq
        simp only [τ, lt_irrefl, ↓reduceIte]
        exact mem_fix'.1 hπ β n (Finset.mem_coe.2
          (Finset.mem_union_right _ (Finset.mem_product.2 ⟨Finset.mem_singleton_self _, hn⟩)))
    have hρ : ρ ∈ fix (e : Set Label) := by
      rw [mem_fix']
      intro β n hβn
      by_cases hβ : β < α
      · simp only [ρ, hβ, ↓reduceIte]
        exact mem_fix'.1 hπ β n (Finset.mem_coe.2
          (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_coe.1 hβn, hβ⟩)))
      · simp only [ρ, hβ, ↓reduceIte]
        rfl
    rw [hmul]
    exact (hsData.sym σ.1).mul_mem (h4 hτ) (he hρ)
  have hsupp : HasSupp S G (e' : Set Label) y := ⟨σ, h1, h2, h3, hfix⟩
  refine hsupp.collapse_of hS hG e'.finite_toSet hα hE fun ℓ hℓ ↦ ?_
  rcases Finset.mem_union.1 (Finset.mem_coe.1 hℓ) with h | h
  · exact Or.inl (Finset.mem_filter.1 h).2
  · obtain ⟨h1', h2'⟩ := Finset.mem_product.1 h
    exact Or.inr ⟨Finset.mem_singleton.1 h1', h2'⟩

/-- For `E = ∅` it is the stratum `S_{<α}`. -/
theorem hasSupp_lowLabels_iff_mem_ltSet (_hS : HSHull S) (_hG : IsGenericM S G) {Xd : S}
    {α : Stage} (_hα : StIn S α) {y : ZFSet.{0}} (hy : y ∈ hval S G Xd.1) :
    HasSupp S G (lowLabels α) y ↔ y ∈ ltSet S G Xd α := by
  rw [ltSet, ZFSet.mem_sep, and_iff_right hy]
  constructor
  · rintro ⟨σ, h1, h2, h3, h4⟩
    obtain ⟨E, -, hlt, hE⟩ := exists_finset_fix_le_sym_of_lowFix σ h2 h4
    exact ⟨E, hlt, σ, h1, h2, h3, hE⟩
  · rintro ⟨E, hlt, hE⟩
    exact hE.mono fun ℓ hℓ ↦ hlt ℓ (Finset.mem_coe.1 hℓ)

/-- Level `∅` of `hsCore` is the stratum `ltSet S G Xd α` embedded in `HilbCompletion`. -/
theorem hsCore_level_empty_iff (hS : HSHull2 S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}}
    (hHd : Hd ∈ S ∧ hsData.IsName Hd ∧ hsData.HS Hd) (hHdv : hval S G Hd = h) {E₀ : Finset ℕ}
    (hE₀ : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E₀ : Set ℕ))) ≤ hsData.sym Hd)
    (Xd : S) (hXd : hval S G Xd.1 = ipsX h)
    (v : HilbCompletion (modelNOf S G) h hh) :
    v ∈ level (hsCore hS hG hα hh hHd hHdv hE₀).Gr (hsCore hS hG hα hh hHd hHdv hE₀).vHS
        (hsCore hS hG hα hh hHd hHdv hE₀).vval ∅ ↔
      ∃ y : Vec h, v = embed hh y ∧ y.1 ∈ ltSet S G Xd α := by
  rw [hsCore_level_iff hS hG hα hh hHd hHdv hE₀ ∅ v]
  refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
  have hunion : lowLabels α ∪ (({α} : Set Stage) ×ˢ ((∅ : Finset ℕ) : Set ℕ)) = lowLabels α := by
    simp
  rw [hunion]
  exact hasSupp_lowLabels_iff_mem_ltSet hS.toHSHull hG hα (hXd.symm ▸ y.2)

/-- For `E ≠ ∅`, level `E` of `hsCore` is the single-stage level `levSet S G Xd α E` embedded in
`HilbCompletion`. -/
theorem hsCore_level_nonempty_iff (hS : HSHull2 S) (hG : IsGenericM S G) {α : Stage}
    (hα : StIn S α) {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}}
    (hHd : Hd ∈ S ∧ hsData.IsName Hd ∧ hsData.HS Hd) (hHdv : hval S G Hd = h) {E₀ : Finset ℕ}
    (hE₀ : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E₀ : Set ℕ))) ≤ hsData.sym Hd)
    (Xd : S) (hXd : hval S G Xd.1 = ipsX h) {E : Finset ℕ} (hE : E.Nonempty)
    (v : HilbCompletion (modelNOf S G) h hh) :
    v ∈ level (hsCore hS hG hα hh hHd hHdv hE₀).Gr (hsCore hS hG hα hh hHd hHdv hE₀).vHS
        (hsCore hS hG hα hh hHd hHdv hE₀).vval E ↔
      ∃ y : Vec h, v = embed hh y ∧ y.1 ∈ levSet S G Xd α E := by
  rw [hsCore_level_iff hS hG hα hh hHd hHdv hE₀ E v]
  refine exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
  rw [hasSupp_low_union_iff hS.toHSHull hG hα hE, mem_levSet, and_iff_right (hXd.symm ▸ y.2)]

/-- The union of all levels of `hsCore` at stage `α` is the stratum `leSet S G Xd α` embedded in
`HilbCompletion`. -/
theorem hsCore_exists_level_iff (hS : HSHull2 S) (hG : IsGenericM S G) {α : Stage}
    (hα : StIn S α) {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}}
    (hHd : Hd ∈ S ∧ hsData.IsName Hd ∧ hsData.HS Hd) (hHdv : hval S G Hd = h) {E₀ : Finset ℕ}
    (hE₀ : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E₀ : Set ℕ))) ≤ hsData.sym Hd)
    (Xd : S) (hXd : hval S G Xd.1 = ipsX h)
    (v : HilbCompletion (modelNOf S G) h hh) :
    (∃ E, v ∈ level (hsCore hS hG hα hh hHd hHdv hE₀).Gr (hsCore hS hG hα hh hHd hHdv hE₀).vHS
        (hsCore hS hG hα hh hHd hHdv hE₀).vval E) ↔
      ∃ y : Vec h, v = embed hh y ∧ y.1 ∈ leSet S G Xd α := by
  constructor
  · rintro ⟨E, hEv⟩
    rcases E.eq_empty_or_nonempty with rfl | hne
    · obtain ⟨y, rfl, hy⟩ := (hsCore_level_empty_iff hS hG hα hh hHd hHdv hE₀ Xd hXd v).1 hEv
      exact ⟨y, rfl, ltSet_subset_leSet hS.toHSHull hG hα hy⟩
    · obtain ⟨y, rfl, hy⟩ :=
        (hsCore_level_nonempty_iff hS hG hα hh hHd hHdv hE₀ Xd hXd hne v).1 hEv
      exact ⟨y, rfl, leSet_eq_iUnion.2 ⟨E, hy⟩⟩
  · rintro ⟨y, rfl, hy⟩
    obtain ⟨E, hE⟩ := leSet_eq_iUnion.1 hy
    refine ⟨E, (hsCore_level_iff hS hG hα hh hHd hHdv hE₀ E _).2
      ⟨y, rfl, (mem_levSet.1 hE).2.mono Set.subset_union_right⟩⟩

end Glue

end OnbCohen.HS
