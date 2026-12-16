import OnbCohen.HS.Strata
import OnbCohen.HS.LevelFamN

/-!
# L13: the strata families are in `N`, with the support of `H` (Push H3d2, item C, part 2)

## Main results
* The formulas `leMemBF`, `isStgBF`, `ltMemBF`, `leFamBF`, `ltFamBF` of `LeMem`, `IsStg`,
  `LtMem`, `LeFamP`, `LtFamP` (any transitive `N`; the only parameter is `F = levFam`).
* `leSet_mem_modelNOf`, `ltSet_mem_modelNOf`, `leFam_mem_modelNOf`, `ltFam_mem_modelNOf`.
* `hasSupp_leFam`, `hasSupp_ltFam`: both families have the support of `H`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen OnbCohen.Hilbert

/-! ### The formulas -/

/-- The formula of `LeMem`, variables `(F, β, y)`. -/
def leMemBF : Lset.BoundedFormula Empty 3 :=
  ∃' ∃' (reindex pairPairInBF (Fin.rev ∘ ![3, 1, 0, 2]) ⊓ memA 4 0)

/-- The formula of `IsStg`, variables `(F, β)`. -/
def isStgBF : Lset.BoundedFormula Empty 2 :=
  ∃' ∃' (reindex pairPairInBF (Fin.rev ∘ ![3, 1, 0, 2]))

/-- The formula of `LtMem`, variables `(F, α, y)`. -/
def ltMemBF : Lset.BoundedFormula Empty 3 :=
  (∃' ∃' ∃' (reindex isEmptyBF (Fin.rev ∘ ![2]) ⊓ (reindex isEmptyBF (Fin.rev ∘ ![1]) ⊓
    (reindex pairPairInBF (Fin.rev ∘ ![2, 1, 0, 3]) ⊓ memA 5 0)))) ⊔
  exMemBF 1 (reindex leMemBF (Fin.rev ∘ ![1, 0, 3] ∘ Fin.rev))

/-- The formula of `LeFamP`, variables `(z, F)`. -/
def leFamBF : Lset.BoundedFormula Empty 2 :=
  ∃' ∃' (isPairA 2 1 0 ⊓ (reindex isStgBF (Fin.rev ∘ ![3, 1] ∘ Fin.rev) ⊓
    ∀' ((memA 0 1).iff (reindex leMemBF (Fin.rev ∘ ![4, 2, 0] ∘ Fin.rev)))))

/-- The formula of `LtFamP`, variables `(z, F)`. -/
def ltFamBF : Lset.BoundedFormula Empty 2 :=
  ∃' ∃' (isPairA 2 1 0 ⊓ (reindex isStgBF (Fin.rev ∘ ![3, 1] ∘ Fin.rev) ⊓
    ∀' ((memA 0 1).iff (reindex ltMemBF (Fin.rev ∘ ![4, 2, 0] ∘ Fin.rev)))))

section Formula

variable {N : ZFSet.{0}} (hN : N.IsTransitive)
include hN

/-- The components of an element `((a, c), s)` of `F ∈ N`. -/
theorem pp_mem_N {F a c s : ZFSet.{0}} (hF : F ∈ N)
    (h : ZFSet.pair (ZFSet.pair a c) s ∈ F) : a ∈ N ∧ c ∈ N ∧ s ∈ N := by
  have h1 := mem_of_pair_mem_N hN (hN.mem_trans h hF)
  have h2 := mem_of_pair_mem_N hN h1.1
  exact ⟨h2.1, h2.2, h1.2⟩

theorem leMem_mem_N {F β y : ZFSet.{0}} (hF : F ∈ N) (h : LeMem F β y) : y ∈ N := by
  obtain ⟨c, s, hs, hy⟩ := h
  exact hN.mem_trans hy (pp_mem_N hN hF hs).2.2

theorem ltMem_mem_N {F α y : ZFSet.{0}} (hF : F ∈ N) (h : LtMem F α y) : y ∈ N := by
  rcases h with ⟨o, c, s, -, -, hs, hy⟩ | ⟨β, -, h⟩
  · exact hN.mem_trans hy (pp_mem_N hN hF hs).2.2
  · exact leMem_mem_N hN hF h

theorem defBy_leMemBF : DefBy N leMemBF fun v ↦ LeMem (v 0) (v 1) (v 2) := by
  have h := ((DefBy.pairPairIn hN (3 : Fin 5) 1 0 2).and (DefBy.mem 4 0)).ex.ex
  refine h.of_iff fun v hv ↦ ?_
  constructor
  · rintro ⟨c, -, s, -, hF, hy⟩
    exact ⟨c, s, hF, hy⟩
  · rintro ⟨c, s, hF, hy⟩
    have hm := pp_mem_N hN (hv 0) hF
    exact ⟨c, hm.2.1, s, hm.2.2, hF, hy⟩

theorem defBy_isStgBF : DefBy N isStgBF fun v ↦ IsStg (v 0) (v 1) := by
  have h := (DefBy.pairPairIn hN (3 : Fin 4) 1 0 2).ex.ex
  refine h.of_iff fun v hv ↦ ?_
  constructor
  · rintro ⟨c, -, s, -, hF⟩
    exact ⟨c, s, hF⟩
  · rintro ⟨c, s, hF⟩
    have hm := pp_mem_N hN (hv 0) hF
    exact ⟨c, hm.2.1, s, hm.2.2, hF⟩

theorem defBy_ltMemBF : DefBy N ltMemBF fun v ↦ LtMem (v 0) (v 1) (v 2) := by
  have h := (((DefBy.isEmpty hN (2 : Fin 6)).and ((DefBy.isEmpty hN (1 : Fin 6)).and
    ((DefBy.pairPairIn hN (2 : Fin 6) 1 0 3).and (DefBy.mem 5 0)))).ex.ex.ex).or
    (defBy_exMem hN (1 : Fin 3) ((defBy_leMemBF hN).subst ![1, 0, 3]))
  refine h.of_iff fun v hv ↦ or_congr ?_ Iff.rfl
  constructor
  · rintro ⟨o, -, c, -, s, -, ho, hc, hF, hy⟩
    exact ⟨o, c, s, ho, hc, hF, hy⟩
  · rintro ⟨o, c, s, ho, hc, hF, hy⟩
    have hm := pp_mem_N hN (hv 0) hF
    exact ⟨o, hm.1, c, hm.2.1, s, hm.2.2, ho, hc, hF, hy⟩

theorem defBy_leFamBF : DefBy N leFamBF fun v ↦ LeFamP (v 1) (v 0) := by
  have h := ((DefBy.isPair hN (2 : Fin 4) 1 0).and
    (((defBy_isStgBF hN).subst (k := 4) ![3, 1]).and
    (((DefBy.mem (N := N) (0 : Fin 5) 1).iff
      ((defBy_leMemBF hN).subst (k := 5) ![4, 2, 0])).all))).ex.ex
  refine h.of_iff fun v hv ↦ ?_
  constructor
  · rintro ⟨β, -, s, hs, e, hb, H⟩
    exact ⟨β, s, e, hb, fun y ↦ ⟨fun hy ↦ (H y (hN.mem_trans hy hs)).1 hy,
      fun hy ↦ (H y (leMem_mem_N hN (hv 1) hy)).2 hy⟩⟩
  · rintro ⟨β, s, e, hb, H⟩
    have hm := mem_of_pair_mem_N hN (show ZFSet.pair β s ∈ N by rw [← e]; exact hv 0)
    exact ⟨β, hm.1, s, hm.2, e, hb, fun y _ ↦ H y⟩

theorem defBy_ltFamBF : DefBy N ltFamBF fun v ↦ LtFamP (v 1) (v 0) := by
  have h := ((DefBy.isPair hN (2 : Fin 4) 1 0).and
    (((defBy_isStgBF hN).subst (k := 4) ![3, 1]).and
    (((DefBy.mem (N := N) (0 : Fin 5) 1).iff
      ((defBy_ltMemBF hN).subst (k := 5) ![4, 2, 0])).all))).ex.ex
  refine h.of_iff fun v hv ↦ ?_
  constructor
  · rintro ⟨α, -, s, hs, e, hb, H⟩
    exact ⟨α, s, e, hb, fun y ↦ ⟨fun hy ↦ (H y (hN.mem_trans hy hs)).1 hy,
      fun hy ↦ (H y (ltMem_mem_N hN (hv 1) hy)).2 hy⟩⟩
  · rintro ⟨α, s, e, hb, H⟩
    have hm := mem_of_pair_mem_N hN (show ZFSet.pair α s ∈ N by rw [← e]; exact hv 0)
    exact ⟨α, hm.1, s, hm.2, e, hb, fun y _ ↦ H y⟩

end Formula

/-! ### The sets are in `N` -/

section Model

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)} {Hd : S}

theorem leSet_mem_modelNOf (hS : HSHull S) (hG : IsGenericM S G)
    (hH1 : hsData.IsName Hd.1) (hH2 : hsData.HS Hd.1) {β : Stage} (hβ : StIn S β) :
    leSet S G Hd β ∈ modelNOf S G := by
  have hN : (modelNOf S G).IsTransitive := isTransitive_modelNOf
  have hF := levFam_mem_modelNOf hS hG hH1 hH2
  have hβ' := ordZ_mem_modelNOf hS hG hβ
  exact mem_of_defBy_bound hN (NOf_ZF hG hS.omega_mem) ((defBy_leMemBF hN).subst ![1, 2, 0])
    ![levFam S G Hd, ordZ β] (fun i ↦ by fin_cases i <;> assumption)
    (hval_mem_modelNOf hH1 hH2) (fun z hz ↦ leSet_subset hz) fun z ↦ (leMem_iff hβ).symm

theorem ltSet_mem_modelNOf (hS : HSHull S) (hG : IsGenericM S G)
    (hH1 : hsData.IsName Hd.1) (hH2 : hsData.HS Hd.1) {α : Stage} (hα : StIn S α) :
    ltSet S G Hd α ∈ modelNOf S G := by
  have hN : (modelNOf S G).IsTransitive := isTransitive_modelNOf
  have hF := levFam_mem_modelNOf hS hG hH1 hH2
  have hα' := ordZ_mem_modelNOf hS hG hα
  exact mem_of_defBy_bound hN (NOf_ZF hG hS.omega_mem) ((defBy_ltMemBF hN).subst ![1, 2, 0])
    ![levFam S G Hd, ordZ α] (fun i ↦ by fin_cases i <;> assumption)
    (hval_mem_modelNOf hH1 hH2) (fun z hz ↦ ltSet_subset hz)
    fun z ↦ (ltMem_iff hS hG hα).symm

/-- A set of `N` containing the ordinals of all stages of `S`. -/
theorem exists_stage_set (hS : HSHull S) (hG : IsGenericM S G) (Hd : S) :
    ∃ D ∈ modelNOf S G, ∀ β, StIn S β → ordZ β ∈ D := by
  obtain ⟨B, hBN, hB⟩ := exists_idx_bound hS hG Hd
  obtain ⟨D, hDN, hD⟩ := exists_pair_components isTransitive_modelNOf
    (NOf_ZF hG hS.omega_mem) hBN
  exact ⟨D, hDN, fun β hβ ↦ (hD _ _ (hB β hβ ∅)).1⟩

theorem leFam_mem_modelNOf (hS : HSHull S) (hG : IsGenericM S G)
    (hH1 : hsData.IsName Hd.1) (hH2 : hsData.HS Hd.1) : leFam S G Hd ∈ modelNOf S G := by
  have hN : (modelNOf S G).IsTransitive := isTransitive_modelNOf
  have hω := omega_mem_modelNOf hG hS.omega_mem
  have hZF := NOf_ZF hG hS.omega_mem
  have hF := levFam_mem_modelNOf hS hG hH1 hH2
  obtain ⟨D, hDN, hD⟩ := exists_stage_set hS hG Hd
  obtain ⟨P, hPN, hP⟩ := exists_powerset_superset hZF (hval_mem_modelNOf (G := G) hH1 hH2)
  refine mem_of_defBy_bound hN hZF (defBy_leFamBF hN) ![levFam S G Hd]
    (fun i ↦ by fin_cases i; exact hF) (prod_mem_of_ZF hN hω hZF hDN hPN) (fun z hz ↦ ?_)
    fun z ↦ leFamP_iff.symm
  obtain ⟨β, hβ, rfl⟩ := mem_leFam.1 hz
  exact ZFSet.mem_prod.2 ⟨_, hD β hβ, _,
    hP _ (leSet_mem_modelNOf hS hG hH1 hH2 hβ) fun y hy ↦ leSet_subset hy, rfl⟩

theorem ltFam_mem_modelNOf (hS : HSHull S) (hG : IsGenericM S G)
    (hH1 : hsData.IsName Hd.1) (hH2 : hsData.HS Hd.1) : ltFam S G Hd ∈ modelNOf S G := by
  have hN : (modelNOf S G).IsTransitive := isTransitive_modelNOf
  have hω := omega_mem_modelNOf hG hS.omega_mem
  have hZF := NOf_ZF hG hS.omega_mem
  have hF := levFam_mem_modelNOf hS hG hH1 hH2
  obtain ⟨D, hDN, hD⟩ := exists_stage_set hS hG Hd
  obtain ⟨P, hPN, hP⟩ := exists_powerset_superset hZF (hval_mem_modelNOf (G := G) hH1 hH2)
  refine mem_of_defBy_bound hN hZF (defBy_ltFamBF hN) ![levFam S G Hd]
    (fun i ↦ by fin_cases i; exact hF) (prod_mem_of_ZF hN hω hZF hDN hPN) (fun z hz ↦ ?_)
    fun z ↦ (ltFamP_iff hS hG).symm
  obtain ⟨α, hα, rfl⟩ := mem_ltFam.1 hz
  exact ZFSet.mem_prod.2 ⟨_, hD α hα, _,
    hP _ (ltSet_mem_modelNOf hS hG hH1 hH2 hα) fun y hy ↦ ltSet_subset hy, rfl⟩

/-! ### Supports -/

/-- **The family `β ↦ S_{≤β}` has the support of `H`.** -/
theorem hasSupp_leFam (hS : HSHull S) (hG : IsGenericM S G)
    (hH1 : hsData.IsName Hd.1) (hH2 : hsData.HS Hd.1) {e : Set Label}
    (he : HasSupp S G e (hval S G Hd.1)) : HasSupp S G e (leFam S G Hd) :=
  hasSupp_of_defBy hG (defBy_leFamBF isTransitive_modelNOf) ![levFam S G Hd]
    (fun i ↦ by fin_cases i; exact hasSupp_levFam hS hG hH1 hH2 he)
    (leFam_mem_modelNOf hS hG hH1 hH2) fun z ↦ leFamP_iff.symm

/-- **The family `α ↦ S_{<α}` has the support of `H`.** -/
theorem hasSupp_ltFam (hS : HSHull S) (hG : IsGenericM S G)
    (hH1 : hsData.IsName Hd.1) (hH2 : hsData.HS Hd.1) {e : Set Label}
    (he : HasSupp S G e (hval S G Hd.1)) : HasSupp S G e (ltFam S G Hd) :=
  hasSupp_of_defBy hG (defBy_ltFamBF isTransitive_modelNOf) ![levFam S G Hd]
    (fun i ↦ by fin_cases i; exact hasSupp_levFam hS hG hH1 hH2 he)
    (ltFam_mem_modelNOf hS hG hH1 hH2) fun z ↦ (ltFamP_iff hS hG).symm

end Model

end OnbCohen.HS
