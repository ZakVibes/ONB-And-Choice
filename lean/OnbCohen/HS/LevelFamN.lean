import OnbCohen.HS.LevelFam
import OnbCohen.HS.DefFam

/-!
# L13: the families of levels are in `N`, with the support of `H` (Push H3d2, item B, part 2)

## Main results
* The formulas `idxKBF`, `ordMemBF`, `idxBF`, `famBF`, `ordBF` of `IdxK`, `OrdMem`, `IdxP`,
  `FamP`, `OrdP`.
* `levSet_mem_modelNOf`, `levOrd_mem_modelNOf`, `levIdx_mem_modelNOf`, `levFam_mem_modelNOf`,
  `levOrdFam_mem_modelNOf`.
* `hasSupp_levIdx` (support `∅`), `hasSupp_levFam`, `hasSupp_levOrdFam` (the support of `H`).
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen OnbCohen.Hilbert

/-! ### The formulas -/

/-- The formula of `IdxK`, variables `(Ev, lt, α, c)`. -/
def idxKBF : Lset.BoundedFormula Empty 4 :=
  ∃' ∃' ∃' (reindex isIncTupBF (Fin.rev ∘ ![4, 6, 2] ∘ Fin.rev) ⊓ tripInBF 5 2 1 0 3)

/-- The formula of `OrdMem`, variables `(q, Hv, Ev, lt, wb, α, c)`. -/
def ordMemBF : Lset.BoundedFormula Empty 7 :=
  ∃' ∃' (isPairA 2 1 0 ⊓ (reindex levMemBF (Fin.rev ∘ ![3, 4, 5, 7, 8, 1] ∘ Fin.rev) ⊓
    (reindex levMemBF (Fin.rev ∘ ![3, 4, 5, 7, 8, 0] ∘ Fin.rev) ⊓
    reindex levLtBF (Fin.rev ∘ ![4, 5, 6, 7, 8, 1, 0] ∘ Fin.rev))))

/-- The formula of `IdxP`, variables `(p, Ev, lt)`. -/
def idxBF : Lset.BoundedFormula Empty 3 :=
  ∃' ∃' (isPairA 2 1 0 ⊓ reindex idxKBF (Fin.rev ∘ ![3, 4, 1, 0] ∘ Fin.rev))

/-- The formula of `FamP`, variables `(z, Hv, Ev, lt)`. -/
def famBF : Lset.BoundedFormula Empty 4 :=
  ∃' ∃' ∃' (pairPairEqBF 3 2 1 0 ⊓ (reindex idxKBF (Fin.rev ∘ ![5, 6, 2, 1] ∘ Fin.rev) ⊓
    ∀' ((memA 0 1).iff (reindex levMemBF (Fin.rev ∘ ![5, 6, 7, 3, 2, 0] ∘ Fin.rev)))))

/-- The formula of `OrdP`, variables `(z, Hv, Ev, lt, wb)`. -/
def ordBF : Lset.BoundedFormula Empty 5 :=
  ∃' ∃' ∃' (pairPairEqBF 3 2 1 0 ⊓ (reindex idxKBF (Fin.rev ∘ ![5, 6, 2, 1] ∘ Fin.rev) ⊓
    ∀' ((memA 0 1).iff (reindex ordMemBF (Fin.rev ∘ ![0, 5, 6, 7, 8, 3, 2] ∘ Fin.rev)))))

section Formula

variable {N : ZFSet.{0}} (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
include hN hω

theorem defBy_idxKBF : DefBy N idxKBF fun v ↦ IdxK (v 0) (v 1) (v 2) (v 3) := by
  have h := (((defBy_isIncTupBF hN hω).subst (k := 7) ![4, 6, 2]).and
    (defBy_tripInBF hN (5 : Fin 7) 2 1 0 3)).ex.ex.ex
  refine h.of_iff fun v hv ↦ ?_
  constructor
  · rintro ⟨t, -, u, -, y, -, ht, he⟩
    exact ⟨t, u, y, ht, he⟩
  · rintro ⟨t, u, y, ht, he⟩
    have hm := trip_mem_N hN (hN.mem_trans he (hv 0))
    exact ⟨t, hm.2.2.1, u, hm.2.2.2.1, y, hm.2.2.2.2, ht, he⟩

theorem defBy_ordMemBF :
    DefBy N ordMemBF fun v ↦ OrdMem (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 0) := by
  have h := ((DefBy.isPair hN (2 : Fin 9) 1 0).and
    (((defBy_levMemBF hN hω).subst (k := 9) ![3, 4, 5, 7, 8, 1]).and
    (((defBy_levMemBF hN hω).subst (k := 9) ![3, 4, 5, 7, 8, 0]).and
    ((defBy_levLtBF hN hω).subst (k := 9) ![4, 5, 6, 7, 8, 1, 0])))).ex.ex
  refine h.of_iff fun v hv ↦ ?_
  constructor
  · rintro ⟨y, -, y', -, e, h1, h2, h3⟩
    exact ⟨y, y', e, h1, h2, h3⟩
  · rintro ⟨y, y', e, h1, h2, h3⟩
    exact ⟨y, hN.mem_trans h1.1 (hv 1), y', hN.mem_trans h2.1 (hv 1), e, h1, h2, h3⟩

theorem defBy_idxBF : DefBy N idxBF fun v ↦ IdxP (v 1) (v 2) (v 0) := by
  have h := ((DefBy.isPair hN (2 : Fin 5) 1 0).and
    ((defBy_idxKBF hN hω).subst (k := 5) ![3, 4, 1, 0])).ex.ex
  refine h.of_iff fun v hv ↦ ?_
  constructor
  · rintro ⟨α, -, c, -, e, hi⟩
    exact ⟨α, c, e, hi⟩
  · rintro ⟨α, c, e, hi⟩
    have hm := mem_of_pair_mem_N hN (show ZFSet.pair α c ∈ N by rw [← e]; exact hv 0)
    exact ⟨α, hm.1, c, hm.2, e, hi⟩

theorem defBy_famBF : DefBy N famBF fun v ↦ FamP (v 1) (v 2) (v 3) (v 0) := by
  have h := ((defBy_pairPairEqBF hN (3 : Fin 7) 2 1 0).and
    (((defBy_idxKBF hN hω).subst (k := 7) ![5, 6, 2, 1]).and
    (((DefBy.mem (N := N) (0 : Fin 8) 1).iff
      ((defBy_levMemBF hN hω).subst (k := 8) ![5, 6, 7, 3, 2, 0])).all))).ex.ex.ex
  refine h.of_iff fun v hv ↦ ?_
  constructor
  · rintro ⟨α, -, c, -, s, hs, e, hi, H⟩
    exact ⟨α, c, s, e, hi, fun y ↦ ⟨fun hy ↦ (H y (hN.mem_trans hy hs)).1 hy,
      fun hy ↦ (H y (hN.mem_trans hy.1 (hv 1))).2 hy⟩⟩
  · rintro ⟨α, c, s, e, hi, H⟩
    have h1 := mem_of_pair_mem_N hN
      (show ZFSet.pair (ZFSet.pair α c) s ∈ N by rw [← e]; exact hv 0)
    have h2 := mem_of_pair_mem_N hN h1.1
    exact ⟨α, h2.1, c, h2.2, s, h1.2, e, hi, fun y _ ↦ H y⟩

theorem defBy_ordBF (hP : ∀ a ∈ N, ∀ b ∈ N, ZFSet.pair a b ∈ N) :
    DefBy N ordBF fun v ↦ OrdP (v 1) (v 2) (v 3) (v 4) (v 0) := by
  have h := ((defBy_pairPairEqBF hN (3 : Fin 8) 2 1 0).and
    (((defBy_idxKBF hN hω).subst (k := 8) ![5, 6, 2, 1]).and
    (((DefBy.mem (N := N) (0 : Fin 9) 1).iff
      ((defBy_ordMemBF hN hω).subst (k := 9) ![0, 5, 6, 7, 8, 3, 2])).all))).ex.ex.ex
  refine h.of_iff fun v hv ↦ ?_
  constructor
  · rintro ⟨α, -, c, -, s, hs, e, hi, H⟩
    refine ⟨α, c, s, e, hi, fun q ↦ ⟨fun hq ↦ (H q (hN.mem_trans hq hs)).1 hq, fun hq ↦ ?_⟩⟩
    obtain ⟨y, y', rfl, h1, h2, -⟩ := id hq
    exact (H _ (hP _ (hN.mem_trans h1.1 (hv 1)) _ (hN.mem_trans h2.1 (hv 1)))).2 hq
  · rintro ⟨α, c, s, e, hi, H⟩
    have h1 := mem_of_pair_mem_N hN
      (show ZFSet.pair (ZFSet.pair α c) s ∈ N by rw [← e]; exact hv 0)
    have h2 := mem_of_pair_mem_N hN h1.1
    exact ⟨α, h2.1, c, h2.2, s, h1.2, e, hi, fun q _ ↦ H q⟩

end Formula

/-! ### The sets are in `N` -/

section Model

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)} {Hd : S}

theorem hval_mem_modelNOf (hH1 : hsData.IsName Hd.1) (hH2 : hsData.HS Hd.1) :
    hval S G Hd.1 ∈ modelNOf S G := by
  rw [hval_of_mem Hd.2]
  exact val_coll_mem_modelNOf hH1 hH2

theorem ordZ_mem_modelNOf (hS : HSHull S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α) :
    ordZ α ∈ modelNOf S G := by
  have h := val_coll_mem_modelNOf (G := G) (τ := ⟨hsData.chk (ordZ α), chk_mem_hull S hα⟩)
    (hsData.isName_check _) (hsData.hs_check _)
  rwa [val_coll_chkOf hG ⟨_, hα⟩, coll_ordZ hS.omega_mem hα] at h

theorem pair_mem_modelNOf (hS : HSHull S) (hG : IsGenericM S G) {a b : ZFSet.{0}}
    (ha : a ∈ modelNOf S G) (hb : b ∈ modelNOf S G) : ZFSet.pair a b ∈ modelNOf S G :=
  (insertClosed_of_ZF_set isTransitive_modelNOf (NOf_ZF hG hS.omega_mem)).pair_mem
    (empty_mem_of_omega_mem isTransitive_modelNOf (omega_mem_modelNOf hG hS.omega_mem)) ha hb

theorem cSetV_mem_modelNOf (hS : HSHull S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    (a : Finset ℕ) : cSetV S G α a ∈ modelNOf S G := by
  classical
  have hN : (modelNOf S G).IsTransitive := isTransitive_modelNOf
  induction a using Finset.induction_on with
  | empty =>
    have h : cSetV S G α ∅ = ∅ := by
      rw [ZFSet.eq_empty]
      intro z hz
      obtain ⟨n, hn, -⟩ := mem_cSetV.1 hz
      exact absurd hn (Finset.notMem_empty n)
    rw [h]
    exact empty_mem_of_omega_mem hN (omega_mem_modelNOf hG hS.omega_mem)
  | insert n a _ ih =>
    have h : cSetV S G α (insert n a) = insert (gVal S G (α, n)) (cSetV S G α a) := by
      ext z
      rw [ZFSet.mem_insert_iff, mem_cSetV, mem_cSetV]
      constructor
      · rintro ⟨m, hm, rfl⟩
        rcases Finset.mem_insert.1 hm with rfl | hm
        · exact Or.inl rfl
        · exact Or.inr ⟨m, hm, rfl⟩
      · rintro (rfl | ⟨m, hm, rfl⟩)
        · exact ⟨n, Finset.mem_insert_self _ _, rfl⟩
        · exact ⟨m, Finset.mem_insert_of_mem hm, rfl⟩
    rw [h]
    exact insertClosed_of_ZF_set hN (NOf_ZF hG hS.omega_mem) _
      (gVal_mem_modelNOf hS hG (ℓ := (α, n)) hα) _ ih

theorem levSet_mem_modelNOf (hS : HSHull S) (hG : IsGenericM S G)
    (hH1 : hsData.IsName Hd.1) (hH2 : hsData.HS Hd.1) {α : Stage} (hα : StIn S α)
    (a : Finset ℕ) : levSet S G Hd α a ∈ modelNOf S G := by
  have hN : (modelNOf S G).IsTransitive := isTransitive_modelNOf
  have hω := omega_mem_modelNOf hG hS.omega_mem
  have hρ := oneName_singleton_mem_hull Hd
  have hH := hval_mem_modelNOf (G := G) hH1 hH2
  have hEv := evVal_mem_modelNOf (G := G) hS hρ
  have hlt := ltRel_mem_modelNOf hS hG
  have hα' := ordZ_mem_modelNOf hS hG hα
  have hc := cSetV_mem_modelNOf hS hG hα a
  exact mem_of_defBy_bound hN (NOf_ZF hG hS.omega_mem)
    ((defBy_levMemBF hN hω).subst ![1, 2, 3, 4, 5, 0])
    ![hval S G Hd.1, evVal S G (hsData.oneName {Hd.1}), ltRel S G, ordZ α, cSetV S G α a]
    (fun i ↦ by fin_cases i <;> assumption) hH (fun z hz ↦ levSet_subset hz)
    fun z ↦ mem_levSet_iff_levMem hS hG hH1 hH2 hα a

theorem levOrd_mem_modelNOf (hS : HSHull S) (hG : IsGenericM S G)
    (hH1 : hsData.IsName Hd.1) (hH2 : hsData.HS Hd.1) {α : Stage} (hα : StIn S α)
    (a : Finset ℕ) : levOrd S G Hd α a ∈ modelNOf S G := by
  have hN : (modelNOf S G).IsTransitive := isTransitive_modelNOf
  have hω := omega_mem_modelNOf hG hS.omega_mem
  have hZF := NOf_ZF hG hS.omega_mem
  have hρ := oneName_singleton_mem_hull Hd
  have hH := hval_mem_modelNOf (G := G) hH1 hH2
  have hEv := evVal_mem_modelNOf (G := G) hS hρ
  have hlt := ltRel_mem_modelNOf hS hG
  have hwb := wbVal_mem_modelNOf (G := G) hρ
  have hα' := ordZ_mem_modelNOf hS hG hα
  have hc := cSetV_mem_modelNOf hS hG hα a
  refine mem_of_defBy_bound hN hZF (defBy_ordMemBF hN hω)
    ![hval S G Hd.1, evVal S G (hsData.oneName {Hd.1}), ltRel S G,
      wbVal S G (hsData.oneName {Hd.1}), ordZ α, cSetV S G α a]
    (fun i ↦ by fin_cases i <;> assumption) (prod_mem_of_ZF hN hω hZF hH hH) (fun z hz ↦ ?_)
    fun z ↦ mem_levOrd_iff_ordMem hS hG hH1 hH2 hα a
  obtain ⟨y, hy, y', hy', rfl⟩ := ZFSet.mem_prod.1 (ZFSet.mem_sep.1 hz).1
  exact ZFSet.mem_prod.2 ⟨y, levSet_subset hy, y', levSet_subset hy', rfl⟩

/-- A set of `N` containing every index pair. -/
theorem exists_idx_bound (hS : HSHull S) (hG : IsGenericM S G) (Hd : S) :
    ∃ B ∈ modelNOf S G, ∀ α, StIn S α → ∀ a : Finset ℕ,
      ZFSet.pair (ordZ α) (cSetV S G α a) ∈ B := by
  have hN : (modelNOf S G).IsTransitive := isTransitive_modelNOf
  have hω := omega_mem_modelNOf hG hS.omega_mem
  have hZF := NOf_ZF hG hS.omega_mem
  have hEv := evVal_mem_modelNOf (G := G) hS (oneName_singleton_mem_hull Hd)
  obtain ⟨D1, hD1N, hD1⟩ := exists_pair_components hN hZF hEv
  obtain ⟨D2, hD2N, hD2⟩ := exists_pair_components hN hZF hD1N
  obtain ⟨D3, hD3N, hD3⟩ := exists_pair_components hN hZF hD2N
  obtain ⟨U, hUN, hU⟩ := exists_sUnion_superset hN hZF (famVal_mem_modelNOf hS hG)
  obtain ⟨P, hPN, hP⟩ := exists_powerset_superset hZF hUN
  refine ⟨D3.prod P, prod_mem_of_ZF hN hω hZF hD3N hPN, fun α hα a ↦ ?_⟩
  obtain ⟨t, u, y, -, he⟩ := (idxK_iff hS hG Hd).2 ⟨α, hα, a, rfl, rfl⟩
  refine ZFSet.mem_prod.2 ⟨_, (hD3 _ _ (hD2 _ _ (hD1 _ _ he).1).1).1, _,
    hP _ (cSetV_mem_modelNOf hS hG hα a) fun g hg ↦ ?_, rfl⟩
  obtain ⟨n, -, rfl⟩ := mem_cSetV.1 hg
  exact hU _ (mem_famVal.2 ⟨α, hα, rfl⟩) _ ((mem_CVal hS hG).2 ⟨n, rfl⟩)

theorem levIdx_mem_modelNOf (hS : HSHull S) (hG : IsGenericM S G) (Hd : S) :
    levIdx S G ∈ modelNOf S G := by
  have hN : (modelNOf S G).IsTransitive := isTransitive_modelNOf
  have hω := omega_mem_modelNOf hG hS.omega_mem
  have hEv := evVal_mem_modelNOf (G := G) hS (oneName_singleton_mem_hull Hd)
  have hlt := ltRel_mem_modelNOf hS hG
  obtain ⟨B, hBN, hB⟩ := exists_idx_bound hS hG Hd
  refine mem_of_defBy_bound hN (NOf_ZF hG hS.omega_mem) (defBy_idxBF hN hω)
    ![evVal S G (hsData.oneName {Hd.1}), ltRel S G] (fun i ↦ by fin_cases i <;> assumption)
    hBN (fun z hz ↦ ?_) fun z ↦ (idxP_iff hS hG Hd).symm
  obtain ⟨α, hα, a, rfl⟩ := mem_levIdx.1 hz
  exact hB α hα a

theorem levFam_mem_modelNOf (hS : HSHull S) (hG : IsGenericM S G)
    (hH1 : hsData.IsName Hd.1) (hH2 : hsData.HS Hd.1) : levFam S G Hd ∈ modelNOf S G := by
  have hN : (modelNOf S G).IsTransitive := isTransitive_modelNOf
  have hω := omega_mem_modelNOf hG hS.omega_mem
  have hZF := NOf_ZF hG hS.omega_mem
  have hH := hval_mem_modelNOf (G := G) hH1 hH2
  have hEv := evVal_mem_modelNOf (G := G) hS (oneName_singleton_mem_hull Hd)
  have hlt := ltRel_mem_modelNOf hS hG
  obtain ⟨B, hBN, hB⟩ := exists_idx_bound hS hG Hd
  obtain ⟨P, hPN, hP⟩ := exists_powerset_superset hZF hH
  refine mem_of_defBy_bound hN hZF (defBy_famBF hN hω)
    ![hval S G Hd.1, evVal S G (hsData.oneName {Hd.1}), ltRel S G]
    (fun i ↦ by fin_cases i <;> assumption) (prod_mem_of_ZF hN hω hZF hBN hPN)
    (fun z hz ↦ ?_) fun z ↦ (famP_iff hS hG hH1 hH2).symm
  obtain ⟨α, hα, a, rfl⟩ := mem_levFam.1 hz
  exact ZFSet.mem_prod.2 ⟨_, hB α hα a, _,
    hP _ (levSet_mem_modelNOf hS hG hH1 hH2 hα a) fun y hy ↦ levSet_subset hy, rfl⟩

theorem levOrdFam_mem_modelNOf (hS : HSHull S) (hG : IsGenericM S G)
    (hH1 : hsData.IsName Hd.1) (hH2 : hsData.HS Hd.1) : levOrdFam S G Hd ∈ modelNOf S G := by
  have hN : (modelNOf S G).IsTransitive := isTransitive_modelNOf
  have hω := omega_mem_modelNOf hG hS.omega_mem
  have hZF := NOf_ZF hG hS.omega_mem
  have hρ := oneName_singleton_mem_hull Hd
  have hH := hval_mem_modelNOf (G := G) hH1 hH2
  have hEv := evVal_mem_modelNOf (G := G) hS hρ
  have hlt := ltRel_mem_modelNOf hS hG
  have hwb := wbVal_mem_modelNOf (G := G) hρ
  have hHH := prod_mem_of_ZF hN hω hZF hH hH
  obtain ⟨B, hBN, hB⟩ := exists_idx_bound hS hG Hd
  obtain ⟨P, hPN, hP⟩ := exists_powerset_superset hZF hHH
  refine mem_of_defBy_bound hN hZF
    (defBy_ordBF hN hω fun a ha b hb ↦ pair_mem_modelNOf hS hG ha hb)
    ![hval S G Hd.1, evVal S G (hsData.oneName {Hd.1}), ltRel S G,
      wbVal S G (hsData.oneName {Hd.1})]
    (fun i ↦ by fin_cases i <;> assumption) (prod_mem_of_ZF hN hω hZF hBN hPN)
    (fun z hz ↦ ?_) fun z ↦ (ordP_iff hS hG hH1 hH2).symm
  obtain ⟨α, hα, a, rfl⟩ := mem_levOrdFam.1 hz
  refine ZFSet.mem_prod.2 ⟨_, hB α hα a, _,
    hP _ (levOrd_mem_modelNOf hS hG hH1 hH2 hα a) fun q hq ↦ ?_, rfl⟩
  obtain ⟨y, hy, y', hy', rfl⟩ := ZFSet.mem_prod.1 (ZFSet.mem_sep.1 hq).1
  exact ZFSet.mem_prod.2 ⟨y, levSet_subset hy, y', levSet_subset hy', rfl⟩

/-! ### Supports -/

theorem hasSupp_levIdx (hS : HSHull S) (hG : IsGenericM S G) (Hd : S) :
    HasSupp S G ∅ (levIdx S G) := by
  have hN : (modelNOf S G).IsTransitive := isTransitive_modelNOf
  have hω := omega_mem_modelNOf hG hS.omega_mem
  refine hasSupp_of_defBy hG (defBy_idxBF hN hω)
    ![evVal S G (hsData.oneName {Hd.1}), ltRel S G] (fun i ↦ ?_)
    (levIdx_mem_modelNOf hS hG Hd) fun z ↦ (idxP_iff hS hG Hd).symm
  fin_cases i
  · exact hasSupp_evVal hS (oneName_singleton_mem_hull Hd)
  · exact hasSupp_ltRel hS hG

/-- **The family of levels has the support of `H`.** -/
theorem hasSupp_levFam (hS : HSHull S) (hG : IsGenericM S G)
    (hH1 : hsData.IsName Hd.1) (hH2 : hsData.HS Hd.1) {e : Set Label}
    (he : HasSupp S G e (hval S G Hd.1)) : HasSupp S G e (levFam S G Hd) := by
  have hN : (modelNOf S G).IsTransitive := isTransitive_modelNOf
  have hω := omega_mem_modelNOf hG hS.omega_mem
  refine hasSupp_of_defBy hG (defBy_famBF hN hω)
    ![hval S G Hd.1, evVal S G (hsData.oneName {Hd.1}), ltRel S G] (fun i ↦ ?_)
    (levFam_mem_modelNOf hS hG hH1 hH2) fun z ↦ (famP_iff hS hG hH1 hH2).symm
  fin_cases i
  · exact he
  · exact (hasSupp_evVal hS (oneName_singleton_mem_hull Hd)).mono (Set.empty_subset e)
  · exact (hasSupp_ltRel hS hG).mono (Set.empty_subset e)

/-- **The family of the well-orders of the levels has the support of `H`.** -/
theorem hasSupp_levOrdFam (hS : HSHull S) (hG : IsGenericM S G)
    (hH1 : hsData.IsName Hd.1) (hH2 : hsData.HS Hd.1) {e : Set Label}
    (he : HasSupp S G e (hval S G Hd.1)) : HasSupp S G e (levOrdFam S G Hd) := by
  have hN : (modelNOf S G).IsTransitive := isTransitive_modelNOf
  have hω := omega_mem_modelNOf hG hS.omega_mem
  have hρ := oneName_singleton_mem_hull Hd
  refine hasSupp_of_defBy hG
    (defBy_ordBF hN hω fun a ha b hb ↦ pair_mem_modelNOf hS hG ha hb)
    ![hval S G Hd.1, evVal S G (hsData.oneName {Hd.1}), ltRel S G,
      wbVal S G (hsData.oneName {Hd.1})] (fun i ↦ ?_)
    (levOrdFam_mem_modelNOf hS hG hH1 hH2) fun z ↦ (ordP_iff hS hG hH1 hH2).symm
  fin_cases i
  · exact he
  · exact (hasSupp_evVal hS hρ).mono (Set.empty_subset e)
  · exact (hasSupp_ltRel hS hG).mono (Set.empty_subset e)
  · exact (hasSupp_wbVal hρ).mono (Set.empty_subset e)

end Model

end OnbCohen.HS
