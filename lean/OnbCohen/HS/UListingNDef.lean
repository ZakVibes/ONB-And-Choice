import OnbCohen.HS.UListingDefs

/-!
# `N`-definability of the uniform listing relations (Push H4e, Step 3b)

Proves that every relation of `HS/UListingDefs.lean` is `NDef (uPsOf hP)`, with the six
stage-independent parameters `![P.h, ω, distPar, P.levF, P.ordF, P.ltF]`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.HS

open OnbCohen.Hilbert

/-- The six stage-independent parameters lie in `N`. -/
structure UParamsIn (N : ZFSet.{0}) (P : UP) : Prop where
  h : P.h ∈ N
  om : ZFSet.omega ∈ N
  dP : distPar ∈ N
  levF : P.levF ∈ N
  ordF : P.ordF ∈ N
  ltF : P.ltF ∈ N

variable {N : ZFSet.{0}} {P : UP}

/-- The stage-independent parameter vector `![h, ω, distPar, levF, ordF, ltF]`. -/
noncomputable def uPsOf (hP : UParamsIn N P) : Fin 6 → {x // x ∈ N} :=
  ![⟨P.h, hP.h⟩, ⟨ZFSet.omega, hP.om⟩, ⟨distPar, hP.dP⟩,
    ⟨P.levF, hP.levF⟩, ⟨P.ordF, hP.ordF⟩, ⟨P.ltF, hP.ltF⟩]

section Def

variable (hP : UParamsIn N P)

theorem ndef_uIsEmpty : NDef (uPsOf hP) 1 fun v ↦ UIsEmptyZ N (v 0) := by
  refine (NDef.mem (uPsOf hP) (k := 2) (.inr 0) (.inr 1)).not.allN.of_iff fun v _ ↦ ?_
  simp [UIsEmptyZ]

theorem ndef_uErased : NDef (uPsOf hP) 3 fun v ↦ UErasedZ N (v 0) (v 1) (v 2) := by
  refine ((NDef.mem (uPsOf hP) (k := 4) (.inr 0) (.inr 3)).iff
    ((NDef.mem (uPsOf hP) (.inr 0) (.inr 1)).and
      (NDef.eq (uPsOf hP) (.inr 0) (.inr 2)).not)).allN.of_iff fun v _ ↦ ?_
  simp [UErasedZ]

variable (hN : N.IsTransitive) (hI : InsertClosed N) (h0 : (∅ : ZFSet.{0}) ∈ N)
  (hh : IsIPS N P.h)
include hN hh

omit hI h0 in
theorem ndef_uOrth : NDef (uPsOf hP) 2 fun v ↦ UOrthZ P (v 0) (v 1) := by
  refine ((NDef.isZero (ps := uPsOf hP) hN hh (k := 3) (c₀ := 0) rfl (.inr 0)).and
    ((NDef.vipEq (ps := uPsOf hP) hN hh (k := 4) (c₀ := 0) rfl (.inr 2) (.inr 3) (.inr 0)).and
      (NDef.vipEq (ps := uPsOf hP) hN hh (c₀ := 0) rfl (.inr 2) (.inr 1) (.inr 0))).exN).exN
    |>.of_iff fun v _ ↦ ?_
  simp only [UOrthZ, slotVal_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  constructor
  · rintro ⟨o, -, rfl, c, -, ⟨hy, hz, rfl⟩, -, -, hc⟩
    exact ⟨hy, hz, hc⟩
  · rintro ⟨hy, hz, hc⟩
    exact ⟨vzero P.h, hh.vzero_mem_N hN, rfl, vip P.h (v 0) (v 1), hh.vip_mem_N hy hz,
      ⟨hy, hz, rfl⟩, hy, hh.vzero_mem, hc⟩

omit hI h0 in
theorem ndef_uSameIp : NDef (uPsOf hP) 3 fun v ↦ USameIpZ P (v 0) (v 1) (v 2) := by
  refine ((NDef.vipEq (ps := uPsOf hP) hN hh (k := 4) (c₀ := 0) rfl
      (.inr 3) (.inr 1) (.inr 0)).and
    (NDef.vipEq (ps := uPsOf hP) hN hh (c₀ := 0) rfl (.inr 3) (.inr 2) (.inr 0))).exN.of_iff
    fun v _ ↦ ?_
  simp only [USameIpZ, slotVal_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  constructor
  · rintro ⟨c, -, ⟨hz, hv, rfl⟩, -, hw, hc⟩
    exact ⟨hz, hv, hw, hc⟩
  · rintro ⟨hz, hv', hw, hc⟩
    exact ⟨_, hh.vip_mem_N hz hv', ⟨hz, hv', rfl⟩, hz, hw, hc⟩

include hI h0

theorem ndef_uInS : NDef (uPsOf hP) 3 fun v ↦ UInSZ N P (v 0) (v 1) (v 2) := by
  have hem := (ndef_uIsEmpty hP).subst (k := 3) ![.inr 1]
  have hlt := ((NDef.pairIn (uPsOf hP) hN (k := 4) (.inr 1) (.inr 0) (.inl 5)).and
    (NDef.mem (uPsOf hP) (.inr 3) (.inr 0))).exN
  have hlev := ((NDef.pair2In (ps := uPsOf hP) hN hI h0 (k := 4)
      (.inr 1) (.inr 2) (.inr 0) (.inl 3)).and
    (NDef.mem (uPsOf hP) (.inr 3) (.inr 0))).exN
  refine ((NDef.inX (ps := uPsOf hP) hN hh (k := 3) (c₀ := 0) rfl (.inr 2)).and
    ((hem.and hlt).or (hem.not.and hlev))).of_iff fun v _ ↦ ?_
  simp [UInSZ, uPsOf]

theorem ndef_uInL : NDef (uPsOf hP) 3 fun v ↦ UInLZ hh (v 0) (v 1) (v 2) := by
  refine ((NDef.inX (ps := uPsOf hP) hN hh (k := 3) (c₀ := 0) rfl (.inr 2)).and
    ((NDef.mem (uPsOf hP) (k := 4) (.inr 0) (.inl 1)).imp
      (((ndef_uInS hP hN hI h0 hh).subst (k := 5) ![.inr 2, .inr 3, .inr 0]).and
        (NDef.distLt (ps := uPsOf hP) hN hh (c₀ := 0) (c₁ := 2) (c₂ := 1) rfl rfl rfl
          (.inr 4) (.inr 0) (.inr 1))).exN).allN).of_iff fun v _ ↦ ?_
  simp [UInLZ, uPsOf]

theorem ndef_uInM : NDef (uPsOf hP) 3 fun v ↦ UInMZ hh (v 0) (v 1) (v 2) := by
  refine ((ndef_uInL hP hN hI h0 hh).and
    ((NDef.mem (uPsOf hP) (k := 4) (.inr 0) (.inr 2)).imp
      (((ndef_uErased hP).subst (k := 5) ![.inr 3, .inr 1, .inr 0]).imp
        (((ndef_uInS hP hN hI h0 hh).subst (k := 6) ![.inr 3, .inr 1, .inr 0]).imp
          ((ndef_uOrth hP hN hh).subst ![.inr 0, .inr 5])).allN).allN).allN).of_iff
    fun v _ ↦ ?_
  simp [UInMZ]

theorem ndef_uIsQ : NDef (uPsOf hP) 4 fun v ↦ UIsQZ hh (v 0) (v 1) (v 2) (v 3) := by
  refine (((ndef_uInM hP hN hI h0 hh).subst (k := 4) ![.inr 0, .inr 1, .inr 3]).and
    (((ndef_uInM hP hN hI h0 hh).subst (k := 5) ![.inr 1, .inr 2, .inr 0]).imp
      ((ndef_uSameIp hP hN hh).subst ![.inr 3, .inr 4, .inr 0])).allN).of_iff fun v _ ↦ ?_
  simp [UIsQZ]

theorem ndef_uListSet_gen : NDef (uPsOf hP) 3 fun v ↦ UListSet hh (v 0) (v 1) (v 2) := by
  refine ((NDef.inX (ps := uPsOf hP) hN hh (k := 3) (c₀ := 0) rfl (.inr 2)).and
    (((ndef_uInS hP hN hI h0 hh).subst (k := 4) ![.inr 1, .inr 2, .inr 0]).and
      ((ndef_uIsQ hP hN hI h0 hh).subst ![.inr 1, .inr 2, .inr 0, .inr 3])).exN).of_iff
    fun v _ ↦ ?_
  simp [UListSet, uPsOf]

theorem ndef_uMinPre : NDef (uPsOf hP) 4 fun v ↦ UMinPre hh (v 0) (v 1) (v 2) (v 3) := by
  have hall := (((ndef_uInS hP hN hI h0 hh).subst (k := 6) ![.inr 2, .inr 3, .inr 0]).imp
    (((ndef_uIsQ hP hN hI h0 hh).subst ![.inr 2, .inr 3, .inr 0, .inr 4]).imp
      (NDef.pairIn (uPsOf hP) hN (.inr 0) (.inr 5) (.inr 1)).not)).allN
  have hord := ((NDef.pair2In (ps := uPsOf hP) hN hI h0 (k := 5)
      (.inr 1) (.inr 2) (.inr 0) (.inl 4)).and hall).exN
  refine (((ndef_uInS hP hN hI h0 hh).subst (k := 4) ![.inr 0, .inr 1, .inr 3]).and
    (((ndef_uIsQ hP hN hI h0 hh).subst ![.inr 0, .inr 1, .inr 3, .inr 2]).and hord)).of_iff
    fun v _ ↦ ?_
  simp [UMinPre, uPsOf]

theorem ndef_uListRel_gen : NDef (uPsOf hP) 4 fun v ↦ UListRel hh (v 0) (v 1) (v 2) (v 3) := by
  have huv := (((ndef_uMinPre hP hN hI h0 hh).subst (k := 7) ![.inr 3, .inr 4, .inr 5, .inr 1]).and
    (((ndef_uMinPre hP hN hI h0 hh).subst ![.inr 3, .inr 4, .inr 6, .inr 0]).and
      (NDef.pairIn (uPsOf hP) hN (.inr 1) (.inr 0) (.inr 2)))).exN.exN
  have hord := ((NDef.pair2In (ps := uPsOf hP) hN hI h0 (k := 5)
      (.inr 1) (.inr 2) (.inr 0) (.inl 4)).and huv).exN
  refine (((ndef_uListSet_gen hP hN hI h0 hh).subst (k := 4) ![.inr 0, .inr 1, .inr 2]).and
    (((ndef_uListSet_gen hP hN hI h0 hh).subst ![.inr 0, .inr 1, .inr 3]).and hord)).of_iff
    fun v _ ↦ ?_
  simp [UListRel, uPsOf]

theorem ndef_uListSet0_gen : NDef (uPsOf hP) 2 fun v ↦ UListSet0 hh (v 0) (v 1) := by
  refine (((ndef_uIsEmpty hP).subst (k := 3) ![.inr 0]).and
    ((ndef_uListSet_gen hP hN hI h0 hh).subst ![.inr 1, .inr 0, .inr 2])).exN.of_iff
    fun v _ ↦ ?_
  simp [UListSet0]

theorem ndef_uMinPre0 : NDef (uPsOf hP) 4 fun v ↦ UMinPre0 hh (v 0) (v 1) (v 2) (v 3) := by
  have hall := (((ndef_uInS hP hN hI h0 hh).subst (k := 7) ![.inr 3, .inr 2, .inr 0]).imp
    (((ndef_uIsQ hP hN hI h0 hh).subst ![.inr 3, .inr 2, .inr 0, .inr 5]).imp
      (NDef.pairIn (uPsOf hP) hN (.inr 0) (.inr 6) (.inr 1)).not)).allN
  have hord := ((NDef.pair2In (ps := uPsOf hP) hN hI h0 (k := 6)
      (.inr 2) (.inr 3) (.inr 0) (.inl 4)).and hall).exN
  refine (((ndef_uIsEmpty hP).subst (k := 5) ![.inr 0]).and
    (((ndef_uInS hP hN hI h0 hh).subst ![.inr 1, .inr 0, .inr 4]).and
      (((ndef_uIsQ hP hN hI h0 hh).subst ![.inr 1, .inr 0, .inr 4, .inr 3]).and hord))).exN.of_iff
    fun v _ ↦ ?_
  simp [UMinPre0, uPsOf]

theorem ndef_uListRel0_gen : NDef (uPsOf hP) 4 fun v ↦ UListRel0 hh (v 0) (v 1) (v 2) (v 3) := by
  have huv := (((ndef_uMinPre0 hP hN hI h0 hh).subst (k := 7) ![.inr 3, .inr 4, .inr 5, .inr 1]).and
    (((ndef_uMinPre0 hP hN hI h0 hh).subst ![.inr 3, .inr 4, .inr 6, .inr 0]).and
      (NDef.pairIn (uPsOf hP) hN (.inr 1) (.inr 0) (.inr 2)))).exN.exN
  have hord := ((NDef.pair2In (ps := uPsOf hP) hN hI h0 (k := 5)
      (.inr 1) (.inr 2) (.inr 0) (.inl 4)).and huv).exN
  refine (((ndef_uListSet0_gen hP hN hI h0 hh).subst (k := 4) ![.inr 0, .inr 2]).and
    (((ndef_uListSet0_gen hP hN hI h0 hh).subst ![.inr 0, .inr 3]).and hord)).of_iff
    fun v _ ↦ ?_
  simp [UListRel0, uPsOf]

end Def

end OnbCohen.HS
