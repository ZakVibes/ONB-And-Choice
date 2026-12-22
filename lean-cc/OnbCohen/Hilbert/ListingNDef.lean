import OnbCohen.Hilbert.ListingDefs

/-!
# The listing relations are `N`-definable (Stage 4, Push 28b, item 2b)

Each relation of `ListingDefs.lean` is `NDef (psOf hP)`: definable over `N` by a deep
`Lset`-formula with the eight parameters `![h, ω, distPar, A, Ev, TF, W, e₀]`. The proofs build
the relation from the combinators of `NDef.lean` and compare with the definition by `simp`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen

/-- The parameters lie in `N`. -/
structure ParamsIn (N : ZFSet.{0}) (P : LP) : Prop where
  h : P.h ∈ N
  om : ZFSet.omega ∈ N
  dP : distPar ∈ N
  A : P.A ∈ N
  Ev : P.Ev ∈ N
  TF : P.TF ∈ N
  W : P.W ∈ N
  e₀ : P.e₀ ∈ N

variable {N : ZFSet.{0}} {P : LP}

/-- The parameter list `![h, ω, distPar, A, Ev, TF, W, e₀]`. -/
noncomputable def psOf (hP : ParamsIn N P) : Fin 8 → {x // x ∈ N} :=
  ![⟨P.h, hP.h⟩, ⟨ZFSet.omega, hP.om⟩, ⟨distPar, hP.dP⟩, ⟨P.A, hP.A⟩, ⟨P.Ev, hP.Ev⟩,
    ⟨P.TF, hP.TF⟩, ⟨P.W, hP.W⟩, ⟨P.e₀, hP.e₀⟩]

section Def

variable (hP : ParamsIn N P)

theorem ndef_lexLt : NDef (psOf hP) 2 fun v ↦ LexLtZ N (v 0) (v 1) := by
  refine ((NDef.mem _ (k := 3) (.inr 0) (.inl 1)).and
    ((((NDef.mem _ (k := 4) (.inr 0) (.inr 1)).imp
      ((NDef.mem _ (.inr 0) (.inr 2)).iff (NDef.mem _ (.inr 0) (.inr 3)))).allN).and
      ((NDef.mem _ (.inr 0) (.inr 1)).not.and (NDef.mem _ (.inr 0) (.inr 2))))).exN.of_iff
    fun v _ ↦ ?_
  simp [LexLtZ, psOf]

variable (hN : N.IsTransitive)
include hN

theorem ndef_lexEnum : NDef (psOf hP) 3 fun v ↦ IsLexEnumZ N (v 0) (v 1) (v 2) := by
  have c2 := ((NDef.mem (psOf hP) (k := 4) (.inr 0) (.inr 3)).imp
    ((NDef.mem (psOf hP) (k := 5) (.inr 0) (.inr 3)).and
      ((NDef.mem (psOf hP) (k := 6) (.inr 0) (.inr 3)).and
        (NDef.isPair (psOf hP) hN (.inr 2) (.inr 1) (.inr 0))).exN).exN).allN
  have c3 := ((NDef.mem (psOf hP) (k := 4) (.inr 0) (.inr 2)).imp
    (NDef.pairIn (psOf hP) hN (k := 5) (.inr 1) (.inr 0) (.inr 4)).exN).allN
  have c4 := ((NDef.mem (psOf hP) (k := 4) (.inr 0) (.inr 1)).imp
    (NDef.pairIn (psOf hP) hN (k := 5) (.inr 0) (.inr 1) (.inr 4)).exN).allN
  have c5 := ((NDef.pairIn (psOf hP) hN (k := 6) (.inr 2) (.inr 1) (.inr 5)).imp
    ((NDef.pairIn (psOf hP) hN (.inr 2) (.inr 0) (.inr 5)).imp
      (NDef.eq (psOf hP) (.inr 1) (.inr 0)))).allN.allN.allN
  have c6 := ((NDef.pairIn (psOf hP) hN (k := 7) (.inr 3) (.inr 1) (.inr 6)).imp
    ((NDef.pairIn (psOf hP) hN (.inr 2) (.inr 0) (.inr 6)).imp
      ((NDef.mem (psOf hP) (.inr 3) (.inr 2)).imp
        ((ndef_lexLt hP).subst ![.inr 1, .inr 0])))).allN.allN.allN.allN
  refine ((NDef.mem (psOf hP) (k := 3) (.inr 1) (.inl 1)).and
    (c2.and (c3.and (c4.and (c5.and c6))))).of_iff fun v _ ↦ ?_
  simp [IsLexEnumZ, psOf]

variable (hI : InsertClosed N) (h0 : (∅ : ZFSet.{0}) ∈ N) (hh : IsIPS N P.h)
include hI h0 hh

theorem ndef_inS : NDef (psOf hP) 2 fun v ↦ InSZ N P (v 0) (v 1) := by
  have hT := ((NDef.pairIn (psOf hP) hN (k := 5) (.inr 2) (.inr 0) (.inl 5)).and
    ((NDef.mem (psOf hP) (k := 6) (.inr 0) (.inr 1)).and
      (NDef.pair2In (ps := psOf hP) hN hI h0 (.inr 2) (.inr 0) (.inr 5) (.inl 4))).exN).exN
  refine ((NDef.inX (ps := psOf hP) hN hh (k := 2) (c₀ := 0) rfl (.inr 1)).and
    (((ndef_lexEnum hP hN).subst (k := 4) ![.inr 2, .inr 1, .inr 0]).and hT).exN.exN).of_iff
    fun v _ ↦ ?_
  simp [InSZ, psOf]

omit hI h0 in
theorem ndef_orth : NDef (psOf hP) 2 fun v ↦ OrthZ P (v 0) (v 1) := by
  refine ((NDef.isZero (ps := psOf hP) hN hh (k := 3) (c₀ := 0) rfl (.inr 0)).and
    ((NDef.vipEq (ps := psOf hP) hN hh (k := 4) (c₀ := 0) rfl (.inr 2) (.inr 3) (.inr 0)).and
      (NDef.vipEq (ps := psOf hP) hN hh (c₀ := 0) rfl (.inr 2) (.inr 1) (.inr 0))).exN).exN
    |>.of_iff fun v hv ↦ ?_
  simp only [OrthZ, slotVal_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  constructor
  · rintro ⟨o, -, rfl, c, -, ⟨hy, hz, rfl⟩, -, -, hc⟩
    exact ⟨hy, hz, hc⟩
  · rintro ⟨hy, hz, hc⟩
    exact ⟨vzero P.h, hh.vzero_mem_N hN, rfl, vip P.h (v 0) (v 1), hh.vip_mem_N hy hz,
      ⟨hy, hz, rfl⟩, hy, hh.vzero_mem, hc⟩

omit hI h0 in
theorem ndef_sameIp : NDef (psOf hP) 3 fun v ↦ SameIpZ P (v 0) (v 1) (v 2) := by
  refine ((NDef.vipEq (ps := psOf hP) hN hh (k := 4) (c₀ := 0) rfl (.inr 3) (.inr 1) (.inr 0)).and
    (NDef.vipEq (ps := psOf hP) hN hh (c₀ := 0) rfl (.inr 3) (.inr 2) (.inr 0))).exN.of_iff
    fun v hv ↦ ?_
  simp only [SameIpZ, slotVal_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  constructor
  · rintro ⟨c, -, ⟨hz, hv, rfl⟩, -, hw, hc⟩
    exact ⟨hz, hv, hw, hc⟩
  · rintro ⟨hz, hv', hw, hc⟩
    exact ⟨_, hh.vip_mem_N hz hv', ⟨hz, hv', rfl⟩, hz, hw, hc⟩

theorem ndef_inL : NDef (psOf hP) 2 fun v ↦ InLZ hh (v 0) (v 1) := by
  refine ((NDef.inX (ps := psOf hP) hN hh (k := 2) (c₀ := 0) rfl (.inr 1)).and
    ((NDef.mem (psOf hP) (k := 3) (.inr 0) (.inl 1)).imp
      (((ndef_inS hP hN hI h0 hh).subst (k := 4) ![.inr 2, .inr 0]).and
        (NDef.distLt (ps := psOf hP) hN hh (c₀ := 0) (c₁ := 2) (c₂ := 1) rfl rfl rfl
          (.inr 3) (.inr 0) (.inr 1))).exN).allN).of_iff fun v _ ↦ ?_
  simp [InLZ, psOf]

omit hN hI h0 hh in
theorem ndef_erased : NDef (psOf hP) 3 fun v ↦ ErasedZ N (v 0) (v 1) (v 2) := by
  refine ((NDef.mem (psOf hP) (k := 4) (.inr 0) (.inr 3)).iff
    ((NDef.mem (psOf hP) (.inr 0) (.inr 1)).and
      (NDef.eq (psOf hP) (.inr 0) (.inr 2)).not)).allN.of_iff fun v _ ↦ ?_
  simp [ErasedZ]

theorem ndef_inM : NDef (psOf hP) 2 fun v ↦ InMZ hh (v 0) (v 1) := by
  refine ((ndef_inL hP hN hI h0 hh).and
    ((NDef.mem (psOf hP) (k := 3) (.inr 0) (.inr 1)).imp
      ((NDef.mem (psOf hP) (.inr 0) (.inl 7)).not.imp
        (((ndef_erased hP).subst (k := 4) ![.inr 2, .inr 1, .inr 0]).imp
          (((ndef_inS hP hN hI h0 hh).subst (k := 5) ![.inr 1, .inr 0]).imp
            ((ndef_orth hP hN hh).subst ![.inr 0, .inr 4])).allN).allN)).allN).of_iff
    fun v _ ↦ ?_
  simp [InMZ, psOf]

theorem ndef_isQ : NDef (psOf hP) 3 fun v ↦ IsQZ hh (v 0) (v 1) (v 2) := by
  refine (((ndef_inM hP hN hI h0 hh).subst (k := 3) ![.inr 0, .inr 2]).and
    (((ndef_inM hP hN hI h0 hh).subst (k := 4) ![.inr 1, .inr 0]).imp
      ((ndef_sameIp hP hN hh).subst ![.inr 2, .inr 3, .inr 0])).allN).of_iff fun v _ ↦ ?_
  simp [IsQZ]

theorem ndef_inSet : NDef (psOf hP) 2 fun v ↦ InSetZ hh (v 0) (v 1) := by
  refine ((NDef.inX (ps := psOf hP) hN hh (k := 2) (c₀ := 0) rfl (.inr 1)).and
    (((ndef_inS hP hN hI h0 hh).subst (k := 3) ![.inr 1, .inr 0]).and
      ((ndef_isQ hP hN hI h0 hh).subst ![.inr 1, .inr 0, .inr 2])).exN).of_iff fun v _ ↦ ?_
  simp [InSetZ, psOf]

theorem ndef_good : NDef (psOf hP) 4 fun v ↦ GoodZ hh (v 0) (v 1) (v 2) (v 3) := by
  refine ((NDef.inX (ps := psOf hP) hN hh (k := 5) (c₀ := 0) rfl (.inr 0)).and
    ((NDef.pair2In (ps := psOf hP) hN hI h0 (.inr 2) (.inr 4) (.inr 0) (.inl 4)).and
      ((ndef_isQ hP hN hI h0 hh).subst ![.inr 1, .inr 0, .inr 3]))).exN.of_iff fun v _ ↦ ?_
  simp [GoodZ, psOf]

theorem ndef_rk : NDef (psOf hP) 3 fun v ↦ RkZ hh (v 0) (v 1) (v 2) := by
  have hT := ((NDef.pairIn (psOf hP) hN (k := 6) (.inr 2) (.inr 0) (.inl 5)).and
    ((NDef.mem (psOf hP) (.inr 5) (.inr 0)).and
      (((ndef_good hP hN hI h0 hh).subst ![.inr 3, .inr 1, .inr 4, .inr 5]).and
        ((NDef.mem (psOf hP) (k := 7) (.inr 0) (.inr 1)).imp
          (((ndef_good hP hN hI h0 hh).subst ![.inr 4, .inr 2, .inr 5, .inr 0]).imp
            (NDef.pairIn (psOf hP) hN (.inr 0) (.inr 6) (.inl 6)).not)).allN))).exN
  refine (((ndef_lexEnum hP hN).subst (k := 5) ![.inr 2, .inr 1, .inr 0]).and hT).exN.exN.of_iff
    fun v _ ↦ ?_
  simp [RkZ, psOf]

theorem ndef_inRel : NDef (psOf hP) 3 fun v ↦ InRelZ hh (v 0) (v 1) (v 2) := by
  refine (((ndef_inSet hP hN hI h0 hh).subst (k := 3) ![.inr 0, .inr 1]).and
    (((ndef_inSet hP hN hI h0 hh).subst ![.inr 0, .inr 2]).and
      ((((ndef_rk hP hN hI h0 hh).subst (k := 5) ![.inr 2, .inr 3, .inr 1]).and
        (((ndef_rk hP hN hI h0 hh).subst ![.inr 2, .inr 4, .inr 0]).and
          (NDef.pairIn (psOf hP) hN (.inr 1) (.inr 0) (.inl 6)))).exN.exN))).of_iff
    fun v _ ↦ ?_
  simp [InRelZ, psOf]

theorem ndef_isP : NDef (psOf hP) 2 fun v ↦ IsPZ hh (v 0) (v 1) := by
  have hq := (((NDef.isPair (psOf hP) hN (k := 7) (.inr 2) (.inr 1) (.inr 0)).and
    ((ndef_inRel hP hN hI h0 hh).subst ![.inr 5, .inr 1, .inr 0])).exN.exN)
  refine ((NDef.isPair (psOf hP) hN (k := 4) (.inr 3) (.inr 1) (.inr 0)).and
    (((NDef.mem (psOf hP) (k := 5) (.inr 0) (.inr 2)).iff
      ((ndef_inSet hP hN hI h0 hh).subst ![.inr 3, .inr 0])).allN.and
      ((NDef.mem (psOf hP) (k := 5) (.inr 0) (.inr 1)).iff hq).allN)).exN.exN.of_iff
    fun v _ ↦ ?_
  simp [IsPZ]

theorem ndef_isFam : NDef (psOf hP) 1 fun v ↦ IsFamZ hh (v 0) := by
  refine ((NDef.mem (psOf hP) (k := 2) (.inr 0) (.inr 1)).iff
    ((((NDef.mem (psOf hP) (k := 4) (.inr 0) (.inr 1)).imp
      (NDef.mem (psOf hP) (.inr 0) (.inl 3))).allN.and
      (((ndef_isP hP hN hI h0 hh).subst (k := 4) ![.inr 1, .inr 0]).and
        (NDef.isPair (psOf hP) hN (.inr 2) (.inr 1) (.inr 0))).exN).exN)).allN.of_iff
    fun v _ ↦ ?_
  simp [IsFamZ, psOf]

end Def

end OnbCohen.Hilbert
