import OnbCohen.HS.UGSDefs
import OnbCohen.HS.UListingNDef

/-!
# `N`-definability of the uniform Gram–Schmidt predicates (Push H4f, Step 2b)

Every predicate of `HS/UGSDefs.lean` is `NDef` over ONE parameter vector `ugsPsOf` of length 11:
the six stage-independent parameters of `uPsOf` (`h`, `ω`, `distPar`, `levF`, `ordF`, `ltF`),
then `gqPar`, `ratZ 0`, the set `stg` of stage codes, the base stage code `b₀` and the order key
`c₀` of its bottom level.

## Main results
* `NDef.liftParams`: an `NDef` relation stays `NDef` over any parameter vector that contains the
  old parameters.
* `ndef_uOutAt`, `ndef_uOutAt0`: the normalised-residual predicates.
* `ndef_uGlobal_gen`: **the global basis predicate is `NDef`** (one free variable).
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen

/-- **Parameter lifting.** If every parameter of `ps` occurs in `qs` (at position `f i`), then an
`NDef ps` relation is `NDef qs`. -/
theorem NDef.liftParams {N : ZFSet.{0}} {p q : ℕ} {ps : Fin p → {x // x ∈ N}}
    {qs : Fin q → {x // x ∈ N}} (f : Fin p → Fin q) (hf : ∀ i, qs (f i) = ps i) {k : ℕ}
    {R : (Fin k → ZFSet.{0}) → Prop} (h : NDef ps k R) : NDef qs k R := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨reindex φ (Fin.append (fun i ↦ Fin.castAdd k (f i)) (Fin.natAdd q)), fun xs ↦ ?_⟩
  let := setStr N
  have hcomp : Fin.append qs xs ∘ Fin.append (fun i ↦ Fin.castAdd k (f i)) (Fin.natAdd q) =
      Fin.append ps xs := by
    funext r
    refine Fin.addCases (fun c ↦ ?_) (fun j ↦ ?_) r <;> simp [hf]
  rw [realize_reindex, hcomp]
  exact hφ xs

end OnbCohen.Hilbert

namespace OnbCohen.HS

open OnbCohen.Hilbert OnbCohen.Forcing OnbCohen.Cohen

/-! ### The earlier vectors, over the six listing parameters -/

section Ear

variable {N : ZFSet.{0}} {P : UP} (hP : UParamsIn N P) (hN : N.IsTransitive)
  (hI : InsertClosed N) (h0 : (∅ : ZFSet.{0}) ∈ N) (hh : IsIPS N P.h)
include hN hI h0

/-- `UEarZ` in variables `![b, c, x, y]`, over the six listing parameters. -/
theorem ndef_uEarU : NDef (uPsOf hP) 4 fun v ↦ UEarZ hh (v 0) (v 1) (v 2) (v 3) := by
  refine ((NDef.inX (ps := uPsOf hP) hN hh (k := 4) (c₀ := 0) rfl (.inr 3)).and
    (((ndef_uListSet_gen hP hN hI h0 hh).subst (k := 4) ![.inr 0, .inr 1, .inr 3]).and
      ((ndef_uListRel_gen hP hN hI h0 hh).subst
        ![.inr 0, .inr 1, .inr 3, .inr 2]))).of_iff fun v _ ↦ ?_
  simp [UEarZ]

/-- `UEar0Z` in variables `![b, c₀, x, y]`, over the six listing parameters. -/
theorem ndef_uEar0U : NDef (uPsOf hP) 4 fun v ↦ UEar0Z hh (v 0) (v 1) (v 2) (v 3) := by
  refine ((NDef.inX (ps := uPsOf hP) hN hh (k := 4) (c₀ := 0) rfl (.inr 3)).and
    (((ndef_uListSet0_gen hP hN hI h0 hh).subst (k := 4) ![.inr 0, .inr 3]).and
      ((ndef_uListRel0_gen hP hN hI h0 hh).subst
        ![.inr 0, .inr 1, .inr 3, .inr 2]))).of_iff fun v _ ↦ ?_
  simp [UEar0Z]

end Ear

/-- The eleven parameters of the uniform Gram–Schmidt formulas lie in `N`. -/
structure UGParamsIn (N : ZFSet.{0}) (P : UP) (stg b₀ c₀ : ZFSet.{0}) : Prop where
  /-- The six parameters of the uniform listing. -/
  u : UParamsIn N P
  gq : gqPar ∈ N
  z0 : ratZ 0 ∈ N
  stg : stg ∈ N
  b₀ : b₀ ∈ N
  c₀ : c₀ ∈ N

variable {N : ZFSet.{0}} {P : UP} {stg b₀ c₀ : ZFSet.{0}}

/-- The parameter vector `![h, ω, distPar, levF, ordF, ltF, gqPar, ratZ 0, stg, b₀, c₀]`. -/
noncomputable def ugsPsOf (hP : UGParamsIn N P stg b₀ c₀) : Fin 11 → {x // x ∈ N} :=
  ![⟨P.h, hP.u.h⟩, ⟨ZFSet.omega, hP.u.om⟩, ⟨distPar, hP.u.dP⟩, ⟨P.levF, hP.u.levF⟩,
    ⟨P.ordF, hP.u.ordF⟩, ⟨P.ltF, hP.u.ltF⟩, ⟨gqPar, hP.gq⟩, ⟨ratZ 0, hP.z0⟩, ⟨stg, hP.stg⟩,
    ⟨b₀, hP.b₀⟩, ⟨c₀, hP.c₀⟩]

section Def

variable (hP : UGParamsIn N P stg b₀ c₀)

@[simp] theorem ugsPsOf_zero : (ugsPsOf hP 0).1 = P.h := rfl
@[simp] theorem ugsPsOf_three : (ugsPsOf hP 3).1 = P.levF := rfl
@[simp] theorem ugsPsOf_six : (ugsPsOf hP 6).1 = gqPar := rfl
@[simp] theorem ugsPsOf_seven : (ugsPsOf hP 7).1 = ratZ 0 := rfl
@[simp] theorem ugsPsOf_eight : (ugsPsOf hP 8).1 = stg := rfl
@[simp] theorem ugsPsOf_nine : (ugsPsOf hP 9).1 = b₀ := rfl
@[simp] theorem ugsPsOf_ten : (ugsPsOf hP 10).1 = c₀ := rfl

/-- The six listing parameters sit at the first six places of `ugsPsOf`. -/
theorem ugsPsOf_castLE (i : Fin 6) :
    ugsPsOf hP (Fin.castLE (by norm_num) i) = uPsOf hP.u i := by
  fin_cases i <;> rfl

/-- Lifting an `NDef (uPsOf …)` relation to `ugsPsOf`. -/
theorem ndef_liftU {k : ℕ} {R : (Fin k → ZFSet.{0}) → Prop} (h : NDef (uPsOf hP.u) k R) :
    NDef (ugsPsOf hP) k R :=
  h.liftParams (Fin.castLE (by norm_num)) (ugsPsOf_castLE hP)

variable (hN : N.IsTransitive) (hI : InsertClosed N) (h0 : (∅ : ZFSet.{0}) ∈ N)
  (hh : IsIPS N P.h)
include hN hh

/-! ### The atoms of `Hilbert/GSDefs.lean` over `ugsPsOf` -/

omit hI h0 in
theorem ndef_gOrth : NDef (ugsPsOf hP) 2 fun v ↦ UOrthZ P (v 0) (v 1) :=
  ndef_liftU hP (ndef_uOrth hP.u hN hh)

omit hI h0 in
theorem ndef_gUnit : NDef (ugsPsOf hP) 1 fun v ↦ UnitZ N P.gp (v 0) := by
  have hone : NDef (ugsPsOf hP) 2 fun v ↦ v 0 = oneIdx := by
    simpa using NDef.atom (ugsPsOf hP) (k := 2) (isNatBF (Encodable.encode ((1 : ℚ), (0 : ℚ))))
      (fun ys ↦ ys 0 = oneIdx) (fun ys ↦ realize_isNatBF hN _ ys) ![.inr 0]
  refine (hone.and ((NDef.pairIn (ugsPsOf hP) hN (k := 3) (.inr 1) (.inr 0) (.inl 6)).and
    (NDef.vipEq (ps := ugsPsOf hP) hN hh (c₀ := 0) rfl (.inr 2) (.inr 2) (.inr 0))).exN).exN.of_iff
    fun v _ ↦ ?_
  simp [UnitZ]

omit hI h0 in
theorem ndef_gRealPos : NDef (ugsPsOf hP) 2 fun v ↦ RealPosZ N P.gp (v 0) (v 1) := by
  refine ((NDef.vipEq (ps := ugsPsOf hP) hN hh (k := 3) (c₀ := 0) rfl
      (.inr 1) (.inr 2) (.inr 0)).and
    ((NDef.vipEq (ps := ugsPsOf hP) hN hh (c₀ := 0) rfl (.inr 2) (.inr 1) (.inr 0)).and
      ((NDef.isPair (ugsPsOf hP) hN (k := 5) (.inr 2) (.inr 1) (.inr 0)).and
        (NDef.mem (ugsPsOf hP) (.inl 7) (.inr 1))).exN.exN)).exN.of_iff fun v _ ↦ ?_
  simp [RealPosZ]

omit hI h0 in
theorem ndef_gScale : NDef (ugsPsOf hP) 3 fun v ↦ ScaleZ P.gp (v 0) (v 1) (v 2) := by
  simpa [ScaleZ] using NDef.atomOn (ugsPsOf hP) scaleBF (fun ys ↦ ys 0 = P.h)
    (fun ys ↦ ys 1 ∈ ipsX P.h ∧ ys 2 ∈ ipsX P.h ∧ ys 3 = vsmul P.h (vip P.h (ys 1) (ys 2)) (ys 1))
    (fun ys hy ↦ realize_scaleBF hN hh ys hy) ![.inl 0, .inr 0, .inr 1, .inr 2]
    (fun _ ↦ by simp)

omit hI h0 in
theorem ndef_gVadd : NDef (ugsPsOf hP) 3 fun v ↦ VaddZ P.gp (v 0) (v 1) (v 2) := by
  simpa [VaddZ] using NDef.atomOn (ugsPsOf hP) vaddBF (fun ys ↦ ys 0 = P.h)
    (fun ys ↦ ys 1 ∈ ipsX P.h ∧ ys 2 ∈ ipsX P.h ∧ ys 3 = vadd P.h (ys 1) (ys 2))
    (fun ys hy ↦ realize_vaddBF hN hh ys hy) ![.inl 0, .inr 0, .inr 1, .inr 2]
    (fun _ ↦ by simp)

include hI h0

/-! ### Gram–Schmidt at `(b, c)` -/

/-- `UEarZ` in variables `![b, c, x, y]`. -/
theorem ndef_uEar : NDef (ugsPsOf hP) 4 fun v ↦ UEarZ hh (v 0) (v 1) (v 2) (v 3) :=
  ndef_liftU hP (ndef_uEarU hP.u hN hI h0 hh)

/-- `UInKZ` in variables `![b, c, x, w]`. -/
theorem ndef_uInK : NDef (ugsPsOf hP) 4 fun v ↦ UInKZ hh (v 0) (v 1) (v 2) (v 3) := by
  have hall := (((ndef_uEar hP hN hI h0 hh).subst (k := 6)
      ![.inr 2, .inr 3, .inr 4, .inr 0]).imp
    ((ndef_gOrth hP hN hh).subst ![.inr 0, .inr 1])).allN
  refine ((NDef.inX (ps := ugsPsOf hP) hN hh (k := 4) (c₀ := 0) rfl (.inr 3)).and
    ((NDef.inX (ps := ugsPsOf hP) hN hh (k := 5) (c₀ := 0) rfl (.inr 0)).imp
      (hall.imp ((ndef_gOrth hP hN hh).subst ![.inr 0, .inr 4]))).allN).of_iff fun v _ ↦ ?_
  simp [UInKZ]

/-- `UOutAtZ` in variables `![b, c, x, z]`. -/
theorem ndef_uOutAt : NDef (ugsPsOf hP) 4 fun v ↦ UOutAtZ hh (v 0) (v 1) (v 2) (v 3) := by
  have hear := (((ndef_uEar hP hN hI h0 hh).subst (k := 5)
      ![.inr 1, .inr 2, .inr 3, .inr 0]).imp
    ((ndef_gOrth hP hN hh).subst ![.inr 0, .inr 4])).allN
  have hw := (((ndef_uInK hP hN hI h0 hh).subst (k := 5) ![.inr 1, .inr 2, .inr 3, .inr 0]).and
    (((ndef_gScale hP hN hh).subst (k := 6) ![.inr 5, .inr 4, .inr 0]).and
      ((ndef_gVadd hP hN hh).subst ![.inr 1, .inr 0, .inr 4])).exN).exN
  refine (((ndef_liftU hP (ndef_uListSet_gen hP.u hN hI h0 hh)).subst (k := 4)
      ![.inr 0, .inr 1, .inr 2]).and
    ((NDef.inX (ps := ugsPsOf hP) hN hh (c₀ := 0) rfl (.inr 2)).and
      (((ndef_gUnit hP hN hh).subst ![.inr 3]).and
        (hear.and (((ndef_gRealPos hP hN hh).subst ![.inr 3, .inr 2]).and hw))))).of_iff
    fun v _ ↦ ?_
  simp [UOutAtZ]

/-! ### Gram–Schmidt at the bottom level of a stage -/

/-- `UEar0Z` in variables `![b, c₀, x, y]`. -/
theorem ndef_uEar0 : NDef (ugsPsOf hP) 4 fun v ↦ UEar0Z hh (v 0) (v 1) (v 2) (v 3) :=
  ndef_liftU hP (ndef_uEar0U hP.u hN hI h0 hh)

/-- `UInK0Z` in variables `![b, c₀, x, w]`. -/
theorem ndef_uInK0 : NDef (ugsPsOf hP) 4 fun v ↦ UInK0Z hh (v 0) (v 1) (v 2) (v 3) := by
  have hall := (((ndef_uEar0 hP hN hI h0 hh).subst (k := 6)
      ![.inr 2, .inr 3, .inr 4, .inr 0]).imp
    ((ndef_gOrth hP hN hh).subst ![.inr 0, .inr 1])).allN
  refine ((NDef.inX (ps := ugsPsOf hP) hN hh (k := 4) (c₀ := 0) rfl (.inr 3)).and
    ((NDef.inX (ps := ugsPsOf hP) hN hh (k := 5) (c₀ := 0) rfl (.inr 0)).imp
      (hall.imp ((ndef_gOrth hP hN hh).subst ![.inr 0, .inr 4]))).allN).of_iff fun v _ ↦ ?_
  simp [UInK0Z]

/-- `UOutAt0Z` in variables `![b, c₀, x, z]`. -/
theorem ndef_uOutAt0 : NDef (ugsPsOf hP) 4 fun v ↦ UOutAt0Z hh (v 0) (v 1) (v 2) (v 3) := by
  have hear := (((ndef_uEar0 hP hN hI h0 hh).subst (k := 5)
      ![.inr 1, .inr 2, .inr 3, .inr 0]).imp
    ((ndef_gOrth hP hN hh).subst ![.inr 0, .inr 4])).allN
  have hw := (((ndef_uInK0 hP hN hI h0 hh).subst (k := 5) ![.inr 1, .inr 2, .inr 3, .inr 0]).and
    (((ndef_gScale hP hN hh).subst (k := 6) ![.inr 5, .inr 4, .inr 0]).and
      ((ndef_gVadd hP hN hh).subst ![.inr 1, .inr 0, .inr 4])).exN).exN
  refine (((ndef_liftU hP (ndef_uListSet0_gen hP.u hN hI h0 hh)).subst (k := 4)
      ![.inr 0, .inr 2]).and
    ((NDef.inX (ps := ugsPsOf hP) hN hh (c₀ := 0) rfl (.inr 2)).and
      (((ndef_gUnit hP hN hh).subst ![.inr 3]).and
        (hear.and (((ndef_gRealPos hP hN hh).subst ![.inr 3, .inr 2]).and hw))))).of_iff
    fun v _ ↦ ?_
  simp [UOutAt0Z]

/-! ### The global basis predicate -/

/-- **`z ∈ B` (the global basis) is `N`-definable** from the eleven parameters `ugsPsOf`. -/
theorem ndef_uGlobal_gen : NDef (ugsPsOf hP) 1 fun v ↦ UGlobalZ hh b₀ c₀ stg (v 0) := by
  -- `∃ x, UOutAt0Z b₀ c₀ x z`
  have hA := ((ndef_uOutAt0 hP hN hI h0 hh).subst (k := 2)
    ![.inl 9, .inl 10, .inr 0, .inr 1]).exN
  -- under `b` (`k = 2`: `b = 0`, `z = 1`), `c` (`k = 3`), then `s` or `x` (`k = 4`)
  have hkey := (NDef.pair2In (ps := ugsPsOf hP) hN hI h0 (k := 4)
    (.inr 2) (.inr 1) (.inr 0) (.inl 3)).exN
  have hx := ((ndef_uOutAt hP hN hI h0 hh).subst (k := 4)
    ![.inr 2, .inr 1, .inr 0, .inr 3]).exN
  have hc := ((((ndef_liftU hP (ndef_uIsEmpty hP.u)).subst (k := 3) ![.inr 0]).not).and
    (hkey.and hx)).exN
  have hB := ((NDef.mem (ugsPsOf hP) (k := 2) (.inr 0) (.inl 8)).and
    (((NDef.eq (ugsPsOf hP) (.inr 0) (.inl 9)).or
      (NDef.mem (ugsPsOf hP) (.inl 9) (.inr 0))).and hc)).exN
  refine ((NDef.inX (ps := ugsPsOf hP) hN hh (k := 1) (c₀ := 0) rfl (.inr 0)).and
    (hA.or hB)).of_iff fun v _ ↦ ?_
  simp [UGlobalZ]

end Def

end OnbCohen.HS
