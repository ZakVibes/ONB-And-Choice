import OnbCohen.Hilbert.GSProj

/-!
# The Gram–Schmidt output set, defined in `N` (Stage 4, Push 29, part 3)

A4 (`gs_named`) asks, for every HS family name `f`, that `⋃_{E ⊇ E₀} gsOut (fset f E) (frel f E)`
be named. Following audit O12 (A9), this union is `j '' B` for **one** `B ⊆ X` defined by
Separation in `N`; this file writes the defining property of `B` as Lean predicates over a
transitive `N` (quantifiers relativised to `N`) and proves it `N`-definable (`NDef`) from seven
parameters `![h, ω, A, e₀, F, gqPar, ratZ 0]` (`F = f^G`).

Reading (decoded in `GSDecode.lean`): `z ∈ B` iff `z ∈ X` and for some finite `e` with
`e₀ ⊆ e ⊆ A` the value of `F` at `e` is a unique pair `(s, r)`, and some `x ∈ s ∩ X` has `z` as
its normalised Gram–Schmidt residual with respect to `r`:
* `‖z‖ = 1` (`UnitZ`: `ip(z, z)` is the code of `1`, looked up in `gqPar`);
* `z ⊥ y` for every earlier `y` (`y ∈ s ∩ X`, `(y, x) ∈ r`);
* `c = ip(z, x)` is real and positive (`RealPosZ`: `ip(z, x) = ip(x, z)` and `ratZ 0` lies in its
  real cut);
* `x = w + c · z` for some `w` in the closed span of the earlier vectors (`InKZ`: `w ⊥ u` for
  every `u ∈ X` orthogonal to all earlier vectors; this characterises the closed span on `X`
  because projections onto it stay in `N`, `GSProj.lean`).
No square roots, no projection operator and no choice are used inside `N`; finiteness of `e` is
`FinZ` (an injection into some `k ∈ ω` coded by a set `t`).
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen

/-- The parameters of the Gram–Schmidt formulas. -/
structure GP where
  /-- The space `h`. -/
  h : ZFSet.{0}
  /-- The set `A` of Cohen reals. -/
  A : ZFSet.{0}
  /-- `e₀ = {aₙ : n ∈ E₀}`. -/
  e₀ : ZFSet.{0}
  /-- The value `F = f^G` of the family name. -/
  F : ZFSet.{0}

/-- The code of the scalar `1` in `gqPar`. -/
noncomputable def oneIdx : ZFSet.{0} := natZ (Encodable.encode ((1 : ℚ), (0 : ℚ)))

section Defs

variable (N : ZFSet.{0}) (P : GP)

/-- `⟨y, z⟩ = 0` (as `ip(y, z) = ip(y, 0)`). -/
def OrthH (y z : ZFSet.{0}) : Prop :=
  y ∈ ipsX P.h ∧ z ∈ ipsX P.h ∧ vip P.h y z = vip P.h y (vzero P.h)

/-- `y` is earlier than `x`: `y ∈ s ∩ X`, `(y, x) ∈ r`. -/
def EarZ (s r x y : ZFSet.{0}) : Prop :=
  y ∈ ipsX P.h ∧ y ∈ s ∧ ZFSet.pair y x ∈ r

/-- `w` is in the closed span of the earlier vectors (read on `X`). -/
def InKZ (s r x w : ZFSet.{0}) : Prop :=
  w ∈ ipsX P.h ∧ ∀ u ∈ N, u ∈ ipsX P.h → (∀ y ∈ N, EarZ P s r x y → OrthH P y u) → OrthH P u w

/-- `‖z‖ = 1`. -/
def UnitZ (z : ZFSet.{0}) : Prop :=
  ∃ m ∈ N, m = oneIdx ∧ ∃ c ∈ N, ZFSet.pair m c ∈ gqPar ∧
    (z ∈ ipsX P.h ∧ z ∈ ipsX P.h ∧ c = vip P.h z z)

/-- `⟨z, x⟩` is real and positive. -/
def RealPosZ (z x : ZFSet.{0}) : Prop :=
  ∃ c ∈ N, (z ∈ ipsX P.h ∧ x ∈ ipsX P.h ∧ c = vip P.h z x) ∧
    (x ∈ ipsX P.h ∧ z ∈ ipsX P.h ∧ c = vip P.h x z) ∧
    ∃ a ∈ N, ∃ b ∈ N, c = ZFSet.pair a b ∧ ratZ 0 ∈ a

/-- `y = ⟨z, x⟩ · z`. -/
def ScaleZ (z x y : ZFSet.{0}) : Prop :=
  z ∈ ipsX P.h ∧ x ∈ ipsX P.h ∧ y = vsmul P.h (vip P.h z x) z

/-- `x = w + y`. -/
def VaddZ (w y x : ZFSet.{0}) : Prop :=
  w ∈ ipsX P.h ∧ y ∈ ipsX P.h ∧ x = vadd P.h w y

/-- `z` is the normalised Gram–Schmidt residual of `x ∈ s ∩ X` (order `r`). -/
def OutAtZ (s r x z : ZFSet.{0}) : Prop :=
  x ∈ s ∧ x ∈ ipsX P.h ∧ UnitZ N P z ∧ (∀ y ∈ N, EarZ P s r x y → OrthH P y z) ∧
    RealPosZ N P z x ∧ ∃ w ∈ N, InKZ N P s r x w ∧ ∃ y ∈ N, ScaleZ P z x y ∧ VaddZ P w y x

/-- `e` is finite: it injects into some `k ∈ ω` via (the graph `t` of) an index map. -/
def FinZ (e : ZFSet.{0}) : Prop :=
  ∃ k ∈ N, k ∈ ZFSet.omega ∧ ∃ t ∈ N, ∀ a ∈ N, a ∈ e → ∃ i ∈ N, i ∈ k ∧
    ZFSet.pair i a ∈ t ∧ ∀ b ∈ N, ZFSet.pair i b ∈ t → b = a

/-- `e` is a finite set with `e₀ ⊆ e ⊆ A`. -/
def LevZ (e : ZFSet.{0}) : Prop :=
  (∀ a ∈ N, a ∈ e → a ∈ P.A) ∧ (∀ a ∈ N, a ∈ P.e₀ → a ∈ e) ∧ FinZ N e

/-- `(s, r)` is the unique value of `F` at `e`. -/
def UniqZ (e s r : ZFSet.{0}) : Prop :=
  ∃ p ∈ N, p = ZFSet.pair s r ∧ ZFSet.pair e p ∈ P.F ∧ ∀ q ∈ N, ZFSet.pair e q ∈ P.F → q = p

/-- **`z ∈ B`**: a normalised Gram–Schmidt residual at some level. -/
def GsOutZ (z : ZFSet.{0}) : Prop :=
  z ∈ ipsX P.h ∧ ∃ e ∈ N, LevZ N P e ∧ ∃ s ∈ N, ∃ r ∈ N, UniqZ N P e s r ∧
    ∃ x ∈ N, OutAtZ N P s r x z

end Defs

/-! ### Definability -/

/-- The parameters lie in `N`. -/
structure GPIn (N : ZFSet.{0}) (P : GP) : Prop where
  h : P.h ∈ N
  om : ZFSet.omega ∈ N
  A : P.A ∈ N
  e₀ : P.e₀ ∈ N
  F : P.F ∈ N
  gq : gqPar ∈ N
  z0 : ratZ 0 ∈ N

variable {N : ZFSet.{0}} {P : GP}

/-- The parameter list `![h, ω, A, e₀, F, gqPar, ratZ 0]`. -/
noncomputable def gpPs (hP : GPIn N P) : Fin 7 → {x // x ∈ N} :=
  ![⟨P.h, hP.h⟩, ⟨ZFSet.omega, hP.om⟩, ⟨P.A, hP.A⟩, ⟨P.e₀, hP.e₀⟩, ⟨P.F, hP.F⟩,
    ⟨gqPar, hP.gq⟩, ⟨ratZ 0, hP.z0⟩]

section Def

variable (hP : GPIn N P) (hN : N.IsTransitive) (hh : IsIPS N P.h)
include hN hh

theorem ndef_orthH : NDef (gpPs hP) 2 fun v ↦ OrthH P (v 0) (v 1) := by
  refine ((NDef.isZero (ps := gpPs hP) hN hh (k := 3) (c₀ := 0) rfl (.inr 0)).and
    ((NDef.vipEq (ps := gpPs hP) hN hh (k := 4) (c₀ := 0) rfl (.inr 2) (.inr 3) (.inr 0)).and
      (NDef.vipEq (ps := gpPs hP) hN hh (c₀ := 0) rfl (.inr 2) (.inr 1) (.inr 0))).exN).exN
    |>.of_iff fun v hv ↦ ?_
  simp only [OrthH, slotVal_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons]
  constructor
  · rintro ⟨o, -, rfl, c, -, ⟨hy, hz, rfl⟩, -, -, hc⟩
    exact ⟨hy, hz, hc⟩
  · rintro ⟨hy, hz, hc⟩
    exact ⟨vzero P.h, hh.vzero_mem_N hN, rfl, vip P.h (v 0) (v 1), hh.vip_mem_N hy hz,
      ⟨hy, hz, rfl⟩, hy, hh.vzero_mem, hc⟩

theorem ndef_ear : NDef (gpPs hP) 4 fun v ↦ EarZ P (v 0) (v 1) (v 2) (v 3) := by
  refine ((NDef.inX (ps := gpPs hP) hN hh (k := 4) (c₀ := 0) rfl (.inr 3)).and
    ((NDef.mem (gpPs hP) (.inr 3) (.inr 0)).and
      (NDef.pairIn (gpPs hP) hN (.inr 3) (.inr 2) (.inr 1)))).of_iff fun v _ ↦ ?_
  simp [EarZ]

theorem ndef_inK : NDef (gpPs hP) 4 fun v ↦ InKZ N P (v 0) (v 1) (v 2) (v 3) := by
  have hall := (((ndef_ear hP hN hh).subst (k := 6) ![.inr 2, .inr 3, .inr 4, .inr 0]).imp
    ((ndef_orthH hP hN hh).subst ![.inr 0, .inr 1])).allN
  refine ((NDef.inX (ps := gpPs hP) hN hh (k := 4) (c₀ := 0) rfl (.inr 3)).and
    ((NDef.inX (ps := gpPs hP) hN hh (k := 5) (c₀ := 0) rfl (.inr 0)).imp
      (hall.imp ((ndef_orthH hP hN hh).subst ![.inr 0, .inr 4]))).allN).of_iff fun v _ ↦ ?_
  simp [InKZ]

theorem ndef_unit : NDef (gpPs hP) 1 fun v ↦ UnitZ N P (v 0) := by
  have hone : NDef (gpPs hP) 2 fun v ↦ v 0 = oneIdx := by
    simpa using NDef.atom (gpPs hP) (k := 2) (isNatBF (Encodable.encode ((1 : ℚ), (0 : ℚ))))
      (fun ys ↦ ys 0 = oneIdx) (fun ys ↦ realize_isNatBF hN _ ys) ![.inr 0]
  refine (hone.and ((NDef.pairIn (gpPs hP) hN (k := 3) (.inr 1) (.inr 0) (.inl 5)).and
    (NDef.vipEq (ps := gpPs hP) hN hh (c₀ := 0) rfl (.inr 2) (.inr 2) (.inr 0))).exN).exN.of_iff
    fun v _ ↦ ?_
  simp [UnitZ, gpPs]

theorem ndef_realPos : NDef (gpPs hP) 2 fun v ↦ RealPosZ N P (v 0) (v 1) := by
  refine ((NDef.vipEq (ps := gpPs hP) hN hh (k := 3) (c₀ := 0) rfl (.inr 1) (.inr 2) (.inr 0)).and
    ((NDef.vipEq (ps := gpPs hP) hN hh (c₀ := 0) rfl (.inr 2) (.inr 1) (.inr 0)).and
      ((NDef.isPair (gpPs hP) hN (k := 5) (.inr 2) (.inr 1) (.inr 0)).and
        (NDef.mem (gpPs hP) (.inl 6) (.inr 1))).exN.exN)).exN.of_iff fun v _ ↦ ?_
  simp [RealPosZ, gpPs]

/-- `y = vsmul h (vip h z x) z` in variables `![h, z, x, y]`. -/
def scaleBF : Lset.BoundedFormula Empty 4 :=
  reindex inXBF ![0, 1] ⊓ reindex inXBF ![0, 2] ⊓
    ∃' (reindex vipEqBF ![0, 1, 2, 4] ⊓ reindex vsmulEqBF ![0, 4, 1, 3])

omit hN hh in
theorem realize_scaleBF (hN : N.IsTransitive) {h : ZFSet.{0}} (hh : IsIPS N h)
    (xs : Fin 4 → {x // x ∈ N}) (h0 : (xs 0).1 = h) :
    (letI := setStr N; scaleBF.Realize default xs) ↔
      (xs 1).1 ∈ ipsX h ∧ (xs 2).1 ∈ ipsX h ∧ (xs 3).1 = vsmul h (vip h (xs 1).1 (xs 2).1) (xs 1).1 := by
  let := setStr N
  simp only [scaleBF, BoundedFormula.realize_inf, BoundedFormula.realize_ex, realize_reindex]
  rw [realize_inXBF hN hh _ (by simpa using h0), realize_inXBF hN hh _ (by simpa using h0)]
  simp only [Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  constructor
  · rintro ⟨⟨hz, hx⟩, c, hc, hy⟩
    have hc' := (realize_vipEqBF hN hh (Fin.snoc (α := fun _ ↦ {x // x ∈ N}) xs c ∘
      ![0, 1, 2, 4]) h0 hz hx).1 hc
    change c.1 = vip h (xs 1).1 (xs 2).1 at hc'
    have hcN : c.1 ∈ CN N := by rw [hc']; exact hh.vip_mem hz hx
    have := (realize_vsmulEqBF hN hh (Fin.snoc (α := fun _ ↦ {x // x ∈ N}) xs c ∘
      ![0, 4, 1, 3]) h0 hcN hz).1 hy
    change (xs 3).1 = vsmul h c.1 (xs 1).1 at this
    exact ⟨hz, hx, hc' ▸ this⟩
  · rintro ⟨hz, hx, hy⟩
    let c : {x // x ∈ N} := ⟨_, hh.vip_mem_N hz hx⟩
    refine ⟨⟨hz, hx⟩, c, ?_, ?_⟩
    · rw [realize_vipEqBF hN hh (Fin.snoc (α := fun _ ↦ {x // x ∈ N}) xs c ∘ ![0, 1, 2, 4]) h0
        hz hx]
      rfl
    · rw [realize_vsmulEqBF hN hh (Fin.snoc (α := fun _ ↦ {x // x ∈ N}) xs c ∘ ![0, 4, 1, 3]) h0
        (hh.vip_mem hz hx) hz]
      exact hy

/-- `x = vadd h w y` with `w, y ∈ X`, in variables `![h, w, y, x]`. -/
def vaddBF : Lset.BoundedFormula Empty 4 :=
  reindex inXBF ![0, 1] ⊓ reindex inXBF ![0, 2] ⊓ vaddEqBF

omit hN hh in
theorem realize_vaddBF (hN : N.IsTransitive) {h : ZFSet.{0}} (hh : IsIPS N h)
    (xs : Fin 4 → {x // x ∈ N}) (h0 : (xs 0).1 = h) :
    (letI := setStr N; vaddBF.Realize default xs) ↔
      (xs 1).1 ∈ ipsX h ∧ (xs 2).1 ∈ ipsX h ∧ (xs 3).1 = vadd h (xs 1).1 (xs 2).1 := by
  let := setStr N
  simp only [vaddBF, BoundedFormula.realize_inf, realize_reindex]
  rw [realize_inXBF hN hh _ (by simpa using h0), realize_inXBF hN hh _ (by simpa using h0)]
  simp only [Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  constructor
  · rintro ⟨⟨hw, hy⟩, hx⟩
    exact ⟨hw, hy, (realize_vaddEqBF hN hh xs h0 hw hy).1 hx⟩
  · rintro ⟨hw, hy, hx⟩
    exact ⟨⟨hw, hy⟩, (realize_vaddEqBF hN hh xs h0 hw hy).2 hx⟩

theorem ndef_scale : NDef (gpPs hP) 3 fun v ↦ ScaleZ P (v 0) (v 1) (v 2) := by
  simpa [ScaleZ] using NDef.atomOn (gpPs hP) scaleBF (fun ys ↦ ys 0 = P.h)
    (fun ys ↦ ys 1 ∈ ipsX P.h ∧ ys 2 ∈ ipsX P.h ∧ ys 3 = vsmul P.h (vip P.h (ys 1) (ys 2)) (ys 1))
    (fun ys hy ↦ realize_scaleBF hN hh ys hy) ![.inl 0, .inr 0, .inr 1, .inr 2]
    (fun _ ↦ by simp [gpPs])

theorem ndef_vadd : NDef (gpPs hP) 3 fun v ↦ VaddZ P (v 0) (v 1) (v 2) := by
  simpa [VaddZ] using NDef.atomOn (gpPs hP) vaddBF (fun ys ↦ ys 0 = P.h)
    (fun ys ↦ ys 1 ∈ ipsX P.h ∧ ys 2 ∈ ipsX P.h ∧ ys 3 = vadd P.h (ys 1) (ys 2))
    (fun ys hy ↦ realize_vaddBF hN hh ys hy) ![.inl 0, .inr 0, .inr 1, .inr 2]
    (fun _ ↦ by simp [gpPs])

/-- `OutAtZ` in variables `![s, r, x, z]`. -/
theorem ndef_outAt : NDef (gpPs hP) 4 fun v ↦ OutAtZ N P (v 0) (v 1) (v 2) (v 3) := by
  have hear := (((ndef_ear hP hN hh).subst (k := 5) ![.inr 1, .inr 2, .inr 3, .inr 0]).imp
    ((ndef_orthH hP hN hh).subst ![.inr 0, .inr 4])).allN
  -- `∃ w, InK(s, r, x, w) ∧ ∃ y, Scale(z, x, y) ∧ Vadd(w, y, x)`
  have hw := (((ndef_inK hP hN hh).subst (k := 5) ![.inr 1, .inr 2, .inr 3, .inr 0]).and
    (((ndef_scale hP hN hh).subst (k := 6) ![.inr 5, .inr 4, .inr 0]).and
      ((ndef_vadd hP hN hh).subst ![.inr 1, .inr 0, .inr 4])).exN).exN
  refine ((NDef.mem (gpPs hP) (.inr 2) (.inr 0)).and
    ((NDef.inX (ps := gpPs hP) hN hh (c₀ := 0) rfl (.inr 2)).and
      (((ndef_unit hP hN hh).subst ![.inr 3]).and
        (hear.and (((ndef_realPos hP hN hh).subst ![.inr 3, .inr 2]).and hw))))).of_iff
    fun v _ ↦ ?_
  simp [OutAtZ]

theorem ndef_fin : NDef (gpPs hP) 1 fun v ↦ FinZ N (v 0) := by
  have hi := ((NDef.mem (gpPs hP) (k := 5) (.inr 0) (.inr 3)).and
    ((NDef.pairIn (gpPs hP) hN (.inr 0) (.inr 1) (.inr 2)).and
      ((NDef.pairIn (gpPs hP) hN (k := 6) (.inr 1) (.inr 0) (.inr 3)).imp
        (NDef.eq (gpPs hP) (.inr 0) (.inr 2))).allN)).exN
  refine ((NDef.mem (gpPs hP) (k := 2) (.inr 0) (.inl 1)).and
    (((NDef.mem (gpPs hP) (k := 4) (.inr 0) (.inr 3)).imp hi).allN.exN)).exN.of_iff fun v _ ↦ ?_
  simp [FinZ, gpPs]

theorem ndef_lev : NDef (gpPs hP) 1 fun v ↦ LevZ N P (v 0) := by
  refine ((((NDef.mem (gpPs hP) (k := 2) (.inr 0) (.inr 1)).imp
    (NDef.mem (gpPs hP) (.inr 0) (.inl 2))).allN).and
    ((((NDef.mem (gpPs hP) (k := 2) (.inr 0) (.inl 3)).imp
      (NDef.mem (gpPs hP) (.inr 0) (.inr 1))).allN).and (ndef_fin hP hN hh))).of_iff
    fun v _ ↦ ?_
  simp [LevZ, gpPs]

theorem ndef_uniq : NDef (gpPs hP) 3 fun v ↦ UniqZ N P (v 0) (v 1) (v 2) := by
  refine ((NDef.isPair (gpPs hP) hN (k := 4) (.inr 0) (.inr 2) (.inr 3)).and
    ((NDef.pairIn (gpPs hP) hN (.inr 1) (.inr 0) (.inl 4)).and
      ((NDef.pairIn (gpPs hP) hN (k := 5) (.inr 2) (.inr 0) (.inl 4)).imp
        (NDef.eq (gpPs hP) (.inr 0) (.inr 1))).allN)).exN.of_iff fun v _ ↦ ?_
  simp [UniqZ, gpPs]

/-- **`z ∈ B` is `N`-definable.** -/
theorem ndef_gsOut : NDef (gpPs hP) 1 fun v ↦ GsOutZ N P (v 0) := by
  have hx := ((ndef_outAt hP hN hh).subst (k := 5) ![.inr 2, .inr 1, .inr 0, .inr 4]).exN
  refine ((NDef.inX (ps := gpPs hP) hN hh (c₀ := 0) rfl (.inr 0)).and
    (((ndef_lev hP hN hh).subst (k := 2) ![.inr 0]).and
      ((((ndef_uniq hP hN hh).subst (k := 4) ![.inr 2, .inr 1, .inr 0]).and hx).exN.exN)).exN)
    |>.of_iff fun v _ ↦ ?_
  simp [GsOutZ]

end Def

end OnbCohen.Hilbert
