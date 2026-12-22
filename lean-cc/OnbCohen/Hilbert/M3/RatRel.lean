import OnbCohen.Hilbert.M3.IntRat

/-!
# Order, sums and products of rational codes, defined without parameters (M3, Push 33b, part 2)

Design `m3-design.md` §3b with audit O16's amendment E3 (§10): each relation **asserts `isRatBF`
of every rational argument**, then, under `∃` of representatives `a = (pa − ma)/da` (via
`ratRepBF`), one `natPolyLtBF` instance, the cross-multiplied inequality of the design table.

Two generic builders carry all the formula work: `ratRel2BF P Q` (two rational arguments) and
`ratRel3BF P Q` (three). Their meanings (`defByOn_ratRel2BF`, `defByOn_ratRel3BF`) say: the
arguments are codes `ratZ a`, `ratZ b` (, `ratZ q`) and **some** representatives `ns` (`RatRep`:
`i − j = num`, `e = den`) satisfy `P(ns) < Q(ns)`. The five relations then only need ℚ-arithmetic:
for **every** representative, `P(ns) < Q(ns)` is the rational inequality (representative
independence, e.g. `ratLt_poly_iff`), proved from `q = (i − j)/e`, `e > 0` and one `ring`
identity `Q − P = (t − s)·D` with `D > 0` (`lt_iff_of_sub_eq`).

**Variable order** (`R`'s variables `0, 1, …`): `w` first, then the rational arguments in the
order of their names: `ratLtBF (w, a, b)`, `ratLtSumBF (w, a, b, q)`, `ratLtNegBF (w, b, q)`,
`ratLtMulBF (w, a, b, q)`, `ratLtNegMulBF (w, a, b, q)`, `isCutOfRatBF (w, r, a)`.
Representatives inside `NatExpr`: `(pa, ma, da, pb, mb, db[, pq, mq, dq])` = variables `0, 1, …`.

## Main results
Under (T) = `N.IsTransitive`, `ω ∈ N`, `InsertClosed N`, guard `w = ω`:
* `defByOn_ratLtBF`: `∃ a' b' : ℚ, a = ratZ a' ∧ b = ratZ b' ∧ a' < b'`;
* `defByOn_ratLtSumBF` (`q' < a' + b'`), `defByOn_ratLtNegBF` (`q' < −b'`),
  `defByOn_ratLtMulBF` (`q' < a'·b'`), `defByOn_ratLtNegMulBF` (`q' < −(a'·b')`);
* `defByOn_isCutOfRatBF`: for `a ∈ QZ`, `isCutOfRat(w, r, a) ↔ ∃ a', a = ratZ a' ∧ r = ratCut a'`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen NatExpr

variable {N : ZFSet.{0}}

/-- Pure form of `natPolyLtBF`'s raw meaning on `ω`, at natural values. -/
theorem polyLtRaw_omega_iff (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N)
    {m : ℕ} (P Q : NatExpr m) {ns : Fin m → ℕ} {xs : Fin m → ZFSet.{0}}
    (hxs : ∀ j, xs j = natZ (ns j)) :
    (∃ a ∈ N, ∃ b ∈ N, ExprRel N ZFSet.omega xs P a ∧ ExprRel N ZFSet.omega xs Q b ∧ a ∈ b) ↔
      P.eval ns < Q.eval ns := by
  have hnat := natZ_mem_of_insertClosed hI (empty_mem_of_omega_mem hN hω)
  simp only [exprRel_omega_iff hN hω hI _ hxs]
  constructor
  · rintro ⟨a, -, b, -, rfl, rfl, hab⟩
    exact natZ_mem_natZ_iff.1 hab
  · intro hlt
    exact ⟨_, hnat _, _, hnat _, rfl, rfl, natZ_mem_natZ_iff.2 hlt⟩

/-! ### Two rational arguments -/

/-- **Generic relation of two rationals**, variables `(w, a, b)`, for `P Q : NatExpr 6` in the
representatives `(pa, ma, da, pb, mb, db)`: `isRat(w, a) ∧ isRat(w, b) ∧ ∃ pa ma da pb mb db
(ratRep(w, a, pa, ma, da) ∧ ratRep(w, b, pb, mb, db) ∧ P < Q)`. -/
def ratRel2BF (P Q : NatExpr 6) : Lset.BoundedFormula Empty 3 :=
  reindex isRatBF (Fin.rev ∘ ![0, 1] ∘ Fin.rev) ⊓ (reindex isRatBF (Fin.rev ∘ ![0, 2] ∘ Fin.rev) ⊓
    ∃' ∃' ∃' ∃' ∃' ∃' (reindex ratRepBF (Fin.rev ∘ ![6, 7, 5, 4, 3] ∘ Fin.rev) ⊓
      (reindex ratRepBF (Fin.rev ∘ ![6, 8, 2, 1, 0] ∘ Fin.rev) ⊓
        reindex (natPolyLtBF P Q) (Fin.rev ∘ ![6, 5, 4, 3, 2, 1, 0] ∘ Fin.rev))))

/-- **Meaning of `ratRel2BF P Q`** under (T) and `w = ω`: `a, b` are codes of rationals `a', b'`
having representatives `ns` with `P(ns) < Q(ns)`. -/
theorem defByOn_ratRel2BF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N)
    (P Q : NatExpr 6) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega) (ratRel2BF P Q) fun v ↦
      ∃ a b : ℚ, v 1 = ratZ a ∧ v 2 = ratZ b ∧ ∃ ns : Fin 6 → ℕ,
        RatRep a (ns 0) (ns 1) (ns 2) ∧ RatRep b (ns 3) (ns 4) (ns 5) ∧ P.eval ns < Q.eval ns := by
  have hnat := natZ_mem_of_insertClosed hI (empty_mem_of_omega_mem hN hω)
  refine ((((defBy_isRatBF hN).subst ![0, 1]).and (((defBy_isRatBF hN).subst ![0, 2]).and
    ((((defBy_ratRepBF hN).subst ![6, 7, 5, 4, 3]).and (((defBy_ratRepBF hN).subst
      ![6, 8, 2, 1, 0]).and ((defBy_natPolyLtBF hN P Q).subst
        ![6, 5, 4, 3, 2, 1, 0]))).ex.ex.ex.ex.ex.ex))).defByOn _).of_iff fun v _ hC ↦ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_succ]
  rw [hC]
  constructor
  · rintro ⟨ha, hb, x0, -, x1, -, x2, -, x3, -, x4, -, x5, -, hra, hrb, hpoly⟩
    obtain ⟨a, ha'⟩ := (isRatRaw_omega_iff hN hω hI).1 ha
    obtain ⟨b, hb'⟩ := (isRatRaw_omega_iff hN hω hI).1 hb
    rw [ha'] at hra
    rw [hb'] at hrb
    obtain ⟨i0, i1, i2, rfl, rfl, rfl, h1⟩ := (ratRepRaw_ratZ_iff hN hω hI).1 hra
    obtain ⟨i3, i4, i5, rfl, rfl, rfl, h2⟩ := (ratRepRaw_ratZ_iff hN hω hI).1 hrb
    refine ⟨a, b, ha', hb', ![i0, i1, i2, i3, i4, i5], h1, h2,
      (polyLtRaw_omega_iff hN hω hI P Q fun j ↦ ?_).1 hpoly⟩
    fin_cases j <;> rfl
  · rintro ⟨a, b, ha, hb, ns, h1, h2, hlt⟩
    refine ⟨(isRatRaw_omega_iff hN hω hI).2 ⟨a, ha⟩, (isRatRaw_omega_iff hN hω hI).2 ⟨b, hb⟩,
      _, hnat (ns 0), _, hnat (ns 1), _, hnat (ns 2), _, hnat (ns 3), _, hnat (ns 4), _,
      hnat (ns 5), ?_, ?_, (polyLtRaw_omega_iff hN hω hI P Q (ns := ns) fun j ↦ ?_).2 hlt⟩
    · rw [ha]; exact (ratRepRaw_ratZ_iff hN hω hI).2 ⟨_, _, _, rfl, rfl, rfl, h1⟩
    · rw [hb]; exact (ratRepRaw_ratZ_iff hN hω hI).2 ⟨_, _, _, rfl, rfl, rfl, h2⟩
    · fin_cases j <;> rfl

/-- Reading "some representatives satisfy `P < Q`" as `S`, when every representative does
exactly when `S` holds (representative independence). -/
theorem exists_rep2_iff {a b : ℚ} {P Q : NatExpr 6} {S : Prop}
    (h : ∀ ns : Fin 6 → ℕ, RatRep a (ns 0) (ns 1) (ns 2) → RatRep b (ns 3) (ns 4) (ns 5) →
      (P.eval ns < Q.eval ns ↔ S)) :
    (∃ ns : Fin 6 → ℕ, RatRep a (ns 0) (ns 1) (ns 2) ∧ RatRep b (ns 3) (ns 4) (ns 5) ∧
      P.eval ns < Q.eval ns) ↔ S := by
  constructor
  · rintro ⟨ns, h1, h2, hlt⟩
    exact (h ns h1 h2).1 hlt
  · intro hS
    obtain ⟨i0, i1, i2, h1⟩ := exists_ratRep a
    obtain ⟨i3, i4, i5, h2⟩ := exists_ratRep b
    exact ⟨![i0, i1, i2, i3, i4, i5], h1, h2, (h _ h1 h2).2 hS⟩

/-! ### Three rational arguments -/

/-- **Generic relation of three rationals**, variables `(w, a, b, q)`, for `P Q : NatExpr 9` in
the representatives `(pa, ma, da, pb, mb, db, pq, mq, dq)`: `isRat(w, a) ∧ isRat(w, b) ∧
isRat(w, q) ∧ ∃ pa ma da pb mb db pq mq dq (ratRep(w, a, pa, ma, da) ∧ ratRep(w, b, pb, mb, db) ∧
ratRep(w, q, pq, mq, dq) ∧ P < Q)`. -/
def ratRel3BF (P Q : NatExpr 9) : Lset.BoundedFormula Empty 4 :=
  reindex isRatBF (Fin.rev ∘ ![0, 1] ∘ Fin.rev) ⊓ (reindex isRatBF (Fin.rev ∘ ![0, 2] ∘ Fin.rev) ⊓
    (reindex isRatBF (Fin.rev ∘ ![0, 3] ∘ Fin.rev) ⊓
    ∃' ∃' ∃' ∃' ∃' ∃' ∃' ∃' ∃' (reindex ratRepBF (Fin.rev ∘ ![9, 10, 8, 7, 6] ∘ Fin.rev) ⊓
      (reindex ratRepBF (Fin.rev ∘ ![9, 11, 5, 4, 3] ∘ Fin.rev) ⊓
      (reindex ratRepBF (Fin.rev ∘ ![9, 12, 2, 1, 0] ∘ Fin.rev) ⊓
        reindex (natPolyLtBF P Q) (Fin.rev ∘ ![9, 8, 7, 6, 5, 4, 3, 2, 1, 0] ∘ Fin.rev))))))

/-- **Meaning of `ratRel3BF P Q`** under (T) and `w = ω`. -/
theorem defByOn_ratRel3BF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N)
    (P Q : NatExpr 9) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega) (ratRel3BF P Q) fun v ↦
      ∃ a b q : ℚ, v 1 = ratZ a ∧ v 2 = ratZ b ∧ v 3 = ratZ q ∧ ∃ ns : Fin 9 → ℕ,
        RatRep a (ns 0) (ns 1) (ns 2) ∧ RatRep b (ns 3) (ns 4) (ns 5) ∧
          RatRep q (ns 6) (ns 7) (ns 8) ∧ P.eval ns < Q.eval ns := by
  have hnat := natZ_mem_of_insertClosed hI (empty_mem_of_omega_mem hN hω)
  refine ((((defBy_isRatBF hN).subst ![0, 1]).and (((defBy_isRatBF hN).subst ![0, 2]).and
    (((defBy_isRatBF hN).subst ![0, 3]).and
    ((((defBy_ratRepBF hN).subst ![9, 10, 8, 7, 6]).and (((defBy_ratRepBF hN).subst
      ![9, 11, 5, 4, 3]).and (((defBy_ratRepBF hN).subst ![9, 12, 2, 1, 0]).and
        ((defBy_natPolyLtBF hN P Q).subst
          ![9, 8, 7, 6, 5, 4, 3, 2, 1, 0])))).ex.ex.ex.ex.ex.ex.ex.ex.ex)))).defByOn _).of_iff
    fun v _ hC ↦ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_succ]
  rw [hC]
  constructor
  · rintro ⟨ha, hb, hq, x0, -, x1, -, x2, -, x3, -, x4, -, x5, -, x6, -, x7, -, x8, -, hra, hrb,
      hrq, hpoly⟩
    obtain ⟨a, ha'⟩ := (isRatRaw_omega_iff hN hω hI).1 ha
    obtain ⟨b, hb'⟩ := (isRatRaw_omega_iff hN hω hI).1 hb
    obtain ⟨q, hq'⟩ := (isRatRaw_omega_iff hN hω hI).1 hq
    rw [ha'] at hra
    rw [hb'] at hrb
    rw [hq'] at hrq
    obtain ⟨i0, i1, i2, rfl, rfl, rfl, h1⟩ := (ratRepRaw_ratZ_iff hN hω hI).1 hra
    obtain ⟨i3, i4, i5, rfl, rfl, rfl, h2⟩ := (ratRepRaw_ratZ_iff hN hω hI).1 hrb
    obtain ⟨i6, i7, i8, rfl, rfl, rfl, h3⟩ := (ratRepRaw_ratZ_iff hN hω hI).1 hrq
    refine ⟨a, b, q, ha', hb', hq', ![i0, i1, i2, i3, i4, i5, i6, i7, i8], h1, h2, h3,
      (polyLtRaw_omega_iff hN hω hI P Q fun j ↦ ?_).1 hpoly⟩
    fin_cases j <;> rfl
  · rintro ⟨a, b, q, ha, hb, hq, ns, h1, h2, h3, hlt⟩
    refine ⟨(isRatRaw_omega_iff hN hω hI).2 ⟨a, ha⟩, (isRatRaw_omega_iff hN hω hI).2 ⟨b, hb⟩,
      (isRatRaw_omega_iff hN hω hI).2 ⟨q, hq⟩,
      _, hnat (ns 0), _, hnat (ns 1), _, hnat (ns 2), _, hnat (ns 3), _, hnat (ns 4), _,
      hnat (ns 5), _, hnat (ns 6), _, hnat (ns 7), _, hnat (ns 8), ?_, ?_, ?_,
      (polyLtRaw_omega_iff hN hω hI P Q (ns := ns) fun j ↦ ?_).2 hlt⟩
    · rw [ha]; exact (ratRepRaw_ratZ_iff hN hω hI).2 ⟨_, _, _, rfl, rfl, rfl, h1⟩
    · rw [hb]; exact (ratRepRaw_ratZ_iff hN hω hI).2 ⟨_, _, _, rfl, rfl, rfl, h2⟩
    · rw [hq]; exact (ratRepRaw_ratZ_iff hN hω hI).2 ⟨_, _, _, rfl, rfl, rfl, h3⟩
    · fin_cases j <;> rfl

/-- Representative independence for three rationals (as `exists_rep2_iff`). -/
theorem exists_rep3_iff {a b q : ℚ} {P Q : NatExpr 9} {S : Prop}
    (h : ∀ ns : Fin 9 → ℕ, RatRep a (ns 0) (ns 1) (ns 2) → RatRep b (ns 3) (ns 4) (ns 5) →
      RatRep q (ns 6) (ns 7) (ns 8) → (P.eval ns < Q.eval ns ↔ S)) :
    (∃ ns : Fin 9 → ℕ, RatRep a (ns 0) (ns 1) (ns 2) ∧ RatRep b (ns 3) (ns 4) (ns 5) ∧
      RatRep q (ns 6) (ns 7) (ns 8) ∧ P.eval ns < Q.eval ns) ↔ S := by
  constructor
  · rintro ⟨ns, h1, h2, h3, hlt⟩
    exact (h ns h1 h2 h3).1 hlt
  · intro hS
    obtain ⟨i0, i1, i2, h1⟩ := exists_ratRep a
    obtain ⟨i3, i4, i5, h2⟩ := exists_ratRep b
    obtain ⟨i6, i7, i8, h3⟩ := exists_ratRep q
    exact ⟨![i0, i1, i2, i3, i4, i5, i6, i7, i8], h1, h2, h3, (h _ h1 h2 h3).2 hS⟩

/-- `x < y ↔ s < t` when `y − x = (t − s)·D` with `D > 0`. -/
theorem lt_iff_of_sub_eq {x y s t D : ℚ} (hD : 0 < D) (h : y - x = (t - s) * D) :
    x < y ↔ s < t := by
  rw [← sub_pos, h, ← sub_pos (a := t)]
  exact ⟨fun h' ↦ pos_of_mul_pos_left h' hD.le, fun h' ↦ mul_pos h' hD⟩

/-! ### `a < b` -/

/-- `pa·db + mb·da` (representatives `(pa, ma, da, pb, mb, db)`). -/
def ratLtP : NatExpr 6 := add (mul (var 0) (var 5)) (mul (var 4) (var 2))

/-- `pb·da + ma·db`. -/
def ratLtQ : NatExpr 6 := add (mul (var 3) (var 2)) (mul (var 1) (var 5))

/-- **Order of rationals**, variables `(w, a, b)`: `isRat(a) ∧ isRat(b) ∧ ∃ representatives
(pa·db + mb·da < pb·da + ma·db)`. Informally: `a < b`. -/
def ratLtBF : Lset.BoundedFormula Empty 3 := ratRel2BF ratLtP ratLtQ

/-- Representative independence of `ratLtBF`'s inequality. -/
theorem ratLt_poly_iff (a b : ℚ) (ns : Fin 6 → ℕ) (ha : RatRep a (ns 0) (ns 1) (ns 2))
    (hb : RatRep b (ns 3) (ns 4) (ns 5)) : ratLtP.eval ns < ratLtQ.eval ns ↔ a < b := by
  rw [← Nat.cast_lt (α := ℚ)]
  simp only [ratLtP, ratLtQ, NatExpr.eval, Nat.cast_add, Nat.cast_mul]
  refine lt_iff_of_sub_eq (mul_pos ha.den_pos hb.den_pos) ?_
  have h2 := ha.den_pos.ne'
  have h5 := hb.den_pos.ne'
  rw [ha.eq_div, hb.eq_div]
  field_simp
  ring

/-- **Meaning of `ratLtBF`** under (T) and `w = ω`. -/
theorem defByOn_ratLtBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega) ratLtBF fun v ↦
      ∃ a b : ℚ, v 1 = ratZ a ∧ v 2 = ratZ b ∧ a < b :=
  (defByOn_ratRel2BF hN hω hI ratLtP ratLtQ).of_iff fun _ _ _ ↦
    exists₂_congr fun a b ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      exists_rep2_iff (ratLt_poly_iff a b)

/-! ### `q < −b` -/

/-- `pq·db + pb·dq` (representatives `(pb, mb, db, pq, mq, dq)`). -/
def ratLtNegP : NatExpr 6 := add (mul (var 3) (var 2)) (mul (var 0) (var 5))

/-- `mq·db + mb·dq`. -/
def ratLtNegQ : NatExpr 6 := add (mul (var 4) (var 2)) (mul (var 1) (var 5))

/-- **Below the negative**, variables `(w, b, q)`: `isRat(b) ∧ isRat(q) ∧ ∃ representatives
(pq·db + pb·dq < mq·db + mb·dq)`. Informally: `q < −b` (hull 6's `ratNegPar`). -/
def ratLtNegBF : Lset.BoundedFormula Empty 3 := ratRel2BF ratLtNegP ratLtNegQ

theorem ratLtNeg_poly_iff (b q : ℚ) (ns : Fin 6 → ℕ) (hb : RatRep b (ns 0) (ns 1) (ns 2))
    (hq : RatRep q (ns 3) (ns 4) (ns 5)) : ratLtNegP.eval ns < ratLtNegQ.eval ns ↔ q < -b := by
  rw [← Nat.cast_lt (α := ℚ)]
  simp only [ratLtNegP, ratLtNegQ, NatExpr.eval, Nat.cast_add, Nat.cast_mul]
  refine lt_iff_of_sub_eq (mul_pos hb.den_pos hq.den_pos) ?_
  have h2 := hb.den_pos.ne'
  have h5 := hq.den_pos.ne'
  rw [hb.eq_div, hq.eq_div]
  field_simp
  ring

/-- **Meaning of `ratLtNegBF`** under (T) and `w = ω`. -/
theorem defByOn_ratLtNegBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega) ratLtNegBF fun v ↦
      ∃ b q : ℚ, v 1 = ratZ b ∧ v 2 = ratZ q ∧ q < -b :=
  (defByOn_ratRel2BF hN hω hI ratLtNegP ratLtNegQ).of_iff fun _ _ _ ↦
    exists₂_congr fun b q ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      exists_rep2_iff (ratLtNeg_poly_iff b q)

/-! ### `q < a + b` -/

/-- `pq·da·db + ma·db·dq + mb·da·dq` (representatives `(pa, ma, da, pb, mb, db, pq, mq, dq)`). -/
def ratLtSumP : NatExpr 9 :=
  add (add (mul (mul (var 6) (var 2)) (var 5)) (mul (mul (var 1) (var 5)) (var 8)))
    (mul (mul (var 4) (var 2)) (var 8))

/-- `mq·da·db + pa·db·dq + pb·da·dq`. -/
def ratLtSumQ : NatExpr 9 :=
  add (add (mul (mul (var 7) (var 2)) (var 5)) (mul (mul (var 0) (var 5)) (var 8)))
    (mul (mul (var 3) (var 2)) (var 8))

/-- **Below the sum**, variables `(w, a, b, q)`: `isRat(a) ∧ isRat(b) ∧ isRat(q) ∧
∃ representatives (pq·da·db + ma·db·dq + mb·da·dq < mq·da·db + pa·db·dq + pb·da·dq)`.
Informally: `q < a + b` (hull 6's `ratAddPar`). -/
def ratLtSumBF : Lset.BoundedFormula Empty 4 := ratRel3BF ratLtSumP ratLtSumQ

theorem ratLtSum_poly_iff (a b q : ℚ) (ns : Fin 9 → ℕ) (ha : RatRep a (ns 0) (ns 1) (ns 2))
    (hb : RatRep b (ns 3) (ns 4) (ns 5)) (hq : RatRep q (ns 6) (ns 7) (ns 8)) :
    ratLtSumP.eval ns < ratLtSumQ.eval ns ↔ q < a + b := by
  rw [← Nat.cast_lt (α := ℚ)]
  simp only [ratLtSumP, ratLtSumQ, NatExpr.eval, Nat.cast_add, Nat.cast_mul]
  refine lt_iff_of_sub_eq (mul_pos (mul_pos ha.den_pos hb.den_pos) hq.den_pos) ?_
  have h2 := ha.den_pos.ne'
  have h5 := hb.den_pos.ne'
  have h8 := hq.den_pos.ne'
  rw [ha.eq_div, hb.eq_div, hq.eq_div]
  field_simp
  ring

/-- **Meaning of `ratLtSumBF`** under (T) and `w = ω`. -/
theorem defByOn_ratLtSumBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega) ratLtSumBF fun v ↦
      ∃ a b q : ℚ, v 1 = ratZ a ∧ v 2 = ratZ b ∧ v 3 = ratZ q ∧ q < a + b :=
  (defByOn_ratRel3BF hN hω hI ratLtSumP ratLtSumQ).of_iff fun _ _ _ ↦
    exists₃_congr fun a b q ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ exists_rep3_iff (ratLtSum_poly_iff a b q)

/-! ### `q < a·b` and `q < −(a·b)` -/

/-- `pq·da·db + (pa·mb + ma·pb)·dq`. -/
def ratLtMulP : NatExpr 9 :=
  add (mul (mul (var 6) (var 2)) (var 5))
    (mul (add (mul (var 0) (var 4)) (mul (var 1) (var 3))) (var 8))

/-- `mq·da·db + (pa·pb + ma·mb)·dq`. -/
def ratLtMulQ : NatExpr 9 :=
  add (mul (mul (var 7) (var 2)) (var 5))
    (mul (add (mul (var 0) (var 3)) (mul (var 1) (var 4))) (var 8))

/-- **Below the product**, variables `(w, a, b, q)`: `isRat(a) ∧ isRat(b) ∧ isRat(q) ∧
∃ representatives (pq·da·db + (pa·mb + ma·pb)·dq < mq·da·db + (pa·pb + ma·mb)·dq)`.
Informally: `q < a·b` (hull 6's `ratMulPar`). -/
def ratLtMulBF : Lset.BoundedFormula Empty 4 := ratRel3BF ratLtMulP ratLtMulQ

theorem ratLtMul_poly_iff (a b q : ℚ) (ns : Fin 9 → ℕ) (ha : RatRep a (ns 0) (ns 1) (ns 2))
    (hb : RatRep b (ns 3) (ns 4) (ns 5)) (hq : RatRep q (ns 6) (ns 7) (ns 8)) :
    ratLtMulP.eval ns < ratLtMulQ.eval ns ↔ q < a * b := by
  rw [← Nat.cast_lt (α := ℚ)]
  simp only [ratLtMulP, ratLtMulQ, NatExpr.eval, Nat.cast_add, Nat.cast_mul]
  refine lt_iff_of_sub_eq (mul_pos (mul_pos ha.den_pos hb.den_pos) hq.den_pos) ?_
  have h2 := ha.den_pos.ne'
  have h5 := hb.den_pos.ne'
  have h8 := hq.den_pos.ne'
  rw [ha.eq_div, hb.eq_div, hq.eq_div]
  field_simp
  ring

/-- **Meaning of `ratLtMulBF`** under (T) and `w = ω`. -/
theorem defByOn_ratLtMulBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega) ratLtMulBF fun v ↦
      ∃ a b q : ℚ, v 1 = ratZ a ∧ v 2 = ratZ b ∧ v 3 = ratZ q ∧ q < a * b :=
  (defByOn_ratRel3BF hN hω hI ratLtMulP ratLtMulQ).of_iff fun _ _ _ ↦
    exists₃_congr fun a b q ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ exists_rep3_iff (ratLtMul_poly_iff a b q)

/-- **Below the negative product**, variables `(w, a, b, q)`: `isRat(a) ∧ isRat(b) ∧ isRat(q) ∧
∃ representatives (pq·da·db + (pa·pb + ma·mb)·dq < mq·da·db + (pa·mb + ma·pb)·dq)` (the two
cross terms of `ratLtMulBF` swapped). Informally: `q < −(a·b)`. -/
def ratLtNegMulBF : Lset.BoundedFormula Empty 4 := ratRel3BF
  (add (mul (mul (var 6) (var 2)) (var 5))
    (mul (add (mul (var 0) (var 3)) (mul (var 1) (var 4))) (var 8)))
  (add (mul (mul (var 7) (var 2)) (var 5))
    (mul (add (mul (var 0) (var 4)) (mul (var 1) (var 3))) (var 8)))

theorem ratLtNegMul_poly_iff (a b q : ℚ) (ns : Fin 9 → ℕ) (ha : RatRep a (ns 0) (ns 1) (ns 2))
    (hb : RatRep b (ns 3) (ns 4) (ns 5)) (hq : RatRep q (ns 6) (ns 7) (ns 8)) :
    (add (mul (mul (var 6) (var 2)) (var 5))
      (mul (add (mul (var 0) (var 3)) (mul (var 1) (var 4))) (var 8)) : NatExpr 9).eval ns <
    (add (mul (mul (var 7) (var 2)) (var 5))
      (mul (add (mul (var 0) (var 4)) (mul (var 1) (var 3))) (var 8)) : NatExpr 9).eval ns ↔
      q < -(a * b) := by
  rw [← Nat.cast_lt (α := ℚ)]
  simp only [NatExpr.eval, Nat.cast_add, Nat.cast_mul]
  refine lt_iff_of_sub_eq (mul_pos (mul_pos ha.den_pos hb.den_pos) hq.den_pos) ?_
  have h2 := ha.den_pos.ne'
  have h5 := hb.den_pos.ne'
  have h8 := hq.den_pos.ne'
  rw [ha.eq_div, hb.eq_div, hq.eq_div]
  field_simp
  ring

/-- **Meaning of `ratLtNegMulBF`** under (T) and `w = ω`. -/
theorem defByOn_ratLtNegMulBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega) ratLtNegMulBF fun v ↦
      ∃ a b q : ℚ, v 1 = ratZ a ∧ v 2 = ratZ b ∧ v 3 = ratZ q ∧ q < -(a * b) :=
  (defByOn_ratRel3BF hN hω hI _ _).of_iff fun _ _ _ ↦
    exists₃_congr fun a b q ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ exists_rep3_iff (ratLtNegMul_poly_iff a b q)

/-! ### The cut of a rational -/

theorem mem_ratCut {q : ℚ} {z : ZFSet.{0}} : z ∈ ratCut q ↔ ∃ t : ℚ, t < q ∧ z = ratZ t := by
  simp only [ratCut, ZFSet.mem_sep, mem_QZ]
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨t, ht, rfl⟩
    exact ⟨⟨t, rfl⟩, t, ht, rfl⟩

/-- **Cut of a rational**, variables `(w, r, a)`: `a` is a rational code and
`∀ x (x ∈ r ↔ x < a)`, where the strict comparison is on rational codes. -/
def isCutOfRatBF : Lset.BoundedFormula Empty 3 :=
  reindex isRatBF (Fin.rev ∘ ![0, 2] ∘ Fin.rev) ⊓
    ∀' ((memBF 0 2).iff (reindex ratLtBF (Fin.rev ∘ ![1, 0, 3] ∘ Fin.rev)))

/-- **Meaning of `isCutOfRatBF`** under (T) and `w = ω`. -/
theorem defByOn_isCutOfRatBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega) isCutOfRatBF fun v ↦
      ∃ a : ℚ, v 2 = ratZ a ∧ v 1 = ratCut a := by
  have h0 := empty_mem_of_omega_mem hN hω
  have hRat := (defByOn_isRatBF hN hω hI).substW (![0, 2] : Fin 2 → Fin 3)
  have hLt := (defByOn_ratLtBF hN hω hI).substW (![1, 0, 3] : Fin 3 → Fin 4)
  have hAll := (((DefBy.mem 0 2).defByOn _).iff hLt).all_tail
    (C := fun v : Fin 3 → ZFSet.{0} ↦ v 0 = ZFSet.omega)
  refine (hRat.and hAll).of_iff fun v hv _ ↦ ?_
  change ((∃ a : ℚ, v 2 = ratZ a) ∧ ∀ x ∈ N, x ∈ v 1 ↔
    ∃ t a : ℚ, x = ratZ t ∧ v 2 = ratZ a ∧ t < a) ↔ _
  constructor
  · rintro ⟨⟨a, ha⟩, H⟩
    refine ⟨a, ha, ?_⟩
    ext z
    rw [mem_ratCut]
    constructor
    · intro hz
      obtain ⟨t, b, rfl, hb, hlt⟩ := (H z (hN.mem_trans hz (hv 1))).1 hz
      exact ⟨t, ratZ_injective (hb.symm.trans ha) ▸ hlt, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact (H _ (ratZ_mem_of_insertClosed hI h0 t)).2 ⟨t, a, rfl, ha, ht⟩
  · rintro ⟨a, ha, hr⟩
    refine ⟨⟨a, ha⟩, fun x _ ↦ ?_⟩
    rw [hr, mem_ratCut]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, a, rfl, ha, ht⟩
    · rintro ⟨t, b, rfl, hb, hlt⟩
      exact ⟨t, ratZ_injective (hb.symm.trans ha) ▸ hlt, rfl⟩

attribute [irreducible] ratLtBF ratLtNegBF ratLtSumBF ratLtMulBF ratLtNegMulBF isCutOfRatBF

end OnbCohen.Hilbert
