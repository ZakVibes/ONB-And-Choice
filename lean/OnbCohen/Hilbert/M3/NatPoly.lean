import OnbCohen.Hilbert.M3.NatArith

/-!
# Polynomial expressions and inequalities over `ω` (M3, Push 33a, part 2)

Design `m3-design.md` §3a with audit O16's amendment E4 (§10): instead of lists of monomials, an
expression tree `NatExpr m` (variables, constants, `+`, `·`) in `m` natural variables. Its value
is defined inside the sentence by one bound natural per inner node, linked by `natAddBF` and
`natMulBF`; a polynomial inequality `P < Q` compares the two values by `∈`. The meaning is proved
once, by induction on the expression (`exprRel_omega_iff`).

## Variable layout (for later use, e.g. Push 33b)
* `natExprEqBF e : Lset.BoundedFormula Empty (m + 2)`: `R`'s variable `0` is the value `c`,
  variable `1` is `w`, variable `j + 2` is the expression variable `x_j`.
* `natPolyLtBF P Q : Lset.BoundedFormula Empty (m + 1)`: `R`'s variable `0` is `w`, variable
  `j + 1` is `x_j`. To use it in a context of length `k` where `w` sits at position `pw` and
  `x_j` at `p j`, take `DefByOn.subst (defByOn_natPolyLtBF …) ![pw, p 0, …, p (m-1)]`.

Both are guarded (`DefByOn`) by `w = ω` and `x_j ∈ ω` for all `j` (O16 E2, E4); their meaning
is stated with an existential tuple `ns : Fin m → ℕ` of the natural values, which is unique
(`exists_natZ_tuple_iff` evaluates it at known values).

## Main definitions
* `NatExpr m`, `NatExpr.eval`; `natExprEqBF e`, `natPolyLtBF P Q`; `ExprRel` (raw meaning).

## Main results
* `defBy_natExprEqBF`, `defBy_natPolyLtBF` (raw meanings, any transitive `N`).
* `exprRel_omega_iff`; `defByOn_natExprEqBF`, `defByOn_natPolyLtBF` (under (T)).
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen

variable {N : ZFSet.{0}}

/-- Expressions in `m` natural variables built from variables, constants, `+` and `·`. -/
inductive NatExpr (m : ℕ) : Type
  | var (i : Fin m)
  | const (n : ℕ)
  | add (e f : NatExpr m)
  | mul (e f : NatExpr m)

namespace NatExpr

variable {m : ℕ}

/-- The value of an expression at a tuple of naturals. -/
def eval (ns : Fin m → ℕ) : NatExpr m → ℕ
  | var i => ns i
  | const n => n
  | add e f => e.eval ns + f.eval ns
  | mul e f => e.eval ns * f.eval ns

end NatExpr

/-- Placement of a subexpression's variables `(c', w, x_0, …)` inside the context
`(c₂, c₁, c, w, x_0, …)` of an inner node: `c'` goes to `a`. -/
def exprRho {m : ℕ} (a : Fin (m + 4)) : Fin (m + 2) → Fin (m + 4) :=
  Matrix.vecCons a (Matrix.vecCons 3 fun j ↦ j.succ.succ.succ.succ)

/-- **Value of an expression**, variables `(c, w, x_0, …, x_{m-1})`: "`c` is the value of `e` at
the `x_j`". Variable: `c = x_i`; constant: `c = natZ n`; inner node: `∃ c₁ ∃ c₂` (the values of
the two subexpressions) with `natAdd(w, c₁, c₂, c)` resp. `natMul(w, c₁, c₂, c)`. -/
def natExprEqBF {m : ℕ} : NatExpr m → Lset.BoundedFormula Empty (m + 2)
  | .var i => Term.bdEqual (bv Lset (Fin.rev 0)) (bv Lset (Fin.rev i.succ.succ))
  | .const n => reindex (isNatBF n) (Fin.rev ∘ ![0])
  | .add e f => ∃' ∃' (reindex (natExprEqBF e) (Fin.rev ∘ exprRho 1 ∘ Fin.rev) ⊓
      (reindex (natExprEqBF f) (Fin.rev ∘ exprRho 0 ∘ Fin.rev) ⊓
        reindex natAddBF (Fin.rev ∘ ![3, 1, 0, 2] ∘ Fin.rev)))
  | .mul e f => ∃' ∃' (reindex (natExprEqBF e) (Fin.rev ∘ exprRho 1 ∘ Fin.rev) ⊓
      (reindex (natExprEqBF f) (Fin.rev ∘ exprRho 0 ∘ Fin.rev) ⊓
        reindex natMulBF (Fin.rev ∘ ![3, 1, 0, 2] ∘ Fin.rev)))

/-- Raw meaning of `natExprEqBF e` (any transitive `N`), with `w`, the variables `xs` and the
value `c`. -/
def ExprRel (N : ZFSet.{0}) {m : ℕ} (w : ZFSet.{0}) (xs : Fin m → ZFSet.{0}) :
    NatExpr m → ZFSet.{0} → Prop
  | .var i, c => c = xs i
  | .const n, c => c = natZ n
  | .add e f, c => ∃ c₁ ∈ N, ∃ c₂ ∈ N, ExprRel N w xs e c₁ ∧ ExprRel N w xs f c₂ ∧
      NatAddRaw N w c₁ c₂ c
  | .mul e f, c => ∃ c₁ ∈ N, ∃ c₂ ∈ N, ExprRel N w xs e c₁ ∧ ExprRel N w xs f c₂ ∧
      NatMulRaw N w c₁ c₂ c

theorem defBy_natExprEqBF (hN : N.IsTransitive) {m : ℕ} (e : NatExpr m) :
    DefBy N (natExprEqBF e) fun v ↦ ExprRel N (v 1) (fun j ↦ v j.succ.succ) e (v 0) := by
  induction e with
  | var i => exact DefBy.eq 0 i.succ.succ
  | const n => exact DefBy.isNat hN n 0
  | add e f ihe ihf =>
    exact ((ihe.subst (exprRho 1)).and ((ihf.subst (exprRho 0)).and
      ((defBy_natAddBF hN).subst ![3, 1, 0, 2]))).ex.ex.of_iff fun v _ ↦ by
        simp only [ExprRel, exprRho, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Matrix.cons_val_succ]
  | mul e f ihe ihf =>
    exact ((ihe.subst (exprRho 1)).and ((ihf.subst (exprRho 0)).and
      ((defBy_natMulBF hN).subst ![3, 1, 0, 2]))).ex.ex.of_iff fun v _ ↦ by
        simp only [ExprRel, exprRho, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Matrix.cons_val_succ]

section Omega

variable (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N)
include hN hω hI

/-- **Value of an expression on `ω`**: for variables `xs j = natZ (ns j)`, `ExprRel` says
`c = natZ (e.eval ns)`. -/
theorem exprRel_omega_iff {m : ℕ} (e : NatExpr m) {ns : Fin m → ℕ} {xs : Fin m → ZFSet.{0}}
    (hxs : ∀ j, xs j = natZ (ns j)) (c : ZFSet.{0}) :
    ExprRel N ZFSet.omega xs e c ↔ c = natZ (e.eval ns) := by
  have hnat := natZ_mem_of_insertClosed hI (empty_mem_of_omega_mem hN hω)
  induction e generalizing c with
  | var i => rw [ExprRel, hxs, NatExpr.eval]
  | const n => rw [ExprRel, NatExpr.eval]
  | add e f ihe ihf =>
    rw [ExprRel, NatExpr.eval]
    constructor
    · rintro ⟨c₁, -, c₂, -, h₁, h₂, h⟩
      replace h₁ := (ihe c₁).1 h₁
      replace h₂ := (ihf c₂).1 h₂
      obtain ⟨i, j, l, hi, hj, rfl, rfl⟩ := (natAddRaw_omega_iff hN hω hI).1 h
      rw [← natZ_injective (h₁.symm.trans hi), ← natZ_injective (h₂.symm.trans hj)]
    · rintro rfl
      exact ⟨_, hnat _, _, hnat _, (ihe _).2 rfl, (ihf _).2 rfl,
        (natAddRaw_omega_iff hN hω hI).2 ⟨_, _, _, rfl, rfl, rfl, rfl⟩⟩
  | mul e f ihe ihf =>
    rw [ExprRel, NatExpr.eval]
    constructor
    · rintro ⟨c₁, -, c₂, -, h₁, h₂, h⟩
      replace h₁ := (ihe c₁).1 h₁
      replace h₂ := (ihf c₂).1 h₂
      obtain ⟨i, j, l, hi, hj, rfl, rfl⟩ := (natMulRaw_omega_iff hN hω hI).1 h
      rw [← natZ_injective (h₁.symm.trans hi), ← natZ_injective (h₂.symm.trans hj)]
    · rintro rfl
      exact ⟨_, hnat _, _, hnat _, (ihe _).2 rfl, (ihf _).2 rfl,
        (natMulRaw_omega_iff hN hω hI).2 ⟨_, _, _, rfl, rfl, rfl, rfl⟩⟩

end Omega

/-- A statement about "the" natural tuple of known values `natZ ∘ ms` is a statement about
`ms`. -/
theorem exists_natZ_tuple_iff {m : ℕ} (ms : Fin m → ℕ) (p : (Fin m → ℕ) → Prop) :
    (∃ ns : Fin m → ℕ, (∀ j, natZ (ms j) = natZ (ns j)) ∧ p ns) ↔ p ms :=
  ⟨fun ⟨ns, hns, h⟩ ↦ by rwa [show ms = ns from funext fun j ↦ natZ_injective (hns j)],
    fun h ↦ ⟨ms, fun _ ↦ rfl, h⟩⟩

/-- Choosing the natural values of a tuple of elements of `ω`, and reading an existential tuple
statement at them. -/
theorem exists_tuple_iff_of_mem_omega {m : ℕ} {xs : Fin m → ZFSet.{0}}
    (hxs : ∀ j, xs j ∈ ZFSet.omega) {p : (Fin m → ℕ) → Prop} :
    ∃ ms : Fin m → ℕ, (∀ j, xs j = natZ (ms j)) ∧
      ((∃ ns : Fin m → ℕ, (∀ j, xs j = natZ (ns j)) ∧ p ns) ↔ p ms) := by
  choose ms hms using fun j ↦ mem_omega_iff.1 (hxs j)
  refine ⟨ms, hms, ?_⟩
  simp only [hms]
  exact exists_natZ_tuple_iff ms p

/-- **Meaning of `natExprEqBF e`** under (T), guarded by `w = ω` and `x_j ∈ ω`: `c` is the value
of `e` at the natural values of the `x_j`. -/
theorem defByOn_natExprEqBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N)
    {m : ℕ} (e : NatExpr m) :
    DefByOn N (fun v ↦ v 1 = ZFSet.omega ∧ ∀ j : Fin m, v j.succ.succ ∈ ZFSet.omega)
      (natExprEqBF e) fun v ↦
        ∃ ns : Fin m → ℕ, (∀ j, v j.succ.succ = natZ (ns j)) ∧ v 0 = natZ (e.eval ns) :=
  ((defBy_natExprEqBF hN e).defByOn _).of_iff fun v _ hC ↦ by
    obtain ⟨ms, hms, h⟩ := exists_tuple_iff_of_mem_omega (p := fun ns ↦ v 0 = natZ (e.eval ns))
      hC.2
    rw [h, hC.1]
    exact exprRel_omega_iff hN hω hI e hms _

/-- Placement of an expression's variables `(c', w, x_0, …)` inside the context
`(b, a, w, x_0, …)` of `natPolyLtBF`: `c'` goes to `a`. -/
def polyRho {m : ℕ} (a : Fin (m + 3)) : Fin (m + 2) → Fin (m + 3) :=
  Matrix.vecCons a (Matrix.vecCons 2 fun j ↦ j.succ.succ.succ)

/-- **Polynomial inequality** `P < Q`, variables `(w, x_0, …, x_{m-1})`:
`∃ a ∃ b (a is the value of P ∧ b is the value of Q ∧ a ∈ b)`. Informally (for `w = ω`):
`P(x) < Q(x)` in `ℕ`. -/
def natPolyLtBF {m : ℕ} (P Q : NatExpr m) : Lset.BoundedFormula Empty (m + 1) :=
  ∃' ∃' (reindex (natExprEqBF P) (Fin.rev ∘ polyRho 1 ∘ Fin.rev) ⊓
    (reindex (natExprEqBF Q) (Fin.rev ∘ polyRho 0 ∘ Fin.rev) ⊓ memBF 1 0))

theorem defBy_natPolyLtBF (hN : N.IsTransitive) {m : ℕ} (P Q : NatExpr m) :
    DefBy N (natPolyLtBF P Q) fun v ↦ ∃ a ∈ N, ∃ b ∈ N,
      ExprRel N (v 0) (fun j ↦ v j.succ) P a ∧ ExprRel N (v 0) (fun j ↦ v j.succ) Q b ∧ a ∈ b :=
  (((defBy_natExprEqBF hN P).subst (polyRho 1)).and (((defBy_natExprEqBF hN Q).subst
    (polyRho 0)).and (DefBy.mem 1 0))).ex.ex.of_iff fun v _ ↦ by
      simp only [polyRho, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Matrix.cons_val_succ]

/-- **Meaning of `natPolyLtBF P Q`** under (T), guarded by `w = ω` and `x_j ∈ ω` (O16 E4):
`P.eval ns < Q.eval ns` at the natural values `ns` of the `x_j`. -/
theorem defByOn_natPolyLtBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N)
    {m : ℕ} (P Q : NatExpr m) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ ∀ j : Fin m, v j.succ ∈ ZFSet.omega)
      (natPolyLtBF P Q) fun v ↦
        ∃ ns : Fin m → ℕ, (∀ j, v j.succ = natZ (ns j)) ∧ P.eval ns < Q.eval ns :=
  ((defBy_natPolyLtBF hN P Q).defByOn _).of_iff fun v _ hC ↦ by
    have hnat := natZ_mem_of_insertClosed hI (empty_mem_of_omega_mem hN hω)
    obtain ⟨ms, hms, h⟩ := exists_tuple_iff_of_mem_omega (p := fun ns ↦ P.eval ns < Q.eval ns)
      hC.2
    rw [h, hC.1]
    simp only [exprRel_omega_iff hN hω hI _ hms]
    constructor
    · rintro ⟨a, -, b, -, rfl, rfl, hab⟩
      exact natZ_mem_natZ_iff.1 hab
    · intro hlt
      exact ⟨_, hnat _, _, hnat _, rfl, rfl, natZ_mem_natZ_iff.2 hlt⟩

attribute [irreducible] natPolyLtBF

end OnbCohen.Hilbert
