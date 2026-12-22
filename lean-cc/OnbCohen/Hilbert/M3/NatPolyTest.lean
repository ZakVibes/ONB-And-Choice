import OnbCohen.Hilbert.M3.NatPoly

/-!
# Usability test for `natPolyLtBF` (M3, Push 33a, part 3)

Two small instances of the polynomial-inequality builder, composed with the calculus (no `simp`
through a formula):

* `polyTestBF`, variables `(w, x, y)`: `x·y + 1 < (x+1)·(y+1)`. Under (T), `w = ω`, `x, y ∈ ω`
  it holds iff `x + y > 0` (`defByOn_polyTestBF`): the builder really computes, it is not
  constantly true.
* `polyTestSentence`: `∀ w (w = ω → ∀ x ∈ w ∀ y ∈ w, x·y < (x+1)·(y+1))`, a closed sentence that
  holds in every `N` satisfying (T) (`realize_polyTestSentence`), proved through the guarded
  calculus (`DefByOn.all_of`) and `DefByOn.subst` of the builder into a larger context.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen NatExpr

variable {N : ZFSet.{0}}

/-- `x·y + 1` in the variables `(x, y)`. -/
def testP : NatExpr 2 := add (mul (var 0) (var 1)) (const 1)

/-- `(x+1)·(y+1)` in the variables `(x, y)`. -/
def testQ : NatExpr 2 := mul (add (var 0) (const 1)) (add (var 1) (const 1))

/-- `x·y + 1 < (x+1)·(y+1)`, variables `(w, x, y)`. -/
def polyTestBF : Lset.BoundedFormula Empty 3 := natPolyLtBF testP testQ

/-- **Meaning of `polyTestBF`**: for naturals `x = natZ i`, `y = natZ j`, it says `0 < i + j`. -/
theorem defByOn_polyTestBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ ∀ j : Fin 2, v j.succ ∈ ZFSet.omega) polyTestBF
      fun v ↦ ∃ i j : ℕ, v 1 = natZ i ∧ v 2 = natZ j ∧ 0 < i + j :=
  (defByOn_natPolyLtBF hN hω hI testP testQ).of_iff fun v _ hC ↦ by
    obtain ⟨ms, hms, h⟩ := exists_tuple_iff_of_mem_omega
      (p := fun ns ↦ testP.eval ns < testQ.eval ns) hC.2
    rw [h]
    have h1 : v 1 = natZ (ms 0) := hms 0
    have h2 : v 2 = natZ (ms 1) := hms 1
    simp only [testP, testQ, NatExpr.eval]
    constructor
    · intro hlt
      exact ⟨ms 0, ms 1, h1, h2, by nlinarith⟩
    · rintro ⟨i, j, hi, hj, hpos⟩
      rw [h1, natZ_injective.eq_iff] at hi
      rw [h2, natZ_injective.eq_iff] at hj
      subst hi hj
      nlinarith

/-- `x·y` in the variables `(x, y)`. -/
def testP' : NatExpr 2 := mul (var 0) (var 1)

/-- `∀ w (w = ω → ∀ x (x ∈ w → ∀ y (y ∈ w → x·y < (x+1)·(y+1))))`. Inside the three
quantifiers `y, x, w` are `R`'s variables `0, 1, 2`, so the builder (variables `(w, x, y)`) is
substituted along `![2, 1, 0]`. -/
def polyTestSentence : Lset.Sentence :=
  ∀' ((reindex isOmegaBF (Fin.rev ∘ ![0])).imp (∀' ((memBF 0 1).imp (∀' ((memBF 0 2).imp
    (reindex (natPolyLtBF testP' testQ) (Fin.rev ∘ ![2, 1, 0] ∘ Fin.rev)))))))

/-- `polyTestSentence` holds in every transitive `N` with `ω ∈ N`, `InsertClosed N`. -/
theorem realize_polyTestSentence (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) : (letI := setStr N; {x // x ∈ N} ⊨ polyTestSentence) := by
  have h := DefByOn.all_of (C := fun _ : Fin 0 → ZFSet.{0} ↦ True)
    ((DefBy.isOmega hN hω 0).defByOn _) (DefByOn.all_of ((DefBy.mem 0 1).defByOn _)
    (DefByOn.all_of ((DefBy.mem 0 2).defByOn _)
      (((defByOn_natPolyLtBF hN hω hI testP' testQ).subst ![2, 1, 0]).mono fun v _ hC ↦ by
        obtain ⟨⟨⟨-, hw⟩, hx⟩, hy⟩ := hC
        have hw' : v 2 = ZFSet.omega := hw
        have hx' : v 1 ∈ ZFSet.omega := hw' ▸ hx
        have hy' : v 0 ∈ ZFSet.omega := hw' ▸ hy
        refine ⟨hw', fun j ↦ ?_⟩
        fin_cases j
        exacts [hx', hy'])))
  refine (h default trivial).2 fun w _ hw x _ hx y _ hy ↦ ?_
  replace hw : w = ZFSet.omega := hw
  replace hx : x ∈ w := hx
  replace hy : y ∈ w := hy
  subst hw
  obtain ⟨i, rfl⟩ := mem_omega_iff.1 hx
  obtain ⟨j, rfl⟩ := mem_omega_iff.1 hy
  refine ⟨![i, j], fun k ↦ ?_, ?_⟩
  · fin_cases k <;> rfl
  · simp only [testP', testQ, NatExpr.eval, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith

end OnbCohen.Hilbert
