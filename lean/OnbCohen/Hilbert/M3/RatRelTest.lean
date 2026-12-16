import OnbCohen.Hilbert.M3.RatRel

/-!
# Tests of the rational layer (M3, Push 33b, part 3)

* Boundary cases of the codes, read through the raw meanings on `ω` (so through the formulas'
  meanings, not through `ratZ` alone): `−1 = negSucc 0` and `0` have the expected integer
  representatives; the unreduced or degenerate pairs `(0, 2)`, `(−2, 4)`, `(1, 0)` are **not**
  rational codes, while `(−1, 1)` is (it is `ratZ (−1)`); `ratLtNegBF`'s natural inequality at
  representatives of `b = 1`, `q = −2` holds and means `−2 < −1`.
* `ratTrichotomySentence`: `∀ w (w = ω → ∀ a (isRat a → ∀ b (isRat b →
  ratLt(a, b) ∨ a = b ∨ ratLt(b, a))))`, a closed sentence true in every `N` with (T)
  (`realize_ratTrichotomySentence`), composed with the guarded calculus.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen

variable {N : ZFSet.{0}}

section Boundary

variable (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N)
include hN hω hI

/-- `−1 = Int.negSucc 0` is coded with representative `0 − 1`. -/
example : IntRepRaw N ZFSet.omega (intZ (-1)) (natZ 0) (natZ 1) :=
  (intRepRaw_omega_iff hN hω hI).2 ⟨0, 1, rfl, rfl, by norm_num⟩

/-- `0` is coded with representative `3 − 3`. -/
example : IntRepRaw N ZFSet.omega (intZ 0) (natZ 3) (natZ 3) :=
  (intRepRaw_omega_iff hN hω hI).2 ⟨3, 3, rfl, rfl, by norm_num⟩

/-- `(intZ 0, natZ 2)` (zero with denominator 2) is not a rational code. -/
example : ¬ IsRatRaw N ZFSet.omega (ZFSet.pair (intZ 0) (natZ 2)) := by
  rw [isRatRaw_omega_iff hN hω hI]
  rintro ⟨q, hq⟩
  obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 hq
  have hq0 : q = 0 := Rat.num_eq_zero.1 (intZ_injective h1).symm
  have := natZ_injective h2
  rw [hq0] at this
  exact absurd this (by decide)

/-- `(intZ (−2), natZ 4)` (`−2/4`, not reduced) is not a rational code. -/
example : ¬ IsRatRaw N ZFSet.omega (ZFSet.pair (intZ (-2)) (natZ 4)) := by
  rw [isRatRaw_omega_iff hN hω hI]
  rintro ⟨q, hq⟩
  obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 hq
  have hc := q.reduced
  rw [← intZ_injective h1, ← natZ_injective h2] at hc
  exact absurd hc (by decide)

/-- `(intZ 1, natZ 0)` (denominator `0`) is not a rational code. -/
example : ¬ IsRatRaw N ZFSet.omega (ZFSet.pair (intZ 1) (natZ 0)) := by
  rw [isRatRaw_omega_iff hN hω hI]
  rintro ⟨q, hq⟩
  exact q.den_nz (natZ_injective (ZFSet.pair_inj.1 hq).2).symm

/-- `(intZ (−1), natZ 1)` is a rational code, namely `ratZ (−1)`. -/
example : IsRatRaw N ZFSet.omega (ZFSet.pair (intZ (-1)) (natZ 1)) :=
  (isRatRaw_omega_iff hN hω hI).2 ⟨-1, rfl⟩

/-- `ratLtNeg_poly_iff` at the representatives of `b = 1` (`1 − 0`, `1`) and `q = −2`
(`0 − 2`, `1`): the natural inequality `0·1 + 1·1 < 2·1 + 0·1` holds and means `−2 < −1`. -/
example : ratLtNegP.eval ![1, 0, 1, 0, 2, 1] < ratLtNegQ.eval ![1, 0, 1, 0, 2, 1] ∧
    ((-2 : ℚ) < -1) :=
  ⟨(by decide), (ratLtNeg_poly_iff 1 (-2) ![1, 0, 1, 0, 2, 1] ⟨rfl, rfl⟩ ⟨rfl, rfl⟩).1 (by decide)⟩

end Boundary

/-- **Trichotomy of rational codes**:
`∀ w (w = ω → ∀ a (isRat(w, a) → ∀ b (isRat(w, b) →
ratLt(w, a, b) ∨ a = b ∨ ratLt(w, b, a))))`. Inside the three quantifiers `b, a, w` are `R`'s
variables `0, 1, 2`. -/
def ratTrichotomySentence : Lset.Sentence :=
  ∀' ((reindex isOmegaBF (Fin.rev ∘ ![0])).imp
    (∀' ((reindex isRatBF (Fin.rev ∘ ![1, 0] ∘ Fin.rev)).imp
      (∀' ((reindex isRatBF (Fin.rev ∘ ![2, 0] ∘ Fin.rev)).imp
        (reindex ratLtBF (Fin.rev ∘ ![2, 1, 0] ∘ Fin.rev) ⊔
          (Term.bdEqual (bv Lset (Fin.rev 1)) (bv Lset (Fin.rev 0)) ⊔
            reindex ratLtBF (Fin.rev ∘ ![2, 0, 1] ∘ Fin.rev))))))))

/-- `ratTrichotomySentence` holds in every transitive `N` with `ω ∈ N`, `InsertClosed N`. -/
theorem realize_ratTrichotomySentence (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) : (letI := setStr N; {x // x ∈ N} ⊨ ratTrichotomySentence) := by
  have hlt1 := ((defByOn_ratLtBF hN hω hI).subst ![2, 1, 0]).mono
    (C' := fun u : Fin 3 → ZFSet.{0} ↦ u 2 = ZFSet.omega) fun _ _ h ↦ h
  have hlt2 := ((defByOn_ratLtBF hN hω hI).subst ![2, 0, 1]).mono
    (C' := fun u : Fin 3 → ZFSet.{0} ↦ u 2 = ZFSet.omega) fun _ _ h ↦ h
  have h := DefByOn.all_of (C := fun _ : Fin 0 → ZFSet.{0} ↦ True)
    ((DefBy.isOmega hN hω 0).defByOn _) (DefByOn.all_of
      (((defByOn_isRatBF hN hω hI).subst ![1, 0]).mono fun _ _ hC ↦ hC.2)
    (DefByOn.all_of (((defByOn_isRatBF hN hω hI).subst ![2, 0]).mono fun _ _ hC ↦ hC.1.2)
      ((hlt1.or (((DefBy.eq 1 0).defByOn _).or hlt2)).mono fun _ _ hC ↦ hC.1.1.2)))
  refine (h default trivial).2 fun w _ hw a _ ha b _ hb ↦ ?_
  replace hw : w = ZFSet.omega := hw
  obtain ⟨a', ha'⟩ : ∃ q : ℚ, a = ratZ q := ha
  obtain ⟨b', hb'⟩ : ∃ q : ℚ, b = ratZ q := hb
  change (∃ x y : ℚ, a = ratZ x ∧ b = ratZ y ∧ x < y) ∨ a = b ∨
    (∃ x y : ℚ, b = ratZ x ∧ a = ratZ y ∧ x < y)
  rcases lt_trichotomy a' b' with hab | rfl | hab
  · exact Or.inl ⟨a', b', ha', hb', hab⟩
  · exact Or.inr (Or.inl (ha'.trans hb'.symm))
  · exact Or.inr (Or.inr ⟨b', a', hb', ha', hab⟩)

end OnbCohen.Hilbert
