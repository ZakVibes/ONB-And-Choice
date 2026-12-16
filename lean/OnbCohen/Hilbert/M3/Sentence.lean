import OnbCohen.Hilbert.M3.Onb

/-!
# The deep first-order sentence `ONBσ` and its realization theorem (Push 36, part 3)

Design `m3-design.md` §5. Defines the closed `Lset`-sentence `ONBσ` (pure `∈`, no parameters)
asserting that every `σ`-complete complex inner product space has an orthonormal basis, and proves
that in any transitive, insert-closed set `N` containing `ω` and all Gaussian rational codes,
`N ⊨ ONBσ` is equivalent to the unchanged M2 clause `∀ h ∈ N, IsSigmaHilbN N h → ∃ B ∈ N,
IsONBN N h B`.

## Main definitions
* `ONBσ`: the closed `Lset`-sentence.

## Main results
* `realize_ONBσ`: `(letI := setStr N; {x // x ∈ N} ⊨ ONBσ) ↔ ∀ h ∈ N, IsSigmaHilbN N h →
  ∃ B ∈ N, IsONBN N h B`.
-/

open FirstOrder Language ZFSet OnbCohen.Forcing OnbCohen.Cohen

namespace OnbCohen.Hilbert

variable {N : ZFSet.{0}}

/-- **The closed first-order `Lset`-sentence `ONBσ`** (pure `∈`, no parameters):
`∀ w (isOmega w → ∀ h (ipsSigma(w, h) → ∃ B onb(w, h, B)))`. -/
@[irreducible]
def ONBσ : Lset.Sentence :=
  ∀' ((reindex isOmegaBF (Fin.rev ∘ ![0])).imp
    (∀' ((atSlots ipsSigmaBF ![1, 0]).imp
      (∃' (atSlots onbBF ![2, 1, 0])))))

/-- **Realization theorem for `ONBσ`**: in any transitive, insert-closed set `N` containing `ω`
and all Gaussian rational codes, `N ⊨ ONBσ` is equivalent to the unchanged M2 clause. -/
theorem realize_ONBσ (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N)
    (hG : HasGaussRat N) :
    (letI := setStr N; {x // x ∈ N} ⊨ ONBσ) ↔
      ∀ h ∈ N, IsSigmaHilbN N h → ∃ B ∈ N, IsONBN N h B := by
  rw [ONBσ]
  have hs := (defByOn_ipsSigmaBF hN hω hI hG).substW (![1, 0] : Fin 2 → Fin 2)
  have ho := (defByOn_onbBF hN hω hI).subst (![2, 1, 0] : Fin 3 → Fin 3)
  have ho' := ho.mono
    (C' := fun u : Fin 3 → ZFSet.{0} ↦
      ((True ∧ u 2 = ZFSet.omega) ∧ IsSigmaHilbN N (u 1)))
    fun _ _ h ↦ ⟨h.1.2, h.2.isIPS⟩
  have h := DefByOn.all_of (C := fun _ : Fin 0 → ZFSet.{0} ↦ True)
    ((DefBy.isOmega hN hω 0).defByOn _)
    (DefByOn.all_of (hs.mono fun _ _ h ↦ h.2)
      (ho'.ex_tail (C := fun v ↦ (True ∧ v 1 = ZFSet.omega) ∧ IsSigmaHilbN N (v 0))))
  refine (h default trivial).trans ?_
  exact ⟨fun H h hhN hh ↦ H ZFSet.omega hω rfl h hhN hh,
    fun H _ _ _ h hhN hh ↦ H h hhN hh⟩

end OnbCohen.Hilbert
