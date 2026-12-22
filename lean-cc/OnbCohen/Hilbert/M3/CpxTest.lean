import OnbCohen.Hilbert.M3.CpxMul
import OnbCohen.Hilbert.M3.CpxOrder

/-!
# A closed sentence using the M3 scalar layer

The sentence tests multiplication by the complex code for one.
-/

open FirstOrder Language
open OnbCohen.Forcing OnbCohen.Cohen

namespace OnbCohen.Hilbert

variable {N : ZFSet.{0}}

/-- For `w = ω`, every complex code that is one multiplies any complex code to itself. -/
@[irreducible]
def cpxOneMulSentence : Lset.Sentence :=
  ∀' ((reindex isOmegaBF (Fin.rev ∘ ![0])).imp
    (∀' ((reindex isCpxBF (Fin.rev ∘ ![1, 0] ∘ Fin.rev) ⊓
      reindex (isGaussBF 1 0) (Fin.rev ∘ ![1, 0] ∘ Fin.rev)).imp
      (∀' ((reindex isCpxBF (Fin.rev ∘ ![2, 0] ∘ Fin.rev)).imp
        (reindex cpxMulBF (Fin.rev ∘ ![2, 1, 0, 0] ∘ Fin.rev)))))))

/-- The closed multiplication sentence holds in every transitive, insert-closed `N`
containing `ω`. -/
theorem realize_cpxOneMulSentence (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) : (letI := setStr N; {x // x ∈ N} ⊨ cpxOneMulSentence) := by
  rw [cpxOneMulSentence]
  have hc := (defByOn_isCpxBF hN hω hI).substW (![1, 0] : Fin 2 → Fin 2)
  have hg := (defByOn_isGaussBF_dec hN hω hI 1 0).subst (![1, 0] : Fin 2 → Fin 2)
  have hc' := (defByOn_isCpxBF hN hω hI).substW (![2, 0] : Fin 2 → Fin 3)
  have hm := (defByOn_cpxMulBF hN hω hI).subst (![2, 1, 0, 0] : Fin 4 → Fin 3)
  have h := DefByOn.all_of (C := fun _ : Fin 0 → ZFSet.{0} ↦ True)
    ((DefBy.isOmega hN hω 0).defByOn _)
    (DefByOn.all_of
      ((hc.and_of (hg.mono fun _ _ h ↦ h)).mono fun _ _ h ↦ h.2)
      (DefByOn.all_of (hc'.mono fun _ _ h ↦ h.1.2)
        (hm.mono fun _ _ h ↦ ⟨h.1.1.2, h.1.2.1, h.2, h.2⟩)))
  refine (h default trivial).2 fun w _ hw c _ hC c' _ hC' ↦ ?_
  have hone : decC c = (1 : ℂ) := by simpa using hC.2
  change decC c' = decC c * decC c'
  rw [hone, one_mul]

end OnbCohen.Hilbert
