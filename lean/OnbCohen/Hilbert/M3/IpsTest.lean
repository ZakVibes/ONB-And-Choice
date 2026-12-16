import OnbCohen.Hilbert.M3.Sigma

/-!
# A closed sentence using the M3 σ-complete space layer

The sentence asserts that every σ-complete coded inner product space has a zero vector,
exercising `ipsSigmaBF` and its meaning lemma inside a closed `Lset`-sentence.
-/

open FirstOrder Language ZFSet
open OnbCohen.Forcing OnbCohen.Cohen

namespace OnbCohen.Hilbert

variable {N : ZFSet.{0}}

/-- In slots `(h, z)`, `z` is the zero vector of the coded space `h`. -/
abbrev zeroVecAt {k : ℕ} (h z : Fin k) : Lset.BoundedFormula Empty k :=
  reindex isZeroVecBF (Fin.rev ∘ ![h, z])

theorem defByOn_zeroVecAt {k : ℕ} (hN : N.IsTransitive) (h z : Fin k) :
    DefByOn N (fun v ↦ IsIPS N (v h)) (zeroVecAt h z) fun v ↦ v z = vzero (v h) :=
  DefByOn.atomOn isZeroVecBF (fun a ↦ IsIPS N (a 0)) (fun a ↦ a 1 = vzero (a 0))
    (fun xs hh ↦ realize_isZeroVecBF hN hh xs rfl) ![h, z]

/-- For `w = ω`, every σ-complete coded inner product space has a zero vector. -/
@[irreducible]
def ipsSigmaZeroSentence : Lset.Sentence :=
  ∀' ((reindex isOmegaBF (Fin.rev ∘ ![0])).imp
    (∀' ((atSlots ipsSigmaBF ![1, 0]).imp
      (∃' (zeroVecAt 1 0)))))

/-- The closed sentence holds in every transitive, insert-closed `N` containing `ω` and all
Gaussian rational codes. -/
theorem realize_ipsSigmaZeroSentence (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) (hG : HasGaussRat N) :
    (letI := setStr N; {x // x ∈ N} ⊨ ipsSigmaZeroSentence) := by
  rw [ipsSigmaZeroSentence]
  have hs := (defByOn_ipsSigmaBF hN hω hI hG).substW (![1, 0] : Fin 2 → Fin 2)
  have hz := (defByOn_zeroVecAt (k := 3) hN 1 0).mono
    (C' := fun u ↦ (True ∧ u 2 = ZFSet.omega) ∧ IsSigmaHilbN N (u 1))
    (fun _ _ h ↦ h.2.isIPS)
  have h := DefByOn.all_of (C := fun _ : Fin 0 → ZFSet.{0} ↦ True)
    ((DefBy.isOmega hN hω 0).defByOn _)
    (DefByOn.all_of (hs.mono fun _ _ h ↦ h.2)
      (hz.ex_tail (C := fun v ↦ (True ∧ v 1 = ZFSet.omega) ∧ IsSigmaHilbN N (v 0))))
  refine (h default trivial).2 fun w _ _ h _ hh ↦ ?_
  exact ⟨vzero h, hh.isIPS.mem_N_of_mem_ipsX hN hh.isIPS.vzero_mem, rfl⟩

end OnbCohen.Hilbert
