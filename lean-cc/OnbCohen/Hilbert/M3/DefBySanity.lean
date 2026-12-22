import OnbCohen.Hilbert.M3.Finite

/-!
# Sanity test for the explicit calculus `DefBy` (M3, Push 32, part 4)

One small closed sentence, built from atoms with the combinators of `DefBy.lean` (no `simp`
through the formula), and its meaning proved uniformly for every transitive `N` with `ω ∈ N`:

  `∀ w (w = ω → ∃ z (z = ∅ ∧ z ∈ w))`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen

/-- `∀ w (isOmega w → ∃ z (isEmpty z ∧ z ∈ w))`. Inside, `R`'s variable `0` is the newest bound
variable (`w` in the outer body; `z`, then `w` as variable `1`, in the inner body). -/
def sanityBF : Lset.Sentence :=
  ∀' ((reindex isOmegaBF (Fin.rev ∘ ![0])).imp
    (∃' (reindex isEmptyBF (Fin.rev ∘ ![0]) ⊓
      Term.mem (bv Lset (Fin.rev 0)) (bv Lset (Fin.rev 1)))))

variable {N : ZFSet.{0}}

/-- The meaning of `sanityBF`, by composing the calculus. -/
theorem defBy_sanityBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) :
    DefBy N sanityBF fun _ ↦ ∀ w ∈ N, w = ZFSet.omega → ∃ z ∈ N, z = ∅ ∧ z ∈ w :=
  ((DefBy.isOmega hN hω 0).imp ((DefBy.isEmpty hN 0).and (DefBy.mem 0 1)).ex).all

/-- The same sentence through the **guarded** calculus: the body's meaning (`True`) is only
established under the guard `w = ω` (`DefByOn.all_of`). -/
theorem defByOn_sanityBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) :
    DefByOn N (fun _ ↦ True) sanityBF fun _ ↦ ∀ w ∈ N, w = ZFSet.omega → True :=
  DefByOn.all_of ((DefBy.isOmega hN hω 0).defByOn _)
    ((((DefBy.isEmpty hN 0).and (DefBy.mem 0 1)).ex.defByOn _).of_iff fun v _ hC ↦
      iff_true_intro ⟨∅, empty_mem_of_omega_mem hN hω, rfl,
        by simp [hC.2]⟩)

/-- `sanityBF` holds in every transitive `N` with `ω ∈ N`. -/
theorem realize_sanityBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) :
    (letI := setStr N; {x // x ∈ N} ⊨ sanityBF) := by
  have h : DefBy N sanityBF fun _ ↦ True := (defBy_sanityBF hN hω).of_iff fun _ _ ↦
    iff_true_intro fun w _ hw ↦ ⟨∅, empty_mem_of_omega_mem hN hω, rfl, hw ▸ ZFSet.omega_zero⟩
  exact (h default).2 trivial

end OnbCohen.Hilbert
