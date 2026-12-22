import OnbCohen.HS.Supports
import OnbCohen.Forcing.Definability

/-!
# L8: definability implies support (Push H3a, checkpoint 3)

Design `hs-design.md` §4, L8 (= Note Fact 3.3). Packages the library's `SymForcingData.F3_le`
at `hsData` in terms of `HasSupp`: an element of `N` that is the unique solution in `N` of an
`Lset`-formula whose parameters all have support `e` also has support `e`.

## Main results
* `HasSupp.of_definable`: **L8.** Unique definability in `N` preserves `HasSupp S G e`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- **L8, definability implies support.** If `y ∈ N` is the unique solution in `N` of a formula
`φ(w, z)` whose parameters `w i` all have support `e`, then `y` has support `e`. -/
theorem HasSupp.of_definable (hG : IsGenericM S G) {k : ℕ} (φ : Lset.BoundedFormula Empty (k + 1))
    (w : Fin k → NOf S G) {e : Set Label} (hw : ∀ i, HasSupp S G e (w i).1) (y : NOf S G)
    (hy : ∀ z : NOf S G, φ.Realize default (Fin.snoc w z) ↔ z = y) : HasSupp S G e y.1 := by
  choose xs h1 h2 hval hfix using hw
  exact SymForcingData.F3_le (D := hsData) hG φ xs (fun i ↦ ⟨h1 i, h2 i⟩) w
    (fun i ↦ (hval i).symm) y hy (fix e) hfix

end OnbCohen.HS
