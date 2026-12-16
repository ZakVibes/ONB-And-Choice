import Mathlib.Analysis.InnerProductSpace.Basic

/-!
Stage 0 smoke test: Mathlib's inner-product spaces load and a lemma checks.
(This uses Mathlib's classical setting; it is only a toolchain check, not part of the proof.)
-/

/-- The parallelogram law, the fact behind nearest points (H1 in the note). -/
example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
  parallelogram_law_with_norm ℝ x y
