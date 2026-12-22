import OnbCohen.Hilbert.M3.Sentence
import OnbCohen.Hilbert.M2Full

/-!
# Milestone M3: `ZF + ONBσ ⊬ CC` semantically over transitive models (Push 37)

Design `m3-design.md` §6. Instantiates `realize_ONBσ` at Cohen's symmetric model
`N = modelNOf cohenHull6 (genericG cohenHull6)` using `cohen_model_M2_full` and
`insertClosed_modelNOf`, yielding a countable transitive model of `ZF + ONBσ + ¬CC` for the
explicit parameter-free first-order `Lset`-sentence `ONBσ`, and hence semantic non-derivability
of `CC` from `ZF + ONBσ`.

## Main results
* `cohen_model_M3_concrete`: concrete witness at `modelNOf cohenHull6 (genericG cohenHull6)`.
* `cohen_model_M3`: existential Milestone M3 statement.
* `zf_onb_not_proves_CC_semantically`: semantic non-derivability over transitive models `N ∋ ω`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen

/-- **Milestone M3, concrete form.** At `N = modelNOf cohenHull6 (genericG cohenHull6)`: `N` is
transitive, countable, contains `ω`, and with real membership (`setStr N`) satisfies `ZF Lset`,
the explicit closed `Lset`-sentence `ONBσ`, and `∼(CC Lset)`. -/
theorem cohen_model_M3_concrete :
    let N := modelNOf cohenHull6 (genericG cohenHull6)
    N.IsTransitive ∧ ZFSet.omega ∈ N ∧ {x | x ∈ N}.Countable ∧
      NOf cohenHull6 (genericG cohenHull6) ⊨ ZF Lset ∧
      NOf cohenHull6 (genericG cohenHull6) ⊨ ONBσ ∧
      NOf cohenHull6 (genericG cohenHull6) ⊨ ∼(CC Lset) := by
  have hG := isGenericM_genericG cohenHull6
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -, -, -, -⟩ := cohen_model_M2_full
  have hONB : NOf cohenHull6 (genericG cohenHull6) ⊨ ONBσ :=
    (realize_ONBσ h1 h2 (insertClosed_modelNOf hG) h6).2 h7
  exact ⟨h1, h2, h3, h4, hONB, h5⟩

/-- **Milestone M3: a countable transitive model of `ZF + ONBσ + ¬CC`.** There is a transitive,
countable set `N ∋ ω` whose elements, with real membership (`setStr N`), satisfy every axiom of
`ZF Lset`, the explicit closed first-order sentence `ONBσ`, and `∼(CC Lset)`. -/
theorem cohen_model_M3 : ∃ N : ZFSet.{0}, N.IsTransitive ∧ ZFSet.omega ∈ N ∧
    {x | x ∈ N}.Countable ∧
    (letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) ∧
    (letI := setStr N; {x // x ∈ N} ⊨ ONBσ) ∧
    (letI := setStr N; {x // x ∈ N} ⊨ ∼(CC Lset)) :=
  ⟨_, cohen_model_M3_concrete⟩

/-- **`ZF + ONBσ` does not semantically imply `CC`** over transitive set models: not every
transitive set `N ∋ ω` whose elements (with real membership) satisfy `ZF Lset` and `ONBσ`
satisfies `CC Lset`. -/
theorem zf_onb_not_proves_CC_semantically : ¬ ∀ N : ZFSet.{0}, N.IsTransitive →
    ZFSet.omega ∈ N → (letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) →
    (letI := setStr N; {x // x ∈ N} ⊨ ONBσ) →
    (letI := setStr N; {x // x ∈ N} ⊨ CC Lset) := by
  intro h
  obtain ⟨N, h1, h2, -, h4, h5, h6⟩ := cohen_model_M3
  let := setStr N
  rw [Sentence.realize_not] at h6
  exact h6 (h N h1 h2 h4 h5)

end OnbCohen.Hilbert
