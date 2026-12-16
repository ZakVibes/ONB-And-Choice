import OnbCohen.Hilbert.M3.M3ZF
import OnbCohen.HS.GlobalBasis
import OnbCohen.HS.HM2
import OnbCohen.HS.Hull2

/-!
# Milestone HM3: a countable transitive model of `ZF + DC + ONBσ + ¬AC` (Push H4f, Step 5)

Packages `hs_exists_onb` (every σ-complete inner-product space of the Holy–Schilhan-style model
has an orthonormal basis in the model) with the earlier results `NOf_ZF`, `NOf_DC`, `NOf_not_choice`.

## Main results
* `NOf_ONBσ`: `NOf S G ⊨ ONBσ` for every `HSHull2 S` and generic `G`.
* `hs_model_HM3_concrete`, `hs_model_HM3`: a countable transitive model of
  `ZF + DC + ONBσ + ¬AC`.
* `zf_dc_onb_not_proves_choice_semantically`: `ZF + DC + ONBσ` does not imply `AC` over
  transitive set models.
* `not_models_choice_of_ZF_DC_ONBσ`: the same for Mathlib's semantic entailment `⊨ᵇ`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen OnbCohen.Hilbert

/-- **`N ⊨ ONBσ`** for every `HSHull2 S` and generic `G`. -/
theorem NOf_ONBσ {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
    {G : Set (Hull.Model S)} (hS : HSHull2 S) (hG : IsGenericM S G) : NOf S G ⊨ ONBσ :=
  (realize_ONBσ_of_ZF isTransitive_modelNOf (omega_mem_modelNOf hG hS.omega_mem)
    (NOf_ZF hG hS.omega_mem)).2 (hs_exists_onb hS hG)

/-- **Milestone HM3, concrete form.** For `N = modelNOf hsHull2 (genericG hsHull2)`: `N` is a
transitive countable set containing `ω`, and its elements with real membership satisfy `ZF`,
`DC`, `ONBσ` and `¬choice`. -/
theorem hs_model_HM3_concrete :
    let N := modelNOf hsHull2 (genericG hsHull2)
    N.IsTransitive ∧ ZFSet.omega ∈ N ∧ {x | x ∈ N}.Countable ∧
      NOf hsHull2 (genericG hsHull2) ⊨ ZF Lset ∧
      NOf hsHull2 (genericG hsHull2) ⊨ Cohen.DC Lset ∧
      NOf hsHull2 (genericG hsHull2) ⊨ ONBσ ∧
      NOf hsHull2 (genericG hsHull2) ⊨ ∼(choice Lset) := by
  have hG := isGenericM_genericG hsHull2
  exact ⟨isTransitive_modelNOf, omega_mem_modelNOf hG hsHull2_spec.omega_mem,
    countable_modelNOf_hs _, NOf_ZF hG hsHull2_spec.omega_mem,
    NOf_DC hsHull2_spec.toHSHull hG, NOf_ONBσ hsHull2_spec hG,
    NOf_not_choice hsHull2_spec.toHSHull hG⟩

/-- **Milestone HM3: a countable transitive model of `ZF + DC + ONBσ + ¬AC`.** -/
theorem hs_model_HM3 : ∃ N : ZFSet.{0}, N.IsTransitive ∧ ZFSet.omega ∈ N ∧
    {x | x ∈ N}.Countable ∧
    (letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) ∧
    (letI := setStr N; {x // x ∈ N} ⊨ Cohen.DC Lset) ∧
    (letI := setStr N; {x // x ∈ N} ⊨ ONBσ) ∧
    (letI := setStr N; {x // x ∈ N} ⊨ ∼(choice Lset)) :=
  ⟨_, hs_model_HM3_concrete⟩

/-- **`ZF + DC + ONBσ` does not semantically imply `AC`** over transitive set models: not every
transitive set `N ∋ ω` whose elements (with real membership) satisfy `ZF Lset`, `Cohen.DC Lset`
and `ONBσ` satisfies `choice Lset`. -/
theorem zf_dc_onb_not_proves_choice_semantically : ¬ ∀ N : ZFSet.{0}, N.IsTransitive →
    ZFSet.omega ∈ N → (letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) →
    (letI := setStr N; {x // x ∈ N} ⊨ Cohen.DC Lset) →
    (letI := setStr N; {x // x ∈ N} ⊨ ONBσ) →
      (letI := setStr N; {x // x ∈ N} ⊨ choice Lset) := by
  intro h
  obtain ⟨N, h1, h2, -, h4, h5, h6, h7⟩ := hs_model_HM3
  let := setStr N
  rw [Sentence.realize_not] at h7
  exact h7 (h N h1 h2 h4 h5 h6)

/-- **`ZF + DC + ONBσ` does not semantically entail `AC`** (Mathlib's `⊨ᵇ`). -/
theorem not_models_choice_of_ZF_DC_ONBσ :
    ¬ ((ZF Lset ∪ {Cohen.DC Lset, ONBσ}) ⊨ᵇ choice Lset) := by
  intro h
  obtain ⟨N, -, hω, -, hZF, hDC, hONB, hnot⟩ := hs_model_HM3
  let := setStr N
  have : Nonempty {x // x ∈ N} := ⟨⟨ZFSet.omega, hω⟩⟩
  have : {x // x ∈ N} ⊨ ZF Lset := hZF
  have : {x // x ∈ N} ⊨ (ZF Lset ∪ {Cohen.DC Lset, ONBσ}) := by
    rw [Theory.model_iff]
    rintro φ (hφ | hφ)
    · exact Theory.realize_sentence_of_mem (ZF Lset) hφ
    · rcases Set.mem_insert_iff.1 hφ with hφ | hφ
      · rw [hφ]
        exact hDC
      · rw [Set.mem_singleton_iff.1 hφ]
        exact hONB
  rw [Sentence.realize_not] at hnot
  exact hnot (h.realize_sentence {x // x ∈ N})

end OnbCohen.HS
