import OnbCohen.HS.CauchyComplete
import OnbCohen.HS.NotCC
import OnbCohen.HS.GlobalBasis
import OnbCohen.HS.Hull2
import OnbCohen.Hilbert.M3.M3ZF

/-!
# `ZF + ONB_C` does not prove countable choice

`ONB_C` says that every Cauchy-complete complex inner product space has an orthonormal basis.
The length-`ω` symmetric model `N` satisfies `ZF + ONB_C`, and countable choice fails in it.

## Main results
* `omega_model_concrete`, `omega_model`: a countable transitive model of `ZF + ONB_C + ONBσ + ¬CC`.
* `not_models_CC_of_ZF_ONB_C`: `ZF + ONB_C` does not entail `CC` (Mathlib's `⊨ᵇ`).
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen OnbCohen.Hilbert

section

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

theorem NOf_ONBσ (hS : HSHull2 S) (hG : IsGenericM S G) : NOf S G ⊨ ONBσ :=
  (realize_ONBσ_of_ZF isTransitive_modelNOf (omega_mem_modelNOf hG hS.omega_mem)
    (NOf_ZF hG hS.omega_mem)).2 (hs_exists_onb hS hG)

/-- **`N ⊨ ONB_C`**, without any choice in `N`. -/
theorem NOf_ONB_C (hS : HSHull2 S) (hG : IsGenericM S G) : NOf S G ⊨ ONB_C :=
  (realize_ONB_C_of_ZF isTransitive_modelNOf (omega_mem_modelNOf hG hS.omega_mem)
    (NOf_ZF hG hS.omega_mem)).2 fun h hhN hc ↦
      hs_exists_onb hS hG h hhN (isSigmaHilbN_of_isCauchyHilbN hS.toHSHull hG hhN hc)

/-- **`N ⊨ ¬CC`.** -/
theorem NOf_not_CC (hS : HSHull S) (hG : IsGenericM S G) : NOf S G ⊨ ∼(CC Lset) := by
  rw [Sentence.realize_not]
  exact fun h ↦ not_CCin hS hG
    ((realize_CC_set isTransitive_modelNOf (omega_mem_modelNOf hG hS.omega_mem)).1 h)

end

/-- **Concrete form**, for `N = modelNOf hsHull2 (genericG hsHull2)`. -/
theorem omega_model_concrete :
    let N := modelNOf hsHull2 (genericG hsHull2)
    N.IsTransitive ∧ ZFSet.omega ∈ N ∧ {x | x ∈ N}.Countable ∧
      NOf hsHull2 (genericG hsHull2) ⊨ ZF Lset ∧
      NOf hsHull2 (genericG hsHull2) ⊨ ONB_C ∧
      NOf hsHull2 (genericG hsHull2) ⊨ ONBσ ∧
      NOf hsHull2 (genericG hsHull2) ⊨ ∼(CC Lset) := by
  have hG := isGenericM_genericG hsHull2
  exact ⟨isTransitive_modelNOf, omega_mem_modelNOf hG hsHull2_spec.omega_mem,
    countable_modelNOf_hs _, NOf_ZF hG hsHull2_spec.omega_mem, NOf_ONB_C hsHull2_spec hG,
    NOf_ONBσ hsHull2_spec hG, NOf_not_CC hsHull2_spec.toHSHull hG⟩

/-- **A countable transitive model of `ZF + ONB_C + ONBσ + ¬CC`.** -/
theorem omega_model : ∃ N : ZFSet.{0}, N.IsTransitive ∧ ZFSet.omega ∈ N ∧
    {x | x ∈ N}.Countable ∧
    (letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) ∧
    (letI := setStr N; {x // x ∈ N} ⊨ ONB_C) ∧
    (letI := setStr N; {x // x ∈ N} ⊨ ONBσ) ∧
    (letI := setStr N; {x // x ∈ N} ⊨ ∼(CC Lset)) :=
  ⟨_, omega_model_concrete⟩

/-- **`ZF + ONB_C` does not entail countable choice**: "every Cauchy-complete inner product space
has an orthonormal basis" does not imply `CC` over `ZF`. -/
theorem not_models_CC_of_ZF_ONB_C : ¬ ((ZF Lset ∪ {ONB_C}) ⊨ᵇ CC Lset) := by
  intro h
  obtain ⟨N, -, hω, -, hZF, hONB, -, hnot⟩ := omega_model
  let := setStr N
  have : Nonempty {x // x ∈ N} := ⟨⟨ZFSet.omega, hω⟩⟩
  have : {x // x ∈ N} ⊨ ZF Lset := hZF
  have : {x // x ∈ N} ⊨ (ZF Lset ∪ {ONB_C}) := by
    rw [Theory.model_iff]
    rintro φ (hφ | hφ)
    · exact Theory.realize_sentence_of_mem (ZF Lset) hφ
    · rw [Set.mem_singleton_iff.1 hφ]
      exact hONB
  rw [Sentence.realize_not] at hnot
  exact hnot (h.realize_sentence {x // x ∈ N})

end OnbCohen.HS
