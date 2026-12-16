import OnbCohen.HS.DCSeq
import OnbCohen.HS.DCClosed
import OnbCohen.HS.DCEnum
import OnbCohen.Cohen.DC

/-!
# Dependent choice in the flat symmetric model and Milestone HM2 (Push H2e, items 2–3)

Combines L11 steps 1–3 (`exists_dcClosed`), step 4 (`exists_dcEnum`), and step 5
(`exists_dcSeq_of_enum`) to prove `DC` in `modelNOf S G` for every `HSHull S` and generic `G`,
and packages **Milestone HM2**: a countable transitive model of `ZF + DC + ¬AC`.

## Main results
* `DCin_modelNOf`: `Cohen.DCin (modelNOf S G)` for any `HSHull S` and generic `G`.
* `NOf_DC`: `NOf S G ⊨ Cohen.DC Lset`.
* `hs_model_HM2_concrete`, `hs_model_HM2`: countable transitive model of `ZF + DC + ¬AC`.
* `zf_dc_not_proves_choice_semantically`: `ZF + DC` does not semantically imply `AC` over
  transitive set models.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen

/-! ### Dependent choice in `modelNOf S G` -/

/-- **Dependent choice (set form) in the flat symmetric model** for every `HSHull S` and
generic `G`. -/
theorem DCin_modelNOf {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
    {G : Set (Hull.Model S)} (hS : HSHull S) (hG : IsGenericM S G) : Cohen.DCin (modelNOf S G) := by
  intro X hX R hR x₀ hx₀X htot
  have hx₀N : x₀ ∈ modelNOf S G := isTransitive_modelNOf.mem_trans hx₀X hX
  obtain ⟨Xn, hXn1, hXn2, rfl⟩ := mem_modelNOf.1 hX
  obtain ⟨Rn, hRn1, hRn2, rfl⟩ := mem_modelNOf.1 hR
  obtain ⟨x0n, hx0n1, hx0n2, rfl⟩ := mem_modelNOf.1 hx₀N
  obtain ⟨c, e, Zs, α, E, hαS, hα0, hE, he, hZ, -, -, -, hc, -, -, -, hx₀Z, hZcl⟩ :=
    exists_dcClosed hS hG Xn Rn x0n ⟨hXn1, hXn2⟩ ⟨hRn1, hRn2⟩ ⟨hx0n1, hx0n2⟩
  obtain ⟨F, hFN, hFshape, hFfunc, hFonto⟩ := exists_dcEnum hS hG he hZ hα0 hαS hE hc
  exact exists_dcSeq_of_enum isTransitive_modelNOf (omega_mem_modelNOf hG hS.omega_mem)
    (NOf_ZF hG hS.omega_mem) (val_coll_mem_modelNOf hXn1 hXn2) (val_coll_mem_modelNOf hRn1 hRn2)
    hFN hx₀X hx₀Z (fun y hyZ hyX ↦ hZcl y hyZ hyX htot) hFshape hFfunc hFonto

/-- **`N ⊨ DC`** for every `HSHull S` and generic `G`. -/
theorem NOf_DC {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
    {G : Set (Hull.Model S)} (hS : HSHull S) (hG : IsGenericM S G) : NOf S G ⊨ Cohen.DC Lset :=
  (realize_DC_set isTransitive_modelNOf (omega_mem_modelNOf hG hS.omega_mem)).2
    (DCin_modelNOf hS hG)

/-! ### Milestone HM2 -/

/-- **Milestone HM2, concrete form.** For `N = modelNOf hsHull (genericG hsHull)` (the flat
one-step symmetric model built from the countable hull `hsHull`): `N` is a transitive countable
set containing `ω`, and its elements with real membership satisfy `ZF`, `DC`, and `¬choice`. -/
theorem hs_model_HM2_concrete :
    let N := modelNOf hsHull (genericG hsHull)
    N.IsTransitive ∧ ZFSet.omega ∈ N ∧ {x | x ∈ N}.Countable ∧
      NOf hsHull (genericG hsHull) ⊨ ZF Lset ∧
      NOf hsHull (genericG hsHull) ⊨ Cohen.DC Lset ∧
      NOf hsHull (genericG hsHull) ⊨ ∼(choice Lset) := by
  have hG := isGenericM_genericG hsHull
  exact ⟨isTransitive_modelNOf, omega_mem_modelNOf hG hsHull_spec.omega_mem,
    countable_modelNOf_hs _, NOf_ZF hG hsHull_spec.omega_mem, NOf_DC hsHull_spec hG,
    NOf_not_choice hsHull_spec hG⟩

/-- **Milestone HM2: a countable transitive model of `ZF + DC + ¬AC`.** There is a transitive,
countable set `N ∋ ω` whose elements, with real membership (`setStr N`), satisfy every axiom of
`ZF Lset`, dependent choice `Cohen.DC Lset`, and the negation of `choice Lset`. -/
theorem hs_model_HM2 : ∃ N : ZFSet.{0}, N.IsTransitive ∧ ZFSet.omega ∈ N ∧
    {x | x ∈ N}.Countable ∧
    (letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) ∧
    (letI := setStr N; {x // x ∈ N} ⊨ Cohen.DC Lset) ∧
    (letI := setStr N; {x // x ∈ N} ⊨ ∼(choice Lset)) :=
  ⟨_, hs_model_HM2_concrete⟩

/-- **`ZF + DC` does not semantically imply `AC`** over transitive set models: not every
transitive set `N ∋ ω` whose elements (with real membership) satisfy `ZF Lset` and `Cohen.DC Lset`
satisfies `choice Lset`. -/
theorem zf_dc_not_proves_choice_semantically : ¬ ∀ N : ZFSet.{0}, N.IsTransitive →
    ZFSet.omega ∈ N → (letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) →
    (letI := setStr N; {x // x ∈ N} ⊨ Cohen.DC Lset) →
      (letI := setStr N; {x // x ∈ N} ⊨ choice Lset) := by
  intro h
  obtain ⟨N, h1, h2, -, h4, h5, h6⟩ := hs_model_HM2
  let := setStr N
  rw [Sentence.realize_not] at h6
  exact h6 (h N h1 h2 h4 h5)

end OnbCohen.HS
