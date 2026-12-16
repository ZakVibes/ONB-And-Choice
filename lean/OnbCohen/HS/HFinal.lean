import OnbCohen.HS.HM3
import OnbCohen.Hilbert.M3.CauchySigma
import OnbCohen.Hilbert.Sanity

/-!
# H-final: a countable transitive model of `ZF + DC + ONB_C + ¬AC` (Push H5c)

`ONB_C` is the sentence "every Cauchy-complete complex inner product space has an orthonormal
basis" (`Hilbert/M3/CauchySentence.lean`). The Holy–Schilhan-style model (a one-step symmetric
extension; not proved equal to their model) satisfies `ZF + DC + ONBσ` (`HS/HM3.lean`); under `DC` every Cauchy-complete space is σ-complete
(`Hilbert/M3/CauchySigma.lean`), so the model satisfies `ONB_C` as well.

## Main results
* `NOf_ONB_C`: `NOf S G ⊨ ONB_C` for every `HSHull2 S` and generic `G`.
* `hs_model_HFinal_concrete`, `hs_model_HFinal`: a countable transitive model of
  `ZF + DC + ONB_C + ONBσ + ¬AC`.
* `zf_dc_onbC_not_proves_choice_semantically`, `not_models_choice_of_ZF_DC_ONB_C`:
  `ZF + DC + ONB_C` does not imply `AC`.
* Non-vacuity: `CN_mem_of_ZF`, `trivialIPS_mem_of_ZF`, `isCauchyHilbN_trivialIPS`,
  `hs_HFinal_nonvacuous_trivial` (the zero space is a Cauchy-complete space of the model).
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen OnbCohen.Hilbert

/-- **`N ⊨ ONB_C`** for every `HSHull2 S` and generic `G`. -/
theorem NOf_ONB_C {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
    {G : Set (Hull.Model S)} (hS : HSHull2 S) (hG : IsGenericM S G) : NOf S G ⊨ ONB_C :=
  onbC_of_onbσ_of_DC isTransitive_modelNOf (omega_mem_modelNOf hG hS.omega_mem)
    (NOf_ZF hG hS.omega_mem) (NOf_DC hS.toHSHull hG) (NOf_ONBσ hS hG)

/-- **H-final, concrete form.** For `N = modelNOf hsHull2 (genericG hsHull2)`: `N` is a
transitive countable set containing `ω`, and its elements with real membership satisfy `ZF`,
`DC`, `ONB_C`, `ONBσ` and `¬choice`. -/
theorem hs_model_HFinal_concrete :
    let N := modelNOf hsHull2 (genericG hsHull2)
    N.IsTransitive ∧ ZFSet.omega ∈ N ∧ {x | x ∈ N}.Countable ∧
      NOf hsHull2 (genericG hsHull2) ⊨ ZF Lset ∧
      NOf hsHull2 (genericG hsHull2) ⊨ Cohen.DC Lset ∧
      NOf hsHull2 (genericG hsHull2) ⊨ ONB_C ∧
      NOf hsHull2 (genericG hsHull2) ⊨ ONBσ ∧
      NOf hsHull2 (genericG hsHull2) ⊨ ∼(choice Lset) := by
  have hG := isGenericM_genericG hsHull2
  exact ⟨isTransitive_modelNOf, omega_mem_modelNOf hG hsHull2_spec.omega_mem,
    countable_modelNOf_hs _, NOf_ZF hG hsHull2_spec.omega_mem,
    NOf_DC hsHull2_spec.toHSHull hG, NOf_ONB_C hsHull2_spec hG, NOf_ONBσ hsHull2_spec hG,
    NOf_not_choice hsHull2_spec.toHSHull hG⟩

/-- **H-final, model form: a countable transitive model of `ZF + DC + ONB_C + ¬AC`.** -/
theorem hs_model_HFinal : ∃ N : ZFSet.{0}, N.IsTransitive ∧ ZFSet.omega ∈ N ∧
    {x | x ∈ N}.Countable ∧
    (letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) ∧
    (letI := setStr N; {x // x ∈ N} ⊨ Cohen.DC Lset) ∧
    (letI := setStr N; {x // x ∈ N} ⊨ ONB_C) ∧
    (letI := setStr N; {x // x ∈ N} ⊨ ONBσ) ∧
    (letI := setStr N; {x // x ∈ N} ⊨ ∼(choice Lset)) :=
  ⟨_, hs_model_HFinal_concrete⟩

/-- **`ZF + DC + ONB_C` does not semantically imply `AC`** over transitive set models. -/
theorem zf_dc_onbC_not_proves_choice_semantically : ¬ ∀ N : ZFSet.{0}, N.IsTransitive →
    ZFSet.omega ∈ N → (letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) →
    (letI := setStr N; {x // x ∈ N} ⊨ Cohen.DC Lset) →
    (letI := setStr N; {x // x ∈ N} ⊨ ONB_C) →
      (letI := setStr N; {x // x ∈ N} ⊨ choice Lset) := by
  intro h
  obtain ⟨N, h1, h2, -, h4, h5, h6, -, h7⟩ := hs_model_HFinal
  let := setStr N
  rw [Sentence.realize_not] at h7
  exact h7 (h N h1 h2 h4 h5 h6)

/-- **H-final: `ZF + DC + ONB_C` does not semantically entail `AC`** (Mathlib's `⊨ᵇ`). -/
theorem not_models_choice_of_ZF_DC_ONB_C :
    ¬ ((ZF Lset ∪ {Cohen.DC Lset, ONB_C}) ⊨ᵇ choice Lset) := by
  intro h
  obtain ⟨N, -, hω, -, hZF, hDC, hONB, -, hnot⟩ := hs_model_HFinal
  let := setStr N
  have : Nonempty {x // x ∈ N} := ⟨⟨ZFSet.omega, hω⟩⟩
  have : {x // x ∈ N} ⊨ ZF Lset := hZF
  have : {x // x ∈ N} ⊨ (ZF Lset ∪ {Cohen.DC Lset, ONB_C}) := by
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

/-! ### Non-vacuity: the zero space is a Cauchy-complete space of the model -/

section NonVacuity

variable {N : ZFSet.{0}}

/-- The trivial space `({∅}, …)` satisfies `IsCauchyHilbN N`. -/
theorem isCauchyHilbN_trivialIPS (hmem : trivialIPS N ∈ N) (hG : HasGaussRat N) :
    IsCauchyHilbN N (trivialIPS N) where
  isIPS := isIPS_trivialIPS hmem hG
  complete := by
    intro f _ _ hX _
    have hh := isIPS_trivialIPS hmem hG
    have h0 : ∀ n : ℕ, funApp f (natZ n) = ∅ := fun n ↦
      ZFSet.mem_singleton.1 (by simpa [trivialIPS] using hX n)
    refine ⟨∅, by simp [trivialIPS], fun ε hε ↦ ⟨0, fun m _ ↦ ?_⟩⟩
    have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
    rw [h0, hh.distSq_self (by simp [trivialIPS])]
    positivity

private theorem powerSet_mem_ZF : powerSet Lset ∈ ZF Lset :=
  Or.inl (Or.inl (Or.inl (by simp)))

/-- **The set of complex codes of `N` is an element of `N`**, for every transitive `N ∋ ω`
with `N ⊨ ZF Lset` (Power set, products and Separation in `N`). -/
theorem CN_mem_of_ZF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hZF : letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) : CN N ∈ N := by
  have hI := insertClosed_of_ZF_set hN hZF
  have hA : ZFSet.prod (ZFSet.prod ZFSet.omega ZFSet.omega) ZFSet.omega ∈ N :=
    prod_mem_of_ZF hN hω hZF (prod_mem_of_ZF hN hω hZF hω hω) hω
  have hQ : QZ ⊆ ZFSet.prod (ZFSet.prod ZFSet.omega ZFSet.omega) ZFSet.omega := by
    intro z hz
    obtain ⟨q, rfl⟩ := mem_QZ.1 hz
    refine ZFSet.pair_mem_prod.2 ⟨?_, natZ_mem_omega _⟩
    generalize q.num = i
    cases i <;> exact ZFSet.pair_mem_prod.2 ⟨natZ_mem_omega _, natZ_mem_omega _⟩
  obtain ⟨P, hPN, hP⟩ : ∃ P ∈ N, ∀ r, IsCut N r → r ∈ P := by
    let := setStr N
    have : SetStructure Lset {z // z ∈ N} (memN N) := Lset.setStructureOf _
    have : Nonempty {z // z ∈ N} := ⟨⟨_, hω⟩⟩
    have := hZF
    have hpow := (realize_powerSet (L := Lset) (r := memN N)).1
      (Theory.realize_sentence_of_mem (ZF Lset) powerSet_mem_ZF)
    obtain ⟨P, hP⟩ := hpow ⟨_, hA⟩
    exact ⟨P.1, P.2, fun r hr ↦ hP ⟨r, hr.1⟩ fun w hw ↦ hQ (hr.2.1 hw)⟩
  have hPP : ZFSet.prod P P ∈ N := prod_mem_of_ZF hN hω hZF hPN hPN
  have hs := (defByOn_isCpxBF hN hω hI).substW (![1, 0] : Fin 2 → Fin 2)
  have hd := (((DefBy.isOmega hN hω (k := 2) 1).defByOn (fun _ ↦ True)).and_of
    (hs.mono fun _ _ h ↦ h.2)).toDefBy fun _ _ ↦ trivial
  have hsep := sep_mem_of_defBy hN hZF hd ![ZFSet.omega] (fun i ↦ by fin_cases i; exact hω) hPP
  convert hsep using 1
  ext c
  rw [mem_CN, ZFSet.mem_sep]
  constructor
  · intro hc
    obtain ⟨-, r₁, r₂, h1, h2, rfl⟩ := id hc
    exact ⟨ZFSet.pair_mem_prod.2 ⟨hP _ h1, hP _ h2⟩, rfl, hc⟩
  · exact fun h ↦ h.2.2

/-- **The trivial space is an element of every transitive `N ∋ ω` with `N ⊨ ZF Lset`.** -/
theorem trivialIPS_mem_of_ZF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hZF : letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) : trivialIPS N ∈ N := by
  have hI := insertClosed_of_ZF_set hN hZF
  have h0 : (∅ : ZFSet.{0}) ∈ N := empty_mem_of_omega_mem hN hω
  have hs : ∀ z ∈ N, ({z} : ZFSet.{0}) ∈ N := fun z hz ↦ by
    rw [← LawfulSingleton.insert_empty_eq z]; exact hI z hz ∅ h0
  have hc00 : cpxRatCut 0 0 ∈ N := (hasGaussRat_of_ZF hN hω hZF 0 0).1
  have hp00 := hI.pair_mem h0 h0 h0
  have hadd : trivialAdd ∈ N := hs _ (hI.pair_mem h0 hp00 h0)
  have hsmul : trivialSmul N ∈ N :=
    prod_mem_of_ZF hN hω hZF (prod_mem_of_ZF hN hω hZF (CN_mem_of_ZF hN hω hZF) (hs _ h0))
      (hs _ h0)
  have hip : trivialIp ∈ N := hs _ (hI.pair_mem h0 hp00 hc00)
  exact hI.pair_mem h0 (hs _ h0) (hI.pair_mem h0 hadd (hI.pair_mem h0 hsmul hip))

end NonVacuity

/-- **Non-vacuity of the Cauchy-complete clause in the H-final model.** For
`N = modelNOf hsHull2 (genericG hsHull2)` (the model of `hs_model_HFinal`): the trivial space
`trivialIPS N` is an element of `N`, it is a Cauchy-complete inner product space of `N`
(`IsCauchyHilbN`), and `∅` is an orthonormal basis of it. -/
theorem hs_HFinal_nonvacuous_trivial :
    let N := modelNOf hsHull2 (genericG hsHull2)
    trivialIPS N ∈ N ∧ IsCauchyHilbN N (trivialIPS N) ∧ IsONBN N (trivialIPS N) ∅ := by
  have hG := isGenericM_genericG hsHull2
  have hω := omega_mem_modelNOf hG hsHull2_spec.omega_mem
  have hZF := NOf_ZF hG hsHull2_spec.omega_mem
  have hmem := trivialIPS_mem_of_ZF isTransitive_modelNOf hω hZF
  have hGR := hasGaussRat_of_ZF isTransitive_modelNOf hω hZF
  exact ⟨hmem, isCauchyHilbN_trivialIPS hmem hGR,
    isONBN_trivialIPS isTransitive_modelNOf hmem hGR⟩

end OnbCohen.HS
