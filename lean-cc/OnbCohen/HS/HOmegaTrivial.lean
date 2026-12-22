import OnbCohen.HS.HOmega
import OnbCohen.Hilbert.Sanity

/-!
# Cauchy-complete spaces exist in every transitive model of ZF: the zero space

Copied from the non-vacuity section of `HS/HFinal.lean` in the length-`ω₁` project.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen OnbCohen.Hilbert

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

end OnbCohen.HS
