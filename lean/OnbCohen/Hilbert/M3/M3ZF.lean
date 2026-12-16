import OnbCohen.Hilbert.M3.M3
import Mathlib.ModelTheory.Satisfiability

/-!
# Push 37b: full ZF realization of `ONBσ` and semantic consequence `⊭ᵇ`

Design `m3-design.md` §6 and audit O16 amendment E1 (§10). Discharges the two extra hypotheses
`InsertClosed N` and `HasGaussRat N` of `realize_ONBσ` from `N ⊨ ZF Lset` for every transitive
set `N ∋ ω`, and states semantic non-derivability using Mathlib's `Theory.ModelsBoundedFormula`
(`⊨ᵇ`).

## Main results
* `insertClosed_of_ZF`: transitive `N ⊨ ZF Lset` ⇒ `InsertClosed N` (weak Pairing, weak Union,
  and Separation).
* `hasGaussRat_of_ZF`: transitive `N ∋ ω` with `N ⊨ ZF Lset` ⇒ `HasGaussRat N` (four weak
  power sets bound all `ratZ q`, and Separation with `ratLtBF` builds every `ratCut a ∈ N`).
* `realize_ONBσ_of_ZF`: `(N ⊨ ONBσ) ↔ ∀ h ∈ N, IsSigmaHilbN N h → ∃ B ∈ N, IsONBN N h B`
  for every transitive `N ∋ ω` with `N ⊨ ZF Lset`.
* `not_models_CC_of_ZF_ONBσ`: `¬ ((ZF Lset ∪ {ONBσ}) ⊨ᵇ CC Lset)`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen

/-! ### `InsertClosed N` from `N ⊨ ZF Lset` -/

private theorem pairing_mem_ZF : pairing Lset ∈ ZF Lset :=
  Or.inl (Or.inl (Or.inl (by simp)))

private theorem union_mem_ZF : union Lset ∈ ZF Lset :=
  Or.inl (Or.inl (Or.inl (by simp)))

private theorem powerSet_mem_ZF : powerSet Lset ∈ ZF Lset :=
  Or.inl (Or.inl (Or.inl (by simp)))

/-- Every transitive set model of `ZF Lset` is closed under `insert` (via weak Pairing, weak
Union, and Separation). -/
theorem insertClosed_of_ZF {N : ZFSet.{0}} (hN : N.IsTransitive)
    (hZF : letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) : InsertClosed N := by
  intro x hx y hy
  let := setStr N
  have : SetStructure Lset {z // z ∈ N} (memN N) := Lset.setStructureOf _
  have : Nonempty {z // z ∈ N} := ⟨⟨x, hx⟩⟩
  have := hZF
  have hpair := (realize_pairing (L := Lset) (r := memN N)).1
    (Theory.realize_sentence_of_mem (ZF Lset) pairing_mem_ZF)
  have hunion := (realize_union (L := Lset) (r := memN N)).1
    (Theory.realize_sentence_of_mem (ZF Lset) union_mem_ZF)
  -- Step 1: `{x} ∈ N` via weak Pairing + Separation on `z = w₀`.
  obtain ⟨p, hxp, -⟩ := hpair ⟨x, hx⟩ ⟨x, hx⟩
  let φ₁ : Lset.BoundedFormula Empty 2 := Term.bdEqual (bv Lset 1) (bv Lset 0)
  have hsep₁ := (realize_separation (L := Lset) (r := memN N) 1 φ₁).1
    (Theory.realize_sentence_of_mem (ZF Lset) (separation_mem_ZF Lset 1 φ₁))
  obtain ⟨s, hs⟩ := hsep₁ ![⟨x, hx⟩] p
  have hs_eq : s.1 = ({x} : ZFSet.{0}) := by
    ext z
    rw [ZFSet.mem_singleton]
    constructor
    · intro hz
      have h := (hs ⟨z, hN.mem_trans hz s.2⟩).1 hz
      simpa [φ₁] using h.2
    · intro hzx
      subst hzx
      refine (hs ⟨z, hx⟩).2 ⟨hxp, ?_⟩
      simp [φ₁]
  have hsN : ({x} : ZFSet.{0}) ∈ N := hs_eq ▸ s.2
  -- Step 2: `insert x y ∈ N` via weak Pairing on `({x}, y)`, weak Union, and Separation.
  obtain ⟨F, hxF, hyF⟩ := hpair ⟨{x}, hsN⟩ ⟨y, hy⟩
  obtain ⟨U, hU⟩ := hunion F
  have hxU : x ∈ U.1 := hU ⟨{x}, hsN⟩ ⟨x, hx⟩ ⟨ZFSet.mem_singleton.2 rfl, hxF⟩
  have hyU : ∀ z ∈ y, z ∈ U.1 := fun z hz ↦ hU ⟨y, hy⟩ ⟨z, hN.mem_trans hz hy⟩ ⟨hz, hyF⟩
  let φ₂ : Lset.BoundedFormula Empty 3 :=
    Term.bdEqual (bv Lset 2) (bv Lset 0) ⊔ Term.mem (bv Lset 2) (bv Lset 1)
  have hsep₂ := (realize_separation (L := Lset) (r := memN N) 2 φ₂).1
    (Theory.realize_sentence_of_mem (ZF Lset) (separation_mem_ZF Lset 2 φ₂))
  obtain ⟨w, hw⟩ := hsep₂ ![⟨x, hx⟩, ⟨y, hy⟩] U
  have hw_eq : w.1 = insert x y := by
    ext z
    rw [ZFSet.mem_insert_iff]
    constructor
    · intro hz
      have h := (hw ⟨z, hN.mem_trans hz w.2⟩).1 hz
      simpa [φ₂, memN] using h.2
    · rintro (hzx | hzy)
      · subst hzx
        refine (hw ⟨z, hx⟩).2 ⟨hxU, ?_⟩
        simp [φ₂]
      · refine (hw ⟨z, hN.mem_trans hzy hy⟩).2 ⟨hyU z hzy, ?_⟩
        simp [φ₂, memN, hzy]
  exact hw_eq ▸ w.2

/-! ### `HasGaussRat N` from `N ⊨ ZF Lset` and `ω ∈ N` -/

private theorem pair_mem_pow2 {N A P Q : ZFSet.{0}} (hI : InsertClosed N) (h0 : (∅ : ZFSet.{0}) ∈ N)
    (hP : ∀ z ∈ N, z ⊆ A → z ∈ P) (hQ : ∀ z ∈ N, z ⊆ P → z ∈ Q)
    {u v : ZFSet.{0}} (huN : u ∈ N) (hvN : v ∈ N) (huA : u ∈ A) (hvA : v ∈ A) :
    ZFSet.pair u v ∈ Q := by
  have h1N : ({u} : ZFSet.{0}) ∈ N := hI u huN ∅ h0
  have h2N : ({u, v} : ZFSet.{0}) ∈ N := hI u huN {v} (hI v hvN ∅ h0)
  have h1P : ({u} : ZFSet.{0}) ∈ P := hP _ h1N fun z hz ↦ by
    rw [ZFSet.mem_singleton] at hz; exact hz ▸ huA
  have h2P : ({u, v} : ZFSet.{0}) ∈ P := hP _ h2N fun z hz ↦ by
    rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  refine hQ _ (hI.pair_mem h0 huN hvN) fun z hz ↦ ?_
  rw [ZFSet.pair, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact h1P
  · exact h2P

/-- Every transitive set model `N ∋ ω` of `ZF Lset` contains every Gaussian-rational code
`cpxRatCut a b`. -/
theorem hasGaussRat_of_ZF {N : ZFSet.{0}} (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hZF : letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) : HasGaussRat N := by
  have hI : InsertClosed N := insertClosed_of_ZF hN hZF
  have h0 : (∅ : ZFSet.{0}) ∈ N := empty_mem_of_omega_mem hN hω
  let := setStr N
  have : SetStructure Lset {z // z ∈ N} (memN N) := Lset.setStructureOf _
  have : Nonempty {z // z ∈ N} := ⟨⟨ZFSet.omega, hω⟩⟩
  have := hZF
  have hpow : ∀ A ∈ N, ∃ P ∈ N, ∀ z ∈ N, z ⊆ A → z ∈ P := by
    intro A hA
    have hp := (realize_powerSet (L := Lset) (r := memN N)).1
      (Theory.realize_sentence_of_mem (ZF Lset) powerSet_mem_ZF) ⟨A, hA⟩
    obtain ⟨P, hP⟩ := hp
    exact ⟨P.1, P.2, fun z hz hsub ↦ hP ⟨z, hz⟩ fun w hw ↦ hsub hw⟩
  -- Four weak power sets bound every `ratZ q`.
  obtain ⟨P₁, hP₁N, hP₁⟩ := hpow ZFSet.omega hω
  obtain ⟨P₂, hP₂N, hP₂⟩ := hpow P₁ hP₁N
  obtain ⟨P₃, hP₃N, hP₃⟩ := hpow P₂ hP₂N
  obtain ⟨P₄, hP₄N, hP₄⟩ := hpow P₃ hP₃N
  have hnatP₁ : ∀ n : ℕ, natZ n ∈ P₁ := fun n ↦
    hP₁ _ (natZ_mem_of_insertClosed hI h0 n) fun x hx ↦ by
      obtain ⟨j, -, rfl⟩ := mem_natZ_iff'.1 hx
      exact natZ_mem_omega j
  have hnatP₂ : ∀ n : ℕ, natZ n ∈ P₂ := fun n ↦
    hP₂ _ (natZ_mem_of_insertClosed hI h0 n) fun x hx ↦ by
      obtain ⟨j, -, rfl⟩ := mem_natZ_iff'.1 hx
      exact hnatP₁ j
  have hintP₂ : ∀ z : ℤ, intZ z ∈ P₂ := fun z ↦ by
    cases z with
    | ofNat n =>
      exact pair_mem_pow2 hI h0 hP₁ hP₂
        (natZ_mem_of_insertClosed hI h0 0) (natZ_mem_of_insertClosed hI h0 n)
        (natZ_mem_omega 0) (natZ_mem_omega n)
    | negSucc n =>
      exact pair_mem_pow2 hI h0 hP₁ hP₂
        (natZ_mem_of_insertClosed hI h0 1) (natZ_mem_of_insertClosed hI h0 n)
        (natZ_mem_omega 1) (natZ_mem_omega n)
  have hratP₄ : ∀ q : ℚ, ratZ q ∈ P₄ := fun q ↦
    pair_mem_pow2 hI h0 hP₃ hP₄
      (intZ_mem_of_insertClosed hI h0 q.num) (natZ_mem_of_insertClosed hI h0 q.den)
      (hintP₂ q.num) (hnatP₂ q.den)
  -- Separate `ratCut a` out of `P₄` using `ratLtBF` with parameters `(ω, ratZ a)`.
  let φ : Lset.BoundedFormula Empty 3 := atSlots ratLtBF ![2, 0, 1]
  have hφ : DefByOn N (fun v ↦ v 2 = ZFSet.omega) φ fun v ↦
      ∃ q₁ q₂ : ℚ, v 0 = ratZ q₁ ∧ v 1 = ratZ q₂ ∧ q₁ < q₂ :=
    (defByOn_ratLtBF hN hω hI).substW (![2, 0, 1] : Fin 3 → Fin 3)
  have hsep := (realize_separation (L := Lset) (r := memN N) 2 φ).1
    (Theory.realize_sentence_of_mem (ZF Lset) (separation_mem_ZF Lset 2 φ))
  have hcut : ∀ a : ℚ, ratCut a ∈ N := fun a ↦ by
    have haN : ratZ a ∈ N := ratZ_mem_of_insertClosed hI h0 a
    obtain ⟨r, hr⟩ := hsep ![⟨ZFSet.omega, hω⟩, ⟨ratZ a, haN⟩] ⟨P₄, hP₄N⟩
    have hr_eq : r.1 = ratCut a := by
      ext z
      rw [ratCut, ZFSet.mem_sep]
      constructor
      · intro hz
        have h := (hr ⟨z, hN.mem_trans hz r.2⟩).1 hz
        have hreal := (hφ (Fin.snoc ![⟨ZFSet.omega, hω⟩, ⟨ratZ a, haN⟩]
          ⟨z, hN.mem_trans hz r.2⟩) (by rfl)).1 h.2
        obtain ⟨q₁, q₂, hz1, ha2, hlt⟩ := hreal
        have hza : z = ratZ q₁ := hz1
        have haq : a = q₂ := ratZ_injective ha2
        exact ⟨mem_QZ.2 ⟨q₁, hza⟩, q₁, haq ▸ hlt, hza⟩
      · rintro ⟨-, q₁, hlt, rfl⟩
        have hqN : ratZ q₁ ∈ N := ratZ_mem_of_insertClosed hI h0 q₁
        refine (hr ⟨ratZ q₁, hqN⟩).2 ⟨hratP₄ q₁, ?_⟩
        exact (hφ (Fin.snoc ![⟨ZFSet.omega, hω⟩, ⟨ratZ a, haN⟩] ⟨ratZ q₁, hqN⟩)
          (by rfl)).2 ⟨q₁, a, rfl, rfl, hlt⟩
    exact hr_eq ▸ r.2
  intro a b
  have ha := hcut a
  have hb := hcut b
  exact ⟨hI.pair_mem h0 ha hb, ratCut a, ratCut b, isCut_ratCut ha, isCut_ratCut hb, rfl⟩

/-! ### Full ZF realization theorem and semantic consequence `⊭ᵇ` -/

/-- **Full realization theorem for `ONBσ` over transitive ZF models (Push 37b, O16 E1)**:
for every transitive set `N ∋ ω` with `N ⊨ ZF Lset`, `N ⊨ ONBσ` is equivalent to the unchanged
M2 clause `∀ h ∈ N, IsSigmaHilbN N h → ∃ B ∈ N, IsONBN N h B`. -/
theorem realize_ONBσ_of_ZF {N : ZFSet.{0}} (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hZF : letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) :
    (letI := setStr N; {x // x ∈ N} ⊨ ONBσ) ↔
      ∀ h ∈ N, IsSigmaHilbN N h → ∃ B ∈ N, IsONBN N h B :=
  realize_ONBσ hN hω (insertClosed_of_ZF hN hZF) (hasGaussRat_of_ZF hN hω hZF)

/-- **`ZF + ONBσ` does not semantically entail `CC`** in Mathlib's `Theory.ModelsBoundedFormula`
(`⊨ᵇ`) sense (O16 E1). -/
theorem not_models_CC_of_ZF_ONBσ : ¬ ((ZF Lset ∪ {ONBσ}) ⊨ᵇ CC Lset) := by
  intro h
  obtain ⟨N, -, hω, -, hZF, hONB, hnotCC⟩ := cohen_model_M3
  let := setStr N
  have : Nonempty {x // x ∈ N} := ⟨⟨ZFSet.omega, hω⟩⟩
  have : {x // x ∈ N} ⊨ ZF Lset := hZF
  have : {x // x ∈ N} ⊨ (ZF Lset ∪ {ONBσ}) := by
    rw [Theory.model_iff]
    rintro φ (hφ | hφ)
    · exact Theory.realize_sentence_of_mem (ZF Lset) hφ
    · rw [Set.mem_singleton_iff.1 hφ]
      exact hONB
  rw [Sentence.realize_not] at hnotCC
  exact hnotCC (h.realize_sentence {x // x ∈ N})

end OnbCohen.Hilbert
