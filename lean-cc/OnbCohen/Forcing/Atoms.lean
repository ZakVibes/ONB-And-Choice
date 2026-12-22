import OnbCohen.Forcing.Names

/-!
# The forcing relation for atomic formulas

This file defines Kunen's forcing relation for the atomic formulas `σ = τ` and `σ ∈ τ`
(Kunen, *Set Theory* (2011), Definition IV.2.x, the relation written `⊩*` there), for the
symmetric forcing data `D : SymForcingData 𝒢` over `ZFSet.{0}`, and proves its basic properties.

## Main definitions

* `D.DenseBelow S p`: the conditions with property `S` are dense below `p`: every `q ≤ p` in `P`
  has some `r ≤ q` in `P` with `S r`.
* `D.frcEq p σ τ` ("`p ⊩ σ = τ`"), by well-founded recursion on `σ`:
  - for every `(π₁, s₁) ∈ σ`, densely many `q ≤ p` satisfy: if `q ≤ s₁` then there is
    `(π₂, s₂) ∈ τ` with `q ≤ s₂` and `q ⊩ π₁ = π₂`; and
  - for every `(π₂, s₂) ∈ τ`, densely many `q ≤ p` satisfy: if `q ≤ s₂` then there is
    `(π₁, s₁) ∈ σ` with `q ≤ s₁` and `q ⊩ π₁ = π₂`.
* `D.frcMem p σ τ` ("`p ⊩ σ ∈ τ`"): densely many `q ≤ p` have some `(π, s) ∈ τ` with `q ≤ s`
  and `q ⊩ σ = π`.

## Main results

* Monotonicity (`frcEq_mono`, `frcMem_mono`) and dense closure (`frcEq_of_denseBelow`,
  `frcMem_of_denseBelow`).
* `frcEq_comm`, `frcEq_refl`, `frcMem_of_pair_mem`.
* `frcEq_trans` (middle term a name) and the substitution lemmas `frcMem_congr_left`,
  `frcMem_congr_right`, proved directly by induction (no generic filters needed).
* The symmetry lemma for atoms: `frcEq_actName_iff`, `frcMem_actName_iff`
  (`p ⊩ φ(σ, τ) ↔ π p ⊩ φ(π σ, π τ)` for names `σ`, `τ`).

## Design notes

* Both relations are defined on *arbitrary* sets `σ`, `τ`; only the pairs of `σ` and `τ` count.
* The recursion is on the first coordinate `σ` only (along `ZFSet.mem_wf.transGen`), with `p`
  and `τ` as parameters: the recursive call `q ⊩ π₁ = π₂` has `π₁` strictly below `σ`.
  Proofs by induction on `σ` (generalizing `p`, `τ`) suffice for everything here.
* The order `le` is only meaningful on `P`, so the symmetry lemma assumes `IsName σ` and
  `IsName τ` (all conditions occurring in them lie in `P`).
-/

open ZFSet

namespace OnbCohen.Forcing

namespace SymForcingData

variable {𝒢 : Type} [Group 𝒢] (D : SymForcingData 𝒢)

/-! ### Density below a condition -/

/-- `D.DenseBelow S p`: the conditions satisfying `S` are dense below `p`. -/
def DenseBelow (S : ZFSet.{0} → Prop) (p : ZFSet.{0}) : Prop :=
  ∀ q ∈ D.P, D.le q p → ∃ r ∈ D.P, D.le r q ∧ S r

/-- Weakening the property. -/
theorem denseBelow_imp {S T : ZFSet.{0} → Prop} {p : ZFSet.{0}} (h : ∀ r ∈ D.P, S r → T r)
    (hS : D.DenseBelow S p) : D.DenseBelow T p := by
  intro q hq hqp
  obtain ⟨r, hr, hrq, hSr⟩ := hS q hq hqp
  exact ⟨r, hr, hrq, h r hr hSr⟩

/-- Density below `p` passes to stronger conditions `q ≤ p`. -/
theorem denseBelow_mono {S : ZFSet.{0} → Prop} {p q : ZFSet.{0}} (hp : p ∈ D.P) (hq : q ∈ D.P)
    (hqp : D.le q p) (h : D.DenseBelow S p) : D.DenseBelow S q := fun r hr hrq ↦
  h r hr (D.le_trans r hr q hq p hp hrq hqp)

/-- If every condition below `p` satisfies `S`, then `S` is dense below `p`. -/
theorem denseBelow_of_forall {S : ZFSet.{0} → Prop} {p : ZFSet.{0}}
    (h : ∀ q ∈ D.P, D.le q p → S q) : D.DenseBelow S p := fun q hq hqp ↦
  ⟨q, hq, D.le_refl q hq, h q hq hqp⟩

/-- Density is idempotent: if densely many `r ≤ p` have `S` dense below them, then `S` is dense
below `p`. -/
theorem denseBelow_of_denseBelow {S : ZFSet.{0} → Prop} {p : ZFSet.{0}}
    (h : D.DenseBelow (fun r ↦ D.DenseBelow S r) p) : D.DenseBelow S p := by
  intro q hq hqp
  obtain ⟨r, hr, hrq, hSr⟩ := h q hq hqp
  obtain ⟨r', hr', hr'r, hS⟩ := hSr r hr (D.le_refl r hr)
  exact ⟨r', hr', D.le_trans r' hr' r hr q hq hr'r hrq, hS⟩

/-- Transport of density along the action: if `S` is dense below `p ∈ P` and `S r` implies
`T (act π r)` for `r ∈ P`, then `T` is dense below `act π p`. -/
theorem denseBelow_act (π : 𝒢) {S T : ZFSet.{0} → Prop} {p : ZFSet.{0}} (hp : p ∈ D.P)
    (h : ∀ r ∈ D.P, S r → T (D.act π r)) (hS : D.DenseBelow S p) :
    D.DenseBelow T (D.act π p) := by
  intro q hq hqp
  obtain ⟨q', hq', rfl⟩ := D.act_surj π hq
  obtain ⟨r, hr, hrq, hSr⟩ := hS q' hq' ((D.act_le_act π q' hq' p hp).mp hqp)
  exact ⟨D.act π r, D.act_mem π r hr, (D.act_le_act π r hr q' hq').mpr hrq, h r hr hSr⟩

/-- `S` is dense below `p` iff `S ∘ act π⁻¹` is dense below `act π p` (for `p ∈ P`). -/
theorem denseBelow_act_iff (π : 𝒢) {S : ZFSet.{0} → Prop} {p : ZFSet.{0}} (hp : p ∈ D.P) :
    D.DenseBelow S p ↔ D.DenseBelow (fun r ↦ S (D.act π⁻¹ r)) (D.act π p) := by
  constructor
  · exact D.denseBelow_act π hp fun r _ hS ↦ by rwa [act_inv_act]
  · intro h
    have := D.denseBelow_act π⁻¹ (D.act_mem π p hp) (T := S) (fun r _ hS ↦ hS) h
    rwa [act_inv_act] at this

/-! ### `p ⊩ σ = τ` -/

/-- Kunen's forcing relation for equality, `D.frcEq p σ τ` ("`p ⊩ σ = τ`"), by well-founded
recursion on `σ` along `ZFSet.mem_wf.transGen` (`p` and `τ` are parameters):
* for every `(π₁, s₁) ∈ σ`, densely many `q ≤ p` satisfy: `q ≤ s₁` implies that some
  `(π₂, s₂) ∈ τ` has `q ≤ s₂` and `q ⊩ π₁ = π₂`;
* for every `(π₂, s₂) ∈ τ`, densely many `q ≤ p` satisfy: `q ≤ s₂` implies that some
  `(π₁, s₁) ∈ σ` has `q ≤ s₁` and `q ⊩ π₁ = π₂`.
The characterisation is `frcEq_iff`. -/
def frcEq (p σ τ : ZFSet.{0}) : Prop :=
  ZFSet.mem_wf.transGen.fix (C := fun _ ↦ ZFSet.{0} → ZFSet.{0} → Prop)
    (fun σ ih p τ ↦
      (∀ π₁ s₁ (h : ZFSet.pair π₁ s₁ ∈ σ), D.DenseBelow (fun q ↦ D.le q s₁ →
          ∃ π₂ s₂, ZFSet.pair π₂ s₂ ∈ τ ∧ D.le q s₂ ∧ ih π₁ (transGen_of_pair_mem h) q π₂) p) ∧
      (∀ π₂ s₂, ZFSet.pair π₂ s₂ ∈ τ → D.DenseBelow (fun q ↦ D.le q s₂ →
          ∃ π₁ s₁, ∃ h : ZFSet.pair π₁ s₁ ∈ σ, D.le q s₁ ∧
            ih π₁ (transGen_of_pair_mem h) q π₂) p))
    σ p τ

/-- Unfolding `frcEq` (Kunen's recursive clause for `p ⊩ σ = τ`). -/
theorem frcEq_iff (p σ τ : ZFSet.{0}) :
    D.frcEq p σ τ ↔
      (∀ π₁ s₁, ZFSet.pair π₁ s₁ ∈ σ → D.DenseBelow (fun q ↦ D.le q s₁ →
          ∃ π₂ s₂, ZFSet.pair π₂ s₂ ∈ τ ∧ D.le q s₂ ∧ D.frcEq q π₁ π₂) p) ∧
      (∀ π₂ s₂, ZFSet.pair π₂ s₂ ∈ τ → D.DenseBelow (fun q ↦ D.le q s₂ →
          ∃ π₁ s₁, ZFSet.pair π₁ s₁ ∈ σ ∧ D.le q s₁ ∧ D.frcEq q π₁ π₂) p) := by
  unfold frcEq
  rw [WellFounded.fix_eq]
  simp only [exists_prop]

/-- Monotonicity: if `p ⊩ σ = τ` and `q ≤ p` then `q ⊩ σ = τ`. -/
theorem frcEq_mono {p q σ τ : ZFSet.{0}} (hp : p ∈ D.P) (hq : q ∈ D.P) (hqp : D.le q p)
    (h : D.frcEq p σ τ) : D.frcEq q σ τ := by
  rw [frcEq_iff] at h ⊢
  exact ⟨fun a b hab ↦ D.denseBelow_mono hp hq hqp (h.1 a b hab),
    fun a b hab ↦ D.denseBelow_mono hp hq hqp (h.2 a b hab)⟩

/-- Dense closure: if densely many `r ≤ p` force `σ = τ`, then `p ⊩ σ = τ`. -/
theorem frcEq_of_denseBelow {p σ τ : ZFSet.{0}}
    (h : D.DenseBelow (fun r ↦ D.frcEq r σ τ) p) : D.frcEq p σ τ := by
  rw [frcEq_iff]
  exact ⟨fun a b hab ↦ D.denseBelow_of_denseBelow
      (D.denseBelow_imp (fun r _ hr ↦ ((D.frcEq_iff r σ τ).mp hr).1 a b hab) h),
    fun a b hab ↦ D.denseBelow_of_denseBelow
      (D.denseBelow_imp (fun r _ hr ↦ ((D.frcEq_iff r σ τ).mp hr).2 a b hab) h)⟩

/-- Symmetry of forced equality: `p ⊩ σ = τ ↔ p ⊩ τ = σ`. -/
theorem frcEq_comm (p σ τ : ZFSet.{0}) : D.frcEq p σ τ ↔ D.frcEq p τ σ := by
  induction σ using transGen_induction generalizing p τ
  rename_i σ ih
  have key : ∀ c d, ZFSet.pair c d ∈ σ → ∀ r a, D.frcEq r c a ↔ D.frcEq r a c :=
    fun c d hcd r a ↦ ih c (transGen_of_pair_mem hcd) r a
  rw [D.frcEq_iff p σ τ, D.frcEq_iff p τ σ]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun a b hab ↦ D.denseBelow_imp (fun r _ hS hle ↦ by
        obtain ⟨c, d, hcd, hrd, he⟩ := hS hle
        exact ⟨c, d, hcd, hrd, (key c d hcd r a).mp he⟩) (h2 a b hab),
      fun c d hcd ↦ D.denseBelow_imp (fun r _ hS hle ↦ by
        obtain ⟨a, b, hab, hrb, he⟩ := hS hle
        exact ⟨a, b, hab, hrb, (key c d hcd r a).mp he⟩) (h1 c d hcd)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun c d hcd ↦ D.denseBelow_imp (fun r _ hS hle ↦ by
        obtain ⟨a, b, hab, hrb, he⟩ := hS hle
        exact ⟨a, b, hab, hrb, (key c d hcd r a).mpr he⟩) (h2 c d hcd),
      fun a b hab ↦ D.denseBelow_imp (fun r _ hS hle ↦ by
        obtain ⟨c, d, hcd, hrd, he⟩ := hS hle
        exact ⟨c, d, hcd, hrd, (key c d hcd r a).mpr he⟩) (h1 a b hab)⟩

/-- Reflexivity: every condition forces `σ = σ`, for every set `σ`. -/
theorem frcEq_refl {p : ZFSet.{0}} (hp : p ∈ D.P) (σ : ZFSet.{0}) : D.frcEq p σ σ := by
  induction σ using transGen_induction generalizing p
  rename_i σ ih
  rw [frcEq_iff]
  exact ⟨fun a b hab ↦ D.denseBelow_of_forall fun q hq _ hqb ↦
      ⟨a, b, hab, hqb, ih a (transGen_of_pair_mem hab) hq⟩,
    fun a b hab ↦ D.denseBelow_of_forall fun q hq _ hqb ↦
      ⟨a, b, hab, hqb, ih a (transGen_of_pair_mem hab) hq⟩⟩

/-- Transitivity: if `p ⊩ σ = τ` and `p ⊩ τ = ρ` then `p ⊩ σ = ρ`, for a name `τ` (the middle
term; `σ` and `ρ` are arbitrary). Proved directly by induction on `σ`, without generic filters. -/
theorem frcEq_trans {p σ τ ρ : ZFSet.{0}} (hτ : D.IsName τ) (hp : p ∈ D.P)
    (h₁ : D.frcEq p σ τ) (h₂ : D.frcEq p τ ρ) : D.frcEq p σ ρ := by
  induction σ using transGen_induction generalizing p τ ρ
  rename_i σ ih
  rw [frcEq_iff] at h₁ h₂ ⊢
  have hτ' := ((D.isName_iff' τ).mp hτ).2
  refine ⟨fun π₁ s₁ hσ₁ q hq hqp ↦ ?_, fun π₃ s₃ hρ₃ q hq hqp ↦ ?_⟩
  · obtain ⟨r, hr, hrq, hS⟩ := h₁.1 π₁ s₁ hσ₁ q hq hqp
    by_cases hrs₁ : D.le r s₁
    · obtain ⟨π₂, s₂, hτ₂, hrs₂, he₁⟩ := hS hrs₁
      obtain ⟨hs₂, hπ₂⟩ := hτ' π₂ s₂ hτ₂
      have hrp := D.le_trans r hr q hq p hp hrq hqp
      obtain ⟨r', hr', hr'r, hS'⟩ := h₂.1 π₂ s₂ hτ₂ r hr hrp
      refine ⟨r', hr', D.le_trans r' hr' r hr q hq hr'r hrq, fun _ ↦ ?_⟩
      obtain ⟨π₃, s₃, hρ₃, hr's₃, he₂⟩ := hS' (D.le_trans r' hr' r hr s₂ hs₂ hr'r hrs₂)
      exact ⟨π₃, s₃, hρ₃, hr's₃, ih π₁ (transGen_of_pair_mem hσ₁) hπ₂ hr'
        (D.frcEq_mono hr hr' hr'r he₁) he₂⟩
    · exact ⟨r, hr, hrq, fun h ↦ absurd h hrs₁⟩
  · obtain ⟨r, hr, hrq, hS⟩ := h₂.2 π₃ s₃ hρ₃ q hq hqp
    by_cases hrs₃ : D.le r s₃
    · obtain ⟨π₂, s₂, hτ₂, hrs₂, he₂⟩ := hS hrs₃
      obtain ⟨hs₂, hπ₂⟩ := hτ' π₂ s₂ hτ₂
      have hrp := D.le_trans r hr q hq p hp hrq hqp
      obtain ⟨r', hr', hr'r, hS'⟩ := h₁.2 π₂ s₂ hτ₂ r hr hrp
      refine ⟨r', hr', D.le_trans r' hr' r hr q hq hr'r hrq, fun _ ↦ ?_⟩
      obtain ⟨π₁, s₁, hσ₁, hr's₁, he₁⟩ := hS' (D.le_trans r' hr' r hr s₂ hs₂ hr'r hrs₂)
      exact ⟨π₁, s₁, hσ₁, hr's₁, ih π₁ (transGen_of_pair_mem hσ₁) hπ₂ hr' he₁
        (D.frcEq_mono hr hr' hr'r he₂)⟩
    · exact ⟨r, hr, hrq, fun h ↦ absurd h hrs₃⟩

/-- One direction of the symmetry lemma for `=`: `p ⊩ σ = τ` implies `π p ⊩ π σ = π τ`. -/
theorem frcEq_actName_of (π : 𝒢) {p σ τ : ZFSet.{0}} (hσ : D.IsName σ) (hτ : D.IsName τ)
    (hp : p ∈ D.P) (h : D.frcEq p σ τ) :
    D.frcEq (D.act π p) (D.actName π σ) (D.actName π τ) := by
  induction σ using transGen_induction generalizing p τ
  rename_i σ ih
  rw [frcEq_iff] at h ⊢
  obtain ⟨h1, h2⟩ := h
  have hσ' := ((D.isName_iff' σ).mp hσ).2
  have hτ' := ((D.isName_iff' τ).mp hτ).2
  refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_⟩
  · obtain ⟨π₁, s₁, h₁, rfl, rfl⟩ := (D.pair_mem_actName π σ a b).mp hab
    obtain ⟨hs₁, hπ₁⟩ := hσ' π₁ s₁ h₁
    refine D.denseBelow_act π hp (fun r hr hS hle ↦ ?_) (h1 π₁ s₁ h₁)
    obtain ⟨π₂, s₂, h₂, hrs₂, hr12⟩ := hS ((D.act_le_act π r hr s₁ hs₁).mp hle)
    obtain ⟨hs₂, hπ₂⟩ := hτ' π₂ s₂ h₂
    exact ⟨D.actName π π₂, D.act π s₂, (D.pair_mem_actName π τ _ _).mpr ⟨π₂, s₂, h₂, rfl, rfl⟩,
      (D.act_le_act π r hr s₂ hs₂).mpr hrs₂, ih π₁ (transGen_of_pair_mem h₁) hπ₁ hπ₂ hr hr12⟩
  · obtain ⟨π₂, s₂, h₂, rfl, rfl⟩ := (D.pair_mem_actName π τ a b).mp hab
    obtain ⟨hs₂, hπ₂⟩ := hτ' π₂ s₂ h₂
    refine D.denseBelow_act π hp (fun r hr hS hle ↦ ?_) (h2 π₂ s₂ h₂)
    obtain ⟨π₁, s₁, h₁, hrs₁, hr12⟩ := hS ((D.act_le_act π r hr s₂ hs₂).mp hle)
    obtain ⟨hs₁, hπ₁⟩ := hσ' π₁ s₁ h₁
    exact ⟨D.actName π π₁, D.act π s₁, (D.pair_mem_actName π σ _ _).mpr ⟨π₁, s₁, h₁, rfl, rfl⟩,
      (D.act_le_act π r hr s₁ hs₁).mpr hrs₁, ih π₁ (transGen_of_pair_mem h₁) hπ₁ hπ₂ hr hr12⟩

/-- **Symmetry lemma for `=`** (F1 for equality atoms): for names `σ`, `τ` and `p ∈ P`,
`p ⊩ σ = τ ↔ π p ⊩ π σ = π τ`. -/
theorem frcEq_actName_iff (π : 𝒢) {p σ τ : ZFSet.{0}} (hσ : D.IsName σ) (hτ : D.IsName τ)
    (hp : p ∈ D.P) :
    D.frcEq p σ τ ↔ D.frcEq (D.act π p) (D.actName π σ) (D.actName π τ) := by
  refine ⟨D.frcEq_actName_of π hσ hτ hp, fun h ↦ ?_⟩
  have := D.frcEq_actName_of π⁻¹ (D.isName_actName π hσ) (D.isName_actName π hτ)
    (D.act_mem π p hp) h
  rwa [act_inv_act, inv_actName_actName, inv_actName_actName] at this

/-! ### `p ⊩ σ ∈ τ` -/

/-- Kunen's forcing relation for membership, `D.frcMem p σ τ` ("`p ⊩ σ ∈ τ`"): densely many
`q ≤ p` have some `(π, s) ∈ τ` with `q ≤ s` and `q ⊩ σ = π`. -/
def frcMem (p σ τ : ZFSet.{0}) : Prop :=
  D.DenseBelow (fun q ↦ ∃ π s, ZFSet.pair π s ∈ τ ∧ D.le q s ∧ D.frcEq q σ π) p

/-- Monotonicity: if `p ⊩ σ ∈ τ` and `q ≤ p` then `q ⊩ σ ∈ τ`. -/
theorem frcMem_mono {p q σ τ : ZFSet.{0}} (hp : p ∈ D.P) (hq : q ∈ D.P) (hqp : D.le q p)
    (h : D.frcMem p σ τ) : D.frcMem q σ τ :=
  D.denseBelow_mono hp hq hqp h

/-- Dense closure: if densely many `r ≤ p` force `σ ∈ τ`, then `p ⊩ σ ∈ τ`. -/
theorem frcMem_of_denseBelow {p σ τ : ZFSet.{0}}
    (h : D.DenseBelow (fun r ↦ D.frcMem r σ τ) p) : D.frcMem p σ τ :=
  D.denseBelow_of_denseBelow h

/-- If `(π, s) ∈ τ` with `s ∈ P`, every `p ≤ s` forces `π ∈ τ`. -/
theorem frcMem_of_pair_mem {p π s τ : ZFSet.{0}} (hτ : ZFSet.pair π s ∈ τ) (hs : s ∈ D.P)
    (hp : p ∈ D.P) (hps : D.le p s) : D.frcMem p π τ :=
  D.denseBelow_of_forall fun q hq hqp ↦
    ⟨π, s, hτ, D.le_trans q hq p hp s hs hqp hps, D.frcEq_refl hq π⟩

/-- Substitution on the left: if `p ⊩ σ ∈ τ` and `p ⊩ σ = σ'` then `p ⊩ σ' ∈ τ`
(for a name `σ`). -/
theorem frcMem_congr_left {p σ σ' τ : ZFSet.{0}} (hσ : D.IsName σ) (hp : p ∈ D.P)
    (h : D.frcMem p σ τ) (he : D.frcEq p σ σ') : D.frcMem p σ' τ := by
  intro q hq hqp
  obtain ⟨r, hr, hrq, π, s, hτ, hrs, hrπ⟩ := h q hq hqp
  have hrp := D.le_trans r hr q hq p hp hrq hqp
  exact ⟨r, hr, hrq, π, s, hτ, hrs,
    D.frcEq_trans hσ hr ((D.frcEq_comm r σ σ').mp (D.frcEq_mono hp hr hrp he)) hrπ⟩

/-- Substitution on the right: if `p ⊩ σ ∈ τ` and `p ⊩ τ = τ'` then `p ⊩ σ ∈ τ'`
(for a name `τ`). -/
theorem frcMem_congr_right {p σ τ τ' : ZFSet.{0}} (hτ : D.IsName τ) (hp : p ∈ D.P)
    (h : D.frcMem p σ τ) (he : D.frcEq p τ τ') : D.frcMem p σ τ' := by
  intro q hq hqp
  obtain ⟨r, hr, hrq, π, s, hτπ, hrs, hrπ⟩ := h q hq hqp
  obtain ⟨hs, hπ⟩ := ((D.isName_iff' τ).mp hτ).2 π s hτπ
  have hrp := D.le_trans r hr q hq p hp hrq hqp
  obtain ⟨r', hr', hr'r, hS⟩ := ((D.frcEq_iff p τ τ').mp he).1 π s hτπ r hr hrp
  obtain ⟨π', s', hτ', hr's', he'⟩ := hS (D.le_trans r' hr' r hr s hs hr'r hrs)
  exact ⟨r', hr', D.le_trans r' hr' r hr q hq hr'r hrq, π', s', hτ', hr's',
    D.frcEq_trans hπ hr' (D.frcEq_mono hr hr' hr'r hrπ) he'⟩

/-- One direction of the symmetry lemma for `∈`: `p ⊩ σ ∈ τ` implies `π p ⊩ π σ ∈ π τ`. -/
theorem frcMem_actName_of (π : 𝒢) {p σ τ : ZFSet.{0}} (hσ : D.IsName σ) (hτ : D.IsName τ)
    (hp : p ∈ D.P) (h : D.frcMem p σ τ) :
    D.frcMem (D.act π p) (D.actName π σ) (D.actName π τ) :=
  D.denseBelow_act π hp (fun r hr ⟨π', s, hτ', hrs, he⟩ ↦ by
    obtain ⟨hs, hπ'⟩ := ((D.isName_iff' τ).mp hτ).2 π' s hτ'
    exact ⟨D.actName π π', D.act π s, (D.pair_mem_actName π τ _ _).mpr ⟨π', s, hτ', rfl, rfl⟩,
      (D.act_le_act π r hr s hs).mpr hrs, D.frcEq_actName_of π hσ hπ' hr he⟩) h

/-- **Symmetry lemma for `∈`** (F1 for membership atoms): for names `σ`, `τ` and `p ∈ P`,
`p ⊩ σ ∈ τ ↔ π p ⊩ π σ ∈ π τ`. -/
theorem frcMem_actName_iff (π : 𝒢) {p σ τ : ZFSet.{0}} (hσ : D.IsName σ) (hτ : D.IsName τ)
    (hp : p ∈ D.P) :
    D.frcMem p σ τ ↔ D.frcMem (D.act π p) (D.actName π σ) (D.actName π τ) := by
  refine ⟨D.frcMem_actName_of π hσ hτ hp, fun h ↦ ?_⟩
  have := D.frcMem_actName_of π⁻¹ (D.isName_actName π hσ) (D.isName_actName π hτ)
    (D.act_mem π p hp) h
  rwa [act_inv_act, inv_actName_actName, inv_actName_actName] at this

end SymForcingData

end OnbCohen.Forcing
