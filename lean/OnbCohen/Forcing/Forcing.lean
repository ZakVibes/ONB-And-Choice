import OnbCohen.Forcing.Atoms
import OnbCohen.Forcing.Language

/-!
# The forcing relation for all formulas of set theory

This file extends Kunen's forcing relation from the atoms (`OnbCohen.Forcing.Atoms`) to all
formulas of the language `Lset` of set theory, for symmetric forcing data
`D : SymForcingData 𝒢` over `ZFSet.{0}`, and proves its basic properties.

## Main definitions

* `D.Frc p φ v xs` ("`p ⊩ φ[v, xs]`"), for `φ : Lset.BoundedFormula α n`, free-variable
  assignment `v : α → ZFSet` and bound-variable assignment `xs : Fin n → ZFSet` (the argument
  order of Mathlib's `BoundedFormula.Realize`, with the condition `p` in front). By structural
  recursion on Mathlib's five constructors (Kunen, *Set Theory* (2011), ch. IV, the relation
  `⊩*` defined there for the ground model, in its dense-closed form):
  - `⊥`: never forced;
  - `t₁ = t₂`: `D.frcEq` of the values of the terms;
  - `t₁ ∈ t₂`: `D.frcMem` of the values of the terms;
  - `φ → ψ`: every `q ≤ p` in `P` forcing `φ` forces `ψ`;
  - `∀ x, φ`: `p ⊩ φ[v, snoc xs σ]` for every **hereditarily symmetric name** `σ`.
* `D.FrcF p φ v` for formulas (`n = 0`) and `D.FrcS p φ` for sentences.

## Main results

* `frc_mono` (monotonicity) and `frc_of_denseBelow` (dense closure).
* The derived clauses `frc_not`, `frc_inf`, `frc_sup`, `frc_ex`, `frc_iff`, `frc_top`.
* `not_frc_and_frc_not`, `denseBelow_decide`, `exists_decide`.
* **F1, the symmetry lemma** `frc_actName_iff`: for names in the assignments and `p ∈ P`,
  `p ⊩ φ[v, xs] ↔ π p ⊩ φ[π ∘ v, π ∘ xs]`.

## Design notes

* **Why `∀` ranges over `IsName ∧ HS`.** The symmetric model consists of the values of the
  hereditarily symmetric names, so the quantifier clause quantifies over exactly those names.
  Both properties are preserved by `actName π` (`isName_actName`, `hs_actName`), which is what
  makes the symmetry lemma F1 go through.
* **Why dense-closed.** Implication is defined by "all stronger conditions", and the atoms are
  dense-closed by definition (Atoms.lean). Every `Frc · φ` is then monotone and closed under
  density (`frc_mono`, `frc_of_denseBelow`); disjunction and `∃`, which Mathlib defines from
  `→`, `⊥`, `∀`, come out as "densely many conditions force a disjunct / a witness"
  (`frc_sup`, `frc_ex`), Kunen's clauses. No generic filters are needed here.
* The order `le` is only meaningful on `P`, so most results assume `p ∈ P`.
* Terms of `Lset` are variables only (no function symbols); they are evaluated with Mathlib's
  `Term.realize` in the `Lset`-structure `ZFSet.{0}`.
-/

open ZFSet FirstOrder FirstOrder.Language

namespace OnbCohen.Forcing

/-! ### Terms of `Lset` -/

/-- Every term of `Lset` is a variable (there are no function symbols). -/
theorem lset_term_eq_var {β : Type*} (t : Lset.Term β) : ∃ b, t = .var b := by
  cases t with
  | var b => exact ⟨b, rfl⟩
  | func f _ => exact isEmptyElim f

/-- Evaluating an `Lset`-term commutes with post-composing the assignment. -/
theorem lset_realize_term_comp {β : Type*} (f : ZFSet.{0} → ZFSet.{0}) (w : β → ZFSet.{0})
    (t : Lset.Term β) : t.realize (f ∘ w) = f (t.realize w) := by
  obtain ⟨b, rfl⟩ := lset_term_eq_var t
  rfl

/-- The value of an `Lset`-term has every property shared by all values of the assignment. -/
theorem lset_realize_term_prop {β : Type*} {S : ZFSet.{0} → Prop} {w : β → ZFSet.{0}}
    (hw : ∀ b, S (w b)) (t : Lset.Term β) : S (t.realize w) := by
  obtain ⟨b, rfl⟩ := lset_term_eq_var t
  exact hw b

namespace SymForcingData

variable {𝒢 : Type} [Group 𝒢] (D : SymForcingData 𝒢)

/-! ### The definition -/

/-- Forcing for a relation symbol of `Lset` applied to values `x`: the only symbol is `∈`, and
`p` forces `x 0 ∈ x 1` in the sense of `frcMem`. -/
def frcRel (p : ZFSet.{0}) : {l : ℕ} → Lset.Relations l → (Fin l → ZFSet.{0}) → Prop
  | _, .mem, x => D.frcMem p (x 0) (x 1)

/-- Kunen's forcing relation for formulas of set theory, `D.Frc p φ v xs` ("`p ⊩ φ[v, xs]`"),
with free variables assigned by `v` and bound variables (de Bruijn levels) by `xs`:
* `⊥` is never forced;
* `p ⊩ t₁ = t₂` is `D.frcEq` of the values, `p ⊩ t₁ ∈ t₂` is `D.frcMem` of the values;
* `p ⊩ φ → ψ` iff every `q ≤ p` in `P` with `q ⊩ φ` has `q ⊩ ψ`;
* `p ⊩ ∀ x, φ` iff `p ⊩ φ[v, snoc xs σ]` for every hereditarily symmetric name `σ`. -/
def Frc {α : Type*} : {n : ℕ} → ZFSet.{0} → Lset.BoundedFormula α n → (α → ZFSet.{0}) →
    (Fin n → ZFSet.{0}) → Prop
  | _, _, .falsum, _, _ => False
  | _, p, .equal t₁ t₂, v, xs =>
      D.frcEq p (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs))
  | _, p, .rel R ts, v, xs => D.frcRel p R fun i ↦ (ts i).realize (Sum.elim v xs)
  | _, p, .imp φ ψ, v, xs => ∀ q ∈ D.P, D.le q p → Frc q φ v xs → Frc q ψ v xs
  | _, p, .all φ, v, xs => ∀ σ, D.IsName σ → D.HS σ → Frc p φ v (Fin.snoc xs σ)

/-- Forcing for a formula (no bound variables): `p ⊩ φ[v]`. -/
abbrev FrcF {α : Type*} (p : ZFSet.{0}) (φ : Lset.Formula α) (v : α → ZFSet.{0}) : Prop :=
  D.Frc p φ v default

/-- Forcing for a sentence: `p ⊩ φ`. -/
abbrev FrcS (p : ZFSet.{0}) (φ : Lset.Sentence) : Prop :=
  D.Frc p φ default default

variable {α : Type*} {n : ℕ}

/-! ### Unfolding lemmas -/

@[simp]
theorem frc_falsum (p : ZFSet.{0}) (v : α → ZFSet.{0}) (xs : Fin n → ZFSet.{0}) :
    ¬ D.Frc p (.falsum : Lset.BoundedFormula α n) v xs := id

@[simp]
theorem frc_bot (p : ZFSet.{0}) (v : α → ZFSet.{0}) (xs : Fin n → ZFSet.{0}) :
    ¬ D.Frc p (⊥ : Lset.BoundedFormula α n) v xs := id

@[simp]
theorem frc_equal (p : ZFSet.{0}) (t₁ t₂ : Lset.Term (α ⊕ Fin n)) (v : α → ZFSet.{0})
    (xs : Fin n → ZFSet.{0}) :
    D.Frc p (.equal t₁ t₂) v xs ↔
      D.frcEq p (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := Iff.rfl

@[simp]
theorem frc_rel (p : ZFSet.{0}) (ts : Fin 2 → Lset.Term (α ⊕ Fin n)) (v : α → ZFSet.{0})
    (xs : Fin n → ZFSet.{0}) :
    D.Frc p (.rel SetRel.mem ts) v xs ↔
      D.frcMem p ((ts 0).realize (Sum.elim v xs)) ((ts 1).realize (Sum.elim v xs)) := Iff.rfl

/-- `Term.mem` of `Language.lean`. -/
@[simp]
theorem frc_termMem (p : ZFSet.{0}) (t₁ t₂ : Lset.Term (α ⊕ Fin n)) (v : α → ZFSet.{0})
    (xs : Fin n → ZFSet.{0}) :
    D.Frc p (Term.mem t₁ t₂) v xs ↔
      D.frcMem p (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := Iff.rfl

@[simp]
theorem frc_imp (p : ZFSet.{0}) (φ ψ : Lset.BoundedFormula α n) (v : α → ZFSet.{0})
    (xs : Fin n → ZFSet.{0}) :
    D.Frc p (φ.imp ψ) v xs ↔ ∀ q ∈ D.P, D.le q p → D.Frc q φ v xs → D.Frc q ψ v xs := Iff.rfl

@[simp]
theorem frc_all (p : ZFSet.{0}) (φ : Lset.BoundedFormula α (n + 1)) (v : α → ZFSet.{0})
    (xs : Fin n → ZFSet.{0}) :
    D.Frc p φ.all v xs ↔ ∀ σ, D.IsName σ → D.HS σ → D.Frc p φ v (Fin.snoc xs σ) := Iff.rfl

/-- `p ⊩ ¬φ` iff no `q ≤ p` in `P` forces `φ`. -/
theorem frc_not (p : ZFSet.{0}) (φ : Lset.BoundedFormula α n) (v : α → ZFSet.{0})
    (xs : Fin n → ZFSet.{0}) :
    D.Frc p φ.not v xs ↔ ∀ q ∈ D.P, D.le q p → ¬ D.Frc q φ v xs := Iff.rfl

/-- `Named.memF` of `Language.lean`: `p ⊩ x ∈ y` for named variables. -/
@[simp]
theorem frcF_memF (p : ZFSet.{0}) (x y : String) (v : String → ZFSet.{0}) :
    D.FrcF p (Named.memF x y) v ↔ D.frcMem p (v x) (v y) := Iff.rfl

/-- `Named.eqF` of `Language.lean`: `p ⊩ x = y` for named variables. -/
@[simp]
theorem frcF_eqF (p : ZFSet.{0}) (x y : String) (v : String → ZFSet.{0}) :
    D.FrcF p (Named.eqF x y) v ↔ D.frcEq p (v x) (v y) := Iff.rfl

/-! ### Monotonicity and dense closure -/

/-- **Monotonicity**: if `p ⊩ φ` and `q ≤ p` (both in `P`) then `q ⊩ φ`. -/
theorem frc_mono {p q : ZFSet.{0}} (hp : p ∈ D.P) (hq : q ∈ D.P) (hqp : D.le q p)
    (φ : Lset.BoundedFormula α n) (v : α → ZFSet.{0}) (xs : Fin n → ZFSet.{0})
    (h : D.Frc p φ v xs) : D.Frc q φ v xs := by
  induction φ generalizing p q with
  | falsum => exact h
  | equal t₁ t₂ => exact D.frcEq_mono hp hq hqp h
  | rel R ts =>
    cases R
    exact D.frcMem_mono hp hq hqp h
  | imp φ ψ _ _ =>
    exact fun r hr hrq hφ ↦ h r hr (D.le_trans r hr q hq p hp hrq hqp) hφ
  | all φ ih => exact fun σ hσ hσ' ↦ ih hp hq hqp _ (h σ hσ hσ')

/-- **Dense closure**: if densely many `r ≤ p` force `φ`, then `p ⊩ φ` (for `p ∈ P`). -/
theorem frc_of_denseBelow {p : ZFSet.{0}} (hp : p ∈ D.P) (φ : Lset.BoundedFormula α n)
    (v : α → ZFSet.{0}) (xs : Fin n → ZFSet.{0})
    (h : D.DenseBelow (fun r ↦ D.Frc r φ v xs) p) : D.Frc p φ v xs := by
  induction φ generalizing p with
  | falsum =>
    obtain ⟨r, _, _, hr⟩ := h p hp (D.le_refl p hp)
    exact hr
  | equal t₁ t₂ => exact D.frcEq_of_denseBelow h
  | rel R ts =>
    cases R
    exact D.frcMem_of_denseBelow h
  | imp φ ψ _ ihψ =>
    intro q hq hqp hφ
    refine ihψ hq _ fun q' hq' hq'q ↦ ?_
    obtain ⟨r, hr, hrq', hrf⟩ := h q' hq' (D.le_trans q' hq' q hq p hp hq'q hqp)
    have hrq := D.le_trans r hr q' hq' q hq hrq' hq'q
    exact ⟨r, hr, hrq', hrf r hr (D.le_refl r hr) (D.frc_mono hq hr hrq φ v xs hφ)⟩
  | all φ ih =>
    exact fun σ hσ hσ' ↦ ih hp _ (D.denseBelow_imp (fun r _ hr ↦ hr σ hσ hσ') h)

/-! ### Derived connectives -/

/-- `⊤` is forced by every condition. -/
@[simp]
theorem frc_top (p : ZFSet.{0}) (v : α → ZFSet.{0}) (xs : Fin n → ZFSet.{0}) :
    D.Frc p (⊤ : Lset.BoundedFormula α n) v xs := fun _ _ _ h ↦ h

/-- `p ⊩ φ ⊓ ψ` iff `p ⊩ φ` and `p ⊩ ψ` (for `p ∈ P`). -/
theorem frc_inf {p : ZFSet.{0}} (hp : p ∈ D.P) (φ ψ : Lset.BoundedFormula α n)
    (v : α → ZFSet.{0}) (xs : Fin n → ZFSet.{0}) :
    D.Frc p (φ ⊓ ψ) v xs ↔ D.Frc p φ v xs ∧ D.Frc p ψ v xs := by
  change D.Frc p (φ.imp ψ.not).not v xs ↔ _
  rw [frc_not]
  constructor
  · intro h
    refine ⟨D.frc_of_denseBelow hp φ v xs fun q hq hqp ↦ ?_,
      D.frc_of_denseBelow hp ψ v xs fun q hq hqp ↦ ?_⟩
    · have := h q hq hqp
      simp only [frc_imp, frc_not, not_forall, not_not, exists_prop] at this
      obtain ⟨r, hr, hrq, hrφ, -⟩ := this
      exact ⟨r, hr, hrq, hrφ⟩
    · have := h q hq hqp
      simp only [frc_imp, frc_not, not_forall, not_not, exists_prop] at this
      obtain ⟨r, hr, hrq, -, s, hs, hsr, hsψ⟩ := this
      exact ⟨s, hs, D.le_trans s hs r hr q hq hsr hrq, hsψ⟩
  · rintro ⟨hφ, hψ⟩ q hq hqp h
    exact h q hq (D.le_refl q hq) (D.frc_mono hp hq hqp φ v xs hφ) q hq (D.le_refl q hq)
      (D.frc_mono hp hq hqp ψ v xs hψ)

/-- `p ⊩ φ ⊔ ψ` iff densely many conditions below `p` force `φ` or force `ψ` (for `p ∈ P`). -/
theorem frc_sup {p : ZFSet.{0}} (hp : p ∈ D.P) (φ ψ : Lset.BoundedFormula α n)
    (v : α → ZFSet.{0}) (xs : Fin n → ZFSet.{0}) :
    D.Frc p (φ ⊔ ψ) v xs ↔ D.DenseBelow (fun q ↦ D.Frc q φ v xs ∨ D.Frc q ψ v xs) p := by
  change D.Frc p (φ.not.imp ψ) v xs ↔ _
  rw [frc_imp]
  constructor
  · intro h q hq hqp
    by_cases hn : D.Frc q φ.not v xs
    · exact ⟨q, hq, D.le_refl q hq, Or.inr (h q hq hqp hn)⟩
    · simp only [frc_not, not_forall, not_not, exists_prop] at hn
      obtain ⟨r, hr, hrq, hrφ⟩ := hn
      exact ⟨r, hr, hrq, Or.inl hrφ⟩
  · intro h q hq hqp hn
    refine D.frc_of_denseBelow hq ψ v xs fun q' hq' hq'q ↦ ?_
    obtain ⟨r, hr, hrq', hr'⟩ := h q' hq' (D.le_trans q' hq' q hq p hp hq'q hqp)
    have hrq := D.le_trans r hr q' hq' q hq hrq' hq'q
    exact ⟨r, hr, hrq', hr'.resolve_left (hn r hr hrq)⟩

/-- `p ⊩ ∃ x, φ` iff densely many conditions below `p` force `φ[v, snoc xs σ]` for some
hereditarily symmetric name `σ`. -/
theorem frc_ex (p : ZFSet.{0}) (φ : Lset.BoundedFormula α (n + 1))
    (v : α → ZFSet.{0}) (xs : Fin n → ZFSet.{0}) :
    D.Frc p φ.ex v xs ↔
      D.DenseBelow (fun q ↦ ∃ σ, D.IsName σ ∧ D.HS σ ∧ D.Frc q φ v (Fin.snoc xs σ)) p := by
  change D.Frc p φ.not.all.not v xs ↔ _
  rw [frc_not]
  constructor
  · intro h q hq hqp
    have := h q hq hqp
    simp only [frc_all, frc_not, not_forall, not_not, exists_prop] at this
    obtain ⟨σ, hσ, hσ', r, hr, hrq, hrφ⟩ := this
    exact ⟨r, hr, hrq, σ, hσ, hσ', hrφ⟩
  · intro h q hq hqp hall
    obtain ⟨r, hr, hrq, σ, hσ, hσ', hrφ⟩ := h q hq hqp
    exact hall σ hσ hσ' r hr hrq hrφ

/-- `p ⊩ φ ↔ ψ` iff `p` forces both implications (for `p ∈ P`). -/
theorem frc_iff {p : ZFSet.{0}} (hp : p ∈ D.P) (φ ψ : Lset.BoundedFormula α n)
    (v : α → ZFSet.{0}) (xs : Fin n → ZFSet.{0}) :
    D.Frc p (φ.iff ψ) v xs ↔ D.Frc p (φ.imp ψ) v xs ∧ D.Frc p (ψ.imp φ) v xs :=
  D.frc_inf hp _ _ v xs

/-! ### Consistency and deciding a formula -/

/-- No condition forces both `φ` and `¬φ`. -/
theorem not_frc_and_frc_not {p : ZFSet.{0}} (hp : p ∈ D.P) (φ : Lset.BoundedFormula α n)
    (v : α → ZFSet.{0}) (xs : Fin n → ZFSet.{0}) :
    ¬ (D.Frc p φ v xs ∧ D.Frc p φ.not v xs) := fun ⟨h, hn⟩ ↦
  hn p hp (D.le_refl p hp) h

/-- Densely many conditions below `p` decide `φ`. -/
theorem denseBelow_decide (p : ZFSet.{0}) (φ : Lset.BoundedFormula α n) (v : α → ZFSet.{0})
    (xs : Fin n → ZFSet.{0}) :
    D.DenseBelow (fun q ↦ D.Frc q φ v xs ∨ D.Frc q φ.not v xs) p := by
  intro q hq _
  by_cases hn : D.Frc q φ.not v xs
  · exact ⟨q, hq, D.le_refl q hq, Or.inr hn⟩
  · simp only [frc_not, not_forall, not_not, exists_prop] at hn
    obtain ⟨r, hr, hrq, hrφ⟩ := hn
    exact ⟨r, hr, hrq, Or.inl hrφ⟩

/-- Every `p ∈ P` has an extension `q ≤ p` in `P` deciding `φ`. -/
theorem exists_decide {p : ZFSet.{0}} (hp : p ∈ D.P) (φ : Lset.BoundedFormula α n)
    (v : α → ZFSet.{0}) (xs : Fin n → ZFSet.{0}) :
    ∃ q ∈ D.P, D.le q p ∧ (D.Frc q φ v xs ∨ D.Frc q φ.not v xs) :=
  D.denseBelow_decide p φ v xs p hp (D.le_refl p hp)

/-! ### F1: the symmetry lemma -/

/-- `Fin.snoc` of names is a tuple of names. -/
theorem isName_snoc {xs : Fin n → ZFSet.{0}} (hxs : ∀ i, D.IsName (xs i)) {σ : ZFSet.{0}}
    (hσ : D.IsName σ) (i : Fin (n + 1)) :
    D.IsName (Fin.snoc (α := fun _ ↦ ZFSet.{0}) xs σ i) := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) i
  · simpa using hσ
  · simpa using hxs j

/-- The forward direction of F1 for a fixed formula, for all `π`, `p`, `v`, `xs`. -/
private def F1Fwd (φ : Lset.BoundedFormula α n) : Prop :=
  ∀ (π : 𝒢) (p : ZFSet.{0}) (v : α → ZFSet.{0}) (xs : Fin n → ZFSet.{0}),
    (∀ a, D.IsName (v a)) → (∀ i, D.IsName (xs i)) → p ∈ D.P → D.Frc p φ v xs →
      D.Frc (D.act π p) φ (D.actName π ∘ v) (D.actName π ∘ xs)

private theorem inv_comp_comp {β : Type*} (π : 𝒢) (w : β → ZFSet.{0}) :
    D.actName π⁻¹ ∘ (D.actName π ∘ w) = w := by
  funext b
  exact D.inv_actName_actName π (w b)

/-- The forward direction for all `π` gives the equivalence. -/
private theorem F1Fwd.iff {φ : Lset.BoundedFormula α n} (h : D.F1Fwd φ) (π : 𝒢)
    {p : ZFSet.{0}} {v : α → ZFSet.{0}} {xs : Fin n → ZFSet.{0}} (hv : ∀ a, D.IsName (v a))
    (hxs : ∀ i, D.IsName (xs i)) (hp : p ∈ D.P) :
    D.Frc p φ v xs ↔ D.Frc (D.act π p) φ (D.actName π ∘ v) (D.actName π ∘ xs) := by
  refine ⟨h π p v xs hv hxs hp, fun h' ↦ ?_⟩
  have := h π⁻¹ _ (D.actName π ∘ v) (D.actName π ∘ xs) (fun a ↦ D.isName_actName π (hv a))
    (fun i ↦ D.isName_actName π (hxs i))
    (D.act_mem π p hp) h'
  rwa [act_inv_act, inv_comp_comp, inv_comp_comp] at this

private theorem f1Fwd (φ : Lset.BoundedFormula α n) : D.F1Fwd φ := by
  induction φ with
  | falsum => exact fun _ _ _ _ _ _ _ h ↦ h
  | equal t₁ t₂ =>
    intro π p v xs hv hxs hp h
    have hw : ∀ b, D.IsName (Sum.elim v xs b) := fun b ↦ by cases b <;> simp [hv, hxs]
    change D.frcEq _ (t₁.realize _) (t₂.realize _)
    rw [← Sum.comp_elim, lset_realize_term_comp, lset_realize_term_comp]
    exact (D.frcEq_actName_iff π (lset_realize_term_prop hw t₁) (lset_realize_term_prop hw t₂)
      hp).mp h
  | rel R ts =>
    cases R
    intro π p v xs hv hxs hp h
    have hw : ∀ b, D.IsName (Sum.elim v xs b) := fun b ↦ by cases b <;> simp [hv, hxs]
    change D.frcMem _ ((ts 0).realize _) ((ts 1).realize _)
    rw [← Sum.comp_elim, lset_realize_term_comp, lset_realize_term_comp]
    exact (D.frcMem_actName_iff π (lset_realize_term_prop hw _) (lset_realize_term_prop hw _)
      hp).mp h
  | imp φ ψ ihφ ihψ =>
    intro π p v xs hv hxs hp h q hq hqp hφ
    obtain ⟨q', hq', rfl⟩ := D.act_surj π hq
    have hq'p := (D.act_le_act π q' hq' p hp).mp hqp
    exact ihψ π q' v xs hv hxs hq'
      (h q' hq' hq'p ((F1Fwd.iff D ihφ π hv hxs hq').mpr hφ))
  | all φ ih =>
    intro π p v xs hv hxs hp h σ hσ hσ'
    have hσi := D.isName_actName π⁻¹ hσ
    have := ih π p v _ hv (D.isName_snoc hxs hσi) hp
      (h _ hσi (D.hs_actName π⁻¹ hσ'))
    rwa [Fin.comp_snoc, actName_inv_actName] at this

/-- **F1, the symmetry lemma.** For `π : 𝒢`, `p ∈ P` and assignments whose values are names,
`p ⊩ φ[v, xs] ↔ π p ⊩ φ[π ∘ v, π ∘ xs]`. -/
theorem frc_actName_iff (π : 𝒢) {p : ZFSet.{0}} (hp : p ∈ D.P) (φ : Lset.BoundedFormula α n)
    {v : α → ZFSet.{0}} {xs : Fin n → ZFSet.{0}} (hv : ∀ a, D.IsName (v a))
    (hxs : ∀ i, D.IsName (xs i)) :
    D.Frc p φ v xs ↔ D.Frc (D.act π p) φ (D.actName π ∘ v) (D.actName π ∘ xs) :=
  F1Fwd.iff D (D.f1Fwd φ) π hv hxs hp

end SymForcingData

end OnbCohen.Forcing
