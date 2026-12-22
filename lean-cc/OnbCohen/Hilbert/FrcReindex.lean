import OnbCohen.Forcing.Forcing

/-!
# Forcing commutes with relabelling variables (Stage 4, Push 26)

`D.Frc` only looks at the values of terms (all `Lset`-terms are variables) and quantifies over
names, so it is invariant under every syntactic relabelling of variables, exactly like Mathlib's
`BoundedFormula.Realize`. This file proves the three forcing twins of Mathlib's lemmas
`realize_castLE_of_eq`, `realize_relabel`, `realize_toFormula`, and from them

* `frc_reindex`: `p ⊩ (reindex φ ρ)[xs] ↔ p ⊩ φ[xs ∘ ρ]` (`reindex` from `Language.lean`),
* `frc_cast`: forcing a formula transported along an equality of arities.

Used for `forces_and` of the Cohen `SymmetricCore` (`Hilbert/CoreInstance.lean`).
-/

open FirstOrder FirstOrder.Language

namespace OnbCohen.Forcing.SymForcingData

variable {𝒢 : Type} [Group 𝒢] (D : SymForcingData 𝒢)

/-- Forcing a formula transported along `n = m`. -/
theorem frc_cast {α : Type*} {n m : ℕ} (h : n = m) (p : ZFSet.{0})
    (φ : Lset.BoundedFormula α n) (v : α → ZFSet.{0}) (xs : Fin m → ZFSet.{0}) :
    D.Frc p (h ▸ φ) v xs ↔ D.Frc p φ v (xs ∘ Fin.cast h) := by
  subst h
  rfl

/-- `castLE` along an equality of arities. -/
theorem frc_castLE_of_eq {α : Type*} {n m : ℕ} (h : n = m) (h' : n ≤ m) (p : ZFSet.{0})
    (φ : Lset.BoundedFormula α n) (v : α → ZFSet.{0}) (xs : Fin m → ZFSet.{0}) :
    D.Frc p (φ.castLE h') v xs ↔ D.Frc p φ v (xs ∘ Fin.cast h) := by
  subst h
  simp only [BoundedFormula.castLE_rfl]
  rfl

/-- **Forcing commutes with `relabel`** (twin of `BoundedFormula.realize_relabel`). -/
theorem frc_relabel {α β : Type*} {m : ℕ} (g : α → β ⊕ Fin m) {n : ℕ}
    (φ : Lset.BoundedFormula α n) (p : ZFSet.{0}) (v : β → ZFSet.{0})
    (xs : Fin (m + n) → ZFSet.{0}) :
    D.Frc p (φ.relabel g) v xs ↔
      D.Frc p φ (Sum.elim v (xs ∘ Fin.castAdd n) ∘ g) (xs ∘ Fin.natAdd m) := by
  induction φ generalizing p with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
    change D.frcEq p ((t₁.relabel _).realize _) ((t₂.relabel _).realize _) ↔
      D.frcEq p (t₁.realize _) (t₂.realize _)
    simp only [Term.realize_relabel, BoundedFormula.sumElim_comp_relabelAux]
  | rel R ts =>
    change D.frcRel p R (fun i ↦ ((ts i).relabel _).realize _) ↔
      D.frcRel p R (fun i ↦ (ts i).realize _)
    simp only [Term.realize_relabel, BoundedFormula.sumElim_comp_relabelAux]
  | imp φ ψ ih₁ ih₂ =>
    rw [BoundedFormula.relabel_imp]
    change (∀ q ∈ D.P, D.le q p → D.Frc q _ v xs → D.Frc q _ v xs) ↔
      (∀ q ∈ D.P, D.le q p → D.Frc q φ _ _ → D.Frc q ψ _ _)
    simp only [ih₁, ih₂]
  | @all k φ ih =>
    rw [BoundedFormula.relabel_all]
    change (∀ σ, D.IsName σ → D.HS σ → D.Frc p _ v (Fin.snoc xs σ)) ↔
      (∀ σ, D.IsName σ → D.HS σ → D.Frc p φ _ (Fin.snoc (xs ∘ Fin.natAdd m) σ))
    refine forall_congr' fun σ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
    rw [ih]
    have h1 : (Fin.snoc (α := fun _ ↦ ZFSet.{0}) xs σ : Fin (m + k + 1) → ZFSet.{0}) ∘
        Fin.castAdd (k + 1) = xs ∘ Fin.castAdd k := by
      funext i
      simp only [Function.comp_apply]
      exact Fin.snoc_castSucc (α := fun _ ↦ ZFSet.{0}) (p := xs) (x := σ) (i := Fin.castAdd k i)
    have h2 : (Fin.snoc (α := fun _ ↦ ZFSet.{0}) xs σ : Fin (m + k + 1) → ZFSet.{0}) ∘
        Fin.natAdd m = Fin.snoc (α := fun _ ↦ ZFSet.{0}) (xs ∘ Fin.natAdd m) σ := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Function.comp_apply, Fin.snoc_last]
        exact Fin.snoc_last (α := fun _ ↦ ZFSet.{0}) (p := xs) (x := σ)
      · simp only [Function.comp_apply, Fin.snoc_castSucc]
        exact Fin.snoc_castSucc (α := fun _ ↦ ZFSet.{0}) (p := xs) (x := σ) (i := Fin.natAdd m j)
    rw [h1, h2]

/-- **Forcing commutes with `toFormula`** (twin of `BoundedFormula.realize_toFormula`). -/
theorem frc_toFormula {α : Type*} {n : ℕ} (φ : Lset.BoundedFormula α n) (p : ZFSet.{0})
    (v : α ⊕ Fin n → ZFSet.{0}) (xs : Fin 0 → ZFSet.{0}) :
    D.Frc p φ.toFormula v xs ↔ D.Frc p φ (v ∘ Sum.inl) (v ∘ Sum.inr) := by
  induction φ generalizing p xs with
  | falsum => exact Iff.rfl
  | equal t₁ t₂ =>
    change D.frcEq p ((t₁.relabel Sum.inl).realize _) ((t₂.relabel Sum.inl).realize _) ↔
      D.frcEq p (t₁.realize _) (t₂.realize _)
    simp only [Term.realize_relabel, Sum.elim_comp_inl, Sum.elim_comp_inl_inr]
  | rel R ts =>
    change D.frcRel p R (fun i ↦ ((ts i).relabel Sum.inl).realize _) ↔
      D.frcRel p R (fun i ↦ (ts i).realize _)
    simp only [Term.realize_relabel, Sum.elim_comp_inl, Sum.elim_comp_inl_inr]
  | imp φ ψ ih₁ ih₂ =>
    change (∀ q ∈ D.P, D.le q p → D.Frc q φ.toFormula v xs → D.Frc q ψ.toFormula v xs) ↔
      (∀ q ∈ D.P, D.le q p → D.Frc q φ _ _ → D.Frc q ψ _ _)
    simp only [ih₁, ih₂]
  | @all k φ ih =>
    change (∀ σ, D.IsName σ → D.HS σ → D.Frc p _ v (Fin.snoc xs σ)) ↔
      (∀ σ, D.IsName σ → D.HS σ → D.Frc p φ _ (Fin.snoc (v ∘ Sum.inr) σ))
    refine forall_congr' fun σ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
    rw [frc_relabel, ih]
    apply iff_of_eq
    congr 1
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [Fin.snoc]
    · simp [Fin.snoc]

/-- **Forcing commutes with `reindex`**: `p ⊩ (reindex φ ρ)[xs] ↔ p ⊩ φ[xs ∘ ρ]`. -/
theorem frc_reindex {m n : ℕ} (φ : Lset.BoundedFormula Empty m) (ρ : Fin m → Fin n)
    (p : ZFSet.{0}) (xs : Fin n → ZFSet.{0}) :
    D.Frc p (reindex φ ρ) default xs ↔ D.Frc p φ default (xs ∘ ρ) := by
  unfold reindex
  rw [frc_relabel (n := 0), frc_toFormula]
  apply iff_of_eq
  congr 1
  funext e; exact e.elim

end OnbCohen.Forcing.SymForcingData
