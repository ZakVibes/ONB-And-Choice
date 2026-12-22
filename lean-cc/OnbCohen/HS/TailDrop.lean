import OnbCohen.HS.Instance
import OnbCohen.Forcing.Forcing

/-!
# L3: the tail drop (Push H1c, checkpoint 2)

Design `hs-design.md` §4, L3 (= Holy–Schilhan Lemma 18). A V-level statement about `hsData.Frc`,
proved as `Cohen/Restrict.lean`'s `frc_restrict`: F1 (`frc_actName_iff`) and the fresh-row mover
`HCond.exists_tailPerm_compatible_of_subset` of `HS/Cond.lean`.

## Main results
* `frc_restrictLT`: if every parameter name is literally fixed by `tailPerm α` (the
  permutations that are trivial below `α`) and `code p ⊩ φ`, then `code (p↾α) ⊩ φ`.
* `frc_restrictLT_of_fix`: the same with supports: each parameter is fixed by `fix e` for a set
  `e` of labels whose stages are all `< α`.
* `frc_iff_of_restrictLT_eq`: for such parameters, `p ⊩ φ ↔ q ⊩ φ` whenever `p↾α = q↾α`.
* `lowLabels α`, `LowFix α σ` ("`σ` has a support below `α`") and its basic facts; this is the
  form of support that Push H1c reflects into a hull.
* `exists_succ_stage`: every stage has a successor stage.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData

/-- **L3, the tail drop.** For names `v`, `xs` literally fixed by every permutation that is
trivial below `α`: if `code p ⊩ φ[v, xs]`, then `code (p↾α) ⊩ φ[v, xs]`. -/
theorem frc_restrictLT {ι : Type*} {n : ℕ} {p : HCond} {α : Stage}
    {φ : Lset.BoundedFormula ι n} {v : ι → ZFSet.{0}} {xs : Fin n → ZFSet.{0}}
    (hv : ∀ a, hsData.IsName (v a)) (hxs : ∀ i, hsData.IsName (xs i))
    (hv_fix : ∀ a, tailPerm α ≤ hsData.sym (v a))
    (hxs_fix : ∀ i, tailPerm α ≤ hsData.sym (xs i))
    (hp : hsData.Frc (code p) φ v xs) :
    hsData.Frc (code (p.restrictLT α)) φ v xs := by
  by_contra hnot
  have hnd : ¬ hsData.DenseBelow (fun r ↦ hsData.Frc r φ v xs) (code (p.restrictLT α)) :=
    fun hd ↦ hnot (hsData.frc_of_denseBelow (code_mem_hsP _) φ v xs hd)
  simp only [SymForcingData.DenseBelow, not_forall, not_exists, not_and] at hnd
  obtain ⟨q, hqP, hqle, hqnot⟩ := hnd
  obtain ⟨c, rfl⟩ := mem_hsP.1 hqP
  have hce : p.restrictLT α ⊆ c := le_code_iff.1 hqle
  have hc_not : hsData.Frc (code c) φ.not v xs := by
    rw [SymForcingData.frc_not]
    exact fun r hr hrc ↦ hqnot r hr hrc
  obtain ⟨π, hπ, hcompat, -⟩ := HCond.exists_tailPerm_compatible_of_subset hce
  have hπ_not : hsData.Frc (code (π • c)) φ.not v xs := by
    have h1 := (hsData.frc_actName_iff π (code_mem_hsP c) φ.not hv hxs).1 hc_not
    have hv_eq : hsData.actName π ∘ v = v :=
      funext fun a ↦ (hsData.mem_sym π _).1 (hv_fix a hπ)
    have hxs_eq : hsData.actName π ∘ xs = xs :=
      funext fun i ↦ (hsData.mem_sym π _).1 (hxs_fix i hπ)
    simpa only [hsData_act, hact_code, hv_eq, hxs_eq] using h1
  let r : HCond := p ∪ (π • c)
  have hr_phi : hsData.Frc (code r) φ v xs :=
    hsData.frc_mono (code_mem_hsP p) (code_mem_hsP r)
      (le_code_iff.2 (HCond.subset_union_left p (π • c))) φ v xs hp
  have hr_not : hsData.Frc (code r) φ.not v xs :=
    hsData.frc_mono (code_mem_hsP (π • c)) (code_mem_hsP r)
      (le_code_iff.2 (HCond.subset_union_right hcompat.symm)) φ.not v xs hπ_not
  exact hsData.not_frc_and_frc_not (code_mem_hsP r) φ v xs ⟨hr_phi, hr_not⟩

/-- **L3 with supports.** If each parameter name is fixed by `fix e` for a set `e` of labels
whose stages are all `< α`, and `code p ⊩ φ`, then `code (p↾α) ⊩ φ`. -/
theorem frc_restrictLT_of_fix {ι : Type*} {n : ℕ} {p : HCond} {α : Stage}
    {φ : Lset.BoundedFormula ι n} {v : ι → ZFSet.{0}} {xs : Fin n → ZFSet.{0}}
    (hv : ∀ a, hsData.IsName (v a)) (hxs : ∀ i, hsData.IsName (xs i))
    (hv_fix : ∀ a, ∃ e : Set Label, (∀ ℓ ∈ e, ℓ.1 < α) ∧ fix e ≤ hsData.sym (v a))
    (hxs_fix : ∀ i, ∃ e : Set Label, (∀ ℓ ∈ e, ℓ.1 < α) ∧ fix e ≤ hsData.sym (xs i))
    (hp : hsData.Frc (code p) φ v xs) :
    hsData.Frc (code (p.restrictLT α)) φ v xs :=
  frc_restrictLT hv hxs
    (fun a ↦ let ⟨_, he, h⟩ := hv_fix a; (tailPerm_le_fix he).trans h)
    (fun i ↦ let ⟨_, he, h⟩ := hxs_fix i; (tailPerm_le_fix he).trans h) hp

/-- **L3 as in the memo**: for parameters with supports below `α`, conditions with the same
part below `α` force the same formulas. -/
theorem frc_iff_of_restrictLT_eq {ι : Type*} {n : ℕ} {p q : HCond} {α : Stage}
    {φ : Lset.BoundedFormula ι n} {v : ι → ZFSet.{0}} {xs : Fin n → ZFSet.{0}}
    (hv : ∀ a, hsData.IsName (v a)) (hxs : ∀ i, hsData.IsName (xs i))
    (hv_fix : ∀ a, tailPerm α ≤ hsData.sym (v a))
    (hxs_fix : ∀ i, tailPerm α ≤ hsData.sym (xs i))
    (hpq : p.restrictLT α = q.restrictLT α) :
    hsData.Frc (code p) φ v xs ↔ hsData.Frc (code q) φ v xs := by
  constructor
  · intro h
    have h' := frc_restrictLT hv hxs hv_fix hxs_fix h
    rw [hpq] at h'
    exact hsData.frc_mono (code_mem_hsP _) (code_mem_hsP q)
      (le_code_iff.2 (HCond.restrictLT_subset q α)) φ v xs h'
  · intro h
    have h' := frc_restrictLT hv hxs hv_fix hxs_fix h
    rw [← hpq] at h'
    exact hsData.frc_mono (code_mem_hsP _) (code_mem_hsP p)
      (le_code_iff.2 (HCond.restrictLT_subset p α)) φ v xs h'

/-! ### Supports below a stage -/

/-- The labels of the stages below `α`. -/
def lowLabels (α : Stage) : Set Label := {ℓ | ℓ.1 < α}

/-- **`σ` has a support below `α`**: `σ` is fixed by every permutation fixing all labels of the
stages below `α`. (Equivalently, by some `fix e` with `e` a set of labels below `α`.) -/
def LowFix (α : Stage) (σ : ZFSet.{0}) : Prop := fix (lowLabels α) ≤ hsData.sym σ

theorem lowFix_of_fix_le {α : Stage} {σ : ZFSet.{0}} {e : Set Label} (he : ∀ ℓ ∈ e, ℓ.1 < α)
    (h : fix e ≤ hsData.sym σ) : LowFix α σ :=
  (fix_anti (e := e) (e' := lowLabels α) he).trans h

theorem LowFix.mono {α β : Stage} {σ : ZFSet.{0}} (h : LowFix α σ) (hαβ : α ≤ β) : LowFix β σ :=
  (fix_anti (e := lowLabels α) (e' := lowLabels β) fun _ hℓ ↦ lt_of_lt_of_le hℓ hαβ).trans h

theorem LowFix.tailPerm_le {α : Stage} {σ : ZFSet.{0}} (h : LowFix α σ) :
    tailPerm α ≤ hsData.sym σ :=
  (tailPerm_le_fix (e := lowLabels α) fun _ hℓ ↦ hℓ).trans h

theorem LowFix.stagePerm_le {α β : Stage} {σ : ZFSet.{0}} (h : LowFix α σ) (hαβ : α ≤ β) :
    stagePerm β ≤ hsData.sym σ :=
  (stagePerm_le_fix (e := lowLabels α) fun _ hℓ ↦ ne_of_lt (lt_of_lt_of_le hℓ hαβ)).trans h

/-- An HS name has a support below some stage (in V). -/
theorem exists_lowFix_of_mem_F {σ : ZFSet.{0}} (h : hsData.sym σ ∈ hsData.F) :
    ∃ α, LowFix α σ := by
  obtain ⟨e, he⟩ := mem_hsData_F.1 h
  have : NoMaxOrder Stage := Cardinal.noMaxOrder (Cardinal.aleph0_le_aleph 0)
  classical
  obtain ⟨α, hα⟩ := Finset.exists_le (e.image Prod.fst)
  obtain ⟨α', hα'⟩ := exists_gt α
  exact ⟨α', lowFix_of_fix_le
    (fun ℓ hℓ ↦ lt_of_le_of_lt (hα _ (Finset.mem_image_of_mem _ hℓ)) hα') he⟩

/-- Every stage has a successor stage. -/
theorem exists_succ_stage (α : Stage) : ∃ γ : Stage, α < γ ∧ ∀ δ, δ < γ → δ ≤ α := by
  have : NoMaxOrder Stage := Cardinal.noMaxOrder (Cardinal.aleph0_le_aleph 0)
  refine ⟨Order.succ α, Order.lt_succ α, fun δ hδ ↦ Order.lt_succ_iff.1 hδ⟩

end OnbCohen.HS
