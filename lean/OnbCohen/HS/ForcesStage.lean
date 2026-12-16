import OnbCohen.HS.StageGroup
import OnbCohen.HS.StageCond
import OnbCohen.HS.Hull2
import OnbCohen.HS.EvFamVal
import OnbCohen.Hilbert.ForcesStmt

/-!
# Forcing Stage 1's statements at a stage of the flat HS model (Push H4b)

The forcing side of the stage-`α` `SymmetricCore` (`HS/StageCore.lean`), design `hs-design.md`
§5: everything below stage `α` is absorbed into the forcing relation,

  `Forces_α(s, φ) :⇔ ∃ p ∈ G with all stages < α, (p ∪ s) ⊩ φ`.

Pattern: `Hilbert/ForcesStmt.lean` (written for `cohenData`).

## Main definitions
* `slotNameH Ḣ`, `stmtNamesH Ḣ φ`: the names filling the slots of `tr φ` (`hsData.chk` for
  parameters).
* `ForcesH S G Ḣ α s φ`.

## Main results
* `forcesH_mono`, `forcesH_and`, `forcesH_smul` (F1), `forcesH_restrict` (F2).
* `exists_forcesH_iff_holds`: the truth lemma for statements whose names are `HSat S α`.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Hilbert

/-! ### Slots of the translation -/

/-- The name filling a slot: `Ḣ` (space), `ž` (V-set parameter `z`), or the name itself. -/
noncomputable def slotNameH {α : Stage} (Hd : ZFSet.{0}) :
    Slot (StName α) (StName α) → ZFSet.{0}
  | .space => Hd
  | .param z => hsData.chk z
  | .vec x => x
  | .set L => L

/-- The names filling the slots of `tr φ`. -/
noncomputable def stmtNamesH {α : Stage} (Hd : ZFSet.{0}) (φ : Stmt (StName α) (StName α)) :
    Fin (trArgs φ).length → ZFSet.{0} :=
  fun i ↦ slotNameH Hd ((trArgs φ).get i)

/-- A property shared by `Ḣ`, the check names of parameters and all names of `φ` holds for every
slot name. -/
theorem stmtNamesH_prop {α : Stage} {R : ZFSet.{0} → Prop} {P Q : StName α → Prop}
    {Hd : ZFSet.{0}} (hHd : R Hd) (hchk : ∀ z ∈ StmtParams, R (hsData.chk z))
    (hP : ∀ x : StName α, P x → R x) (hQ : ∀ x : StName α, Q x → R x)
    {φ : Stmt (StName α) (StName α)} (hφ : φ.AllHS P Q) (i : Fin (trArgs φ).length) :
    R (stmtNamesH Hd φ i) := by
  unfold stmtNamesH
  rcases mem_trArgs (List.get_mem (trArgs φ) i) with h | ⟨z, hz, h⟩ | ⟨t, ht, h⟩ <;> rw [h]
  · exact hHd
  · exact hchk z (trParams_subset_stmtParams φ z hz)
  · have := allHS_trNames hφ t ht
    cases t with
    | inl x => exact hP x this
    | inr L => exact hQ L this

section Forces

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

variable (S G) in
/-- **Forces_α.** `s ⊩_α φ` iff some `p ∈ G` with all stages `< α` has `p ∪ s ⊩ tr φ` in V's
forcing relation of `hsData`, at the slot names `stmtNamesH Ḣ φ`. -/
def ForcesH (Hd : ZFSet.{0}) (α : Stage) (s : Cond (ValAt α))
    (φ : Stmt (StName α) (StName α)) : Prop :=
  ∃ p : HCond, p ∈ condG S G ∧ (∀ β ∈ p.supp, β < α) ∧
    hsData.Frc (code (p ∪ embedStage α s)) (tr φ) default (stmtNamesH Hd φ)

variable {α : Stage} {Hd : ZFSet.{0}}

/-! ### Monotonicity and conjunction -/

omit [Countable S] in
theorem frc_union_embedStage_mono {p p' : HCond} (hp' : ∀ β ∈ p'.supp, β < α) (hpp : p ⊆ p')
    {s s' : Cond (ValAt α)} (hs : s ⊆ s') {n : ℕ} {φ : Lset.BoundedFormula Empty n}
    {xs : Fin n → ZFSet.{0}}
    (h : hsData.Frc (code (p ∪ embedStage α s)) φ default xs) :
    hsData.Frc (code (p' ∪ embedStage α s')) φ default xs :=
  hsData.frc_mono (code_mem_hsP _) (code_mem_hsP _)
    (le_code_iff.2 (union_embedStage_mono hp' hpp hs)) _ _ _ h

theorem forcesH_mono {s s' : Cond (ValAt α)} {φ : Stmt (StName α) (StName α)} (hs : s ⊆ s')
    (h : ForcesH S G Hd α s φ) : ForcesH S G Hd α s' φ := by
  obtain ⟨p, hp, hlt, hf⟩ := h
  exact ⟨p, hp, hlt, frc_union_embedStage_mono hlt (HCond.subset_refl p) hs hf⟩

theorem frc_tr_and (c : ZFSet.{0}) (hc : c ∈ hsP) (φ ψ : Stmt (StName α) (StName α)) :
    hsData.Frc c (tr (.and φ ψ)) default (stmtNamesH Hd (.and φ ψ)) ↔
      hsData.Frc c (tr φ) default (stmtNamesH Hd φ) ∧
        hsData.Frc c (tr ψ) default (stmtNamesH Hd ψ) := by
  change hsData.Frc c (reindex (tr φ) (andLeft φ ψ) ⊓ reindex (tr ψ) (andRight φ ψ))
    default (stmtNamesH Hd (.and φ ψ)) ↔ _
  rw [frc_inf _ hc, frc_reindex, frc_reindex]
  have hL : stmtNamesH Hd (.and φ ψ) ∘ andLeft φ ψ = stmtNamesH Hd φ := by
    funext i
    simp only [Function.comp_apply, stmtNamesH, trArgs_get_andLeft]
  have hR : stmtNamesH Hd (.and φ ψ) ∘ andRight φ ψ = stmtNamesH Hd ψ := by
    funext i
    simp only [Function.comp_apply, stmtNamesH, trArgs_get_andRight]
  rw [hL, hR]

theorem forcesH_and (hω : ZFSet.omega ∈ S) (hG : IsGenericM S G) {s : Cond (ValAt α)}
    {φ ψ : Stmt (StName α) (StName α)} :
    ForcesH S G Hd α s (.and φ ψ) ↔ ForcesH S G Hd α s φ ∧ ForcesH S G Hd α s ψ := by
  constructor
  · rintro ⟨p, hp, hlt, hf⟩
    have := (frc_tr_and _ (code_mem_hsP _) φ ψ).1 hf
    exact ⟨⟨p, hp, hlt, this.1⟩, ⟨p, hp, hlt, this.2⟩⟩
  · rintro ⟨⟨p₁, h1, l1, f1⟩, ⟨p₂, h2, l2, f2⟩⟩
    obtain ⟨r, hr, h1r, h2r⟩ := condG_directed hG h1 h2
    have hlt := HCond.supp_restrictLT_lt r α
    have hs1 : p₁ ⊆ r.restrictLT α := by
      have := HCond.restrictLT_mono h1r α
      rwa [HCond.restrictLT_eq_self l1] at this
    have hs2 : p₂ ⊆ r.restrictLT α := by
      have := HCond.restrictLT_mono h2r α
      rwa [HCond.restrictLT_eq_self l2] at this
    exact ⟨r.restrictLT α, condG_down hω hG hr (r.restrictLT_subset α), hlt,
      (frc_tr_and _ (code_mem_hsP _) φ ψ).2
        ⟨frc_union_embedStage_mono hlt hs1 (Cond.subset_refl s) f1,
          frc_union_embedStage_mono hlt hs2 (Cond.subset_refl s) f2⟩⟩

/-! ### Permutations (F1) -/

omit [Countable S] in
theorem slotNameH_smul {π : Perm ℕ} (hHd : hsData.actName (single α π) Hd = Hd)
    (s : Slot (StName α) (StName α)) :
    slotNameH Hd (Slot.smul π s) = hsData.actName (single α π) (slotNameH Hd s) := by
  cases s with
  | space => exact hHd.symm
  | param z => exact (hsData.actName_check _ z).symm
  | vec x => rfl
  | set L => rfl

omit [Countable S] in
theorem stmtNamesH_smul {π : Perm ℕ} (hHd : hsData.actName (single α π) Hd = Hd)
    (φ : Stmt (StName α) (StName α)) (i : Fin (trArgs φ).length) :
    stmtNamesH Hd (π • φ) (Fin.cast (trArgs_length_smul π φ).symm i) =
      hsData.actName (single α π) (stmtNamesH Hd φ i) := by
  simp only [stmtNamesH, List.get_eq_getElem, Fin.val_cast]
  rw [List.getElem_of_eq (trArgs_smul π φ), List.getElem_map, slotNameH_smul hHd]

omit [Countable S] in
theorem stmtNamesH_congr {ψ φ : Stmt (StName α) (StName α)} (h : ψ = φ)
    (hl : (trArgs φ).length = (trArgs ψ).length) (i : Fin (trArgs φ).length) :
    stmtNamesH Hd ψ (Fin.cast hl i) = stmtNamesH Hd φ i := by
  subst h; rfl

/-- **F1 for statements.** If `single α π` fixes `Ḣ` and the slot names are names, then
`s ⊩_α φ` implies `π s ⊩_α π φ`. -/
theorem forcesH_smul {π : Perm ℕ} (hHd : hsData.actName (single α π) Hd = Hd)
    {s : Cond (ValAt α)} {φ : Stmt (StName α) (StName α)}
    (hnames : ∀ i, hsData.IsName (stmtNamesH Hd φ i)) (h : ForcesH S G Hd α s φ) :
    ForcesH S G Hd α (π • s) (π • φ) := by
  obtain ⟨p, hp, hlt, hf⟩ := h
  refine ⟨p, hp, hlt, ?_⟩
  have h1 := (hsData.frc_actName_iff (single α π) (code_mem_hsP _) (tr φ) (v := default)
    (fun e ↦ e.elim) hnames).1 hf
  rw [hsData_act, hact_code, single_smul_union_embedStage hlt, ← tr_smul_cast π φ,
    frc_cast] at h1
  have hd : hsData.actName (single α π) ∘ (default : Empty → ZFSet.{0}) = default :=
    funext fun e ↦ e.elim
  have hx : (hsData.actName (single α π) ∘ stmtNamesH Hd φ) ∘
      Fin.cast (trArgs_length_smul π φ) = stmtNamesH Hd (π • φ) := by
    funext j
    simp only [Function.comp_apply]
    rw [← stmtNamesH_smul hHd φ]
    rfl
  rwa [hd, hx] at h1

/-! ### Restriction (F2) -/

/-- **F2 for statements.** If every slot name is a name fixed by
`fix (lowLabels α ∪ {α} × E)`, then `s ⊩_α φ` implies `s↾E ⊩_α φ`. -/
theorem forcesH_restrict {E : Finset ℕ} {s : Cond (ValAt α)}
    {φ : Stmt (StName α) (StName α)} (hnames : ∀ i, hsData.IsName (stmtNamesH Hd φ i))
    (hfix : ∀ i, fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E : Set ℕ))) ≤
      hsData.sym (stmtNamesH Hd φ i))
    (h : ForcesH S G Hd α s φ) : ForcesH S G Hd α (s.restrict E) φ := by
  obtain ⟨p, hp, hlt, hf⟩ := h
  refine ⟨p, hp, hlt, ?_⟩
  have := frc_restrictAt (α := α) (E := E) (v := default) (fun e ↦ e.elim) hnames
    (fun e ↦ e.elim) hfix hf
  rwa [restrictAt_union_embedStage hlt] at this

omit [Countable S] in
/-- Each slot name of a statement fixed by `GrH S α ∩ fix E` is fixed by that group. -/
theorem stmtNamesH_fixed {E : Finset ℕ} {φ : Stmt (StName α) (StName α)}
    (hHd : ∀ π ∈ OnbCohen.fix E, hsData.actName (single α π) Hd = Hd)
    (hfix : Fixed (GrH S α) E φ) (i : Fin (trArgs φ).length) :
    ∀ π ∈ OnbCohen.fix E, π ∈ GrH S α →
      hsData.actName (single α π) (stmtNamesH Hd φ i) = stmtNamesH Hd φ i := by
  intro π hπE hπG
  rw [← stmtNamesH_smul (hHd π hπE) φ i]
  exact stmtNamesH_congr (hfix π hπE hπG) _ i

/-! ### Truth -/

/-- The value of a collapsed slot name is the slot's evaluation. -/
theorem val_coll_slotNameH (hCut : ∀ q : ℚ, ratCut q ∈ S) (hG : IsGenericM S G)
    {h : ZFSet.{0}} (hHdv : hval S G Hd = h) (s : Slot (StName α) (StName α))
    (hpar : ∀ z, s = .param z → z ∈ StmtParams) (hs : slotNameH Hd s ∈ S) :
    val (GzOf S G) (coll S ⟨slotNameH Hd s, hs⟩).1 = s.eval h (hval S G) (hval S G) := by
  cases s with
  | space => exact (hval_of_mem hs).symm.trans hHdv
  | param z =>
    have hz := hpar z rfl
    have hzS := stmtParams_subset_hull S hCut z hz
    have := val_coll_chkOf hG ⟨z, hzS⟩
    have h2 : (coll S ⟨z, hzS⟩).1 = z := collapse_stmtParams S hCut z hz
    rw [h2] at this
    exact this
  | vec x => exact (hval_of_mem hs).symm
  | set L => exact (hval_of_mem hs).symm

/-- **Truth lemma for statements at stage `α`** (both directions at once). For a hull `S` with
`HSHull2 S`, `G` generic, `α` in `S`, `IsIPS N h` and `Ḣ` an `HSat S α` name with value `h`: for
`φ` whose names are `HSat S α`, some slice `s` of the stage-`α` generic forces `φ` iff `φ` holds
in `N` (read through the completion). -/
theorem exists_forcesH_iff_holds (hS : HSHull2 S) (hG : IsGenericM S G) (hα : StIn S α)
    {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) (hHd : HSat S α Hd)
    (hHdv : hval S G Hd = h) {φ : Stmt (StName α) (StName α)}
    (hφ : φ.AllHS (HSat S α) (HSat S α)) :
    (∃ s, OnbCohen.InG (aAt hG hα) s ∧ ForcesH S G Hd α s φ) ↔
      φ.Holds (vvalOf hh (hval S G)) (svalOf hh (hval S G)) := by
  have hω := hS.omega_mem
  have hslot : ∀ i, HSat S α (stmtNamesH Hd φ i) :=
    stmtNamesH_prop hHd
      (fun z hz ↦ hSat_chk (stmtParams_subset_hull S hS.ratCut_mem z hz))
      (fun _ h ↦ h) (fun _ h ↦ h) hφ
  let sl : Fin (trArgs φ).length → S := fun i ↦ ⟨stmtNamesH Hd φ i, (hslot i).1⟩
  have htl := truth_lemma hG (tr φ) sl fun i ↦ ⟨(hslot i).2.1, (hslot i).2.2.1⟩
  have hrt := realize_tr isTransitive_modelNOf hh (hval S G) (hval S G) φ
    (fun i ↦ (⟨val (GzOf S G) (coll S (sl i)).1,
      val_coll_mem_modelNOf (hslot i).2.1 (hslot i).2.2.1⟩ : NOf S G)) fun i ↦ by
      refine val_coll_slotNameH hS.ratCut_mem hG hHdv _ (fun z hz ↦ ?_) _
      rcases mem_trArgs (List.get_mem (trArgs φ) i) with h' | ⟨z', hz', h'⟩ | ⟨t, ht, h'⟩
      · rw [hz] at h'; cases h'
      · rw [hz] at h'; cases h'; exact trParams_subset_stmtParams φ z hz'
      · rw [hz] at h'; cases t <;> cases h'
  rw [← hrt]
  refine Iff.trans ?_ htl.symm
  constructor
  · rintro ⟨s, hs, p, hp, hlt, hf⟩
    obtain ⟨hc, hcG⟩ := union_embedStage_mem_condG hω hG hα hp hs
    exact ⟨⟨_, hc⟩, hcG, hf⟩
  · rintro ⟨⟨q, hqS⟩, hqG, hf⟩
    obtain ⟨c, hc⟩ := mem_hsP.1 (Gp_P hG hqG)
    change code c = q at hc
    subst hc
    have hcG : c ∈ condG S G := ⟨hqS, hqG⟩
    have h1 := frc_restrictLT (α := Order.succ α) (v := default) (fun e ↦ e.elim)
      (fun i ↦ (hslot i).2.1) (fun e ↦ e.elim) (fun i ↦ (hslot i).2.2.2.tailPerm_le) hf
    rw [restrictLT_succ] at h1
    exact ⟨sliceAt α c, inG_sliceAt hω hG hα hcG, c.restrictLT α,
      condG_down hω hG hcG (c.restrictLT_subset α), HCond.supp_restrictLT_lt c α, h1⟩

end Forces

end OnbCohen.HS
