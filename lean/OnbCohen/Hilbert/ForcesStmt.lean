import OnbCohen.Hilbert.FmlParams
import OnbCohen.Hilbert.FrcReindex
import OnbCohen.Cohen.Orbit
import OnbCohen.Cohen.Restrict
import OnbCohen.Forcing.ModelZF1

/-!
# Forcing Stage 1's statements in Cohen's model (Stage 4, Push 26)

The forcing side of the Cohen `SymmetricCore` (`CoreInstance.lean`), design `stage4-design.md` §4
(rows `Forces`, `forces_mono`, `forces_and`, `truth`, `exists_forces`, `forces_smul`,
`forces_restrict`) and §7 (O12 A4, A5).

## Main definitions
* `CohenAct`: the scoped instance `MulAction (Perm ℕ) ZFSet` given by `cohenData.actName`.
* `CohenHull4 S`: `CohenHull3 S` + every rational cut `ratCut q` (so Push 24's `StmtParams`
  are in `S` and fixed by the collapse) + Push 25's five `FmlParams`; `cohenHull4`,
  `cohenHull4_spec`.
* `slotName Ḣ`, `stmtNames Ḣ φ`: the names filling the slots of `tr φ`: `Ḣ` for the space, the
  check name `ž` for a V-set parameter `z`, the name itself for a name slot.
* `ForcesC Ḣ p φ := cohenData.Frc (code p) (tr φ) default (stmtNames Ḣ φ)`.
* `valOf S G σ`: the value `(coll σ)^G` for `σ ∈ S` (`∅` off `S`, never used there).

## Main results
* `forcesC_mono`, `forcesC_and` (via `frc_reindex`), `forcesC_smul` (F1), `forcesC_restrict` (F2).
* `exists_forcesC_iff_holds`: for statements whose names are HS names in `S`,
  `(∃ p, InG (aOf S G) p ∧ ForcesC Ḣ p φ) ↔ φ.Holds (vvalOf hh (valOf S G)) (svalOf hh (valOf S G))`
  (truth lemma + Push 24's decoding lemma `realize_tr` + genericity A5).
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen

/-! ### The action of `Perm ℕ` on names -/

namespace CohenAct

/-- `Perm ℕ` acts on all sets by `cohenData.actName` (scoped: `open OnbCohen.Hilbert.CohenAct`). -/
noncomputable scoped instance instMulAction : MulAction (Perm ℕ) ZFSet.{0} :=
  cohenData.toMulAction

theorem smul_eq (π : Perm ℕ) (x : ZFSet.{0}) : π • x = cohenData.actName π x := rfl

end CohenAct

open CohenAct

/-! ### The hull predicate `CohenHull4` -/

/-- What a hull needs for Stage 4 (Pushes 26–27): `CohenHull3 S`, every rational cut
`ratCut q` (Push 24's parameters) and the five `FmlParams` (Push 25's parameters). -/
structure CohenHull4 (S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}) : Prop
    extends CohenHull3 S where
  ratCut_mem : ∀ q : ℚ, ratCut q ∈ S
  fmlParams_mem : ∀ z ∈ FmlParams, z ∈ S

/-- The countable seed for `cohenHull4`. -/
noncomputable def cohenSeed4 : Set ZFSet.{0} :=
  cohenSeed3 ∪ (Set.range ratCut ∪ FmlParams)

theorem countable_cohenSeed4 : cohenSeed4.Countable :=
  countable_cohenSeed3.union ((Set.countable_range _).union countable_fmlParams)

/-- A concrete countable elementary hull satisfying `CohenHull4`. -/
noncomputable def cohenHull4 : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0} :=
  cohenData.hull cohenSeed4 countable_cohenSeed4

instance : Countable cohenHull4 := inferInstanceAs (Countable (cohenData.hull _ _))

theorem cohenHull4_spec : CohenHull4 cohenHull4 := by
  have h4 := cohenData.subset_hull cohenSeed4 countable_cohenSeed4
  have h : ∀ x ∈ cohenSeed3, x ∈ cohenHull4 := fun x hx ↦ h4 (Or.inl hx)
  have h2 : ∀ x ∈ cohenSeed2, x ∈ cohenHull4 := fun x hx ↦ h x (Or.inl hx)
  have h0 : ∀ x ∈ cohenSeed, x ∈ cohenHull4 := fun x hx ↦ h2 x (Or.inl hx)
  refine ⟨⟨⟨⟨h0 _ (by simp [cohenSeed]), fun n ↦ h0 _ (by simp [cohenSeed]),
      h0 _ (by simp [cohenSeed]), fun n n' ↦ h0 _ ?_⟩,
    fun n j ↦ h2 _ (Or.inr (Or.inl (Or.inl ⟨⟨n, j⟩, rfl⟩))),
    fun n ↦ h2 _ (Or.inr (Or.inl (Or.inr ⟨n, rfl⟩))),
    h2 _ (Or.inr (Or.inr rfl))⟩,
    fun i j ↦ h _ (Or.inr (Or.inl ⟨(i, j), rfl⟩)),
    fun n m ↦ h _ (Or.inr (Or.inr ⟨(n, m), rfl⟩))⟩,
    fun q ↦ h4 (Or.inr (Or.inl ⟨q, rfl⟩)), fun z hz ↦ h4 (Or.inr (Or.inr hz))⟩
  simp only [cohenSeed, Set.mem_insert_iff, Set.mem_union, Set.mem_range]
  exact Or.inr (Or.inr (Or.inr ⟨(n, n'), rfl⟩))

/-! ### Slots of the translation -/

/-- The name filling a slot: `Ḣ` (space), `ž` (V-set parameter `z`), or the name itself. -/
noncomputable def slotName (Hd : ZFSet.{0}) : Slot ZFSet.{0} ZFSet.{0} → ZFSet.{0}
  | .space => Hd
  | .param z => cohenData.chk z
  | .vec x => x
  | .set L => L

/-- The names filling the slots of `tr φ`. -/
noncomputable def stmtNames (Hd : ZFSet.{0}) (φ : Stmt ZFSet.{0} ZFSet.{0}) :
    Fin (trArgs φ).length → ZFSet.{0} :=
  fun i ↦ slotName Hd ((trArgs φ).get i)

/-- **The forcing relation for statements**: `p ⊩ φ` is V's forcing relation of `cohenData` for
the set-theoretic translation `tr φ` (Push 24), at the slot names `stmtNames Ḣ φ`. -/
def ForcesC (Hd : ZFSet.{0}) (p : Cond Bool) (φ : Stmt ZFSet.{0} ZFSet.{0}) : Prop :=
  cohenData.Frc (code p) (tr φ) default (stmtNames Hd φ)

theorem mem_trArgs {VN SN : Type*} {φ : Stmt VN SN} {s : Slot VN SN} (hs : s ∈ trArgs φ) :
    s = .space ∨ (∃ z ∈ trParams φ, s = .param z) ∨
      ∃ t ∈ trNames φ, s = Sum.elim Slot.vec Slot.set t := by
  simp only [trArgs, List.mem_cons, List.mem_append, List.mem_map] at hs
  rcases hs with rfl | ⟨z, hz, rfl⟩ | ⟨t, ht, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨z, hz, rfl⟩)
  · exact Or.inr (Or.inr ⟨t, ht, rfl⟩)

theorem allHS_trNames {VN SN : Type*} {P : VN → Prop} {Q : SN → Prop} :
    ∀ {φ : Stmt VN SN}, φ.AllHS P Q → ∀ t ∈ trNames φ, Sum.elim P Q t
  | .inH x, h, t, ht => by
    simp only [trNames, List.mem_singleton] at ht; subst ht; exact h
  | .orth x L, h, t, ht => by
    simp only [trNames, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    exacts [h.1, h.2]
  | .reIpGt x y c, h, t, ht => by
    simp only [trNames, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    exacts [h.1, h.2]
  | .normCombLt l ε, h, t, ht => by
    simp only [trNames, List.mem_map] at ht
    obtain ⟨u, hu, rfl⟩ := ht
    exact h u hu
  | .and φ ψ, h, t, ht => by
    simp only [trNames, List.mem_append] at ht
    rcases ht with ht | ht
    exacts [allHS_trNames h.1 t ht, allHS_trNames h.2 t ht]

/-- A property shared by `Ḣ`, the check names of parameters and all names of `φ` holds for every
slot name. -/
theorem stmtNames_prop {R : ZFSet.{0} → Prop} {P Q : ZFSet.{0} → Prop} {Hd : ZFSet.{0}}
    (hHd : R Hd) (hchk : ∀ z ∈ StmtParams, R (cohenData.chk z)) (hP : ∀ x, P x → R x)
    (hQ : ∀ x, Q x → R x) {φ : Stmt ZFSet.{0} ZFSet.{0}} (hφ : φ.AllHS P Q)
    (i : Fin (trArgs φ).length) : R (stmtNames Hd φ i) := by
  unfold stmtNames
  rcases mem_trArgs (List.get_mem (trArgs φ) i) with h | ⟨z, hz, h⟩ | ⟨t, ht, h⟩ <;> rw [h]
  · exact hHd
  · exact hchk z (trParams_subset_stmtParams φ z hz)
  · have := allHS_trNames hφ t ht
    cases t with
    | inl x => exact hP x this
    | inr L => exact hQ L this

/-! ### Monotonicity and conjunction -/

theorem forcesC_mono {Hd : ZFSet.{0}} {p q : Cond Bool} {φ : Stmt ZFSet.{0} ZFSet.{0}}
    (hpq : p ⊆ q) (h : ForcesC Hd p φ) : ForcesC Hd q φ :=
  cohenData.frc_mono (code_mem_cohenP p) (code_mem_cohenP q) (le_code_iff.2 hpq) _ _ _ h

theorem forcesC_and {Hd : ZFSet.{0}} {p : Cond Bool} {φ ψ : Stmt ZFSet.{0} ZFSet.{0}} :
    ForcesC Hd p (.and φ ψ) ↔ ForcesC Hd p φ ∧ ForcesC Hd p ψ := by
  unfold ForcesC
  change cohenData.Frc (code p) (reindex (tr φ) (andLeft φ ψ) ⊓ reindex (tr ψ) (andRight φ ψ))
    default (stmtNames Hd (.and φ ψ)) ↔ _
  rw [frc_inf _ (code_mem_cohenP p), frc_reindex, frc_reindex]
  have hL : stmtNames Hd (.and φ ψ) ∘ andLeft φ ψ = stmtNames Hd φ := by
    funext i
    simp only [Function.comp_apply, stmtNames, trArgs_get_andLeft]
  have hR : stmtNames Hd (.and φ ψ) ∘ andRight φ ψ = stmtNames Hd ψ := by
    funext i
    simp only [Function.comp_apply, stmtNames, trArgs_get_andRight]
  rw [hL, hR]

/-! ### Permutations (F1) -/

theorem slotName_smul {Hd : ZFSet.{0}} {π : Perm ℕ} (hHd : cohenData.actName π Hd = Hd)
    (s : Slot ZFSet.{0} ZFSet.{0}) :
    slotName Hd (Slot.smul π s) = cohenData.actName π (slotName Hd s) := by
  cases s with
  | space => exact hHd.symm
  | param z => exact (cohenData.actName_check π z).symm
  | vec x => rfl
  | set L => rfl

theorem stmtNames_smul {Hd : ZFSet.{0}} {π : Perm ℕ} (hHd : cohenData.actName π Hd = Hd)
    (φ : Stmt ZFSet.{0} ZFSet.{0}) (i : Fin (trArgs φ).length) :
    stmtNames Hd (π • φ) (Fin.cast (trArgs_length_smul π φ).symm i) =
      cohenData.actName π (stmtNames Hd φ i) := by
  simp only [stmtNames, List.get_eq_getElem, Fin.val_cast]
  rw [List.getElem_of_eq (trArgs_smul π φ), List.getElem_map, slotName_smul hHd]

theorem stmtNames_congr {Hd : ZFSet.{0}} {ψ φ : Stmt ZFSet.{0} ZFSet.{0}} (h : ψ = φ)
    (hl : (trArgs φ).length = (trArgs ψ).length) (i : Fin (trArgs φ).length) :
    stmtNames Hd ψ (Fin.cast hl i) = stmtNames Hd φ i := by
  subst h; rfl

/-- **F1 for statements.** If `π` fixes `Ḣ` and the slot names are names, then `p ⊩ φ` implies
`π p ⊩ π φ`. -/
theorem forcesC_smul {Hd : ZFSet.{0}} {π : Perm ℕ} (hHd : cohenData.actName π Hd = Hd)
    {p : Cond Bool} {φ : Stmt ZFSet.{0} ZFSet.{0}}
    (hnames : ∀ i, cohenData.IsName (stmtNames Hd φ i)) (h : ForcesC Hd p φ) :
    ForcesC Hd (π • p) (π • φ) := by
  unfold ForcesC at h ⊢
  have h1 := (cohenData.frc_actName_iff π (code_mem_cohenP p) (tr φ) (v := default)
    (fun e ↦ e.elim) hnames).1 h
  rw [cohenData_act, cact_code, ← tr_smul_cast π φ, frc_cast] at h1
  have hd : cohenData.actName π ∘ (default : Empty → ZFSet.{0}) = default :=
    funext fun e ↦ e.elim
  have hx : (cohenData.actName π ∘ stmtNames Hd φ) ∘ Fin.cast (trArgs_length_smul π φ) =
      stmtNames Hd (π • φ) := by
    funext j
    simp only [Function.comp_apply]
    rw [← stmtNames_smul hHd φ]
    rfl
  rwa [hd, hx] at h1

/-! ### Restriction (F2) -/

/-- **F2 for statements.** If the slot names are HS names, `π ∈ fix E₀` fixes `Ḣ`, `E₀ ⊆ E` and
`φ` is fixed by `GrS S ∩ fix E`, then `p ⊩ φ` implies `p↾E ⊩ φ`. Each name occurrence of `φ` is
fixed by `GrS S ∩ fix E` (read off `π • φ = φ` slot by slot), `Ḣ` by `fix E ⊆ fix E₀`, check
names by everything. -/
theorem forcesC_restrict {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}}
    (hS : CohenHull3 S) {Hd : ZFSet.{0}} {E₀ E : Finset ℕ}
    (hE₀ : fix E₀ ≤ cohenData.sym Hd) (hE : E₀ ⊆ E) {p : Cond Bool}
    {φ : Stmt ZFSet.{0} ZFSet.{0}}
    (hnames : ∀ i, cohenData.IsName (stmtNames Hd φ i) ∧ cohenData.HS (stmtNames Hd φ i))
    (hfix : Fixed (GrS S) E φ) (h : ForcesC Hd p φ) : ForcesC Hd (p.restrict E) φ := by
  refine frc_restrict_of_fixed_GrS hS (v := default) (fun e ↦ e.elim) hnames
    (fun e ↦ e.elim) (fun i π hπE hπG ↦ ?_) h
  have hHd : cohenData.actName π Hd = Hd := (cohenData.mem_sym π Hd).1 (hE₀ (fix_anti hE hπE))
  rw [← stmtNames_smul hHd φ i]
  exact stmtNames_congr (hfix π hπE hπG) _ i

/-! ### Truth -/

section Truth

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

variable (S G) in
open Classical in
/-- The value `(coll σ)^G` of a hull element (`∅` off `S`; never used there). -/
noncomputable def valOf (σ : ZFSet.{0}) : ZFSet.{0} :=
  if hσ : σ ∈ S then val (GzOf S G) (coll S ⟨σ, hσ⟩).1 else ∅

theorem valOf_of_mem {σ : ZFSet.{0}} (hσ : σ ∈ S) :
    valOf S G σ = val (GzOf S G) (coll S ⟨σ, hσ⟩).1 := by
  simp [valOf, hσ]

variable (S) in
/-- Hereditarily symmetric names in the hull: the `vHS`/`sHS` of the Cohen core. -/
def HSin (σ : ZFSet.{0}) : Prop := σ ∈ S ∧ cohenData.IsName σ ∧ cohenData.HS σ

/-- The value of a collapsed slot name is the slot's evaluation. -/
theorem val_coll_slotName (hCut : ∀ q : ℚ, ratCut q ∈ S) (hG : IsGenericM S G)
    {Hd h : ZFSet.{0}} (hHd : Hd ∈ S) (hHdv : val (GzOf S G) (coll S ⟨Hd, hHd⟩).1 = h)
    (s : Slot ZFSet.{0} ZFSet.{0}) (hpar : ∀ z, s = .param z → z ∈ StmtParams)
    (hs : slotName Hd s ∈ S) :
    val (GzOf S G) (coll S ⟨slotName Hd s, hs⟩).1 = s.eval h (valOf S G) (valOf S G) := by
  cases s with
  | space => exact hHdv
  | param z =>
    have hz := hpar z rfl
    have hzS := stmtParams_subset_hull S hCut z hz
    have := val_coll_chkOf hG ⟨z, hzS⟩
    have h2 : (coll S ⟨z, hzS⟩).1 = z := collapse_stmtParams S hCut z hz
    rw [h2] at this
    exact this
  | vec x => exact (valOf_of_mem hs).symm
  | set L => exact (valOf_of_mem hs).symm

/-- **Truth lemma for statements** (both directions at once). For a hull `S` with
`CohenHull4 S`, `G` generic, `IsIPS N h` and `Ḣ ∈ S` an HS name with value `h`: for `φ` whose
names are HS names in `S`, some `p ∈ G` forces `φ` iff `φ` holds in `N` (read through the
completion). -/
theorem exists_forcesC_iff_holds (hS : CohenHull4 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}} (hHd : HSin S Hd)
    (hHdv : val (GzOf S G) (coll S ⟨Hd, hHd.1⟩).1 = h) {φ : Stmt ZFSet.{0} ZFSet.{0}}
    (hφ : φ.AllHS (HSin S) (HSin S)) :
    (∃ p, InG (aOf S G) p ∧ ForcesC Hd p φ) ↔
      φ.Holds (vvalOf hh (valOf S G)) (svalOf hh (valOf S G)) := by
  have hslot : ∀ i, HSin S (stmtNames Hd φ i) :=
    stmtNames_prop hHd (fun z hz ↦ ⟨chk_mem_hull S (stmtParams_subset_hull S hS.ratCut_mem z hz),
      cohenData.isName_check z, cohenData.hs_check z⟩) (fun _ h ↦ h) (fun _ h ↦ h) hφ
  let sl : Fin (trArgs φ).length → S := fun i ↦ ⟨stmtNames Hd φ i, (hslot i).1⟩
  have htl := truth_lemma hG (tr φ) sl fun i ↦ (hslot i).2
  have hrt := realize_tr isTransitive_modelNOf hh (valOf S G) (valOf S G) φ
    (fun i ↦ (⟨val (GzOf S G) (coll S (sl i)).1,
      val_coll_mem_modelNOf (hslot i).2.1 (hslot i).2.2⟩ : NOf S G)) fun i ↦ by
      refine val_coll_slotName hS.ratCut_mem hG hHd.1 hHdv _ (fun z hz ↦ ?_) _
      rcases mem_trArgs (List.get_mem (trArgs φ) i) with h' | ⟨z', hz', h'⟩ | ⟨t, ht, h'⟩
      · rw [hz] at h'; cases h'
      · rw [hz] at h'; cases h'; exact trParams_subset_stmtParams φ z hz'
      · rw [hz] at h'; cases t <;> cases h'
  rw [← hrt]
  refine Iff.trans ?_ htl.symm
  constructor
  · rintro ⟨c, hc, hf⟩
    exact ⟨⟨code c, code_mem_hull S c⟩, (inG_aOf_iff_mem_condG hS.toCohenHull3 hG c).1 hc, hf⟩
  · rintro ⟨p, hpG, hf⟩
    obtain ⟨c, hc⟩ := mem_cohenP.1 (Gp_P hG hpG)
    have hp : p = ⟨code c, code_mem_hull S c⟩ := Subtype.ext hc.symm
    subst hp
    exact ⟨c, (inG_aOf_iff_mem_condG hS.toCohenHull3 hG c).2 hpG, hf⟩

end Truth

end OnbCohen.Hilbert
