import OnbCohen.HS.StageCore
import OnbCohen.Hilbert.FmlTranslate
import OnbCohen.Forcing.Definability
import OnbCohen.Forcing.ModelZF

/-!
# Stage-`α` helpers and `sigma_complete` for `hsCore` (Push H4c)

Shared helper lemmas for `HS/StageDef.lean` (subgroup monotonicity for `K_E`, the coded stabilizer
set `lowSuppSet α E` in the hull and `HS` of its `fixedName`, `FmlParams` check names, carrier
name `Ẋ`, extracting vector names from `level`), together with Field 4 (`sigma_complete`) of
`DefData` for `hsCore`.

## Main definitions
* `lowSuppSet α E`: the codes of `lowLabels α ∪ {α} × E`, lying in any `HSHull` containing `α`.

## Main results
* `hsSg_lowSuppSet`, `lowSuppSet_mem_hull`, `hs_fixedName_lowSuppSet`.
* `exists_ipsXNameH`: a `K_{E₀}`-fixed HS hull name `Ẋ` of `ipsX h`.
* `exists_vecNameH_of_mem_level`: extract a vector name fixed by `K_E` from `hsCore`'s level `E`.
* `exists_seq_graph_mem_NH`, `hsDefData_sigma_complete`: Field `sigma_complete` of `DefData`.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Forcing.Named
open OnbCohen.Cohen OnbCohen.Hilbert

/-! ### Subgroup and stabilizer-set helpers -/

section Helpers

/-- Check names are fixed by every subgroup `H`. -/
theorem le_sym_checkH (H : Subgroup HPerm) (z : ZFSet.{0}) :
    H ≤ hsData.sym (hsData.chk z) := fun π _ ↦
  (hsData.mem_sym π _).2 (hsData.actName_check π z)

/-- Monotonicity of `K_E := fix (lowLabels α ∪ {α} × E)` in `E`. -/
theorem fix_low_union_anti {α : Stage} {E₁ E₂ : Finset ℕ} (hE : E₁ ⊆ E₂) :
    fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E₂ : Set ℕ))) ≤
      fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E₁ : Set ℕ))) :=
  fix_anti (Set.union_subset_union_right _ (Set.prod_mono_right (Finset.coe_subset.2 hE)))

/-- Literal `K_E ≤ sym σ` implies `Fixed (GrH S α) E σ` (for `σ : StName α`). -/
theorem fixed_GrH_of_fix_le
    {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}}
    {α : Stage} {E : Finset ℕ} {σ : StName α}
    (h : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E : Set ℕ))) ≤ hsData.sym (σ : ZFSet.{0})) :
    Fixed (GrH S α) E σ :=
  fun _ hπ _ ↦ (hsData.mem_sym _ _).1 (h (single_mem_fix_of_mem_fix hπ))

/-- `Fixed (GrH S α) E σ` for an `HSat S α` name `σ` gives `K_E ≤ sym σ`. -/
theorem fix_le_sym_of_fixed_GrH
    {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
    (hS : HSHull S) {α : Stage} (hα : StIn S α) {E : Finset ℕ} {σ : StName α}
    (hσ : HSat S α (σ : ZFSet.{0})) (hfix : Fixed (GrH S α) E σ) :
    fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E : Set ℕ))) ≤ hsData.sym (σ : ZFSet.{0}) :=
  hσ.fix_le_sym hS hα fun π hπ hπG ↦ hfix π hπ hπG

/-- The codes of `lowLabels α ∪ {α} × E` (as a subset of `ω₁ × ω`). -/
noncomputable def lowSuppSet (α : Stage) (E : Finset ℕ) : ZFSet.{0} :=
  (ZFSet.prod omega1Z ZFSet.omega).sep fun z ↦
    z ∈ ZFSet.prod (ordZ α) ZFSet.omega ∨ z ∈ rowsZ α E

theorem labZ_mem_lowSuppSet {α : Stage} {E : Finset ℕ} {ℓ : Label} :
    labZ ℓ ∈ lowSuppSet α E ↔ ℓ ∈ lowLabels α ∪ (({α} : Set Stage) ×ˢ (E : Set ℕ)) := by
  rw [lowSuppSet, ZFSet.mem_sep]
  refine (and_iff_right (labZ_mem_prod ℓ)).trans ?_
  rw [Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Finset.mem_coe]
  refine or_congr ?_ ?_
  · rw [labZ, ZFSet.pair_mem_prod, ordZ_mem_ordZ_iff]
    exact and_iff_left (mem_omega_iff.2 ⟨ℓ.2, rfl⟩)
  · rw [mem_rowsZ]
    constructor
    · rintro ⟨n, hn, h⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj (labZ_injective h)
      exact ⟨h1, h2 ▸ hn⟩
    · rintro ⟨h1, h2⟩
      exact ⟨ℓ.2, h2, by rw [← h1]⟩

/-- `lowSuppSet α E` codes the subgroup `K_E = fix (lowLabels α ∪ {α} × E)`. -/
theorem hsSg_lowSuppSet (α : Stage) (E : Finset ℕ) :
    hsSg (lowSuppSet α E) = fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E : Set ℕ))) :=
  hsSg_eq_fix fun _ ↦ labZ_mem_lowSuppSet

/-- `lowSuppSet α E` lies in any `HSHull` containing `α` (by Separation on `ω₁ × ω`). -/
theorem lowSuppSet_mem_hull
    {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
    (hS : HSHull S) {α : Stage} (hα : StIn S α) (E : Finset ℕ) :
    lowSuppSet α E ∈ S := by
  let v : String → S := fun s ↦
    if s = "A" then ⟨_, prod_omega1Z_omega_mem hS⟩
    else if s = "p" then ⟨_, Hull.prod_mem S hα hS.omega_mem⟩
    else ⟨rowsZ α E, rowsZ_mem_hull hS hα E⟩
  have h := sep_mem_hull S (memF "x" "p" ⊔ memF "x" "d") v
    (fun z ↦ z ∈ ZFSet.prod (ordZ α) ZFSet.omega ∨ z ∈ rowsZ α E) fun a b ↦ by
    simp only [Formula.realize_sup, realize_memF, Function.update_self, ne_eq, String.reduceEq,
      not_false_eq_true, Function.update_of_ne, Function.comp_apply, v, ↓reduceIte]
  unfold lowSuppSet
  simpa only [v, ↓reduceIte] using h

/-- Every `π ∈ fix ({α} × E)` normalizes `K_E` and thus maps `fixedSet (lowSuppSet α E) ρ` into
itself. -/
theorem actName_mem_fixedSet_lowSuppSet {α : Stage} {E : Finset ℕ} {ρ : ZFSet.{0}} {π : HPerm}
    (hπ : π ∈ fix (({α} : Set Stage) ×ˢ (E : Set ℕ))) {σ : ZFSet.{0}}
    (hσ : σ ∈ hsData.fixedSet (lowSuppSet α E) ρ) :
    hsData.actName π σ ∈ hsData.fixedSet (lowSuppSet α E) ρ := by
  obtain ⟨hresv, hstab⟩ := mem_fixedSet.1 hσ
  refine mem_fixedSet.2 ⟨(actName_mem_resv_iff π).2 hresv, fun τ hτ ↦ ?_⟩
  rw [hsData_sgOf, hsSg_lowSuppSet] at hτ
  have hconj : π⁻¹ * τ * π ∈ hsData.sgOf (lowSuppSet α E) := by
    rw [hsData_sgOf, hsSg_lowSuppSet, mem_fix']
    rintro β n (hβ | ⟨hβ, hn⟩)
    · have hβ' : β < α := hβ
      rw [Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, Perm.mul_apply, Perm.mul_apply,
        mem_fix'.1 hτ β (π β n) (Or.inl hβ')]
      simp
    · have hβ' : β = α := hβ
      subst hβ'
      have hπn : π β n = n := mem_fix'.1 hπ β n ⟨rfl, hn⟩
      rw [Pi.mul_apply, Pi.mul_apply, Pi.inv_apply, Perm.mul_apply, Perm.mul_apply,
        hπn, mem_fix'.1 hτ β n (Or.inr ⟨rfl, hn⟩), Perm.inv_eq_iff_eq]
      exact hπn.symm
  calc hsData.actName τ (hsData.actName π σ)
      = hsData.actName (π * (π⁻¹ * τ * π)) σ := by
          rw [← hsData.mul_actName]; congr 1; group
    _ = hsData.actName π (hsData.actName (π⁻¹ * τ * π) σ) := hsData.mul_actName _ _ _
    _ = hsData.actName π σ := by rw [hstab _ hconj]

/-- `fixedName (lowSuppSet α E) ρ` is hereditarily symmetric, with finite support `{α} × E`
(even though `K_E` itself is not in `hsData.F` when `α > ⊥`). -/
theorem hs_fixedName_lowSuppSet (α : Stage) (E : Finset ℕ) (ρ : ZFSet.{0}) :
    hsData.HS (hsData.fixedName (lowSuppSet α E) ρ) := by
  have hF : fix (({α} : Set Stage) ×ˢ (E : Set ℕ)) ∈ hsData.F := by
    have hcoe : ((({α} : Finset Stage) ×ˢ E : Finset Label) : Set Label) =
        ({α} : Set Stage) ×ˢ (E : Set ℕ) := by
      simp only [Finset.coe_product, Finset.coe_singleton]
    rw [← hcoe]
    exact fix_mem_hsData_F _
  exact hs_oneName (fun _ h ↦ (mem_resv.1 (mem_fixedSet.1 h).1).2.1)
    (fix (({α} : Set Stage) ×ˢ (E : Set ℕ))) hF
    fun _ hπ _ hσ ↦ actName_mem_fixedSet_lowSuppSet hπ hσ

private lemma mem_fmlParams_omegaH : ZFSet.omega ∈ FmlParams := by simp [FmlParams]
private lemma mem_fmlParams_distParH : distPar ∈ FmlParams := by simp [FmlParams]
private lemma mem_fmlParams_shiftParH : shiftPar ∈ FmlParams := by simp [FmlParams]
private lemma mem_fmlParams_gqParH : gqPar ∈ FmlParams := by simp [FmlParams]
private lemma mem_fmlParams_invParH : invPar ∈ FmlParams := by simp [FmlParams]

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- Check name of a `FmlParams` set `z` as an element of `S`, with value `z`. -/
theorem val_coll_chk_fmlParamH (hS : HSHull2 S) (hG : IsGenericM S G)
    {z : ZFSet.{0}} (hz : z ∈ FmlParams) :
    val (GzOf S G) (coll S ⟨hsData.chk z, chk_mem_hull S (hS.fmlParams_mem z hz)⟩).1 = z := by
  rw [val_coll_chkOf hG ⟨z, hS.fmlParams_mem z hz⟩]
  exact collapse_fmlParams S hS.ratCut_mem hS.fmlParams_mem z hz

/-- Every `z ∈ FmlParams` lies in `modelNOf S G`. -/
theorem fmlParam_mem_modelNOfH (hS : HSHull2 S) (hG : IsGenericM S G)
    {z : ZFSet.{0}} (hz : z ∈ FmlParams) : z ∈ modelNOf S G := by
  rw [← val_coll_chk_fmlParamH hS hG hz]
  exact val_coll_mem_modelNOf (hsData.isName_check z) (hsData.hs_check z)

/-- `InsertClosed N` for the HS model `N` (any generic `G`). -/
theorem insertClosed_modelNOfH (hG : IsGenericM S G) : InsertClosed (modelNOf S G) :=
  fun _ hx _ hy ↦ insert_mem_modelNOf hG hx hy

/-- Extract a vector `Vec h` and `K_E`-fixed HS hull name from membership in `hsCore`'s level
`E`. -/
theorem exists_vecNameH_of_mem_level (hS : HSHull2 S) {α : Stage} (hα : StIn S α) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {E : Finset ℕ} {v : HilbCompletion (modelNOf S G) h hh}
    (hv : v ∈ level (VN := StName α) (GrH S α) (HSat S α) (vvalH hh) E) :
    ∃ (vn : S), hsData.IsName vn.1 ∧ hsData.HS vn.1 ∧
      fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E : Set ℕ))) ≤ hsData.sym vn.1 ∧
      ∃ (y : Vec h), val (GzOf S G) (coll S vn).1 = y.1 ∧ embed hh y = v := by
  obtain ⟨x, hx, hxfix, hxv⟩ := hv
  obtain ⟨hxX, hxe⟩ := (vvalOf_eq_some_iff hh _ x v).1 ((vvalH_of_mem hh hx.1).symm.trans hxv)
  have hveq : val (GzOf S G) (coll S ⟨x, hx.1⟩).1 = hval S G x := (hval_of_mem hx.1).symm
  exact ⟨⟨x, hx.1⟩, hx.2.1, hx.2.2.1, fix_le_sym_of_fixed_GrH hS.toHSHull hα hx hxfix,
    ⟨hval S G x, hxX⟩, hveq, hxe⟩

/-- **Carrier name `Ẋ`:** from a `K_{E₀}`-fixed HS hull name `Ḣ` of `h`, `(F3)` (`F3_le`) yields
a `K_{E₀}`-fixed HS hull name `Ẋ ∈ S` whose value is `ipsX h`. -/
theorem exists_ipsXNameH (hG : IsGenericM S G) {α : Stage} {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}}
    (hHd : Hd ∈ S ∧ hsData.IsName Hd ∧ hsData.HS Hd) (hHdv : hval S G Hd = h) {E₀ : Finset ℕ}
    (hE₀ : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E₀ : Set ℕ))) ≤ hsData.sym Hd) :
    ∃ (Xd : ZFSet.{0}), (Xd ∈ S ∧ hsData.IsName Xd ∧ hsData.HS Xd) ∧
      hval S G Xd = ipsX h ∧
      fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E₀ : Set ℕ))) ≤ hsData.sym Xd := by
  let φ : Lset.BoundedFormula Empty 2 := reindex ipsXBF ![1, 0]
  have huniq : ∀ z : NOf S G,
      φ.Realize default (Fin.snoc ![⟨h, hh.mem_N⟩] z) ↔
        z = ⟨ipsX h, hh.ipsX_mem_N isTransitive_modelNOf⟩ := by
    intro z
    rw [show φ = reindex ipsXBF ![1, 0] from rfl, realize_reindex,
      realize_ipsXBF isTransitive_modelNOf hh _ (by simp)]
    simp [Subtype.ext_iff]
  have hHdv' : h = val (GzOf S G) (coll S ⟨Hd, hHd.1⟩).1 := by
    rw [← hval_of_mem hHd.1, hHdv]
  obtain ⟨yN, h1, h2, hval, hfix⟩ := F3_le hG φ ![⟨Hd, hHd.1⟩]
    (fun i ↦ by fin_cases i; exact hHd.2) ![⟨h, hh.mem_N⟩]
    (fun i ↦ by fin_cases i; exact hHdv') ⟨ipsX h, hh.ipsX_mem_N isTransitive_modelNOf⟩
    huniq (fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E₀ : Set ℕ))))
    (fun i ↦ by fin_cases i; exact hE₀)
  exact ⟨yN.1, ⟨yN.2, h1, h2⟩, (hval_of_mem yN.2).trans hval, hfix⟩

end Helpers

/-! ### Formulas for the `ω`-sequence graph in `N` -/

section SeqFormulas

private def seqCtxH (b c : ℕ) : FCtx 1 (b + 1) c (6 + c + b + 2) where
  sp := ⟨0, by omega⟩
  om := ⟨1, by omega⟩
  dP := ⟨2, by omega⟩
  sP := ⟨3, by omega⟩
  gP := ⟨4, by omega⟩
  iP := ⟨5, by omega⟩
  sv := fun j ↦ ⟨6 + j, by omega⟩
  nv := fun _ ↦ ⟨6 + c + b, by omega⟩
  vv := Fin.cons ⟨6 + c + b + 1, by omega⟩ fun i ↦ ⟨6 + c + i, by omega⟩

private def dropSlotH (k : ℕ) : Fin (k + 2) → Fin (k + 3) := fun i ↦
  if h : i.1 < k + 1 then ⟨i.1, by omega⟩ else ⟨k + 2, by omega⟩

private def isSliceBFH {k : ℕ} (hk : 0 < k) (ψ : Lset.BoundedFormula Empty (k + 2)) :
    Lset.BoundedFormula Empty (k + 2) :=
  ∀' ((Term.mem (Forcing.bv Lset ⟨k + 2, by omega⟩) (Forcing.bv Lset ⟨k + 1, by omega⟩)).iff
    (reindex inXBF ![⟨0, by omega⟩, ⟨k + 2, by omega⟩] ⊓ reindex ψ (dropSlotH k)))

private def isPairSliceBFH {k : ℕ} (hk : 0 < k) (ψ : Lset.BoundedFormula Empty (k + 2)) :
    Lset.BoundedFormula Empty (k + 2) :=
  ∃' (reindex isPairBF ![⟨k + 1, by omega⟩, ⟨k, by omega⟩, ⟨k + 2, by omega⟩] ⊓
    reindex (isSliceBFH hk ψ) (dropSlotH k))

private def swapLastTwoH (k : ℕ) : Fin (k + 2) → Fin (k + 2) := fun i ↦
  if h : i.1 < k then ⟨i.1, by omega⟩
  else if i.1 = k then ⟨k + 1, by omega⟩
  else ⟨k, by omega⟩

private def inGraphBFH {k : ℕ} (hk : 1 < k) (ψ : Lset.BoundedFormula Empty (k + 2)) :
    Lset.BoundedFormula Empty (k + 1) :=
  ∃' (Term.mem (Forcing.bv Lset ⟨k + 1, by omega⟩) (Forcing.bv Lset ⟨1, by omega⟩) ⊓
    reindex (isPairSliceBFH (by omega) ψ) (swapLastTwoH k))

variable {N h : ZFSet.{0}}

private abbrev snoc1H {α : Type*} {n : ℕ} (w : Fin n → α) (a : α) : Fin (n + 1) → α :=
  Fin.snoc (α := fun _ ↦ α) w a

private lemma snoc_comp_dropSlotH {α : Type*} {k : ℕ} (w : Fin k → α) (u y z : α) :
    snoc1H (snoc1H (snoc1H w u) y) z ∘ dropSlotH k = snoc1H (snoc1H w u) z := by
  funext i
  have hiLt := i.isLt
  simp only [Function.comp_apply, dropSlotH, snoc1H]
  split_ifs with h1
  · rw [show (⟨i.1, by omega⟩ : Fin (k + 3)) = (⟨i.1, by omega⟩ : Fin (k + 2)).castSucc from rfl,
      Fin.snoc_castSucc,
      show (⟨i.1, by omega⟩ : Fin (k + 2)) = (⟨i.1, h1⟩ : Fin (k + 1)).castSucc from rfl,
      Fin.snoc_castSucc]
    conv_rhs => rw [show i = (⟨i.1, h1⟩ : Fin (k + 1)).castSucc from Fin.ext rfl]
    rw [Fin.snoc_castSucc]
  · have hi : i = Fin.last (k + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
    subst hi
    rw [show (⟨k + 2, by omega⟩ : Fin (k + 3)) = Fin.last (k + 2) from rfl,
      Fin.snoc_last, Fin.snoc_last]

private lemma snoc_comp_swapLastTwoH {α : Type*} {k : ℕ} (w : Fin k → α) (p u : α) :
    snoc1H (snoc1H w p) u ∘ swapLastTwoH k = snoc1H (snoc1H w u) p := by
  funext i
  have hiLt := i.isLt
  simp only [Function.comp_apply, swapLastTwoH, snoc1H]
  split_ifs with h1 h2
  · rw [show (⟨i.1, by omega⟩ : Fin (k + 2)) = (⟨i.1, by omega⟩ : Fin (k + 1)).castSucc from rfl,
      Fin.snoc_castSucc,
      show (⟨i.1, by omega⟩ : Fin (k + 1)) = (⟨i.1, h1⟩ : Fin k).castSucc from rfl,
      Fin.snoc_castSucc]
    conv_rhs => rw [show i = ((⟨i.1, h1⟩ : Fin k).castSucc).castSucc from Fin.ext rfl]
    rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
  · have hi : i = (Fin.last k).castSucc :=
      Fin.ext (by simp only [Fin.val_castSucc, Fin.val_last]; exact h2)
    subst hi
    rw [show (⟨k + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) from rfl,
      Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last]
  · have hi : i = Fin.last (k + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
    subst hi
    rw [show (⟨k, by omega⟩ : Fin (k + 2)) = (Fin.last k).castSucc from rfl,
      Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last]

private theorem realize_isSliceBFH (hN : N.IsTransitive) (hh : IsIPS N h) {k : ℕ} (hk : 0 < k)
    (ψ : Lset.BoundedFormula Empty (k + 2)) (w : Fin k → {x // x ∈ N})
    (h0 : (w ⟨0, hk⟩).1 = h) (u Y : {x // x ∈ N}) :
    (letI := setStr N; (isSliceBFH hk ψ).Realize default (snoc1H (snoc1H w u) Y)) ↔
      ∀ x : {x // x ∈ N}, x.1 ∈ Y.1 ↔
        x.1 ∈ ipsX h ∧ (letI := setStr N; ψ.Realize default (snoc1H (snoc1H w u) x)) := by
  let := setStr N
  have : SetStructure Lset {x // x ∈ N} (memN N) := Lset.setStructureOf _
  simp only [isSliceBFH, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, realize_reindex, Forcing.Term.realize_mem, Forcing.bv,
    Term.realize_var, Sum.elim_inr, memN]
  refine forall_congr' fun x ↦ ?_
  change ((snoc1H (snoc1H (snoc1H w u) Y) x ⟨k + 2, by omega⟩).1 ∈
      (snoc1H (snoc1H (snoc1H w u) Y) x ⟨k + 1, by omega⟩).1 ↔
      inXBF.Realize default
        (snoc1H (snoc1H (snoc1H w u) Y) x ∘ ![⟨0, by omega⟩, ⟨k + 2, by omega⟩]) ∧
      ψ.Realize default (snoc1H (snoc1H (snoc1H w u) Y) x ∘ dropSlotH k)) ↔ _
  rw [snoc_comp_dropSlotH]
  have hY : snoc1H (snoc1H (snoc1H w u) Y) x ⟨k + 1, by omega⟩ = Y := by
    rw [show (⟨k + 1, by omega⟩ : Fin (k + 3)) = (Fin.last (k + 1)).castSucc from rfl,
      snoc1H, Fin.snoc_castSucc, snoc1H, Fin.snoc_last]
  have hx : snoc1H (snoc1H (snoc1H w u) Y) x ⟨k + 2, by omega⟩ = x := by
    rw [show (⟨k + 2, by omega⟩ : Fin (k + 3)) = Fin.last (k + 2) from rfl, snoc1H, Fin.snoc_last]
  have hsp : (snoc1H (snoc1H (snoc1H w u) Y) x ⟨0, by omega⟩).1 = h := by
    rw [show (⟨0, by omega⟩ : Fin (k + 3)) = (((⟨0, hk⟩ : Fin k).castSucc).castSucc).castSucc
      from rfl, snoc1H, Fin.snoc_castSucc, snoc1H, Fin.snoc_castSucc, snoc1H, Fin.snoc_castSucc, h0]
  have hin : inXBF.Realize default
      (snoc1H (snoc1H (snoc1H w u) Y) x ∘ ![⟨0, by omega⟩, ⟨k + 2, by omega⟩]) ↔
      x.1 ∈ ipsX h := by
    rw [realize_inXBF hN hh _ hsp]
    simp [hx]
  rw [hY, hx, hin]

private theorem realize_isPairSliceBFH (hN : N.IsTransitive) (hh : IsIPS N h) {k : ℕ} (hk : 0 < k)
    (ψ : Lset.BoundedFormula Empty (k + 2)) (w : Fin k → {x // x ∈ N})
    (h0 : (w ⟨0, hk⟩).1 = h) (u p : {x // x ∈ N}) :
    (letI := setStr N; (isPairSliceBFH hk ψ).Realize default (snoc1H (snoc1H w u) p)) ↔
      ∃ Y : {x // x ∈ N}, p.1 = ZFSet.pair u.1 Y.1 ∧
        ∀ x : {x // x ∈ N}, x.1 ∈ Y.1 ↔
          x.1 ∈ ipsX h ∧ (letI := setStr N; ψ.Realize default (snoc1H (snoc1H w u) x)) := by
  let := setStr N
  simp only [isPairSliceBFH, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex,
    realize_isPairBF hN]
  refine exists_congr fun Y ↦ ?_
  change (snoc1H (snoc1H (snoc1H w u) p) Y ⟨k + 1, by omega⟩).1 =
      ZFSet.pair (snoc1H (snoc1H (snoc1H w u) p) Y ⟨k, by omega⟩).1
        (snoc1H (snoc1H (snoc1H w u) p) Y ⟨k + 2, by omega⟩).1 ∧
      (isSliceBFH hk ψ).Realize default (snoc1H (snoc1H (snoc1H w u) p) Y ∘ dropSlotH k) ↔ _
  rw [snoc_comp_dropSlotH, realize_isSliceBFH hN hh hk ψ w h0]
  have hp : snoc1H (snoc1H (snoc1H w u) p) Y ⟨k + 1, by omega⟩ = p := by
    rw [show (⟨k + 1, by omega⟩ : Fin (k + 3)) = (Fin.last (k + 1)).castSucc from rfl,
      snoc1H, Fin.snoc_castSucc, snoc1H, Fin.snoc_last]
  have hu : snoc1H (snoc1H (snoc1H w u) p) Y ⟨k, by omega⟩ = u := by
    rw [show (⟨k, by omega⟩ : Fin (k + 3)) = ((Fin.last k).castSucc).castSucc from rfl,
      snoc1H, Fin.snoc_castSucc, snoc1H, Fin.snoc_castSucc, snoc1H, Fin.snoc_last]
  have hY : snoc1H (snoc1H (snoc1H w u) p) Y ⟨k + 2, by omega⟩ = Y := by
    rw [show (⟨k + 2, by omega⟩ : Fin (k + 3)) = Fin.last (k + 2) from rfl, snoc1H, Fin.snoc_last]
  rw [hp, hu, hY]

private theorem realize_inGraphBFH {k : ℕ} (hk : 1 < k)
    (ψ : Lset.BoundedFormula Empty (k + 2)) (w : Fin k → {x // x ∈ N})
    (h1 : (w ⟨1, hk⟩).1 = ZFSet.omega) (p : {x // x ∈ N}) :
    (letI := setStr N; (inGraphBFH hk ψ).Realize default (snoc1H w p)) ↔
      ∃ u : {x // x ∈ N}, u.1 ∈ ZFSet.omega ∧
        (letI := setStr N;
          (isPairSliceBFH (by omega) ψ).Realize default (snoc1H (snoc1H w u) p)) := by
  let := setStr N
  have : SetStructure Lset {x // x ∈ N} (memN N) := Lset.setStructureOf _
  simp only [inGraphBFH, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex,
    Forcing.Term.realize_mem, Forcing.bv, Term.realize_var, Sum.elim_inr, memN]
  refine exists_congr fun u ↦ ?_
  change (snoc1H (snoc1H w p) u ⟨k + 1, by omega⟩).1 ∈ (snoc1H (snoc1H w p) u ⟨1, by omega⟩).1 ∧
      (isPairSliceBFH (by omega) ψ).Realize default (snoc1H (snoc1H w p) u ∘ swapLastTwoH k) ↔ _
  rw [snoc_comp_swapLastTwoH]
  have hu : snoc1H (snoc1H w p) u ⟨k + 1, by omega⟩ = u := by
    rw [show (⟨k + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) from rfl, snoc1H, Fin.snoc_last]
  have hom : (snoc1H (snoc1H w p) u ⟨1, by omega⟩).1 = ZFSet.omega := by
    rw [show (⟨1, by omega⟩ : Fin (k + 2)) = ((⟨1, hk⟩ : Fin k).castSucc).castSucc from rfl,
      snoc1H, Fin.snoc_castSucc, snoc1H, Fin.snoc_castSucc, h1]
  rw [hu, hom]

end SeqFormulas

/-! ### Field 4: `sigma_complete` -/

section SigmaComplete

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- Build the `ω`-sequence graph `C_N ∈ N` for an `Fml 1 (b + 1) c`-defined family using
`NOf_separation` and `NOf_collection`. -/
theorem exists_seq_graph_mem_NH (hS : HSHull2 S) (hG : IsGenericM S G)
    {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) {b c : ℕ}
    (φ : Fml 1 (b + 1) c) (vVec : Fin b → Vec h) (Ls : Fin c → ZFSet.{0})
    (hLs : ∀ j, Ls j ∈ modelNOf S G) :
    ∃ C_N ∈ modelNOf S G, IsFunOn ZFSet.omega C_N ∧
      ∀ (n : ℕ) (x : ZFSet.{0}),
        x ∈ funApp C_N (natZ n) ↔
          ∃ hx : x ∈ ipsX h,
            φ.Holds (Set.range (embed hh)) ![n] (Fin.cons (embed hh ⟨x, hx⟩) (embed hh ∘ vVec))
              (svalOf hh Ls) := by
  let k := 6 + c + b
  have hk : 1 < k := by omega
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hI := insertClosed_modelNOfH hG
  have hωN : ZFSet.omega ∈ modelNOf S G := fmlParam_mem_modelNOfH hS hG mem_fmlParams_omegaH
  have h0N : (∅ : ZFSet.{0}) ∈ modelNOf S G :=
    hN.mem_trans (mem_omega_iff.2 ⟨0, rfl⟩) hωN
  let w : Fin k → NOf S G := fun i ↦
    match hi : i.1 with
    | 0 => ⟨h, hh.mem_N⟩
    | 1 => ⟨ZFSet.omega, hωN⟩
    | 2 => ⟨distPar, fmlParam_mem_modelNOfH hS hG mem_fmlParams_distParH⟩
    | 3 => ⟨shiftPar, fmlParam_mem_modelNOfH hS hG mem_fmlParams_shiftParH⟩
    | 4 => ⟨gqPar, fmlParam_mem_modelNOfH hS hG mem_fmlParams_gqParH⟩
    | 5 => ⟨invPar, fmlParam_mem_modelNOfH hS hG mem_fmlParams_invParH⟩
    | m + 6 =>
      if hm : m < c then ⟨Ls ⟨m, hm⟩, hLs _⟩
      else ⟨(vVec ⟨m - c, by have := i.isLt; omega⟩).1, hh.mem_N_of_mem_ipsX hN (vVec _).2⟩
  have hw0 : (w ⟨0, by omega⟩).1 = h := rfl
  have hw1 : (w ⟨1, hk⟩).1 = ZFSet.omega := rfl
  have hw_sv : ∀ j : Fin c, (w ⟨6 + j.1, by omega⟩).1 = Ls j := fun j ↦ by
    have hj : j.1 < c := j.isLt
    rw [show (⟨6 + j.1, by omega⟩ : Fin k) = ⟨j.1 + 6, by omega⟩ from
      Fin.ext (by dsimp; omega)]
    simp [w, hj]
  have hw_vv : ∀ i : Fin b, (w ⟨6 + c + i.1, by omega⟩).1 = (vVec i).1 := fun i ↦ by
    have hge : ¬ (c + i.1 < c) := by omega
    rw [show (⟨6 + c + i.1, by omega⟩ : Fin k) = ⟨(c + i.1) + 6, by omega⟩ from
      Fin.ext (by dsimp; omega)]
    simp [w, hge]
  let ψ : Lset.BoundedFormula Empty (k + 2) := trF φ (seqCtxH b c)
  have hsnoc₂ : ∀ (u x : NOf S G) (m : ℕ) (hm : m < k),
      (snoc1H (snoc1H w u) x ⟨m, by omega⟩).1 = (w ⟨m, hm⟩).1 := fun u x m hm ↦ by
    rw [show (⟨m, by omega⟩ : Fin (k + 2)) = ((⟨m, hm⟩ : Fin k).castSucc).castSucc from rfl,
      snoc1H, Fin.snoc_castSucc, snoc1H, Fin.snoc_castSucc]
  have hψ : ∀ (n : ℕ) (u x : NOf S G) (hx : x.1 ∈ ipsX h), u.1 = natZ n →
      (ψ.Realize default (snoc1H (snoc1H w u) x) ↔
        φ.Holds (Set.range (embed hh)) ![n]
          (Fin.cons (embed hh ⟨x.1, hx⟩) (embed hh ∘ vVec)) (svalOf hh Ls)) := by
    intro n u x hx hu
    have hval : FVal (seqCtxH b c) (snoc1H (snoc1H w u) x) h ![n]
        (Fin.cons ⟨x.1, hx⟩ vVec) Ls :=
      { sp := hsnoc₂ u x 0 (by omega)
        om := hsnoc₂ u x 1 hk
        dP := hsnoc₂ u x 2 (by omega)
        sP := hsnoc₂ u x 3 (by omega)
        gP := hsnoc₂ u x 4 (by omega)
        iP := hsnoc₂ u x 5 (by omega)
        nv := fun j ↦ by
          fin_cases j
          change (snoc1H (snoc1H w u) x (Fin.last k).castSucc).1 = natZ n
          rw [snoc1H, Fin.snoc_castSucc, snoc1H, Fin.snoc_last]; exact hu
        vv := Fin.cases (by
            change (snoc1H (snoc1H w u) x (Fin.last (k + 1))).1 = x.1
            rw [snoc1H, Fin.snoc_last]) fun i ↦ by
          change (snoc1H (snoc1H w u) x ⟨6 + c + i.1, by omega⟩).1 = (vVec i).1
          rw [hsnoc₂ u x (6 + c + i.1) (by omega)]; exact hw_vv i
        sv := fun j ↦ by
          change (snoc1H (snoc1H w u) x ⟨6 + j.1, by omega⟩).1 = Ls j
          rw [hsnoc₂ u x (6 + j.1) (by omega)]; exact hw_sv j }
    rw [show ψ = trF φ (seqCtxH b c) from rfl, realize_trF hN hh hI φ _ _ _ _ _ hval,
      Fin.comp_cons]
  have hexSlice : ∀ u : NOf S G, ∃ Y : NOf S G,
      ∀ x : NOf S G, x.1 ∈ Y.1 ↔ x.1 ∈ ipsX h ∧ ψ.Realize default (snoc1H (snoc1H w u) x) :=
    fun u ↦ (realize_separation (k + 1) ψ).1 (NOf_separation hG (k + 1) ψ) (snoc1H w u)
      ⟨ipsX h, hh.ipsX_mem_N hN⟩
  have hslice_uniq : ∀ u Y₁ Y₂ : NOf S G,
      (∀ x : NOf S G, x.1 ∈ Y₁.1 ↔ x.1 ∈ ipsX h ∧ ψ.Realize default (snoc1H (snoc1H w u) x)) →
      (∀ x : NOf S G, x.1 ∈ Y₂.1 ↔ x.1 ∈ ipsX h ∧ ψ.Realize default (snoc1H (snoc1H w u) x)) →
      Y₁.1 = Y₂.1 := by
    intro u Y₁ Y₂ hY₁ hY₂
    ext z
    constructor
    · intro hz
      exact (hY₂ ⟨z, hN.mem_trans hz Y₁.2⟩).2 ((hY₁ ⟨z, hN.mem_trans hz Y₁.2⟩).1 hz)
    · intro hz
      exact (hY₁ ⟨z, hN.mem_trans hz Y₂.2⟩).2 ((hY₂ ⟨z, hN.mem_trans hz Y₂.2⟩).1 hz)
  obtain ⟨B, hB⟩ := (realize_collection k (isPairSliceBFH (by omega) ψ)).1
    (NOf_collection hG k (isPairSliceBFH (by omega) ψ)) w ⟨ZFSet.omega, hωN⟩ fun u _ ↦ by
      obtain ⟨Y, hY⟩ := hexSlice u
      refine ⟨⟨ZFSet.pair u.1 Y.1, hI.pair_mem h0N u.2 Y.2⟩, ?_⟩
      exact (realize_isPairSliceBFH hN hh (by omega) ψ w hw0 u _).2 ⟨Y, rfl, hY⟩
  obtain ⟨C_N, hCN⟩ := (realize_separation k (inGraphBFH hk ψ)).1
    (NOf_separation hG k (inGraphBFH hk ψ)) w B
  have hmem_CN : ∀ p : NOf S G, p.1 ∈ C_N.1 ↔
      ∃ u : NOf S G, u.1 ∈ ZFSet.omega ∧
        ∃ Y : NOf S G, p.1 = ZFSet.pair u.1 Y.1 ∧
          ∀ x : NOf S G, x.1 ∈ Y.1 ↔
            x.1 ∈ ipsX h ∧ ψ.Realize default (snoc1H (snoc1H w u) x) := by
    intro p
    rw [hCN p, realize_inGraphBFH hk ψ w hw1 p]
    constructor
    · rintro ⟨-, u, hu, hps⟩
      exact ⟨u, hu, (realize_isPairSliceBFH hN hh (by omega) ψ w hw0 u p).1 hps⟩
    · rintro ⟨u, hu, Y, hpY, hY⟩
      refine ⟨?_, u, hu, (realize_isPairSliceBFH hN hh (by omega) ψ w hw0 u p).2 ⟨Y, hpY, hY⟩⟩
      obtain ⟨p', hp'B, hp's⟩ := hB u hu
      obtain ⟨Y', hp'Y', hY'⟩ := (realize_isPairSliceBFH hN hh (by omega) ψ w hw0 u p').1 hp's
      have hYY' : Y.1 = Y'.1 := hslice_uniq u Y Y' hY hY'
      have hpp' : p.1 = p'.1 := by rw [hpY, hp'Y', hYY']
      rwa [hpp']
  have hfun : IsFunOn ZFSet.omega C_N.1 := by
    refine ⟨fun z hz ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨u, hu, Y, hEq, -⟩ := (hmem_CN ⟨z, hN.mem_trans hz C_N.2⟩).1 hz
      exact ⟨u.1, hu, Y.1, hEq⟩
    · let u : NOf S G := ⟨a, hN.mem_trans ha hωN⟩
      obtain ⟨Y, hY⟩ := hexSlice u
      refine ⟨Y.1, (hmem_CN ⟨ZFSet.pair a Y.1, hI.pair_mem h0N u.2 Y.2⟩).2 ⟨u, ha, Y, rfl, hY⟩,
        fun Y' hY'mem ↦ ?_⟩
      obtain ⟨u', -, Y'', heq, hY''⟩ :=
        (hmem_CN ⟨ZFSet.pair a Y', hN.mem_trans hY'mem C_N.2⟩).1 hY'mem
      obtain ⟨hau', hY'eq⟩ := ZFSet.pair_inj.1 heq
      have hu' : u' = u := Subtype.ext hau'.symm
      subst hu'
      exact hY'eq.trans (hslice_uniq u Y'' Y hY'' hY)
  refine ⟨C_N.1, C_N.2, hfun, fun n x ↦ ?_⟩
  have hnω : natZ n ∈ ZFSet.omega := mem_omega_iff.2 ⟨n, rfl⟩
  have hpair := pair_funApp_mem hfun hnω
  obtain ⟨u, -, Y, heq, hY⟩ :=
    (hmem_CN ⟨ZFSet.pair (natZ n) (funApp C_N.1 (natZ n)), hN.mem_trans hpair C_N.2⟩).1 hpair
  obtain ⟨hu, hfunY⟩ := ZFSet.pair_inj.1 heq
  rw [hfunY]
  constructor
  · intro hxY
    have hxN : x ∈ modelNOf S G := hN.mem_trans hxY Y.2
    obtain ⟨hxX, hψx⟩ := (hY ⟨x, hxN⟩).1 hxY
    exact ⟨hxX, (hψ n u ⟨x, hxN⟩ hxX hu.symm).1 hψx⟩
  · rintro ⟨hxX, hφ⟩
    have hxN : x ∈ modelNOf S G := hh.mem_N_of_mem_ipsX hN hxX
    exact (hY ⟨x, hxN⟩).2 ⟨hxX, (hψ n u ⟨x, hxN⟩ hxX hu.symm).2 hφ⟩

/-- **Field `sigma_complete` of `DefData`** for `hsCore`. -/
theorem hsDefData_sigma_complete (hS : HSHull2 S) (hG : IsGenericM S G) {α : Stage}
    (hα : StIn S α) {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h)
    (hσ : IsSigmaHilbN (modelNOf S G) h) {E : Finset ℕ} {b c : ℕ}
    (φ : Fml 1 (b + 1) c) (v : Fin b → HilbCompletion (modelNOf S G) h hh)
    (s : Fin c → StName α)
    (hv : ∀ i, v i ∈ level (VN := StName α) (GrH S α) (HSat S α) (vvalH hh) E)
    (hs : ∀ j, HSat S α (s j) ∧ Fixed (GrH S α) E (s j))
    (hne : ∀ n, ({x | x ∈ Set.range (embed hh) ∧
      φ.Holds (Set.range (embed hh)) ![n] (Fin.cons x v) (svalH hh ∘ s)}).Nonempty)
    (hdec : ∀ n, {x | x ∈ Set.range (embed hh) ∧
      φ.Holds (Set.range (embed hh)) ![n + 1] (Fin.cons x v) (svalH hh ∘ s)} ⊆
      {x | x ∈ Set.range (embed hh) ∧
      φ.Holds (Set.range (embed hh)) ![n] (Fin.cons x v) (svalH hh ∘ s)})
    (hcl : ∀ n, closure {x | x ∈ Set.range (embed hh) ∧
      φ.Holds (Set.range (embed hh)) ![n] (Fin.cons x v) (svalH hh ∘ s)} ∩ Set.range (embed hh) ⊆
      {x | x ∈ Set.range (embed hh) ∧
      φ.Holds (Set.range (embed hh)) ![n] (Fin.cons x v) (svalH hh ∘ s)})
    (hdiam : ∀ ε > 0, ∃ n, ∀ x ∈ {x | x ∈ Set.range (embed hh) ∧
      φ.Holds (Set.range (embed hh)) ![n] (Fin.cons x v) (svalH hh ∘ s)},
      ∀ y ∈ {x | x ∈ Set.range (embed hh) ∧
      φ.Holds (Set.range (embed hh)) ![n] (Fin.cons x v) (svalH hh ∘ s)}, ‖x - y‖ < ε) :
    ∃ z ∈ Set.range (embed hh), ∀ n, z ∈ {x | x ∈ Set.range (embed hh) ∧
      φ.Holds (Set.range (embed hh)) ![n] (Fin.cons x v) (svalH hh ∘ s)} := by
  let C : ℕ → Set (HilbCompletion (modelNOf S G) h hh) := fun n ↦
    {x | x ∈ Set.range (embed hh) ∧
      φ.Holds (Set.range (embed hh)) ![n] (Fin.cons x v) (svalH hh ∘ s)}
  choose vn _ _ _ vVec _ hvemb using fun i ↦ exists_vecNameH_of_mem_level hS hα hh (hv i)
  have hveq : embed hh ∘ vVec = v := funext hvemb
  let Ls : Fin c → ZFSet.{0} := fun j ↦ hval S G (s j)
  have hLsN : ∀ j, Ls j ∈ modelNOf S G := fun j ↦ by
    change hval S G (s j) ∈ modelNOf S G
    rw [hval_of_mem (hs j).1.1]
    exact val_coll_mem_modelNOf (hs j).1.2.1 (hs j).1.2.2.1
  have hseq : svalOf hh Ls = svalH hh ∘ s := by
    funext j
    simp only [Function.comp_apply, svalH_of_mem hh (hs j).1.1, svalOf, Ls]
  obtain ⟨C_N, hCN, hCfun, hCmem'⟩ := exists_seq_graph_mem_NH hS hG hh φ vVec Ls hLsN
  have hCmem : ∀ (n : ℕ) (x : ZFSet.{0}),
      x ∈ funApp C_N (natZ n) ↔ ∃ hx : x ∈ ipsX h, embed hh ⟨x, hx⟩ ∈ C n := by
    intro n x
    rw [hCmem' n x, hveq, hseq]
    refine exists_congr fun hx ↦ ?_
    simp only [C, Set.mem_ofPred_eq, Set.mem_range]
    exact ⟨fun hφ ↦ ⟨⟨⟨x, hx⟩, rfl⟩, hφ⟩, fun hφ ↦ hφ.2⟩
  obtain ⟨z, hzX, hzC⟩ := hσ.complete C_N hCN hCfun
    (fun n x hx ↦ ((hCmem n x).1 hx).1)
    (fun n ↦ by
      obtain ⟨u, ⟨y, rfl⟩, hu⟩ := hne n
      exact ⟨y.1, (hCmem n y.1).2 ⟨y.2, ⟨y, rfl⟩, hu⟩⟩)
    (fun n x hxX happrox ↦ by
      refine (hCmem n x).2 ⟨hxX, hcl n ⟨?_, ⟨⟨x, hxX⟩, rfl⟩⟩⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
      have hq : (0 : ℚ) < q := by exact_mod_cast hq0
      obtain ⟨y, hyC, hdist⟩ := happrox q hq
      obtain ⟨hyX, hyCn⟩ := (hCmem n y).1 hyC
      refine ⟨embed hh ⟨y, hyX⟩, hyCn, ?_⟩
      rw [dist_eq_norm]
      have hsq : ‖embed hh ⟨x, hxX⟩ - embed hh ⟨y, hyX⟩‖ ^ 2 < (q : ℝ) ^ 2 := by
        rwa [norm_sub_embed_sq hh ⟨x, hxX⟩ ⟨y, hyX⟩]
      exact ((sq_lt_sq₀ (norm_nonneg _) (le_of_lt hq0)).1 hsq).trans hqε)
    (fun n x hx ↦ by
      obtain ⟨hxX, hxC⟩ := (hCmem (n + 1) x).1 hx
      exact (hCmem n x).2 ⟨hxX, hdec n hxC⟩)
    (fun ε hε ↦ by
      have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
      obtain ⟨n, hn⟩ := hdiam (ε : ℝ) hεR
      refine ⟨n, fun x hx y hy ↦ ?_⟩
      obtain ⟨hxX, hxC⟩ := (hCmem n x).1 hx
      obtain ⟨hyX, hyC⟩ := (hCmem n y).1 hy
      rw [← norm_sub_embed_sq hh ⟨x, hxX⟩ ⟨y, hyX⟩]
      exact (sq_lt_sq₀ (norm_nonneg _) (le_of_lt hεR)).2 (hn _ hxC _ hyC))
  refine ⟨embed hh ⟨z, hzX⟩, ⟨⟨z, hzX⟩, rfl⟩, fun n ↦ ?_⟩
  obtain ⟨_, hzCn⟩ := (hCmem n z).1 (hzC n)
  exact hzCn

end SigmaComplete

end OnbCohen.HS
