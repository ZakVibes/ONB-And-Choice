import OnbCohen.Hilbert.CoreInstance
import OnbCohen.Hilbert.FmlTranslate
import OnbCohen.Forcing.Definability
import OnbCohen.Forcing.ModelZF

/-!
# Helpers and `sigma_complete` for Cohen's `DefData` (Stage 4, Push 27)

Shared helper lemmas for `Hilbert/DefInstance.lean` (`FmlParams` check names, fixed-vs-literal
support bridges, extracting vector names from `level`), together with Field 4 (`sigma_complete`)
of `DefData` for Cohen's basic model.

## Strategy for `sigma_complete`
Given an `Fml 1 (b + 1) c` formula `φ` and parameters at level `E`, we translate `φ` in the
layout `seqCtx b c` (`[h, ω, distPar, shiftPar, gqPar, invPar, L₀..L_{c-1}, v₁..v_b, n, x]`).
1. `NOf_separation` gives each slice `Y_u = {x ∈ X : ψ(w, u, x)} ∈ N`.
2. `NOf_collection` over `ω` with `isPairSliceBF` collects a bounding set `B ∈ N` containing
   every pair `(natZ n, Y_n)`.
3. `NOf_separation` on `B` with `inGraphBF` carves out the exact function graph
   `C_N ∈ N` with `IsFunOn ZFSet.omega C_N` (`exists_seq_graph_mem_N`).
4. The five BFK hypotheses of `IsSigmaHilbN.complete` decode via `norm_sub_embed_sq` and
   `exists_rat_btwn`, yielding a common point `z ∈ X` whose `embed hh` lies in every `C n`
   (`cohenDefData_sigma_complete`).
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen CohenAct

/-! ### Shared helpers for `DefInstance.lean` -/

section Helpers

/-- Check names are fixed by every subgroup `H`. -/
theorem le_sym_check (H : Subgroup (Perm ℕ)) (z : ZFSet.{0}) :
    H ≤ cohenData.sym (cohenData.chk z) := fun π _ ↦
  (cohenData.mem_sym π _).2 (cohenData.actName_check π z)

/-- `Fixed (GrS S) E σ` for an HS name `σ` gives literal `fix E ≤ sym σ`. -/
theorem fix_le_sym_of_fixed
    {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} (hS : CohenHull4 S)
    {E : Finset ℕ} {σ : ZFSet.{0}} (hσ : cohenData.HS σ) (hfix : Fixed (GrS S) E σ) :
    fix E ≤ cohenData.sym σ :=
  (fixed_GrS_iff_of_hs hS.toCohenHull3 hσ).1 fun π hπE hπG ↦ hfix π hπE hπG

/-- Literal `fix E ≤ sym σ` implies `Fixed (GrS S) E σ`. -/
theorem fixed_of_fix_le_sym
    {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}}
    {E : Finset ℕ} {σ : ZFSet.{0}} (h : fix E ≤ cohenData.sym σ) : Fixed (GrS S) E σ :=
  fun π hπE _ ↦ (cohenData.mem_sym π σ).1 (h hπE)

lemma mem_fmlParams_omega : ZFSet.omega ∈ FmlParams := by simp [FmlParams]
lemma mem_fmlParams_distPar : distPar ∈ FmlParams := by simp [FmlParams]
lemma mem_fmlParams_shiftPar : shiftPar ∈ FmlParams := by simp [FmlParams]
lemma mem_fmlParams_gqPar : gqPar ∈ FmlParams := by simp [FmlParams]
lemma mem_fmlParams_invPar : invPar ∈ FmlParams := by simp [FmlParams]

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- Check name of a `FmlParams` set `z` as an element of `S`, with value `z`. -/
theorem val_coll_chk_fmlParam (hS : CohenHull4 S) (hG : IsGenericM S G)
    {z : ZFSet.{0}} (hz : z ∈ FmlParams) :
    val (GzOf S G) (coll S ⟨cohenData.chk z, chk_mem_hull S (hS.fmlParams_mem z hz)⟩).1 = z := by
  rw [val_coll_chkOf hG ⟨z, hS.fmlParams_mem z hz⟩]
  exact collapse_fmlParams S hS.ratCut_mem hS.fmlParams_mem z hz

/-- Every `z ∈ FmlParams` lies in `modelNOf S G`. -/
theorem fmlParam_mem_modelNOf (hS : CohenHull4 S) (hG : IsGenericM S G)
    {z : ZFSet.{0}} (hz : z ∈ FmlParams) : z ∈ modelNOf S G := by
  rw [← val_coll_chk_fmlParam hS hG hz]
  exact val_coll_mem_modelNOf (cohenData.isName_check z) (cohenData.hs_check z)

/-- Extract a vector `Vec h` and HS hull name from membership in `cohenCore`'s level `S E`. -/
theorem exists_vecName_of_mem_level (hS : CohenHull4 S) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {E : Finset ℕ} {v : HilbCompletion (modelNOf S G) h hh}
    (hv : v ∈ level (GrS S) (HSin S) (vvalS hh) E) :
    ∃ (vn : S), cohenData.IsName vn.1 ∧ cohenData.HS vn.1 ∧ fix E ≤ cohenData.sym vn.1 ∧
      ∃ (y : Vec h), val (GzOf S G) (coll S vn).1 = y.1 ∧ embed hh y = v := by
  obtain ⟨x, hx, hxfix, hxv⟩ := hv
  rw [vvalS_of_mem hh hx.1] at hxv
  obtain ⟨hxX, hxe⟩ := (vvalOf_eq_some_iff hh _ x v).1 hxv
  have hval : val (GzOf S G) (coll S ⟨x, hx.1⟩).1 = valOf S G x := (valOf_of_mem hx.1).symm
  exact ⟨⟨x, hx.1⟩, hx.2.1, hx.2.2, fix_le_sym_of_fixed hS hx.2.2 hxfix,
    ⟨valOf S G x, hxX⟩, hval, hxe⟩

end Helpers

/-! ### Formulas for the ω-sequence graph in `N` -/

section SeqFormulas

/-- Context for `Fml 1 (b + 1) c` with `[h, ω, distPar, shiftPar, gqPar, invPar, L₀..L_{c-1},
v₁..v_b, n, x]`: the natural-number variable `n` is second-to-last and vector `0` (`x`) is last. -/
private def seqCtx (b c : ℕ) : FCtx 1 (b + 1) c (6 + c + b + 2) where
  sp := ⟨0, by omega⟩
  om := ⟨1, by omega⟩
  dP := ⟨2, by omega⟩
  sP := ⟨3, by omega⟩
  gP := ⟨4, by omega⟩
  iP := ⟨5, by omega⟩
  sv := fun j ↦ ⟨6 + j, by omega⟩
  nv := fun _ ↦ ⟨6 + c + b, by omega⟩
  vv := Fin.cons ⟨6 + c + b + 1, by omega⟩ fun i ↦ ⟨6 + c + i, by omega⟩

/-- Drop slot `k + 1` (`Y`) from `(w, u, Y, x)` to obtain `(w, u, x)`. -/
private def dropSlot (k : ℕ) : Fin (k + 2) → Fin (k + 3) := fun i ↦
  if h : i.1 < k + 1 then ⟨i.1, by omega⟩ else ⟨k + 2, by omega⟩

/-- `∀ x, x ∈ Y ↔ (x ∈ ipsX h ∧ ψ(w, u, x))` in variables `(w, u, Y)` (arity `k + 2`,
with `w 0 = h` assuming `k ≥ 1`). -/
private def isSliceBF {k : ℕ} (hk : 0 < k) (ψ : Lset.BoundedFormula Empty (k + 2)) :
    Lset.BoundedFormula Empty (k + 2) :=
  ∀' ((Term.mem (Forcing.bv Lset ⟨k + 2, by omega⟩) (Forcing.bv Lset ⟨k + 1, by omega⟩)).iff
    (reindex inXBF ![⟨0, by omega⟩, ⟨k + 2, by omega⟩] ⊓ reindex ψ (dropSlot k)))

/-- `∃ Y, p = (u, Y) ∧ isSliceBF ψ (w, u, Y)` in variables `(w, u, p)` (arity `k + 2`). -/
private def isPairSliceBF {k : ℕ} (hk : 0 < k) (ψ : Lset.BoundedFormula Empty (k + 2)) :
    Lset.BoundedFormula Empty (k + 2) :=
  ∃' (reindex isPairBF ![⟨k + 1, by omega⟩, ⟨k, by omega⟩, ⟨k + 2, by omega⟩] ⊓
    reindex (isSliceBF hk ψ) (dropSlot k))

/-- Swap slots `k` (`p`) and `k + 1` (`u`) in `(w, p, u)` to obtain `(w, u, p)`. -/
private def swapLastTwo (k : ℕ) : Fin (k + 2) → Fin (k + 2) := fun i ↦
  if h : i.1 < k then ⟨i.1, by omega⟩
  else if i.1 = k then ⟨k + 1, by omega⟩
  else ⟨k, by omega⟩

/-- `∃ u ∈ ω, isPairSliceBF ψ (w, u, p)` in variables `(w, p)` (arity `k + 1`, with `w 1 = ω`
assuming `1 < k`). -/
private def inGraphBF {k : ℕ} (hk : 1 < k) (ψ : Lset.BoundedFormula Empty (k + 2)) :
    Lset.BoundedFormula Empty (k + 1) :=
  ∃' (Term.mem (Forcing.bv Lset ⟨k + 1, by omega⟩) (Forcing.bv Lset ⟨1, by omega⟩) ⊓
    reindex (isPairSliceBF (by omega) ψ) (swapLastTwo k))

variable {N h : ZFSet.{0}}

private abbrev snoc1 {α : Type*} {n : ℕ} (w : Fin n → α) (a : α) : Fin (n + 1) → α :=
  Fin.snoc (α := fun _ ↦ α) w a

private lemma snoc_comp_dropSlot {α : Type*} {k : ℕ} (w : Fin k → α) (u y z : α) :
    snoc1 (snoc1 (snoc1 w u) y) z ∘ dropSlot k = snoc1 (snoc1 w u) z := by
  funext i
  have hiLt := i.isLt
  simp only [Function.comp_apply, dropSlot, snoc1]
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

private lemma snoc_comp_swapLastTwo {α : Type*} {k : ℕ} (w : Fin k → α) (p u : α) :
    snoc1 (snoc1 w p) u ∘ swapLastTwo k = snoc1 (snoc1 w u) p := by
  funext i
  have hiLt := i.isLt
  simp only [Function.comp_apply, swapLastTwo, snoc1]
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

private theorem realize_isSliceBF (hN : N.IsTransitive) (hh : IsIPS N h) {k : ℕ} (hk : 0 < k)
    (ψ : Lset.BoundedFormula Empty (k + 2)) (w : Fin k → {x // x ∈ N})
    (h0 : (w ⟨0, hk⟩).1 = h) (u Y : {x // x ∈ N}) :
    (letI := setStr N; (isSliceBF hk ψ).Realize default (snoc1 (snoc1 w u) Y)) ↔
      ∀ x : {x // x ∈ N}, x.1 ∈ Y.1 ↔
        x.1 ∈ ipsX h ∧ (letI := setStr N; ψ.Realize default (snoc1 (snoc1 w u) x)) := by
  let := setStr N
  have : SetStructure Lset {x // x ∈ N} (memN N) := Lset.setStructureOf _
  simp only [isSliceBF, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, realize_reindex, Forcing.Term.realize_mem, Forcing.bv,
    Term.realize_var, Sum.elim_inr, memN]
  refine forall_congr' fun x ↦ ?_
  change ((snoc1 (snoc1 (snoc1 w u) Y) x ⟨k + 2, by omega⟩).1 ∈
      (snoc1 (snoc1 (snoc1 w u) Y) x ⟨k + 1, by omega⟩).1 ↔
      inXBF.Realize default
        (snoc1 (snoc1 (snoc1 w u) Y) x ∘ ![⟨0, by omega⟩, ⟨k + 2, by omega⟩]) ∧
      ψ.Realize default (snoc1 (snoc1 (snoc1 w u) Y) x ∘ dropSlot k)) ↔ _
  rw [snoc_comp_dropSlot]
  have hY : snoc1 (snoc1 (snoc1 w u) Y) x ⟨k + 1, by omega⟩ = Y := by
    rw [show (⟨k + 1, by omega⟩ : Fin (k + 3)) = (Fin.last (k + 1)).castSucc from rfl,
      snoc1, Fin.snoc_castSucc, snoc1, Fin.snoc_last]
  have hx : snoc1 (snoc1 (snoc1 w u) Y) x ⟨k + 2, by omega⟩ = x := by
    rw [show (⟨k + 2, by omega⟩ : Fin (k + 3)) = Fin.last (k + 2) from rfl, snoc1, Fin.snoc_last]
  have hsp : (snoc1 (snoc1 (snoc1 w u) Y) x ⟨0, by omega⟩).1 = h := by
    rw [show (⟨0, by omega⟩ : Fin (k + 3)) = (((⟨0, hk⟩ : Fin k).castSucc).castSucc).castSucc
      from rfl, snoc1, Fin.snoc_castSucc, snoc1, Fin.snoc_castSucc, snoc1, Fin.snoc_castSucc, h0]
  have hin : inXBF.Realize default
      (snoc1 (snoc1 (snoc1 w u) Y) x ∘ ![⟨0, by omega⟩, ⟨k + 2, by omega⟩]) ↔
      x.1 ∈ ipsX h := by
    rw [realize_inXBF hN hh _ hsp]
    simp [hx]
  rw [hY, hx, hin]

private theorem realize_isPairSliceBF (hN : N.IsTransitive) (hh : IsIPS N h) {k : ℕ} (hk : 0 < k)
    (ψ : Lset.BoundedFormula Empty (k + 2)) (w : Fin k → {x // x ∈ N})
    (h0 : (w ⟨0, hk⟩).1 = h) (u p : {x // x ∈ N}) :
    (letI := setStr N; (isPairSliceBF hk ψ).Realize default (snoc1 (snoc1 w u) p)) ↔
      ∃ Y : {x // x ∈ N}, p.1 = ZFSet.pair u.1 Y.1 ∧
        ∀ x : {x // x ∈ N}, x.1 ∈ Y.1 ↔
          x.1 ∈ ipsX h ∧ (letI := setStr N; ψ.Realize default (snoc1 (snoc1 w u) x)) := by
  let := setStr N
  simp only [isPairSliceBF, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex,
    realize_isPairBF hN]
  refine exists_congr fun Y ↦ ?_
  change (snoc1 (snoc1 (snoc1 w u) p) Y ⟨k + 1, by omega⟩).1 =
      ZFSet.pair (snoc1 (snoc1 (snoc1 w u) p) Y ⟨k, by omega⟩).1
        (snoc1 (snoc1 (snoc1 w u) p) Y ⟨k + 2, by omega⟩).1 ∧
      (isSliceBF hk ψ).Realize default (snoc1 (snoc1 (snoc1 w u) p) Y ∘ dropSlot k) ↔ _
  rw [snoc_comp_dropSlot, realize_isSliceBF hN hh hk ψ w h0]
  have hp : snoc1 (snoc1 (snoc1 w u) p) Y ⟨k + 1, by omega⟩ = p := by
    rw [show (⟨k + 1, by omega⟩ : Fin (k + 3)) = (Fin.last (k + 1)).castSucc from rfl,
      snoc1, Fin.snoc_castSucc, snoc1, Fin.snoc_last]
  have hu : snoc1 (snoc1 (snoc1 w u) p) Y ⟨k, by omega⟩ = u := by
    rw [show (⟨k, by omega⟩ : Fin (k + 3)) = ((Fin.last k).castSucc).castSucc from rfl,
      snoc1, Fin.snoc_castSucc, snoc1, Fin.snoc_castSucc, snoc1, Fin.snoc_last]
  have hY : snoc1 (snoc1 (snoc1 w u) p) Y ⟨k + 2, by omega⟩ = Y := by
    rw [show (⟨k + 2, by omega⟩ : Fin (k + 3)) = Fin.last (k + 2) from rfl, snoc1, Fin.snoc_last]
  rw [hp, hu, hY]

private theorem realize_inGraphBF {k : ℕ} (hk : 1 < k)
    (ψ : Lset.BoundedFormula Empty (k + 2)) (w : Fin k → {x // x ∈ N})
    (h1 : (w ⟨1, hk⟩).1 = ZFSet.omega) (p : {x // x ∈ N}) :
    (letI := setStr N; (inGraphBF hk ψ).Realize default (snoc1 w p)) ↔
      ∃ u : {x // x ∈ N}, u.1 ∈ ZFSet.omega ∧
        (letI := setStr N; (isPairSliceBF (by omega) ψ).Realize default (snoc1 (snoc1 w u) p)) := by
  let := setStr N
  have : SetStructure Lset {x // x ∈ N} (memN N) := Lset.setStructureOf _
  simp only [inGraphBF, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex,
    Forcing.Term.realize_mem, Forcing.bv, Term.realize_var, Sum.elim_inr, memN]
  refine exists_congr fun u ↦ ?_
  change (snoc1 (snoc1 w p) u ⟨k + 1, by omega⟩).1 ∈ (snoc1 (snoc1 w p) u ⟨1, by omega⟩).1 ∧
      (isPairSliceBF (by omega) ψ).Realize default (snoc1 (snoc1 w p) u ∘ swapLastTwo k) ↔ _
  rw [snoc_comp_swapLastTwo]
  have hu : snoc1 (snoc1 w p) u ⟨k + 1, by omega⟩ = u := by
    rw [show (⟨k + 1, by omega⟩ : Fin (k + 2)) = Fin.last (k + 1) from rfl, snoc1, Fin.snoc_last]
  have hom : (snoc1 (snoc1 w p) u ⟨1, by omega⟩).1 = ZFSet.omega := by
    rw [show (⟨1, by omega⟩ : Fin (k + 2)) = ((⟨1, hk⟩ : Fin k).castSucc).castSucc from rfl,
      snoc1, Fin.snoc_castSucc, snoc1, Fin.snoc_castSucc, h1]
  rw [hu, hom]

end SeqFormulas

/-! ### Field 4: `sigma_complete` -/

section SigmaComplete

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- Build the `ω`-sequence graph `C_N ∈ N` for an `Fml 1 (b + 1) c`-defined family using
`NOf_separation` and `NOf_collection`. -/
theorem exists_seq_graph_mem_N (hS : CohenHull4 S) (hG : IsGenericM S G)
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
  have hI := insertClosed_modelNOf hG
  have hωN : ZFSet.omega ∈ modelNOf S G := fmlParam_mem_modelNOf hS hG mem_fmlParams_omega
  have h0N : (∅ : ZFSet.{0}) ∈ modelNOf S G :=
    hN.mem_trans (mem_omega_iff.2 ⟨0, rfl⟩) hωN
  let w : Fin k → NOf S G := fun i ↦
    match hi : i.1 with
    | 0 => ⟨h, hh.mem_N⟩
    | 1 => ⟨ZFSet.omega, hωN⟩
    | 2 => ⟨distPar, fmlParam_mem_modelNOf hS hG mem_fmlParams_distPar⟩
    | 3 => ⟨shiftPar, fmlParam_mem_modelNOf hS hG mem_fmlParams_shiftPar⟩
    | 4 => ⟨gqPar, fmlParam_mem_modelNOf hS hG mem_fmlParams_gqPar⟩
    | 5 => ⟨invPar, fmlParam_mem_modelNOf hS hG mem_fmlParams_invPar⟩
    | m + 6 =>
      if hm : m < c then ⟨Ls ⟨m, hm⟩, hLs _⟩
      else ⟨(vVec ⟨m - c, by have := i.isLt; omega⟩).1, hh.mem_N_of_mem_ipsX hN (vVec _).2⟩
  have hw0 : (w ⟨0, by omega⟩).1 = h := rfl
  have hw1 : (w ⟨1, hk⟩).1 = ZFSet.omega := rfl
  have hw2 : (w ⟨2, by omega⟩).1 = distPar := rfl
  have hw3 : (w ⟨3, by omega⟩).1 = shiftPar := rfl
  have hw4 : (w ⟨4, by omega⟩).1 = gqPar := rfl
  have hw5 : (w ⟨5, by omega⟩).1 = invPar := rfl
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
  let ψ : Lset.BoundedFormula Empty (k + 2) := trF φ (seqCtx b c)
  have hsnoc₂ : ∀ (u x : NOf S G) (m : ℕ) (hm : m < k),
      (snoc1 (snoc1 w u) x ⟨m, by omega⟩).1 = (w ⟨m, hm⟩).1 := fun u x m hm ↦ by
    rw [show (⟨m, by omega⟩ : Fin (k + 2)) = ((⟨m, hm⟩ : Fin k).castSucc).castSucc from rfl,
      snoc1, Fin.snoc_castSucc, snoc1, Fin.snoc_castSucc]
  have hψ : ∀ (n : ℕ) (u x : NOf S G) (hx : x.1 ∈ ipsX h), u.1 = natZ n →
      (ψ.Realize default (snoc1 (snoc1 w u) x) ↔
        φ.Holds (Set.range (embed hh)) ![n]
          (Fin.cons (embed hh ⟨x.1, hx⟩) (embed hh ∘ vVec)) (svalOf hh Ls)) := by
    intro n u x hx hu
    have hval : FVal (seqCtx b c) (snoc1 (snoc1 w u) x) h ![n]
        (Fin.cons ⟨x.1, hx⟩ vVec) Ls :=
      { sp := hsnoc₂ u x 0 (by omega)
        om := hsnoc₂ u x 1 hk
        dP := hsnoc₂ u x 2 (by omega)
        sP := hsnoc₂ u x 3 (by omega)
        gP := hsnoc₂ u x 4 (by omega)
        iP := hsnoc₂ u x 5 (by omega)
        nv := fun j ↦ by
          fin_cases j
          change (snoc1 (snoc1 w u) x (Fin.last k).castSucc).1 = natZ n
          rw [snoc1, Fin.snoc_castSucc, snoc1, Fin.snoc_last]; exact hu
        vv := Fin.cases (by
            change (snoc1 (snoc1 w u) x (Fin.last (k + 1))).1 = x.1
            rw [snoc1, Fin.snoc_last]) fun i ↦ by
          change (snoc1 (snoc1 w u) x ⟨6 + c + i.1, by omega⟩).1 = (vVec i).1
          rw [hsnoc₂ u x (6 + c + i.1) (by omega)]; exact hw_vv i
        sv := fun j ↦ by
          change (snoc1 (snoc1 w u) x ⟨6 + j.1, by omega⟩).1 = Ls j
          rw [hsnoc₂ u x (6 + j.1) (by omega)]; exact hw_sv j }
    rw [show ψ = trF φ (seqCtx b c) from rfl, realize_trF hN hh hI φ _ _ _ _ _ hval,
      Fin.comp_cons]
  have hexSlice : ∀ u : NOf S G, ∃ Y : NOf S G,
      ∀ x : NOf S G, x.1 ∈ Y.1 ↔ x.1 ∈ ipsX h ∧ ψ.Realize default (snoc1 (snoc1 w u) x) :=
    fun u ↦ (realize_separation (k + 1) ψ).1 (NOf_separation hG (k + 1) ψ) (snoc1 w u)
      ⟨ipsX h, hh.ipsX_mem_N hN⟩
  have hslice_uniq : ∀ u Y₁ Y₂ : NOf S G,
      (∀ x : NOf S G, x.1 ∈ Y₁.1 ↔ x.1 ∈ ipsX h ∧ ψ.Realize default (snoc1 (snoc1 w u) x)) →
      (∀ x : NOf S G, x.1 ∈ Y₂.1 ↔ x.1 ∈ ipsX h ∧ ψ.Realize default (snoc1 (snoc1 w u) x)) →
      Y₁.1 = Y₂.1 := by
    intro u Y₁ Y₂ hY₁ hY₂
    ext z
    constructor
    · intro hz
      exact (hY₂ ⟨z, hN.mem_trans hz Y₁.2⟩).2 ((hY₁ ⟨z, hN.mem_trans hz Y₁.2⟩).1 hz)
    · intro hz
      exact (hY₁ ⟨z, hN.mem_trans hz Y₂.2⟩).2 ((hY₂ ⟨z, hN.mem_trans hz Y₂.2⟩).1 hz)
  obtain ⟨B, hB⟩ := (realize_collection k (isPairSliceBF (by omega) ψ)).1
    (NOf_collection hG k (isPairSliceBF (by omega) ψ)) w ⟨ZFSet.omega, hωN⟩ fun u _ ↦ by
      obtain ⟨Y, hY⟩ := hexSlice u
      refine ⟨⟨ZFSet.pair u.1 Y.1, hI.pair_mem h0N u.2 Y.2⟩, ?_⟩
      exact (realize_isPairSliceBF hN hh (by omega) ψ w hw0 u _).2 ⟨Y, rfl, hY⟩
  obtain ⟨C_N, hCN⟩ := (realize_separation k (inGraphBF hk ψ)).1
    (NOf_separation hG k (inGraphBF hk ψ)) w B
  have hmem_CN : ∀ p : NOf S G, p.1 ∈ C_N.1 ↔
      ∃ u : NOf S G, u.1 ∈ ZFSet.omega ∧
        ∃ Y : NOf S G, p.1 = ZFSet.pair u.1 Y.1 ∧
          ∀ x : NOf S G, x.1 ∈ Y.1 ↔
            x.1 ∈ ipsX h ∧ ψ.Realize default (snoc1 (snoc1 w u) x) := by
    intro p
    rw [hCN p, realize_inGraphBF hk ψ w hw1 p]
    constructor
    · rintro ⟨-, u, hu, hps⟩
      exact ⟨u, hu, (realize_isPairSliceBF hN hh (by omega) ψ w hw0 u p).1 hps⟩
    · rintro ⟨u, hu, Y, hpY, hY⟩
      refine ⟨?_, u, hu, (realize_isPairSliceBF hN hh (by omega) ψ w hw0 u p).2 ⟨Y, hpY, hY⟩⟩
      obtain ⟨p', hp'B, hp's⟩ := hB u hu
      obtain ⟨Y', hp'Y', hY'⟩ := (realize_isPairSliceBF hN hh (by omega) ψ w hw0 u p').1 hp's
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

/-- **Field `sigma_complete` of `DefData`** for `cohenCore`. -/
theorem cohenDefData_sigma_complete (hS : CohenHull4 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) (hσ : IsSigmaHilbN (modelNOf S G) h) {E : Finset ℕ} {b c : ℕ}
    (φ : Fml 1 (b + 1) c) (v : Fin b → HilbCompletion (modelNOf S G) h hh)
    (s : Fin c → ZFSet.{0})
    (hv : ∀ i, v i ∈ level (GrS S) (HSin S) (vvalS hh) E)
    (hs : ∀ j, HSin S (s j) ∧ Fixed (GrS S) E (s j))
    (hne : ∀ n, ({x | x ∈ Set.range (embed hh) ∧
      φ.Holds (Set.range (embed hh)) ![n] (Fin.cons x v) (svalS hh ∘ s)}).Nonempty)
    (hdec : ∀ n, {x | x ∈ Set.range (embed hh) ∧
      φ.Holds (Set.range (embed hh)) ![n + 1] (Fin.cons x v) (svalS hh ∘ s)} ⊆
      {x | x ∈ Set.range (embed hh) ∧
      φ.Holds (Set.range (embed hh)) ![n] (Fin.cons x v) (svalS hh ∘ s)})
    (hcl : ∀ n, closure {x | x ∈ Set.range (embed hh) ∧
      φ.Holds (Set.range (embed hh)) ![n] (Fin.cons x v) (svalS hh ∘ s)} ∩ Set.range (embed hh) ⊆
      {x | x ∈ Set.range (embed hh) ∧
      φ.Holds (Set.range (embed hh)) ![n] (Fin.cons x v) (svalS hh ∘ s)})
    (hdiam : ∀ ε > 0, ∃ n, ∀ x ∈ {x | x ∈ Set.range (embed hh) ∧
      φ.Holds (Set.range (embed hh)) ![n] (Fin.cons x v) (svalS hh ∘ s)},
      ∀ y ∈ {x | x ∈ Set.range (embed hh) ∧
      φ.Holds (Set.range (embed hh)) ![n] (Fin.cons x v) (svalS hh ∘ s)}, ‖x - y‖ < ε) :
    ∃ z ∈ Set.range (embed hh), ∀ n, z ∈ {x | x ∈ Set.range (embed hh) ∧
      φ.Holds (Set.range (embed hh)) ![n] (Fin.cons x v) (svalS hh ∘ s)} := by
  let C : ℕ → Set (HilbCompletion (modelNOf S G) h hh) := fun n ↦
    {x | x ∈ Set.range (embed hh) ∧
      φ.Holds (Set.range (embed hh)) ![n] (Fin.cons x v) (svalS hh ∘ s)}
  choose vn _ _ _ vVec _ hvemb using fun i ↦ exists_vecName_of_mem_level hS hh (hv i)
  have hveq : embed hh ∘ vVec = v := funext hvemb
  let Ls : Fin c → ZFSet.{0} := fun j ↦ valOf S G (s j)
  have hLsN : ∀ j, Ls j ∈ modelNOf S G := fun j ↦ by
    change valOf S G (s j) ∈ modelNOf S G
    rw [valOf_of_mem (hs j).1.1]
    exact val_coll_mem_modelNOf (hs j).1.2.1 (hs j).1.2.2
  have hseq : svalOf hh Ls = svalS hh ∘ s := by
    funext j
    simp only [Function.comp_apply, svalS_of_mem hh (hs j).1.1, svalOf, Ls]
  obtain ⟨C_N, hCN, hCfun, hCmem'⟩ := exists_seq_graph_mem_N hS hG hh φ vVec Ls hLsN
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

end OnbCohen.Hilbert
