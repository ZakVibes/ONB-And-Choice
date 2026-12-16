import OnbCohen.HS.StageDefSeq
import OnbCohen.Stage2

/-!
# The stage-`α` `DefData` instance over `hsCore` (Push H4c)

Instantiates Stage 2's `DefData` for `hsCore` (`HS/StageCore.lean`), builds `hsSystem`, and
applies Stage 1's `AssemblyData` theorems without `exists_level` to obtain `hs_exists_onb_stage`.

## Field-by-field summary
1. **`zero_mem_inN`, `add_mem_inN`, `smul_mem_inN`**: directly from `Hilbert/Completion.lean`
   (`zero_mem_range_embed`, `add_mem_range_embed`, `smul_gaussRat_mem_range_embed`).
2. **`sep`**: `sepName` of `trStd φ` over a `K_{E₀}`-fixed HS hull name `Ẋ` of `ipsX h`
   (`exists_ipsXNameH`), with parameter names `[Ḣ, ω̌, distPař, shiftPař, gqPař, invPař,
   s₀..s_{c-1}, v₀..v_{b-1}]`; fixation by `le_sym_sepName` + `HSat.fix_le_sym` +
   `fixed_GrH_of_fix_le`.
3. **`mem_level_of_singleton`**: `F3_le` on `![K, Ẋ]` with formula `u ∈ K ∧ u ∈ X` and subgroup
   `K_E = fix (lowLabels α ∪ {α} × E)`.
4. **`sigma_complete`**: `hsDefData_sigma_complete` (`HS/StageDefSeq.lean`).
5. **`exists_name_level`**: `L = fixedName (lowSuppSet α E) (oneName {Ẋ})`, which is HS with
   finite support `{α} × E` (`hs_fixedName_lowSuppSet`) and literally fixed by `K_E`.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Forcing.Named
open OnbCohen.Cohen OnbCohen.Hilbert

/-! ### Field 2: `sep` -/

section Sep

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

private lemma mem_fmlParams_omegaS : ZFSet.omega ∈ FmlParams := by simp [FmlParams]
private lemma mem_fmlParams_distParS : distPar ∈ FmlParams := by simp [FmlParams]
private lemma mem_fmlParams_shiftParS : shiftPar ∈ FmlParams := by simp [FmlParams]
private lemma mem_fmlParams_gqParS : gqPar ∈ FmlParams := by simp [FmlParams]
private lemma mem_fmlParams_invParS : invPar ∈ FmlParams := by simp [FmlParams]

/-- Parameter names `[Ḣ, ω̌, distPař, shiftPař, gqPař, invPař, s₀..s_{c-1}, vn₀..vn_{b-1}]`
matching `stdCtx 0 b c` (length `6 + c + 0 + b`). -/
private noncomputable def sepParamNamesH (hS : HSHull2 S) (Hd : S) {b c : ℕ}
    (s : Fin c → S) (vn : Fin b → S) : Fin (6 + c + 0 + b) → S := fun i ↦
  match hi : i.1 with
  | 0 => Hd
  | 1 => ⟨hsData.chk ZFSet.omega, chk_mem_hull S (hS.fmlParams_mem _ mem_fmlParams_omegaS)⟩
  | 2 => ⟨hsData.chk distPar, chk_mem_hull S (hS.fmlParams_mem _ mem_fmlParams_distParS)⟩
  | 3 => ⟨hsData.chk shiftPar, chk_mem_hull S (hS.fmlParams_mem _ mem_fmlParams_shiftParS)⟩
  | 4 => ⟨hsData.chk gqPar, chk_mem_hull S (hS.fmlParams_mem _ mem_fmlParams_gqParS)⟩
  | 5 => ⟨hsData.chk invPar, chk_mem_hull S (hS.fmlParams_mem _ mem_fmlParams_invParS)⟩
  | m + 6 =>
    if hm : m < c then s ⟨m, hm⟩
    else vn ⟨m - c, by have := i.isLt; omega⟩

/-- **Field `sep` of `DefData`** for `hsCore`. -/
theorem hsDefData_sep (hS : HSHull2 S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}}
    (hHd : Hd ∈ S ∧ hsData.IsName Hd ∧ hsData.HS Hd) (hHdv : hval S G Hd = h) {E₀ : Finset ℕ}
    (hE₀ : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E₀ : Set ℕ))) ≤ hsData.sym Hd)
    {E : Finset ℕ} {b c : ℕ} (hE : E₀ ⊆ E) (φ : Fml 0 (b + 1) c)
    (v : Fin b → HilbCompletion (modelNOf S G) h hh) (s : Fin c → StName α)
    (hv : ∀ i, v i ∈ level (VN := StName α) (GrH S α) (HSat S α) (vvalH hh) E)
    (hs : ∀ j, HSat S α (s j) ∧ Fixed (GrH S α) E (s j)) :
    ∃ K : StName α, HSat S α K ∧ Fixed (GrH S α) E K ∧
      svalH hh K = {x | x ∈ Set.range (embed hh) ∧
        φ.Holds (Set.range (embed hh)) ![] (Fin.cons x v) (svalH hh ∘ s)} := by
  obtain ⟨Xd, hXd, hXdv, hXdE₀⟩ := exists_ipsXNameH hG hh hHd hHdv hE₀
  choose vn hvn1 hvn2 hvnfix vVec hvval hvemb using
    fun i ↦ exists_vecNameH_of_mem_level hS hα hh (hv i)
  let sS : Fin c → S := fun j ↦ ⟨s j, (hs j).1.1⟩
  let ws : Fin (6 + c + 0 + b) → S := sepParamNamesH hS ⟨Hd, hHd.1⟩ sS vn
  have hws_hs : ∀ i, hsData.IsName (ws i).1 ∧ hsData.HS (ws i).1 := by
    intro i
    unfold ws sepParamNamesH
    split
    · exact hHd.2
    · exact ⟨hsData.isName_check _, hsData.hs_check _⟩
    · exact ⟨hsData.isName_check _, hsData.hs_check _⟩
    · exact ⟨hsData.isName_check _, hsData.hs_check _⟩
    · exact ⟨hsData.isName_check _, hsData.hs_check _⟩
    · exact ⟨hsData.isName_check _, hsData.hs_check _⟩
    · split_ifs
      · exact ⟨(hs _).1.2.1, (hs _).1.2.2.1⟩
      · exact ⟨hvn1 _, hvn2 _⟩
  have hws_fix : ∀ i,
      fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E : Set ℕ))) ≤ hsData.sym (ws i).1 := by
    intro i
    unfold ws sepParamNamesH
    split
    · exact le_trans (fix_low_union_anti hE) hE₀
    · exact le_sym_checkH _ _
    · exact le_sym_checkH _ _
    · exact le_sym_checkH _ _
    · exact le_sym_checkH _ _
    · exact le_sym_checkH _ _
    · split_ifs
      · exact fix_le_sym_of_fixed_GrH hS.toHSHull hα (hs _).1 (hs _).2
      · exact hvnfix _
  let K : StName α := hsData.sepName (trStd φ) (fun i ↦ (ws i).1) Xd
  have hKS : (K : ZFSet.{0}) ∈ S := sepName_mem_hull S (trStd φ) ws ⟨Xd, hXd.1⟩
  have hK1 : hsData.IsName (K : ZFSet.{0}) := isName_sepName hXd.2.1
  have hK2 : hsData.HS (K : ZFSet.{0}) := hs_sepName hXd.2.1 hXd.2.2 hws_hs
  have hKfix : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E : Set ℕ))) ≤
      hsData.sym (K : ZFSet.{0}) := by
    refine le_trans ?_ (le_sym_sepName hXd.2.1 fun i ↦ (hws_hs i).1)
    exact le_inf (le_trans (fix_low_union_anti hE) hXdE₀) (le_iInf hws_fix)
  refine ⟨K, hSat_of_fix_le ⟨hKS, hK1, hK2⟩ hKfix, fixed_GrH_of_fix_le hKfix, ?_⟩
  let w : Fin (6 + c + 0 + b) → NOf S G := fun i ↦
    ⟨val (GzOf S G) (coll S (ws i)).1, val_coll_mem_modelNOf (hws_hs i).1 (hws_hs i).2⟩
  have h0 : (w ⟨0, by omega⟩).1 = h := by
    change val (GzOf S G) (coll S ⟨Hd, hHd.1⟩).1 = h
    rw [← hval_of_mem hHd.1]; exact hHdv
  have h1 : (w ⟨1, by omega⟩).1 = ZFSet.omega :=
    val_coll_chk_fmlParamH hS hG mem_fmlParams_omegaS
  have h2 : (w ⟨2, by omega⟩).1 = distPar :=
    val_coll_chk_fmlParamH hS hG mem_fmlParams_distParS
  have h3 : (w ⟨3, by omega⟩).1 = shiftPar :=
    val_coll_chk_fmlParamH hS hG mem_fmlParams_shiftParS
  have h4 : (w ⟨4, by omega⟩).1 = gqPar :=
    val_coll_chk_fmlParamH hS hG mem_fmlParams_gqParS
  have h5 : (w ⟨5, by omega⟩).1 = invPar :=
    val_coll_chk_fmlParamH hS hG mem_fmlParams_invParS
  have hs_val : ∀ j : Fin c, (w ⟨6 + j.1, by omega⟩).1 = hval S G (s j) := fun j ↦ by
    have hj : j.1 < c := j.isLt
    have hwsj : ws ⟨6 + j.1, by omega⟩ = sS j := by
      rw [show (⟨6 + j.1, by omega⟩ : Fin (6 + c + 0 + b)) = ⟨j.1 + 6, by omega⟩ from
        Fin.ext (by dsimp; omega)]
      simp [ws, sepParamNamesH, hj]
    change val (GzOf S G) (coll S (ws ⟨6 + j.1, by omega⟩)).1 = hval S G (s j)
    rw [hwsj, hval_of_mem (hs j).1.1]
  have hv_val : ∀ i : Fin b, (w ⟨6 + c + 0 + i.1, by omega⟩).1 = (vVec i).1 := fun i ↦ by
    have hge : ¬ (c + i.1 < c) := by omega
    have hwsi : ws ⟨6 + c + 0 + i.1, by omega⟩ = vn i := by
      rw [show (⟨6 + c + 0 + i.1, by omega⟩ : Fin (6 + c + 0 + b)) = ⟨(c + i.1) + 6, by omega⟩ from
        Fin.ext (by dsimp; omega)]
      simp [ws, sepParamNamesH, hge]
    change val (GzOf S G) (coll S (ws ⟨6 + c + 0 + i.1, by omega⟩)).1 = (vVec i).1
    rw [hwsi]
    exact hvval i
  have hsnoc : ∀ (yN : NOf S G) (m : ℕ) (hm : m < 6 + c + 0 + b),
      (Fin.snoc (α := fun _ ↦ NOf S G) w yN ⟨m, by omega⟩).1 = (w ⟨m, hm⟩).1 := fun yN m hm ↦ by
    rw [show (⟨m, by omega⟩ : Fin (6 + c + 0 + b + 1)) = (⟨m, hm⟩ : Fin (6 + c + 0 + b)).castSucc
      from rfl, Fin.snoc_castSucc]
  have hveq : embed hh ∘ vVec = v := funext hvemb
  have hseq : svalOf hh (fun j ↦ hval S G (s j)) = svalH hh ∘ s := by
    funext j
    simp only [Function.comp_apply, svalH_of_mem hh (hs j).1.1, svalOf]
  have htr_iff : ∀ y : Vec h,
      (trStd φ).Realize default
        (Fin.snoc w ⟨y.1, hh.mem_N_of_mem_ipsX isTransitive_modelNOf y.2⟩) ↔
        φ.Holds (Set.range (embed hh)) ![] (Fin.cons (embed hh y) v) (svalH hh ∘ s) := by
    intro y
    let yN : NOf S G := ⟨y.1, hh.mem_N_of_mem_ipsX isTransitive_modelNOf y.2⟩
    have htr := realize_trStd isTransitive_modelNOf hh (insertClosed_modelNOfH hG) φ
      (Fin.snoc (α := fun _ ↦ NOf S G) w yN) ![] vVec y (fun j ↦ hval S G (s j))
      (by rw [hsnoc yN 0 (by omega)]; exact h0)
      (by rw [hsnoc yN 1 (by omega)]; exact h1)
      (by rw [hsnoc yN 2 (by omega)]; exact h2)
      (by rw [hsnoc yN 3 (by omega)]; exact h3)
      (by rw [hsnoc yN 4 (by omega)]; exact h4)
      (by rw [hsnoc yN 5 (by omega)]; exact h5)
      (fun j ↦ by rw [hsnoc yN (6 + j.1) (by omega)]; exact hs_val j)
      (fun k ↦ k.elim0)
      (fun i ↦ by rw [hsnoc yN (6 + c + 0 + i.1) (by omega)]; exact hv_val i)
      (by simp [yN])
    rwa [hveq, hseq] at htr
  have hXdv' : val (GzOf S G) (coll S ⟨Xd, hXd.1⟩).1 = ipsX h := by
    rw [← hval_of_mem hXd.1]; exact hXdv
  rw [svalH_of_mem hh hKS]
  ext x
  simp only [svalOf, Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨y, hyK, rfl⟩
    refine ⟨⟨y, rfl⟩, ?_⟩
    rw [hval_of_mem hKS] at hyK
    let yN : NOf S G := ⟨y.1, hh.mem_N_of_mem_ipsX isTransitive_modelNOf y.2⟩
    have hsep := (mem_val_sepName hG (trStd φ) ws hws_hs ⟨Xd, hXd.1⟩ hXd.2.1 hXd.2.2 w
      (fun _ ↦ rfl) yN).1 hyK
    exact (htr_iff y).1 hsep.2
  · rintro ⟨⟨y, rfl⟩, hφ⟩
    refine ⟨y, ?_, rfl⟩
    rw [hval_of_mem hKS]
    let yN : NOf S G := ⟨y.1, hh.mem_N_of_mem_ipsX isTransitive_modelNOf y.2⟩
    exact (mem_val_sepName hG (trStd φ) ws hws_hs ⟨Xd, hXd.1⟩ hXd.2.1 hXd.2.2 w
      (fun _ ↦ rfl) yN).2 ⟨hXdv'.symm ▸ y.2, (htr_iff y).2 hφ⟩

end Sep

/-! ### Field 3: `mem_level_of_singleton` -/

section Singleton

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- **Field `mem_level_of_singleton` of `DefData`** for `hsCore`.
Since `svalH K = {z}` determines `K^G ∩ X = {y}`, we apply `F3_le` to `![K, Ẋ]` with the formula
`u ∈ K ∧ u ∈ X` and subgroup `K_E = fix (lowLabels α ∪ {α} × E)`. -/
theorem hsDefData_mem_level_of_singleton (hS : HSHull2 S) (hG : IsGenericM S G) {α : Stage}
    (hα : StIn S α) {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}}
    (hHd : Hd ∈ S ∧ hsData.IsName Hd ∧ hsData.HS Hd) (hHdv : hval S G Hd = h) {E₀ : Finset ℕ}
    (hE₀ : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E₀ : Set ℕ))) ≤ hsData.sym Hd)
    {E : Finset ℕ} {K : StName α} {z : HilbCompletion (modelNOf S G) h hh} (hE : E₀ ⊆ E)
    (hK : HSat S α K) (hKfix : Fixed (GrH S α) E K) (hKval : svalH hh K = {z}) :
    z ∈ level (VN := StName α) (GrH S α) (HSat S α) (vvalH hh) E := by
  obtain ⟨Xd, hXd, hXdv, hXdE₀⟩ := exists_ipsXNameH hG hh hHd hHdv hE₀
  rw [svalH_of_mem hh hK.1] at hKval
  have hz_mem : z ∈ svalOf (SN := StName α) hh (hval S G) K := by
    rw [hKval]; exact Set.mem_singleton z
  obtain ⟨y₀, hy₀K, hy₀z⟩ := hz_mem
  let φ : Lset.BoundedFormula Empty 3 :=
    Term.mem (Forcing.bv Lset 2) (Forcing.bv Lset 0) ⊓
      Term.mem (Forcing.bv Lset 2) (Forcing.bv Lset 1)
  let KN : NOf S G := ⟨val (GzOf S G) (coll S ⟨K, hK.1⟩).1,
    val_coll_mem_modelNOf hK.2.1 hK.2.2.1⟩
  let XN : NOf S G := ⟨ipsX h, hh.ipsX_mem_N isTransitive_modelNOf⟩
  have huniq : ∀ u : NOf S G,
      φ.Realize default (Fin.snoc ![KN, XN] u) ↔
        u = ⟨y₀.1, hh.mem_N_of_mem_ipsX isTransitive_modelNOf y₀.2⟩ := by
    intro u
    have hmem : φ.Realize default (Fin.snoc ![KN, XN] u) ↔ u.1 ∈ KN.1 ∧ u.1 ∈ ipsX h := by
      simp [φ, Forcing.bv, XN]
    rw [hmem, Subtype.ext_iff]
    constructor
    · rintro ⟨huK, huX⟩
      have hu_mem : embed hh ⟨u.1, huX⟩ ∈ svalOf (SN := StName α) hh (hval S G) K :=
        ⟨⟨u.1, huX⟩, by rwa [hval_of_mem hK.1], rfl⟩
      rw [hKval, Set.mem_singleton_iff, ← hy₀z] at hu_mem
      have hvec : (⟨u.1, huX⟩ : Vec h) = y₀ := embed_injective hh hu_mem
      exact congrArg (fun v : Vec h ↦ v.1) hvec
    · intro hueq
      refine ⟨?_, hueq ▸ y₀.2⟩
      rw [hueq]
      change y₀.1 ∈ val (GzOf S G) (coll S ⟨K, hK.1⟩).1
      rwa [← hval_of_mem hK.1]
  have hKsym : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E : Set ℕ))) ≤
      hsData.sym (K : ZFSet.{0}) := fix_le_sym_of_fixed_GrH hS.toHSHull hα hK hKfix
  have hXdv' : ipsX h = val (GzOf S G) (coll S ⟨Xd, hXd.1⟩).1 := by
    rw [← hval_of_mem hXd.1, hXdv]
  obtain ⟨yN, hy1, hy2, hyval, hyfix⟩ := F3_le hG φ ![⟨K, hK.1⟩, ⟨Xd, hXd.1⟩]
    (fun i ↦ by fin_cases i; exacts [⟨hK.2.1, hK.2.2.1⟩, hXd.2]) ![KN, XN]
    (fun i ↦ by fin_cases i; exacts [rfl, hXdv'])
    ⟨y₀.1, hh.mem_N_of_mem_ipsX isTransitive_modelNOf y₀.2⟩ huniq
    (fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E : Set ℕ))))
    (fun i ↦ by fin_cases i; exacts [hKsym, le_trans (fix_low_union_anti hE) hXdE₀])
  refine ⟨(yN.1 : StName α), hSat_of_fix_le ⟨yN.2, hy1, hy2⟩ hyfix,
    fixed_GrH_of_fix_le hyfix, (vvalH_of_mem hh yN.2).trans ?_⟩
  have hv : hval S G yN.1 = y₀.1 := (hval_of_mem yN.2).trans hyval
  exact (vvalOf_eq_some_iff hh _ _ _).2 ⟨hv ▸ y₀.2, by rw [← hy₀z]; congr 1; exact Subtype.ext hv⟩

end Singleton

/-! ### Field 5: `exists_name_level` -/

section NameLevel

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- **Field `exists_name_level` of `DefData`** for `hsCore`.
With cutoff `ρ₀ = oneName {Ẋ}` and stabilizer code `lowSuppSet α E`, every compressed name
`compress x Ẋ` satisfies `nrk (compress x Ẋ) ≤ nrk Ẋ < nrk ρ₀`, so
`L = fixedName (lowSuppSet α E) ρ₀` captures every vector of level `E`; conversely `svalH`
intersects `L^G` with `ipsX h`. The name `L` is HS with finite support `{α} × E`
(`hs_fixedName_lowSuppSet`). -/
theorem hsDefData_exists_name_level (hS : HSHull2 S) (hG : IsGenericM S G) {α : Stage}
    (hα : StIn S α) {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}}
    (hHd : Hd ∈ S ∧ hsData.IsName Hd ∧ hsData.HS Hd) (hHdv : hval S G Hd = h) {E₀ : Finset ℕ}
    (hE₀ : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E₀ : Set ℕ))) ≤ hsData.sym Hd)
    {E : Finset ℕ} (_hE : E₀ ⊆ E) :
    ∃ L : StName α, HSat S α L ∧ Fixed (GrH S α) E L ∧
      svalH hh L = level (VN := StName α) (GrH S α) (HSat S α) (vvalH hh) E := by
  obtain ⟨Xd, hXd, hXdv, -⟩ := exists_ipsXNameH hG hh hHd hHdv hE₀
  let ρ₀ : ZFSet.{0} := hsData.oneName {Xd}
  have hρ₀S : ρ₀ ∈ S := oneName_mem_hull S (Hull.singleton_mem S hXd.1)
  have hXd_lt : nrk Xd < nrk ρ₀ :=
    nrk_lt_of_pair_mem (pair_mem_oneName (ZFSet.mem_singleton.2 rfl))
  have heS : lowSuppSet α E ∈ S := lowSuppSet_mem_hull hS.toHSHull hα E
  have hsg : hsData.sgOf (lowSuppSet α E) =
      fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E : Set ℕ))) := hsSg_lowSuppSet α E
  let L : StName α := hsData.fixedName (lowSuppSet α E) ρ₀
  have hLS : (L : ZFSet.{0}) ∈ S := fixedName_mem_hull S heS hρ₀S
  have hL1 : hsData.IsName (L : ZFSet.{0}) := isName_fixedName (lowSuppSet α E) ρ₀
  have hL2 : hsData.HS (L : ZFSet.{0}) := hs_fixedName_lowSuppSet α E ρ₀
  have hLfix : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E : Set ℕ))) ≤
      hsData.sym (L : ZFSet.{0}) := hsg ▸ le_sym_fixedName (lowSuppSet α E) ρ₀
  refine ⟨L, hSat_of_fix_le ⟨hLS, hL1, hL2⟩ hLfix, fixed_GrH_of_fix_le hLfix, ?_⟩
  rw [svalH_of_mem hh hLS]
  ext z
  simp only [svalOf, Set.mem_image, Set.mem_ofPred_eq, level]
  constructor
  · rintro ⟨y, hyL, rfl⟩
    rw [hval_of_mem hLS] at hyL
    obtain ⟨σ, hσfix, hyσ⟩ := (mem_val_fixedName hG heS hρ₀S y.1).1 hyL
    obtain ⟨hσresv, hσstab⟩ := mem_fixedSet.1 hσfix
    obtain ⟨hσ1, hσ2, -⟩ := mem_resv.1 hσresv
    have hσsym : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E : Set ℕ))) ≤ hsData.sym σ.1 :=
      fun π hπ ↦ (hsData.mem_sym π σ.1).2 (hσstab π (hsg.symm ▸ hπ))
    refine ⟨(σ.1 : StName α), hSat_of_fix_le ⟨σ.2, hσ1, hσ2⟩ hσsym,
      fixed_GrH_of_fix_le hσsym, (vvalH_of_mem hh σ.2).trans ?_⟩
    have hv : hval S G σ.1 = y.1 := (hval_of_mem σ.2).trans hyσ.symm
    exact (vvalOf_eq_some_iff hh _ _ _).2 ⟨hv ▸ y.2, by congr 1; exact Subtype.ext hv⟩
  · rintro ⟨x, hx, hxfix, hxv⟩
    obtain ⟨hxX, rfl⟩ := (vvalOf_eq_some_iff hh _ _ _).1 ((vvalH_of_mem hh hx.1).symm.trans hxv)
    have hx_in_Xd : val (GzOf S G) (coll S ⟨x, hx.1⟩).1 ∈
        val (GzOf S G) (coll S ⟨Xd, hXd.1⟩).1 := by
      rw [← hval_of_mem hXd.1, hXdv, ← hval_of_mem hx.1]; exact hxX
    have hx'S : hsData.compress (x : ZFSet.{0}) Xd ∈ S :=
      compress_mem_hull S ⟨x, hx.1⟩ ⟨Xd, hXd.1⟩
    obtain ⟨hx'1, hx'2, hx'sub, hsym, hx'val⟩ :=
      compress_spec hG ⟨x, hx.1⟩ ⟨Xd, hXd.1⟩ hx.2.1 hx.2.2.1 hXd.2.1 hXd.2.2 hx_in_Xd
    have hnrk_le : nrk (hsData.compress (x : ZFSet.{0}) Xd) ≤ nrk Xd :=
      nrk_le_iff.2 fun τ p hτp ↦ (mem_resv.1 (ZFSet.pair_mem_prod.1 (hx'sub hτp)).1).2.2
    have hx'resv : hsData.compress (x : ZFSet.{0}) Xd ∈ hsData.resv ρ₀ :=
      mem_resv.2 ⟨hx'1, hx'2, lt_of_le_of_lt hnrk_le hXd_lt⟩
    have hx'sym : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E : Set ℕ))) ≤
        hsData.sym (hsData.compress (x : ZFSet.{0}) Xd) :=
      le_trans (fix_le_sym_of_fixed_GrH hS.toHSHull hα hx hxfix) hsym
    have hx'fixed : hsData.compress (x : ZFSet.{0}) Xd ∈
        hsData.fixedSet (lowSuppSet α E) ρ₀ :=
      mem_fixedSet.2 ⟨hx'resv, fun π hπ ↦ (hsData.mem_sym π _).1 (hx'sym (hsg ▸ hπ))⟩
    refine ⟨⟨hval S G x, hxX⟩, ?_, rfl⟩
    change hval S G x ∈ hval S G L
    rw [hval_of_mem hLS, hval_of_mem hx.1]
    exact (mem_val_fixedName hG heS hρ₀S _).2 ⟨⟨_, hx'S⟩, hx'fixed, hx'val.symm⟩

end NameLevel

/-! ### The stage-`α` `DefData`, `SymmetricSystem`, and Stage 2 theorem -/

section DefDataInstance

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- **The stage-`α` `DefData`.** -/
theorem hsDefData (hS : HSHull2 S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}}
    (hHd : Hd ∈ S ∧ hsData.IsName Hd ∧ hsData.HS Hd) (hHdv : hval S G Hd = h) {E₀ : Finset ℕ}
    (hE₀ : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E₀ : Set ℕ))) ≤ hsData.sym Hd)
    (hσ : IsSigmaHilbN (modelNOf S G) h) :
    DefData (hsCore hS hG hα hh hHd hHdv hE₀) where
  zero_mem_inN := zero_mem_range_embed hh
  add_mem_inN hx hy := add_mem_range_embed hh hx hy
  smul_mem_inN p q {_} hx := smul_gaussRat_mem_range_embed hh p q hx
  sep hE φ v s hv hs := hsDefData_sep hS hG hα hh hHd hHdv hE₀ hE φ v s hv hs
  mem_level_of_singleton hE hK hKf hKv :=
    hsDefData_mem_level_of_singleton hS hG hα hh hHd hHdv hE₀ hE hK hKf hKv
  sigma_complete _ φ v s hv hs hne hdec hcl hdiam :=
    hsDefData_sigma_complete hS hG hα hh hσ φ v s hv hs hne hdec hcl hdiam
  exists_name_level hE := hsDefData_exists_name_level hS hG hα hh hHd hHdv hE₀ hE

/-- The stage-`α` `SymmetricSystem`. -/
noncomputable def hsSystem (hS : HSHull2 S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}}
    (hHd : Hd ∈ S ∧ hsData.IsName Hd ∧ hsData.HS Hd) (hHdv : hval S G Hd = h) {E₀ : Finset ℕ}
    (hE₀ : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E₀ : Set ℕ))) ≤ hsData.sym Hd)
    (hσ : IsSigmaHilbN (modelNOf S G) h) :
    SymmetricSystem (aAt hG hα) (HilbCompletion (modelNOf S G) h hh) E₀ (StName α) (StName α) :=
  (hsDefData hS hG hα hh hHd hHdv hE₀ hσ).toSystem

/-- **Stage 2's theorem at stage `α`, without `exists_level`:** from an `AssemblyData`, an
orthonormal named set whose closed span is the closed span of the union of the levels of
stage `α`. -/
theorem hs_exists_onb_stage (hS : HSHull2 S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}}
    (hHd : Hd ∈ S ∧ hsData.IsName Hd ∧ hsData.HS Hd) (hHdv : hval S G Hd = h) {E₀ : Finset ℕ}
    (hE₀ : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E₀ : Set ℕ))) ≤ hsData.sym Hd)
    (hσ : IsSigmaHilbN (modelNOf S G) h)
    (𝔄 : AssemblyData (hsSystem hS hG hα hh hHd hHdv hE₀ hσ)) :
    ∃ B ⊆ (hsCore hS hG hα hh hHd hHdv hE₀).inN,
      Orthonormal ℂ (Subtype.val : B → HilbCompletion (modelNOf S G) h hh) ∧
      (Submodule.span ℂ B).topologicalClosure =
        (Submodule.span ℂ {v | ∃ E, v ∈ level (hsCore hS hG hα hh hHd hHdv hE₀).Gr
          (hsCore hS hG hα hh hHd hHdv hE₀).vHS
          (hsCore hS hG hα hh hHd hHdv hE₀).vval E}).topologicalClosure ∧
      (hsCore hS hG hα hh hHd hHdv hE₀).Named B := by
  have hd : Dense (aAt hG hα) := dense_aAt hS.toHSHull hG hα
  obtain ⟨f, hfHS, hf⟩ := 𝔄.exists_listing
  exact ⟨𝔄.onbSet f, (AssemblyData.named_onbSet hfHS).subset_inN,
    AssemblyData.orthonormal_onbSet hd hf,
    AssemblyData.closure_span_onbSet_eq_closure_span_levels hd hf,
    AssemblyData.named_onbSet hfHS⟩

end DefDataInstance

end OnbCohen.HS
