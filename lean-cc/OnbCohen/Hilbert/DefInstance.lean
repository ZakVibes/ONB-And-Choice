import OnbCohen.Hilbert.DefSeq
import OnbCohen.Stage2

/-!
# The `DefData` instance for Cohen's basic model (Stage 4, Push 27)

Design `stage4-design.md` §4 (`DefData` paragraph), §7 (audit O12 amendments **A1** cutoff,
**A2** `F3_le`, **A3** `le_sym_sepName`). Building on Push 26's `cohenCore`
(`Hilbert/CoreInstance.lean`) and `Hilbert/DefSeq.lean`, we instantiate Stage 2's `DefData` for:
* a countable elementary hull `S` with `CohenHull4 S`, a generic `G` (`IsGenericM S G`),
  `N = modelNOf S G`;
* a space `h ∈ N` with `hh : IsIPS N h` and `hσ : IsSigmaHilbN N h` (needed only by
  `sigma_complete`), an HS name `Ḣ ∈ S` with value `h` and `fix E₀ ≤ sym Ḣ`.

## Field-by-field summary
1. **`zero_mem_inN`, `add_mem_inN`, `smul_mem_inN`**: directly from `Hilbert/Completion.lean`
   (`zero_mem_range_embed`, `add_mem_range_embed`, `smul_gaussRat_mem_range_embed`).
2. **`sep`**: `sepName` of `trStd φ` over a `fix E₀`-fixed HS hull name `Ẋ` of `ipsX h`
   (`exists_ipsXName`, from `Ḣ` via `F3_le`), with parameter names `[Ḣ, ω̌, distPař, shiftPař,
   gqPař, invPař, s₀..s_{c-1}, v₀..v_{b-1}]`; fixation by `le_sym_sepName` +
   `fixed_GrS_iff_of_hs`, value by `mem_val_sepName` + `realize_trStd` + `insertClosed_modelNOf`.
3. **`mem_level_of_singleton` (O12 A2)**: `F3_le` on `![K, Ẋ]` with formula `u ∈ K ∧ u ∈ X`
   (since `svalS K = {z}` only says `K^G ∩ X = {y}`), subgroup `fix E`.
4. **`sigma_complete`**: `cohenDefData_sigma_complete` (`Hilbert/DefSeq.lean`).
5. **`exists_name_level` (O12 A1)**: `L = fixedName (finsetZ E) (oneName {Ẋ})`. Cutoff
   `ρ₀ = oneName {Ẋ}` gives `nrk (compress x Ẋ) ≤ nrk Ẋ < nrk ρ₀`, putting compressed names
   inside `resv ρ₀` and hence `fixedSet (finsetZ E) ρ₀`.

## Main results
* `exists_ipsXName`: a `fix E₀`-fixed HS hull name `Ẋ` of `ipsX h`.
* `cohenDefData`: `DefData (cohenCore hS hG hh hHd hHdv hE₀)`.
* `cohenSystem`: `(cohenDefData ...).toSystem`, the full Stage 1 `SymmetricSystem`.
* `cohenDefData_exists`: concrete `cohenHull4`/`genericG` existence for every `h` with
  `IsSigmaHilbN`.
* `cohen_exists_onb_of_assembly`: applies `exists_onb_named_of_defData` to Cohen's `N` given
  only `AssemblyData` and `Dense (aOf S G)` (discharging A1 via `closure_range_embed_eq_univ`).
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen CohenAct

/-! ### Carrier name `Ẋ` -/

section CarrierName

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- **Carrier name `Ẋ`:** from a `fix E₀`-fixed HS hull name `Ḣ` of `h`, `(F3)` (`F3_le`) yields
a `fix E₀`-fixed HS hull name `Ẋ ∈ S` whose value is `ipsX h`. -/
theorem exists_ipsXName (hG : IsGenericM S G) {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h)
    {Hd : ZFSet.{0}} (hHd : HSin S Hd)
    (hHdv : val (GzOf S G) (coll S ⟨Hd, hHd.1⟩).1 = h) {E₀ : Finset ℕ}
    (hE₀ : fix E₀ ≤ cohenData.sym Hd) :
    ∃ (Xd : ZFSet.{0}) (hXd : HSin S Xd),
      val (GzOf S G) (coll S ⟨Xd, hXd.1⟩).1 = ipsX h ∧ fix E₀ ≤ cohenData.sym Xd := by
  let φ : Lset.BoundedFormula Empty 2 := reindex ipsXBF ![1, 0]
  have huniq : ∀ z : NOf S G,
      φ.Realize default (Fin.snoc ![⟨h, hh.mem_N⟩] z) ↔
        z = ⟨ipsX h, hh.ipsX_mem_N isTransitive_modelNOf⟩ := by
    intro z
    rw [show φ = reindex ipsXBF ![1, 0] from rfl, realize_reindex,
      realize_ipsXBF isTransitive_modelNOf hh _ (by simp)]
    simp [Subtype.ext_iff]
  obtain ⟨yN, h1, h2, hval, hfix⟩ := F3_le hG φ ![⟨Hd, hHd.1⟩]
    (fun i ↦ by fin_cases i; exact hHd.2) ![⟨h, hh.mem_N⟩]
    (fun i ↦ by fin_cases i; exact hHdv.symm) ⟨ipsX h, hh.ipsX_mem_N isTransitive_modelNOf⟩
    huniq (fix E₀) (fun i ↦ by fin_cases i; exact hE₀)
  exact ⟨yN.1, ⟨yN.2, h1, h2⟩, hval, hfix⟩

end CarrierName

/-! ### Field 2: `sep` -/

section Sep

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- Parameter names `[Ḣ, ω̌, distPař, shiftPař, gqPař, invPař, s₀..s_{c-1}, vn₀..vn_{b-1}]`
matching `stdCtx 0 b c` (length `6 + c + 0 + b`). -/
private noncomputable def sepParamNames (hS : CohenHull4 S) (Hd : S) {b c : ℕ}
    (s : Fin c → S) (vn : Fin b → S) : Fin (6 + c + 0 + b) → S := fun i ↦
  match hi : i.1 with
  | 0 => Hd
  | 1 => ⟨cohenData.chk ZFSet.omega, chk_mem_hull S (hS.fmlParams_mem _ mem_fmlParams_omega)⟩
  | 2 => ⟨cohenData.chk distPar, chk_mem_hull S (hS.fmlParams_mem _ mem_fmlParams_distPar)⟩
  | 3 => ⟨cohenData.chk shiftPar, chk_mem_hull S (hS.fmlParams_mem _ mem_fmlParams_shiftPar)⟩
  | 4 => ⟨cohenData.chk gqPar, chk_mem_hull S (hS.fmlParams_mem _ mem_fmlParams_gqPar)⟩
  | 5 => ⟨cohenData.chk invPar, chk_mem_hull S (hS.fmlParams_mem _ mem_fmlParams_invPar)⟩
  | m + 6 =>
    if hm : m < c then s ⟨m, hm⟩
    else vn ⟨m - c, by have := i.isLt; omega⟩

/-- **Field `sep` of `DefData`** for `cohenCore`. -/
theorem cohenDefData_sep (hS : CohenHull4 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}} (hHd : HSin S Hd)
    (hHdv : val (GzOf S G) (coll S ⟨Hd, hHd.1⟩).1 = h) {E₀ : Finset ℕ}
    (hE₀ : fix E₀ ≤ cohenData.sym Hd) {E : Finset ℕ} {b c : ℕ} (hE : E₀ ⊆ E)
    (φ : Fml 0 (b + 1) c) (v : Fin b → HilbCompletion (modelNOf S G) h hh)
    (s : Fin c → ZFSet.{0})
    (hv : ∀ i, v i ∈ level (GrS S) (HSin S) (vvalS hh) E)
    (hs : ∀ j, HSin S (s j) ∧ Fixed (GrS S) E (s j)) :
    ∃ K, HSin S K ∧ Fixed (GrS S) E K ∧
      svalS hh K = {x | x ∈ Set.range (embed hh) ∧
        φ.Holds (Set.range (embed hh)) ![] (Fin.cons x v) (svalS hh ∘ s)} := by
  obtain ⟨Xd, hXd, hXdv, hXdE₀⟩ := exists_ipsXName hG hh hHd hHdv hE₀
  choose vn hvn1 hvn2 hvnfix vVec hvval hvemb using
    fun i ↦ exists_vecName_of_mem_level hS hh (hv i)
  let sS : Fin c → S := fun j ↦ ⟨s j, (hs j).1.1⟩
  let ws : Fin (6 + c + 0 + b) → S := sepParamNames hS ⟨Hd, hHd.1⟩ sS vn
  have hws_hs : ∀ i, cohenData.IsName (ws i).1 ∧ cohenData.HS (ws i).1 := by
    intro i
    unfold ws sepParamNames
    split
    · exact hHd.2
    · exact ⟨cohenData.isName_check _, cohenData.hs_check _⟩
    · exact ⟨cohenData.isName_check _, cohenData.hs_check _⟩
    · exact ⟨cohenData.isName_check _, cohenData.hs_check _⟩
    · exact ⟨cohenData.isName_check _, cohenData.hs_check _⟩
    · exact ⟨cohenData.isName_check _, cohenData.hs_check _⟩
    · split_ifs
      · exact (hs _).1.2
      · exact ⟨hvn1 _, hvn2 _⟩
  have hws_fix : ∀ i, fix E ≤ cohenData.sym (ws i).1 := by
    intro i
    unfold ws sepParamNames
    split
    · exact le_trans (fix_anti hE) hE₀
    · exact le_sym_check _ _
    · exact le_sym_check _ _
    · exact le_sym_check _ _
    · exact le_sym_check _ _
    · exact le_sym_check _ _
    · split_ifs
      · exact fix_le_sym_of_fixed hS (hs _).1.2.2 (hs _).2
      · exact hvnfix _
  let K : ZFSet.{0} := cohenData.sepName (trStd φ) (fun i ↦ (ws i).1) Xd
  have hKS : K ∈ S := sepName_mem_hull S (trStd φ) ws ⟨Xd, hXd.1⟩
  have hK1 : cohenData.IsName K := isName_sepName hXd.2.1
  have hK2 : cohenData.HS K := hs_sepName hXd.2.1 hXd.2.2 hws_hs
  have hKfix : fix E ≤ cohenData.sym K := by
    refine le_trans ?_ (le_sym_sepName hXd.2.1 fun i ↦ (hws_hs i).1)
    exact le_inf (le_trans (fix_anti hE) hXdE₀) (le_iInf hws_fix)
  refine ⟨K, ⟨hKS, hK1, hK2⟩, fixed_of_fix_le_sym hKfix, ?_⟩
  let w : Fin (6 + c + 0 + b) → NOf S G := fun i ↦
    ⟨val (GzOf S G) (coll S (ws i)).1, val_coll_mem_modelNOf (hws_hs i).1 (hws_hs i).2⟩
  have h0 : (w ⟨0, by omega⟩).1 = h := hHdv
  have h1 : (w ⟨1, by omega⟩).1 = ZFSet.omega :=
    val_coll_chk_fmlParam hS hG mem_fmlParams_omega
  have h2 : (w ⟨2, by omega⟩).1 = distPar :=
    val_coll_chk_fmlParam hS hG mem_fmlParams_distPar
  have h3 : (w ⟨3, by omega⟩).1 = shiftPar :=
    val_coll_chk_fmlParam hS hG mem_fmlParams_shiftPar
  have h4 : (w ⟨4, by omega⟩).1 = gqPar :=
    val_coll_chk_fmlParam hS hG mem_fmlParams_gqPar
  have h5 : (w ⟨5, by omega⟩).1 = invPar :=
    val_coll_chk_fmlParam hS hG mem_fmlParams_invPar
  have hs_val : ∀ j : Fin c, (w ⟨6 + j.1, by omega⟩).1 = valOf S G (s j) := fun j ↦ by
    have hj : j.1 < c := j.isLt
    have hwsj : ws ⟨6 + j.1, by omega⟩ = sS j := by
      rw [show (⟨6 + j.1, by omega⟩ : Fin (6 + c + 0 + b)) = ⟨j.1 + 6, by omega⟩ from
        Fin.ext (by dsimp; omega)]
      simp [ws, sepParamNames, hj]
    change val (GzOf S G) (coll S (ws ⟨6 + j.1, by omega⟩)).1 = valOf S G (s j)
    rw [hwsj, valOf_of_mem (hs j).1.1]
  have hv_val : ∀ i : Fin b, (w ⟨6 + c + 0 + i.1, by omega⟩).1 = (vVec i).1 := fun i ↦ by
    have hge : ¬ (c + i.1 < c) := by omega
    have hwsi : ws ⟨6 + c + 0 + i.1, by omega⟩ = vn i := by
      rw [show (⟨6 + c + 0 + i.1, by omega⟩ : Fin (6 + c + 0 + b)) = ⟨(c + i.1) + 6, by omega⟩ from
        Fin.ext (by dsimp; omega)]
      simp [ws, sepParamNames, hge]
    change val (GzOf S G) (coll S (ws ⟨6 + c + 0 + i.1, by omega⟩)).1 = (vVec i).1
    rw [hwsi]
    exact hvval i
  have hsnoc : ∀ (yN : NOf S G) (m : ℕ) (hm : m < 6 + c + 0 + b),
      (Fin.snoc (α := fun _ ↦ NOf S G) w yN ⟨m, by omega⟩).1 = (w ⟨m, hm⟩).1 := fun yN m hm ↦ by
    rw [show (⟨m, by omega⟩ : Fin (6 + c + 0 + b + 1)) = (⟨m, hm⟩ : Fin (6 + c + 0 + b)).castSucc
      from rfl, Fin.snoc_castSucc]
  have hveq : embed hh ∘ vVec = v := funext hvemb
  have hseq : svalOf hh (fun j ↦ valOf S G (s j)) = svalS hh ∘ s := by
    funext j
    simp only [Function.comp_apply, svalS_of_mem hh (hs j).1.1, svalOf]
  have htr_iff : ∀ y : Vec h,
      (trStd φ).Realize default
        (Fin.snoc w ⟨y.1, hh.mem_N_of_mem_ipsX isTransitive_modelNOf y.2⟩) ↔
        φ.Holds (Set.range (embed hh)) ![] (Fin.cons (embed hh y) v) (svalS hh ∘ s) := by
    intro y
    let yN : NOf S G := ⟨y.1, hh.mem_N_of_mem_ipsX isTransitive_modelNOf y.2⟩
    have htr := realize_trStd isTransitive_modelNOf hh (insertClosed_modelNOf hG) φ
      (Fin.snoc (α := fun _ ↦ NOf S G) w yN) ![] vVec y (fun j ↦ valOf S G (s j))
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
  rw [svalS_of_mem hh hKS]
  ext x
  simp only [svalOf, Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
  constructor
  · rintro ⟨y, hyK, rfl⟩
    refine ⟨⟨y, rfl⟩, ?_⟩
    rw [valOf_of_mem hKS] at hyK
    let yN : NOf S G := ⟨y.1, hh.mem_N_of_mem_ipsX isTransitive_modelNOf y.2⟩
    have hsep := (mem_val_sepName hG (trStd φ) ws hws_hs ⟨Xd, hXd.1⟩ hXd.2.1 hXd.2.2 w
      (fun _ ↦ rfl) yN).1 hyK
    exact (htr_iff y).1 hsep.2
  · rintro ⟨⟨y, rfl⟩, hφ⟩
    refine ⟨y, ?_, rfl⟩
    rw [valOf_of_mem hKS]
    let yN : NOf S G := ⟨y.1, hh.mem_N_of_mem_ipsX isTransitive_modelNOf y.2⟩
    exact (mem_val_sepName hG (trStd φ) ws hws_hs ⟨Xd, hXd.1⟩ hXd.2.1 hXd.2.2 w
      (fun _ ↦ rfl) yN).2 ⟨hXdv.symm ▸ y.2, (htr_iff y).2 hφ⟩

end Sep

/-! ### Field 3: `mem_level_of_singleton` (O12 A2) -/

section Singleton

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- **Field `mem_level_of_singleton` of `DefData`** (audit O12, amendment A2).
Since `svalS K = {z}` only determines `K^G ∩ X = {y}` (not `K^G = {y}`), we apply `F3_le`
to `![K, Ẋ]` with the formula `u ∈ K ∧ u ∈ X` and subgroup `fix E`. -/
theorem cohenDefData_mem_level_of_singleton (hS : CohenHull4 S) (hG : IsGenericM S G)
    {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}} (hHd : HSin S Hd)
    (hHdv : val (GzOf S G) (coll S ⟨Hd, hHd.1⟩).1 = h) {E₀ : Finset ℕ}
    (hE₀ : fix E₀ ≤ cohenData.sym Hd) {E : Finset ℕ} {K : ZFSet.{0}}
    {z : HilbCompletion (modelNOf S G) h hh} (hE : E₀ ⊆ E) (hK : HSin S K)
    (hKfix : Fixed (GrS S) E K) (hKval : svalS hh K = {z}) :
    z ∈ level (GrS S) (HSin S) (vvalS hh) E := by
  obtain ⟨Xd, hXd, hXdv, hXdE₀⟩ := exists_ipsXName hG hh hHd hHdv hE₀
  rw [svalS_of_mem hh hK.1] at hKval
  have hz_mem : z ∈ svalOf hh (valOf S G) K := by rw [hKval]; exact Set.mem_singleton z
  obtain ⟨y₀, hy₀K, hy₀z⟩ := hz_mem
  let φ : Lset.BoundedFormula Empty 3 :=
    Term.mem (Forcing.bv Lset 2) (Forcing.bv Lset 0) ⊓
      Term.mem (Forcing.bv Lset 2) (Forcing.bv Lset 1)
  let KN : NOf S G := ⟨val (GzOf S G) (coll S ⟨K, hK.1⟩).1,
    val_coll_mem_modelNOf hK.2.1 hK.2.2⟩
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
      have hu_mem : embed hh ⟨u.1, huX⟩ ∈ svalOf hh (valOf S G) K :=
        ⟨⟨u.1, huX⟩, by rwa [valOf_of_mem hK.1], rfl⟩
      rw [hKval, Set.mem_singleton_iff, ← hy₀z] at hu_mem
      have hvec : (⟨u.1, huX⟩ : Vec h) = y₀ := embed_injective hh hu_mem
      exact congrArg (fun v : Vec h ↦ v.1) hvec
    · intro hueq
      refine ⟨?_, hueq ▸ y₀.2⟩
      rw [hueq]
      change y₀.1 ∈ val (GzOf S G) (coll S ⟨K, hK.1⟩).1
      rwa [← valOf_of_mem hK.1]
  have hKsym : fix E ≤ cohenData.sym K := fix_le_sym_of_fixed hS hK.2.2 hKfix
  obtain ⟨yN, hy1, hy2, hyval, hyfix⟩ := F3_le hG φ ![⟨K, hK.1⟩, ⟨Xd, hXd.1⟩]
    (fun i ↦ by fin_cases i; exacts [hK.2, hXd.2]) ![KN, XN]
    (fun i ↦ by fin_cases i; exacts [rfl, hXdv.symm])
    ⟨y₀.1, hh.mem_N_of_mem_ipsX isTransitive_modelNOf y₀.2⟩ huniq (fix E)
    (fun i ↦ by fin_cases i; exacts [hKsym, le_trans (fix_anti hE) hXdE₀])
  refine ⟨yN.1, ⟨yN.2, hy1, hy2⟩, fixed_of_fix_le_sym hyfix, ?_⟩
  rw [vvalS_of_mem hh yN.2]
  have hv : valOf S G yN.1 = y₀.1 := by rw [valOf_of_mem yN.2]; exact hyval
  exact (vvalOf_eq_some_iff hh _ _ _).2 ⟨hv ▸ y₀.2, by rw [← hy₀z]; congr 1; exact Subtype.ext hv⟩

end Singleton

/-! ### Field 5: `exists_name_level` (O12 A1) -/

section NameLevel

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- **Field `exists_name_level` of `DefData`** (audit O12, amendment A1).
With cutoff `ρ₀ = oneName {Ẋ}`, every compressed name `compress x Ẋ` satisfies
`nrk (compress x Ẋ) ≤ nrk Ẋ < nrk ρ₀`, so `L = fixedName (finsetZ E) ρ₀` captures every
vector of `S E`; conversely, `svalS` intersects `L^G` with `ipsX h`, giving `svalS L = S E`. -/
theorem cohenDefData_exists_name_level (hS : CohenHull4 S) (hG : IsGenericM S G)
    {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}} (hHd : HSin S Hd)
    (hHdv : val (GzOf S G) (coll S ⟨Hd, hHd.1⟩).1 = h) {E₀ : Finset ℕ}
    (hE₀ : fix E₀ ≤ cohenData.sym Hd) {E : Finset ℕ} (_hE : E₀ ⊆ E) :
    ∃ L, HSin S L ∧ Fixed (GrS S) E L ∧ svalS hh L = level (GrS S) (HSin S) (vvalS hh) E := by
  obtain ⟨Xd, hXd, hXdv, -⟩ := exists_ipsXName hG hh hHd hHdv hE₀
  let ρ₀ : ZFSet.{0} := cohenData.oneName {Xd}
  have hρ₀S : ρ₀ ∈ S := oneName_mem_hull S (Hull.singleton_mem S hXd.1)
  have hXd_lt : nrk Xd < nrk ρ₀ :=
    nrk_lt_of_pair_mem (pair_mem_oneName (ZFSet.mem_singleton.2 rfl))
  have heS : finsetZ E ∈ S := finsetZ_mem_hull S E
  have hsg : cohenData.sgOf (finsetZ E) = fix E := cohenSg_finsetZ E
  let L : ZFSet.{0} := cohenData.fixedName (finsetZ E) ρ₀
  have hLS : L ∈ S := fixedName_mem_hull S heS hρ₀S
  have hL1 : cohenData.IsName L := isName_fixedName (finsetZ E) ρ₀
  have hL2 : cohenData.HS L := hs_fixedName (hsg.symm ▸ mem_cohenData_F.2 ⟨E, le_rfl⟩) ρ₀
  have hLfix : fix E ≤ cohenData.sym L := hsg ▸ le_sym_fixedName (finsetZ E) ρ₀
  refine ⟨L, ⟨hLS, hL1, hL2⟩, fixed_of_fix_le_sym hLfix, ?_⟩
  rw [svalS_of_mem hh hLS]
  ext z
  simp only [svalOf, Set.mem_image, Set.mem_ofPred_eq, level]
  constructor
  · rintro ⟨y, hyL, rfl⟩
    rw [valOf_of_mem hLS] at hyL
    obtain ⟨σ, hσfix, hyσ⟩ := (mem_val_fixedName hG heS hρ₀S y.1).1 hyL
    obtain ⟨hσresv, hσstab⟩ := mem_fixedSet.1 hσfix
    obtain ⟨hσ1, hσ2, -⟩ := mem_resv.1 hσresv
    have hσsym : fix E ≤ cohenData.sym σ.1 := fun π hπ ↦
      (cohenData.mem_sym π σ.1).2 (hσstab π (hsg.symm ▸ hπ))
    refine ⟨σ.1, ⟨σ.2, hσ1, hσ2⟩, fixed_of_fix_le_sym hσsym, ?_⟩
    rw [vvalS_of_mem hh σ.2]
    have hv : valOf S G σ.1 = y.1 := by rw [valOf_of_mem σ.2]; exact hyσ.symm
    exact (vvalOf_eq_some_iff hh _ _ _).2 ⟨hv ▸ y.2, by congr 1; exact Subtype.ext hv⟩
  · rintro ⟨x, hx, hxfix, hxv⟩
    rw [vvalS_of_mem hh hx.1] at hxv
    obtain ⟨hxX, rfl⟩ := (vvalOf_eq_some_iff hh _ _ _).1 hxv
    have hx_in_Xd : val (GzOf S G) (coll S ⟨x, hx.1⟩).1 ∈
        val (GzOf S G) (coll S ⟨Xd, hXd.1⟩).1 := by
      rw [hXdv, ← valOf_of_mem hx.1]; exact hxX
    have hx'S : cohenData.compress x Xd ∈ S := compress_mem_hull S ⟨x, hx.1⟩ ⟨Xd, hXd.1⟩
    obtain ⟨hx'1, hx'2, hx'sub, hsym, hx'val⟩ :=
      compress_spec hG ⟨x, hx.1⟩ ⟨Xd, hXd.1⟩ hx.2.1 hx.2.2 hXd.2.1 hXd.2.2 hx_in_Xd
    have hnrk_le : nrk (cohenData.compress x Xd) ≤ nrk Xd :=
      nrk_le_iff.2 fun τ p hτp ↦ (mem_resv.1 (ZFSet.pair_mem_prod.1 (hx'sub hτp)).1).2.2
    have hx'resv : cohenData.compress x Xd ∈ cohenData.resv ρ₀ :=
      mem_resv.2 ⟨hx'1, hx'2, lt_of_le_of_lt hnrk_le hXd_lt⟩
    have hx'sym : fix E ≤ cohenData.sym (cohenData.compress x Xd) :=
      le_trans (fix_le_sym_of_fixed hS hx.2.2 hxfix) hsym
    have hx'fixed : cohenData.compress x Xd ∈ cohenData.fixedSet (finsetZ E) ρ₀ :=
      mem_fixedSet.2 ⟨hx'resv, fun π hπ ↦ (cohenData.mem_sym π _).1 (hx'sym (hsg ▸ hπ))⟩
    refine ⟨⟨valOf S G x, hxX⟩, ?_, rfl⟩
    change valOf S G x ∈ valOf S G L
    rw [valOf_of_mem hLS, valOf_of_mem hx.1]
    exact (mem_val_fixedName hG heS hρ₀S _).2 ⟨⟨_, hx'S⟩, hx'fixed, hx'val.symm⟩

end NameLevel

/-! ### The `DefData` instance, `SymmetricSystem`, and concrete-hull packaging -/

section DefDataInstance

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- **The `DefData` instance for Cohen's basic model** (Push 27), for any countable elementary
hull `S` satisfying `CohenHull4 S`, generic `G`, space `h ∈ N` with `IsSigmaHilbN N h`, and
`fix E₀`-fixed HS hull name `Ḣ` of `h`. -/
theorem cohenDefData (hS : CohenHull4 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}} (hHd : HSin S Hd)
    (hHdv : val (GzOf S G) (coll S ⟨Hd, hHd.1⟩).1 = h) {E₀ : Finset ℕ}
    (hE₀ : fix E₀ ≤ cohenData.sym Hd) (hσ : IsSigmaHilbN (modelNOf S G) h) :
    DefData (cohenCore hS hG hh hHd hHdv hE₀) where
  zero_mem_inN := zero_mem_range_embed hh
  add_mem_inN hx hy := add_mem_range_embed hh hx hy
  smul_mem_inN p q {_} hx := smul_gaussRat_mem_range_embed hh p q hx
  sep hE φ v s hv hs := cohenDefData_sep hS hG hh hHd hHdv hE₀ hE φ v s hv hs
  mem_level_of_singleton hE hK hKf hKv :=
    cohenDefData_mem_level_of_singleton hS hG hh hHd hHdv hE₀ hE hK hKf hKv
  sigma_complete _ φ v s hv hs hne hdec hcl hdiam :=
    cohenDefData_sigma_complete hS hG hh hσ φ v s hv hs hne hdec hcl hdiam
  exists_name_level hE := cohenDefData_exists_name_level hS hG hh hHd hHdv hE₀ hE

/-- **The Stage 1 `SymmetricSystem` for Cohen's model**, obtained by combining `cohenCore`
(Push 26) and `cohenDefData` (Push 27) via Stage 2's `DefData.toSystem`. -/
noncomputable def cohenSystem (hS : CohenHull4 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}} (hHd : HSin S Hd)
    (hHdv : val (GzOf S G) (coll S ⟨Hd, hHd.1⟩).1 = h) {E₀ : Finset ℕ}
    (hE₀ : fix E₀ ≤ cohenData.sym Hd) (hσ : IsSigmaHilbN (modelNOf S G) h) :
    SymmetricSystem (aOf S G) (HilbCompletion (modelNOf S G) h hh) E₀ ZFSet.{0} ZFSet.{0} :=
  (cohenDefData hS hG hh hHd hHdv hE₀ hσ).toSystem

/-- **Stage 2's main theorem applied to Cohen's `N`**, discharging A1 via
`closure_range_embed_eq_univ`: only `AssemblyData` (Pushes 28–29) and `Dense (aOf S G)` remain. -/
theorem cohen_exists_onb_of_assembly (hS : CohenHull4 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}} (hHd : HSin S Hd)
    (hHdv : val (GzOf S G) (coll S ⟨Hd, hHd.1⟩).1 = h) {E₀ : Finset ℕ}
    (hE₀ : fix E₀ ≤ cohenData.sym Hd) (hσ : IsSigmaHilbN (modelNOf S G) h)
    (𝔄 : AssemblyData (cohenSystem hS hG hh hHd hHdv hE₀ hσ))
    (hd : Dense (aOf S G)) :
    ∃ B ⊆ (cohenCore hS hG hh hHd hHdv hE₀).inN,
      Orthonormal ℂ (Subtype.val : B → HilbCompletion (modelNOf S G) h hh) ∧
      (Submodule.span ℂ B).topologicalClosure = ⊤ ∧
      (cohenCore hS hG hh hHd hHdv hE₀).Named B :=
  exists_onb_named_of_defData (cohenDefData hS hG hh hHd hHdv hE₀ hσ) 𝔄 hd
    (closure_range_embed_eq_univ hh) (cohenCore_exists_level hS hG hh hHd hHdv hE₀)

end DefDataInstance

/-- **Push 27, packaged for the concrete hull.** For `S = cohenHull4`, `G = genericG S`,
`N = modelNOf S G` and every `h ∈ N` with `IsSigmaHilbN N h`, there exist a space name `Ḣ`,
finite support `E₀`, a `SymmetricCore`, and a `DefData` instance (hence a `SymmetricSystem`). -/
theorem cohenDefData_exists {h : ZFSet.{0}}
    (hσ : IsSigmaHilbN (modelNOf cohenHull4 (genericG cohenHull4)) h) :
    ∃ (Hd : ZFSet.{0}) (E₀ : Finset ℕ)
      (𝔠 : SymmetricCore (aOf cohenHull4 (genericG cohenHull4))
        (HilbCompletion (modelNOf cohenHull4 (genericG cohenHull4)) h hσ.isIPS) E₀
        ZFSet.{0} ZFSet.{0}),
      DefData 𝔠 ∧ 𝔠.Gr = GrS cohenHull4 ∧ 𝔠.inN = Set.range (embed hσ.isIPS) ∧
        𝔠.Forces = ForcesC Hd := by
  obtain ⟨Hd, hHd, hv, E₀, hE₀⟩ := exists_spaceName hσ.isIPS.mem_N
  exact ⟨Hd, E₀, cohenCore cohenHull4_spec (isGenericM_genericG _) hσ.isIPS hHd hv hE₀,
    cohenDefData cohenHull4_spec (isGenericM_genericG _) hσ.isIPS hHd hv hE₀ hσ,
    rfl, rfl, rfl⟩

end OnbCohen.Hilbert
