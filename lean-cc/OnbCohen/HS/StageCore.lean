import OnbCohen.HS.ForcesStage
import OnbCohen.HS.StageOrbit
import OnbCohen.Hilbert.CoreInstance

/-!
# The stage-`α` `SymmetricCore` of the flat HS model (Push H4b)

Design `hs-design.md` §5, §13 D1–D3. We instantiate Stage 1's `SymmetricCore` for
* `D = hsData`, a hull `S` with `HSHull2 S`, a generic `G`, `N = modelNOf S G`, a stage `α` of
  the hull;
* a space `h ∈ N` with `IsIPS N h`, an HS name `Ḣ ∈ S` with value `h` and
  `fix (lowLabels α ∪ {α} × E₀) ≤ sym Ḣ` (such `Ḣ` and stages exist for every `h ∈ N` with
  `E₀ = ∅`: `exists_spaceNameH`, `fix_le_sym_of_lowFix_le`);
* `a = aAt hG hα` (the stage-`α` rows of the generic, values in `ValAt α`),
  `H = HilbCompletion N h hh`, `VN = SN = StName α`.

## Main definitions
* `vvalH hh σ`, `svalH hh σ`: the valuations (guarded by `σ ∈ S` **before** `vvalOf`).
* `hsCore`: the `SymmetricCore` (fully proved).

## Main results
* `hsCore_spec`: what the core is (all by `rfl`).
* `hsCore_level_iff`: the level `E` of the core is the set of vectors with support
  `lowLabels α ∪ {α} × E` (so level `∅` is "support below `α`", audit H3 D1).
* `exists_spaceNameH`.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Hilbert

section Core

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- Every space of `N` has a name and a stage of the hull below which the name is supported. -/
theorem exists_spaceNameH {h : ZFSet.{0}} (hN : h ∈ modelNOf S G) :
    ∃ Hd : ZFSet.{0}, (Hd ∈ S ∧ hsData.IsName Hd ∧ hsData.HS Hd) ∧ hval S G Hd = h ∧
      ∃ α₀ : Stage, StIn S α₀ ∧ LowFix α₀ Hd := by
  have : NoMaxOrder Stage := Cardinal.noMaxOrder (Cardinal.aleph0_le_aleph 0)
  obtain ⟨τ, h1, h2, hv⟩ := mem_modelNOf.1 hN
  obtain ⟨E, hE, hfix⟩ := exists_finset_fix_le_sym τ h2
  obtain ⟨α, hα, hle⟩ := exists_stage_bound E hE
  exact ⟨τ.1, ⟨τ.2, h1, h2⟩, (hval_of_mem τ.2).trans hv, Order.succ α, hα.succ,
    lowFix_of_fix_le (fun ℓ hℓ ↦ (hle ℓ hℓ).trans_lt (Order.lt_succ α)) hfix⟩

omit [Countable S] in
/-- From a stage `α₀` below which `Ḣ` is supported on, the core exists with `E₀ = ∅`. -/
theorem fix_le_sym_of_lowFix_le {Hd : ZFSet.{0}} {α₀ α : Stage} (h : LowFix α₀ Hd)
    (hle : α₀ ≤ α) :
    fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ ((∅ : Finset ℕ) : Set ℕ))) ≤ hsData.sym Hd :=
  (fix_anti Set.subset_union_left).trans (h.mono hle)

open Classical in
/-- Vector values: `some (j (σ^G))` if `σ ∈ S` and `σ^G ∈ X`, else `none`. -/
noncomputable def vvalH {α : Stage} {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h)
    (σ : StName α) : Option (HilbCompletion (modelNOf S G) h hh) :=
  if (σ : ZFSet.{0}) ∈ S then vvalOf (VN := StName α) hh (hval S G) σ else none

open Classical in
/-- Set values: `j '' (σ^G ∩ X)` if `σ ∈ S`, else `∅`. -/
noncomputable def svalH {α : Stage} {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h)
    (σ : StName α) : Set (HilbCompletion (modelNOf S G) h hh) :=
  if (σ : ZFSet.{0}) ∈ S then svalOf (SN := StName α) hh (hval S G) σ else ∅

theorem vvalH_of_mem {α : Stage} {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) {σ : StName α}
    (hσ : (σ : ZFSet.{0}) ∈ S) :
    vvalH hh σ = vvalOf (VN := StName α) hh (hval S G) σ := ite_eq_left hσ

theorem svalH_of_mem {α : Stage} {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) {σ : StName α}
    (hσ : (σ : ZFSet.{0}) ∈ S) :
    svalH hh σ = svalOf (SN := StName α) hh (hval S G) σ := ite_eq_left hσ

theorem holds_vvalH_iff {α : Stage} {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h)
    {φ : Stmt (StName α) (StName α)} (hφ : φ.AllHS (HSat S α) (HSat S α)) :
    φ.Holds (vvalH hh) (svalH hh) ↔
      φ.Holds (vvalOf hh (hval S G)) (svalOf hh (hval S G)) :=
  Stmt.holds_congr (fun _ hx ↦ vvalH_of_mem hh hx.1) (fun _ hL ↦ svalH_of_mem hh hL.1) hφ

/-- **The stage-`α` core.** -/
noncomputable def hsCore (hS : HSHull2 S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}}
    (hHd : Hd ∈ S ∧ hsData.IsName Hd ∧ hsData.HS Hd) (hHdv : hval S G Hd = h) {E₀ : Finset ℕ}
    (hE₀ : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E₀ : Set ℕ))) ≤ hsData.sym Hd) :
    SymmetricCore (aAt hG hα) (HilbCompletion (modelNOf S G) h hh) E₀ (StName α) (StName α) where
  Gr := GrH S α
  swap_mem := swap_mem_GrH hS.toHSHull hα
  vHS := HSat S α
  sHS := HSat S α
  vHS_smul π hπ x hx := HSat.smul hπ hx
  sHS_smul π hπ x hx := HSat.smul hπ hx
  inN := Set.range (embed hh)
  vval := vvalH hh
  vval_mem {x v} hv := by
    unfold vvalH at hv
    split_ifs at hv
    obtain ⟨hx, rfl⟩ := (vvalOf_eq_some_iff hh _ x v).1 hv
    exact ⟨_, rfl⟩
  sval := svalH hh
  sval_subset L := by
    unfold svalH
    split_ifs
    · exact Set.image_subset_range _ _
    · exact Set.empty_subset _
  Forces := ForcesH S G Hd α
  forces_mono hs hf := forcesH_mono hs hf
  forces_and := forcesH_and hS.omega_mem hG
  truth {p φ} hφ hp hf :=
    (holds_vvalH_iff hh hφ).2
      ((exists_forcesH_iff_holds hS hG hα hh (hSat_of_fix_le hHd hE₀) hHdv hφ).1 ⟨p, hp, hf⟩)
  exists_forces {φ} hφ hH :=
    (exists_forcesH_iff_holds hS hG hα hh (hSat_of_fix_le hHd hE₀) hHdv hφ).2
      ((holds_vvalH_iff hh hφ).1 hH)
  forces_smul {π p φ} _ hπ hφ hf :=
    forcesH_smul ((hsData.mem_sym _ Hd).1 (hE₀ (single_mem_fix_of_mem_fix hπ)))
      (stmtNamesH_prop hHd.2.1 (fun z _ ↦ hsData.isName_check z) (fun _ h ↦ h.2.1)
        (fun _ h ↦ h.2.1) hφ) hf
  forces_restrict {E p φ} hE hφ hfix hf := by
    have hslot : ∀ i, HSat S α (stmtNamesH Hd φ i) :=
      stmtNamesH_prop (hSat_of_fix_le hHd hE₀)
        (fun z hz ↦ hSat_chk (stmtParams_subset_hull S hS.ratCut_mem z hz))
        (fun _ h ↦ h) (fun _ h ↦ h) hφ
    exact forcesH_restrict (fun i ↦ (hslot i).2.1)
      (fun i ↦ (hslot i).fix_le_sym hS.toHSHull hα
        (stmtNamesH_fixed (fun π hπ ↦ (hsData.mem_sym _ Hd).1
          (hE₀ (single_mem_fix_of_mem_fix (OnbCohen.fix_anti hE hπ)))) hfix i)) hf
  exists_orbit_name {x} hx D q := by
    have hK := orbH_stage_mem_hull hS.toHSHull hα hx.1 D q
    refine ⟨orbH x (embedStage α q) (offSet α D), hSat_orbH hS.toHSHull hα hx D q,
      fun π hπ _ ↦ actName_single_orbH D q hπ, ?_⟩
    have horb := mem_val_coll_orbH hS.toHSHull hG hα hx.1 hx.2.1 D q
    rw [svalH_of_mem hh hK]
    ext v
    simp only [svalOf, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [hval_of_mem hK] at hy
      obtain ⟨π, hπD, hπG, hin, hyeq⟩ := (horb y.1).1 hy
      have hπx : hsData.actName (single α π) x ∈ S := actName_single_mem_hull hπG hx.1
      refine ⟨π, hπD, hπG, hin, (vvalH_of_mem hh hπx).trans ?_⟩
      have hv : hval S G (hsData.actName (single α π) x) = y.1 := by
        rw [hval_of_mem hπx]; exact hyeq.symm
      exact (vvalOf_eq_some_iff hh _ _ _).2 ⟨hv ▸ y.2, by congr 1; exact Subtype.ext hv⟩
    · rintro ⟨π, hπD, hπG, hin, hv⟩
      have hπx : hsData.actName (single α π) x ∈ S := actName_single_mem_hull hπG hx.1
      obtain ⟨hx', rfl⟩ := (vvalOf_eq_some_iff hh _ _ _).1 ((vvalH_of_mem hh hπx).symm.trans hv)
      refine ⟨⟨hval S G (hsData.actName (single α π) x), hx'⟩, ?_, rfl⟩
      change hval S G (hsData.actName (single α π) x) ∈
        hval S G (orbH x (embedStage α q) (offSet α D))
      rw [hval_of_mem hK, hval_of_mem hπx]
      exact (horb _).2 ⟨π, hπD, hπG, hin, rfl⟩

/-- What the core is (all by `rfl`). -/
theorem hsCore_spec (hS : HSHull2 S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}}
    (hHd : Hd ∈ S ∧ hsData.IsName Hd ∧ hsData.HS Hd) (hHdv : hval S G Hd = h) {E₀ : Finset ℕ}
    (hE₀ : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E₀ : Set ℕ))) ≤ hsData.sym Hd) :
    (hsCore hS hG hα hh hHd hHdv hE₀).Gr = GrH S α ∧
    (hsCore hS hG hα hh hHd hHdv hE₀).vHS = HSat S α ∧
    (hsCore hS hG hα hh hHd hHdv hE₀).sHS = HSat S α ∧
    (hsCore hS hG hα hh hHd hHdv hE₀).inN = Set.range (embed hh) ∧
    (hsCore hS hG hα hh hHd hHdv hE₀).Forces = ForcesH S G Hd α ∧
    (hsCore hS hG hα hh hHd hHdv hE₀).vval = vvalH hh ∧
    (hsCore hS hG hα hh hHd hHdv hE₀).sval = svalH hh :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The levels of the core are the support levels** (guards audit H3 D1: level `∅` is
"support below `α`", i.e. the stratum `S_{<α}`, not "support `∅`"). -/
theorem hsCore_level_iff (hS : HSHull2 S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}}
    (hHd : Hd ∈ S ∧ hsData.IsName Hd ∧ hsData.HS Hd) (hHdv : hval S G Hd = h) {E₀ : Finset ℕ}
    (hE₀ : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E₀ : Set ℕ))) ≤ hsData.sym Hd)
    (E : Finset ℕ) (v : HilbCompletion (modelNOf S G) h hh) :
    v ∈ level (hsCore hS hG hα hh hHd hHdv hE₀).Gr (hsCore hS hG hα hh hHd hHdv hE₀).vHS
        (hsCore hS hG hα hh hHd hHdv hE₀).vval E ↔
      ∃ y : Vec h, v = embed hh y ∧
        HasSupp S G (lowLabels α ∪ (({α} : Set Stage) ×ˢ (E : Set ℕ))) y.1 := by
  change v ∈ level (VN := StName α) (GrH S α) (HSat S α) (vvalH hh) E ↔ _
  constructor
  · rintro ⟨x, hx, hfix, hv⟩
    obtain ⟨hx', rfl⟩ := (vvalOf_eq_some_iff hh _ _ _).1 ((vvalH_of_mem hh hx.1).symm.trans hv)
    exact ⟨⟨hval S G x, hx'⟩, rfl, ⟨x, hx.1⟩, hx.2.1, hx.2.2.1, (hval_of_mem hx.1).symm,
      hx.fix_le_sym hS.toHSHull hα fun π hπ hπG ↦ hfix π hπ hπG⟩
  · rintro ⟨y, rfl, σ, h1, h2, h3, h4⟩
    refine ⟨σ.1, hSat_of_fix_le ⟨σ.2, h1, h2⟩ h4,
      fun π hπ _ ↦ (hsData.mem_sym _ _).1 (h4 (single_mem_fix_of_mem_fix hπ)),
      (vvalH_of_mem hh σ.2).trans ?_⟩
    have hv : hval S G σ.1 = y.1 := (hval_of_mem σ.2).trans h3
    exact (vvalOf_eq_some_iff hh _ _ _).2 ⟨hv ▸ y.2, by congr 1; exact Subtype.ext hv⟩

end Core

end OnbCohen.HS
