import OnbCohen.Hilbert.GSRead
import OnbCohen.HS.GSProjHS
import OnbCohen.HS.UGSNDef
import OnbCohen.HS.UListing

/-!
# Decoding the uniform Gram–Schmidt predicates (Push H4f, Step 3)

At the Holy–Schilhan model `N = modelNOf S G` with the parameters `hsUP S G h Xd`:

* `ugsPs`, `ndef_uGlobal`: the eleven parameters of the global basis predicate lie in `N`, and
  the predicate is `NDef` over them.
* `uOutAtZ_iff`, `uOutAt0Z_iff`: `UOutAtZ` / `UOutAt0Z` say that `j z` is the normalised nonzero
  Gram–Schmidt residual `gsRes` of `j x` for the listing `(uX, uR)` / `(uX0, uR0)`.
* `embed_mem_gsOut_uX_iff`, `embed_mem_gsOut_uX0_iff`, `exists_vec_of_mem_gsOut_uX`,
  `exists_vec_of_mem_gsOut_uX0`: the Gram–Schmidt output `gsOut` of a listed level consists of
  vectors `j z`, `z ∈ X`, and is defined in `N` by the residual predicate.

The decoding does not depend on what the listing relations mean: it is proved once
(`gOut_iff`) for an arbitrary set predicate `LS` and order predicate `LR` on `N` whose sets of
earlier vectors lie in `N`, and then specialised.
-/

open FirstOrder FirstOrder.Language ZFSet Submodule

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen OnbCohen.Hilbert

/-! ### The common shape of `UOutAtZ` and `UOutAt0Z` -/

section Shape

variable (N : ZFSet.{0}) (P : UP) (LS : ZFSet.{0} → Prop) (LR : ZFSet.{0} → ZFSet.{0} → Prop)

/-- `y` is earlier than `x`: `y ∈ X`, `y` is listed and `(y, x)` is in the order. -/
def GEar (x y : ZFSet.{0}) : Prop := y ∈ ipsX P.h ∧ LS y ∧ LR y x

/-- The earlier vectors as a subset of `X`. -/
noncomputable def gEarSet (x : ZFSet.{0}) : ZFSet.{0} := (ipsX P.h).sep (GEar P LS LR x)

/-- `w` is in the closed span of the earlier vectors (read on `X`). -/
def GInK (x w : ZFSet.{0}) : Prop :=
  w ∈ ipsX P.h ∧ ∀ u ∈ N, u ∈ ipsX P.h →
    (∀ y ∈ N, GEar P LS LR x y → UOrthZ P y u) → UOrthZ P u w

/-- `z` is the normalised Gram–Schmidt residual of the listed vector `x`. -/
def GOut (x z : ZFSet.{0}) : Prop :=
  LS x ∧ x ∈ ipsX P.h ∧ UnitZ N P.gp z ∧
    (∀ y ∈ N, GEar P LS LR x y → UOrthZ P y z) ∧ RealPosZ N P.gp z x ∧
      ∃ w ∈ N, GInK N P LS LR x w ∧ ∃ y ∈ N, ScaleZ P.gp z x y ∧ VaddZ P.gp w y x

variable {N P}

theorem uOutAtZ_iff_gOut (hh : IsIPS N P.h) (b c x z : ZFSet.{0}) :
    UOutAtZ hh b c x z ↔ GOut N P (UListSet hh b c) (UListRel hh b c) x z := Iff.rfl

theorem uOutAt0Z_iff_gOut (hh : IsIPS N P.h) (b c₀ x z : ZFSet.{0}) :
    UOutAt0Z hh b c₀ x z ↔ GOut N P (UListSet0 hh b) (UListRel0 hh b c₀) x z := Iff.rfl

end Shape

/-! ### The generic decoding -/

section Core

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)} (hS : HSHull2 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
  (hh : IsIPS (modelNOf S G) h) (hσ : IsSigmaHilbN (modelNOf S G) h) (Xd : S)
  (LS : ZFSet.{0} → Prop) (LR : ZFSet.{0} → ZFSet.{0} → Prop)

/-- The listed set in the completion. -/
def lsSet : Set (HilbCompletion (modelNOf S G) h hh) :=
  {v | ∃ y : Vec h, v = embed hh y ∧ LS y.1}

/-- The listed order in the completion. -/
def lsRel (u v : HilbCompletion (modelNOf S G) h hh) : Prop :=
  ∃ y z : Vec h, u = embed hh y ∧ v = embed hh z ∧ LR y.1 z.1

/-- The earlier vectors of the listing `(lsSet, lsRel)` are the image of `gEarSet`. -/
theorem earlier_ls (x : Vec h) :
    earlier (lsSet hh LS) (lsRel hh LR) (embed hh x) =
      vecSet hh (gEarSet (hsUP S G h Xd) LS LR x.1) := by
  ext u
  constructor
  · rintro ⟨⟨y, rfl, hy⟩, y', x', hy', hx', hR⟩
    have e1 : y' = y := (embed_injective hh hy').symm
    have e2 : x' = x := (embed_injective hh hx').symm
    rw [e1, e2] at hR
    exact ⟨y, ZFSet.mem_sep.2 ⟨y.2, y.2, hy, hR⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨-, -, hys, hyr⟩ := ZFSet.mem_sep.1 hy
    exact ⟨⟨y, rfl, hys⟩, y, x, rfl, rfl, hyr⟩

/-- "Orthogonal to every earlier vector", read. -/
theorem forall_gEar_orth_iff {x : ZFSet.{0}} (u : Vec h) :
    (∀ y ∈ modelNOf S G, GEar (hsUP S G h Xd) LS LR x y → UOrthZ (hsUP S G h Xd) y u.1) ↔
      ∀ t ∈ vecSet hh (gEarSet (hsUP S G h Xd) LS LR x), inner ℂ t (embed hh u) = 0 := by
  constructor
  · rintro H _ ⟨y, hy, rfl⟩
    exact (uOrthZ_iff (P := hsUP S G h Xd) hh y u).1
      (H y.1 (hh.mem_N_of_mem_ipsX isTransitive_modelNOf y.2) (ZFSet.mem_sep.1 hy).2)
  · intro H y _ hy
    exact (uOrthZ_iff (P := hsUP S G h Xd) hh ⟨y, hy.1⟩ u).2
      (H _ ⟨⟨y, hy.1⟩, ZFSet.mem_sep.2 ⟨hy.1, hy⟩, rfl⟩)

include hS hG hσ in
/-- **`GInK` is membership in the closed span of the earlier vectors.** -/
theorem gInK_iff {x : ZFSet.{0}}
    (hEar : gEarSet (hsUP S G h Xd) LS LR x ∈ modelNOf S G) (w : Vec h) :
    GInK (modelNOf S G) (hsUP S G h Xd) LS LR x w.1 ↔
      embed hh w ∈
        (span ℂ (vecSet hh (gEarSet (hsUP S G h Xd) LS LR x))).topologicalClosure := by
  have : CompleteSpace
      (span ℂ (vecSet hh (gEarSet (hsUP S G h Xd) LS LR x))).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have key := mem_closure_span_iff (V := Set.range (embed hh))
    (T := vecSet hh (gEarSet (hsUP S G h Xd) LS LR x))
    (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨_, embed_vsub hh a b⟩)
    (by
      rintro _ ⟨v, rfl⟩
      obtain ⟨w', hw'⟩ := exists_vec_starProj_HS hS hG hh hσ hEar v
      exact ⟨w', hw'⟩) (w := embed hh w) ⟨w, rfl⟩
  rw [← key, GInK]
  constructor
  · rintro ⟨-, H⟩ _ ⟨u, rfl⟩ hu
    exact (uOrthZ_iff (P := hsUP S G h Xd) hh u w).1
      (H u.1 (hh.mem_N_of_mem_ipsX isTransitive_modelNOf u.2) u.2
        ((forall_gEar_orth_iff hh Xd LS LR u).2 hu))
  · intro H
    refine ⟨w.2, fun u _ hu hor ↦ ?_⟩
    exact (uOrthZ_iff (P := hsUP S G h Xd) hh ⟨u, hu⟩ w).2 (H _ ⟨⟨u, hu⟩, rfl⟩
      ((forall_gEar_orth_iff hh Xd LS LR ⟨u, hu⟩).1 hor))

include hS hG hσ in
/-- **`GOut` is the normalised nonzero Gram–Schmidt residual** for the listing
`(lsSet, lsRel)`, as soon as the set of earlier vectors lies in `N`. -/
theorem gOut_iff (xv z : Vec h)
    (hEar : gEarSet (hsUP S G h Xd) LS LR xv.1 ∈ modelNOf S G) :
    GOut (modelNOf S G) (hsUP S G h Xd) LS LR xv.1 z.1 ↔
      embed hh xv ∈ lsSet hh LS ∧ gsRes (lsSet hh LS) (lsRel hh LR) (embed hh xv) ≠ 0 ∧
        embed hh z = ((‖gsRes (lsSet hh LS) (lsRel hh LR) (embed hh xv)‖ : ℂ))⁻¹ •
          gsRes (lsSet hh LS) (lsRel hh LR) (embed hh xv) := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hXN : ∀ y : Vec h, y.1 ∈ modelNOf S G :=
    fun y ↦ hh.mem_N_of_mem_ipsX isTransitive_modelNOf y.2
  have h0 : (∅ : ZFSet.{0}) ∈ modelNOf S G :=
    empty_mem_of_omega_mem hN (omega_mem_modelNOf hG hS.omega_mem)
  have : CompleteSpace
      (span ℂ (vecSet hh (gEarSet (hsUP S G h Xd) LS LR xv.1))).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hMT : gsSpan (lsSet hh LS) (lsRel hh LR) (embed hh xv) =
      (span ℂ (vecSet hh (gEarSet (hsUP S G h Xd) LS LR xv.1))).topologicalClosure := by
    rw [gsSpan, earlier_ls hh Xd LS LR xv]
  have hproj : ∃ w : Vec h, embed hh w =
      (gsSpan (lsSet hh LS) (lsRel hh LR) (embed hh xv)).starProjection (embed hh xv) := by
    obtain ⟨w, hw⟩ := exists_vec_starProj_HS hS hG hh hσ hEar xv
    exact ⟨w, hw.trans (starProjection_congr hMT.symm _)⟩
  have hone : oneIdx ∈ modelNOf S G :=
    isHF_mem_of_insertClosed (insertClosed_modelNOfH hG) h0 (isHF_natZ _)
  have hgq : gqPar ∈ modelNOf S G := fmlParam_mem_modelNOfH hS hG (by simp [FmlParams])
  have hU : UnitZ (modelNOf S G) (hsUP S G h Xd).gp z.1 ↔ ‖embed hh z‖ = 1 :=
    unitZ_iff (P := (hsUP S G h Xd).gp) hN hh hone hgq z
  have hO : (∀ y ∈ modelNOf S G, GEar (hsUP S G h Xd) LS LR xv.1 y →
      UOrthZ (hsUP S G h Xd) y z.1) ↔
      embed hh z ∈ (gsSpan (lsSet hh LS) (lsRel hh LR) (embed hh xv))ᗮ := by
    rw [forall_gEar_orth_iff hh Xd LS LR z, hMT]
    constructor
    · intro H
      exact (mem_orthogonal _ _).2 fun u hu ↦ inner_eq_zero_of_mem_closure_span H hu
    · intro H t ht
      exact (mem_orthogonal _ _).1 H t (le_topologicalClosure _ (subset_span ht))
  have hR : RealPosZ (modelNOf S G) (hsUP S G h Xd).gp z.1 xv.1 ↔
      0 < (inner ℂ (embed hh z) (embed hh xv)).re ∧
        (inner ℂ (embed hh z) (embed hh xv)).im = 0 :=
    realPosZ_iff (P := (hsUP S G h Xd).gp) hN hh z xv
  have hW : (∃ w ∈ modelNOf S G, GInK (modelNOf S G) (hsUP S G h Xd) LS LR xv.1 w ∧
      ∃ y ∈ modelNOf S G, ScaleZ (hsUP S G h Xd).gp z.1 xv.1 y ∧
        VaddZ (hsUP S G h Xd).gp w y xv.1) ↔
      ∃ w : Vec h, embed hh w ∈ gsSpan (lsSet hh LS) (lsRel hh LR) (embed hh xv) ∧
        embed hh xv = embed hh w + inner ℂ (embed hh z) (embed hh xv) • embed hh z := by
    constructor
    · rintro ⟨w, -, hK, y, -, hSc, hVa⟩
      have hwX : w ∈ ipsX h := hK.1
      have hyX : y ∈ ipsX h := hVa.2.1
      refine ⟨⟨w, hwX⟩, ?_, ?_⟩
      · rw [hMT]
        exact (gInK_iff hS hG hh hσ Xd LS LR hEar ⟨w, hwX⟩).1 hK
      · have e1 : embed hh xv = embed hh ⟨w, hwX⟩ + embed hh ⟨y, hyX⟩ :=
          (vaddZ_iff (P := (hsUP S G h Xd).gp) hh ⟨w, hwX⟩ ⟨y, hyX⟩ xv).1 hVa
        have e2 : embed hh ⟨y, hyX⟩ = inner ℂ (embed hh z) (embed hh xv) • embed hh z :=
          (scaleZ_iff (P := (hsUP S G h Xd).gp) hh z xv ⟨y, hyX⟩).1 hSc
        rw [← e2]
        exact e1
    · rintro ⟨w, hwM, hx⟩
      let y : Vec h := ⟨vsmul h (vip h z.1 xv.1) z.1, hh.vsmul_mem (hh.vip_mem z.2 xv.2) z.2⟩
      have hy : ScaleZ (hsUP S G h Xd).gp z.1 xv.1 y.1 := ⟨z.2, xv.2, rfl⟩
      have e2 : embed hh y = inner ℂ (embed hh z) (embed hh xv) • embed hh z :=
        (scaleZ_iff (P := (hsUP S G h Xd).gp) hh z xv y).1 hy
      have hwM' : embed hh w ∈
          (span ℂ (vecSet hh (gEarSet (hsUP S G h Xd) LS LR xv.1))).topologicalClosure := by
        rw [← hMT]
        exact hwM
      have e1 : embed hh xv = embed hh w + embed hh y := by
        rw [e2]
        exact hx
      exact ⟨w.1, hXN w, (gInK_iff hS hG hh hσ Xd LS LR hEar w).2 hwM', y.1, hXN y, hy,
        (vaddZ_iff (P := (hsUP S G h Xd).gp) hh w y xv).2 e1⟩
  rw [GOut, hU, hO, hR, hW]
  change _ ↔ embed hh xv ∈ lsSet hh LS ∧
    embed hh xv - (gsSpan (lsSet hh LS) (lsRel hh LR) (embed hh xv)).starProjection
      (embed hh xv) ≠ 0 ∧
    embed hh z = ((‖embed hh xv - (gsSpan (lsSet hh LS) (lsRel hh LR)
      (embed hh xv)).starProjection (embed hh xv)‖ : ℂ))⁻¹ •
        (embed hh xv - (gsSpan (lsSet hh LS) (lsRel hh LR) (embed hh xv)).starProjection
          (embed hh xv))
  constructor
  · rintro ⟨hxs, -, h1, h2, ⟨h3, h4⟩, w, hwM, hx⟩
    exact ⟨⟨xv, rfl, hxs⟩, resid_of h1 h2 h3 h4 hwM hx⟩
  · rintro ⟨⟨y, hy, hys⟩, hne, hz⟩
    have hxy : y = xv := (embed_injective hh hy).symm
    rw [hxy] at hys
    obtain ⟨h1, h2, h3, h4, h5⟩ := resid_to hne hz
    obtain ⟨w, hw⟩ := hproj
    refine ⟨hys, xv.2, h1, h2, ⟨h3, h4⟩, w, ?_, ?_⟩
    · rw [hw]
      exact starProjection_apply_mem _ _
    · rw [hw]
      exact h5

include hS hG hσ in
/-- **The Gram–Schmidt output of a listing is defined in `N` by `GOut`.** -/
theorem embed_mem_gsOut_ls_iff
    (hEar : ∀ x : Vec h, gEarSet (hsUP S G h Xd) LS LR x.1 ∈ modelNOf S G) (z : Vec h) :
    embed hh z ∈ gsOut (lsSet hh LS) (lsRel hh LR) ↔
      ∃ x ∈ modelNOf S G, GOut (modelNOf S G) (hsUP S G h Xd) LS LR x z.1 := by
  constructor
  · rintro ⟨x, ⟨xv, rfl, hxs⟩, hne, hz⟩
    exact ⟨xv.1, hh.mem_N_of_mem_ipsX isTransitive_modelNOf xv.2,
      (gOut_iff hS hG hh hσ Xd LS LR xv z (hEar xv)).2 ⟨⟨xv, rfl, hxs⟩, hne, hz⟩⟩
  · rintro ⟨x, -, hO⟩
    have hxX : x ∈ ipsX h := hO.2.1
    obtain ⟨hxL, hne, hz⟩ :=
      (gOut_iff hS hG hh hσ Xd LS LR ⟨x, hxX⟩ z (hEar ⟨x, hxX⟩)).1 hO
    exact ⟨_, hxL, hne, hz⟩

include hS hG hσ in
/-- **The Gram–Schmidt output of a listing lies in `j '' X`** (projections onto closed spans of
sets of `N` and normalisation stay in `N`). -/
theorem exists_vec_of_mem_gsOut_ls
    (hEar : ∀ x : Vec h, gEarSet (hsUP S G h Xd) LS LR x.1 ∈ modelNOf S G)
    {v : HilbCompletion (modelNOf S G) h hh} (hv : v ∈ gsOut (lsSet hh LS) (lsRel hh LR)) :
    ∃ z : Vec h, embed hh z = v := by
  obtain ⟨x, ⟨xv, rfl, -⟩, hne, rfl⟩ := hv
  have : CompleteSpace
      (span ℂ (vecSet hh (gEarSet (hsUP S G h Xd) LS LR xv.1))).topologicalClosure :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨w, hw⟩ := exists_vec_starProj_HS hS hG hh hσ (hEar xv) xv
  have hMT : gsSpan (lsSet hh LS) (lsRel hh LR) (embed hh xv) =
      (span ℂ (vecSet hh (gEarSet (hsUP S G h Xd) LS LR xv.1))).topologicalClosure := by
    rw [gsSpan, earlier_ls hh Xd LS LR xv]
  have hd : embed hh ⟨vsub h xv.1 w.1, hh.vsub_mem xv.2 w.2⟩ =
      gsRes (lsSet hh LS) (lsRel hh LR) (embed hh xv) := by
    rw [embed_vsub, hw]
    exact congrArg (fun t ↦ embed hh xv - t) (starProjection_congr hMT.symm _)
  rw [← hd] at hne ⊢
  exact exists_vec_normalize_HS hS hG hh hσ _ hne

end Core

/-! ### The parameters at the Holy–Schilhan model -/

section Params

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)} (hS : HSHull2 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
  (hh : IsIPS (modelNOf S G) h) {Xd : S} (hXd1 : hsData.IsName Xd.1) (hXd2 : hsData.HS Xd.1)
  {α₀ : Stage} (hα₀ : StIn S α₀)

include hS hG hh hXd1 hXd2 hα₀

/-- All eleven parameters of the global basis predicate lie in `modelNOf S G`. -/
theorem uGParamsIn_hs :
    UGParamsIn (modelNOf S G) (hsUP S G h Xd) (stagesSet S) (ordZ α₀) (cSetV S G α₀ {0}) where
  u := uParamsIn_hsUP hS hG hh hXd1 hXd2
  gq := fmlParam_mem_modelNOfH hS hG (by simp [FmlParams])
  z0 := isHF_mem_of_insertClosed (insertClosed_modelNOfH hG)
    (empty_mem_of_omega_mem isTransitive_modelNOf (omega_mem_modelNOf hG hS.omega_mem))
    (isHF_ratZ 0)
  stg := stagesSet_mem_modelNOf hS.toHSHull hG
  b₀ := ordZ_mem_modelNOf hS.toHSHull hG hα₀
  c₀ := cSetV_mem_modelNOf hS.toHSHull hG hα₀ {0}

/-- **The one parameter vector of the global basis**:
`![h, ω, distPar, levFam, levOrdFam, ltFam, gqPar, ratZ 0, stagesSet S, ordZ α₀, cSetV α₀ {0}]`.
None of the entries depends on a stage other than the fixed base stage `α₀`. -/
noncomputable def ugsPs : Fin 11 → {x // x ∈ modelNOf S G} :=
  ugsPsOf (uGParamsIn_hs hS hG hh hXd1 hXd2 hα₀)

/-- Every entry of `ugsPs` lies in `modelNOf S G`. -/
theorem ugsPs_mem (i : Fin 11) : (ugsPs hS hG hh hXd1 hXd2 hα₀ i).1 ∈ modelNOf S G :=
  (ugsPs hS hG hh hXd1 hXd2 hα₀ i).2

/-- **The global basis predicate is definable in `N`** from the parameters `ugsPs`. -/
theorem ndef_uGlobal :
    NDef (ugsPs hS hG hh hXd1 hXd2 hα₀) 1 fun v ↦
      UGlobalZ (P := hsUP S G h Xd) hh (ordZ α₀) (cSetV S G α₀ {0}) (stagesSet S) (v 0) :=
  ndef_uGlobal_gen (uGParamsIn_hs hS hG hh hXd1 hXd2 hα₀) isTransitive_modelNOf
    (insertClosed_modelNOfH hG)
    (empty_mem_of_omega_mem isTransitive_modelNOf (omega_mem_modelNOf hG hS.omega_mem)) hh

end Params

/-! ### Decoding at a stage -/

section Stage

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)} (hS : HSHull2 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
  (hh : IsIPS (modelNOf S G) h) (hσ : IsSigmaHilbN (modelNOf S G) h) {Xd : S}
  (hXd1 : hsData.IsName Xd.1) (hXd2 : hsData.HS Xd.1)

include hS hG hXd1 hXd2 in
/-- The vectors earlier than `x` at `(b, c)` form a set of `N` (Separation). -/
theorem uEarSet_mem {b c x : ZFSet.{0}} (hb : b ∈ modelNOf S G) (hc : c ∈ modelNOf S G)
    (hx : x ∈ modelNOf S G) :
    (ipsX h).sep (UEarZ (P := hsUP S G h Xd) hh b c x) ∈ modelNOf S G := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have h0 : (∅ : ZFSet.{0}) ∈ modelNOf S G :=
    empty_mem_of_omega_mem hN (omega_mem_modelNOf hG hS.omega_mem)
  have hw : ∀ i, (![b, c, x] : Fin 3 → ZFSet.{0}) i ∈ modelNOf S G := fun i ↦ by
    fin_cases i <;> assumption
  have := sep_mem_of_ndef hN (NOf_ZF hG hS.omega_mem)
    ((ndef_uEarU (uParamsIn_hsUP hS hG hh hXd1 hXd2) hN (insertClosed_modelNOfH hG) h0
      hh).subst (k := 4) ![.inr 1, .inr 2, .inr 3, .inr 0]) ![b, c, x] hw (hh.ipsX_mem_N hN)
  simpa [slotVal_inr] using this

include hS hG hXd1 hXd2 in
/-- The vectors earlier than `x` at the bottom level of `b` form a set of `N`. -/
theorem uEarSet0_mem {b c₀ x : ZFSet.{0}} (hb : b ∈ modelNOf S G) (hc : c₀ ∈ modelNOf S G)
    (hx : x ∈ modelNOf S G) :
    (ipsX h).sep (UEar0Z (P := hsUP S G h Xd) hh b c₀ x) ∈ modelNOf S G := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have h0 : (∅ : ZFSet.{0}) ∈ modelNOf S G :=
    empty_mem_of_omega_mem hN (omega_mem_modelNOf hG hS.omega_mem)
  have hw : ∀ i, (![b, c₀, x] : Fin 3 → ZFSet.{0}) i ∈ modelNOf S G := fun i ↦ by
    fin_cases i <;> assumption
  have := sep_mem_of_ndef hN (NOf_ZF hG hS.omega_mem)
    ((ndef_uEar0U (uParamsIn_hsUP hS hG hh hXd1 hXd2) hN (insertClosed_modelNOfH hG) h0
      hh).subst (k := 4) ![.inr 1, .inr 2, .inr 3, .inr 0]) ![b, c₀, x] hw (hh.ipsX_mem_N hN)
  simpa [slotVal_inr] using this

variable {α : Stage} (hα : StIn S α)

include hS hG hσ hXd1 hXd2 hα in
/-- **`UOutAtZ` is the normalised nonzero Gram–Schmidt residual** for the listing
`(uX, uR)` at stage `α`, level `E`. -/
theorem uOutAtZ_iff (E : Finset ℕ) (xv z : Vec h) :
    UOutAtZ (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E) xv.1 z.1 ↔
      embed hh xv ∈ uX hh Xd α E ∧ gsRes (uX hh Xd α E) (uR hh Xd α E) (embed hh xv) ≠ 0 ∧
        embed hh z = ((‖gsRes (uX hh Xd α E) (uR hh Xd α E) (embed hh xv)‖ : ℂ))⁻¹ •
          gsRes (uX hh Xd α E) (uR hh Xd α E) (embed hh xv) :=
  gOut_iff hS hG hh hσ Xd (UListSet (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E))
    (UListRel (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E)) xv z
    (uEarSet_mem hS hG hh hXd1 hXd2 (ordZ_mem_modelNOf hS.toHSHull hG hα)
      (cSetV_mem_modelNOf hS.toHSHull hG hα E) (hh.mem_N_of_mem_ipsX isTransitive_modelNOf xv.2))

include hS hG hσ hXd1 hXd2 hα in
/-- **`UOutAt0Z` is the normalised nonzero Gram–Schmidt residual** for the bottom-level listing
`(uX0, uR0)` at stage `α`. -/
theorem uOutAt0Z_iff (xv z : Vec h) :
    UOutAt0Z (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α {0}) xv.1 z.1 ↔
      embed hh xv ∈ uX0 hh Xd α ∧ gsRes (uX0 hh Xd α) (uR0 hh Xd α) (embed hh xv) ≠ 0 ∧
        embed hh z = ((‖gsRes (uX0 hh Xd α) (uR0 hh Xd α) (embed hh xv)‖ : ℂ))⁻¹ •
          gsRes (uX0 hh Xd α) (uR0 hh Xd α) (embed hh xv) :=
  gOut_iff hS hG hh hσ Xd (UListSet0 (P := hsUP S G h Xd) hh (ordZ α))
    (UListRel0 (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α {0})) xv z
    (uEarSet0_mem hS hG hh hXd1 hXd2 (ordZ_mem_modelNOf hS.toHSHull hG hα)
      (cSetV_mem_modelNOf hS.toHSHull hG hα {0}) (hh.mem_N_of_mem_ipsX isTransitive_modelNOf xv.2))

include hS hG hσ hXd1 hXd2 hα in
/-- `gsOut (uX α E) (uR α E)` is defined in `N` by `UOutAtZ`. -/
theorem embed_mem_gsOut_uX_iff (E : Finset ℕ) (z : Vec h) :
    embed hh z ∈ gsOut (uX hh Xd α E) (uR hh Xd α E) ↔
      ∃ x ∈ modelNOf S G,
        UOutAtZ (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E) x z.1 :=
  embed_mem_gsOut_ls_iff hS hG hh hσ Xd
    (UListSet (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E))
    (UListRel (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E))
    (fun x ↦ uEarSet_mem hS hG hh hXd1 hXd2 (ordZ_mem_modelNOf hS.toHSHull hG hα)
      (cSetV_mem_modelNOf hS.toHSHull hG hα E) (hh.mem_N_of_mem_ipsX isTransitive_modelNOf x.2)) z

include hS hG hσ hXd1 hXd2 hα in
/-- `gsOut (uX0 α) (uR0 α)` is defined in `N` by `UOutAt0Z`. -/
theorem embed_mem_gsOut_uX0_iff (z : Vec h) :
    embed hh z ∈ gsOut (uX0 hh Xd α) (uR0 hh Xd α) ↔
      ∃ x ∈ modelNOf S G,
        UOutAt0Z (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α {0}) x z.1 :=
  embed_mem_gsOut_ls_iff hS hG hh hσ Xd (UListSet0 (P := hsUP S G h Xd) hh (ordZ α))
    (UListRel0 (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α {0}))
    (fun x ↦ uEarSet0_mem hS hG hh hXd1 hXd2 (ordZ_mem_modelNOf hS.toHSHull hG hα)
      (cSetV_mem_modelNOf hS.toHSHull hG hα {0}) (hh.mem_N_of_mem_ipsX isTransitive_modelNOf x.2)) z

include hS hG hσ hXd1 hXd2 hα in
/-- `gsOut (uX α E) (uR α E)` consists of vectors `j z`, `z ∈ X`. -/
theorem exists_vec_of_mem_gsOut_uX (E : Finset ℕ) {v : HilbCompletion (modelNOf S G) h hh}
    (hv : v ∈ gsOut (uX hh Xd α E) (uR hh Xd α E)) : ∃ z : Vec h, embed hh z = v :=
  exists_vec_of_mem_gsOut_ls hS hG hh hσ Xd
    (UListSet (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E))
    (UListRel (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E))
    (fun x ↦ uEarSet_mem hS hG hh hXd1 hXd2 (ordZ_mem_modelNOf hS.toHSHull hG hα)
      (cSetV_mem_modelNOf hS.toHSHull hG hα E) (hh.mem_N_of_mem_ipsX isTransitive_modelNOf x.2)) hv

include hS hG hσ hXd1 hXd2 hα in
/-- `gsOut (uX0 α) (uR0 α)` consists of vectors `j z`, `z ∈ X`. -/
theorem exists_vec_of_mem_gsOut_uX0 {v : HilbCompletion (modelNOf S G) h hh}
    (hv : v ∈ gsOut (uX0 hh Xd α) (uR0 hh Xd α)) : ∃ z : Vec h, embed hh z = v :=
  exists_vec_of_mem_gsOut_ls hS hG hh hσ Xd (UListSet0 (P := hsUP S G h Xd) hh (ordZ α))
    (UListRel0 (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α {0}))
    (fun x ↦ uEarSet0_mem hS hG hh hXd1 hXd2 (ordZ_mem_modelNOf hS.toHSHull hG hα)
      (cSetV_mem_modelNOf hS.toHSHull hG hα {0})
      (hh.mem_N_of_mem_ipsX isTransitive_modelNOf x.2)) hv

end Stage

end OnbCohen.HS
