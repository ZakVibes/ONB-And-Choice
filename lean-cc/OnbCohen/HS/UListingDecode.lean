import OnbCohen.Hilbert.ListingQ
import OnbCohen.HS.StageDef
import OnbCohen.HS.StageGlue
import OnbCohen.HS.StrataGlue
import OnbCohen.HS.UListingNDef

/-!
# Decoding the uniform listing relations in the Holy–Schilhan model (Push H4e, Step 3c)

Instantiates `UP` with the six stage-independent parameters `hsUP S G h Xd` (`h`, `ω`, `distPar`,
`levFam S G Xd`, `levOrdFam S G Xd`, `ltFam S G Xd`) and decodes every relation of
`HS/UListingDefs.lean` at stage code `ordZ α` and index `cSetV S G α E` (for every hull stage
`α` and every finite set `E : Finset ℕ`, empty or nonempty):

* `uInSZ_iff`: `UInSZ (ordZ α) (cSetV α E) y ↔ j y ∈ (𝔖 α).S E`.
* `uInLZ_iff`: `UInLZ (ordZ α) (cSetV α E) z ↔ j z ∈ (𝔖 α).L E`.
* `uInMZ_iff`: `UInMZ (ordZ α) (cSetV α E) z ↔ (𝔖 α).Q E (j z) = j z`.
* `uIsQZ_iff`: `UIsQZ (ordZ α) (cSetV α E) v w ↔ (𝔖 α).Q E (j v) = j w` (`Q_eq_iff_of_inN`).
* `uListSet_iff`: `UListSet (ordZ α) (cSetV α E) w ↔ j w ∈ (𝔖 α).Q E '' (𝔖 α).S E`.
* `uListSet0_iff`: `UListSet0 (ordZ α) w ↔ j w ∈ (𝔖 α).Q ∅ '' (𝔖 α).S ∅`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen OnbCohen.Hilbert

section Params

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

variable (S G) in
/-- The stage-independent parameters of the uniform listing formulas in `modelNOf S G`. -/
noncomputable def hsUP (h : ZFSet.{0}) (Xd : S) : UP where
  h := h
  levF := levFam S G Xd
  ordF := levOrdFam S G Xd
  ltF := ltFam S G Xd

private lemma mem_fmlParams_distParU : distPar ∈ FmlParams := by simp [FmlParams]

/-- All six parameters of `hsUP S G h Xd` lie in `modelNOf S G`. -/
theorem uParamsIn_hsUP (hS : HSHull2 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Xd : S} (hXd1 : hsData.IsName Xd.1)
    (hXd2 : hsData.HS Xd.1) : UParamsIn (modelNOf S G) (hsUP S G h Xd) where
  h := hh.mem_N
  om := omega_mem_modelNOf hG hS.omega_mem
  dP := by
    have hmem := val_coll_mem_modelNOf (S := S) (G := G)
      (τ := ⟨hsData.chk distPar, chk_mem_hull S (hS.fmlParams_mem _ mem_fmlParams_distParU)⟩)
      (hsData.isName_check _) (hsData.hs_check _)
    rwa [val_coll_chk_fmlParamH hS hG mem_fmlParams_distParU] at hmem
  levF := levFam_mem_modelNOf hS.toHSHull hG hXd1 hXd2
  ordF := levOrdFam_mem_modelNOf hS.toHSHull hG hXd1 hXd2
  ltF := ltFam_mem_modelNOf hS.toHSHull hG hXd1 hXd2

/-- The stage-independent parameter vector `uPs` in `modelNOf S G`. -/
noncomputable def uPs (hS : HSHull2 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Xd : S} (hXd1 : hsData.IsName Xd.1)
    (hXd2 : hsData.HS Xd.1) : Fin 6 → {x // x ∈ modelNOf S G} :=
  uPsOf (uParamsIn_hsUP hS hG hh hXd1 hXd2)

/-- Every entry of `uPs` lies in `modelNOf S G`. -/
theorem uPs_mem (hS : HSHull2 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Xd : S} (hXd1 : hsData.IsName Xd.1)
    (hXd2 : hsData.HS Xd.1) (i : Fin 6) :
    (uPs hS hG hh hXd1 hXd2 i).1 ∈ modelNOf S G :=
  (uPs hS hG hh hXd1 hXd2 i).2

/-- Every entry of `uPs` has support `e` whenever `h` and `hval S G Xd.1` have support `e`. -/
theorem uPs_hasSupp (hS : HSHull2 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Xd : S} (hXd1 : hsData.IsName Xd.1)
    (hXd2 : hsData.HS Xd.1) {e : Set Label} (hhS : HasSupp S G e h)
    (hXdS : HasSupp S G e (hval S G Xd.1)) (i : Fin 6) :
    HasSupp S G e (uPs hS hG hh hXd1 hXd2 i).1 := by
  fin_cases i
  · exact hhS
  · have hom : ZFSet.omega ∈ FmlParams := by simp [FmlParams]
    exact ⟨⟨hsData.chk ZFSet.omega, chk_mem_hull S (hS.fmlParams_mem _ hom)⟩,
      hsData.isName_check _, hsData.hs_check _, val_coll_chk_fmlParamH hS hG hom,
      fun π _ ↦ (hsData.mem_sym π _).2 (hsData.actName_check π _)⟩
  · exact ⟨⟨hsData.chk distPar, chk_mem_hull S (hS.fmlParams_mem _ mem_fmlParams_distParU)⟩,
      hsData.isName_check _, hsData.hs_check _,
      val_coll_chk_fmlParamH hS hG mem_fmlParams_distParU,
      fun π _ ↦ (hsData.mem_sym π _).2 (hsData.actName_check π _)⟩
  · exact hasSupp_levFam hS.toHSHull hG hXd1 hXd2 hXdS
  · exact hasSupp_levOrdFam hS.toHSHull hG hXd1 hXd2 hXdS
  · exact hasSupp_ltFam hS.toHSHull hG hXd1 hXd2 hXdS

end Params

/-! ### Small helper lemmas on inner products, `cSetV`, and family look-ups -/

section Helpers

theorem uOrthZ_iff {N : ZFSet.{0}} {P : UP} (hh : IsIPS N P.h) (y z : Vec P.h) :
    UOrthZ P y.1 z.1 ↔ inner ℂ (embed hh y) (embed hh z) = 0 := by
  have hvip : vip P.h y.1 z.1 = vip P.h y.1 (vzero P.h) ↔
      decIp P.h y.1 z.1 = decIp P.h y.1 (vzero P.h) :=
    ⟨fun e ↦ by rw [decIp, decIp, e], fun e ↦
      decC_injective (mem_CN.1 (hh.vip_mem y.2 z.2))
        (mem_CN.1 (hh.vip_mem y.2 hh.vzero_mem)) e⟩
  rw [inner_embed, UOrthZ, hvip, hh.ip_zero_right y.2]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨y.2, z.2, h⟩⟩

theorem uSameIpZ_iff {N : ZFSet.{0}} {P : UP} (hh : IsIPS N P.h) (v w z : Vec P.h) :
    USameIpZ P v.1 w.1 z.1 ↔
      inner ℂ (embed hh z) (embed hh v) = inner ℂ (embed hh z) (embed hh w) := by
  have hvip : vip P.h z.1 v.1 = vip P.h z.1 w.1 ↔
      decIp P.h z.1 v.1 = decIp P.h z.1 w.1 :=
    ⟨fun e ↦ by rw [decIp, decIp, e], fun e ↦
      decC_injective (mem_CN.1 (hh.vip_mem z.2 v.2))
        (mem_CN.1 (hh.vip_mem z.2 w.2)) e⟩
  rw [inner_embed, inner_embed, USameIpZ, hvip]
  exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨z.2, v.2, w.2, h⟩⟩

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

theorem uIsEmptyZ_iff_eq_empty {N c : ZFSet.{0}} (hN : N.IsTransitive) (hc : c ∈ N) :
    UIsEmptyZ N c ↔ c = ∅ := by
  constructor
  · intro h
    rw [ZFSet.eq_empty]
    exact fun x hx ↦ h x (hN.mem_trans hx hc) hx
  · rintro rfl x _
    exact ZFSet.notMem_empty x

theorem uIsEmptyZ_cSetV_iff (hS : HSHull S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    (E : Finset ℕ) : UIsEmptyZ (modelNOf S G) (cSetV S G α E) ↔ E = ∅ := by
  rw [uIsEmptyZ_iff_eq_empty isTransitive_modelNOf (cSetV_mem_modelNOf hS hG hα E)]
  constructor
  · intro h
    by_contra hne
    obtain ⟨n, hn⟩ := Finset.nonempty_iff_ne_empty.2 hne
    have hmem : gVal S G (α, n) ∈ cSetV S G α E := mem_cSetV.2 ⟨n, hn, rfl⟩
    rw [h] at hmem
    exact ZFSet.notMem_empty _ hmem
  · rintro rfl
    exact cSetV_empty

theorem mem_cSetV_sdiff (hS : HSHull S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    {E : Finset ℕ} {n : ℕ} {x : ZFSet.{0}} :
    x ∈ cSetV S G α (E \ {n}) ↔ x ∈ cSetV S G α E ∧ x ≠ gVal S G (α, n) := by
  simp only [mem_cSetV, Finset.mem_sdiff, Finset.mem_singleton]
  constructor
  · rintro ⟨m, ⟨hm, hmn⟩, rfl⟩
    exact ⟨⟨m, hm, rfl⟩, gVal_row_ne hS hG hα hmn⟩
  · rintro ⟨⟨m, hm, rfl⟩, hne⟩
    exact ⟨m, ⟨hm, fun h ↦ hne (h ▸ rfl)⟩, rfl⟩

theorem uErasedZ_cSetV_iff (hS : HSHull S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    {E : Finset ℕ} {n : ℕ} {c' : ZFSet.{0}} (hc' : c' ∈ modelNOf S G) :
    UErasedZ (modelNOf S G) (cSetV S G α E) (gVal S G (α, n)) c' ↔
      c' = cSetV S G α (E \ {n}) := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  constructor
  · intro h
    ext x
    rw [mem_cSetV_sdiff hS hG hα]
    exact ⟨fun hx ↦ (h x (hN.mem_trans hx hc')).1 hx,
      fun hx ↦ (h x (hN.mem_trans hx.1 (cSetV_mem_modelNOf hS hG hα E))).2 hx⟩
  · rintro rfl x _
    exact mem_cSetV_sdiff hS hG hα

theorem pair_mem_ltFam_iff {Xd : S} {α : Stage} (hα : StIn S α) {s : ZFSet.{0}} :
    ZFSet.pair (ordZ α) s ∈ ltFam S G Xd ↔ s = ltSet S G Xd α :=
  ⟨fun h ↦ ltFam_functional h (mem_ltFam.2 ⟨α, hα, rfl⟩),
    fun h ↦ h ▸ mem_ltFam.2 ⟨α, hα, rfl⟩⟩

theorem pair_mem_levFam_iff (hS : HSHull S) (hG : IsGenericM S G) {Xd : S} {α : Stage}
    (hα : StIn S α) (E : Finset ℕ) {s : ZFSet.{0}} :
    ZFSet.pair (ZFSet.pair (ordZ α) (cSetV S G α E)) s ∈ levFam S G Xd ↔
      s = levSet S G Xd α E :=
  ⟨fun h ↦ levFam_functional hS hG h (mem_levFam.2 ⟨α, hα, E, rfl⟩),
    fun h ↦ h ▸ mem_levFam.2 ⟨α, hα, E, rfl⟩⟩

theorem pair_mem_levOrdFam_iff (hS : HSHull S) (hG : IsGenericM S G) {Xd : S} {α : Stage}
    (hα : StIn S α) (E : Finset ℕ) {r : ZFSet.{0}} :
    ZFSet.pair (ZFSet.pair (ordZ α) (cSetV S G α E)) r ∈ levOrdFam S G Xd ↔
      r = levOrd S G Xd α E :=
  ⟨fun h ↦ levOrdFam_functional hS hG h (mem_levOrdFam.2 ⟨α, hα, E, rfl⟩),
    fun h ↦ h ▸ mem_levOrdFam.2 ⟨α, hα, E, rfl⟩⟩

end Helpers

/-! ### Decoding at `(ordZ α, cSetV S G α E)` -/

section Decode

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}
  (hS : HSHull2 S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
  {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}}
  (hHd : Hd ∈ S ∧ hsData.IsName Hd ∧ hsData.HS Hd) (hHdv : hval S G Hd = h)
  (hE₀ : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ ((∅ : Finset ℕ) : Set ℕ))) ≤
    hsData.sym Hd)
  (hσ : IsSigmaHilbN (modelNOf S G) h) {Xd : S}
  (hXd1 : hsData.IsName Xd.1) (hXd2 : hsData.HS Xd.1) (hXdv : hval S G Xd.1 = ipsX h)

local notation "𝔖" => hsSystem hS hG hα hh hHd hHdv (E₀ := ∅) hE₀ hσ

include hXd1 hXd2 hXdv in
/-- **`S_{α,E}` in `N`** (for both `E = ∅` and `E ≠ ∅`). -/
theorem uInSZ_iff (E : Finset ℕ) (y : ZFSet.{0}) :
    UInSZ (modelNOf S G) (hsUP S G h Xd) (ordZ α) (cSetV S G α E) y ↔
      ∃ hy : y ∈ ipsX h, embed hh ⟨y, hy⟩ ∈ (𝔖).S E := by
  unfold UInSZ
  change y ∈ ipsX h ∧ _ ↔ _
  rcases E.eq_empty_or_nonempty with rfl | hne
  · have hem : UIsEmptyZ (modelNOf S G) (cSetV S G α ∅) :=
      (uIsEmptyZ_cSetV_iff hS.toHSHull hG hα ∅).2 rfl
    simp only [hem, true_and, not_true_eq_false, false_and, or_false]
    constructor
    · rintro ⟨hy, s, -, hs, hys⟩
      obtain rfl := (pair_mem_ltFam_iff hα).1 hs
      exact ⟨hy, (hsCore_level_empty_iff hS hG hα hh hHd hHdv hE₀ Xd hXdv _).2
        ⟨⟨y, hy⟩, rfl, hys⟩⟩
    · rintro ⟨hy, hS'⟩
      obtain ⟨y', hy', hlt⟩ :=
        (hsCore_level_empty_iff hS hG hα hh hHd hHdv hE₀ Xd hXdv _).1 hS'
      obtain rfl := embed_injective hh hy'
      exact ⟨hy, ltSet S G Xd α, ltSet_mem_modelNOf hS.toHSHull hG hXd1 hXd2 hα,
        (pair_mem_ltFam_iff hα).2 rfl, hlt⟩
  · have hnem : ¬ UIsEmptyZ (modelNOf S G) (cSetV S G α E) := by
      rw [uIsEmptyZ_cSetV_iff hS.toHSHull hG hα E]
      exact hne.ne_empty
    simp only [hnem, false_and, not_false_eq_true, true_and, false_or]
    constructor
    · rintro ⟨hy, s, -, hs, hys⟩
      obtain rfl := (pair_mem_levFam_iff hS.toHSHull hG hα E).1 hs
      exact ⟨hy, (hsCore_level_nonempty_iff hS hG hα hh hHd hHdv hE₀ Xd hXdv hne _).2
        ⟨⟨y, hy⟩, rfl, hys⟩⟩
    · rintro ⟨hy, hS'⟩
      obtain ⟨y', hy', hlev⟩ :=
        (hsCore_level_nonempty_iff hS hG hα hh hHd hHdv hE₀ Xd hXdv hne _).1 hS'
      obtain rfl := embed_injective hh hy'
      exact ⟨hy, levSet S G Xd α E, levSet_mem_modelNOf hS.toHSHull hG hXd1 hXd2 hα E,
        (pair_mem_levFam_iff hS.toHSHull hG hα E).2 rfl, hlev⟩

include hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv in
/-- Direct set-level form of `UInSZ` for `E ≠ ∅`: membership in `levSet S G Xd α E`. -/
theorem uInSZ_nonempty_iff {E : Finset ℕ} (hE : E.Nonempty) (y : ZFSet.{0}) :
    UInSZ (modelNOf S G) (hsUP S G h Xd) (ordZ α) (cSetV S G α E) y ↔
      y ∈ levSet S G Xd α E := by
  rw [uInSZ_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv E y]
  constructor
  · rintro ⟨hy, hS'⟩
    obtain ⟨y', hy', hlev⟩ :=
      (hsCore_level_nonempty_iff hS hG hα hh hHd hHdv hE₀ Xd hXdv hE _).1 hS'
    obtain rfl := embed_injective hh hy'
    exact hlev
  · intro hlev
    have hy : y ∈ ipsX h := hXdv ▸ levSet_subset hlev
    exact ⟨hy, (hsCore_level_nonempty_iff hS hG hα hh hHd hHdv hE₀ Xd hXdv hE _).2
      ⟨⟨y, hy⟩, rfl, hlev⟩⟩

include hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv in
/-- Direct set-level form of `UInSZ` for `E = ∅`: membership in `ltSet S G Xd α`. -/
theorem uInSZ_empty_iff (y : ZFSet.{0}) :
    UInSZ (modelNOf S G) (hsUP S G h Xd) (ordZ α) ∅ y ↔ y ∈ ltSet S G Xd α := by
  rw [← cSetV_empty (S := S) (G := G) (α := α),
    uInSZ_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv ∅ y]
  constructor
  · rintro ⟨hy, hS'⟩
    obtain ⟨y', hy', hlt⟩ :=
      (hsCore_level_empty_iff hS hG hα hh hHd hHdv hE₀ Xd hXdv _).1 hS'
    obtain rfl := embed_injective hh hy'
    exact hlt
  · intro hlt
    have hy : y ∈ ipsX h := hXdv ▸ ltSet_subset hlt
    exact ⟨hy, (hsCore_level_empty_iff hS hG hα hh hHd hHdv hE₀ Xd hXdv _).2
      ⟨⟨y, hy⟩, rfl, hlt⟩⟩

include hXd1 hXd2 hXdv in
/-- **`L_{α,E}` in `N`.** -/
theorem uInLZ_iff (E : Finset ℕ) (z : Vec h) :
    UInLZ (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E) z.1 ↔ embed hh z ∈ (𝔖).L E := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hω := omega_mem_modelNOf hG hS.omega_mem
  constructor
  · rintro ⟨-, hall⟩
    refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    have hmN : natZ m ∈ modelNOf S G := hN.mem_trans (mem_omega_iff.2 ⟨m, rfl⟩) hω
    obtain ⟨y, -, hyS, hx, hy', m', hm', hd⟩ :=
      hall (natZ m) hmN (mem_omega_iff.2 ⟨m, rfl⟩)
    obtain rfl := natZ_injective hm'
    obtain ⟨hy'', hyS'⟩ := (uInSZ_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv E y).1 hyS
    refine ⟨_, hyS', ?_⟩
    rw [dist_eq_norm]
    exact hd.trans hm
  · intro hcl
    refine ⟨z.2, fun n _ hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := mem_omega_iff.1 hn
    obtain ⟨b, hb, hd⟩ := Metric.mem_closure_iff.1 hcl (1 / ((m : ℝ) + 1)) (by positivity)
    obtain ⟨y, rfl⟩ := (𝔖).S_subset_inN E hb
    refine ⟨y.1, hN.mem_trans y.2 (hh.ipsX_mem_N hN),
      (uInSZ_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv E y.1).2 ⟨y.2, hb⟩,
      z.2, y.2, m, rfl, ?_⟩
    rwa [dist_eq_norm] at hd

include hXd1 hXd2 hXdv in
/-- **`N_{α,E}` in `N`**: `UInMZ (ordZ α) (cSetV α E) z ↔ (𝔖 α).Q E (j z) = j z`. -/
theorem uInMZ_iff (E : Finset ℕ) (z : Vec h) :
    UInMZ (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E) z.1 ↔
      (𝔖).Q E (embed hh z) = embed hh z := by
  have hd : Dense (aAt hG hα) := dense_aAt hS.toHSHull hG hα
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hXN : ∀ y : Vec h, y.1 ∈ modelNOf S G := fun y ↦ hN.mem_trans y.2 (hh.ipsX_mem_N hN)
  rw [(𝔖).Q_apply_eq_self_iff hd (Finset.empty_subset E)]
  unfold UInMZ
  rw [uInLZ_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv]
  refine and_congr Iff.rfl ⟨fun H n hn y hy ↦ ?_, fun H a _ ha c' hc' herase y _ hyS ↦ ?_⟩
  · rw [Finset.sdiff_empty] at hn
    refine (𝔖).orth_L_of_orth_S (fun y' hy' ↦ ?_) y hy
    obtain ⟨y'', rfl⟩ := (𝔖).S_subset_inN _ hy'
    have hgN : gVal S G (α, n) ∈ modelNOf S G :=
      hN.mem_trans (mem_cSetV.2 ⟨n, hn, rfl⟩) (cSetV_mem_modelNOf hS.toHSHull hG hα E)
    have hc'N := cSetV_mem_modelNOf hS.toHSHull hG hα (E \ {n})
    have := H (gVal S G (α, n)) hgN (mem_cSetV.2 ⟨n, hn, rfl⟩) _ hc'N
      ((uErasedZ_cSetV_iff hS.toHSHull hG hα hc'N).2 rfl) y''.1 (hXN y'')
      ((uInSZ_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv _ _).2 ⟨y''.2, hy'⟩)
    exact (uOrthZ_iff (P := hsUP S G h Xd) hh y'' z).1 this
  · obtain ⟨n, hn, rfl⟩ := mem_cSetV.1 ha
    obtain rfl := (uErasedZ_cSetV_iff hS.toHSHull hG hα hc').1 herase
    obtain ⟨hy, hyS'⟩ := (uInSZ_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv _ _).1 hyS
    refine (uOrthZ_iff (P := hsUP S G h Xd) hh ⟨y, hy⟩ z).2 ?_
    exact H n (by rwa [Finset.sdiff_empty]) _ ((𝔖).S_subset_L _ hyS')

include hXd1 hXd2 hXdv in
/-- **`Q_{α,E}` in `N`**: `UIsQZ (ordZ α) (cSetV α E) v w ↔ (𝔖 α).Q E (j v) = j w`. -/
theorem uIsQZ_iff (E : Finset ℕ) (v w : Vec h) :
    UIsQZ (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E) v.1 w.1 ↔
      (𝔖).Q E (embed hh v) = embed hh w := by
  have hd : Dense (aAt hG hα) := dense_aAt hS.toHSHull hG hα
  have hN := isTransitive_modelNOf (S := S) (G := G)
  rw [Q_eq_iff_of_inN (𝔖) hd (Finset.empty_subset E)]
  unfold UIsQZ
  rw [uInMZ_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv]
  refine and_congr Iff.rfl ⟨fun H ↦ ?_, fun H z _ hzM ↦ ?_⟩
  · rintro _ ⟨z, rfl⟩ hz
    exact (uSameIpZ_iff (P := hsUP S G h Xd) hh v w z).1
      (H z.1 (hN.mem_trans z.2 (hh.ipsX_mem_N hN))
        ((uInMZ_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv E z).2 hz))
  · let z' : Vec h := ⟨z, hzM.1.1⟩
    exact (uSameIpZ_iff (P := hsUP S G h Xd) hh v w z').2
      (H _ ⟨z', rfl⟩ ((uInMZ_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv E z').1 hzM))

include hXd1 hXd2 hXdv in
/-- **`Q_{α,E}[S_{α,E}]` in `N`** (for every `E : Finset ℕ`). -/
theorem uListSet_iff (E : Finset ℕ) (w : Vec h) :
    UListSet (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E) w.1 ↔
      embed hh w ∈ (𝔖).Q E '' (𝔖).S E := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  constructor
  · rintro ⟨-, v, -, hvS, hQ⟩
    obtain ⟨hv, hvS'⟩ := (uInSZ_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv E v).1 hvS
    exact ⟨_, hvS',
      (uIsQZ_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv E ⟨v, hv⟩ w).1 hQ⟩
  · rintro ⟨x, hx, hQ⟩
    obtain ⟨v, rfl⟩ := (𝔖).S_subset_inN E hx
    exact ⟨w.2, v.1, hN.mem_trans v.2 (hh.ipsX_mem_N hN),
      (uInSZ_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv E v.1).2 ⟨v.2, hx⟩,
      (uIsQZ_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv E v w).2 hQ⟩

include hXd1 hXd2 hXdv in
/-- **`Q_{α,∅}[S_{α,∅}]` in `N`** via `UListSet0`. -/
theorem uListSet0_iff (w : Vec h) :
    UListSet0 (P := hsUP S G h Xd) hh (ordZ α) w.1 ↔
      embed hh w ∈ (𝔖).Q ∅ '' (𝔖).S ∅ := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have h0 : (∅ : ZFSet.{0}) ∈ modelNOf S G :=
    empty_mem_of_omega_mem hN (omega_mem_modelNOf hG hS.omega_mem)
  rw [← uListSet_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv ∅ w, cSetV_empty]
  constructor
  · rintro ⟨e, heN, hem, hL⟩
    rwa [(uIsEmptyZ_iff_eq_empty hN heN).1 hem] at hL
  · intro hL
    exact ⟨∅, h0, (uIsEmptyZ_iff_eq_empty hN h0).2 rfl, hL⟩

end Decode

end OnbCohen.HS
