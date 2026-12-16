import OnbCohen.HS.EvFamHull
import OnbCohen.Hilbert.Templates

/-!
# L13: the value `Ev` of `evFam` in `N` (Push H3c, part 3)

Design `hs-design.md` §4 L13 (i). Port of `Hilbert/EvLemma.lean` (Lemma ev(b)) to the flat
Holy–Schilhan system, for ONE cross-stage family. `S` is a countable hull with `HSHull S`, `G` a
generic filter.

## Main definitions
* `hval S G σ`: the value `(coll σ)^G` of a hull element (`∅` off `S`; the HS analogue of the
  Cohen run's `valOf`).
* `tupV S G α ι = {(i, g_{α, ι i}) : i < k}`: the tuple of generics.
* `evVal S G ρ = hval S G (evFam ρ)`: the evaluation family `Ev`.

## Main results
* `val_coll_tupNameH`: the collapsed tuple name has value `tupV`.
* **`mem_evVal`**: `Ev = {(((α, tupV α ι), coll τ), (ι · τ)^G) : α in S, ι injective,
  τ ∈ S ∩ tmplSetH α k ρ}`.
* **`evVal_functional`**, **`evVal_apply`**: `Ev` is single-valued (the key determines `α` by
  `ordZ_injective`, `k` and `ι` by L2 `gVal_injective`, `τ` by injectivity of the collapse), and
  `Ev((α, tupV α ι), coll τ) = (ι · τ)^G`.
* **`evVal_mem_modelNOf`**, **`hasSupp_evVal`**: `Ev ∈ N` with empty support;
  `hasSupp_tmplActH`: `(ι · τ)^G` has support `{α} × ι[k]`.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Forcing.Named

/-- The ordered-pair name (`Cohen.pairName` at `hsData`). -/
local notation "opN" => Cohen.pairName hsData

section Defs

variable (S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}) [Countable S]
  (G : Set (Hull.Model S))

open Classical in
/-- The value `(coll σ)^G` of a hull element (`∅` off `S`; never used there). -/
noncomputable def hval (σ : ZFSet.{0}) : ZFSet.{0} :=
  if hσ : σ ∈ S then val (GzOf S G) (coll S ⟨σ, hσ⟩).1 else ∅

/-- The tuple `{(i, g_{α, ι i}) : i < k}` of generics at stage `α`. -/
noncomputable def tupV (α : Stage) {k : ℕ} (ι : Fin k → ℕ) : ZFSet.{0} :=
  ZFSet.range fun i : Fin k ↦ ZFSet.pair (natZ i) (gVal S G (α, ι i))

/-- **The evaluation family `Ev`**: the value of the collapsed `evFam ρ`. -/
noncomputable def evVal (ρ : ZFSet.{0}) : ZFSet.{0} := hval S G (evFam ρ)

end Defs

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

theorem hval_of_mem {σ : ZFSet.{0}} (hσ : σ ∈ S) :
    hval S G σ = val (GzOf S G) (coll S ⟨σ, hσ⟩).1 := by
  simp [hval, hσ]

/-! ### Tuples of generics -/

theorem mem_tupV {α : Stage} {k : ℕ} {ι : Fin k → ℕ} {z : ZFSet.{0}} :
    z ∈ tupV S G α ι ↔ ∃ i : Fin k, z = ZFSet.pair (natZ i) (gVal S G (α, ι i)) := by
  rw [tupV, ZFSet.mem_range]
  exact ⟨fun ⟨j, h⟩ ↦ ⟨j, h.symm⟩, fun ⟨j, h⟩ ↦ ⟨j, h.symm⟩⟩

theorem pair_mem_tupV {α : Stage} {k : ℕ} {ι : Fin k → ℕ} {x y : ZFSet.{0}} :
    ZFSet.pair x y ∈ tupV S G α ι ↔ ∃ i : Fin k, x = natZ i ∧ y = gVal S G (α, ι i) := by
  rw [mem_tupV]
  exact exists_congr fun i ↦ ZFSet.pair_inj

/-- Equal tuples have the same length. -/
theorem tupV_eq_length {α₁ α₂ : Stage} {k₁ k₂ : ℕ} {ι₁ : Fin k₁ → ℕ} {ι₂ : Fin k₂ → ℕ}
    (heq : tupV S G α₁ ι₁ = tupV S G α₂ ι₂) : k₁ = k₂ := by
  have hle : ∀ {α β : Stage} {a b : ℕ} {f : Fin a → ℕ} {g : Fin b → ℕ},
      tupV S G α f = tupV S G β g → a ≤ b := by
    intro α β a b f g h
    by_contra hlt
    have hba : b < a := Nat.lt_of_not_le hlt
    have hmem : ZFSet.pair (natZ b) (gVal S G (α, f ⟨b, hba⟩)) ∈ tupV S G β g := by
      rw [← h]
      exact pair_mem_tupV.2 ⟨⟨b, hba⟩, rfl, rfl⟩
    obtain ⟨j, hj, -⟩ := pair_mem_tupV.1 hmem
    have : b = j.1 := Cohen.natZ_injective hj
    omega
  exact le_antisymm (hle heq) (hle heq.symm)

/-- **The tuple of generics determines the index tuple** (L2, `gVal_injective`). -/
theorem tupV_injective (hS : HSHull S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    {k : ℕ} {ι₁ ι₂ : Fin k → ℕ} (heq : tupV S G α ι₁ = tupV S G α ι₂) : ι₁ = ι₂ := by
  funext i
  have hmem : ZFSet.pair (natZ i.1) (gVal S G (α, ι₁ i)) ∈ tupV S G α ι₂ := by
    rw [← heq]
    exact pair_mem_tupV.2 ⟨i, rfl, rfl⟩
  obtain ⟨j, hj, hg⟩ := pair_mem_tupV.1 hmem
  have hij : i = j := Fin.ext (Cohen.natZ_injective hj)
  rw [← hij] at hg
  exact (Prod.mk.inj (gVal_injective hS hG (ℓ := (α, ι₁ i)) (ℓ' := (α, ι₂ i)) hα hα hg)).2

theorem val_coll_tupEntryH (hS : HSHull S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    (i n : ℕ) (h : tupEntryH α i n ∈ S) :
    val (GzOf S G) (coll S ⟨tupEntryH α i n, h⟩).1 =
      ZFSet.pair (natZ i) (gVal S G (α, n)) := by
  have h1 : val (GzOf S G) (coll S ⟨hsData.chk (natZ i),
      chk_mem_hull S (Hull.natZ_mem S i)⟩).1 = natZ i :=
    (val_coll_chk_of hG ⟨natZ i, Hull.natZ_mem S i⟩).trans (Hull.collapse_natZ S i)
  refine (val_coll_pairName hG (σ := ⟨_, chk_mem_hull S (Hull.natZ_mem S i)⟩)
    (τ := ⟨_, gName_mem_hull hS (ℓ := (α, n)) hα⟩) (hsData.isName_check _)
    (isName_gName _)).trans ?_
  rw [h1, val_coll_gName hS hG (α, n) hα]

/-- **The collapsed tuple name has value `tupV`.** -/
theorem val_coll_tupNameH (hS : HSHull S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    {k : ℕ} (ι : Fin k → ℕ) (h : tupNameH α ι ∈ S) :
    val (GzOf S G) (coll S ⟨tupNameH α ι, h⟩).1 = tupV S G α ι := by
  ext z
  refine (mem_val_coll_oneName hG (A := ZFSet.range fun i : Fin k ↦ tupEntryH α i (ι i)) h
    fun a ha ↦ ?_).trans ?_
  · obtain ⟨i, rfl⟩ := mem_range_tupEntry.1 ha
    exact isName_tupEntryH α _ _
  rw [mem_tupV]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, hi⟩ := mem_range_tupEntry.1 ha
    refine ⟨i, ?_⟩
    have haeq : a = ⟨tupEntryH α i (ι i), tupEntryH_mem_hull hS hα _ _⟩ := Subtype.ext hi
    rw [haeq]
    exact val_coll_tupEntryH hS hG hα _ _ _
  · rintro ⟨i, rfl⟩
    exact ⟨⟨_, tupEntryH_mem_hull hS hα i (ι i)⟩, mem_range_tupEntry.2 ⟨i, rfl⟩,
      (val_coll_tupEntryH hS hG hα _ _ _).symm⟩

/-! ### Members of `evFamSet` in the hull and their values -/

omit [Countable S] in
theorem evPairH_mem_hull (hS : HSHull S) {α : Stage} (hα : StIn S α) {k : ℕ}
    (ι : Cohen.InjIdx k) {ρ : ZFSet.{0}} (τ : S) (hτ : τ.1 ∈ tmplSetH α k ρ) :
    evPairH α ι.1 ι.2 τ.1 ∈ S :=
  pairName_mem_hull
    ⟨_, pairName_mem_hull
      ⟨_, pairName_mem_hull ⟨_, chk_mem_hull S hα⟩ ⟨_, tupNameH_mem_hull hS hα ι.1⟩⟩
      ⟨_, chk_mem_hull S τ.2⟩⟩
    ⟨_, tmplActH_mem_hull hS hα ι.2 τ.2 hτ⟩

/-- The value of a collapsed member of `evFamSet`:
`(((α, tupV α ι), coll τ), (ι · τ)^G)`. -/
theorem val_coll_evPairH (hS : HSHull S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    {k : ℕ} (ι : Cohen.InjIdx k) {ρ : ZFSet.{0}} (τ : S) (hτ : τ.1 ∈ tmplSetH α k ρ)
    (h : evPairH α ι.1 ι.2 τ.1 ∈ S) :
    val (GzOf S G) (coll S ⟨evPairH α ι.1 ι.2 τ.1, h⟩).1 =
      ZFSet.pair (ZFSet.pair (ZFSet.pair (ordZ α) (tupV S G α ι.1)) (coll S τ).1)
        (hval S G (tmplActH α ι.1 ι.2 τ.1)) := by
  have h0 : hsData.chk (ordZ α) ∈ S := chk_mem_hull S hα
  have h1 : tupNameH α ι.1 ∈ S := tupNameH_mem_hull hS hα ι.1
  have h2 : hsData.chk τ.1 ∈ S := chk_mem_hull S τ.2
  have h3 : tmplActH α ι.1 ι.2 τ.1 ∈ S := tmplActH_mem_hull hS hα ι.2 τ.2 hτ
  have h01 : opN (hsData.chk (ordZ α)) (tupNameH α ι.1) ∈ S :=
    pairName_mem_hull ⟨_, h0⟩ ⟨_, h1⟩
  have h012 : opN (opN (hsData.chk (ordZ α)) (tupNameH α ι.1)) (hsData.chk τ.1) ∈ S :=
    pairName_mem_hull ⟨_, h01⟩ ⟨_, h2⟩
  have hN01 : hsData.IsName (opN (hsData.chk (ordZ α)) (tupNameH α ι.1)) :=
    Cohen.isName_pairName (hsData.isName_check _) (isName_tupNameH α ι.1)
  have e1 : val (GzOf S G) (coll S ⟨_, h01⟩).1 = ZFSet.pair (ordZ α) (tupV S G α ι.1) := by
    refine (val_coll_pairName hG (σ := ⟨_, h0⟩) (τ := ⟨_, h1⟩) (hsData.isName_check _)
      (isName_tupNameH α ι.1)).trans ?_
    have hc : val (GzOf S G) (coll S ⟨hsData.chk (ordZ α), h0⟩).1 = ordZ α :=
      (val_coll_chk_of hG ⟨ordZ α, hα⟩).trans (coll_ordZ hS.omega_mem hα)
    rw [hc, val_coll_tupNameH hS hG hα ι.1 h1]
  have e2 : val (GzOf S G) (coll S ⟨_, h012⟩).1 =
      ZFSet.pair (ZFSet.pair (ordZ α) (tupV S G α ι.1)) (coll S τ).1 := by
    refine (val_coll_pairName hG (σ := ⟨_, h01⟩) (τ := ⟨_, h2⟩) hN01
      (hsData.isName_check _)).trans ?_
    have hc : val (GzOf S G) (coll S ⟨hsData.chk τ.1, h2⟩).1 = (coll S τ).1 :=
      val_coll_chk_of hG τ
    rw [e1, hc]
  refine (val_coll_pairName hG (σ := ⟨_, h012⟩) (τ := ⟨_, h3⟩)
    (Cohen.isName_pairName hN01 (hsData.isName_check _)) (isName_tmplActH ι.2 hτ)).trans ?_
  rw [e2, hval_of_mem h3]

/-! ### The evaluation family `Ev` -/

/-- **The members of `Ev = evVal S G ρ`**: exactly the
`(((α, tupV α ι), coll τ), (ι · τ)^G)` for a stage `α` in `S`, `k : ℕ`, an injective
`ι : Fin k → ℕ` and a hull template `τ ∈ S ∩ tmplSetH α k ρ`. -/
theorem mem_evVal (hS : HSHull S) (hG : IsGenericM S G) {ρ : ZFSet.{0}} (hρ : ρ ∈ S)
    {z : ZFSet.{0}} :
    z ∈ evVal S G ρ ↔ ∃ α, StIn S α ∧ ∃ (k : ℕ) (ι : Cohen.InjIdx k) (τ : S),
      τ.1 ∈ tmplSetH α k ρ ∧
        z = ZFSet.pair (ZFSet.pair (ZFSet.pair (ordZ α) (tupV S G α ι.1)) (coll S τ).1)
          (hval S G (tmplActH α ι.1 ι.2 τ.1)) := by
  have hev : evFam ρ ∈ S := evFam_mem_hull hS hρ
  rw [evVal, hval_of_mem hev]
  refine (mem_val_coll_oneName hG (A := evFamSet ρ) hev
    fun a ha ↦ isName_of_mem_evFamSet ha).trans ?_
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨α, k, ι, τ, hτ, haeq⟩ := mem_evFamSet.1 ha
    have hpS : opN (opN (opN (hsData.chk (ordZ α)) (tupNameH α ι.1)) (hsData.chk τ))
        (tmplActH α ι.1 ι.2 τ) ∈ S := by
      have h := a.2
      rw [haeq] at h
      exact h
    obtain ⟨h012, -⟩ := Hilbert.mem_of_pairName_mem_hull S hpS
    obtain ⟨h01, hchkτ⟩ := Hilbert.mem_of_pairName_mem_hull S h012
    obtain ⟨hchkα, -⟩ := Hilbert.mem_of_pairName_mem_hull S h01
    have hτS : τ ∈ S := mem_of_chk_mem_hull S hchkτ
    have hα : StIn S α := mem_of_chk_mem_hull S hchkα
    refine ⟨α, hα, k, ι, ⟨τ, hτS⟩, hτ, ?_⟩
    have haeq' : a = ⟨evPairH α ι.1 ι.2 τ, hpS⟩ := Subtype.ext haeq
    rw [haeq']
    exact val_coll_evPairH hS hG hα ι ⟨τ, hτS⟩ hτ hpS
  · rintro ⟨α, hα, k, ι, τ, hτ, rfl⟩
    have hpS := evPairH_mem_hull hS hα ι τ hτ
    exact ⟨⟨_, hpS⟩, mem_evFamSet.2 ⟨α, k, ι, τ.1, hτ, rfl⟩,
      (val_coll_evPairH hS hG hα ι τ hτ hpS).symm⟩

/-- Every member of `Ev` is a Kuratowski pair. -/
theorem evVal_isPair (hS : HSHull S) (hG : IsGenericM S G) {ρ : ZFSet.{0}} (hρ : ρ ∈ S)
    {z : ZFSet.{0}} (hz : z ∈ evVal S G ρ) : ∃ u y, z = ZFSet.pair u y := by
  obtain ⟨α, -, k, ι, τ, -, rfl⟩ := (mem_evVal hS hG hρ).1 hz
  exact ⟨_, _, rfl⟩

/-- **`Ev` is single-valued**: the key `((α, tupV α ι), coll τ)` determines `α`
(`ordZ_injective`), `k` and `ι` (L2), and `τ` (the collapse is injective). -/
theorem evVal_functional (hS : HSHull S) (hG : IsGenericM S G) {ρ : ZFSet.{0}} (hρ : ρ ∈ S)
    {u y₁ y₂ : ZFSet.{0}} (h₁ : ZFSet.pair u y₁ ∈ evVal S G ρ)
    (h₂ : ZFSet.pair u y₂ ∈ evVal S G ρ) : y₁ = y₂ := by
  obtain ⟨α₁, hα₁, k₁, ι₁, τ₁, -, he₁⟩ := (mem_evVal hS hG hρ).1 h₁
  obtain ⟨α₂, hα₂, k₂, ι₂, τ₂, -, he₂⟩ := (mem_evVal hS hG hρ).1 h₂
  obtain ⟨hu₁, rfl⟩ := ZFSet.pair_inj.1 he₁
  obtain ⟨hu₂, rfl⟩ := ZFSet.pair_inj.1 he₂
  obtain ⟨hkey, hcoll⟩ := ZFSet.pair_inj.1 (hu₁.symm.trans hu₂)
  obtain ⟨hord, htup⟩ := ZFSet.pair_inj.1 hkey
  have hα : α₁ = α₂ := ordZ_injective hord
  subst hα
  have hk : k₁ = k₂ := tupV_eq_length htup
  subst hk
  have hι : ι₁ = ι₂ := Subtype.ext (tupV_injective hS hG hα₁ htup)
  subst hι
  have hτ : τ₁ = τ₂ := Hull.collapse_injective S hcoll
  subst hτ
  rfl

/-- **The evaluation equation**: for a stage `α` in `S`, an injective `ι` and a hull template
`τ`, `(((α, tupV α ι), coll τ), y) ∈ Ev ↔ y = (ι · τ)^G`. -/
theorem evVal_apply (hS : HSHull S) (hG : IsGenericM S G) {ρ : ZFSet.{0}} (hρ : ρ ∈ S)
    {α : Stage} (hα : StIn S α) {k : ℕ} (ι : Cohen.InjIdx k) (τ : S)
    (hτ : τ.1 ∈ tmplSetH α k ρ) {y : ZFSet.{0}} :
    ZFSet.pair (ZFSet.pair (ZFSet.pair (ordZ α) (tupV S G α ι.1)) (coll S τ).1) y ∈
        evVal S G ρ ↔
      y = hval S G (tmplActH α ι.1 ι.2 τ.1) := by
  constructor
  · intro h
    exact evVal_functional hS hG hρ h ((mem_evVal hS hG hρ).2 ⟨α, hα, k, ι, τ, hτ, rfl⟩)
  · rintro rfl
    exact (mem_evVal hS hG hρ).2 ⟨α, hα, k, ι, τ, hτ, rfl⟩

/-- `Ev ∈ N`. -/
theorem evVal_mem_modelNOf (hS : HSHull S) {ρ : ZFSet.{0}} (hρ : ρ ∈ S) :
    evVal S G ρ ∈ modelNOf S G := by
  rw [evVal, hval_of_mem (evFam_mem_hull hS hρ)]
  exact val_coll_mem_modelNOf (isName_evFam ρ) (hs_evFam ρ)

/-- **`Ev` has empty support** (`evFam ρ` is fixed by every group element). -/
theorem hasSupp_evVal (hS : HSHull S) {ρ : ZFSet.{0}} (hρ : ρ ∈ S) :
    HasSupp S G ∅ (evVal S G ρ) :=
  ⟨⟨evFam ρ, evFam_mem_hull hS hρ⟩, isName_evFam ρ, hs_evFam ρ,
    (hval_of_mem (evFam_mem_hull hS hρ)).symm, by rw [sym_evFam]; exact le_top⟩

/-- The value of a relabelled hull template `ι · τ` at a stage of `S` has support
`{α} × ι[k]`. -/
theorem hasSupp_tmplActH (hS : HSHull S) {α : Stage} (hα : StIn S α) {k : ℕ}
    (ι : Cohen.InjIdx k) {ρ : ZFSet.{0}} (τ : S) (hτ : τ.1 ∈ tmplSetH α k ρ) :
    HasSupp S G (({α} : Set Stage) ×ˢ Set.range ι.1) (hval S G (tmplActH α ι.1 ι.2 τ.1)) :=
  ⟨⟨_, tmplActH_mem_hull hS hα ι.2 τ.2 hτ⟩, isName_tmplActH ι.2 hτ, hs_tmplActH ι.2 hτ,
    (hval_of_mem _).symm, fix_image_le_sym_tmplActH ι.2 hτ⟩

end OnbCohen.HS
