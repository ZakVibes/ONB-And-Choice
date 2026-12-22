import OnbCohen.HS.DCEnumV
import OnbCohen.Forcing.Reservoir

/-!
# L13 (i): templates, the template action and the cross-stage name `evFam` (Push H3c, part 1)

Design `hs-design.md` §4 L13 (i), (ii). Everything here is in `V` (no hull, no generic); it is the
port of `Hilbert/Templates.lean` (item 1) and `Hilbert/EvName.lean` (`tmplAct`, `evDot`) to the
flat Holy–Schilhan system, with ONE name for all stages.

## Main definitions
* `tmplLab α k`: the finite set of labels `{α} × {0, …, k - 1}`.
* `tmplSetH α k ρ`: the templates at stage `α` of size `k`: HS names of name rank `< nrk ρ` fixed
  by `fix ({α} × k)`.
* `tmplActH α ι hι τ`: the relabelled template `ι · τ := π · τ` for any `π` with
  `π α i = ι i` (`i < k`); independent of `π` (`tmplActH_eq_actName`).
* `tupEntryH α i n = op(ǐ, ġ_{α,n})`, `tupNameH α ι = oneName {op(ǐ, ġ_{α, ι i}) : i < k}`.
* `evPairH α ι hι τ = op(op(op(α̌, tupNameH α ι), τ̌), ι · τ)`, `evBaseH α k τ` (the case
  `ι = id`), `evFamSet ρ` (all `evPairH`), **`evFam ρ = oneName (evFamSet ρ)`**.

## Main results
* `mem_tmplSetH`; `tmplActH_eq_actName`, `actName_tmplActH`, `fix_image_le_sym_tmplActH`,
  `tmplActH_mem_resv`.
* `actName_tupNameH`, `tupNameH_injective`.
* `mem_evFamSet`, `mem_evFamSet_iff_orbit`; **`sym_evFam : hsData.sym (evFam ρ) = ⊤`**,
  `isName_evFam`, `hs_evFam`.
-/

open ZFSet Equiv

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData

/-- The ordered-pair name (`Cohen.pairName` at `hsData`). -/
local notation "opN" => Cohen.pairName hsData

/-! ### Templates -/

/-- The labels `{α} × {0, …, k - 1}`. -/
noncomputable def tmplLab (α : Stage) (k : ℕ) : Finset Label :=
  ({α} : Finset Stage) ×ˢ Finset.range k

theorem mem_tmplLab {α β : Stage} {k n : ℕ} : ((β, n) : Label) ∈ tmplLab α k ↔ β = α ∧ n < k := by
  simp only [tmplLab, Finset.mem_product, Finset.mem_singleton, Finset.mem_range]

theorem coe_tmplLab (α : Stage) (k : ℕ) :
    ((tmplLab α k : Finset Label) : Set Label) =
      ({α} : Set Stage) ×ˢ ((Finset.range k : Finset ℕ) : Set ℕ) := by
  simp only [tmplLab, Finset.coe_product, Finset.coe_singleton]

theorem mem_tmplLabSet {α β : Stage} {k n : ℕ} :
    ((β, n) : Label) ∈ ({α} : Set Stage) ×ˢ ((Finset.range k : Finset ℕ) : Set ℕ) ↔
      β = α ∧ n < k := by
  simp only [Set.mem_prod, Set.mem_singleton_iff, Finset.coe_range, Set.mem_Iio]

/-- **Templates at stage `α` of size `k`**: the names of the reservoir `resv ρ` (HS names of
name rank `< nrk ρ`) literally fixed by `fix ({α} × k)`. -/
noncomputable def tmplSetH (α : Stage) (k : ℕ) (ρ : ZFSet.{0}) : ZFSet.{0} :=
  hsData.fixedSet (labsetZ (tmplLab α k)) ρ

/-- The defining form (reservoir + the symbol `stab` at the coded label set). -/
theorem mem_tmplSetH' {α : Stage} {k : ℕ} {ρ τ : ZFSet.{0}} :
    τ ∈ tmplSetH α k ρ ↔ τ ∈ hsData.resv ρ ∧
      ∀ π ∈ hsData.sgOf (labsetZ (tmplLab α k)), hsData.actName π τ = τ :=
  mem_fixedSet

theorem mem_tmplSetH {α : Stage} {k : ℕ} {ρ τ : ZFSet.{0}} :
    τ ∈ tmplSetH α k ρ ↔ hsData.IsName τ ∧ hsData.HS τ ∧ nrk τ < nrk ρ ∧
      fix (({α} : Set Stage) ×ˢ ((Finset.range k : Finset ℕ) : Set ℕ)) ≤ hsData.sym τ := by
  rw [mem_tmplSetH', mem_resv, hsData_sgOf_labsetZ, coe_tmplLab, and_assoc, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl ?_))
  exact ⟨fun h π hπ ↦ (hsData.mem_sym π τ).2 (h π hπ),
    fun h π hπ ↦ (hsData.mem_sym π τ).1 (h hπ)⟩

theorem isName_of_mem_tmplSetH {α : Stage} {k : ℕ} {ρ τ : ZFSet.{0}} (h : τ ∈ tmplSetH α k ρ) :
    hsData.IsName τ := (mem_tmplSetH.1 h).1

theorem hs_of_mem_tmplSetH {α : Stage} {k : ℕ} {ρ τ : ZFSet.{0}} (h : τ ∈ tmplSetH α k ρ) :
    hsData.HS τ := (mem_tmplSetH.1 h).2.1

theorem nrk_lt_of_mem_tmplSetH {α : Stage} {k : ℕ} {ρ τ : ZFSet.{0}} (h : τ ∈ tmplSetH α k ρ) :
    nrk τ < nrk ρ := (mem_tmplSetH.1 h).2.2.1

theorem fix_le_sym_of_mem_tmplSetH {α : Stage} {k : ℕ} {ρ τ : ZFSet.{0}}
    (h : τ ∈ tmplSetH α k ρ) :
    fix (({α} : Set Stage) ×ˢ ((Finset.range k : Finset ℕ) : Set ℕ)) ≤ hsData.sym τ :=
  (mem_tmplSetH.1 h).2.2.2

theorem mem_resv_of_mem_tmplSetH {α : Stage} {k : ℕ} {ρ τ : ZFSet.{0}} (h : τ ∈ tmplSetH α k ρ) :
    τ ∈ hsData.resv ρ := (mem_tmplSetH'.1 h).1

/-! ### The template action `ι · τ` -/

/-- Every injection `ι : Fin k → ℕ` extends to an element of `Π_α` (identity off stage `α`). -/
theorem exists_hperm_extend (α : Stage) {k : ℕ} {ι : Fin k → ℕ} (hι : Function.Injective ι) :
    ∃ π : HPerm, π ∈ stagePerm α ∧ ∀ i : Fin k, π α i.1 = ι i := by
  let f : ℕ → ℕ := fun n ↦ if h : n < k then ι ⟨n, h⟩ else 0
  have hf : Set.InjOn f (Finset.range k) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    simp only [f, ha, hb, ↓reduceDIte] at hab
    exact congrArg Fin.val (hι hab)
  obtain ⟨π, hπ, hπf⟩ := exists_stagePermFix_extend α ∅ (Finset.range k) f hf
    (fun _ _ ↦ Finset.notMem_empty _) (fun _ _ ↦ Finset.notMem_empty _)
  refine ⟨π, hπ.1, fun i ↦ ?_⟩
  have := hπf i.1 (Finset.mem_range.2 i.isLt)
  simpa only [f, i.isLt, ↓reduceDIte] using this

/-- A chosen element of `Π_α` extending the injection `ι`. -/
noncomputable def extendH (α : Stage) {k : ℕ} (ι : Fin k → ℕ) (hι : Function.Injective ι) :
    HPerm :=
  (exists_hperm_extend α hι).choose

theorem extendH_mem_stagePerm (α : Stage) {k : ℕ} {ι : Fin k → ℕ} (hι : Function.Injective ι) :
    extendH α ι hι ∈ stagePerm α :=
  (exists_hperm_extend α hι).choose_spec.1

theorem extendH_apply {α : Stage} {k : ℕ} {ι : Fin k → ℕ} (hι : Function.Injective ι)
    (i : Fin k) : extendH α ι hι α i.1 = ι i :=
  (exists_hperm_extend α hι).choose_spec.2 i

/-- **Action of an injection on a template at stage `α`**: `ι · τ := π · τ` for an element `π`
with `π α i = ι i` for `i < k`. Independent of the choice of `π` for `τ ∈ tmplSetH α k ρ`
(`tmplActH_eq_actName`). -/
noncomputable def tmplActH (α : Stage) {k : ℕ} (ι : Fin k → ℕ) (hι : Function.Injective ι)
    (τ : ZFSet.{0}) : ZFSet.{0} :=
  hsData.actName (extendH α ι hι) τ

/-- **Independence of `π`**: for a template `τ` and ANY `π` with `π α i = ι i` (`i < k`; the
other stages and rows of `π` are irrelevant), `ι · τ = π · τ`. -/
theorem tmplActH_eq_actName {α : Stage} {k : ℕ} {ι : Fin k → ℕ} {hι : Function.Injective ι}
    {ρ τ : ZFSet.{0}} (hτ : τ ∈ tmplSetH α k ρ) {π : HPerm} (hπ : ∀ i : Fin k, π α i.1 = ι i) :
    tmplActH α ι hι τ = hsData.actName π τ := by
  have hdiff : π⁻¹ * extendH α ι hι ∈
      fix (({α} : Set Stage) ×ˢ ((Finset.range k : Finset ℕ) : Set ℕ)) := by
    rw [mem_fix']
    intro β n hn
    obtain ⟨hβ, hnk⟩ := mem_tmplLabSet.1 hn
    rw [hβ]
    change (π α)⁻¹ (extendH α ι hι α n) = n
    rw [extendH_apply hι ⟨n, hnk⟩, ← hπ ⟨n, hnk⟩, OnbCohen.perm_inv_apply]
  have hfix : hsData.actName (π⁻¹ * extendH α ι hι) τ = τ :=
    (hsData.mem_sym _ _).1 (fix_le_sym_of_mem_tmplSetH hτ hdiff)
  rw [tmplActH, ← mul_inv_cancel_left π (extendH α ι hι), hsData.mul_actName, hfix]

theorem tmplActH_congr {α : Stage} {k : ℕ} {ι₁ ι₂ : Fin k → ℕ} {h₁ : Function.Injective ι₁}
    {h₂ : Function.Injective ι₂} (h : ι₁ = ι₂) (τ : ZFSet.{0}) :
    tmplActH α ι₁ h₁ τ = tmplActH α ι₂ h₂ τ := by
  subst h
  rfl

theorem isName_tmplActH {α : Stage} {k : ℕ} {ι : Fin k → ℕ} (hι : Function.Injective ι)
    {ρ τ : ZFSet.{0}} (hτ : τ ∈ tmplSetH α k ρ) : hsData.IsName (tmplActH α ι hι τ) :=
  hsData.isName_actName _ (isName_of_mem_tmplSetH hτ)

theorem hs_tmplActH {α : Stage} {k : ℕ} {ι : Fin k → ℕ} (hι : Function.Injective ι)
    {ρ τ : ZFSet.{0}} (hτ : τ ∈ tmplSetH α k ρ) : hsData.HS (tmplActH α ι hι τ) :=
  hsData.hs_actName _ (hs_of_mem_tmplSetH hτ)

theorem nrk_tmplActH (α : Stage) {k : ℕ} (ι : Fin k → ℕ) (hι : Function.Injective ι)
    (τ : ZFSet.{0}) : nrk (tmplActH α ι hι τ) = nrk τ :=
  hsData.nrk_actName _ τ

theorem tmplActH_mem_resv {α : Stage} {k : ℕ} {ι : Fin k → ℕ} (hι : Function.Injective ι)
    {ρ τ : ZFSet.{0}} (hτ : τ ∈ tmplSetH α k ρ) : tmplActH α ι hι τ ∈ hsData.resv ρ :=
  (actName_mem_resv_iff _).2 (mem_resv_of_mem_tmplSetH hτ)

/-- Equivariance: `σ · (ι · τ) = (σ_α ∘ ι) · τ` for a template `τ`. -/
theorem actName_tmplActH (σ : HPerm) {α : Stage} {k : ℕ} {ι : Fin k → ℕ}
    (hι : Function.Injective ι) {ρ τ : ZFSet.{0}} (hτ : τ ∈ tmplSetH α k ρ) :
    hsData.actName σ (tmplActH α ι hι τ) =
      tmplActH α (σ α ∘ ι) ((σ α).injective.comp hι) τ := by
  rw [tmplActH, ← hsData.mul_actName]
  refine (tmplActH_eq_actName hτ fun i ↦ ?_).symm
  change σ α (extendH α ι hι α i.1) = σ α (ι i)
  rw [extendH_apply hι i]

/-- `fix ({α} × ι[k])` literally fixes `ι · τ` for a template `τ`. -/
theorem fix_image_le_sym_tmplActH {α : Stage} {k : ℕ} {ι : Fin k → ℕ}
    (hι : Function.Injective ι) {ρ τ : ZFSet.{0}} (hτ : τ ∈ tmplSetH α k ρ) :
    fix (({α} : Set Stage) ×ˢ Set.range ι) ≤ hsData.sym (tmplActH α ι hι τ) := by
  intro a ha
  rw [SymForcingData.mem_sym, tmplActH]
  have hconj : (extendH α ι hι)⁻¹ * a * extendH α ι hι ∈
      fix (({α} : Set Stage) ×ˢ ((Finset.range k : Finset ℕ) : Set ℕ)) := by
    rw [mem_fix']
    intro β n hn
    obtain ⟨hβ, hnk⟩ := mem_tmplLabSet.1 hn
    rw [hβ]
    have hπn : extendH α ι hι α n = ι ⟨n, hnk⟩ := extendH_apply hι ⟨n, hnk⟩
    have han : a α (ι ⟨n, hnk⟩) = ι ⟨n, hnk⟩ :=
      mem_fix'.1 ha α _ (Set.mk_mem_prod (Set.mem_singleton α) (Set.mem_range_self _))
    change (extendH α ι hι α)⁻¹ (a α (extendH α ι hι α n)) = n
    rw [hπn, han, ← hπn, OnbCohen.perm_inv_apply]
  have hfix : hsData.actName ((extendH α ι hι)⁻¹ * a * extendH α ι hι) τ = τ :=
    (hsData.mem_sym _ _).1 (fix_le_sym_of_mem_tmplSetH hτ hconj)
  calc hsData.actName a (hsData.actName (extendH α ι hι) τ)
      = hsData.actName (extendH α ι hι * ((extendH α ι hι)⁻¹ * a * extendH α ι hι)) τ := by
        rw [← hsData.mul_actName, ← mul_assoc, mul_inv_cancel_left]
    _ = hsData.actName (extendH α ι hι)
          (hsData.actName ((extendH α ι hι)⁻¹ * a * extendH α ι hι) τ) :=
        hsData.mul_actName _ _ _
    _ = hsData.actName (extendH α ι hι) τ := by rw [hfix]

/-! ### Tuple names -/

/-- The entry name `op(ǐ, ġ_{α,n})`. -/
noncomputable def tupEntryH (α : Stage) (i n : ℕ) : ZFSet.{0} :=
  opN (hsData.chk (natZ i)) (gName (α, n))

/-- **The tuple name** of `(g_{α, ι 0}, …, g_{α, ι (k-1)})`: the name
`oneName {op(ǐ, ġ_{α, ι i}) : i < k}` of the finite function `i ↦ g_{α, ι i}` on `k`. -/
noncomputable def tupNameH (α : Stage) {k : ℕ} (ι : Fin k → ℕ) : ZFSet.{0} :=
  hsData.oneName (ZFSet.range fun i : Fin k ↦ tupEntryH α i (ι i))

theorem mem_range_tupEntry {α : Stage} {k : ℕ} {ι : Fin k → ℕ} {z : ZFSet.{0}} :
    z ∈ ZFSet.range (fun i : Fin k ↦ tupEntryH α i (ι i)) ↔
      ∃ i : Fin k, z = tupEntryH α i (ι i) := by
  rw [ZFSet.mem_range]
  exact ⟨fun ⟨j, h⟩ ↦ ⟨j, h.symm⟩, fun ⟨j, h⟩ ↦ ⟨j, h.symm⟩⟩

theorem isName_tupEntryH (α : Stage) (i n : ℕ) : hsData.IsName (tupEntryH α i n) :=
  Cohen.isName_pairName (hsData.isName_check _) (isName_gName _)

theorem hs_tupEntryH (α : Stage) (i n : ℕ) : hsData.HS (tupEntryH α i n) :=
  Cohen.hs_pairName (hsData.hs_check _) (hs_gName _)

theorem actName_tupEntryH (π : HPerm) (α : Stage) (i n : ℕ) :
    hsData.actName π (tupEntryH α i n) = tupEntryH α i (π α n) := by
  rw [tupEntryH, Cohen.actName_pairName, hsData.actName_check, actName_gName]
  rfl

/-- `π · tupNameH α ι = tupNameH α (π_α ∘ ι)`. -/
theorem actName_tupNameH (π : HPerm) (α : Stage) {k : ℕ} (ι : Fin k → ℕ) :
    hsData.actName π (tupNameH α ι) = tupNameH α (fun i ↦ π α (ι i)) :=
  Cohen.actName_oneName_of π fun b ↦ by
    simp only [mem_range_tupEntry]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, (actName_tupEntryH π α i (ι i)).symm⟩
    · rintro ⟨a, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, actName_tupEntryH π α i (ι i)⟩

theorem isName_tupNameH (α : Stage) {k : ℕ} (ι : Fin k → ℕ) : hsData.IsName (tupNameH α ι) :=
  isName_oneName fun a ha ↦ by
    obtain ⟨i, rfl⟩ := mem_range_tupEntry.1 ha
    exact isName_tupEntryH α _ _

theorem hs_tupNameH (α : Stage) {k : ℕ} (ι : Fin k → ℕ) : hsData.HS (tupNameH α ι) := by
  classical
  refine hs_oneName (fun a ha ↦ ?_)
    (fix ((Finset.univ.image fun i : Fin k ↦ ((α, ι i) : Label) : Finset Label) : Set Label))
    (fix_mem_hsData_F _) fun π hπ a ha ↦ ?_
  · obtain ⟨i, rfl⟩ := mem_range_tupEntry.1 ha
    exact hs_tupEntryH α _ _
  · obtain ⟨i, rfl⟩ := mem_range_tupEntry.1 ha
    have h : π α (ι i) = ι i := mem_fix'.1 hπ α (ι i)
      (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    rw [actName_tupEntryH, h]
    exact mem_range_tupEntry.2 ⟨i, rfl⟩

theorem tupNameH_congr {α : Stage} {k : ℕ} {ι₁ ι₂ : Fin k → ℕ} (h : ι₁ = ι₂) :
    tupNameH α ι₁ = tupNameH α ι₂ := by
  rw [h]

/-- The tuple name determines the tuple (at a fixed stage and length). -/
theorem tupNameH_injective {α : Stage} {k : ℕ} {ι₁ ι₂ : Fin k → ℕ}
    (h : tupNameH α ι₁ = tupNameH α ι₂) : ι₁ = ι₂ := by
  have hset : ZFSet.range (fun i : Fin k ↦ tupEntryH α i (ι₁ i)) =
      ZFSet.range (fun i : Fin k ↦ tupEntryH α i (ι₂ i)) := oneName_injective h
  funext i
  have hmem : tupEntryH α i (ι₁ i) ∈ ZFSet.range (fun j : Fin k ↦ tupEntryH α j (ι₂ j)) :=
    hset ▸ mem_range_tupEntry.2 ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := mem_range_tupEntry.1 hmem
  obtain ⟨h1, h2⟩ := pairName_injective hj
  have hij : i = j := Fin.ext (Cohen.natZ_injective (SymForcingData.chk_injective h1))
  subst hij
  exact (Prod.mk.inj (gName_injective h2)).2

/-! ### The cross-stage evaluation name `evFam` -/

/-- A single member `op(op(op(α̌, tupNameH α ι), τ̌), ι · τ)` of `evFamSet`. -/
noncomputable def evPairH (α : Stage) {k : ℕ} (ι : Fin k → ℕ) (hι : Function.Injective ι)
    (τ : ZFSet.{0}) : ZFSet.{0} :=
  opN (opN (opN (hsData.chk (ordZ α)) (tupNameH α ι)) (hsData.chk τ)) (tmplActH α ι hι τ)

/-- The base member `op(op(op(α̌, tupNameH α id), τ̌), τ)`; its orbit under the whole group gives
the `(α, k, τ)` members of `evFamSet`. -/
noncomputable def evBaseH (α : Stage) (k : ℕ) (τ : ZFSet.{0}) : ZFSet.{0} :=
  opN (opN (opN (hsData.chk (ordZ α)) (tupNameH α fun i : Fin k ↦ i.1)) (hsData.chk τ)) τ

theorem evPairH_congr {α : Stage} {k : ℕ} {ι₁ ι₂ : Fin k → ℕ} {h₁ : Function.Injective ι₁}
    {h₂ : Function.Injective ι₂} (h : ι₁ = ι₂) (τ : ZFSet.{0}) :
    evPairH α ι₁ h₁ τ = evPairH α ι₂ h₂ τ := by
  subst h
  rfl

/-- Acting by `π` on the base member gives the member at `ι = π_α ∘ Fin.val`. -/
theorem actName_evBaseH (π : HPerm) {α : Stage} {k : ℕ} {ρ τ : ZFSet.{0}}
    (hτ : τ ∈ tmplSetH α k ρ) :
    hsData.actName π (evBaseH α k τ) =
      evPairH α (fun i : Fin k ↦ π α i.1) ((π α).injective.comp Fin.val_injective) τ := by
  have h3 : hsData.actName π τ =
      tmplActH α (fun i : Fin k ↦ π α i.1) ((π α).injective.comp Fin.val_injective) τ :=
    (tmplActH_eq_actName hτ fun _ ↦ rfl).symm
  rw [evBaseH, evPairH, Cohen.actName_pairName, Cohen.actName_pairName, Cohen.actName_pairName,
    actName_tupNameH, hsData.actName_check, hsData.actName_check, h3]

/-- The domain set of `evFam ρ`: all `evPairH α ι τ`, over all stages `α`, all `k`, injective
`ι : Fin k → ℕ` and templates `τ ∈ tmplSetH α k ρ`. -/
noncomputable def evFamSet (ρ : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.range fun x : (Σ α : Stage, Σ k : ℕ,
      Cohen.InjIdx k × {τ : ZFSet.{0} // τ ∈ tmplSetH α k ρ}) ↦
    evPairH x.1 x.2.2.1.1 x.2.2.1.2 x.2.2.2.1

/-- **The cross-stage evaluation name** `evFam ρ = oneName (evFamSet ρ)`. -/
noncomputable def evFam (ρ : ZFSet.{0}) : ZFSet.{0} := hsData.oneName (evFamSet ρ)

theorem mem_evFamSet {ρ z : ZFSet.{0}} :
    z ∈ evFamSet ρ ↔ ∃ (α : Stage) (k : ℕ) (ι : Cohen.InjIdx k) (τ : ZFSet.{0}),
      τ ∈ tmplSetH α k ρ ∧ z = evPairH α ι.1 ι.2 τ := by
  rw [evFamSet, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨α, k, ι, ⟨τ, hτ⟩⟩, rfl⟩
    exact ⟨α, k, ι, τ, hτ, rfl⟩
  · rintro ⟨α, k, ι, τ, hτ, rfl⟩
    exact ⟨⟨α, k, ι, ⟨τ, hτ⟩⟩, rfl⟩

/-- **Orbit form of `evFamSet ρ`**: its members are exactly the `π · evBaseH α k τ`, for a stage
`α`, `k : ℕ`, a template `τ ∈ tmplSetH α k ρ` and ANY `π : HPerm`. -/
theorem mem_evFamSet_iff_orbit {ρ z : ZFSet.{0}} :
    z ∈ evFamSet ρ ↔ ∃ (α : Stage) (k : ℕ) (τ : ZFSet.{0}), τ ∈ tmplSetH α k ρ ∧
      ∃ π : HPerm, z = hsData.actName π (evBaseH α k τ) := by
  rw [mem_evFamSet]
  constructor
  · rintro ⟨α, k, ι, τ, hτ, rfl⟩
    obtain ⟨π, -, hπ⟩ := exists_hperm_extend α ι.2
    refine ⟨α, k, τ, hτ, π, ?_⟩
    rw [actName_evBaseH π hτ]
    exact evPairH_congr (funext fun i ↦ (hπ i).symm) τ
  · rintro ⟨α, k, τ, hτ, π, rfl⟩
    exact ⟨α, k, ⟨fun i ↦ π α i.1, (π α).injective.comp Fin.val_injective⟩, τ, hτ,
      actName_evBaseH π hτ⟩

theorem isName_evPairH {α : Stage} {k : ℕ} {ι : Fin k → ℕ} (hι : Function.Injective ι)
    {ρ τ : ZFSet.{0}} (hτ : τ ∈ tmplSetH α k ρ) : hsData.IsName (evPairH α ι hι τ) :=
  Cohen.isName_pairName (Cohen.isName_pairName (Cohen.isName_pairName (hsData.isName_check _)
    (isName_tupNameH α ι)) (hsData.isName_check τ)) (isName_tmplActH hι hτ)

theorem hs_evPairH {α : Stage} {k : ℕ} {ι : Fin k → ℕ} (hι : Function.Injective ι)
    {ρ τ : ZFSet.{0}} (hτ : τ ∈ tmplSetH α k ρ) : hsData.HS (evPairH α ι hι τ) :=
  Cohen.hs_pairName (Cohen.hs_pairName (Cohen.hs_pairName (hsData.hs_check _)
    (hs_tupNameH α ι)) (hsData.hs_check τ)) (hs_tmplActH hι hτ)

theorem isName_of_mem_evFamSet {ρ z : ZFSet.{0}} (hz : z ∈ evFamSet ρ) : hsData.IsName z := by
  obtain ⟨α, k, ι, τ, hτ, rfl⟩ := mem_evFamSet.1 hz
  exact isName_evPairH ι.2 hτ

theorem hs_of_mem_evFamSet {ρ z : ZFSet.{0}} (hz : z ∈ evFamSet ρ) : hsData.HS z := by
  obtain ⟨α, k, ι, τ, hτ, rfl⟩ := mem_evFamSet.1 hz
  exact hs_evPairH ι.2 hτ

/-- `evFam ρ` is a forcing name. -/
theorem isName_evFam (ρ : ZFSet.{0}) : hsData.IsName (evFam ρ) :=
  isName_oneName fun _ h ↦ isName_of_mem_evFamSet h

theorem actName_mem_evFamSet (π : HPerm) {ρ z : ZFSet.{0}} (hz : z ∈ evFamSet ρ) :
    hsData.actName π z ∈ evFamSet ρ := by
  obtain ⟨α, k, τ, hτ, σ, rfl⟩ := mem_evFamSet_iff_orbit.1 hz
  rw [← hsData.mul_actName]
  exact mem_evFamSet_iff_orbit.2 ⟨α, k, τ, hτ, π * σ, rfl⟩

/-- **`evFam ρ` is literally fixed by every group element.** -/
theorem sym_evFam (ρ : ZFSet.{0}) : hsData.sym (evFam ρ) = ⊤ :=
  top_unique (le_sym_oneName ⊤ fun π _ _ hz ↦ actName_mem_evFamSet π hz)

/-- `evFam ρ` is hereditarily symmetric. -/
theorem hs_evFam (ρ : ZFSet.{0}) : hsData.HS (evFam ρ) :=
  hs_oneName (fun _ h ↦ hs_of_mem_evFamSet h) ⊤ hsData.top_mem
    fun π _ _ hz ↦ actName_mem_evFamSet π hz

end OnbCohen.HS
