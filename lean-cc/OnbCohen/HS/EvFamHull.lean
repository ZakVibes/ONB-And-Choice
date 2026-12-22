import OnbCohen.HS.Templates
import OnbCohen.HS.DCEnum

/-!
# L13 (ii): `evFam` and the relabelled templates in the hull (Push H3c, part 2)

Design `hs-design.md` §4 L13 (ii). For a hull `S` with `HSHull S`:

* `tmplSetH_mem_hull`, `tupNameH_mem_hull`: the template set and the tuple names at a stage of
  `S` lie in `S`.
* **`tmplActH_mem_hull`**, `tmplActH_mem_hull_iff`: for a stage `α` in `S` and a template
  `τ ∈ tmplSetH α k ρ`, `ι · τ ∈ S ↔ τ ∈ S`. No group element with its graph in `S` is built:
  `ι · τ` is the unique `y` with `∃ g, y = g · τ ∧ tupNameH α ι = g · tupNameH α id`
  (Tarski–Vaught on two `actR` atoms; `tupNameH_injective` makes every such `g` extend `ι`).
* **`evFamSet_mem_hull`, `evFam_mem_hull`**: `evFam ρ ∈ S` for `ρ ∈ S`. The formula `evFamF`
  describes `evFamSet ρ` in its orbit form from the parameters `ω₁`, `ω`, `gTable`, `ρ`; the
  names `ġ_{α,i}` are looked up in `gTable`, the label set `{α} × k` is passed to `stab`, and the
  group element is an existentially quantified graph used only through `actR` (never decoded
  inside the formula: Neon's step-4 trap).
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Forcing.Named

/-- The ordered-pair name (`Cohen.pairName` at `hsData`). -/
local notation "opN" => Cohen.pairName hsData

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}}

/-! ### Template sets and tuple names in the hull -/

/-- The template set at a stage of `S` lies in `S`. -/
theorem tmplSetH_mem_hull [Countable S] (hω : ZFSet.omega ∈ S) {α : Stage} (hα : StIn S α)
    (k : ℕ) {ρ : ZFSet.{0}} (hρ : ρ ∈ S) : tmplSetH α k ρ ∈ S :=
  fixedSet_mem_hull S (labsetZ_mem_hull hω fun ℓ hℓ ↦ by
    rw [tmplLab, Finset.mem_product, Finset.mem_singleton] at hℓ
    rw [hℓ.1]
    exact hα) hρ

theorem tupEntryH_mem_hull (hS : HSHull S) {α : Stage} (hα : StIn S α) (i n : ℕ) :
    tupEntryH α i n ∈ S :=
  pairName_mem_hull ⟨_, chk_mem_hull S (Hull.natZ_mem S i)⟩
    ⟨_, gName_mem_hull hS (ℓ := (α, n)) hα⟩

/-- The tuple names at a stage of `S` lie in `S`. -/
theorem tupNameH_mem_hull (hS : HSHull S) {α : Stage} (hα : StIn S α) {k : ℕ}
    (ι : Fin k → ℕ) : tupNameH α ι ∈ S := by
  rw [tupNameH]
  refine oneName_mem_hull S (finite_mem_hull S ?_ fun z hz ↦ ?_)
  · exact (Set.finite_range fun i : Fin k ↦ tupEntryH α i (ι i)).subset fun z hz ↦ by
      obtain ⟨i, rfl⟩ := mem_range_tupEntry.1 hz
      exact ⟨i, rfl⟩
  · obtain ⟨i, rfl⟩ := mem_range_tupEntry.1 hz
    exact tupEntryH_mem_hull hS hα _ _

/-! ### The relabelled template `ι · τ` in the hull -/

/-- A group element moving the identity tuple name to `tupNameH α ι` computes `ι · τ`. -/
theorem tmplActH_eq_actName_of_tupNameH {α : Stage} {k : ℕ} {ι : Fin k → ℕ}
    {hι : Function.Injective ι} {ρ τ : ZFSet.{0}} (hτ : τ ∈ tmplSetH α k ρ) {π : HPerm}
    (h : tupNameH α ι = hsData.actName π (tupNameH α fun i : Fin k ↦ i.1)) :
    tmplActH α ι hι τ = hsData.actName π τ := by
  rw [actName_tupNameH] at h
  exact tmplActH_eq_actName hτ fun i ↦ (congrFun (tupNameH_injective h) i).symm

/-- `∃ g, y = g · t ∧ u = g · i`. -/
noncomputable def tmplActF : (Lset.sum (Lfrc hsData)).Formula String :=
  exF "g" (hsData.actRAt "g" "t" "y" ⊓ hsData.actRAt "g" "i" "u")

/-- **`ι · τ ∈ S`** for a stage `α` in `S` and a template `τ ∈ S`. -/
theorem tmplActH_mem_hull (hS : HSHull S) {α : Stage} (hα : StIn S α) {k : ℕ} {ι : Fin k → ℕ}
    (hι : Function.Injective ι) {ρ τ : ZFSet.{0}} (hτS : τ ∈ S) (hτ : τ ∈ tmplSetH α k ρ) :
    tmplActH α ι hι τ ∈ S := by
  let v : String → S := fun s ↦
    if s = "t" then ⟨τ, hτS⟩
    else if s = "i" then ⟨tupNameH α fun i : Fin k ↦ i.1, tupNameH_mem_hull hS hα _⟩
    else ⟨tupNameH α ι, tupNameH_mem_hull hS hα ι⟩
  have key : ∀ c : ZFSet.{0},
      tmplActF.Realize (Function.update (Subtype.val ∘ v) "y" c) ↔ c = tmplActH α ι hι τ := by
    intro c
    simp only [tmplActF, realize_exF, Formula.realize_inf, realize_actRAt, Function.update_self,
      ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, Function.comp_apply, v,
      ↓reduceIte]
    constructor
    · rintro ⟨g, rfl, hg⟩
      exact (tmplActH_eq_actName_of_tupNameH hτ hg).symm
    · rintro rfl
      obtain ⟨π, -, hπ⟩ := exists_hperm_extend α hι
      refine ⟨hpermGraph π, ?_, ?_⟩
      · rw [hsData_gOf_hpermGraph]
        exact tmplActH_eq_actName hτ hπ
      · rw [hsData_gOf_hpermGraph, actName_tupNameH]
        exact tupNameH_congr (funext fun i ↦ (hπ i).symm)
  obtain ⟨b, hb⟩ := Hull.exists_mem_of_realize S tmplActF "y" v ⟨_, (key _).2 rfl⟩
  exact (key _).1 hb ▸ b.2

/-- For a stage `α` in `S` and a template `τ`: `ι · τ ∈ S ↔ τ ∈ S`. -/
theorem tmplActH_mem_hull_iff (hS : HSHull S) {α : Stage} (hα : StIn S α) {k : ℕ}
    {ι : Fin k → ℕ} (hι : Function.Injective ι) {ρ τ : ZFSet.{0}} (hτ : τ ∈ tmplSetH α k ρ) :
    tmplActH α ι hι τ ∈ S ↔ τ ∈ S := by
  refine ⟨fun hx ↦ ?_, fun h ↦ tmplActH_mem_hull hS hα hι h hτ⟩
  let v : String → S := fun s ↦
    if s = "y" then ⟨tmplActH α ι hι τ, hx⟩
    else if s = "i" then ⟨tupNameH α fun i : Fin k ↦ i.1, tupNameH_mem_hull hS hα _⟩
    else ⟨tupNameH α ι, tupNameH_mem_hull hS hα ι⟩
  have key : ∀ c : ZFSet.{0},
      tmplActF.Realize (Function.update (Subtype.val ∘ v) "t" c) ↔ c = τ := by
    intro c
    simp only [tmplActF, realize_exF, Formula.realize_inf, realize_actRAt, Function.update_self,
      ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, Function.comp_apply, v,
      ↓reduceIte]
    constructor
    · rintro ⟨g, hy, hg⟩
      have h1 : tmplActH α ι hι τ = hsData.actName (hsData.gOf g) τ :=
        tmplActH_eq_actName_of_tupNameH hτ hg
      have h2 := congrArg (hsData.actName (hsData.gOf g)⁻¹) (hy.symm.trans h1)
      rwa [hsData.inv_actName_actName, hsData.inv_actName_actName] at h2
    · intro hc
      rw [hc]
      obtain ⟨π, -, hπ⟩ := exists_hperm_extend α hι
      refine ⟨hpermGraph π, ?_, ?_⟩
      · rw [hsData_gOf_hpermGraph]
        exact tmplActH_eq_actName hτ hπ
      · rw [hsData_gOf_hpermGraph, actName_tupNameH]
        exact tupNameH_congr (funext fun i ↦ (hπ i).symm)
  obtain ⟨b, hb⟩ := Hull.exists_mem_of_realize S tmplActF "t" v ⟨_, (key _).2 rfl⟩
  exact (key _).1 hb ▸ b.2

/-! ### `evFam ρ ∈ S` -/

/-- The coded label set `{α} × k`, from `a = ordZ α` and `k = natZ n`. -/
theorem labsetZ_tmplLab_spec {α : Stage} {n : ℕ} {e : ZFSet.{0}} :
    (∀ x, x ∈ e ↔ ∃ i, i ∈ natZ n ∧ x = ZFSet.pair (ordZ α) i) ↔
      e = labsetZ (tmplLab α n) := by
  rw [ZFSet.ext_iff]
  refine forall_congr' fun x ↦ iff_congr Iff.rfl ?_
  rw [mem_labsetZ]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j, hj, rfl⟩ := Cohen.mem_natZ_iff.1 hi
    exact ⟨(α, j), mem_tmplLab.2 ⟨rfl, hj⟩, rfl⟩
  · rintro ⟨⟨β, j⟩, hℓ, rfl⟩
    obtain ⟨hβ, hj⟩ := mem_tmplLab.1 hℓ
    subst hβ
    exact ⟨natZ j, Cohen.natZ_mem_natZ hj, rfl⟩

/-- The identity tuple name at `(α, n)`, from `a = ordZ α`, `k = natZ n` and `gTable`. -/
theorem idTupH_spec {α : Stage} {n : ℕ} {idt : ZFSet.{0}} :
    (∀ x, x ∈ idt ↔ ∃ i, i ∈ natZ n ∧ ∃ l, l = ZFSet.pair (ordZ α) i ∧
      ∃ gn, ZFSet.pair l gn ∈ gTable ∧ ∃ ci, ci = hsData.chk i ∧ ∃ en, en = opN ci gn ∧
        ∃ o, o = hsData.one ∧ x = ZFSet.pair en o) ↔
      idt = tupNameH α (fun i : Fin n ↦ i.1) := by
  rw [ZFSet.ext_iff]
  refine forall_congr' fun x ↦ iff_congr Iff.rfl ?_
  rw [tupNameH, mem_oneName]
  constructor
  · rintro ⟨i, hi, l, rfl, gn, hgn, ci, rfl, en, rfl, o, rfl, rfl⟩
    obtain ⟨j, hj, rfl⟩ := Cohen.mem_natZ_iff.1 hi
    obtain ⟨ℓ, hℓ, rfl⟩ := pair_mem_gTable.1 hgn
    have hℓ' : ℓ = (α, j) := labZ_injective hℓ.symm
    subst hℓ'
    exact ⟨tupEntryH α j j, mem_range_tupEntry.2 ⟨⟨j, hj⟩, rfl⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, rfl⟩ := mem_range_tupEntry.1 ha
    exact ⟨natZ i.1, Cohen.natZ_mem_natZ i.isLt, _, rfl, gName (α, i.1),
      pair_mem_gTable.2 ⟨(α, i.1), rfl, rfl⟩, _, rfl, _, rfl, _, rfl, rfl⟩

/-- `e = {(a, i) : i ∈ k}` (free variables `"e"`, `"a"`, `"k"`). -/
noncomputable def evLabF : (Lset.sum (Lfrc hsData)).Formula String :=
  allF "x" ((memF "x" "e").iff (exF "i" (memF "i" "k" ⊓ pairEqAt "x" "a" "i")))

/-- `idt = oneName {op(ǐ, T(a, i)) : i ∈ k}` (free variables `"idt"`, `"a"`, `"k"`, `"T"`). -/
noncomputable def evIdtF : (Lset.sum (Lfrc hsData)).Formula String :=
  allF "x" ((memF "x" "idt").iff (exF "i" (memF "i" "k" ⊓
    exF "l" (pairEqAt "l" "a" "i" ⊓ exF "gn" (pairAt hsData "l" "gn" "T" ⊓
      exF "ci" (chkAt "i" "ci" ⊓ exF "en" (pairNameEqAt "en" "ci" "gn" ⊓
        exF "o" (oneAt "o" ⊓ pairEqAt "x" "en" "o"))))))))

/-- `∃ g, z = g · op(op(op(ǎ, idt), τ̌), τ)` (free variables `"z"`, `"a"`, `"idt"`, `"tau"`). -/
noncomputable def evTailF : (Lset.sum (Lfrc hsData)).Formula String :=
  exF "ca" (chkAt "a" "ca" ⊓ exF "ct" (chkAt "tau" "ct" ⊓
    exF "p0" (pairNameEqAt "p0" "ca" "idt" ⊓ exF "p1" (pairNameEqAt "p1" "p0" "ct" ⊓
      exF "bp" (pairNameEqAt "bp" "p1" "tau" ⊓ exF "g" (hsData.actRAt "g" "bp" "z"))))))

/-- The `L⁺`-formula defining `y = evFamSet r` from `W = ω₁`, `w = ω`, `T = gTable`, `r = ρ`. -/
noncomputable def evFamF : (Lset.sum (Lfrc hsData)).Formula String :=
  allF "z" ((memF "z" "y").iff
    (exF "a" (memF "a" "W" ⊓ exF "k" (memF "k" "w" ⊓ exF "e" (evLabF ⊓
      exF "tau" (isNameAt hsData "tau" ⊓ (hsAt hsData "tau" ⊓ (nrkLtAt hsData "tau" "r" ⊓
        (stabAt hsData "e" "tau" ⊓ exF "idt" (evIdtF ⊓ evTailF))))))))))

/-- **`evFamSet ρ ∈ S`** for `ρ ∈ S`. -/
theorem evFamSet_mem_hull (hS : HSHull S) {ρ : ZFSet.{0}} (hρ : ρ ∈ S) : evFamSet ρ ∈ S := by
  let v : String → S := fun s ↦
    if s = "W" then ⟨omega1Z, hS.omega1Z_mem⟩
    else if s = "w" then ⟨ZFSet.omega, hS.omega_mem⟩
    else if s = "T" then ⟨gTable, hS.gTable_mem⟩
    else ⟨ρ, hρ⟩
  have key : ∀ c : ZFSet.{0},
      evFamF.Realize (Function.update (Subtype.val ∘ v) "y" c) ↔ c = evFamSet ρ := by
    intro c
    simp only [evFamF, evLabF, evIdtF, evTailF, realize_allF, Formula.realize_iff, realize_memF,
      realize_exF, Formula.realize_inf, realize_isNameAt, realize_hsAt, realize_nrkLtAt,
      realize_stabAt, realize_chkAt, realize_oneAt, realize_pairEqAt, realize_pairAt,
      realize_pairNameEqAt, realize_actRAt, Function.update_self, ne_eq, String.reduceEq,
      not_false_eq_true, Function.update_of_ne, Function.comp_apply, v, ↓reduceIte]
    rw [ZFSet.ext_iff]
    refine forall_congr' fun z ↦ iff_congr Iff.rfl ?_
    rw [mem_evFamSet_iff_orbit]
    constructor
    · rintro ⟨a, ha, k, hk, e, he, tau, hN, hH, hnrk, hstab, idt, hidt, ca, rfl, ct, rfl,
        p0, rfl, p1, rfl, bp, rfl, g, rfl⟩
      obtain ⟨α, rfl⟩ := mem_omega1Z.1 ha
      obtain ⟨n, rfl⟩ := mem_omega_iff.1 hk
      obtain rfl := labsetZ_tmplLab_spec.1 he
      obtain rfl := idTupH_spec.1 hidt
      exact ⟨α, n, tau, mem_tmplSetH'.2 ⟨mem_resv.2 ⟨hN, hH, hnrk⟩, hstab⟩, hsData.gOf g, rfl⟩
    · rintro ⟨α, n, tau, htau, π, rfl⟩
      obtain ⟨hres, hstab⟩ := mem_tmplSetH'.1 htau
      obtain ⟨hN, hH, hnrk⟩ := mem_resv.1 hres
      exact ⟨ordZ α, ordZ_mem_omega1Z α, natZ n, mem_omega_iff.2 ⟨n, rfl⟩,
        labsetZ (tmplLab α n), labsetZ_tmplLab_spec.2 rfl, tau, hN, hH, hnrk, hstab,
        tupNameH α (fun i : Fin n ↦ i.1), idTupH_spec.2 rfl, _, rfl, _, rfl, _, rfl, _, rfl,
        _, rfl, hpermGraph π, by rw [hsData_gOf_hpermGraph]; rfl⟩
  obtain ⟨b, hb⟩ := Hull.exists_mem_of_realize S evFamF "y" v ⟨_, (key _).2 rfl⟩
  exact (key _).1 hb ▸ b.2

/-- **`evFam ρ ∈ S`** for `ρ ∈ S`: the cross-stage evaluation name is in the hull. -/
theorem evFam_mem_hull (hS : HSHull S) {ρ : ZFSet.{0}} (hρ : ρ ∈ S) : evFam ρ ∈ S :=
  oneName_mem_hull S (evFamSet_mem_hull hS hρ)

end OnbCohen.HS
