import OnbCohen.HS.Cond
import OnbCohen.Cohen.Instance
import OnbCohen.Cohen.Family

/-!
# The flat Holy–Schilhan instance of the symmetric forcing data (Push H1b1)

Design `hs-design.md` §1 and §6. The flat system as an instance of `SymForcingData HPerm`, on the
pattern of `OnbCohen/Cohen/Instance.lean`.

* **Coding.** `ordZ β` is the von Neumann ordinal of the stage `β` (`mem_ordZ`,
  `ordZ_mem_ordZ_iff`, `ordZ_injective`, `ordZ_isTransitive`); `omega1Z = {ordZ β : β}` is
  the set of stages (`ω` in this version; the name is from the length-`ω₁` project).
  A label `(β, n)` is coded by `labZ (β, n) = (ordZ β, natZ n)`, a value by `valZ` (a bit, or the
  code of a label), an entry by `ent β n k v = ((ordZ β, (natZ n, natZ k)), valZ v)` and a
  condition by the set `code p` of its entries. `code` is injective and
  `code p ⊆ code q ↔ p ⊆ q`.
* **Poset.** `hsP = {code p : p : HCond}`, `q ≤ p` iff `p ⊆ q`, `one = code ∅`.
* **Group action.** `HPerm` acts by `π • code p = code (π • p)` and as the identity off `hsP`
  (`hact`).
* **Filter.** `F = {K | ∃ e : Finset Label, fix e ≤ K}`.
* **Coded subgroups / group elements.** `hsSg e` is the pointwise stabilizer of the labels whose
  code lies in `e`; `hpermGraph π` is the full graph `{(labZ (β, n), natZ (π β n))}` and
  `hsGOf` decodes it.
* **Names.** `gName (β, n)` is the name `ġ_{β,n}`, by recursion on the stage:
  `{(op(ǩ, vName v), code p) : p (β, n, k) = v}` with `vName (inl b) = b̌`,
  `vName (inr ℓ) = gName ℓ`; `actName π (gName ℓ) = gName (π • ℓ)` (`actName_gName`).
  `bigA δ` (`Ȧ_δ`), `bigC β` (`Ċ_β`) and `famC` (the family `{C_β : β : Stage}`) are fixed by every
  `π`. All are hereditarily symmetric names.
-/

open ZFSet Equiv

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData

/-! ### Von Neumann ordinals of the stages -/

/-- The von Neumann ordinal of a stage: `ordZ β = {ordZ γ : γ < β}`. -/
noncomputable def ordZ : Stage → ZFSet.{0} :=
  (wellFounded_lt (α := Stage)).fix fun β ih ↦
    ZFSet.range fun γ : {γ : Stage // γ < β} ↦ ih γ.1 γ.2

theorem ordZ_eq (β : Stage) :
    ordZ β = ZFSet.range fun γ : {γ : Stage // γ < β} ↦ ordZ γ.1 :=
  WellFounded.fix_eq _ _ β

theorem mem_ordZ {β : Stage} {z : ZFSet.{0}} : z ∈ ordZ β ↔ ∃ γ < β, z = ordZ γ := by
  rw [ordZ_eq, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨γ, h⟩, rfl⟩
    exact ⟨γ, h, rfl⟩
  · rintro ⟨γ, h, rfl⟩
    exact ⟨⟨γ, h⟩, rfl⟩

theorem ordZ_mem_ordZ {γ β : Stage} (h : γ < β) : ordZ γ ∈ ordZ β := mem_ordZ.2 ⟨γ, h, rfl⟩

theorem ordZ_injective : Function.Injective ordZ := by
  intro γ β h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := ordZ_mem_ordZ hlt
    rw [h] at this
    exact ZFSet.mem_irrefl _ this
  · have := ordZ_mem_ordZ hlt
    rw [h] at this
    exact ZFSet.mem_irrefl _ this

theorem ordZ_mem_ordZ_iff {γ β : Stage} : ordZ γ ∈ ordZ β ↔ γ < β := by
  refine ⟨fun h ↦ ?_, ordZ_mem_ordZ⟩
  obtain ⟨γ', h', he⟩ := mem_ordZ.1 h
  rwa [ordZ_injective he]

theorem ordZ_subset_ordZ {γ β : Stage} (h : γ ≤ β) : ordZ γ ⊆ ordZ β := by
  intro z hz
  obtain ⟨δ, hδ, rfl⟩ := mem_ordZ.1 hz
  exact ordZ_mem_ordZ (lt_of_lt_of_le hδ h)

@[simp] theorem ordZ_bot : ordZ ⊥ = ∅ := by
  rw [ZFSet.eq_empty]
  intro z hz
  obtain ⟨γ, hγ, -⟩ := mem_ordZ.1 hz
  exact not_lt_bot hγ

theorem ordZ_isTransitive (β : Stage) : (ordZ β).IsTransitive := by
  intro y hy
  obtain ⟨γ, hγ, rfl⟩ := mem_ordZ.1 hy
  exact ordZ_subset_ordZ hγ.le

/-- The set of stages `{ordZ β : β}`: here it is `ω`. The name is from the length-`ω₁` project. -/
noncomputable def omega1Z : ZFSet.{0} := ZFSet.range ordZ

theorem mem_omega1Z {z : ZFSet.{0}} : z ∈ omega1Z ↔ ∃ β, z = ordZ β := by
  rw [omega1Z, ZFSet.mem_range]
  exact ⟨fun ⟨β, h⟩ ↦ ⟨β, h.symm⟩, fun ⟨β, h⟩ ↦ ⟨β, h.symm⟩⟩

theorem ordZ_mem_omega1Z (β : Stage) : ordZ β ∈ omega1Z := mem_omega1Z.2 ⟨β, rfl⟩

theorem ordZ_subset_omega1Z (β : Stage) : ordZ β ⊆ omega1Z := by
  intro z hz
  obtain ⟨γ, -, rfl⟩ := mem_ordZ.1 hz
  exact ordZ_mem_omega1Z γ

theorem omega1Z_isTransitive : omega1Z.IsTransitive := by
  intro y hy
  obtain ⟨β, rfl⟩ := mem_omega1Z.1 hy
  exact ordZ_subset_omega1Z β

/-! ### Coding labels, values and entries -/

/-- The code `(ordZ β, natZ n)` of a label. -/
noncomputable def labZ (ℓ : Label) : ZFSet.{0} := ZFSet.pair (ordZ ℓ.1) (natZ ℓ.2)

theorem labZ_injective : Function.Injective labZ := by
  rintro ⟨β, n⟩ ⟨γ, m⟩ h
  obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 h
  obtain rfl : β = γ := ordZ_injective h1
  obtain rfl : n = m := Cohen.natZ_injective h2
  rfl

theorem labZ_inj {ℓ ℓ' : Label} : labZ ℓ = labZ ℓ' ↔ ℓ = ℓ' := labZ_injective.eq_iff

/-- A Kuratowski pair is never the code of a bit. -/
theorem pair_ne_boolZ (a c : ZFSet.{0}) (b : Bool) : ZFSet.pair a c ≠ Cohen.boolZ b := by
  intro h
  have h1 : ({a} : ZFSet.{0}) ∈ Cohen.boolZ b := by
    rw [← h]
    simp [ZFSet.pair]
  have h2 : ({a} : ZFSet.{0}) ≠ ∅ := fun h' ↦
    ZFSet.notMem_empty a (h' ▸ ZFSet.mem_singleton.2 rfl)
  cases b
  · exact ZFSet.notMem_empty _ h1
  · change ({a} : ZFSet.{0}) ∈ insert (∅ : ZFSet.{0}) ∅ at h1
    rcases ZFSet.mem_insert_iff.1 h1 with h3 | h3
    · exact h2 h3
    · exact ZFSet.notMem_empty _ h3

/-- The code of a value: a bit, or the code of a label. -/
noncomputable def valZ : Val → ZFSet.{0}
  | Sum.inl b => Cohen.boolZ b
  | Sum.inr ℓ => labZ ℓ

@[simp] theorem valZ_inl (b : Bool) : valZ (Sum.inl b) = Cohen.boolZ b := rfl

@[simp] theorem valZ_inr (ℓ : Label) : valZ (Sum.inr ℓ) = labZ ℓ := rfl

theorem valZ_injective : Function.Injective valZ := by
  rintro (b | ℓ) (b' | ℓ') h
  · exact congrArg Sum.inl (Cohen.boolZ_inj.1 h)
  · exact absurd h.symm (pair_ne_boolZ _ _ _)
  · exact absurd h (pair_ne_boolZ _ _ _)
  · exact congrArg Sum.inr (labZ_injective h)

/-- The code `((ordZ β, (natZ n, natZ k)), valZ v)` of the entry "position `k` of row `n` of
stage `β` is `v`". -/
noncomputable def ent (β : Stage) (n k : ℕ) (v : Val) : ZFSet.{0} :=
  ZFSet.pair (ZFSet.pair (ordZ β) (ZFSet.pair (natZ n) (natZ k))) (valZ v)

theorem ent_inj {β β' : Stage} {n n' k k' : ℕ} {v v' : Val} :
    ent β n k v = ent β' n' k' v' ↔ β = β' ∧ n = n' ∧ k = k' ∧ v = v' := by
  rw [ent, ent, ZFSet.pair_inj, ZFSet.pair_inj, ZFSet.pair_inj, ordZ_injective.eq_iff,
    Cohen.natZ_injective.eq_iff, Cohen.natZ_injective.eq_iff, valZ_injective.eq_iff]
  tauto

/-! ### Coding conditions -/

/-- The entries of a condition, as a small type. -/
abbrev Entry (p : HCond) : Type :=
  {x : Stage × ℕ × ℕ × Val // p (x.1, x.2.1, x.2.2.1) = some x.2.2.2}

/-- **The code of a condition**: the (finite) set of its entries `ent β n k v`. -/
noncomputable def code (p : HCond) : ZFSet.{0} :=
  ZFSet.range fun x : Entry p ↦ ent x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2

theorem mem_code {p : HCond} {z : ZFSet.{0}} :
    z ∈ code p ↔ ∃ β n k v, p (β, n, k) = some v ∧ z = ent β n k v := by
  rw [code, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨β, n, k, v⟩, h⟩, rfl⟩
    exact ⟨β, n, k, v, h, rfl⟩
  · rintro ⟨β, n, k, v, h, rfl⟩
    exact ⟨⟨⟨β, n, k, v⟩, h⟩, rfl⟩

theorem ent_mem_code {p : HCond} {β : Stage} {n k : ℕ} {v : Val} :
    ent β n k v ∈ code p ↔ p (β, n, k) = some v := by
  rw [mem_code]
  constructor
  · rintro ⟨β', n', k', v', h, he⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ent_inj.1 he
    exact h
  · exact fun h ↦ ⟨β, n, k, v, h, rfl⟩

/-- Inclusion of codes is extension of conditions. -/
theorem code_subset_code {p q : HCond} : code p ⊆ code q ↔ p ⊆ q := by
  constructor
  · rintro h ⟨β, n, k⟩ v hv
    exact ent_mem_code.1 (h (ent_mem_code.2 hv))
  · intro h z hz
    obtain ⟨β, n, k, v, hv, rfl⟩ := mem_code.1 hz
    exact ent_mem_code.2 (h _ v hv)

theorem code_injective : Function.Injective code := fun _ _ h ↦
  HCond.subset_antisymm (code_subset_code.1 (h ▸ fun _ hz ↦ hz))
    (code_subset_code.1 (h ▸ fun _ hz ↦ hz))

theorem code_inj {p q : HCond} : code p = code q ↔ p = q := code_injective.eq_iff

theorem not_mem_code_empty (z : ZFSet.{0}) : z ∉ code ∅ := by
  rw [mem_code]
  rintro ⟨β, n, k, v, h, -⟩
  simp at h

@[simp] theorem code_empty : code ∅ = ∅ := (ZFSet.eq_empty _).2 not_mem_code_empty

/-! ### The poset and the action -/

/-- **The flat Holy–Schilhan poset**: the set of codes of all conditions. -/
noncomputable def hsP : ZFSet.{0} := ZFSet.range code

theorem mem_hsP {x : ZFSet.{0}} : x ∈ hsP ↔ ∃ p, code p = x := ZFSet.mem_range

theorem code_mem_hsP (p : HCond) : code p ∈ hsP := mem_hsP.2 ⟨p, rfl⟩

open Classical in
/-- Decoding a set (the empty condition off `hsP`). -/
noncomputable def decode (x : ZFSet.{0}) : HCond :=
  if h : ∃ p, code p = x then h.choose else ∅

theorem code_decode {x : ZFSet.{0}} (hx : x ∈ hsP) : code (decode x) = x := by
  have h := mem_hsP.1 hx
  rw [decode, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

@[simp]
theorem decode_code (p : HCond) : decode (code p) = p :=
  code_injective (code_decode (code_mem_hsP p))

open Classical in
/-- The action on all sets: `π • code p = code (π • p)`, the identity off `hsP`. -/
noncomputable def hact (π : HPerm) (x : ZFSet.{0}) : ZFSet.{0} :=
  if x ∈ hsP then code (π • decode x) else x

@[simp]
theorem hact_code (π : HPerm) (p : HCond) : hact π (code p) = code (π • p) := by
  simp [hact, code_mem_hsP]

theorem hact_of_not_mem {π : HPerm} {x : ZFSet.{0}} (hx : x ∉ hsP) : hact π x = x := by
  simp [hact, hx]

theorem hact_one (x : ZFSet.{0}) : hact 1 x = x := by
  by_cases hx : x ∈ hsP
  · obtain ⟨p, rfl⟩ := mem_hsP.1 hx
    rw [hact_code, one_smul]
  · exact hact_of_not_mem hx

theorem hact_mul (π π' : HPerm) (x : ZFSet.{0}) : hact (π * π') x = hact π (hact π' x) := by
  by_cases hx : x ∈ hsP
  · obtain ⟨p, rfl⟩ := mem_hsP.1 hx
    rw [hact_code, hact_code, hact_code, mul_smul]
  · rw [hact_of_not_mem hx, hact_of_not_mem hx, hact_of_not_mem hx]

/-! ### Coded subgroups -/

/-- `π fix(e) π⁻¹ ⊇ fix(π e)` (in fact equal). -/
theorem fix_image_le_map (π : HPerm) (e : Set Label) :
    fix ((π • ·) '' e) ≤ (fix e).map (MulAut.conj π).toMonoidHom := by
  intro ρ hρ
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply]
  exact mem_fix_image.1 hρ

/-- The subgroup coded by a set `e`: the pointwise stabilizer of the labels `(β, n)` with
`labZ (β, n) ∈ e`. For `e` coding a set `E` of labels this is `fix E` (`hsSg_eq_fix`). -/
def hsSg (e : ZFSet.{0}) : Subgroup HPerm where
  carrier := {π | ∀ β n, labZ (β, n) ∈ e → π β n = n}
  one_mem' _ _ _ := rfl
  mul_mem' hπ hσ β n hn := by
    rw [Pi.mul_apply, Perm.mul_apply, hσ β n hn, hπ β n hn]
  inv_mem' hπ β n hn := by
    rw [Pi.inv_apply, Perm.inv_eq_iff_eq]
    exact (hπ β n hn).symm

theorem mem_hsSg {e : ZFSet.{0}} {π : HPerm} :
    π ∈ hsSg e ↔ ∀ β n, labZ (β, n) ∈ e → π β n = n := Iff.rfl

theorem hsSg_eq_fix {e : ZFSet.{0}} {E : Set Label} (h : ∀ ℓ, labZ ℓ ∈ e ↔ ℓ ∈ E) :
    hsSg e = fix E := by
  ext π
  rw [mem_hsSg, mem_fix']
  simp only [h]

/-- The set `{labZ ℓ : ℓ ∈ E}` coding a finite set of labels. -/
noncomputable def labsetZ (E : Finset Label) : ZFSet.{0} :=
  ZFSet.range fun ℓ : E ↦ labZ ℓ.1

theorem mem_labsetZ {E : Finset Label} {z : ZFSet.{0}} :
    z ∈ labsetZ E ↔ ∃ ℓ ∈ E, z = labZ ℓ := by
  rw [labsetZ, ZFSet.mem_range]
  exact ⟨fun ⟨ℓ, h⟩ ↦ ⟨ℓ.1, ℓ.2, h.symm⟩, fun ⟨ℓ, hℓ, h⟩ ↦ ⟨⟨ℓ, hℓ⟩, h.symm⟩⟩

theorem labZ_mem_labsetZ {E : Finset Label} {ℓ : Label} : labZ ℓ ∈ labsetZ E ↔ ℓ ∈ E := by
  rw [mem_labsetZ]
  constructor
  · rintro ⟨ℓ', hℓ', h⟩
    exact labZ_injective h ▸ hℓ'
  · exact fun hℓ ↦ ⟨ℓ, hℓ, rfl⟩

/-- `hsSg (labsetZ E) = fix E`. -/
theorem hsSg_labsetZ (E : Finset Label) : hsSg (labsetZ E) = fix (E : Set Label) :=
  hsSg_eq_fix fun _ ↦ labZ_mem_labsetZ.trans Finset.mem_coe.symm

/-! ### Coding group elements by their full graphs -/

/-- The full graph `{(labZ (β, n), natZ (π β n)) : β, n}` of `π : HPerm`. -/
noncomputable def hpermGraph (π : HPerm) : ZFSet.{0} :=
  ZFSet.range fun ℓ : Label ↦ ZFSet.pair (labZ ℓ) (natZ (π ℓ.1 ℓ.2))

theorem mem_hpermGraph {π : HPerm} {z : ZFSet.{0}} :
    z ∈ hpermGraph π ↔ ∃ β n, z = ZFSet.pair (labZ (β, n)) (natZ (π β n)) := by
  rw [hpermGraph, ZFSet.mem_range]
  exact ⟨fun ⟨ℓ, h⟩ ↦ ⟨ℓ.1, ℓ.2, h.symm⟩, fun ⟨β, n, h⟩ ↦ ⟨(β, n), h.symm⟩⟩

theorem pair_mem_hpermGraph {π : HPerm} {a b : ZFSet.{0}} :
    ZFSet.pair a b ∈ hpermGraph π ↔ ∃ β n, a = labZ (β, n) ∧ b = natZ (π β n) := by
  rw [mem_hpermGraph]
  simp only [ZFSet.pair_inj]

/-- `hpermGraph` is injective. -/
theorem hpermGraph_injective : Function.Injective hpermGraph := by
  intro π σ h
  funext β
  ext n
  have hmem : ZFSet.pair (labZ (β, n)) (natZ (π β n)) ∈ hpermGraph σ := by
    rw [← h]
    exact mem_hpermGraph.2 ⟨β, n, rfl⟩
  obtain ⟨γ, m, h1, h2⟩ := pair_mem_hpermGraph.1 hmem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (labZ_injective h1)
  exact Cohen.natZ_injective h2

open Classical in
/-- Decoding a group element from its full graph (`1` off the range of `hpermGraph`). -/
noncomputable def hsGOf (g : ZFSet.{0}) : HPerm :=
  if h : ∃ π, hpermGraph π = g then h.choose else 1

@[simp]
theorem hsGOf_hpermGraph (π : HPerm) : hsGOf (hpermGraph π) = π := by
  have h : ∃ σ, hpermGraph σ = hpermGraph π := ⟨π, rfl⟩
  rw [hsGOf, dite_eq_left_of_eq_true (eq_true h)]
  exact hpermGraph_injective h.choose_spec

theorem hsGOf_of_not_exists {g : ZFSet.{0}} (h : ¬ ∃ π, hpermGraph π = g) : hsGOf g = 1 := by
  simp [hsGOf, h]

/-! ### The forcing data -/

/-- **The flat Holy–Schilhan symmetric forcing data**: `P` = codes of `HCond`, `q ≤ p` iff
`p ⊆ q`, `one = code ∅`, `HPerm` acting by relabelling rows and values (identity off `P`), and
the filter of subgroups containing some `fix e`, `e` a finite set of labels. -/
noncomputable def hsData : SymForcingData HPerm where
  P := hsP
  le q p := p ⊆ q
  le_refl _ _ _ h := h
  le_trans _ _ _ _ _ _ hpq hqr _ h := hpq (hqr h)
  one := code ∅
  one_mem := code_mem_hsP _
  le_one _ _ z h := absurd h (not_mem_code_empty z)
  act := hact
  act_one := hact_one
  act_mul := hact_mul
  act_mem π p hp := by
    obtain ⟨p, rfl⟩ := mem_hsP.1 hp
    rw [hact_code]
    exact code_mem_hsP _
  act_le_act π p hp q hq := by
    obtain ⟨p, rfl⟩ := mem_hsP.1 hp
    obtain ⟨q, rfl⟩ := mem_hsP.1 hq
    rw [hact_code, hact_code, code_subset_code, code_subset_code, HCond.smul_subset_smul_iff]
  act_one_eq π := by rw [hact_code, HCond.smul_empty]
  F := {K | ∃ e : Finset Label, fix (e : Set Label) ≤ K}
  top_mem := ⟨∅, le_top⟩
  mem_of_le _ _ := fun ⟨e, he⟩ hHK ↦ ⟨e, he.trans hHK⟩
  inf_mem _ _ := fun ⟨e, he⟩ ⟨e', he'⟩ ↦ by
    classical
    exact ⟨e ∪ e', by rw [fix_finset_union]; exact inf_le_inf he he'⟩
  conj_mem π _ := fun ⟨e, he⟩ ↦ by
    classical
    refine ⟨e.image (π • ·), ?_⟩
    rw [Finset.coe_image]
    exact (fix_image_le_map π _).trans (Subgroup.map_mono he)
  sgOf := hsSg
  gOf := hsGOf

@[simp] theorem hsData_P : hsData.P = hsP := rfl
@[simp] theorem hsData_one : hsData.one = code ∅ := rfl
@[simp] theorem hsData_act : hsData.act = hact := rfl
theorem hsData_le {q p : ZFSet.{0}} : hsData.le q p ↔ p ⊆ q := Iff.rfl
@[simp] theorem hsData_sgOf : hsData.sgOf = hsSg := rfl
@[simp] theorem hsData_gOf : hsData.gOf = hsGOf := rfl
@[simp] theorem hsData_gOf_hpermGraph (π : HPerm) : hsData.gOf (hpermGraph π) = π :=
  hsGOf_hpermGraph π
theorem hsData_sgOf_labsetZ (E : Finset Label) :
    hsData.sgOf (labsetZ E) = fix (E : Set Label) := hsSg_labsetZ E
theorem mem_hsData_F {K : Subgroup HPerm} :
    K ∈ hsData.F ↔ ∃ e : Finset Label, fix (e : Set Label) ≤ K := Iff.rfl

theorem fix_mem_hsData_F (e : Finset Label) : fix (e : Set Label) ∈ hsData.F := ⟨e, le_rfl⟩

/-- On codes the order is extension of conditions. -/
theorem le_code_iff {p q : HCond} : hsData.le (code q) (code p) ↔ p ⊆ q := code_subset_code

/-! ### The names of the generics -/

/-- The ordered-pair name (`Cohen.pairName` at `hsData`). -/
local notation "opN" => Cohen.pairName hsData

/-- A legal value exists at every stage. -/
theorem exists_typed (β : Stage) : ∃ v : Val, Val.Typed β v := by
  by_cases hβ : β = ⊥
  · exact ⟨Sum.inl true, hβ⟩
  · exact ⟨Sum.inr (⊥, 0), bot_lt_iff_ne_bot.2 hβ⟩

/-- Index type for the pairs of `gName (β, n)`: position `k` of row `n` of stage `β` is `v`
in `p`. -/
abbrev GIdx (β : Stage) (n : ℕ) : Type := {x : ℕ × Val × HCond // x.2.2 (β, n, x.1) = some x.2.1}

open Classical in
/-- The name of a value, given the names of the labels of stages `< β` (junk `∅` for labels of
later stages, which never occur by the typing of conditions). -/
noncomputable def vNameAux (β : Stage) (ih : ∀ γ, γ < β → ℕ → ZFSet.{0}) : Val → ZFSet.{0}
  | Sum.inl b => hsData.chk (Cohen.boolZ b)
  | Sum.inr ℓ => if h : ℓ.1 < β then ih ℓ.1 h ℓ.2 else ∅

/-- The names of the rows of a stage, by recursion on the stage. -/
noncomputable def gRow : Stage → ℕ → ZFSet.{0} :=
  (wellFounded_lt (α := Stage)).fix fun β ih n ↦
    ZFSet.range fun x : GIdx β n ↦
      ZFSet.pair (opN (hsData.chk (natZ x.1.1)) (vNameAux β ih x.1.2.1)) (code x.1.2.2)

/-- **The name `ġ_{β,n}`** of the generic of the label `(β, n)`:
`{(op(ǩ, vName v), p) : p (β, n, k) = v}`. -/
noncomputable def gName (ℓ : Label) : ZFSet.{0} := gRow ℓ.1 ℓ.2

/-- The name of a value: `b̌` for a bit, `ġ_ℓ` for a label. -/
noncomputable def vName : Val → ZFSet.{0}
  | Sum.inl b => hsData.chk (Cohen.boolZ b)
  | Sum.inr ℓ => gName ℓ

@[simp] theorem vName_inl (b : Bool) : vName (Sum.inl b) = hsData.chk (Cohen.boolZ b) := rfl

@[simp] theorem vName_inr (ℓ : Label) : vName (Sum.inr ℓ) = gName ℓ := rfl

theorem gRow_eq (β : Stage) :
    gRow β = fun n ↦ ZFSet.range fun x : GIdx β n ↦
      ZFSet.pair (opN (hsData.chk (natZ x.1.1)) (vNameAux β (fun γ _ ↦ gRow γ) x.1.2.1))
        (code x.1.2.2) :=
  WellFounded.fix_eq _ _ β

theorem vNameAux_eq {β : Stage} {v : Val} (hv : Val.Typed β v) :
    vNameAux β (fun γ _ ↦ gRow γ) v = vName v := by
  rcases v with b | ℓ
  · rfl
  · change (if h : ℓ.1 < β then gRow ℓ.1 ℓ.2 else ∅) = gName ℓ
    split_ifs with h
    · rfl
    · exact absurd hv h

theorem mem_gName {β : Stage} {n : ℕ} {z : ZFSet.{0}} :
    z ∈ gName (β, n) ↔ ∃ k v p, p (β, n, k) = some v ∧
      z = ZFSet.pair (opN (hsData.chk (natZ k)) (vName v)) (code p) := by
  change z ∈ gRow β n ↔ _
  rw [gRow_eq, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨k, v, p⟩, h⟩, rfl⟩
    exact ⟨k, v, p, h, by rw [vNameAux_eq (p.typed' h)]⟩
  · rintro ⟨k, v, p, h, rfl⟩
    exact ⟨⟨⟨k, v, p⟩, h⟩, by rw [vNameAux_eq (p.typed' h)]⟩

theorem pair_mem_gName {β : Stage} {n : ℕ} {a b : ZFSet.{0}} :
    ZFSet.pair a b ∈ gName (β, n) ↔ ∃ k v p, p (β, n, k) = some v ∧
      a = opN (hsData.chk (natZ k)) (vName v) ∧ b = code p := by
  rw [mem_gName]
  simp only [ZFSet.pair_inj]

/-- Induction on labels along the stage. -/
theorem label_induction {C : Label → Prop}
    (h : ∀ β n, (∀ γ, γ < β → ∀ m, C (γ, m)) → C (β, n)) (ℓ : Label) : C ℓ := by
  rcases ℓ with ⟨β, n⟩
  induction β using WellFoundedLT.induction generalizing n with
  | ind β ih => exact h β n fun γ hγ m ↦ ih γ hγ m

/-- A property of the names of the labels of stages `< β` passes to the names of the legal
values at stage `β`, if it holds for check names. -/
theorem vName_of_typed {C : ZFSet.{0} → Prop} (hchk : ∀ x, C (hsData.chk x)) {β : Stage}
    (ih : ∀ γ, γ < β → ∀ m, C (gName (γ, m))) {v : Val} (hv : Val.Typed β v) : C (vName v) := by
  rcases v with b | ⟨γ, m⟩
  · exact hchk _
  · exact ih γ hv m

theorem isName_gName (ℓ : Label) : hsData.IsName (gName ℓ) := by
  induction ℓ using label_induction with
  | h β n ih =>
    rw [SymForcingData.isName_iff]
    intro x hx
    obtain ⟨k, v, p, hp, rfl⟩ := mem_gName.1 hx
    exact ⟨_, _, rfl, code_mem_hsP p, Cohen.isName_pairName (hsData.isName_check _)
      (vName_of_typed (C := hsData.IsName) hsData.isName_check ih (p.typed' hp))⟩

theorem isName_vName (v : Val) : hsData.IsName (vName v) := by
  rcases v with b | ℓ
  · exact hsData.isName_check _
  · exact isName_gName ℓ

/-- The action on the name of a legal value, given the action on the names of earlier stages. -/
theorem actName_vName_of_typed (π : HPerm) {β : Stage}
    (ih : ∀ γ, γ < β → ∀ m, hsData.actName π (gName (γ, m)) = gName (π • ((γ, m) : Label)))
    {v : Val} (hv : Val.Typed β v) : hsData.actName π (vName v) = vName (π • v) := by
  rcases v with b | ⟨γ, m⟩
  · exact hsData.actName_check π _
  · exact ih γ hv m

/-- **`π • ġ_ℓ = ġ_{π • ℓ}`.** -/
theorem actName_gName (π : HPerm) (ℓ : Label) :
    hsData.actName π (gName ℓ) = gName (π • ℓ) := by
  induction ℓ using label_induction with
  | h β n ih =>
    rw [smul_label]
    ext x
    rw [SymForcingData.mem_actName]
    constructor
    · rintro (⟨τ, q, hτ, rfl⟩ | ⟨hx, hnp⟩)
      · obtain ⟨k, v, p, hp, rfl, rfl⟩ := pair_mem_gName.1 hτ
        rw [Cohen.actName_pairName, SymForcingData.actName_check,
          actName_vName_of_typed π ih (p.typed' hp), hsData_act, hact_code]
        exact mem_gName.2 ⟨k, π • v, π • p, by rw [HCond.smul_apply_self, hp]; rfl, rfl⟩
      · obtain ⟨k, v, p, -, rfl⟩ := mem_gName.1 hx
        exact absurd (isPair_pair _ _) hnp
    · intro hx
      obtain ⟨k, v, p, hp, rfl⟩ := mem_gName.1 hx
      have hp' : (π⁻¹ • p) (β, n, k) = some (π⁻¹ • v) := by
        rw [HCond.smul_apply_eq_some]
        simpa using hp
      refine Or.inl ⟨opN (hsData.chk (natZ k)) (vName (π⁻¹ • v)), code (π⁻¹ • p),
        mem_gName.2 ⟨k, π⁻¹ • v, π⁻¹ • p, hp', rfl⟩, ?_⟩
      rw [Cohen.actName_pairName, SymForcingData.actName_check,
        actName_vName_of_typed π ih ((π⁻¹ • p).typed' hp'), hsData_act, hact_code,
        smul_inv_smul, smul_inv_smul]

/-- `π • vName v = vName (π • v)`. -/
theorem actName_vName (π : HPerm) (v : Val) : hsData.actName π (vName v) = vName (π • v) := by
  rcases v with b | ℓ
  · exact hsData.actName_check π _
  · exact actName_gName π ℓ

/-- `fix {ℓ} ⊆ sym ġ_ℓ`. -/
theorem fix_le_sym_gName (ℓ : Label) : fix {ℓ} ≤ hsData.sym (gName ℓ) := by
  intro π hπ
  rw [SymForcingData.mem_sym, actName_gName, mem_fix.1 hπ ℓ rfl]

theorem sym_gName_mem_F (ℓ : Label) : hsData.sym (gName ℓ) ∈ hsData.F :=
  ⟨{ℓ}, by rw [Finset.coe_singleton]; exact fix_le_sym_gName ℓ⟩

theorem hs_gName (ℓ : Label) : hsData.HS (gName ℓ) := by
  induction ℓ using label_induction with
  | h β n ih =>
    rw [SymForcingData.hs_iff]
    refine ⟨sym_gName_mem_F _, fun τ p h ↦ ?_⟩
    obtain ⟨k, v, q, hq, rfl, -⟩ := pair_mem_gName.1 h
    exact Cohen.hs_pairName (hsData.hs_check _)
      (vName_of_typed (C := hsData.HS) hsData.hs_check ih (q.typed' hq))

theorem hs_vName (v : Val) : hsData.HS (vName v) := by
  rcases v with b | ℓ
  · exact hsData.hs_check _
  · exact hs_gName ℓ

theorem gName_injective : Function.Injective gName := by
  rintro ⟨β, n⟩ ⟨β', n'⟩ h
  obtain ⟨v, hv⟩ := exists_typed β
  have hp : ZFSet.pair (opN (hsData.chk (natZ 0)) (vName v)) (code (HCond.point β n 0 v hv)) ∈
      gName (β, n) :=
    mem_gName.2 ⟨0, v, _, HCond.point_apply_self hv, rfl⟩
  rw [h, pair_mem_gName] at hp
  obtain ⟨k, w, q, hq, -, hpq⟩ := hp
  rw [← code_injective hpq, HCond.point_apply_eq_some] at hq
  simp only [Prod.mk.injEq] at hq
  obtain ⟨⟨rfl, rfl, -⟩, -⟩ := hq
  rfl

/-! ### The names `Ȧ_δ`, `Ċ_β` and the family `{C_β}` -/

/-- The set `{ġ_{β,n} : β < δ, n ∈ ℕ}` of names. -/
noncomputable def aSet (δ : Stage) : ZFSet.{0} :=
  ZFSet.range fun x : {γ : Stage // γ < δ} × ℕ ↦ gName (x.1.1, x.2)

theorem mem_aSet {δ : Stage} {a : ZFSet.{0}} :
    a ∈ aSet δ ↔ ∃ β, β < δ ∧ ∃ n, a = gName (β, n) := by
  rw [aSet, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨β, hβ⟩, n⟩, rfl⟩
    exact ⟨β, hβ, n, rfl⟩
  · rintro ⟨β, hβ, n, rfl⟩
    exact ⟨⟨⟨β, hβ⟩, n⟩, rfl⟩

theorem gName_mem_aSet {δ β : Stage} (h : β < δ) (n : ℕ) : gName (β, n) ∈ aSet δ :=
  mem_aSet.2 ⟨β, h, n, rfl⟩

theorem gName_mem_aSet_iff {δ : Stage} {ℓ : Label} : gName ℓ ∈ aSet δ ↔ ℓ.1 < δ := by
  refine ⟨fun h ↦ ?_, fun h ↦ gName_mem_aSet h ℓ.2⟩
  obtain ⟨β, hβ, n, he⟩ := mem_aSet.1 h
  rw [gName_injective he]
  exact hβ

/-- **The name `Ȧ_δ = {(ġ_{β,n}, 1) : β < δ}`** of the set `A_δ` of generics of stages `< δ`. -/
noncomputable def bigA (δ : Stage) : ZFSet.{0} := hsData.oneName (aSet δ)

theorem actName_mem_aSet (π : HPerm) {δ : Stage} {a : ZFSet.{0}} (ha : a ∈ aSet δ) :
    hsData.actName π a ∈ aSet δ := by
  obtain ⟨β, hβ, n, rfl⟩ := mem_aSet.1 ha
  rw [actName_gName]
  exact gName_mem_aSet hβ _

theorem isName_bigA (δ : Stage) : hsData.IsName (bigA δ) :=
  SymForcingData.isName_oneName fun a ha ↦ by
    obtain ⟨β, -, n, rfl⟩ := mem_aSet.1 ha
    exact isName_gName _

/-- **`Ȧ_δ` is fixed by every `π`.** -/
theorem sym_bigA (δ : Stage) : hsData.sym (bigA δ) = ⊤ :=
  top_unique (SymForcingData.le_sym_oneName ⊤ fun π _ _ ha ↦ actName_mem_aSet π ha)

theorem actName_bigA (π : HPerm) (δ : Stage) : hsData.actName π (bigA δ) = bigA δ := by
  rw [← SymForcingData.mem_sym, sym_bigA]
  exact Subgroup.mem_top π

theorem hs_bigA (δ : Stage) : hsData.HS (bigA δ) :=
  SymForcingData.hs_oneName (fun a ha ↦ by
      obtain ⟨β, -, n, rfl⟩ := mem_aSet.1 ha
      exact hs_gName _)
    ⊤ hsData.top_mem fun π _ _ ha ↦ actName_mem_aSet π ha

/-- The set `{ġ_{β,n} : n ∈ ℕ}` of names. -/
noncomputable def cSet (β : Stage) : ZFSet.{0} := ZFSet.range fun n : ℕ ↦ gName (β, n)

theorem mem_cSet {β : Stage} {a : ZFSet.{0}} : a ∈ cSet β ↔ ∃ n, a = gName (β, n) := by
  rw [cSet, ZFSet.mem_range]
  exact ⟨fun ⟨n, h⟩ ↦ ⟨n, h.symm⟩, fun ⟨n, h⟩ ↦ ⟨n, h.symm⟩⟩

theorem gName_mem_cSet (β : Stage) (n : ℕ) : gName (β, n) ∈ cSet β := mem_cSet.2 ⟨n, rfl⟩

theorem gName_mem_cSet_iff {β : Stage} {ℓ : Label} : gName ℓ ∈ cSet β ↔ ℓ.1 = β := by
  constructor
  · intro h
    obtain ⟨n, he⟩ := mem_cSet.1 h
    rw [gName_injective he]
  · rintro rfl
    exact gName_mem_cSet _ _

/-- **The name `Ċ_β = {(ġ_{β,n}, 1) : n ∈ ℕ}`** of the set `C_β` of generics of stage `β`. -/
noncomputable def bigC (β : Stage) : ZFSet.{0} := hsData.oneName (cSet β)

theorem actName_mem_cSet (π : HPerm) {β : Stage} {a : ZFSet.{0}} (ha : a ∈ cSet β) :
    hsData.actName π a ∈ cSet β := by
  obtain ⟨n, rfl⟩ := mem_cSet.1 ha
  rw [actName_gName]
  exact gName_mem_cSet _ _

theorem isName_bigC (β : Stage) : hsData.IsName (bigC β) :=
  SymForcingData.isName_oneName fun a ha ↦ by
    obtain ⟨n, rfl⟩ := mem_cSet.1 ha
    exact isName_gName _

/-- **`Ċ_β` is fixed by every `π`.** -/
theorem sym_bigC (β : Stage) : hsData.sym (bigC β) = ⊤ :=
  top_unique (SymForcingData.le_sym_oneName ⊤ fun π _ _ ha ↦ actName_mem_cSet π ha)

theorem actName_bigC (π : HPerm) (β : Stage) : hsData.actName π (bigC β) = bigC β := by
  rw [← SymForcingData.mem_sym, sym_bigC]
  exact Subgroup.mem_top π

theorem hs_bigC (β : Stage) : hsData.HS (bigC β) :=
  SymForcingData.hs_oneName (fun a ha ↦ by
      obtain ⟨n, rfl⟩ := mem_cSet.1 ha
      exact hs_gName _)
    ⊤ hsData.top_mem fun π _ _ ha ↦ actName_mem_cSet π ha

theorem bigC_injective : Function.Injective bigC := by
  intro β β' h
  have h1 : ZFSet.pair (gName (β, 0)) hsData.one ∈ bigC β' := by
    rw [← h]
    exact SymForcingData.pair_mem_oneName (gName_mem_cSet β 0)
  obtain ⟨a, ha, he⟩ := SymForcingData.mem_oneName.1 h1
  rw [← (ZFSet.pair_inj.1 he).1] at ha
  exact gName_mem_cSet_iff.1 ha

/-- The set `{Ċ_β : β : Stage}` of names. -/
noncomputable def famSet : ZFSet.{0} := ZFSet.range bigC

theorem mem_famSet {a : ZFSet.{0}} : a ∈ famSet ↔ ∃ β, a = bigC β := by
  rw [famSet, ZFSet.mem_range]
  exact ⟨fun ⟨β, h⟩ ↦ ⟨β, h.symm⟩, fun ⟨β, h⟩ ↦ ⟨β, h.symm⟩⟩

theorem bigC_mem_famSet (β : Stage) : bigC β ∈ famSet := mem_famSet.2 ⟨β, rfl⟩

/-- **The name `{(Ċ_β, 1) : β : Stage}`** of the family `{C_β : β : Stage}`. -/
noncomputable def famC : ZFSet.{0} := hsData.oneName famSet

theorem actName_mem_famSet (π : HPerm) {a : ZFSet.{0}} (ha : a ∈ famSet) :
    hsData.actName π a ∈ famSet := by
  obtain ⟨β, rfl⟩ := mem_famSet.1 ha
  rw [actName_bigC]
  exact bigC_mem_famSet β

theorem isName_famC : hsData.IsName famC :=
  SymForcingData.isName_oneName fun a ha ↦ by
    obtain ⟨β, rfl⟩ := mem_famSet.1 ha
    exact isName_bigC β

/-- **`famC` is fixed by every `π`.** -/
theorem sym_famC : hsData.sym famC = ⊤ :=
  top_unique (SymForcingData.le_sym_oneName ⊤ fun π _ _ ha ↦ actName_mem_famSet π ha)

theorem actName_famC (π : HPerm) : hsData.actName π famC = famC := by
  rw [← SymForcingData.mem_sym, sym_famC]
  exact Subgroup.mem_top π

theorem hs_famC : hsData.HS famC :=
  SymForcingData.hs_oneName (fun a ha ↦ by
      obtain ⟨β, rfl⟩ := mem_famSet.1 ha
      exact hs_bigC β)
    ⊤ hsData.top_mem fun π _ _ ha ↦ actName_mem_famSet π ha

/-! ### Values (any set `G` containing `1`; no genericity) -/

section Values

variable {G : ZFSet.{0}}

/-- `A_δ = {g_{β,n} : β < δ}`. -/
theorem mem_val_bigA (hone : hsData.one ∈ G) {δ : Stage} {z : ZFSet.{0}} :
    z ∈ val G (bigA δ) ↔ ∃ β, β < δ ∧ ∃ n, z = val G (gName (β, n)) := by
  rw [bigA, Cohen.mem_val_oneName hone]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨β, hβ, n, rfl⟩ := mem_aSet.1 ha
    exact ⟨β, hβ, n, rfl⟩
  · rintro ⟨β, hβ, n, rfl⟩
    exact ⟨_, gName_mem_aSet hβ n, rfl⟩

/-- `C_β = {g_{β,n} : n ∈ ℕ}`. -/
theorem mem_val_bigC (hone : hsData.one ∈ G) {β : Stage} {z : ZFSet.{0}} :
    z ∈ val G (bigC β) ↔ ∃ n, z = val G (gName (β, n)) := by
  rw [bigC, Cohen.mem_val_oneName hone]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨n, rfl⟩ := mem_cSet.1 ha
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨_, gName_mem_cSet β n, rfl⟩

/-- The value of `famC` is `{C_β : β : Stage}`. -/
theorem mem_val_famC (hone : hsData.one ∈ G) {z : ZFSet.{0}} :
    z ∈ val G famC ↔ ∃ β, z = val G (bigC β) := by
  rw [famC, Cohen.mem_val_oneName hone]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨β, rfl⟩ := mem_famSet.1 ha
    exact ⟨β, rfl⟩
  · rintro ⟨β, rfl⟩
    exact ⟨_, bigC_mem_famSet β, rfl⟩

/-- The value of `ġ_{β,n}`: the pairs `(k, (vName v)^G)` with `p (β, n, k) = v` for some
`p ∈ G`. -/
theorem mem_val_gName (hone : hsData.one ∈ G) {β : Stage} {n : ℕ} {z : ZFSet.{0}} :
    z ∈ val G (gName (β, n)) ↔ ∃ k v p, p (β, n, k) = some v ∧ code p ∈ G ∧
      z = ZFSet.pair (natZ k) (val G (vName v)) := by
  rw [mem_val_iff]
  constructor
  · rintro ⟨τ, q, h, hq, rfl⟩
    obtain ⟨k, v, p, hp, rfl, rfl⟩ := pair_mem_gName.1 h
    exact ⟨k, v, p, hp, hq, by rw [Cohen.val_pairName hone, hsData.val_chk hone]⟩
  · rintro ⟨k, v, p, hp, hpG, rfl⟩
    exact ⟨_, _, mem_gName.2 ⟨k, v, p, hp, rfl⟩, hpG,
      by rw [Cohen.val_pairName hone, hsData.val_chk hone]⟩

end Values

end OnbCohen.HS
