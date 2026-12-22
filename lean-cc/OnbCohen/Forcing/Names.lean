import Mathlib

/-!
# Symmetric forcing data and names

This file sets up the raw material for a symmetric (permutation) forcing extension over the
ground model `V = ZFSet.{0}`: the forcing data, names, the group action on names, check names,
hereditarily symmetric names and the values `σ^G` of names at a set `G`. The forcing relation is
built on top of this in a later file.

## Main definitions

* `SymForcingData 𝒢`: a poset `P` with top `one`, a group `𝒢` acting on `P` by automorphisms, and
  a normal filter `F` of subgroups of `𝒢`.
* `IsName σ`: every element of `σ` is a pair `(τ, p)` with `p ∈ P` and `τ` again a name.
* `nameMap f σ`: apply `f` to the condition of every pair `(τ, p) ∈ σ`, recursively in `τ`.
  `D.actName π σ = nameMap (D.act π) σ` is the action `π • σ` of the group on names.
* `check one x`: the check name `x̌ = {(y̌, one) : y ∈ x}`.
* `D.sym σ`: the subgroup `{π | π • σ = σ}`; `D.HS σ`: `σ` is hereditarily symmetric.
* `val G σ = {τ^G : (τ, p) ∈ σ, p ∈ G}`: the value of `σ` at `G`.

## Design choices

* **Lean-level relations.** The order `le`, the action `act` and the filter `F` are plain Lean
  objects (relations and functions on `ZFSet.{0}`, a set of subgroups). Since the ground model is
  `ZFSet.{0}` itself, every such Lean object later becomes a symbol of the expanded language.
* **The action.** A `MulAction 𝒢 ZFSet` would make the group act on *all* sets as part of the
  data; instead `act : 𝒢 → ZFSet → ZFSet` is a plain function with `act 1 = id` and
  `act (π * π') = act π ∘ act π'`, which maps `P` into `P`, preserves and reflects `≤` on `P` and
  fixes `one`. That `act π` maps `P` *onto* `P` follows (`act_surj`). Outside `P` only the
  action laws (`act 1 = id`, `act (π * π') = act π ∘ act π'`) are required, so each `act π` is a
  bijection of all sets; e.g. permute conditions and fix every other set (audit O8).
* **The filter.** `F : Set (Subgroup 𝒢)` contains `⊤`, is upward closed, closed under `⊓`, and
  closed under conjugation `H ↦ π H π⁻¹`, written `H.map (MulAut.conj π).toMonoidHom`.
* **Non-pair elements.** The action on names `nameMap f` is defined on *all* sets: an element
  `pair τ p` of `σ` becomes `pair (nameMap f τ) (f p)`, and an element of `σ` that is not a
  Kuratowski pair is **kept unchanged**. This makes `σ ↦ π • σ` a genuine group action on all of
  `ZFSet.{0}` (`one_actName`, `mul_actName` hold for every `σ`, see `toMulAction`); for names
  (no non-pair elements) the clause is never used. `val` simply ignores non-pair elements.
* **Recursion.** Everything is defined by well-founded recursion on `ZFSet.mem_wf.transGen`:
  if `pair τ p ∈ σ` then `τ` is three `∈`-steps below `σ` (`transGen_of_pair_mem`). The pairs of
  `σ` are indexed by the small type `PairIdx σ` of pairs `(τ, p)` of elements of `⋃₀ ⋃₀ σ` with
  `pair τ p ∈ σ`.
* **`HS` and `IsName` are separate.** `HS σ` only speaks about the pairs in `σ`; the intended
  objects are names that are hereditarily symmetric, `IsName σ ∧ D.HS σ`.
-/

open ZFSet

namespace OnbCohen.Forcing

/-! ### Pairs inside a set -/

/-- `x` is a Kuratowski pair. -/
def IsPair (x : ZFSet.{0}) : Prop := ∃ a b, x = ZFSet.pair a b

lemma isPair_pair (a b : ZFSet.{0}) : IsPair (ZFSet.pair a b) := ⟨a, b, rfl⟩

/-- If `(τ, p) ∈ σ` then `τ ∈ ⋃₀ ⋃₀ σ`. -/
lemma fst_mem_of_pair_mem {τ p σ : ZFSet.{0}} (h : ZFSet.pair τ p ∈ σ) : τ ∈ ⋃₀ ⋃₀ σ :=
  ZFSet.mem_sUnion.mpr
    ⟨{τ}, ZFSet.mem_sUnion.mpr ⟨ZFSet.pair τ p, h, by simp [ZFSet.pair]⟩,
      ZFSet.mem_singleton.mpr rfl⟩

/-- If `(τ, p) ∈ σ` then `p ∈ ⋃₀ ⋃₀ σ`. -/
lemma snd_mem_of_pair_mem {τ p σ : ZFSet.{0}} (h : ZFSet.pair τ p ∈ σ) : p ∈ ⋃₀ ⋃₀ σ :=
  ZFSet.mem_sUnion.mpr
    ⟨{τ, p}, ZFSet.mem_sUnion.mpr ⟨ZFSet.pair τ p, h, by simp [ZFSet.pair]⟩, by simp⟩

/-- If `(τ, p) ∈ σ` then `τ` is below `σ` in the transitive closure of `∈` (three steps). -/
lemma transGen_of_pair_mem {τ p σ : ZFSet.{0}} (h : ZFSet.pair τ p ∈ σ) :
    Relation.TransGen (· ∈ ·) τ σ :=
  Relation.TransGen.head (ZFSet.mem_singleton.mpr rfl) <|
    Relation.TransGen.head (by simp [ZFSet.pair]) <|
      Relation.TransGen.single h

/-- The pairs `(τ, p)` with `pair τ p ∈ σ`, as a small index type. -/
abbrev PairIdx (σ : ZFSet.{0}) : Type 1 :=
  {q : (⋃₀ ⋃₀ σ : ZFSet.{0}) × (⋃₀ ⋃₀ σ : ZFSet.{0}) // ZFSet.pair q.1.1 q.2.1 ∈ σ}

/-! ### Mapping the conditions of a name -/

/-- `nameMap f σ` applies `f` to the condition of every pair in `σ`, recursively:
`pair τ p ∈ σ` becomes `pair (nameMap f τ) (f p)`. Elements of `σ` that are not pairs are kept
unchanged. -/
noncomputable def nameMap (f : ZFSet.{0} → ZFSet.{0}) : ZFSet.{0} → ZFSet.{0} :=
  ZFSet.mem_wf.transGen.fix fun σ ih ↦
    ZFSet.range (fun q : PairIdx σ ↦
        ZFSet.pair (ih q.1.1.1 (transGen_of_pair_mem q.2)) (f q.1.2.1)) ∪
      σ.sep fun x ↦ ¬ IsPair x

theorem nameMap_eq (f : ZFSet.{0} → ZFSet.{0}) (σ : ZFSet.{0}) :
    nameMap f σ = ZFSet.range (fun q : PairIdx σ ↦ ZFSet.pair (nameMap f q.1.1.1) (f q.1.2.1)) ∪
      σ.sep fun x ↦ ¬ IsPair x :=
  WellFounded.fix_eq ZFSet.mem_wf.transGen _ σ

/-- Membership in `nameMap f σ`. -/
theorem mem_nameMap (f : ZFSet.{0} → ZFSet.{0}) (σ x : ZFSet.{0}) :
    x ∈ nameMap f σ ↔
      (∃ τ p, ZFSet.pair τ p ∈ σ ∧ x = ZFSet.pair (nameMap f τ) (f p)) ∨ (x ∈ σ ∧ ¬ IsPair x) := by
  rw [nameMap_eq, ZFSet.mem_union, ZFSet.mem_range, ZFSet.mem_sep]
  refine or_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨⟨⟨τ, p⟩, h⟩, rfl⟩
    exact ⟨τ.1, p.1, h, rfl⟩
  · rintro ⟨τ, p, h, rfl⟩
    exact ⟨⟨⟨⟨τ, fst_mem_of_pair_mem h⟩, ⟨p, snd_mem_of_pair_mem h⟩⟩, h⟩, rfl⟩

/-- A pair lies in `nameMap f σ` iff it comes from a pair of `σ`. -/
theorem pair_mem_nameMap (f : ZFSet.{0} → ZFSet.{0}) (σ a b : ZFSet.{0}) :
    ZFSet.pair a b ∈ nameMap f σ ↔
      ∃ τ p, ZFSet.pair τ p ∈ σ ∧ a = nameMap f τ ∧ b = f p := by
  rw [mem_nameMap]
  simp only [ZFSet.pair_inj, isPair_pair, not_true_eq_false, and_false, or_false]

/-- A non-pair lies in `nameMap f σ` iff it lies in `σ`. -/
theorem mem_nameMap_of_not_isPair (f : ZFSet.{0} → ZFSet.{0}) (σ : ZFSet.{0}) {x : ZFSet.{0}}
    (hx : ¬ IsPair x) : x ∈ nameMap f σ ↔ x ∈ σ := by
  rw [mem_nameMap]
  constructor
  · rintro (⟨τ, p, _, rfl⟩ | ⟨h, _⟩)
    · exact absurd (isPair_pair _ _) hx
    · exact h
  · exact fun h ↦ Or.inr ⟨h, hx⟩

/-- Extensionality for sets compared through pairs and non-pairs separately. -/
lemma ext_pair {σ σ' : ZFSet.{0}}
    (hp : ∀ a b, ZFSet.pair a b ∈ σ ↔ ZFSet.pair a b ∈ σ')
    (hn : ∀ x, ¬ IsPair x → (x ∈ σ ↔ x ∈ σ')) : σ = σ' := by
  ext x
  by_cases hx : IsPair x
  · obtain ⟨a, b, rfl⟩ := hx
    exact hp a b
  · exact hn x hx

/-- Induction along the transitive closure of `∈` (the recursion order of this file). -/
theorem transGen_induction {C : ZFSet.{0} → Prop} (σ : ZFSet.{0})
    (h : ∀ σ, (∀ τ, Relation.TransGen (· ∈ ·) τ σ → C τ) → C σ) : C σ :=
  ZFSet.mem_wf.transGen.induction σ h

theorem nameMap_id (σ : ZFSet.{0}) : nameMap id σ = σ := by
  induction σ using transGen_induction
  rename_i σ ih
  refine ext_pair (fun a b ↦ ?_) (fun x hx ↦ mem_nameMap_of_not_isPair _ _ hx)
  rw [pair_mem_nameMap]
  constructor
  · rintro ⟨τ, p, h, rfl, rfl⟩
    rwa [ih τ (transGen_of_pair_mem h)]
  · intro h
    exact ⟨a, b, h, (ih a (transGen_of_pair_mem h)).symm, rfl⟩

theorem nameMap_comp (f g : ZFSet.{0} → ZFSet.{0}) (σ : ZFSet.{0}) :
    nameMap (f ∘ g) σ = nameMap f (nameMap g σ) := by
  induction σ using transGen_induction
  rename_i σ ih
  refine ext_pair (fun a b ↦ ?_) (fun x hx ↦ ?_)
  · rw [pair_mem_nameMap, pair_mem_nameMap]
    constructor
    · rintro ⟨τ, p, h, rfl, rfl⟩
      exact ⟨nameMap g τ, g p, (pair_mem_nameMap g σ _ _).mpr ⟨τ, p, h, rfl, rfl⟩,
        ih τ (transGen_of_pair_mem h), rfl⟩
    · rintro ⟨τ', p', h', rfl, rfl⟩
      obtain ⟨τ, p, h, rfl, rfl⟩ := (pair_mem_nameMap g σ _ _).mp h'
      exact ⟨τ, p, h, (ih τ (transGen_of_pair_mem h)).symm, rfl⟩
  · rw [mem_nameMap_of_not_isPair _ _ hx, mem_nameMap_of_not_isPair _ _ hx,
      mem_nameMap_of_not_isPair _ _ hx]

/-! ### Check names -/

/-- The check name `x̌ = {(y̌, one) : y ∈ x}` (by `∈`-recursion). -/
noncomputable def check (one : ZFSet.{0}) : ZFSet.{0} → ZFSet.{0} :=
  ZFSet.mem_wf.fix fun x ih ↦ ZFSet.range fun y : x ↦ ZFSet.pair (ih y.1 y.2) one

theorem check_eq (one x : ZFSet.{0}) :
    check one x = ZFSet.range fun y : x ↦ ZFSet.pair (check one y.1) one :=
  WellFounded.fix_eq ZFSet.mem_wf _ x

theorem mem_check (one x z : ZFSet.{0}) :
    z ∈ check one x ↔ ∃ y ∈ x, z = ZFSet.pair (check one y) one := by
  rw [check_eq, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨y, hy⟩, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩

theorem pair_mem_check (one x a b : ZFSet.{0}) :
    ZFSet.pair a b ∈ check one x ↔ ∃ y ∈ x, a = check one y ∧ b = one := by
  simp only [mem_check, ZFSet.pair_inj]

lemma isPair_of_mem_check {one x z : ZFSet.{0}} (h : z ∈ check one x) : IsPair z := by
  obtain ⟨y, _, rfl⟩ := (mem_check one x z).mp h
  exact isPair_pair _ _

/-- A map fixing `one` fixes every check name. -/
theorem nameMap_check (f : ZFSet.{0} → ZFSet.{0}) (one : ZFSet.{0}) (hf : f one = one)
    (x : ZFSet.{0}) : nameMap f (check one x) = check one x := by
  induction x using ZFSet.inductionOn with
  | h x ih =>
    refine ext_pair (fun a b ↦ ?_) (fun z hz ↦ ?_)
    · rw [pair_mem_nameMap, pair_mem_check]
      constructor
      · rintro ⟨τ, p, h, rfl, rfl⟩
        obtain ⟨y, hy, rfl, hp⟩ := (pair_mem_check one x τ p).mp h
        exact ⟨y, hy, ih y hy, by rw [hp, hf]⟩
      · rintro ⟨y, hy, rfl, hb⟩
        exact ⟨check one y, one, (pair_mem_check one x _ _).mpr ⟨y, hy, rfl, rfl⟩,
          (ih y hy).symm, by rw [hb, hf]⟩
    · rw [mem_nameMap_of_not_isPair _ _ hz]

/-! ### Values of names -/

/-- The value `σ^G = {τ^G : (τ, p) ∈ σ, p ∈ G}` of `σ` at `G` (no assumption on `G`; it is
meant to be a generic filter). Elements of `σ` that are not pairs are ignored. -/
noncomputable def val (G : ZFSet.{0}) : ZFSet.{0} → ZFSet.{0} :=
  ZFSet.mem_wf.transGen.fix fun σ ih ↦
    ZFSet.range fun q : {q : PairIdx σ // q.1.2.1 ∈ G} ↦
      ih q.1.1.1.1 (transGen_of_pair_mem q.1.2)

theorem val_eq (G σ : ZFSet.{0}) :
    val G σ = ZFSet.range fun q : {q : PairIdx σ // q.1.2.1 ∈ G} ↦ val G q.1.1.1.1 :=
  WellFounded.fix_eq ZFSet.mem_wf.transGen _ σ

/-- Membership in the value of a name. -/
theorem mem_val_iff (G σ x : ZFSet.{0}) :
    x ∈ val G σ ↔ ∃ τ p, ZFSet.pair τ p ∈ σ ∧ p ∈ G ∧ x = val G τ := by
  rw [val_eq, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨τ, p⟩, h⟩, hp⟩, rfl⟩
    exact ⟨τ.1, p.1, h, hp, rfl⟩
  · rintro ⟨τ, p, h, hp, rfl⟩
    exact ⟨⟨⟨⟨⟨τ, fst_mem_of_pair_mem h⟩, ⟨p, snd_mem_of_pair_mem h⟩⟩, h⟩, hp⟩, rfl⟩

/-- If `one ∈ G`, the check name `x̌` has value `x`. -/
theorem val_check (G one : ZFSet.{0}) (hone : one ∈ G) (x : ZFSet.{0}) :
    val G (check one x) = x := by
  induction x using ZFSet.inductionOn with
  | h x ih =>
    ext z
    rw [mem_val_iff]
    constructor
    · rintro ⟨τ, p, h, _, rfl⟩
      obtain ⟨y, hy, rfl, rfl⟩ := (pair_mem_check one x τ p).mp h
      rwa [ih y hy]
    · intro hz
      exact ⟨check one z, one, (pair_mem_check one x _ _).mpr ⟨z, hz, rfl, rfl⟩, hone,
        (ih z hz).symm⟩

/-- The image `{f p : p ∈ G}` of a set under a function. -/
noncomputable def imageSet (f : ZFSet.{0} → ZFSet.{0}) (G : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.range fun p : G ↦ f p.1

theorem mem_imageSet (f : ZFSet.{0} → ZFSet.{0}) (G y : ZFSet.{0}) :
    y ∈ imageSet f G ↔ ∃ p ∈ G, f p = y := by
  rw [imageSet, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨p, hp⟩, rfl⟩
    exact ⟨p, hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩

/-- For an injective `f`, mapping the conditions of `σ` by `f` and evaluating at `f[G]` gives
the same value as evaluating `σ` at `G`. -/
theorem val_nameMap {f : ZFSet.{0} → ZFSet.{0}} (hf : Function.Injective f) (G σ : ZFSet.{0}) :
    val (imageSet f G) (nameMap f σ) = val G σ := by
  induction σ using transGen_induction
  rename_i σ ih
  ext x
  rw [mem_val_iff, mem_val_iff]
  constructor
  · rintro ⟨a, b, h, hb, rfl⟩
    obtain ⟨τ, p, hτ, rfl, rfl⟩ := (pair_mem_nameMap f σ a b).mp h
    obtain ⟨p', hp', hpp'⟩ := (mem_imageSet f G _).mp hb
    rw [hf hpp'] at hp'
    exact ⟨τ, p, hτ, hp', ih τ (transGen_of_pair_mem hτ)⟩
  · rintro ⟨τ, p, hτ, hp, rfl⟩
    exact ⟨nameMap f τ, f p, (pair_mem_nameMap f σ _ _).mpr ⟨τ, p, hτ, rfl, rfl⟩,
      (mem_imageSet f G _).mpr ⟨p, hp, rfl⟩, (ih τ (transGen_of_pair_mem hτ)).symm⟩

/-! ### Symmetric forcing data -/

/-- **Symmetric forcing data** over `ZFSet.{0}` with symmetry group `𝒢`:
* a poset: the set of conditions `P` with a preorder `le` on its members and a top `one`;
* an action `act` of `𝒢` on sets by automorphisms of the poset (it maps `P` into `P`, preserves
  and reflects `le`, fixes `one`);
* a *normal filter* `F` of subgroups of `𝒢`: contains `⊤`, upward closed, closed under
  intersections and under conjugation. -/
structure SymForcingData (𝒢 : Type) [Group 𝒢] where
  /-- The set of conditions. -/
  P : ZFSet.{0}
  /-- The order on conditions (`le p q`: `p` is stronger than `q`). -/
  le : ZFSet.{0} → ZFSet.{0} → Prop
  le_refl : ∀ p ∈ P, le p p
  le_trans : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, le p q → le q r → le p r
  /-- The weakest condition. -/
  one : ZFSet.{0}
  one_mem : one ∈ P
  le_one : ∀ p ∈ P, le p one
  /-- The action of the group on sets (a group action on all sets; only its effect on `P` matters
  for forcing). -/
  act : 𝒢 → ZFSet.{0} → ZFSet.{0}
  act_one : ∀ p, act 1 p = p
  act_mul : ∀ π π' p, act (π * π') p = act π (act π' p)
  act_mem : ∀ π, ∀ p ∈ P, act π p ∈ P
  act_le_act : ∀ π, ∀ p ∈ P, ∀ q ∈ P, le (act π p) (act π q) ↔ le p q
  act_one_eq : ∀ π, act π one = one
  /-- The normal filter of subgroups. -/
  F : Set (Subgroup 𝒢)
  top_mem : ⊤ ∈ F
  mem_of_le : ∀ H K : Subgroup 𝒢, H ∈ F → H ≤ K → K ∈ F
  inf_mem : ∀ H K : Subgroup 𝒢, H ∈ F → K ∈ F → H ⊓ K ∈ F
  conj_mem : ∀ (π : 𝒢) (H : Subgroup 𝒢), H ∈ F → H.map (MulAut.conj π).toMonoidHom ∈ F
  /-- A coding of subgroups by sets (Push 18): `sgOf e` is the subgroup coded by `e`, used by
  the language symbol `stab` ("`x` is fixed by the subgroup coded by `e`"). No property is
  required; the default codes only `⊤`. For Cohen's data, `sgOf e` is the pointwise stabilizer
  of the naturals in `e` (`fix E` when `e` codes the finite set `E`). -/
  sgOf : ZFSet.{0} → Subgroup 𝒢 := fun _ ↦ ⊤
  /-- A coding of group elements by sets (Push 22): `gOf g` is the element of `𝒢` coded by `g`,
  used by the language symbols `actR`, `cactR` and `inSg`. No property is required; the default
  codes only `1`. For Cohen's data, `gOf g` is the permutation whose graph on von Neumann naturals
  is `g` (else `1`). -/
  gOf : ZFSet.{0} → 𝒢 := fun _ ↦ 1

namespace SymForcingData

variable {𝒢 : Type} [Group 𝒢] (D : SymForcingData 𝒢)

lemma act_inv_act (π : 𝒢) (p : ZFSet.{0}) : D.act π⁻¹ (D.act π p) = p := by
  rw [← D.act_mul, inv_mul_cancel, D.act_one]

lemma act_act_inv (π : 𝒢) (p : ZFSet.{0}) : D.act π (D.act π⁻¹ p) = p := by
  rw [← D.act_mul, mul_inv_cancel, D.act_one]

lemma act_injective (π : 𝒢) : Function.Injective (D.act π) := fun p q h ↦ by
  rw [← D.act_inv_act π p, h, D.act_inv_act]

/-- Each `act π` maps `P` onto `P`. -/
lemma act_surj (π : 𝒢) {q : ZFSet.{0}} (hq : q ∈ D.P) : ∃ p ∈ D.P, D.act π p = q :=
  ⟨D.act π⁻¹ q, D.act_mem _ _ hq, D.act_act_inv π q⟩

/-! #### Names -/

/-- `IsName σ`: every element of `σ` is a pair `(τ, p)` with `p ∈ P` and `τ` a name
(by recursion on `ZFSet.mem_wf.transGen`). -/
def IsName : ZFSet.{0} → Prop :=
  ZFSet.mem_wf.transGen.fix fun σ ih ↦
    (∀ x ∈ σ, IsPair x) ∧
      ∀ τ p (h : ZFSet.pair τ p ∈ σ), p ∈ D.P ∧ ih τ (transGen_of_pair_mem h)

theorem isName_iff' (σ : ZFSet.{0}) :
    D.IsName σ ↔
      (∀ x ∈ σ, IsPair x) ∧ ∀ τ p, ZFSet.pair τ p ∈ σ → p ∈ D.P ∧ D.IsName τ :=
  Iff.of_eq (WellFounded.fix_eq ZFSet.mem_wf.transGen _ σ)

/-- Unfolding `IsName`: every element of `σ` is `pair τ p` with `p ∈ P` and `IsName τ`. -/
theorem isName_iff (σ : ZFSet.{0}) :
    D.IsName σ ↔ ∀ x ∈ σ, ∃ τ p, x = ZFSet.pair τ p ∧ p ∈ D.P ∧ D.IsName τ := by
  rw [isName_iff']
  constructor
  · rintro ⟨h1, h2⟩ x hx
    obtain ⟨τ, p, rfl⟩ := h1 x hx
    exact ⟨τ, p, rfl, h2 τ p hx⟩
  · intro h
    refine ⟨fun x hx ↦ ?_, fun τ p hτ ↦ ?_⟩
    · obtain ⟨τ, p, rfl, -⟩ := h x hx
      exact isPair_pair _ _
    · obtain ⟨τ', p', he, hp, hτ'⟩ := h _ hτ
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp he
      exact ⟨hp, hτ'⟩

/-! #### The action on names -/

/-- The action `π • σ` of the group on names: `{(π • τ, act π p) : (τ, p) ∈ σ}` (non-pair
elements of `σ` are kept unchanged). -/
noncomputable def actName (π : 𝒢) (σ : ZFSet.{0}) : ZFSet.{0} := nameMap (D.act π) σ

theorem mem_actName (π : 𝒢) (σ x : ZFSet.{0}) :
    x ∈ D.actName π σ ↔
      (∃ τ p, ZFSet.pair τ p ∈ σ ∧ x = ZFSet.pair (D.actName π τ) (D.act π p)) ∨
        (x ∈ σ ∧ ¬ IsPair x) :=
  mem_nameMap _ σ x

theorem pair_mem_actName (π : 𝒢) (σ a b : ZFSet.{0}) :
    ZFSet.pair a b ∈ D.actName π σ ↔
      ∃ τ p, ZFSet.pair τ p ∈ σ ∧ a = D.actName π τ ∧ b = D.act π p :=
  pair_mem_nameMap _ σ a b

@[simp]
theorem one_actName (σ : ZFSet.{0}) : D.actName 1 σ = σ := by
  rw [actName, show D.act 1 = id from funext D.act_one, nameMap_id]

theorem mul_actName (π π' : 𝒢) (σ : ZFSet.{0}) :
    D.actName (π * π') σ = D.actName π (D.actName π' σ) := by
  rw [actName, show D.act (π * π') = D.act π ∘ D.act π' from funext (D.act_mul π π'),
    nameMap_comp]
  rfl

@[simp]
theorem inv_actName_actName (π : 𝒢) (σ : ZFSet.{0}) :
    D.actName π⁻¹ (D.actName π σ) = σ := by
  rw [← mul_actName, inv_mul_cancel, one_actName]

@[simp]
theorem actName_inv_actName (π : 𝒢) (σ : ZFSet.{0}) :
    D.actName π (D.actName π⁻¹ σ) = σ := by
  rw [← mul_actName, mul_inv_cancel, one_actName]

theorem actName_injective (π : 𝒢) : Function.Injective (D.actName π) := fun σ σ' h ↦ by
  rw [← D.inv_actName_actName π σ, h, inv_actName_actName]

/-- The action on names is a group action on all of `ZFSet.{0}` (not an instance, since it
depends on `D`). -/
@[reducible]
noncomputable def toMulAction : MulAction 𝒢 ZFSet.{0} where
  smul := D.actName
  one_smul := D.one_actName
  mul_smul := D.mul_actName

/-- The action maps names to names. -/
theorem isName_actName (π : 𝒢) {σ : ZFSet.{0}} (hσ : D.IsName σ) : D.IsName (D.actName π σ) := by
  revert hσ
  induction σ using transGen_induction
  rename_i σ ih
  intro hσ
  rw [isName_iff'] at hσ ⊢
  refine ⟨fun x hx ↦ ?_, fun a b h ↦ ?_⟩
  · rcases (D.mem_actName π σ x).mp hx with ⟨τ, p, _, rfl⟩ | ⟨hx', _⟩
    · exact isPair_pair _ _
    · exact hσ.1 x hx'
  · obtain ⟨τ, p, hτ, rfl, rfl⟩ := (D.pair_mem_actName π σ a b).mp h
    obtain ⟨hp, hτn⟩ := hσ.2 τ p hτ
    exact ⟨D.act_mem π p hp, ih τ (transGen_of_pair_mem hτ) hτn⟩

/-! #### Check names -/

/-- The check name of `x` for this poset: `x̌ = {(y̌, one) : y ∈ x}`. -/
noncomputable abbrev chk (x : ZFSet.{0}) : ZFSet.{0} := check D.one x

theorem isName_check (x : ZFSet.{0}) : D.IsName (D.chk x) := by
  induction x using ZFSet.inductionOn with
  | h x ih =>
    rw [isName_iff']
    refine ⟨fun z hz ↦ isPair_of_mem_check hz, fun τ p h ↦ ?_⟩
    obtain ⟨y, hy, rfl, rfl⟩ := (pair_mem_check _ x τ p).mp h
    exact ⟨D.one_mem, ih y hy⟩

@[simp]
theorem actName_check (π : 𝒢) (x : ZFSet.{0}) : D.actName π (D.chk x) = D.chk x :=
  nameMap_check _ _ (D.act_one_eq π) x

/-! #### Symmetry groups and hereditarily symmetric names -/

/-- The symmetry group `sym σ = {π | π • σ = σ}` of `σ`. -/
def sym (σ : ZFSet.{0}) : Subgroup 𝒢 where
  carrier := {π | D.actName π σ = σ}
  one_mem' := D.one_actName σ
  mul_mem' {π π'} hπ hπ' := by
    simp only [Set.mem_ofPred_eq] at hπ hπ' ⊢
    rw [mul_actName, hπ', hπ]
  inv_mem' {π} hπ := by
    simp only [Set.mem_ofPred_eq] at hπ ⊢
    conv_lhs => rw [← hπ]
    exact D.inv_actName_actName π σ

theorem mem_sym (π : 𝒢) (σ : ZFSet.{0}) : π ∈ D.sym σ ↔ D.actName π σ = σ := Iff.rfl

/-- `sym (π • σ) = π (sym σ) π⁻¹`. -/
theorem sym_actName (π : 𝒢) (σ : ZFSet.{0}) :
    D.sym (D.actName π σ) = (D.sym σ).map (MulAut.conj π).toMonoidHom := by
  ext ρ
  rw [Subgroup.mem_map_equiv, mem_sym, mem_sym, MulAut.conj_symm_apply, mul_actName,
    mul_actName]
  constructor
  · intro h
    rw [h, inv_actName_actName]
  · intro h
    have := congrArg (D.actName π) h
    rwa [actName_inv_actName] at this

/-- `HS σ`: `σ` is hereditarily symmetric: `sym σ ∈ F`, and `HS τ` for every pair
`(τ, p) ∈ σ` (by recursion on `ZFSet.mem_wf.transGen`). -/
def HS : ZFSet.{0} → Prop :=
  ZFSet.mem_wf.transGen.fix fun σ ih ↦
    D.sym σ ∈ D.F ∧ ∀ τ p (h : ZFSet.pair τ p ∈ σ), ih τ (transGen_of_pair_mem h)

/-- Unfolding `HS`. -/
theorem hs_iff (σ : ZFSet.{0}) :
    D.HS σ ↔ D.sym σ ∈ D.F ∧ ∀ τ p, ZFSet.pair τ p ∈ σ → D.HS τ :=
  Iff.of_eq (WellFounded.fix_eq ZFSet.mem_wf.transGen _ σ)

/-- Check names are hereditarily symmetric. -/
theorem hs_check (x : ZFSet.{0}) : D.HS (D.chk x) := by
  induction x using ZFSet.inductionOn with
  | h x ih =>
    rw [hs_iff]
    refine ⟨?_, fun τ p h ↦ ?_⟩
    · have : D.sym (D.chk x) = ⊤ := by
        ext π
        simp [mem_sym]
      rw [this]
      exact D.top_mem
    · obtain ⟨y, hy, rfl, rfl⟩ := (pair_mem_check _ x τ p).mp h
      exact ih y hy

/-- The action preserves `HS` (this uses that `F` is closed under conjugation). -/
theorem hs_actName (π : 𝒢) {σ : ZFSet.{0}} (hσ : D.HS σ) : D.HS (D.actName π σ) := by
  revert hσ
  induction σ using transGen_induction
  rename_i σ ih
  intro hσ
  rw [hs_iff] at hσ ⊢
  refine ⟨?_, fun a b h ↦ ?_⟩
  · rw [sym_actName]
    exact D.conj_mem π _ hσ.1
  · obtain ⟨τ, p, hτ, rfl, rfl⟩ := (D.pair_mem_actName π σ a b).mp h
    exact ih τ (transGen_of_pair_mem hτ) (hσ.2 τ p hτ)

/-! #### Values -/

/-- The image `π G = {act π p : p ∈ G}` of a set of conditions. -/
noncomputable def actSet (π : 𝒢) (G : ZFSet.{0}) : ZFSet.{0} := imageSet (D.act π) G

/-- `(π • σ)^(π G) = σ^G`. -/
theorem val_actName (π : 𝒢) (G σ : ZFSet.{0}) :
    val (D.actSet π G) (D.actName π σ) = val G σ :=
  val_nameMap (D.act_injective π) G σ

/-- If `one ∈ G`, the check name `x̌` has value `x`. -/
theorem val_chk {G : ZFSet.{0}} (hone : D.one ∈ G) (x : ZFSet.{0}) : val G (D.chk x) = x :=
  val_check G D.one hone x

end SymForcingData

/-! ### Sanity instance: the trivial forcing data -/

/-- The trivial symmetric forcing data: one condition `∅`, the trivial group, all subgroups. -/
noncomputable def trivialSymForcingData : SymForcingData Unit where
  P := {∅}
  le _ _ := True
  le_refl _ _ := trivial
  le_trans _ _ _ _ _ _ _ _ := trivial
  one := ∅
  one_mem := ZFSet.mem_singleton.mpr rfl
  le_one _ _ := trivial
  act _ p := p
  act_one _ := rfl
  act_mul _ _ _ := rfl
  act_mem _ _ h := h
  act_le_act _ _ _ _ _ := Iff.rfl
  act_one_eq _ := rfl
  F := Set.univ
  top_mem := Set.mem_univ _
  mem_of_le _ _ _ _ := Set.mem_univ _
  inf_mem _ _ _ _ := Set.mem_univ _
  conj_mem _ _ _ := Set.mem_univ _

example (x : ZFSet.{0}) :
    val {∅} (trivialSymForcingData.chk x) = x ∧ trivialSymForcingData.HS
      (trivialSymForcingData.chk x) ∧ trivialSymForcingData.IsName (trivialSymForcingData.chk x) :=
  ⟨trivialSymForcingData.val_chk (ZFSet.mem_singleton.mpr rfl) x,
    trivialSymForcingData.hs_check x, trivialSymForcingData.isName_check x⟩

end OnbCohen.Forcing
