import OnbCohen.Forcing.ZF

/-!
# Countable elementary hulls of `ZFSet.{0}` and their Mostowski collapse

This file is generic (no forcing). It is the "Option A+" step of the Stage 3 design
(`stage3-design.md`, §2 and §9 item 1): the ground model of the forcing construction is the
**Mostowski collapse of a countable elementary substructure** of Lean's universe of sets.

## The construction

* **V := `ZFSet.{0}`.** Take any *relational* language `L'` with countably many symbols and any
  `L'`-structure on `ZFSet.{0}` (every symbol may be an arbitrary Lean relation). Together with
  `∈` (the global `Lset`-structure, Lean's own membership) this makes `ZFSet.{0}` an
  `Lset.sum L'`-structure, which is a model of `ZFC (Lset.sum L')` (`zfset_model_ZFC_of`).
* **Hull.** `exists_countable_hull` (downward Löwenheim–Skolem, Mathlib's
  `exists_elementarySubstructure_card_eq`): every countable `s` lies in a countable elementary
  substructure `S`. `hull s hs` is a chosen one.
* **Collapse.** `S` is extensional (`hull_ext`, from elementarity and extensionality in V) and `∈`
  is well-founded on it, so `collapse S : S → ZFSet.{0}`,
  `collapse x = {collapse y : y ∈ S, y ∈ x}`, is injective and preserves and reflects `∈`
  (`collapse_injective`, `collapse_mem_collapse_iff`). Its image is the transitive set
  `collapseSet S` (`isTransitive_collapseSet`), countable when `S` is.
* **Transported structure.** `Model S` is the type of elements of `collapseSet S`. Its
  `Lset`-structure is **Lean's real membership** (`Lset.structureOf`; an instance on this type
  only, not on all of `ZFSet`), and its `L'`-structure is transported along the collapse: a
  symbol holds of collapsed elements iff it holds in V of the original elements. Then
  `collapseIso S : S ≃[Lset.sum L'] Model S` and the **transfer theorem**
  `realize_collapse_iff`: a formula holds in `Model S` of collapsed elements iff it holds in V of
  the original elements. Corollary: `Model S ⊨ ZFC (Lset.sum L')` (`model_ZFC`).

## Why transport the symbols (design §10, item 3)

On the collapse, the transported symbol `R^M(collapse x⃗)` means `R(x⃗)` in V. Re-evaluating the
Lean predicate `R` at the *collapsed* arguments would in general give a different answer (e.g. a
forcing statement "x is countable" about the collapse of ω₁). The truth lemma for the forcing
extension must therefore use the transported relations, which is what `Model S` provides.

## Useful closure facts

`exists_mem_of_realize` (Tarski–Vaught: a named formula with parameters in `S` that has a witness
in V has one in `S`), `empty_mem`, `pairSet_mem` (`{x, y}`), `pair_mem` (Kuratowski pairs), and
`collapse_empty`, `collapse_pairSet`, `collapse_pair`: the collapse of a pair is the pair of the
collapses (so collapsed names are again sets of pairs).
-/

open FirstOrder FirstOrder.Language Cardinal

namespace OnbCohen.Forcing

/-! ### Countability of the languages -/

instance : Countable (Σ n, SetRel n) := by
  refine Function.Injective.countable (f := fun _ : Σ n, SetRel n ↦ ()) ?_
  rintro ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ _
  rfl

instance : Countable Lset.Symbols := by
  change Countable ((Σ l, Empty) ⊕ (Σ l, SetRel l))
  infer_instance

/-- The plain language of set theory is countable. -/
theorem card_Lset_le : Lset.card ≤ ℵ₀ := Cardinal.mk_le_aleph0

/-- `ZFSet.{0}` is infinite (iterated singletons have distinct ranks). -/
theorem infinite_zfset : Infinite ZFSet.{0} := by
  let f : ℕ → ZFSet.{0} := fun n ↦ Nat.rec ∅ (fun _ x ↦ {x}) n
  have hrank : ∀ n, (f n).rank = (n : Ordinal.{0}) := by
    intro n
    induction n with
    | zero => simp [f]
    | succ n ih => simp [f, ih, Order.succ_eq_add_one]
  refine Infinite.of_injective f fun m n h ↦ ?_
  have h' : (m : Ordinal.{0}) = (n : Ordinal.{0}) := by rw [← hrank m, ← hrank n, h]
  exact Nat.cast_injective h'

namespace Hull

variable {L' : FirstOrder.Language.{0, 0}} [L'.Structure ZFSet.{0}]

omit [L'.Structure ZFSet.{0}] in
/-- `Lset.sum L'` is countable if `L'` is. -/
theorem card_sum_le [Countable L'.Symbols] : (Lset.sum L').card ≤ ℵ₀ := by
  rw [card_sum, lift_uzero, lift_uzero]
  exact add_le_aleph0.2 ⟨card_Lset_le, Cardinal.mk_le_aleph0⟩

/-! ### The countable elementary hull -/

/-- **Downward Löwenheim–Skolem for V.** Every countable set `s` of `ZFSet`s lies in a countable
elementary `Lset.sum L'`-substructure `S` of `ZFSet.{0}`. -/
theorem exists_countable_hull [Countable L'.Symbols] (s : Set ZFSet.{0}) (hs : s.Countable) :
    ∃ S : (Lset.sum L').ElementarySubstructure ZFSet.{0}, s ⊆ S ∧ Countable S := by
  have hs_le : Cardinal.lift.{0, 1} #s ≤ Cardinal.lift.{1, 0} (ℵ₀ : Cardinal.{0}) := by
    simpa using Cardinal.mk_le_aleph0_iff.mpr hs.to_subtype
  have hL_le : Cardinal.lift.{0, 0} (Lset.sum L').card ≤
      Cardinal.lift.{0, 0} (ℵ₀ : Cardinal.{0}) := by
    simpa using card_sum_le
  have hM_ge : Cardinal.lift.{1, 0} (ℵ₀ : Cardinal.{0}) ≤ Cardinal.lift.{0, 1} #(ZFSet.{0}) := by
    have : Infinite ZFSet.{0} := infinite_zfset
    simp
  obtain ⟨S, hsS, hcard⟩ :=
    exists_elementarySubstructure_card_eq (Lset.sum L') s (ℵ₀ : Cardinal.{0}) le_rfl hs_le hL_le
      hM_ge
  have hcard' : #S = (ℵ₀ : Cardinal.{1}) := by simpa using hcard
  exact ⟨S, hsS, Cardinal.mk_le_aleph0_iff.mp hcard'.le⟩

/-- A chosen countable elementary hull of the countable set `s`. -/
noncomputable def hull [Countable L'.Symbols] (s : Set ZFSet.{0}) (hs : s.Countable) :
    (Lset.sum L').ElementarySubstructure ZFSet.{0} :=
  Classical.choose (exists_countable_hull s hs)

theorem subset_hull [Countable L'.Symbols] (s : Set ZFSet.{0}) (hs : s.Countable) :
    s ⊆ hull (L' := L') s hs :=
  (Classical.choose_spec (exists_countable_hull (L' := L') s hs)).1

instance countable_hull [Countable L'.Symbols] (s : Set ZFSet.{0}) (hs : s.Countable) :
    Countable (hull (L' := L') s hs) :=
  (Classical.choose_spec (exists_countable_hull (L' := L') s hs)).2

/-! ### Elementary substructures of V -/

section Sub

variable (S : (Lset.sum L').ElementarySubstructure ZFSet.{0})

/-- An elementary substructure of V interprets `∈` as Lean's membership of the underlying sets. -/
instance setStructure_sub : SetStructure (Lset.sum L') S (fun a b ↦ a.1 ∈ b.1) :=
  ⟨fun x ↦ relMap_memSymb (L := Lset.sum L') (M := ZFSet.{0}) (fun i ↦ (x i).1)⟩

/-- An elementary substructure of V is a model of `ZFC (Lset.sum L')`. -/
theorem sub_model_ZFC : S ⊨ ZFC (Lset.sum L') :=
  (S.theory_model_iff _).2 zfset_model_ZFC_of

/-- **Extensionality of the hull**: two sets of `S` with the same elements *in `S`* are equal. -/
theorem hull_ext {x y : ZFSet.{0}} (hx : x ∈ S) (hy : y ∈ S)
    (h : ∀ z ∈ S, z ∈ x ↔ z ∈ y) : x = y := by
  have hext : S ⊨ extensionality (Lset.sum L') :=
    (sub_model_ZFC S).realize_of_mem _ (by simp [ZFC, ZF])
  rw [realize_extensionality] at hext
  exact congrArg Subtype.val (hext ⟨x, hx⟩ ⟨y, hy⟩ fun z ↦ h z.1 z.2)

/-- **Tarski–Vaught for named formulas.** If a named `Lset.sum L'`-formula `φ` with parameters
from `S` (assignment `v`) has a witness for the variable `x` in V, it has one in `S`. -/
theorem exists_mem_of_realize (φ : (Lset.sum L').Formula String) (x : String) (v : String → S)
    (h : ∃ a : ZFSet.{0}, φ.Realize (Function.update (Subtype.val ∘ v) x a)) :
    ∃ b : S, φ.Realize (Function.update (Subtype.val ∘ v) x b.1) := by
  have h1 : (Named.exF x φ).Realize (S.subtype ∘ v) := by
    rw [ElementarySubstructure.coe_subtype, Named.realize_exF]
    exact h
  rw [ElementaryEmbedding.map_formula, Named.realize_exF] at h1
  obtain ⟨b, hb⟩ := h1
  refine ⟨b, ?_⟩
  rw [← ElementaryEmbedding.map_formula S.subtype, ElementarySubstructure.coe_subtype,
    Function.comp_update] at hb
  exact hb

/-- The empty set belongs to every elementary substructure of V. -/
theorem empty_mem : (∅ : ZFSet.{0}) ∈ S := by
  obtain ⟨c⟩ : Nonempty S := inferInstance
  have hV : ∃ a : ZFSet.{0}, (Named.allF (L := Lset.sum L') "w" (∼(Named.memF "w" "z"))).Realize
      (Function.update (Subtype.val ∘ fun _ : String ↦ c) "z" a) := by
    refine ⟨∅, ?_⟩
    rw [Named.realize_allF]
    intro a
    rw [Formula.realize_not, Named.realize_memF]
    simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
      Function.update_of_ne]
    exact ZFSet.notMem_empty a
  obtain ⟨b, hb⟩ := exists_mem_of_realize S _ "z" _ hV
  have : b.1 = ∅ := ZFSet.eq_empty b.1 |>.2 fun w hw ↦ by
    rw [Named.realize_allF] at hb
    have := hb w
    rw [Formula.realize_not, Named.realize_memF] at this
    simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
      Function.update_of_ne] at this
    exact this hw
  exact this ▸ b.2

/-- `S` is closed under unordered pairs. -/
theorem pairSet_mem {x y : ZFSet.{0}} (hx : x ∈ S) (hy : y ∈ S) : ({x, y} : ZFSet.{0}) ∈ S := by
  have hV : ∃ a : ZFSet.{0},
      (Named.allF (L := Lset.sum L') "w"
        ((Named.memF "w" "z").iff ((Named.eqF "w" "x") ⊔ (Named.eqF "w" "y")))).Realize
      (Function.update (Subtype.val ∘ fun a : String ↦ if a = "x" then (⟨x, hx⟩ : S) else ⟨y, hy⟩)
        "z" a) := by
    refine ⟨{x, y}, ?_⟩
    rw [Named.realize_allF]
    intro a
    simp only [Formula.realize_iff, Formula.realize_sup, Named.realize_memF, Named.realize_eqF,
      Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne,
      Function.comp_apply, ↓reduceIte]
    simp
  obtain ⟨b, hb⟩ := exists_mem_of_realize S _ "z" _ hV
  have : b.1 = {x, y} := ZFSet.ext fun w ↦ by
    rw [Named.realize_allF] at hb
    have := hb w
    simp only [Formula.realize_iff, Formula.realize_sup, Named.realize_memF, Named.realize_eqF,
      Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne,
      Function.comp_apply, ↓reduceIte] at this
    simpa using this
  exact this ▸ b.2

theorem singleton_mem {x : ZFSet.{0}} (hx : x ∈ S) : ({x} : ZFSet.{0}) ∈ S := by
  simpa using pairSet_mem S hx hx

/-- `S` is closed under Kuratowski pairs. -/
theorem pair_mem {x y : ZFSet.{0}} (hx : x ∈ S) (hy : y ∈ S) : ZFSet.pair x y ∈ S :=
  pairSet_mem S (singleton_mem S hx) (pairSet_mem S hx hy)

end Sub

/-! ### The Mostowski collapse -/

section Collapse

variable (S : (Lset.sum L').ElementarySubstructure ZFSet.{0}) [Small.{0} S]

omit [Small.{0} S] in
/-- `∈` is well-founded on `S`. -/
theorem mem_wf_on : WellFounded (fun x y : S ↦ x.1 ∈ y.1) :=
  InvImage.wf Subtype.val ZFSet.mem_wf

/-- The **Mostowski collapse** `collapse x = {collapse y : y ∈ S, y ∈ x}`, by `∈`-recursion. -/
noncomputable def collapse : S → ZFSet.{0} :=
  (mem_wf_on S).fix fun x ih ↦
    ZFSet.range fun y : {y : S // y.1 ∈ x.1} ↦ ih y.1 y.2

theorem collapse_eq (x : S) :
    collapse S x = ZFSet.range fun y : {y : S // y.1 ∈ x.1} ↦ collapse S y.1 :=
  WellFounded.fix_eq (mem_wf_on S) _ x

theorem mem_collapse_iff (x : S) (w : ZFSet.{0}) :
    w ∈ collapse S x ↔ ∃ y : S, y.1 ∈ x.1 ∧ collapse S y = w := by
  rw [collapse_eq, ZFSet.mem_range]
  exact ⟨fun ⟨⟨y, hy⟩, h⟩ ↦ ⟨y, hy, h⟩, fun ⟨y, hy, h⟩ ↦ ⟨⟨y, hy⟩, h⟩⟩

/-- The collapse is injective (`S` is extensional). -/
theorem collapse_injective : Function.Injective (collapse S) := by
  intro x
  induction x using (mem_wf_on S).induction with
  | h x ih =>
    intro y hxy
    apply Subtype.ext
    refine hull_ext S x.2 y.2 fun z hzS ↦ ⟨fun hzx ↦ ?_, fun hzy ↦ ?_⟩
    · have hmem : collapse S ⟨z, hzS⟩ ∈ collapse S y :=
        hxy ▸ (mem_collapse_iff S x _).mpr ⟨⟨z, hzS⟩, hzx, rfl⟩
      obtain ⟨w, hwy, hw⟩ := (mem_collapse_iff S y _).mp hmem
      have hzw : z = w.1 := congrArg Subtype.val (ih ⟨z, hzS⟩ hzx hw.symm)
      exact hzw ▸ hwy
    · have hmem : collapse S ⟨z, hzS⟩ ∈ collapse S x :=
        hxy.symm ▸ (mem_collapse_iff S y _).mpr ⟨⟨z, hzS⟩, hzy, rfl⟩
      obtain ⟨w, hwx, hw⟩ := (mem_collapse_iff S x _).mp hmem
      have hwz : w.1 = z := congrArg Subtype.val (ih w hwx hw)
      exact hwz ▸ hwx

/-- The collapse preserves and reflects `∈`. -/
theorem collapse_mem_collapse_iff (x y : S) : collapse S x ∈ collapse S y ↔ x.1 ∈ y.1 := by
  rw [mem_collapse_iff]
  constructor
  · rintro ⟨z, hzy, hzx⟩
    exact collapse_injective S hzx ▸ hzy
  · intro hxy
    exact ⟨x, hxy, rfl⟩

/-- The collapsed set `M = {collapse x : x ∈ S}`. -/
noncomputable def collapseSet : ZFSet.{0} := ZFSet.range (collapse S)

theorem mem_collapseSet {w : ZFSet.{0}} : w ∈ collapseSet S ↔ ∃ x : S, collapse S x = w :=
  ZFSet.mem_range

theorem collapse_mem_collapseSet (x : S) : collapse S x ∈ collapseSet S :=
  ZFSet.mem_range_self x

/-- The collapsed set is transitive. -/
theorem isTransitive_collapseSet : (collapseSet S).IsTransitive := by
  intro u hu v hv
  obtain ⟨x, rfl⟩ := ZFSet.mem_range.mp hu
  obtain ⟨y, _, rfl⟩ := (mem_collapse_iff S x v).mp hv
  exact ZFSet.mem_range_self y

theorem collapse_empty : collapse S ⟨∅, empty_mem S⟩ = ∅ :=
  ZFSet.eq_empty _ |>.2 fun w hw ↦ by
    obtain ⟨y, hy, _⟩ := (mem_collapse_iff S _ w).1 hw
    exact ZFSet.notMem_empty _ hy

/-- The collapse of an unordered pair is the pair of the collapses. -/
theorem collapse_pairSet (x y : S) :
    collapse S ⟨{x.1, y.1}, pairSet_mem S x.2 y.2⟩ = {collapse S x, collapse S y} := by
  ext w
  rw [mem_collapse_iff, ZFSet.mem_insert_iff, ZFSet.mem_singleton]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rcases ZFSet.mem_pair.1 hz with h | h
    · exact Or.inl (congrArg _ (Subtype.ext h))
    · exact Or.inr (congrArg _ (Subtype.ext h))
  · rintro (rfl | rfl)
    · exact ⟨x, by simp, rfl⟩
    · exact ⟨y, by simp, rfl⟩

/-- The collapse of a singleton is the singleton of the collapse. -/
theorem collapse_singleton (x : S) :
    collapse S ⟨{x.1}, singleton_mem S x.2⟩ = {collapse S x} := by
  have e : ({x.1, x.1} : ZFSet.{0}) = {x.1} := by ext; simp
  have h := collapse_pairSet S x x
  rw [show (⟨{x.1, x.1}, pairSet_mem S x.2 x.2⟩ : S) = ⟨{x.1}, singleton_mem S x.2⟩ from
    Subtype.ext e] at h
  rw [h]
  ext; simp

/-- The collapse of a Kuratowski pair is the pair of the collapses. -/
theorem collapse_pair (x y : S) :
    collapse S ⟨ZFSet.pair x.1 y.1, pair_mem S x.2 y.2⟩ =
      ZFSet.pair (collapse S x) (collapse S y) := by
  have h := collapse_pairSet S ⟨{x.1}, singleton_mem S x.2⟩ ⟨{x.1, y.1}, pairSet_mem S x.2 y.2⟩
  rw [collapse_singleton, collapse_pairSet S x y] at h
  exact h

/-! ### The collapsed model with the transported structure -/

/-- The type of elements of the collapsed set `collapseSet S` (the transitive model `M`). -/
abbrev Model : Type 1 := {w : ZFSet.{0} // w ∈ collapseSet S}

/-- The collapse as a bijection `S ≃ Model S`. -/
noncomputable def collapseEquiv : S ≃ Model S :=
  Equiv.ofBijective (fun x ↦ ⟨collapse S x, collapse_mem_collapseSet S x⟩)
    ⟨fun x y h ↦ collapse_injective S (congrArg Subtype.val h), fun ⟨w, hw⟩ ↦ by
      obtain ⟨x, rfl⟩ := (mem_collapseSet S).1 hw
      exact ⟨x, rfl⟩⟩

@[simp]
theorem collapseEquiv_apply_val (x : S) : (collapseEquiv S x).1 = collapse S x := rfl

instance [Countable S] : Countable (Model S) :=
  (collapseEquiv S).symm.injective.countable

/-- `∈` on the collapsed model is **Lean's own membership** (an instance on `Model S` only). -/
instance lsetStructure_model : Lset.Structure (Model S) := Lset.structureOf fun a b ↦ a.1 ∈ b.1

instance setStructure_model_lset : SetStructure Lset (Model S) (fun a b ↦ a.1 ∈ b.1) :=
  Lset.setStructureOf _

variable [L'.IsRelational]

/-- The symbols of `L'` on the collapsed model, **transported** along the collapse: `R` holds of
`w⃗` iff `R` holds in V of the preimages of `w⃗` in `S` (design §10 item 3). -/
noncomputable instance l'Structure_model : L'.Structure (Model S) where
  funMap f _ := isEmptyElim f
  RelMap R w := Structure.RelMap R fun i ↦ ((collapseEquiv S).symm (w i)).1

theorem relMap_model {n : ℕ} (R : L'.Relations n) (w : Fin n → Model S) :
    Structure.RelMap R w ↔ Structure.RelMap R fun i ↦ ((collapseEquiv S).symm (w i)).1 :=
  Iff.rfl

/-- **Transported symbols at collapsed arguments**: `R^M(collapse x⃗) ↔ R(x⃗)` in V. -/
@[simp]
theorem relMap_model_collapse {n : ℕ} (R : L'.Relations n) (x : Fin n → S) :
    Structure.RelMap R (fun i ↦ collapseEquiv S (x i)) ↔ Structure.RelMap R fun i ↦ (x i).1 := by
  simp [relMap_model]

/-- The collapsed model's `∈` is Lean's `∈` also as an `Lset.sum L'`-structure. -/
example : SetStructure (Lset.sum L') (Model S) (fun a b ↦ a.1 ∈ b.1) := inferInstance

/-- The collapse is an **isomorphism of `Lset.sum L'`-structures** `S ≃[Lset.sum L'] Model S`. -/
noncomputable def collapseIso : S ≃[Lset.sum L'] Model S where
  toEquiv := collapseEquiv S
  map_fun' f := isEmptyElim f
  map_rel' R x := by
    rcases R with R | R
    · cases R
      change collapse S (x 0) ∈ collapse S (x 1) ↔ (x 0).1 ∈ (x 1).1
      exact collapse_mem_collapse_iff S _ _
    · exact relMap_model_collapse S R x

@[simp]
theorem collapseIso_apply (x : S) : collapseIso S x = collapseEquiv S x := rfl

/-- **Transfer theorem.** For every `Lset.sum L'`-formula `φ` and assignments into `S`: `φ` holds
in the collapsed model `Model S` of the collapsed elements iff it holds in V (`ZFSet.{0}`) of
the original elements. -/
theorem realize_collapse_iff {α : Type*} {n : ℕ} (φ : (Lset.sum L').BoundedFormula α n)
    (v : α → S) (xs : Fin n → S) :
    φ.Realize (collapseEquiv S ∘ v) (collapseEquiv S ∘ xs) ↔
      φ.Realize (Subtype.val ∘ v) (Subtype.val ∘ xs) := by
  rw [← ElementarySubstructure.coe_subtype, ElementaryEmbedding.map_boundedFormula]
  exact StrongHomClass.realize_boundedFormula (collapseIso S) φ

/-- Transfer for formulas with free variables only. -/
theorem realize_formula_collapse_iff {α : Type*} (φ : (Lset.sum L').Formula α) (v : α → S) :
    φ.Realize (collapseEquiv S ∘ v) ↔ φ.Realize (Subtype.val ∘ v) := by
  rw [← ElementarySubstructure.coe_subtype, ElementaryEmbedding.map_formula]
  exact StrongHomClass.realize_formula (collapseIso S) φ

/-- Transfer for sentences: `Model S` and V satisfy the same `Lset.sum L'`-sentences. -/
theorem model_realize_sentence_iff (φ : (Lset.sum L').Sentence) :
    Model S ⊨ φ ↔ ZFSet.{0} ⊨ φ :=
  (StrongHomClass.realize_sentence (collapseIso S) φ).symm.trans (S.realize_sentence φ)

/-- **The collapsed model satisfies ZFC** in the expanded language `Lset.sum L'` (all schemas
over `Lset.sum L'`-formulas), with `∈` read as Lean's membership. -/
theorem model_ZFC : Model S ⊨ ZFC (Lset.sum L') :=
  have := sub_model_ZFC S
  StrongHomClass.theory_model (collapseIso S)

end Collapse

end Hull

end OnbCohen.Forcing
