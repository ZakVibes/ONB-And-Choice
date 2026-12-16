import OnbCohen.Forcing.ForcingLang

/-!
# A generic filter over the collapsed countable model

This file is Push 14b, part 1, of the Stage 3 design (`stage3-design.md`, §2 items 5–6, §9 item 1,
§10). Fix symmetric forcing data `D` and a countable elementary `Lset.sum (Lfrc D)`-substructure
`S` of V = `ZFSet.{0}` (e.g. `D.hull s hs`). The ground model is the Mostowski collapse
`M = Hull.collapseSet S`, with elements `Hull.Model S`.

## Closure of `S` (definability in V, then Tarski–Vaught)

`Hull.mem_of_pair_mem` (the components of a pair in `S` are in `S`), `Hull.succ_mem`
(`x ∪ {x}`), and for the forcing symbols `one_mem_hull` (`D.one ∈ S`), `P_mem_hull` (`D.P ∈ S`),
`chk_mem_hull` (`x̌ ∈ S` for `x ∈ S`) and `mem_of_chk_mem_hull`. Each is proved by writing the
defining property as a named `Lset.sum (Lfrc D)`-formula (`pairF`, `succF`, `oneF`, `PF`,
`chkF`), computing its meaning in V (`realize_*`), and applying `Hull.exists_mem_of_realize`.

## Conditions of `M` and the generic filter

**Only the transported symbols are used** (design §10 item 3): a condition of `M` is a
`w : Hull.Model S` with `PM S w`, the order is `leM S`, the top is `oneC S`, the collapse of
`D.one` (`oneM_iff`). On collapsed elements these mean the V-relations of the preimages
(`PM_collapse`, …), so the preorder laws transfer directly (`leM_refl`, `leM_trans`).

`DenseM S x` and `DenseBelowM S x p` quantify over `Hull.Model S`, with Lean's membership of the
collapsed sets. There are countably many candidate sets `x` (`Hull.Model S` is countable), so the
Rasiowa–Sikorski lemma (`Order.idealOfCofinals`) gives an ideal `genericIdeal S` in the order dual
of `(PM, leM)` meeting, for every pair `(x, p)`, the cofinal set

  `{q | (q ∈ x ∧ q ≤ p) ∨ q ⊥ p ∨ x is not dense below p}`.

Its underlying set `genericG S : Set (Hull.Model S)` is generic in the "dense below p" form of
audit O8 (design §10 item 4) **by construction** (`IsGenericM`): if `p ∈ G` and `x` is dense below
`p`, then `G` meets `x` below `p`. No separation in `M` is needed for that. `Gz S` is the
`ZFSet` of the elements of `G`.
-/

open FirstOrder FirstOrder.Language

namespace OnbCohen.Forcing

namespace Hull

open Named

variable {L' : FirstOrder.Language.{0, 0}} [L'.Structure ZFSet.{0}]

/-! ### Named formulas for pairs and successors, and their meaning in V -/

/-- `y = (a, b)` (Kuratowski pair), free variables `"a"`, `"b"`, `"y"`. -/
def pairF : (Lset.sum L').Formula String :=
  allF "u" ((memF "u" "y").iff
    (allF "w" ((memF "w" "u").iff (eqF "w" "a")) ⊔
      allF "w" ((memF "w" "u").iff (eqF "w" "a" ⊔ eqF "w" "b"))))

/-- `y = x ∪ {x}`, free variables `"x"`, `"y"`. -/
def succF : (Lset.sum L').Formula String :=
  allF "w" ((memF "w" "y").iff (memF "w" "x" ⊔ eqF "w" "x"))

theorem realize_pairF (v : String → ZFSet.{0}) :
    (pairF (L' := L')).Realize v ↔ v "y" = ZFSet.pair (v "a") (v "b") := by
  simp only [pairF, realize_allF, Formula.realize_iff, Formula.realize_sup, realize_memF,
    realize_eqF, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
    Function.update_of_ne]
  have h1 : ∀ u A : ZFSet.{0}, (∀ w, w ∈ u ↔ w = A) ↔ u = {A} := fun u A ↦ by
    simp [ZFSet.ext_iff]
  have h2 : ∀ u A B : ZFSet.{0}, (∀ w, w ∈ u ↔ w = A ∨ w = B) ↔ u = {A, B} := fun u A B ↦ by
    simp [ZFSet.ext_iff]
  simp only [h1, h2]
  rw [ZFSet.pair, ZFSet.ext_iff]

theorem realize_succF (v : String → ZFSet.{0}) :
    (succF (L' := L')).Realize v ↔ v "y" = insert (v "x") (v "x") := by
  simp only [succF, realize_allF, Formula.realize_iff, Formula.realize_sup, realize_memF,
    realize_eqF, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
    Function.update_of_ne]
  rw [ZFSet.ext_iff]
  simp [or_comm]

/-! ### Closure properties of elementary substructures -/

variable (S : (Lset.sum L').ElementarySubstructure ZFSet.{0})

/-- The components of a pair in `S` are in `S` (they are definable from the pair). -/
theorem mem_of_pair_mem {a b : ZFSet.{0}} (h : ZFSet.pair a b ∈ S) : a ∈ S ∧ b ∈ S := by
  -- first `a`: a witness of `∃ b, y = (a, b)`
  obtain ⟨a', ha'⟩ := exists_mem_of_realize S (exF "b" (pairF (L' := L'))) "a"
    (fun _ ↦ ⟨_, h⟩) ⟨a, by
      rw [realize_exF]
      exact ⟨b, by rw [realize_pairF]; simp⟩⟩
  rw [realize_exF] at ha'
  obtain ⟨b', hb'⟩ := ha'
  rw [realize_pairF] at hb'
  simp only [ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne,
    Function.comp_apply, Function.update_self] at hb'
  have ha : a ∈ S := (ZFSet.pair_inj.1 hb').1 ▸ a'.2
  -- then `b`: a witness of `y = (a, b)` with `a` as parameter
  obtain ⟨b'', hb''⟩ := exists_mem_of_realize S (pairF (L' := L')) "b"
    (fun s ↦ if s = "a" then ⟨a, ha⟩ else ⟨_, h⟩) ⟨b, by rw [realize_pairF]; simp⟩
  rw [realize_pairF] at hb''
  simp only [ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne,
    Function.comp_apply, Function.update_self, ↓reduceIte] at hb''
  exact ⟨ha, (ZFSet.pair_inj.1 hb'').2 ▸ b''.2⟩

/-- `S` is closed under the successor `x ↦ x ∪ {x}`. -/
theorem succ_mem {x : ZFSet.{0}} (hx : x ∈ S) : insert x x ∈ S := by
  obtain ⟨c, hc⟩ := exists_mem_of_realize S (succF (L' := L')) "y" (fun _ ↦ ⟨x, hx⟩)
    ⟨insert x x, by rw [realize_succF]; simp⟩
  rw [realize_succF] at hc
  simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
    Function.update_of_ne, Function.comp_apply] at hc
  exact hc ▸ c.2

end Hull

namespace SymForcingData

open Named

variable {𝒢 : Type} [Group 𝒢] {D : SymForcingData 𝒢}

/-! ### Named formulas with the forcing symbols -/

variable (D) in
/-- `y = 1`, free variable `"y"`. -/
def oneF : (Lset.sum (Lfrc D)).Formula String :=
  Relations.formula₁ (Sum.inr D.rOne) (Term.var "y")

variable (D) in
/-- `y = P` (as the set of all `w` with `P w`), free variable `"y"`. -/
def PF : (Lset.sum (Lfrc D)).Formula String :=
  allF "w" ((memF "w" "y").iff (Relations.formula₁ (Sum.inr D.rP) (Term.var "w")))

variable (D) in
/-- `y = x̌`, free variables `"x"`, `"y"`. -/
def chkF : (Lset.sum (Lfrc D)).Formula String :=
  Relations.formula₂ (Sum.inr D.rChk) (Term.var "x") (Term.var "y")

theorem realize_oneF (v : String → ZFSet.{0}) : (oneF D).Realize v ↔ v "y" = D.one := by
  simp [oneF, Formula.Realize, Relations.formula₁, Relations.formula,
    Relations.boundedFormula, BoundedFormula.Realize]

theorem realize_PF (v : String → ZFSet.{0}) : (PF D).Realize v ↔ v "y" = D.P := by
  simp only [PF, realize_allF, Formula.realize_iff, realize_memF]
  rw [ZFSet.ext_iff]
  refine forall_congr' fun a ↦ iff_congr (by simp) ?_
  exact Iff.rfl

theorem realize_chkF (v : String → ZFSet.{0}) : (chkF D).Realize v ↔ v "y" = D.chk (v "x") := by
  simp [chkF, Formula.Realize, Relations.formula₂, Relations.formula,
    Relations.boundedFormula, BoundedFormula.Realize]

/-- Check names are injective (`x̌` has value `x` at `{1}`). -/
theorem chk_injective : Function.Injective D.chk := fun x y h ↦ by
  have hone : D.one ∈ ({D.one} : ZFSet.{0}) := ZFSet.mem_singleton.2 rfl
  rw [← D.val_chk hone x, h, D.val_chk hone y]

/-! ### Closure of the hull under the forcing symbols -/

section Closure

variable (S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0})

/-- `D.one ∈ S` (it is definable by the symbol `one`). -/
theorem one_mem_hull : D.one ∈ S := by
  obtain ⟨c⟩ : Nonempty S := inferInstance
  obtain ⟨b, hb⟩ := Hull.exists_mem_of_realize S (oneF D) "y" (fun _ ↦ c)
    ⟨D.one, by rw [realize_oneF]; simp⟩
  rw [realize_oneF] at hb
  simp only [Function.update_self] at hb
  exact hb ▸ b.2

/-- `D.P ∈ S` (it is definable from the symbol `P`). -/
theorem P_mem_hull : D.P ∈ S := by
  obtain ⟨c⟩ : Nonempty S := inferInstance
  obtain ⟨b, hb⟩ := Hull.exists_mem_of_realize S (PF D) "y" (fun _ ↦ c)
    ⟨D.P, by rw [realize_PF]; simp⟩
  rw [realize_PF] at hb
  simp only [Function.update_self] at hb
  exact hb ▸ b.2

/-- `x̌ ∈ S` for `x ∈ S` (definable by the symbol `chk`). -/
theorem chk_mem_hull {x : ZFSet.{0}} (hx : x ∈ S) : D.chk x ∈ S := by
  obtain ⟨b, hb⟩ := Hull.exists_mem_of_realize S (chkF D) "y" (fun _ ↦ ⟨x, hx⟩)
    ⟨D.chk x, by rw [realize_chkF]; simp⟩
  rw [realize_chkF] at hb
  simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
    Function.update_of_ne, Function.comp_apply] at hb
  exact hb ▸ b.2

/-- If `x̌ ∈ S` then `x ∈ S` (`x` is the unique `x'` with `x̌' = x̌`). -/
theorem mem_of_chk_mem_hull {x : ZFSet.{0}} (hx : D.chk x ∈ S) : x ∈ S := by
  obtain ⟨b, hb⟩ := Hull.exists_mem_of_realize S (chkF D) "x" (fun _ ↦ ⟨D.chk x, hx⟩)
    ⟨x, by rw [realize_chkF]; simp⟩
  rw [realize_chkF] at hb
  simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
    Function.update_of_ne, Function.comp_apply] at hb
  exact chk_injective hb ▸ b.2

end Closure

/-! ### Conditions of the collapsed model -/

section Conditions

variable (S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0}) [Countable S]

/-- Every element of the collapsed model is a collapsed element of `S`. -/
theorem exists_coll (w : Hull.Model S) : ∃ x : S, coll S x = w :=
  (Hull.collapseEquiv S).surjective w

/-- The top condition of `M`: the collapse of `D.one`. -/
noncomputable def oneC : Hull.Model S := coll S ⟨D.one, one_mem_hull S⟩

theorem PM_oneC : PM S (oneC S) := (PM_collapse S _).2 D.one_mem

/-- The transported `one` holds exactly at `oneC`. -/
theorem oneM_iff (w : Hull.Model S) : oneM S w ↔ w = oneC S := by
  obtain ⟨x, rfl⟩ := exists_coll S w
  rw [oneM_collapse, oneC, (Hull.collapseEquiv S).injective.eq_iff, Subtype.ext_iff]

theorem leM_refl {w : Hull.Model S} (hw : PM S w) : leM S w w := by
  obtain ⟨x, rfl⟩ := exists_coll S w
  exact (leM_collapse S x x).2 (D.le_refl _ ((PM_collapse S x).1 hw))

theorem leM_trans {u v w : Hull.Model S} (hu : PM S u) (hv : PM S v) (hw : PM S w)
    (huv : leM S u v) (hvw : leM S v w) : leM S u w := by
  obtain ⟨x, rfl⟩ := exists_coll S u
  obtain ⟨y, rfl⟩ := exists_coll S v
  obtain ⟨z, rfl⟩ := exists_coll S w
  rw [PM_collapse] at hu hv hw
  rw [leM_collapse] at huv hvw ⊢
  exact D.le_trans _ hu _ hv _ hw huv hvw

theorem leM_oneC {w : Hull.Model S} (hw : PM S w) : leM S w (oneC S) := by
  obtain ⟨x, rfl⟩ := exists_coll S w
  exact (leM_collapse S _ _).2 (D.le_one _ ((PM_collapse S x).1 hw))

/-- Two conditions of `M` are compatible in `M`. -/
def CompatM (p q : Hull.Model S) : Prop := ∃ r, PM S r ∧ leM S r p ∧ leM S r q

/-- `x` is dense in `M` (in `M`'s sense: quantifiers over `Hull.Model S`, Lean's `∈`). -/
def DenseM (x : Hull.Model S) : Prop :=
  ∀ p, PM S p → ∃ q, PM S q ∧ leM S q p ∧ q.1 ∈ x.1

/-- `x` is dense below `p` in `M`. -/
def DenseBelowM (x p : Hull.Model S) : Prop :=
  ∀ r, PM S r → leM S r p → ∃ q, PM S q ∧ leM S q r ∧ q.1 ∈ x.1

/-- There are only countably many `M`-dense sets. -/
theorem countable_denseM : {x : Hull.Model S | DenseM S x}.Countable := Set.to_countable _

theorem DenseM.denseBelowM {x : Hull.Model S} (hx : DenseM S x) (p : Hull.Model S) :
    DenseBelowM S x p := fun r hr _ ↦ hx r hr

/-! ### The generic filter -/

/-- The conditions of `M`, ordered by the **order dual** of `leM` (so that Mathlib's ideals are
the filters of forcing). -/
structure CondM : Type 1 where
  /-- The condition, an element of `M`. -/
  val : Hull.Model S
  /-- It satisfies the transported `P`. -/
  pm : PM S val

instance : Preorder (CondM S) where
  le a b := leM S b.1 a.1
  le_refl a := leM_refl S a.pm
  le_trans a b c hab hbc := leM_trans S c.pm b.pm a.pm hbc hab

theorem condM_le_iff (a b : CondM S) : a ≤ b ↔ leM S b.1 a.1 := Iff.rfl

/-- The cofinal set for the pair `(x, p)`: conditions in `x` below `p`, conditions incompatible
with `p`, or everything if `x` is not dense below `p` or `p` is not a condition. -/
def genCofinal (xp : Hull.Model S × Hull.Model S) : Order.Cofinal (CondM S) where
  carrier := {q | (q.1.1 ∈ xp.1.1 ∧ leM S q.1 xp.2) ∨ ¬ CompatM S q.1 xp.2 ∨
    ¬ (PM S xp.2 ∧ DenseBelowM S xp.1 xp.2)}
  isCofinal r := by
    by_cases hd : PM S xp.2 ∧ DenseBelowM S xp.1 xp.2
    · by_cases hc : CompatM S r.1 xp.2
      · obtain ⟨s, hs, hsr, hsp⟩ := hc
        obtain ⟨q, hq, hqs, hqx⟩ := hd.2 s hs hsp
        exact ⟨⟨q, hq⟩, Or.inl ⟨hqx, leM_trans S hq hs hd.1 hqs hsp⟩,
          leM_trans S hq hs r.pm hqs hsr⟩
      · exact ⟨r, Or.inr (Or.inl hc), le_rfl⟩
    · exact ⟨r, Or.inr (Or.inr hd), le_rfl⟩

/-- A fixed enumeration of the pairs `(x, p)` of elements of `M`. -/
@[instance_reducible]
noncomputable def encMM : Encodable (Hull.Model S × Hull.Model S) := Encodable.ofCountable _

/-- The generic ideal (a filter for `leM`) given by the Rasiowa–Sikorski lemma, starting at the
top condition. -/
noncomputable def genericIdeal : Order.Ideal (CondM S) :=
  @Order.idealOfCofinals _ _ ⟨oneC S, PM_oneC S⟩ _ (encMM S) (genCofinal S)

/-- **The generic filter** `G ⊆ M` (as a set of elements of the collapsed model). -/
def genericG : Set (Hull.Model S) := {w | ∃ h : PM S w, (⟨w, h⟩ : CondM S) ∈ genericIdeal S}

/-- `G` as a `ZFSet` (the set of the underlying sets of its elements). -/
noncomputable def Gz : ZFSet.{0} := ZFSet.range fun g : genericG S ↦ g.1.1

theorem mem_Gz {p : ZFSet.{0}} : p ∈ Gz S ↔ ∃ g ∈ genericG S, g.1 = p := by
  rw [Gz, ZFSet.mem_range]
  exact ⟨fun ⟨g, h⟩ ↦ ⟨g.1, g.2, h⟩, fun ⟨g, hg, h⟩ ↦ ⟨⟨g, hg⟩, h⟩⟩

/-- Genericity of `G ⊆ M` over `M`, stated with the transported symbols only. -/
structure IsGenericM (G : Set (Hull.Model S)) : Prop where
  /-- `G` consists of conditions. -/
  subset_PM : ∀ p ∈ G, PM S p
  /-- `G` is upward closed. -/
  up_closed : ∀ p ∈ G, ∀ q, PM S q → leM S p q → q ∈ G
  /-- Any two elements of `G` have a common extension in `G`. -/
  directed : ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, leM S r p ∧ leM S r q
  /-- The top condition is in `G`. -/
  one_mem : oneC S ∈ G
  /-- **Dense below `p` form** (design §10 item 4): if `p ∈ G` and `x` is dense below `p` in
  `M`, then `G` meets `x` below `p`. -/
  meets_denseBelow : ∀ p ∈ G, ∀ x, DenseBelowM S x p → ∃ q ∈ G, q.1 ∈ x.1 ∧ leM S q p
  /-- `G` meets every dense set of `M`. -/
  meets_dense : ∀ x, DenseM S x → ∃ q ∈ G, q.1 ∈ x.1

/-- **The filter `genericG S` is generic over `M`.** -/
theorem isGenericM_genericG : IsGenericM S (genericG S) := by
  let _ := encMM S
  have meets : ∀ p ∈ genericG S, ∀ x, DenseBelowM S x p →
      ∃ q ∈ genericG S, q.1 ∈ x.1 ∧ leM S q p := by
    rintro p ⟨hp, hpG⟩ x hx
    obtain ⟨q, hqD, hqG⟩ := Order.cofinal_meets_idealOfCofinals
      (⟨oneC S, PM_oneC S⟩ : CondM S) (genCofinal S) (x, p)
    obtain ⟨r, hrG, hqr, hpr⟩ := (genericIdeal S).directed q hqG ⟨p, hp⟩ hpG
    rcases hqD with h | h | h
    · exact ⟨q.1, ⟨q.pm, hqG⟩, h⟩
    · exact (h ⟨r.1, r.pm, hqr, hpr⟩).elim
    · exact (h ⟨hp, hx⟩).elim
  refine ⟨fun p hp ↦ hp.1, ?_, ?_, ?_, meets, ?_⟩
  · rintro p ⟨hp, hpG⟩ q hq hpq
    exact ⟨hq, (genericIdeal S).lower (show (⟨q, hq⟩ : CondM S) ≤ ⟨p, hp⟩ from hpq) hpG⟩
  · rintro p ⟨hp, hpG⟩ q ⟨hq, hqG⟩
    obtain ⟨r, hrG, hpr, hqr⟩ := (genericIdeal S).directed _ hpG _ hqG
    exact ⟨r.1, ⟨r.pm, hrG⟩, hpr, hqr⟩
  · exact ⟨PM_oneC S, Order.mem_idealOfCofinals _ _⟩
  · intro x hx
    obtain ⟨q, hqG, hqx, -⟩ := meets (oneC S) ⟨PM_oneC S, Order.mem_idealOfCofinals _ _⟩ x
      (hx.denseBelowM S _)
    exact ⟨q, hqG, hqx⟩

theorem oneC_mem_Gz : (oneC S).1 ∈ Gz S :=
  (mem_Gz S).2 ⟨_, (isGenericM_genericG S).one_mem, rfl⟩

end Conditions

end SymForcingData

end OnbCohen.Forcing
