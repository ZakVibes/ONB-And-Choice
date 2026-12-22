import OnbCohen.Forcing.ModelN

/-!
# Hereditarily finite sets in an elementary hull (Push 19, part 2)

Design `stage3-design.md` §12 item 1 (audit O10): every hereditarily finite set lies in an
elementary substructure `S ≼ V` (S contains `∅` and is closed under `insert`), and the Mostowski
collapse fixes it. Also: the collapse fixes any `x ∈ S` all of whose elements are in `S` and fixed.

## Main results
* `IsHF`: the inductive predicate (`∅`, and `insert x y` of HF sets); `isHF_of_finite` (a finite
  set of HF sets), `isHF_natZ`, `isHF_pair`.
* `Hull.insert_mem`, `Hull.mem_of_isHF`: `S` is closed under `insert`; HF sets are in `S`.
* `Hull.collapse_insert`, `Hull.collapse_isHF`: the collapse commutes with `insert` and fixes
  HF sets.
* `Hull.collapse_eq_self`: if all elements of `x ∈ S` are in `S` and fixed, then `x` is fixed.
-/

open FirstOrder FirstOrder.Language

namespace OnbCohen.Forcing

/-! ### Hereditarily finite sets -/

/-- Hereditarily finite sets: generated from `∅` by `insert`. -/
inductive IsHF : ZFSet.{0} → Prop
  | empty : IsHF ∅
  | insert {x y : ZFSet.{0}} : IsHF x → IsHF y → IsHF (insert x y)

theorem isHF_singleton {x : ZFSet.{0}} (hx : IsHF x) : IsHF {x} := by
  rw [← LawfulSingleton.insert_empty_eq]
  exact IsHF.insert hx IsHF.empty

theorem isHF_pairSet {x y : ZFSet.{0}} (hx : IsHF x) (hy : IsHF y) : IsHF {x, y} :=
  IsHF.insert hx (isHF_singleton hy)

theorem isHF_pair {x y : ZFSet.{0}} (hx : IsHF x) (hy : IsHF y) : IsHF (ZFSet.pair x y) :=
  isHF_pairSet (isHF_singleton hx) (isHF_pairSet hx hy)

theorem isHF_natZ (n : ℕ) : IsHF (natZ n) := by
  induction n with
  | zero => exact IsHF.empty
  | succ n ih => exact IsHF.insert ih ih

/-- A set with finitely many elements, all HF, is HF. -/
theorem isHF_of_finite {x : ZFSet.{0}} (hfin : x.toSet.Finite) (h : ∀ z ∈ x, IsHF z) : IsHF x := by
  suffices key : ∀ t : Finset ZFSet.{0}, (∀ z ∈ t, IsHF z) →
      ∀ x : ZFSet.{0}, (∀ z, z ∈ x ↔ z ∈ t) → IsHF x by
    exact key hfin.toFinset (fun z hz ↦ h z ((Set.Finite.mem_toFinset _).1 hz)) x
      (fun z ↦ by rw [Set.Finite.mem_toFinset]; rfl)
  classical
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _ x hx
    have : x = ∅ := ZFSet.eq_empty x |>.2 fun z hz ↦ by simpa using (hx z).1 hz
    exact this ▸ IsHF.empty
  | insert a t _ ih =>
    intro ht x hx
    have hy := ih (fun z hz ↦ ht z (Finset.mem_insert_of_mem hz)) (x.sep (· ∈ t)) fun z ↦ by
      rw [ZFSet.mem_sep, hx]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_insert_of_mem h, h⟩⟩
    have : x = insert a (x.sep (· ∈ t)) := by
      ext z
      rw [ZFSet.mem_insert_iff, ZFSet.mem_sep, hx, Finset.mem_insert]
      tauto
    exact this ▸ IsHF.insert (ht a (Finset.mem_insert_self a t)) hy

namespace Hull

variable {L' : FirstOrder.Language.{0, 0}} [L'.Structure ZFSet.{0}]
  (S : (Lset.sum L').ElementarySubstructure ZFSet.{0})

/-- `S` is closed under `insert`. -/
theorem insert_mem {x y : ZFSet.{0}} (hx : x ∈ S) (hy : y ∈ S) : insert x y ∈ S := by
  have hV : ∃ a : ZFSet.{0},
      (Named.allF (L := Lset.sum L') "w"
        ((Named.memF "w" "z").iff ((Named.eqF "w" "x") ⊔ (Named.memF "w" "y")))).Realize
      (Function.update (Subtype.val ∘ fun a : String ↦ if a = "x" then (⟨x, hx⟩ : S) else ⟨y, hy⟩)
        "z" a) := by
    refine ⟨insert x y, ?_⟩
    rw [Named.realize_allF]
    intro a
    simp only [Formula.realize_iff, Formula.realize_sup, Named.realize_memF, Named.realize_eqF,
      Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne,
      Function.comp_apply, ↓reduceIte]
    simp
  obtain ⟨b, hb⟩ := exists_mem_of_realize S _ "z" _ hV
  have : b.1 = insert x y := ZFSet.ext fun w ↦ by
    rw [Named.realize_allF] at hb
    have := hb w
    simp only [Formula.realize_iff, Formula.realize_sup, Named.realize_memF, Named.realize_eqF,
      Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne,
      Function.comp_apply, ↓reduceIte] at this
    rw [ZFSet.mem_insert_iff]
    exact this
  exact this ▸ b.2

/-- **Hereditarily finite sets lie in `S`.** -/
theorem mem_of_isHF {x : ZFSet.{0}} (hx : IsHF x) : x ∈ S := by
  induction hx with
  | empty => exact empty_mem S
  | insert _ _ ihx ihy => exact insert_mem S ihx ihy

variable [Small.{0} S]

/-- The collapse commutes with `insert`. -/
theorem collapse_insert (x y : S) (h : insert x.1 y.1 ∈ S) :
    collapse S ⟨insert x.1 y.1, h⟩ = insert (collapse S x) (collapse S y) := by
  ext w
  rw [mem_collapse_iff, ZFSet.mem_insert_iff, mem_collapse_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    rcases ZFSet.mem_insert_iff.1 hu with hu | hu
    · exact Or.inl (congrArg _ (Subtype.ext hu))
    · exact Or.inr ⟨u, hu, rfl⟩
  · rintro (rfl | ⟨u, hu, rfl⟩)
    · exact ⟨x, ZFSet.mem_insert _ _, rfl⟩
    · exact ⟨u, ZFSet.mem_insert_of_mem _ hu, rfl⟩

/-- **The collapse fixes every hereditarily finite set.** -/
theorem collapse_isHF {x : ZFSet.{0}} (hx : IsHF x) :
    collapse S ⟨x, mem_of_isHF S hx⟩ = x := by
  induction hx with
  | empty => exact collapse_empty S
  | @insert x y hx hy ihx ihy =>
    rw [collapse_insert S ⟨x, mem_of_isHF S hx⟩ ⟨y, mem_of_isHF S hy⟩, ihx, ihy]

/-- If every element of `x ∈ S` is in `S` and fixed by the collapse, then so is `x`. -/
theorem collapse_eq_self (x : S) (h : ∀ y ∈ x.1, ∃ hy : y ∈ S, collapse S ⟨y, hy⟩ = y) :
    collapse S x = x.1 := by
  ext w
  rw [mem_collapse_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hy', he⟩ := h y.1 hy
    rw [show y = ⟨y.1, hy'⟩ from rfl, he]
    exact hy
  · intro hw
    obtain ⟨hw', he⟩ := h w hw
    exact ⟨⟨w, hw'⟩, hw, he⟩

end Hull

end OnbCohen.Forcing
