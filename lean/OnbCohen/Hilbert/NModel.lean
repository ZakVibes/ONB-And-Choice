import OnbCohen.Hilbert.NDef

/-!
# Set constructions inside Cohen's `N` (Stage 4, Push 28b, part 2)

With the definability calculus of `NDef.lean`, the axioms of `N ⊨ ZF` proved in Pushes 16–17
(`NOf_separation`, `NOf_collection`, `NOf_union`, `NOf_powerSet`) become closure properties of the
set `N = modelNOf S G` for `N`-definable operations:

* `sep_mem_N`: `{z ∈ x : R(z, w)} ∈ N` for `N`-definable `R` (Separation);
* `repl_mem_N`: `{y : ∃ x ∈ A, R(y, x, w)} ∈ N` when every `x ∈ A` has some `y ∈ N` with
  `R(y, x, w)` (Collection + Separation);
* `sUnion_mem_N`, `prod_mem_N`, `powSub_mem_N` (the subsets of `A` that lie in `N`),
  `pair_mem_N'`, `finRange_mem_N` (finite sets of elements of `N`).
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

section Closure

variable {p : ℕ} {ps : Fin p → {x // x ∈ modelNOf S G}}

/-- The free variables `w` (numbered backwards) as an assignment into `N`. -/
def revAsg {m : ℕ} (w : Fin m → ZFSet.{0}) (hw : ∀ i, w i ∈ modelNOf S G) :
    Fin m → {x // x ∈ modelNOf S G} :=
  fun j ↦ ⟨w (Fin.rev j), hw _⟩

theorem revAsg_rev {m : ℕ} (w : Fin m → ZFSet.{0}) (hw : ∀ i, w i ∈ modelNOf S G) :
    (fun i ↦ (revAsg w hw (Fin.rev i)).1) = w := by
  funext i; simp [revAsg]

variable (hG : IsGenericM S G)
include hG

/-- **Separation in `N`** for `N`-definable relations. -/
theorem sep_mem_N {m : ℕ} {R : (Fin (m + 1) → ZFSet.{0}) → Prop} (hR : NDef ps (m + 1) R)
    (w : Fin m → ZFSet.{0}) (hw : ∀ i, w i ∈ modelNOf S G) {x : ZFSet.{0}}
    (hx : x ∈ modelNOf S G) :
    x.sep (fun z ↦ R (Matrix.vecCons z w)) ∈ modelNOf S G := by
  obtain ⟨φ, hφ⟩ := hR
  obtain ⟨y, hy⟩ := (realize_separation (p + m) φ).1 (NOf_separation hG (p + m) φ)
    (Fin.append ps (revAsg w hw)) ⟨x, hx⟩
  have key : ∀ z : NOf S G, z.1 ∈ y.1 ↔ z.1 ∈ x ∧ R (Matrix.vecCons z.1 w) := by
    intro z
    have := hy z
    rw [← Fin.append_snoc] at this
    have h2 := hφ (Fin.snoc (α := fun _ ↦ {x // x ∈ modelNOf S G}) (revAsg w hw) z)
    rw [NDef.snoc_rev, revAsg_rev] at h2
    exact this.trans (and_congr Iff.rfl h2)
  have heq : x.sep (fun z ↦ R (Matrix.vecCons z w)) = y.1 := by
    ext z
    rw [ZFSet.mem_sep]
    constructor
    · rintro ⟨hz, hR⟩
      exact (key ⟨z, isTransitive_modelNOf.mem_trans hz hx⟩).2 ⟨hz, hR⟩
    · intro hz
      exact (key ⟨z, isTransitive_modelNOf.mem_trans hz y.2⟩).1 hz
  rw [heq]
  exact y.2

/-- **Collection in `N`** for `N`-definable relations. -/
theorem coll_N {m : ℕ} {R : (Fin (m + 2) → ZFSet.{0}) → Prop} (hR : NDef ps (m + 2) R)
    (w : Fin m → ZFSet.{0}) (hw : ∀ i, w i ∈ modelNOf S G) {A : ZFSet.{0}}
    (hA : A ∈ modelNOf S G)
    (htot : ∀ x ∈ A, ∃ y ∈ modelNOf S G, R (Matrix.vecCons y (Matrix.vecCons x w))) :
    ∃ B ∈ modelNOf S G, ∀ x ∈ A, ∃ y ∈ B, R (Matrix.vecCons y (Matrix.vecCons x w)) := by
  obtain ⟨φ, hφ⟩ := hR
  have key : ∀ x y : NOf S G,
      φ.Realize default (Fin.snoc (Fin.snoc (Fin.append ps (revAsg w hw)) x) y) ↔
        R (Matrix.vecCons y.1 (Matrix.vecCons x.1 w)) := by
    intro x y
    rw [← Fin.append_snoc, ← Fin.append_snoc]
    refine (hφ _).trans ?_
    rw [NDef.snoc_rev, NDef.snoc_rev, revAsg_rev]
  obtain ⟨B, hB⟩ := (realize_collection (p + m) φ).1 (NOf_collection hG (p + m) φ)
    (Fin.append ps (revAsg w hw)) ⟨A, hA⟩ fun x hx ↦ by
      obtain ⟨y, hy, hR⟩ := htot x.1 hx
      exact ⟨⟨y, hy⟩, (key x ⟨y, hy⟩).2 hR⟩
  refine ⟨B.1, B.2, fun x hx ↦ ?_⟩
  obtain ⟨y, hyB, hy⟩ := hB ⟨x, isTransitive_modelNOf.mem_trans hx hA⟩ hx
  exact ⟨y.1, hyB, (key _ y).1 hy⟩

omit hG in
/-- The relation `∃ x ∈ v₁, R(v₀, x, v₂, …)` used to cut the image out of a collecting set. -/
theorem NDef.exImage {m : ℕ} {R : (Fin (m + 2) → ZFSet.{0}) → Prop} (hR : NDef ps (m + 2) R) :
    NDef ps (m + 2) fun v ↦ ∃ x ∈ modelNOf S G, x ∈ v 1 ∧
      R (Matrix.vecCons (v 0) (Matrix.vecCons x fun j ↦ v j.succ.succ)) := by
  have h1 := (NDef.mem ps (k := m + 3) (.inr 0) (.inr 2)).and
    (hR.subst (Fin.cons (.inr 1) (Fin.cons (.inr 0) fun j ↦ .inr j.succ.succ.succ)))
  refine h1.exN.of_iff fun v _ ↦ ?_
  refine exists_congr fun x ↦ and_congr Iff.rfl (and_congr (by simp) (iff_of_eq ?_))
  congr 1
  funext j
  refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun j ↦ ?_) j) j <;> simp

/-- **Replacement in `N`**: for `R(·, x, w)` functional on `A`, the set of all `y ∈ N` with
`R(y, x, w)` for some `x ∈ A`. -/
theorem repl_mem_N {m : ℕ} {R : (Fin (m + 2) → ZFSet.{0}) → Prop} (hR : NDef ps (m + 2) R)
    (w : Fin m → ZFSet.{0}) (hw : ∀ i, w i ∈ modelNOf S G) {A : ZFSet.{0}}
    (hA : A ∈ modelNOf S G)
    (htot : ∀ x ∈ A, ∃ y ∈ modelNOf S G, R (Matrix.vecCons y (Matrix.vecCons x w)))
    (huniq : ∀ x ∈ A, ∀ y ∈ modelNOf S G, ∀ y' ∈ modelNOf S G,
      R (Matrix.vecCons y (Matrix.vecCons x w)) → R (Matrix.vecCons y' (Matrix.vecCons x w)) →
        y = y') :
    ∃ C ∈ modelNOf S G, ∀ y, y ∈ C ↔
      y ∈ modelNOf S G ∧ ∃ x ∈ A, R (Matrix.vecCons y (Matrix.vecCons x w)) := by
  obtain ⟨B, hB, hBA⟩ := coll_N hG hR w hw hA htot
  have hs := sep_mem_N hG (NDef.exImage hR) (Matrix.vecCons A w)
    (fun i ↦ Fin.cases hA (fun j ↦ hw j) i) hB
  refine ⟨_, hs, fun y ↦ ?_⟩
  rw [ZFSet.mem_sep]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_succ]
  constructor
  · rintro ⟨hyB, x, -, hxA, hR⟩
    exact ⟨isTransitive_modelNOf.mem_trans hyB hB, x, hxA, hR⟩
  · rintro ⟨hy, x, hxA, hR⟩
    obtain ⟨y', hy'B, hR'⟩ := hBA x hxA
    have hy'N := isTransitive_modelNOf.mem_trans hy'B hB
    rw [huniq x hxA y hy y' hy'N hR hR']
    exact ⟨hy'B, x, isTransitive_modelNOf.mem_trans hxA hA, hxA, hR'⟩

/-- `∅ ∈ N`. -/
theorem empty_mem_N : (∅ : ZFSet.{0}) ∈ modelNOf S G := by
  have h := val_coll_mem_modelNOf (G := G)
    (τ := ⟨cohenData.chk ∅, chk_mem_hull S (Hull.empty_mem S)⟩) (cohenData.isName_check ∅)
    (cohenData.hs_check ∅)
  rwa [val_coll_chkOf hG ⟨∅, Hull.empty_mem S⟩,
    show (coll S ⟨∅, Hull.empty_mem S⟩).1 = ∅ from Hull.collapse_empty S] at h

/-- Pairs of elements of `N` are in `N`. -/
theorem pair_mem_N' {a b : ZFSet.{0}} (ha : a ∈ modelNOf S G) (hb : b ∈ modelNOf S G) :
    ZFSet.pair a b ∈ modelNOf S G :=
  (insertClosed_modelNOf hG).pair_mem (empty_mem_N hG) ha hb

/-- The empty parameter list. -/
abbrev ps0 : Fin 0 → {x // x ∈ modelNOf S G} := Fin.elim0

/-- **Union in `N`.** -/
theorem sUnion_mem_N {x : ZFSet.{0}} (hx : x ∈ modelNOf S G) : ⋃₀ x ∈ modelNOf S G := by
  obtain ⟨U, hU⟩ := (realize_union (M := NOf S G)).1 (NOf_union hG) ⟨x, hx⟩
  have hR : NDef (ps0 (S := S) (G := G)) 2 fun v ↦ ∃ Y ∈ modelNOf S G, Y ∈ v 1 ∧ v 0 ∈ Y :=
    ((NDef.mem ps0 (k := 3) (.inr 0) (.inr 2)).and (NDef.mem ps0 (.inr 1) (.inr 0))).exN.of_iff
      fun v _ ↦ by simp
  have hs := sep_mem_N hG hR ![x] (fun i ↦ by fin_cases i; exact hx) U.2
  convert hs using 1
  ext z
  simp only [ZFSet.mem_sUnion, ZFSet.mem_sep, Matrix.cons_val_one, Matrix.cons_val_zero]
  constructor
  · rintro ⟨Y, hY, hzY⟩
    have hYN := isTransitive_modelNOf.mem_trans hY hx
    exact ⟨hU ⟨Y, hYN⟩ ⟨z, isTransitive_modelNOf.mem_trans hzY hYN⟩ ⟨hzY, hY⟩, Y, hYN, hY, hzY⟩
  · rintro ⟨-, Y, -, hY, hzY⟩
    exact ⟨Y, hY, hzY⟩

/-- **Products in `N`.** -/
theorem prod_mem_N {X Y : ZFSet.{0}} (hX : X ∈ modelNOf S G) (hY : Y ∈ modelNOf S G) :
    ZFSet.prod X Y ∈ modelNOf S G := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  -- the slices `Z_x = {(x, y) : y ∈ Y}`
  have hR1 : NDef (ps0 (S := S) (G := G)) 3 fun v ↦ v 0 = ZFSet.pair (v 2) (v 1) := by
    simpa using NDef.isPair ps0 hN (.inr 0) (.inr 2) (.inr 1)
  have hZ : ∀ x ∈ X, ∃ Z ∈ modelNOf S G, ∀ z, z ∈ Z ↔
      z ∈ modelNOf S G ∧ ∃ y ∈ Y, z = ZFSet.pair x y := by
    intro x hx
    have hxN := hN.mem_trans hx hX
    obtain ⟨Z, hZ, hZe⟩ := repl_mem_N hG hR1 ![x] (fun i ↦ by fin_cases i; exact hxN) hY
      (fun y hy ↦ ⟨_, pair_mem_N' hG hxN (hN.mem_trans hy hY), by simp⟩)
      (fun y _ z _ z' _ h1 h2 ↦ by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons] at h1 h2
        rw [h1, h2])
    exact ⟨Z, hZ, fun z ↦ by simpa using hZe z⟩
  have hR2 : NDef (ps0 (S := S) (G := G)) 3 fun v ↦ ∀ z ∈ modelNOf S G,
      z ∈ v 0 ↔ ∃ y ∈ modelNOf S G, y ∈ v 2 ∧ z = ZFSet.pair (v 1) y := by
    refine ((NDef.mem ps0 (k := 4) (.inr 0) (.inr 1)).iff
      ((NDef.mem ps0 (k := 5) (.inr 0) (.inr 4)).and
        (NDef.isPair ps0 hN (.inr 1) (.inr 3) (.inr 0))).exN).allN.of_iff fun v _ ↦ ?_
    simp
  obtain ⟨C, hC, hCe⟩ := repl_mem_N hG hR2 ![Y] (fun i ↦ by fin_cases i; exact hY) hX
    (fun x hx ↦ by
      obtain ⟨Z, hZN, hZe⟩ := hZ x hx
      refine ⟨Z, hZN, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      intro z hz
      rw [hZe]
      constructor
      · rintro ⟨-, y, hy, rfl⟩; exact ⟨y, hN.mem_trans hy hY, hy, rfl⟩
      · rintro ⟨y, -, hy, rfl⟩; exact ⟨hz, y, hy, rfl⟩)
    (fun x _ Z hZ Z' hZ' h1 h2 ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at h1 h2
      ext z
      constructor
      · intro hz; exact (h2 z (hN.mem_trans hz hZ)).2 ((h1 z (hN.mem_trans hz hZ)).1 hz)
      · intro hz; exact (h1 z (hN.mem_trans hz hZ')).2 ((h2 z (hN.mem_trans hz hZ')).1 hz))
  convert sUnion_mem_N hG hC using 1
  ext z
  rw [ZFSet.mem_prod, ZFSet.mem_sUnion]
  simp only [hCe, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  constructor
  · rintro ⟨x, hx, y, hy, rfl⟩
    obtain ⟨Z, hZN, hZe⟩ := hZ x hx
    have hzN := pair_mem_N' hG (hN.mem_trans hx hX) (hN.mem_trans hy hY)
    refine ⟨Z, ⟨hZN, x, hx, fun z hz ↦ ?_⟩, (hZe _).2 ⟨hzN, y, hy, rfl⟩⟩
    rw [hZe]
    constructor
    · rintro ⟨-, y, hy, rfl⟩; exact ⟨y, hN.mem_trans hy hY, hy, rfl⟩
    · rintro ⟨y, -, hy, rfl⟩; exact ⟨hz, y, hy, rfl⟩
  · rintro ⟨Z, ⟨hZN, x, hx, hR⟩, hzZ⟩
    obtain ⟨y, -, hy, rfl⟩ := (hR z (hN.mem_trans hzZ hZN)).1 hzZ
    exact ⟨x, hx, y, hy, rfl⟩

/-- **The subsets of `A` that lie in `N` form a set of `N`** (Power set + Separation). -/
theorem powSub_mem_N {A : ZFSet.{0}} (hA : A ∈ modelNOf S G) :
    ∃ PA ∈ modelNOf S G, ∀ e, e ∈ PA ↔ e ∈ modelNOf S G ∧ e ⊆ A := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  obtain ⟨P, hP⟩ := (realize_powerSet (M := NOf S G)).1 (NOf_powerSet hG) ⟨A, hA⟩
  have hR : NDef (ps0 (S := S) (G := G)) 2 fun v ↦ ∀ z ∈ modelNOf S G, z ∈ v 0 → z ∈ v 1 :=
    ((NDef.mem ps0 (k := 3) (.inr 0) (.inr 1)).imp (NDef.mem ps0 (.inr 0) (.inr 2))).allN.of_iff
      fun v _ ↦ by simp
  refine ⟨_, sep_mem_N hG hR ![A] (fun i ↦ by fin_cases i; exact hA) P.2, fun e ↦ ?_⟩
  rw [ZFSet.mem_sep]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨he, hsub⟩
    have heN := hN.mem_trans he P.2
    exact ⟨heN, fun z hz ↦ hsub z (hN.mem_trans hz heN) hz⟩
  · rintro ⟨heN, hsub⟩
    exact ⟨hP ⟨e, heN⟩ fun w hw ↦ hsub hw, fun z _ hz ↦ hsub hz⟩

end Closure

end OnbCohen.Hilbert
