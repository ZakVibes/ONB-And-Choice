import OnbCohen.HS.OrderFam
import OnbCohen.HS.LevelWO

/-!
# L13: explicit formulas for `IsIncTup`, `LevMem`, `LevLt` (Push H3d2, item A)

`DefBy N φ R` quantifies over `N` only, while `IsIncTup`, `LevMem`, `LevLt` quantify over all
sets. For arguments in a transitive `N` the two agree: every witness is a component of a pair
inside a parameter.

## Main definitions and results
* `tripInBF`, `defBy_tripInBF`: `(((v a, v t), v u), v y) ∈ v E`.
* `pairPairEqBF`, `defBy_pairPairEqBF`: `v z = ((v a, v b), v c)`.
* `isIncTupBF`, `defBy_isIncTupBF` (variables `(lt, c, t)`).
* `levMemBF`, `defBy_levMemBF` (variables `(Hv, Ev, lt, α, c, y)`).
* `levLtBF`, `defBy_levLtBF` (variables `(Ev, lt, wb, α, c, y, y')`).
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen OnbCohen.Hilbert

/-- The body of `IsIncTup` for a fixed length `k`. -/
def IncBody (lt c t k : ZFSet.{0}) : Prop :=
  (∀ z ∈ t, ∃ i ∈ k, ∃ g ∈ c, z = ZFSet.pair i g) ∧
  (∀ i ∈ k, ∃ g, ZFSet.pair i g ∈ t) ∧
  (∀ g ∈ c, ∃ i ∈ k, ZFSet.pair i g ∈ t) ∧
  (∀ i g g', ZFSet.pair i g ∈ t → ZFSet.pair i g' ∈ t → g = g') ∧
  (∀ i j g h, ZFSet.pair i g ∈ t → ZFSet.pair j h ∈ t → i ∈ j → ZFSet.pair g h ∈ lt)

theorem isIncTup_iff_incBody {lt c t : ZFSet.{0}} :
    IsIncTup lt c t ↔ ∃ k ∈ ZFSet.omega, IncBody lt c t k := Iff.rfl

/-- The components of a triple-nested pair in a transitive set. -/
theorem trip_mem_N {N a t u y : ZFSet.{0}} (hN : N.IsTransitive)
    (h : ZFSet.pair (ZFSet.pair (ZFSet.pair a t) u) y ∈ N) :
    ZFSet.pair a t ∈ N ∧ a ∈ N ∧ t ∈ N ∧ u ∈ N ∧ y ∈ N := by
  have h1 := mem_of_pair_mem_N hN h
  have h2 := mem_of_pair_mem_N hN h1.1
  have h3 := mem_of_pair_mem_N hN h2.1
  exact ⟨h2.1, h3.1, h3.2, h2.2, h1.2⟩

section Formula

variable {N : ZFSet.{0}} {n : ℕ}

/-- `(((v a, v t), v u), v y) ∈ v E`. -/
def tripInBF (a t u y E : Fin n) : Lset.BoundedFormula Empty n :=
  ∃' (isPairA 0 a.succ t.succ ⊓
    reindex pairPairInBF (Fin.rev ∘ ![0, u.succ, y.succ, E.succ]))

theorem defBy_tripInBF (hN : N.IsTransitive) (a t u y E : Fin n) :
    DefBy N (tripInBF a t u y E) fun v ↦
      ZFSet.pair (ZFSet.pair (ZFSet.pair (v a) (v t)) (v u)) (v y) ∈ v E := by
  refine (((DefBy.isPair hN 0 a.succ t.succ).and
    (DefBy.pairPairIn hN 0 u.succ y.succ E.succ)).ex).of_iff fun v hv ↦ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
  constructor
  · rintro ⟨q, -, rfl, h⟩
    exact h
  · intro h
    exact ⟨_, (trip_mem_N hN (hN.mem_trans h (hv E))).1, rfl, h⟩

/-- `v z = ((v a, v b), v c)`. -/
def pairPairEqBF (z a b c : Fin n) : Lset.BoundedFormula Empty n :=
  ∃' (isPairA 0 a.succ b.succ ⊓ isPairA z.succ 0 c.succ)

theorem defBy_pairPairEqBF (hN : N.IsTransitive) (z a b c : Fin n) :
    DefBy N (pairPairEqBF z a b c) fun v ↦
      v z = ZFSet.pair (ZFSet.pair (v a) (v b)) (v c) := by
  refine (((DefBy.isPair hN 0 a.succ b.succ).and
    (DefBy.isPair hN z.succ 0 c.succ)).ex).of_iff fun v hv ↦ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
  constructor
  · rintro ⟨q, -, rfl, h⟩
    exact h
  · intro h
    exact ⟨_, (mem_of_pair_mem_N hN (h ▸ hv z)).1, rfl, h⟩

end Formula

/-- The formula of `IncBody`, variables `(k, lt, c, t)`. -/
def incBodyBF : Lset.BoundedFormula Empty 4 :=
  allMemBF 3 (exMemBF 1 (exMemBF 4 (isPairA 2 1 0))) ⊓
  (allMemBF 0 (∃' (pairInA 1 0 5)) ⊓
  (allMemBF 2 (exMemBF 1 (pairInA 0 1 5)) ⊓
  (∀' ∀' ∀' ((pairInA 2 1 6).imp ((pairInA 2 0 6).imp (eqA 1 0))) ⊓
  ∀' ∀' ∀' ∀' ((pairInA 3 1 7).imp ((pairInA 2 0 7).imp ((memA 3 2).imp (pairInA 1 0 5)))))))

/-- The formula of `IsIncTup`, variables `(lt, c, t)`. -/
def isIncTupBF : Lset.BoundedFormula Empty 3 :=
  ∃' (reindex isOmegaBF (Fin.rev ∘ ![0]) ⊓
    exMemBF 0 (reindex incBodyBF (Fin.rev ∘ ![0, 2, 3, 4] ∘ Fin.rev)))

/-- The formula of `LevMem`, variables `(Hv, Ev, lt, α, c, y)`. -/
def levMemBF : Lset.BoundedFormula Empty 6 :=
  memA 5 0 ⊓ ∃' ∃' (reindex isIncTupBF (Fin.rev ∘ ![4, 6, 1] ∘ Fin.rev) ⊓ tripInBF 5 1 0 7 3)

/-- The formula of `LevLt`, variables `(Ev, lt, wb, α, c, y, y')`. -/
def levLtBF : Lset.BoundedFormula Empty 7 :=
  ∃' ∃' ∃' (reindex isIncTupBF (Fin.rev ∘ ![4, 7, 2] ∘ Fin.rev) ⊓ (tripInBF 6 2 1 8 3 ⊓
    (tripInBF 6 2 0 9 3 ⊓ (pairInA 1 0 5 ⊓
    (∀' ((pairInA 0 2 6).imp (∼(tripInBF 7 3 0 9 4))) ⊓
    ∀' ((pairInA 0 1 6).imp (∼(tripInBF 7 3 0 10 4))))))))

section Proofs

variable {N : ZFSet.{0}} (hN : N.IsTransitive)
include hN

theorem defBy_incBodyBF :
    DefBy N incBodyBF fun v ↦ IncBody (v 1) (v 2) (v 3) (v 0) := by
  have h1 := defBy_allMem hN (3 : Fin 4) (defBy_exMem hN (1 : Fin 5)
    (defBy_exMem hN (4 : Fin 6) (DefBy.isPair hN 2 1 0)))
  have h2 := defBy_allMem hN (0 : Fin 4) (DefBy.pairIn hN (1 : Fin 6) 0 5).ex
  have h3 := defBy_allMem hN (2 : Fin 4) (defBy_exMem hN (1 : Fin 5)
    (DefBy.pairIn hN (0 : Fin 6) 1 5))
  have h4 := ((DefBy.pairIn hN (2 : Fin 7) 1 6).imp
    ((DefBy.pairIn hN 2 0 6).imp (DefBy.eq 1 0))).all.all.all
  have h5 := ((DefBy.pairIn hN (3 : Fin 8) 1 7).imp ((DefBy.pairIn hN 2 0 7).imp
    ((DefBy.mem 3 2).imp (DefBy.pairIn hN 1 0 5)))).all.all.all.all
  refine (h1.and (h2.and (h3.and (h4.and h5)))).of_iff fun v hv ↦ ?_
  have ht : ∀ {a b : ZFSet.{0}}, ZFSet.pair a b ∈ v 3 → a ∈ N ∧ b ∈ N := fun h ↦
    mem_of_pair_mem_N hN (hN.mem_trans h (hv 3))
  refine and_congr Iff.rfl (and_congr ?_ (and_congr Iff.rfl (and_congr ?_ ?_)))
  · exact ⟨fun H i hi ↦ let ⟨g, _, hg⟩ := H i hi; ⟨g, hg⟩,
      fun H i hi ↦ let ⟨g, hg⟩ := H i hi; ⟨g, (ht hg).2, hg⟩⟩
  · exact ⟨fun H i g g' h1 h2 ↦ H i (ht h1).1 g (ht h1).2 g' (ht h2).2 h1 h2,
      fun H i _ g _ g' _ ↦ H i g g'⟩
  · exact ⟨fun H i j g h h1 h2 ↦ H i (ht h1).1 j (ht h2).1 g (ht h1).2 h (ht h2).2 h1 h2,
      fun H i _ j _ g _ h _ ↦ H i j g h⟩

theorem defBy_isIncTupBF (hω : ZFSet.omega ∈ N) :
    DefBy N isIncTupBF fun v ↦ IsIncTup (v 0) (v 1) (v 2) := by
  have h := ((DefBy.isOmega hN hω (0 : Fin 4)).and (defBy_exMem hN (0 : Fin 4)
    ((defBy_incBodyBF hN).subst ![0, 2, 3, 4]))).ex
  refine h.of_iff fun v _ ↦ ?_
  constructor
  · rintro ⟨w, -, rfl, k, hk, hb⟩
    exact ⟨k, hk, hb⟩
  · rintro ⟨k, hk, hb⟩
    exact ⟨_, hω, rfl, k, hk, hb⟩

theorem defBy_levMemBF (hω : ZFSet.omega ∈ N) :
    DefBy N levMemBF fun v ↦ LevMem (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  have h := (DefBy.mem (N := N) (5 : Fin 6) 0).and
    ((((defBy_isIncTupBF hN hω).subst (k := 8) ![4, 6, 1]).and
      (defBy_tripInBF hN (5 : Fin 8) 1 0 7 3)).ex.ex)
  refine h.of_iff fun v hv ↦ and_congr Iff.rfl ?_
  constructor
  · rintro ⟨t, -, u, -, ht, he⟩
    exact ⟨t, u, ht, he⟩
  · rintro ⟨t, u, ht, he⟩
    have hm := trip_mem_N hN (hN.mem_trans he (hv 1))
    exact ⟨t, hm.2.2.1, u, hm.2.2.2.1, ht, he⟩

theorem defBy_levLtBF (hω : ZFSet.omega ∈ N) :
    DefBy N levLtBF fun v ↦ LevLt (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) := by
  have h := (((defBy_isIncTupBF hN hω).subst (k := 10) ![4, 7, 2]).and
    ((defBy_tripInBF hN (6 : Fin 10) 2 1 8 3).and
    ((defBy_tripInBF hN (6 : Fin 10) 2 0 9 3).and
    ((DefBy.pairIn hN (1 : Fin 10) 0 5).and
    ((((DefBy.pairIn hN (0 : Fin 11) 2 6).imp
      (defBy_tripInBF hN (7 : Fin 11) 3 0 9 4).not).all).and
    (((DefBy.pairIn hN (0 : Fin 11) 1 6).imp
      (defBy_tripInBF hN (7 : Fin 11) 3 0 10 4).not).all)))))).ex.ex.ex
  refine h.of_iff fun v hv ↦ ?_
  have hw : ∀ {a b : ZFSet.{0}}, ZFSet.pair a b ∈ v 2 → a ∈ N ∧ b ∈ N := fun h ↦
    mem_of_pair_mem_N hN (hN.mem_trans h (hv 2))
  constructor
  · rintro ⟨t, -, u, -, u', -, ht, he, he', hwb, hm, hm'⟩
    exact ⟨t, u, u', ht, he, he', hwb, fun x hx ↦ hm x (hw hx).1 hx,
      fun x hx ↦ hm' x (hw hx).1 hx⟩
  · rintro ⟨t, u, u', ht, he, he', hwb, hm, hm'⟩
    have hmN := trip_mem_N hN (hN.mem_trans he (hv 0))
    exact ⟨t, hmN.2.2.1, u, (hw hwb).1, u', (hw hwb).2, ht, he, he', hwb,
      fun x _ hx ↦ hm x hx, fun x _ hx ↦ hm' x hx⟩

end Proofs

end OnbCohen.HS
