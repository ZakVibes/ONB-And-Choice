import OnbCohen.Hilbert.M3.DefByAtoms

/-!
# Finite sets and finite graphs in `N` (M3, Push 32, part 3)

Design `m3-design.md` §2 (and audit O16 E2, E4). For a transitive `N` containing `∅` and closed
under `insert` (`InsertClosed N`, `FmlParams.lean`), every hereditarily finite set is in `N`, and
finite lists of elements of `N` are elements of `N` as function graphs on a natural number. These
are the internal finite lists of the sentence `ONBσ` (§5–6) and the recursion graphs of §3a.

## Main definitions
* `finGraph k a`: the graph `{(natZ i, a i) | i < k}` of `a : Fin k → ZFSet`.

## Main results
* `empty_mem_of_omega_mem`: `ω ∈ N`, `N` transitive ⇒ `∅ ∈ N`.
* `isHF_mem_of_insertClosed`, and `natZ_mem_of_insertClosed`, `intZ_mem_of_insertClosed`,
  `ratZ_mem_of_insertClosed`.
* `mem_finGraph`, `finGraph_mem` (in `N`, and `IsFunOn (natZ k)`), `exists_finGraph_eq` (every
  function on `natZ k` in `N` is the graph of some `Fin k → N`).
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen

variable {N : ZFSet.{0}}

/-- If `N` is transitive and `ω ∈ N`, then `∅ ∈ N`. -/
theorem empty_mem_of_omega_mem (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) :
    (∅ : ZFSet.{0}) ∈ N :=
  hN.mem_trans ZFSet.omega_zero hω

/-! ### Hereditarily finite sets -/

section HF

variable (hI : InsertClosed N) (h0 : (∅ : ZFSet.{0}) ∈ N)
include hI h0

/-- **Every hereditarily finite set is in `N`** (for `∅ ∈ N` and `N` closed under `insert`). -/
theorem isHF_mem_of_insertClosed {x : ZFSet.{0}} (hx : IsHF x) : x ∈ N := by
  induction hx with
  | empty => exact h0
  | insert _ _ ihx ihy => exact hI _ ihx _ ihy

theorem natZ_mem_of_insertClosed (n : ℕ) : natZ n ∈ N :=
  isHF_mem_of_insertClosed hI h0 (isHF_natZ n)

theorem intZ_mem_of_insertClosed (z : ℤ) : intZ z ∈ N :=
  isHF_mem_of_insertClosed hI h0 (isHF_intZ z)

theorem ratZ_mem_of_insertClosed (q : ℚ) : ratZ q ∈ N :=
  isHF_mem_of_insertClosed hI h0 (isHF_ratZ q)

end HF

/-! ### Finite graphs -/

/-- The elements of `natZ n` are the `natZ j`, `j < n`. -/
theorem mem_natZ_iff' {n : ℕ} {x : ZFSet.{0}} : x ∈ natZ n ↔ ∃ j < n, x = natZ j := by
  induction n with
  | zero => simp [natZ]
  | succ n ih =>
    rw [natZ, ZFSet.mem_insert_iff, ih]
    constructor
    · rintro (rfl | ⟨j, hj, rfl⟩)
      exacts [⟨n, by omega, rfl⟩, ⟨j, by omega, rfl⟩]
    · rintro ⟨j, hj, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact Or.inr ⟨j, hj, rfl⟩
      · exact Or.inl rfl

/-- The graph `{(natZ i, a i) | i < k}` of a finite list `a : Fin k → ZFSet`. -/
def finGraph : (k : ℕ) → (Fin k → ZFSet.{0}) → ZFSet.{0}
  | 0, _ => ∅
  | k + 1, a => insert (ZFSet.pair (natZ k) (a (Fin.last k))) (finGraph k fun i ↦ a i.castSucc)

theorem mem_finGraph {k : ℕ} (a : Fin k → ZFSet.{0}) {z : ZFSet.{0}} :
    z ∈ finGraph k a ↔ ∃ i : Fin k, z = ZFSet.pair (natZ i) (a i) := by
  induction k with
  | zero => simp [finGraph]
  | succ k ih =>
    rw [finGraph, ZFSet.mem_insert_iff, ih]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      exacts [⟨Fin.last k, rfl⟩, ⟨i.castSucc, rfl⟩]
    · rintro ⟨i, rfl⟩
      refine Fin.lastCases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) i

theorem pair_mem_finGraph_iff {k : ℕ} (a : Fin k → ZFSet.{0}) (i : Fin k) (y : ZFSet.{0}) :
    ZFSet.pair (natZ i) y ∈ finGraph k a ↔ y = a i := by
  rw [mem_finGraph]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 hj
    rw [show i = j from Fin.ext (natZ_injective h1), h2]
  · rintro rfl
    exact ⟨i, rfl⟩

/-- A finite graph is a function on `natZ k`. -/
theorem isFunOn_finGraph {k : ℕ} (a : Fin k → ZFSet.{0}) : IsFunOn (natZ k) (finGraph k a) := by
  refine ⟨fun z hz ↦ ?_, fun n hn ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := (mem_finGraph a).1 hz
    exact ⟨natZ i, mem_natZ_iff'.2 ⟨i, i.2, rfl⟩, a i, rfl⟩
  · obtain ⟨j, hj, rfl⟩ := mem_natZ_iff'.1 hn
    exact ⟨a ⟨j, hj⟩, (pair_mem_finGraph_iff a ⟨j, hj⟩ _).2 rfl,
      fun y hy ↦ (pair_mem_finGraph_iff a ⟨j, hj⟩ y).1 hy⟩

/-- **Finite graphs are in `N`**: for `a : Fin k → ZFSet` with values in `N`, the graph
`{(natZ i, a i) | i < k}` is in `N` and is a function on `natZ k`. -/
theorem finGraph_mem (hI : InsertClosed N) (h0 : (∅ : ZFSet.{0}) ∈ N) {k : ℕ}
    (a : Fin k → ZFSet.{0}) (ha : ∀ i, a i ∈ N) :
    finGraph k a ∈ N ∧ IsFunOn (natZ k) (finGraph k a) := by
  refine ⟨?_, isFunOn_finGraph a⟩
  induction k with
  | zero => exact h0
  | succ k ih =>
    exact hI _ (hI.pair_mem h0 (natZ_mem_of_insertClosed hI h0 k) (ha _)) _
      (ih _ fun i ↦ ha _)

/-- **Conversely**, a function on `natZ k` that lies in `N` is the graph of a list `Fin k → N`. -/
theorem exists_finGraph_eq (hN : N.IsTransitive) {k : ℕ} {f : ZFSet.{0}} (hf : f ∈ N)
    (hfun : IsFunOn (natZ k) f) :
    ∃ a : Fin k → {x // x ∈ N}, f = finGraph k fun i ↦ (a i).1 := by
  have hmem : ∀ i : Fin k, ZFSet.pair (natZ i) (funApp f (natZ i)) ∈ f := fun i ↦
    pair_funApp_mem hfun (mem_natZ_iff'.2 ⟨i, i.2, rfl⟩)
  refine ⟨fun i ↦ ⟨funApp f (natZ i), (pair_mem_N hN hf (hmem i)).2⟩, ?_⟩
  ext z
  rw [mem_finGraph]
  constructor
  · intro hz
    obtain ⟨n, hn, y, rfl⟩ := hfun.1 z hz
    obtain ⟨j, hj, rfl⟩ := mem_natZ_iff'.1 hn
    exact ⟨⟨j, hj⟩, by simp only [funApp_eq_of_mem hfun hn hz]⟩
  · rintro ⟨i, rfl⟩
    exact hmem i

end OnbCohen.Hilbert
