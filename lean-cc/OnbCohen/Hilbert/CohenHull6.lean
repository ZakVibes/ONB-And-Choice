import OnbCohen.Hilbert.CpxNonvacuous

/-!
# `CohenHull6`: rational-arithmetic parameter sets in Cohen's `N` (Stage 4, Push 30b, part 1)

Push 30 proved `CpxLimClosed N`, `CN N ∈ N`, and `{cpxCut 1} ∈ N` for Cohen's `N`, leaving
`CpxClosed N` (closure of `N`'s complex cuts under `+`, `*`, `conj`) and `cpxIPS N ∈ N` open
because `cohenHull5` does not seed rational arithmetic.

Here we extend `CohenHull5` with three parameter sets of hereditarily finite (`IsHF`) pairs of
rational codes (`ratZ`):

* `ratAddPar = {((ratZ a, ratZ b), ratZ q) : q < a + b}`
* `ratNegPar = {(ratZ b, ratZ q) : q < -b}`
* `ratMulPar = {((ratZ a, ratZ b), ratZ q) : q < a * b}`

Every element of each set is hereditarily finite, so the Mostowski collapse fixes all three sets
once they lie in the hull `S`, putting them into `N = modelNOf S G` as values of their check names.

## Main definitions and results
* `ratAddPar`, `ratNegPar`, `ratMulPar`, with membership characterisations.
* `CohenHull6 S`, `cohenSeed6`, `countable_cohenSeed6`, `cohenHull6`, `cohenHull6_spec`.
* `ratAddPar_mem_modelNOf`, `ratNegPar_mem_modelNOf`, `ratMulPar_mem_modelNOf`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen

/-! ### Rational-arithmetic parameter sets -/

/-- `ratAddPar = {((ratZ a, ratZ b), ratZ q) : q < a + b}`. -/
noncomputable def ratAddPar : ZFSet.{0} :=
  ZFSet.range fun p : {p : (ℚ × ℚ) × ℚ // p.2 < p.1.1 + p.1.2} ↦
    ZFSet.pair (ZFSet.pair (ratZ p.1.1.1) (ratZ p.1.1.2)) (ratZ p.1.2)

/-- `ratNegPar = {(ratZ b, ratZ q) : q < -b}`. -/
noncomputable def ratNegPar : ZFSet.{0} :=
  ZFSet.range fun p : {p : ℚ × ℚ // p.2 < -p.1} ↦
    ZFSet.pair (ratZ p.1.1) (ratZ p.1.2)

/-- `ratMulPar = {((ratZ a, ratZ b), ratZ q) : q < a * b}`. -/
noncomputable def ratMulPar : ZFSet.{0} :=
  ZFSet.range fun p : {p : (ℚ × ℚ) × ℚ // p.2 < p.1.1 * p.1.2} ↦
    ZFSet.pair (ZFSet.pair (ratZ p.1.1.1) (ratZ p.1.1.2)) (ratZ p.1.2)

theorem mem_ratAddPar {z : ZFSet.{0}} :
    z ∈ ratAddPar ↔ ∃ a b q : ℚ, q < a + b ∧
      z = ZFSet.pair (ZFSet.pair (ratZ a) (ratZ b)) (ratZ q) := by
  rw [ratAddPar, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨a, b⟩, q⟩, hlt⟩, rfl⟩
    exact ⟨a, b, q, hlt, rfl⟩
  · rintro ⟨a, b, q, hlt, rfl⟩
    exact ⟨⟨((a, b), q), hlt⟩, rfl⟩

theorem pair_pair_mem_ratAddPar {a b w : ZFSet.{0}} :
    ZFSet.pair (ZFSet.pair a b) w ∈ ratAddPar ↔
      ∃ a₀ b₀ q₀ : ℚ, q₀ < a₀ + b₀ ∧ a = ratZ a₀ ∧ b = ratZ b₀ ∧ w = ratZ q₀ := by
  rw [mem_ratAddPar]
  constructor
  · rintro ⟨a₀, b₀, q₀, hlt, heq⟩
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 heq
    obtain ⟨h3, h4⟩ := ZFSet.pair_inj.1 h1
    exact ⟨a₀, b₀, q₀, hlt, h3, h4, h2⟩
  · rintro ⟨a₀, b₀, q₀, hlt, rfl, rfl, rfl⟩
    exact ⟨a₀, b₀, q₀, hlt, rfl⟩

theorem mem_ratNegPar {z : ZFSet.{0}} :
    z ∈ ratNegPar ↔ ∃ b q : ℚ, q < -b ∧ z = ZFSet.pair (ratZ b) (ratZ q) := by
  rw [ratNegPar, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨b, q⟩, hlt⟩, rfl⟩
    exact ⟨b, q, hlt, rfl⟩
  · rintro ⟨b, q, hlt, rfl⟩
    exact ⟨⟨(b, q), hlt⟩, rfl⟩

theorem pair_mem_ratNegPar {b w : ZFSet.{0}} :
    ZFSet.pair b w ∈ ratNegPar ↔ ∃ b₀ q₀ : ℚ, q₀ < -b₀ ∧ b = ratZ b₀ ∧ w = ratZ q₀ := by
  rw [mem_ratNegPar]
  constructor
  · rintro ⟨b₀, q₀, hlt, heq⟩
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 heq
    exact ⟨b₀, q₀, hlt, h1, h2⟩
  · rintro ⟨b₀, q₀, hlt, rfl, rfl⟩
    exact ⟨b₀, q₀, hlt, rfl⟩

theorem mem_ratMulPar {z : ZFSet.{0}} :
    z ∈ ratMulPar ↔ ∃ a b q : ℚ, q < a * b ∧
      z = ZFSet.pair (ZFSet.pair (ratZ a) (ratZ b)) (ratZ q) := by
  rw [ratMulPar, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨⟨a, b⟩, q⟩, hlt⟩, rfl⟩
    exact ⟨a, b, q, hlt, rfl⟩
  · rintro ⟨a, b, q, hlt, rfl⟩
    exact ⟨⟨((a, b), q), hlt⟩, rfl⟩

theorem pair_pair_mem_ratMulPar {a b w : ZFSet.{0}} :
    ZFSet.pair (ZFSet.pair a b) w ∈ ratMulPar ↔
      ∃ a₀ b₀ q₀ : ℚ, q₀ < a₀ * b₀ ∧ a = ratZ a₀ ∧ b = ratZ b₀ ∧ w = ratZ q₀ := by
  rw [mem_ratMulPar]
  constructor
  · rintro ⟨a₀, b₀, q₀, hlt, heq⟩
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 heq
    obtain ⟨h3, h4⟩ := ZFSet.pair_inj.1 h1
    exact ⟨a₀, b₀, q₀, hlt, h3, h4, h2⟩
  · rintro ⟨a₀, b₀, q₀, hlt, rfl, rfl, rfl⟩
    exact ⟨a₀, b₀, q₀, hlt, rfl⟩

/-! ### The hull predicate `CohenHull6` and concrete instance -/

/-- `CohenHull5 S` extended with the three rational-arithmetic parameter sets. -/
structure CohenHull6 (S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}) : Prop
    extends CohenHull5 S where
  ratAddPar_mem : ratAddPar ∈ S
  ratNegPar_mem : ratNegPar ∈ S
  ratMulPar_mem : ratMulPar ∈ S

/-- The countable seed for `cohenHull6`. -/
noncomputable def cohenSeed6 : Set ZFSet.{0} :=
  cohenSeed5 ∪ {ratAddPar, ratNegPar, ratMulPar}

theorem countable_cohenSeed6 : cohenSeed6.Countable :=
  countable_cohenSeed5.union (((Set.countable_singleton _).insert _).insert _)

/-- A concrete countable elementary hull satisfying `CohenHull6`. -/
noncomputable def cohenHull6 : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0} :=
  cohenData.hull cohenSeed6 countable_cohenSeed6

instance : Countable cohenHull6 := inferInstanceAs (Countable (cohenData.hull _ _))

theorem cohenHull6_spec : CohenHull6 cohenHull6 := by
  have h6 := cohenData.subset_hull cohenSeed6 countable_cohenSeed6
  have h5 : ∀ x ∈ cohenSeed5, x ∈ cohenHull6 := fun x hx ↦ h6 (Or.inl hx)
  have h4 : ∀ x ∈ cohenSeed4, x ∈ cohenHull6 := fun x hx ↦ h5 x (Or.inl hx)
  have h : ∀ x ∈ cohenSeed3, x ∈ cohenHull6 := fun x hx ↦ h4 x (Or.inl hx)
  have h2 : ∀ x ∈ cohenSeed2, x ∈ cohenHull6 := fun x hx ↦ h x (Or.inl hx)
  have h0 : ∀ x ∈ cohenSeed, x ∈ cohenHull6 := fun x hx ↦ h2 x (Or.inl hx)
  refine ⟨⟨⟨⟨⟨⟨h0 _ (by simp [cohenSeed]), fun n ↦ h0 _ (by simp [cohenSeed]),
      h0 _ (by simp [cohenSeed]), fun n n' ↦ h0 _ ?_⟩,
    fun n j ↦ h2 _ (Or.inr (Or.inl (Or.inl ⟨⟨n, j⟩, rfl⟩))),
    fun n ↦ h2 _ (Or.inr (Or.inl (Or.inr ⟨n, rfl⟩))),
    h2 _ (Or.inr (Or.inr rfl))⟩,
    fun i j ↦ h _ (Or.inr (Or.inl ⟨(i, j), rfl⟩)),
    fun n m ↦ h _ (Or.inr (Or.inr ⟨(n, m), rfl⟩))⟩,
    fun q ↦ h4 _ (Or.inr (Or.inl ⟨q, rfl⟩)), fun z hz ↦ h4 _ (Or.inr (Or.inr hz))⟩,
    fun F k c ↦ h5 _ (Or.inr (Or.inl ⟨(F, k, c), rfl⟩)), h5 _ (Or.inr (Or.inr rfl))⟩,
    h6 (Or.inr (Set.mem_insert _ _)),
    h6 (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert _ _))),
    h6 (Or.inr (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))))⟩
  simp only [cohenSeed, Set.mem_insert_iff, Set.mem_union, Set.mem_range]
  exact Or.inr (Or.inr (Or.inr ⟨(n, n'), rfl⟩))

/-! ### Collapse fixation and membership in `modelNOf S G` -/

section ModelN

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

private theorem isHF_fixed (S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0})
    [Small.{0} S] {y : ZFSet.{0}} (hy : IsHF y) :
    ∃ h : y ∈ S, Hull.collapse S ⟨y, h⟩ = y :=
  ⟨Hull.mem_of_isHF S hy, Hull.collapse_isHF S hy⟩

theorem coll_ratAddPar (hS : CohenHull6 S) :
    (coll S ⟨ratAddPar, hS.ratAddPar_mem⟩).1 = ratAddPar := by
  refine Hull.collapse_eq_self S _ fun y hy ↦ ?_
  obtain ⟨a, b, q, -, rfl⟩ := mem_ratAddPar.1 hy
  exact isHF_fixed S (isHF_pair (isHF_pair (isHF_ratZ a) (isHF_ratZ b)) (isHF_ratZ q))

theorem coll_ratNegPar (hS : CohenHull6 S) :
    (coll S ⟨ratNegPar, hS.ratNegPar_mem⟩).1 = ratNegPar := by
  refine Hull.collapse_eq_self S _ fun y hy ↦ ?_
  obtain ⟨b, q, -, rfl⟩ := mem_ratNegPar.1 hy
  exact isHF_fixed S (isHF_pair (isHF_ratZ b) (isHF_ratZ q))

theorem coll_ratMulPar (hS : CohenHull6 S) :
    (coll S ⟨ratMulPar, hS.ratMulPar_mem⟩).1 = ratMulPar := by
  refine Hull.collapse_eq_self S _ fun y hy ↦ ?_
  obtain ⟨a, b, q, -, rfl⟩ := mem_ratMulPar.1 hy
  exact isHF_fixed S (isHF_pair (isHF_pair (isHF_ratZ a) (isHF_ratZ b)) (isHF_ratZ q))

theorem ratAddPar_mem_modelNOf (hS : CohenHull6 S) (hG : IsGenericM S G) :
    ratAddPar ∈ modelNOf S G :=
  mem_modelNOf_of_fixed hG hS.ratAddPar_mem (coll_ratAddPar hS)

theorem ratNegPar_mem_modelNOf (hS : CohenHull6 S) (hG : IsGenericM S G) :
    ratNegPar ∈ modelNOf S G :=
  mem_modelNOf_of_fixed hG hS.ratNegPar_mem (coll_ratNegPar hS)

theorem ratMulPar_mem_modelNOf (hS : CohenHull6 S) (hG : IsGenericM S G) :
    ratMulPar ∈ modelNOf S G :=
  mem_modelNOf_of_fixed hG hS.ratMulPar_mem (coll_ratMulPar hS)

end ModelN

end OnbCohen.Hilbert
