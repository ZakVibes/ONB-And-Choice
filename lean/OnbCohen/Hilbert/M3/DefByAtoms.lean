import OnbCohen.Hilbert.M3.DefBy

/-!
# Atoms of the explicit calculus `DefBy` (M3, Push 32, part 2)

Design `m3-design.md` §2 and audit O16 E2. For an **arbitrary transitive** `N : ZFSet.{0}` with
real membership (`setStr N`): the atomic relations of set theory used by the sentence `ONBσ`,
each as a `DefBy` lemma whose formula is written out. The existing builders (`Builders.lean`,
`FmlBuilders.lean`) are read **forwards** (variable `j` of the builder is the `j`-th entry of its
variable list), so their atoms are `reindex φ₀ (Fin.rev ∘ ![a, b, …])` (`DefBy.atom`), where
`a, b, …` are positions of `R`'s (backwards) variables.

No constant atom by cases: only `⊤`, `⊥` (`DefBy.top`, `DefBy.bot`).

## Main definitions
* `isOmegaBF` (`x = ω`, from `CC.lean`'s `isOmegaF`), `funOnBF` (`f` is a function with
  domain `A`, from `funOnF`), both via `bindNames` as `Builders.lean` does.

## Main results
* Forward realization: `realize_isOmegaBF` (needs `ω ∈ N`), `realize_funOnBF`,
  `realize_isFstBF_iff`, `realize_isSndBF_iff` (unguarded forms of the `Builders` lemmas).
* Atoms: `DefBy.mem`, `eq`, `isPair`, `pairIn`, `pairPairIn`, `isFst`, `isSnd`, `isEmpty`,
  `isSucc`, `isNat`, `isOmega`, `funOn`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.Named OnbCohen.Cohen

/-! ### Two named formulas of `CC.lean` as bounded formulas -/

/-- `x = ω` (the least inductive set) in variables `![x]`, reusing `CC.lean`'s `isOmegaF`. -/
def isOmegaBF : Lset.BoundedFormula Empty 1 :=
  bindNames !["v0"] (isOmegaF "v0")

/-- `f` is a function with domain `A` in variables `![f, A]`, reusing `CC.lean`'s `funOnF`
(note the order: `funOnF f w`, but `IsFunOn A f`). -/
def funOnBF : Lset.BoundedFormula Empty 2 :=
  bindNames !["v0", "v1"] (funOnF "v0" "v1")

private lemma v2_inj : Function.Injective (!["v0", "v1"] : Fin 2 → String) := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all

section Realize

variable {N : ZFSet.{0}} (hN : N.IsTransitive)
include hN

theorem realize_isOmegaBF (hω : ZFSet.omega ∈ N) (xs : Fin 1 → {x // x ∈ N}) :
    (letI := setStr N; isOmegaBF.Realize default xs) ↔ (xs 0).1 = ZFSet.omega := by
  let := setStr N
  have : SetStructure Lset {x // x ∈ N} (memN N) := Lset.setStructureOf _
  rw [isOmegaBF, realize_bindNames,
    realize_isOmegaF (r := memN N) (x := "v0") (by decide), rIsOmega_iff hN hω]
  have h0 : nameIdx !["v0"] "v0" = 0 := Fin.fin_one_eq_zero _
  simp [h0]

theorem realize_funOnBF (xs : Fin 2 → {x // x ∈ N}) :
    (letI := setStr N; funOnBF.Realize default xs) ↔ IsFunOn (xs 1).1 (xs 0).1 := by
  let := setStr N
  have : SetStructure Lset {x // x ∈ N} (memN N) := Lset.setStructureOf _
  rw [funOnBF, realize_bindNames,
    realize_funOnF (r := memN N) (f := "v0") (w := "v1") (by decide) (by decide), rFunOn_iff hN]
  have h0 : nameIdx !["v0", "v1"] "v0" = 0 := nameIdx_names v2_inj 0
  have h1 : nameIdx !["v0", "v1"] "v1" = 1 := nameIdx_names v2_inj 1
  simp [h0, h1]

/-- `isFstBF` without the pair guard: `∃ b, p = (a, b)`. -/
theorem realize_isFstBF_iff (xs : Fin 2 → {x // x ∈ N}) :
    (letI := setStr N; isFstBF.Realize default xs) ↔ ∃ b, (xs 1).1 = ZFSet.pair (xs 0).1 b := by
  let := setStr N
  simp only [isFstBF, BoundedFormula.realize_ex, realize_reindex, realize_isPairBF hN,
    Function.comp_apply]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y.1, by simpa [Fin.snoc] using hy⟩
  · rintro ⟨b, hb⟩
    exact ⟨⟨b, (mem_of_pair_mem_N hN (hb ▸ (xs 1).2)).2⟩, by simpa [Fin.snoc] using hb⟩

/-- `isSndBF` without the pair guard: `∃ a, p = (a, b)`. -/
theorem realize_isSndBF_iff (xs : Fin 2 → {x // x ∈ N}) :
    (letI := setStr N; isSndBF.Realize default xs) ↔ ∃ a, (xs 1).1 = ZFSet.pair a (xs 0).1 := by
  let := setStr N
  simp only [isSndBF, BoundedFormula.realize_ex, realize_reindex, realize_isPairBF hN,
    Function.comp_apply]
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y.1, by simpa [Fin.snoc] using hy⟩
  · rintro ⟨a, ha⟩
    exact ⟨⟨a, (mem_of_pair_mem_N hN (ha ▸ (xs 1).2)).1⟩, by simpa [Fin.snoc] using ha⟩

end Realize

/-! ### Atoms -/

namespace DefBy

variable {N : ZFSet.{0}} {k : ℕ}

/-- Membership atom `v a ∈ v b`. -/
theorem mem (a b : Fin k) :
    DefBy N (Term.mem (bv Lset (Fin.rev a)) (bv Lset (Fin.rev b))) fun v ↦ v a ∈ v b :=
  fun _ ↦ Iff.rfl

/-- Equality atom `v a = v b`. -/
theorem eq (a b : Fin k) :
    DefBy N (Term.bdEqual (bv Lset (Fin.rev a)) (bv Lset (Fin.rev b))) fun v ↦ v a = v b :=
  fun xs ↦ by
    simp only [BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr, Forcing.bv]
    exact Subtype.ext_iff

variable (hN : N.IsTransitive)
include hN

/-- `v a = (v b, v c)`. -/
theorem isPair (a b c : Fin k) :
    DefBy N (reindex isPairBF (Fin.rev ∘ ![a, b, c])) fun v ↦ v a = ZFSet.pair (v b) (v c) :=
  atom isPairBF (fun ys ↦ ys 0 = ZFSet.pair (ys 1) (ys 2)) (realize_isPairBF hN) ![a, b, c]

/-- `(v a, v b) ∈ v c`. -/
theorem pairIn (a b c : Fin k) :
    DefBy N (reindex pairInBF (Fin.rev ∘ ![a, b, c])) fun v ↦ ZFSet.pair (v a) (v b) ∈ v c :=
  atom pairInBF (fun ys ↦ ZFSet.pair (ys 0) (ys 1) ∈ ys 2) (realize_pairInBF hN) ![a, b, c]

/-- `((v a, v b), v c) ∈ v d`. -/
theorem pairPairIn (a b c d : Fin k) :
    DefBy N (reindex pairPairInBF (Fin.rev ∘ ![a, b, c, d])) fun v ↦
      ZFSet.pair (ZFSet.pair (v a) (v b)) (v c) ∈ v d :=
  atom pairPairInBF (fun ys ↦ ZFSet.pair (ZFSet.pair (ys 0) (ys 1)) (ys 2) ∈ ys 3)
    (realize_pairPairInBF hN) ![a, b, c, d]

/-- `v a` is the first coordinate of the pair `v p`: `∃ b, v p = (v a, b)`. -/
theorem isFst (a p : Fin k) :
    DefBy N (reindex isFstBF (Fin.rev ∘ ![a, p])) fun v ↦ ∃ b, v p = ZFSet.pair (v a) b :=
  atom isFstBF (fun ys ↦ ∃ b, ys 1 = ZFSet.pair (ys 0) b) (realize_isFstBF_iff hN) ![a, p]

/-- `v b` is the second coordinate of the pair `v p`: `∃ a, v p = (a, v b)`. -/
theorem isSnd (b p : Fin k) :
    DefBy N (reindex isSndBF (Fin.rev ∘ ![b, p])) fun v ↦ ∃ a, v p = ZFSet.pair a (v b) :=
  atom isSndBF (fun ys ↦ ∃ a, ys 1 = ZFSet.pair a (ys 0)) (realize_isSndBF_iff hN) ![b, p]

/-- `v a = ∅`. -/
theorem isEmpty (a : Fin k) :
    DefBy N (reindex isEmptyBF (Fin.rev ∘ ![a])) fun v ↦ v a = ∅ :=
  atom isEmptyBF (fun ys ↦ ys 0 = ∅) (realize_isEmptyBF hN) ![a]

/-- `v a' = v a ∪ {v a}` (note the order `isSuccBF ![k', k]`). -/
theorem isSucc (a' a : Fin k) :
    DefBy N (reindex isSuccBF (Fin.rev ∘ ![a', a])) fun v ↦ v a' = insert (v a) (v a) :=
  atom isSuccBF (fun ys ↦ ys 0 = insert (ys 1) (ys 1)) (realize_isSuccBF hN) ![a', a]

/-- `v a = natZ m` (a constant defined without parameters). -/
theorem isNat (m : ℕ) (a : Fin k) :
    DefBy N (reindex (isNatBF m) (Fin.rev ∘ ![a])) fun v ↦ v a = natZ m :=
  atom (isNatBF m) (fun ys ↦ ys 0 = natZ m) (realize_isNatBF hN m) ![a]

/-- `v a = ω` (for `ω ∈ N`). -/
theorem isOmega (hω : ZFSet.omega ∈ N) (a : Fin k) :
    DefBy N (reindex isOmegaBF (Fin.rev ∘ ![a])) fun v ↦ v a = ZFSet.omega :=
  atom isOmegaBF (fun ys ↦ ys 0 = ZFSet.omega) (realize_isOmegaBF hN hω) ![a]

/-- `v f` is a function with domain `v A` (`IsFunOn (v A) (v f)`; formula order `![f, A]`). -/
theorem funOn (f A : Fin k) :
    DefBy N (reindex funOnBF (Fin.rev ∘ ![f, A])) fun v ↦ IsFunOn (v A) (v f) :=
  atom funOnBF (fun ys ↦ IsFunOn (ys 1) (ys 0)) (realize_funOnBF hN) ![f, A]

end DefBy

end OnbCohen.Hilbert
