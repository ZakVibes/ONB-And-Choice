import OnbCohen.Hilbert.ForcesStmt

/-!
# `CohenHull5`: density of the generic array (Stage 4, Push 29, part 8)

(F4) `Dense (aOf S G)` holds once the hull contains, for every finite `F ⊆ ℕ`, `k` and condition
`c`, the dense set

  `f4Set F k c = {code q : some injective n : Fin k → ℕ \ F has q (nᵢ, m) = c (i, m) wherever
  c (i, m) is defined}`

(rows `i < k` of `c` are the finite patterns `sᵢ` of `Dense`). Each `f4Set F k c` is a set of codes,
so it is fixed by the collapse, and it is dense (shift the pattern above all rows of a given
condition and above `F`). There are countably many (`Countable (Cond Bool)`), so they can be
seeded.

* `CohenHull5 S`: `CohenHull4 S` + all `f4Set F k c ∈ S` + `QZ ∈ S` (the latter for Push 30).
* `cohenHull5`, `cohenHull5_spec`: a concrete countable instance.
* **`dense_aOf`**: `CohenHull5 S → IsGenericM S G → Dense (aOf S G)`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen

namespace Cond

/-- The graph of a condition, as a finite set of (entry, bit) pairs. -/
noncomputable def graph (q : Cond Bool) : Finset ((ℕ × ℕ) × Bool) :=
  q.finite_supp.toFinset.image fun x ↦ (x, (q x).getD false)

theorem mem_graph {q : Cond Bool} {x : ℕ × ℕ} {b : Bool} :
    (x, b) ∈ q.graph ↔ q x = some b := by
  simp only [graph, Finset.mem_image, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨y, hy, rfl, rfl⟩
    cases h : q y with
    | none => exact absurd h hy
    | some c => rfl
  · intro h
    exact ⟨x, by simp [h], rfl, by simp [h]⟩

theorem graph_injective : Function.Injective graph := by
  intro p q h
  refine Cond.ext' fun x ↦ ?_
  have key : ∀ b, p x = some b ↔ q x = some b := fun b ↦ by rw [← mem_graph, h, mem_graph]
  cases hp : p x with
  | none =>
    cases hq : q x with
    | none => rfl
    | some c => exact absurd ((key c).2 hq) (by simp [hp])
  | some c => exact ((key c).1 hp).symm

instance : Countable (Cond Bool) := graph_injective.countable

end Cond

end OnbCohen

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen

/-! ### The dense sets `f4Set F k c` -/

/-- Conditions realising rows `0, …, k-1` of `c` on distinct rows outside `F`. -/
def F4Idx (F : Finset ℕ) (k : ℕ) (c : Cond Bool) : Type :=
  {q : Cond Bool // ∃ n : Fin k → ℕ, Function.Injective n ∧
    ∀ i, n i ∉ F ∧ ∀ m b, c (i.1, m) = some b → q (n i, m) = some b}

/-- **The (F4) dense set** `{code q : q realises rows < k of c outside F}`. -/
noncomputable def f4Set (F : Finset ℕ) (k : ℕ) (c : Cond Bool) : ZFSet.{0} :=
  ZFSet.range fun q : F4Idx F k c ↦ code q.1

theorem mem_f4Set {F : Finset ℕ} {k : ℕ} {c : Cond Bool} {z : ZFSet.{0}} :
    z ∈ f4Set F k c ↔ ∃ q : Cond Bool, (∃ n : Fin k → ℕ, Function.Injective n ∧
      ∀ i, n i ∉ F ∧ ∀ m b, c (i.1, m) = some b → q (n i, m) = some b) ∧ z = code q := by
  rw [f4Set, ZFSet.mem_range]
  exact ⟨fun ⟨q, h⟩ ↦ ⟨q.1, q.2, h.symm⟩, fun ⟨q, hq, h⟩ ↦ ⟨⟨q, hq⟩, h.symm⟩⟩

theorem code_mem_f4Set {F : Finset ℕ} {k : ℕ} {c q : Cond Bool} :
    code q ∈ f4Set F k c ↔ ∃ n : Fin k → ℕ, Function.Injective n ∧
      ∀ i, n i ∉ F ∧ ∀ m b, c (i.1, m) = some b → q (n i, m) = some b := by
  rw [mem_f4Set]
  exact ⟨fun ⟨q', hq', h⟩ ↦ code_injective h ▸ hq', fun h ↦ ⟨q, h, rfl⟩⟩

/-- The pattern `c` shifted up by `M` rows (rows `≥ M` only). -/
def shiftCond (c : Cond Bool) (M : ℕ) : Cond Bool where
  toFun x := if M ≤ x.1 then c (x.1 - M, x.2) else none
  finite_supp := by
    refine ((c.finite_supp.image fun y ↦ (y.1 + M, y.2))).subset fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx
    split_ifs at hx with h
    · exact ⟨(x.1 - M, x.2), hx, by ext <;> simp [Nat.sub_add_cancel h]⟩
    · exact absurd rfl hx

theorem shiftCond_apply (c : Cond Bool) (M i m : ℕ) :
    shiftCond c M (M + i, m) = c (i, m) := by
  change (if M ≤ M + i then c (M + i - M, m) else none) = c (i, m)
  simp

/-- Every condition extends to one in `f4Set F k c`. -/
theorem exists_ext_mem_f4Set (F : Finset ℕ) (k : ℕ) (c p : Cond Bool) :
    ∃ q : Cond Bool, p ⊆ q ∧ code q ∈ f4Set F k c := by
  set M := (p.rows ∪ F).sup id + 1 with hM
  have hlt : ∀ r ∈ p.rows ∪ F, r < M := fun r hr ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hr)
  refine ⟨p ∪ shiftCond c M, Cond.subset_union_left _ _, code_mem_f4Set.2
    ⟨fun i ↦ M + i.1, fun i j h ↦ Fin.ext (by simpa using h), fun i ↦ ⟨fun hF ↦ ?_, ?_⟩⟩⟩
  · dsimp only at hF
    have := hlt _ (Finset.mem_union_right _ hF); omega
  · intro m b hb
    have hp : p (M + i.1, m) = none :=
      Cond.apply_eq_none_of_not_mem_rows (fun hr ↦ by
        have := hlt _ (Finset.mem_union_left _ hr); omega) m
    rw [Cond.union_apply, hp, shiftCond_apply, hb]
    rfl

/-! ### The hull predicate `CohenHull5` -/

/-- What Push 29 needs of a hull: `CohenHull4 S`, all (F4) dense sets `f4Set F k c`, and `QZ`. -/
structure CohenHull5 (S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}) : Prop
    extends CohenHull4 S where
  f4Set_mem : ∀ (F : Finset ℕ) (k : ℕ) (c : Cond Bool), f4Set F k c ∈ S
  QZ_mem : QZ ∈ S

/-- The countable seed for `cohenHull5`. -/
noncomputable def cohenSeed5 : Set ZFSet.{0} :=
  cohenSeed4 ∪ (Set.range (fun x : Finset ℕ × ℕ × Cond Bool ↦ f4Set x.1 x.2.1 x.2.2) ∪ {QZ})

theorem countable_cohenSeed5 : cohenSeed5.Countable :=
  countable_cohenSeed4.union ((Set.countable_range _).union (Set.countable_singleton _))

/-- A concrete countable elementary hull satisfying `CohenHull5`. -/
noncomputable def cohenHull5 : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0} :=
  cohenData.hull cohenSeed5 countable_cohenSeed5

instance : Countable cohenHull5 := inferInstanceAs (Countable (cohenData.hull _ _))

theorem cohenHull5_spec : CohenHull5 cohenHull5 := by
  have h5 := cohenData.subset_hull cohenSeed5 countable_cohenSeed5
  have h4 : ∀ x ∈ cohenSeed4, x ∈ cohenHull5 := fun x hx ↦ h5 (Or.inl hx)
  have h : ∀ x ∈ cohenSeed3, x ∈ cohenHull5 := fun x hx ↦ h4 x (Or.inl hx)
  have h2 : ∀ x ∈ cohenSeed2, x ∈ cohenHull5 := fun x hx ↦ h x (Or.inl hx)
  have h0 : ∀ x ∈ cohenSeed, x ∈ cohenHull5 := fun x hx ↦ h2 x (Or.inl hx)
  refine ⟨⟨⟨⟨⟨h0 _ (by simp [cohenSeed]), fun n ↦ h0 _ (by simp [cohenSeed]),
      h0 _ (by simp [cohenSeed]), fun n n' ↦ h0 _ ?_⟩,
    fun n j ↦ h2 _ (Or.inr (Or.inl (Or.inl ⟨⟨n, j⟩, rfl⟩))),
    fun n ↦ h2 _ (Or.inr (Or.inl (Or.inr ⟨n, rfl⟩))),
    h2 _ (Or.inr (Or.inr rfl))⟩,
    fun i j ↦ h _ (Or.inr (Or.inl ⟨(i, j), rfl⟩)),
    fun n m ↦ h _ (Or.inr (Or.inr ⟨(n, m), rfl⟩))⟩,
    fun q ↦ h4 _ (Or.inr (Or.inl ⟨q, rfl⟩)), fun z hz ↦ h4 _ (Or.inr (Or.inr hz))⟩,
    fun F k c ↦ h5 (Or.inr (Or.inl ⟨(F, k, c), rfl⟩)), h5 (Or.inr (Or.inr rfl))⟩
  simp only [cohenSeed, Set.mem_insert_iff, Set.mem_union, Set.mem_range]
  exact Or.inr (Or.inr (Or.inr ⟨(n, n'), rfl⟩))

/-! ### Density -/

section Dense

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]

theorem coll_f4Set (hS : CohenHull5 S) (F : Finset ℕ) (k : ℕ) (c : Cond Bool) :
    (coll S ⟨f4Set F k c, hS.f4Set_mem F k c⟩).1 = f4Set F k c := by
  refine Hull.collapse_eq_self S _ fun y hy ↦ ?_
  obtain ⟨q, -, rfl⟩ := mem_f4Set.1 hy
  exact ⟨code_mem_hull S q, coll_code S q⟩

/-- `f4Set F k c` is dense in `M`. -/
theorem denseM_f4Set (hS : CohenHull5 S) (F : Finset ℕ) (k : ℕ) (c : Cond Bool) :
    DenseM S (coll S ⟨f4Set F k c, hS.f4Set_mem F k c⟩) := by
  intro w hw
  obtain ⟨p, rfl⟩ := exists_cond_of_PM S hw
  obtain ⟨q, hpq, hq⟩ := exists_ext_mem_f4Set F k c p
  refine ⟨coll S ⟨code q, code_mem_hull S _⟩, (PM_collapse S _).2 (code_mem_cohenP _),
    (leM_collapse S _ _).2 (code_subset_code.2 hpq), ?_⟩
  rw [coll_code, coll_f4Set hS]
  exact hq

/-- The condition with rows `sᵢ` (`i < k`). -/
def patternCond (k : ℕ) (s : Fin k → ℕ → Option Bool) (hs : ∀ i, {m | s i m ≠ none}.Finite) :
    Cond Bool where
  toFun x := if h : x.1 < k then s ⟨x.1, h⟩ x.2 else none
  finite_supp := by
    refine (Set.finite_iUnion fun i : Fin k ↦ (hs i).image fun m ↦ (i.1, m)).subset
      fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx
    split_ifs at hx with h
    · exact Set.mem_iUnion.2 ⟨⟨x.1, h⟩, x.2, hx, rfl⟩
    · exact absurd rfl hx

/-- **(F4) for Cohen's generic**: for `CohenHull5 S` and `IsGenericM S G`, `aOf S G` is dense. -/
theorem dense_aOf (hS : CohenHull5 S) {G : Set (Hull.Model S)} (hG : IsGenericM S G) :
    Dense (aOf S G) := by
  intro F k s hs
  obtain ⟨w, hwG, hwd⟩ := hG.meets_dense _ (denseM_f4Set hS F k (patternCond k s hs))
  obtain ⟨q, rfl⟩ := exists_cond_of_PM S (hG.subset_PM _ hwG)
  rw [coll_code, coll_f4Set hS, code_mem_f4Set] at hwd
  obtain ⟨n, hinj, hn⟩ := hwd
  have hqG : InG (aOf S G) q := inG_aOf_of_mem_condG hG hwG
  refine ⟨n, hinj, fun i ↦ ⟨(hn i).1, fun m b hb ↦ hqG _ _ _ ((hn i).2 m b ?_)⟩⟩
  change (if h : i.1 < k then s ⟨i.1, h⟩ m else none) = some b
  rw [dite_eq_left i.2]
  exact hb

end Dense

end OnbCohen.Hilbert
