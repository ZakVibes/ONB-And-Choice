import Mathlib

/-!
# The language of set theory and a named-variable formula builder

This file sets up first-order set theory inside Mathlib's model theory (`Mathlib.ModelTheory`).

## Main definitions

* `IsSetLanguage L`: the language `L` has a distinguished binary relation symbol `memSymb`
  (read: `∈`). Pattern: Mathlib's `IsOrdered` in `Mathlib/ModelTheory/Order.lean`.
* `SetStructure L M r`: the `L`-structure on `M` interprets `memSymb` as the relation `r`
  (`r a b` is read "`a ∈ b`"). For `ZFSet.{0}` the relation is Lean's own `∈`.
* `Lset`: the plain language of set theory (one binary relation symbol, no function symbols).
  Any sum `L.sum L'` of a set language with another language is again a set language
  (an *expansion*).
* `Named`: a small builder for formulas with named (`String`) free variables:
  `"x" ∈ₛ "y"`, `"x" =ₛ "y"`, `∀ₛ "x", φ`, `∃ₛ "x", φ`, bounded `ballF`/`bexF`,
  plus Mathlib's connectives `⊓`, `⊔`, `⟹`, `⇔`, `∼` on `L.Formula String`.
  A closed named formula becomes an `L.Sentence` by `Named.toSentence`.
* `reindex`: substitute bound variables of a formula with no free variables
  (`L.BoundedFormula Empty m`) into a longer context. This is how schema instances
  (Separation, Replacement, Collection) are built in `OnbCohen.Forcing.ZF`.
* `bindNames`: turn a named formula into an `L.BoundedFormula Empty (m + 1)` whose de Bruijn
  variables are the given names, in the given order.

## Conventions

Mathlib's bound variables are de Bruijn *levels*: in `L.BoundedFormula α n` the variable `&0` is
bound by the *outermost* quantifier and `&(n-1)` by the innermost one. Realizations use
`Fin.snoc`: under `∀'`, the new variable is appended at the end.
-/

open FirstOrder FirstOrder.Language

universe u v w

namespace OnbCohen.Forcing

/-! ### Set languages and set structures -/

/-- A first-order language is a *set language* if it has a distinguished binary relation symbol
`memSymb`, to be read as membership `∈`. -/
class IsSetLanguage (L : FirstOrder.Language.{u, v}) where
  /-- The relation symbol representing `∈`. -/
  memSymb : L.Relations 2

export IsSetLanguage (memSymb)

/-- An `L`-structure on `M` is a *set structure with membership `r`* if the symbol `memSymb` is
interpreted as `r`: `RelMap memSymb ![a, b] ↔ r a b` ("`a ∈ b`"). The relation is an `outParam`,
so it is found from the structure. -/
class SetStructure (L : FirstOrder.Language.{u, v}) [IsSetLanguage L] (M : Type w)
    [L.Structure M] (r : outParam (M → M → Prop)) : Prop where
  /-- `memSymb` is interpreted as `r`. -/
  relMap_memSymb : ∀ x : Fin 2 → M, Structure.RelMap (memSymb : L.Relations 2) x ↔ r (x 0) (x 1)

export SetStructure (relMap_memSymb)

/-- The single relation symbol of the plain language of set theory. -/
inductive SetRel : ℕ → Type
  | /-- membership -/ mem : SetRel 2
  deriving DecidableEq

/-- The plain language of set theory: no function symbols, one binary relation symbol `∈`. -/
def Lset : FirstOrder.Language.{0, 0} := ⟨fun _ ↦ Empty, SetRel⟩
  deriving IsRelational

instance : IsSetLanguage Lset := ⟨SetRel.mem⟩

/-- The `Lset`-structure on a type `M` interpreting `∈` as the relation `r`. -/
@[instance_reducible]
def Lset.structureOf {M : Type w} (r : M → M → Prop) : Lset.Structure M where
  RelMap
    | .mem, x => r (x 0) (x 1)

/-- `Lset.structureOf r` interprets `∈` as `r`. -/
theorem Lset.setStructureOf {M : Type w} (r : M → M → Prop) :
    @SetStructure Lset _ M (Lset.structureOf r) r :=
  @SetStructure.mk Lset _ M (Lset.structureOf r) r fun _ ↦ Iff.rfl

/-- `ZFSet.{0}` as an `Lset`-structure, with Lean's own membership. -/
instance : Lset.Structure ZFSet.{0} := Lset.structureOf (· ∈ ·)

instance : SetStructure Lset ZFSet.{0} (· ∈ ·) := Lset.setStructureOf _

/-- An expansion `L.sum L'` of a set language is a set language (with the same `∈`). -/
instance {L : FirstOrder.Language.{u, v}} [IsSetLanguage L] (L' : FirstOrder.Language) :
    IsSetLanguage (L.sum L') :=
  ⟨Sum.inl memSymb⟩

instance {L : FirstOrder.Language.{u, v}} [IsSetLanguage L] (L' : FirstOrder.Language)
    {M : Type w} [L.Structure M] [L'.Structure M] {r : M → M → Prop} [SetStructure L M r] :
    SetStructure (L.sum L') M r :=
  ⟨fun x ↦ relMap_memSymb (L := L) x⟩

variable {L : FirstOrder.Language.{u, v}} [IsSetLanguage L]

/-- The language homomorphism `Lset →ᴸ L` sending `∈` to `memSymb`. -/
def setLHom (L : FirstOrder.Language.{u, v}) [IsSetLanguage L] : Lset →ᴸ L where
  onRelation | _, .mem => memSymb

/-! ### Atomic membership formulas on terms -/

/-- The atomic bounded formula `t₁ ∈ t₂`. -/
def Term.mem {α : Type*} {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) : L.BoundedFormula α n :=
  (memSymb : L.Relations 2).boundedFormula₂ t₁ t₂

section Realize

variable {M : Type w} [L.Structure M] {r : M → M → Prop} [SetStructure L M r]

@[simp]
theorem Term.realize_mem {α : Type*} {n : ℕ} (t₁ t₂ : L.Term (α ⊕ Fin n)) (v : α → M)
    (xs : Fin n → M) :
    (Term.mem t₁ t₂).Realize v xs ↔
      r (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  simp [Term.mem, relMap_memSymb]

end Realize

/-! ### Reindexing closed formulas (used for schema instances) -/

/-- `reindex φ ρ` substitutes the variables of `φ : L.BoundedFormula Empty m` along
`ρ : Fin m → Fin n`: variable `i` of `φ` becomes variable `ρ i` of the context of length `n`. -/
def reindex {m n : ℕ} (φ : L.BoundedFormula Empty m) (ρ : Fin m → Fin n) :
    L.BoundedFormula Empty n :=
  (BoundedFormula.relabel (Sum.elim Empty.elim fun i ↦ Sum.inr (ρ i)) φ.toFormula :
    L.BoundedFormula Empty (n + 0))

omit [IsSetLanguage L] in
@[simp]
theorem realize_reindex {M : Type w} [L.Structure M] {m n : ℕ} (φ : L.BoundedFormula Empty m)
    (ρ : Fin m → Fin n) (v : Empty → M) (xs : Fin n → M) :
    (reindex φ ρ).Realize v xs ↔ φ.Realize v (xs ∘ ρ) := by
  rw [reindex, BoundedFormula.realize_relabel,
    show (xs ∘ Fin.natAdd n : Fin 0 → M) = default from Subsingleton.elim _ _]
  refine (BoundedFormula.realize_toFormula φ _).trans (iff_of_eq (congr_arg₂ _
    (Subsingleton.elim _ _) ?_))
  funext i
  simp

/-! ### The named-variable builder -/

namespace Named

/-- Named atomic membership `x ∈ y`. -/
def memF (x y : String) : L.Formula String :=
  (memSymb : L.Relations 2).formula₂ (Term.var x) (Term.var y)

/-- Named atomic equality `x = y`. -/
def eqF (x y : String) : L.Formula String :=
  (Term.var x).equal (Term.var y)

/-- `∀ x, φ`: universally bind the named variable `x` (every free occurrence of `x` in `φ`). -/
def allF (x : String) (φ : L.Formula String) : L.Formula String :=
  (BoundedFormula.relabel (fun a ↦ if a = x then Sum.inr (0 : Fin 1) else Sum.inl a) φ).all

/-- `∃ x, φ`, defined as `¬ ∀ x, ¬ φ`. -/
def exF (x : String) (φ : L.Formula String) : L.Formula String :=
  (allF x φ.not).not

/-- Bounded universal quantifier `∀ x ∈ y, φ`, i.e. `∀ x (x ∈ y → φ)` (`x ≠ y` intended). -/
abbrev ballF (x y : String) (φ : L.Formula String) : L.Formula String :=
  allF x (memF x y ⟹ φ)

/-- Bounded existential quantifier `∃ x ∈ y, φ`, i.e. `∃ x (x ∈ y ∧ φ)` (`x ≠ y` intended). -/
abbrev bexF (x y : String) (φ : L.Formula String) : L.Formula String :=
  exF x (memF x y ⊓ φ)

scoped infix:60 " ∈ₛ " => memF
scoped infix:60 " =ₛ " => eqF
scoped notation:50 "∀ₛ " x ", " φ => allF x φ
scoped notation:50 "∃ₛ " x ", " φ => exF x φ

/-! #### Free variables (closedness is checked by `simp`) -/

omit [IsSetLanguage L] in
lemma varFinsetLeft_relabel_bind {n : ℕ} (x : String) (t : L.Term (String ⊕ Fin n)) :
    (t.relabel (BoundedFormula.relabelAux
      (fun a ↦ if a = x then Sum.inr (0 : Fin 1) else Sum.inl a) n)).varFinsetLeft =
      t.varFinsetLeft.erase x := by
  induction t with
  | var v =>
    rcases v with a | i
    · by_cases h : a = x <;> simp [BoundedFormula.relabelAux, h, Ne.symm]
    · simp [BoundedFormula.relabelAux]
  | func f ts ih =>
    ext a
    simp only [Term.relabel, Term.varFinsetLeft, Finset.mem_biUnion, Finset.mem_univ, true_and,
      ih, Finset.mem_erase]
    tauto

omit [IsSetLanguage L] in
lemma freeVarFinset_relabel_bind {n : ℕ} (x : String) (φ : L.BoundedFormula String n) :
    (BoundedFormula.relabel
      (fun a ↦ if a = x then Sum.inr (0 : Fin 1) else Sum.inl a) φ).freeVarFinset =
      φ.freeVarFinset.erase x := by
  induction φ with
  | falsum => simp [BoundedFormula.relabel, BoundedFormula.mapTermRel]
  | equal t₁ t₂ =>
    simp [BoundedFormula.relabel, BoundedFormula.mapTermRel, varFinsetLeft_relabel_bind,
      Finset.erase_union_distrib]
  | rel R ts =>
    ext a
    simp [BoundedFormula.relabel, BoundedFormula.mapTermRel, varFinsetLeft_relabel_bind]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rw [BoundedFormula.relabel_imp, BoundedFormula.freeVarFinset, ih₁, ih₂,
      BoundedFormula.freeVarFinset, Finset.erase_union_distrib]
  | all φ ih =>
    rw [BoundedFormula.relabel_all, BoundedFormula.freeVarFinset, ih,
      BoundedFormula.freeVarFinset]

@[simp]
lemma freeVarFinset_memF (x y : String) : (memF x y : L.Formula String).freeVarFinset = {x, y} := by
  ext a
  simp [memF, Relations.formula₂, Relations.formula, Relations.boundedFormula,
    Fin.exists_fin_two]

omit [IsSetLanguage L] in
@[simp]
lemma freeVarFinset_eqF (x y : String) : (eqF x y : L.Formula String).freeVarFinset = {x, y} := by
  ext a
  simp [eqF, Term.equal, Term.bdEqual]

omit [IsSetLanguage L] in
@[simp]
lemma freeVarFinset_allF (x : String) (φ : L.Formula String) :
    (allF x φ).freeVarFinset = φ.freeVarFinset.erase x :=
  freeVarFinset_relabel_bind x φ

omit [IsSetLanguage L] in
@[simp]
lemma freeVarFinset_not (φ : L.Formula String) : φ.not.freeVarFinset = φ.freeVarFinset := by
  simp

omit [IsSetLanguage L] in
@[simp]
lemma freeVarFinset_exF (x : String) (φ : L.Formula String) :
    (exF x φ).freeVarFinset = φ.freeVarFinset.erase x := by
  simp [exF]

omit [IsSetLanguage L] in
@[simp]
lemma freeVarFinset_imp (φ ψ : L.Formula String) :
    (φ ⟹ ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := rfl

omit [IsSetLanguage L] in
@[simp]
lemma freeVarFinset_sup (φ ψ : L.Formula String) :
    (φ ⊔ ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  ext a
  simp [Max.max]

omit [IsSetLanguage L] in
@[simp]
lemma freeVarFinset_inf (φ ψ : L.Formula String) :
    (φ ⊓ ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  ext a
  simp [Min.min]

omit [IsSetLanguage L] in
@[simp]
lemma freeVarFinset_iff (φ ψ : L.Formula String) :
    (φ.iff ψ).freeVarFinset = φ.freeVarFinset ∪ ψ.freeVarFinset := by
  ext a
  simp [BoundedFormula.iff]

/-- Turn a named formula with no free variables into an `L.Sentence`. The closedness proof
`h` is found automatically by `simp` for formulas written with the builder. -/
def toSentence (φ : L.Formula String)
    (h : φ.freeVarFinset = ∅ := by ext; simp <;> tauto) : L.Sentence :=
  φ.restrictFreeVar fun ⟨a, ha⟩ ↦ False.elim (Finset.notMem_empty a (by rwa [← h]))

/-! #### Realization -/

variable {M : Type w} [L.Structure M] {r : M → M → Prop} [SetStructure L M r]

@[simp]
lemma realize_memF (x y : String) (v : String → M) :
    (memF x y : L.Formula String).Realize v ↔ r (v x) (v y) := by
  simp [memF, Formula.Realize, Relations.formula₂, Relations.formula, relMap_memSymb]

omit [IsSetLanguage L] in
@[simp]
lemma realize_eqF (x y : String) (v : String → M) :
    (eqF x y : L.Formula String).Realize v ↔ v x = v y := by
  simp [eqF, Formula.Realize, Term.equal]

omit [IsSetLanguage L] in
@[simp]
lemma realize_allF (x : String) (φ : L.Formula String) (v : String → M) :
    (allF x φ).Realize v ↔ ∀ a : M, φ.Realize (Function.update v x a) := by
  simp only [allF, Formula.Realize, BoundedFormula.realize_all, BoundedFormula.realize_relabel]
  refine forall_congr' fun a ↦ iff_of_eq ?_
  congr 1
  · funext b
    by_cases hb : b = x
    · subst hb
      simp [Fin.snoc]
    · simp [hb]
  · exact Subsingleton.elim _ _

omit [IsSetLanguage L] in
@[simp]
lemma realize_exF (x : String) (φ : L.Formula String) (v : String → M) :
    (exF x φ).Realize v ↔ ∃ a : M, φ.Realize (Function.update v x a) := by
  simp [exF, Formula.realize_not]

omit [IsSetLanguage L] in
/-- A closed named formula holds in `M` iff it holds under any assignment `v`. -/
lemma realize_toSentence (φ : L.Formula String) (h : φ.freeVarFinset = ∅) (v : String → M) :
    M ⊨ toSentence φ h ↔ φ.Realize v := by
  unfold toSentence Sentence.Realize Formula.Realize
  exact BoundedFormula.realize_restrictFreeVar v
    fun ⟨a, ha⟩ ↦ False.elim (Finset.notMem_empty a (by rwa [← h]))

/-! #### From named formulas to de Bruijn formulas (schema parameters) -/

/-- The position of the name `a` in the list `names` (the first index `i` with `names i = a`);
names not in the list go to the last position (`bindNames` is only meant for formulas whose
free variables are all listed). -/
def nameIdx {m : ℕ} (names : Fin (m + 1) → String) (a : String) : Fin (m + 1) :=
  ((List.finRange (m + 1)).find? fun i ↦ names i = a).getD (Fin.last m)

/-- `bindNames names φ` is the formula `φ` with its free variable `names i` turned into the
de Bruijn variable `&i` (`i = 0` outermost). Use it to feed a named formula to a schema. -/
def bindNames {m : ℕ} (names : Fin (m + 1) → String) (φ : L.Formula String) :
    L.BoundedFormula Empty (m + 1) :=
  (BoundedFormula.relabel (fun a ↦ Sum.inr (nameIdx names a)) φ :
    L.BoundedFormula Empty (m + 1 + 0))

omit [IsSetLanguage L] in
@[simp]
lemma realize_bindNames {m : ℕ} (names : Fin (m + 1) → String) (φ : L.Formula String)
    (v : Empty → M) (xs : Fin (m + 1) → M) :
    (bindNames names φ).Realize v xs ↔ φ.Realize fun a ↦ xs (nameIdx names a) := by
  rw [bindNames, BoundedFormula.realize_relabel, Formula.Realize]
  refine iff_of_eq (congr_arg₂ _ ?_ (Subsingleton.elim _ _))
  funext a
  simp

/-! #### Guard for `bindNames` (Audit O7, item 6) -/

/-- If the names are pairwise distinct, `nameIdx` finds each name at its own position. -/
lemma nameIdx_names {m : ℕ} {names : Fin (m + 1) → String} (hinj : Function.Injective names)
    (i : Fin (m + 1)) : nameIdx names (names i) = i := by
  have hsome : ((List.finRange (m + 1)).find? fun j ↦ names j = names i).isSome := by
    rw [List.find?_isSome]
    exact ⟨i, List.mem_finRange i, by simp⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.mp hsome
  have hji : names j = names i := by simpa using List.find?_some hj
  rw [nameIdx, hj, Option.getD_some, hinj hji]

omit [IsSetLanguage L] in
/-- Two assignments that agree on the free variables of `φ` realize `φ` alike. -/
lemma realize_congr_of_freeVar {φ : L.Formula String} {v w : String → M}
    (h : ∀ a ∈ φ.freeVarFinset, v a = w a) : φ.Realize v ↔ φ.Realize w := by
  unfold Formula.Realize
  rw [← BoundedFormula.realize_restrictFreeVar (f := Subtype.val) (v := v) v (fun _ ↦ rfl),
    BoundedFormula.realize_restrictFreeVar w fun a ↦ h a.1 a.2]

omit [IsSetLanguage L] in
/-- **Guard for `bindNames`.** If the names are pairwise distinct and every free variable of `φ`
is one of them, then `bindNames names φ` at `xs` means `φ` under any assignment `v` that gives
`names i` the value `xs i`. (Without these two conditions a typo in a name silently changes the
formula: see `nameIdx`.) -/
lemma realize_bindNames_of_injective {m : ℕ} {names : Fin (m + 1) → String}
    (hinj : Function.Injective names) {φ : L.Formula String}
    (hfree : ∀ a ∈ φ.freeVarFinset, a ∈ Set.range names) (xs : Fin (m + 1) → M)
    (v : String → M) (hv : ∀ i, v (names i) = xs i) :
    (bindNames names φ).Realize default xs ↔ φ.Realize v := by
  rw [realize_bindNames]
  refine realize_congr_of_freeVar fun a ha ↦ ?_
  obtain ⟨i, rfl⟩ := hfree a ha
  rw [nameIdx_names hinj, hv]

end Named

end OnbCohen.Forcing
