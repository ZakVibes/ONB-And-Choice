import OnbCohen.Forcing.Language

/-!
# Deep ZF and ZFC, their plain-Lean meaning, and `ZFSet.{0}` as a model

For any set language `L` (`IsSetLanguage L`) this file defines the axioms of ZF as `L`-sentences
and the theories `ZF L` and `ZFC L`. The schemas range over **all** `L`-formulas, so `ZF Lset` is
plain ZF and `ZF (Lset.sum L')` is ZF in the expanded language (`ZF[L⁺]`).

## Shallow twins

For every `L`-structure `M` that interprets `∈` as a relation `r` (`SetStructure L M r`), each
axiom has a lemma `realize_<axiom>` saying `M ⊨ <axiom> ↔ <the same statement in plain Lean about
r>`. An auditor only needs to read the right-hand sides. The named axioms need `[Nonempty M]`
(their twins are proved through a variable assignment).

## Variable conventions of the schemas

A schema instance is given by `k : ℕ` (the number of parameters) and a formula `φ` with no free
variables but with de Bruijn variables (`&i`, `i = 0` first). Its variables are, in order:
* `separation k φ`, `φ : L.BoundedFormula Empty (k + 1)`: `&0, …, &(k-1)` are the parameters
  `w₀ … w_{k-1}` and `&k` is the separated variable `z`. Plain meaning (on `M`):
  `∀ w x, ∃ y, ∀ z, r z y ↔ (r z x ∧ φ(w, z))`, with `φ(w, z) = φ.Realize default (Fin.snoc w z)`.
* `replacement k φ`, `collection k φ`, `φ : L.BoundedFormula Empty (k + 2)`: `&0 … &(k-1)` are the
  parameters `w`, `&k` is the argument `x` and `&(k+1)` is the value `y`;
  `φ(w, x, y) = φ.Realize default (Fin.snoc (Fin.snoc w x) y)`.

## Main results

* `zfset_model_ZFC_of`: for every set language `L` and every `L`-structure on `ZFSet.{0}`
  interpreting `memSymb` as Lean's `∈` (other symbols arbitrary), `ZFSet.{0} ⊨ ZFC L`.
* `zfset_model_ZFC`: `ZFSet.{0} ⊨ ZFC Lset`.
-/

open FirstOrder FirstOrder.Language

universe u v w

namespace OnbCohen.Forcing

open Named

section Axioms

variable (L : FirstOrder.Language.{u, v}) [IsSetLanguage L]

/-! ### The single axioms (written with the named builder) -/

/-- **Extensionality**: sets with the same elements are equal.
`∀ x ∀ y ((∀ z (z ∈ x ↔ z ∈ y)) → x = y)`. -/
def extensionality : L.Sentence :=
  toSentence (∀ₛ "x", ∀ₛ "y", (∀ₛ "z", (("z" ∈ₛ "x").iff ("z" ∈ₛ "y"))) ⟹ ("x" =ₛ "y"))

/-- **Foundation** (regularity): every nonempty set has an `∈`-minimal element.
`∀ x ((∃ y (y ∈ x)) → ∃ y (y ∈ x ∧ ¬ ∃ z (z ∈ y ∧ z ∈ x)))`. -/
def foundation : L.Sentence :=
  toSentence (∀ₛ "x", (∃ₛ "y", ("y" ∈ₛ "x")) ⟹
    (∃ₛ "y", (("y" ∈ₛ "x") ⊓ ∼(∃ₛ "z", (("z" ∈ₛ "y") ⊓ ("z" ∈ₛ "x"))))))

/-- **Pairing** (weak form): any two sets both belong to some set.
`∀ x ∀ y ∃ p (x ∈ p ∧ y ∈ p)`. -/
def pairing : L.Sentence :=
  toSentence (∀ₛ "x", ∀ₛ "y", ∃ₛ "p", (("x" ∈ₛ "p") ⊓ ("y" ∈ₛ "p")))

/-- **Union** (weak form): for every family `F` there is a set `U` containing every element of
every member of `F`. `∀ F ∃ U ∀ Y ∀ x ((x ∈ Y ∧ Y ∈ F) → x ∈ U)`. -/
def union : L.Sentence :=
  toSentence (∀ₛ "F", ∃ₛ "U", ∀ₛ "Y", ∀ₛ "x", ((("x" ∈ₛ "Y") ⊓ ("Y" ∈ₛ "F")) ⟹ ("x" ∈ₛ "U")))

/-- **Power set** (weak form): for every set `x` there is a set `P` containing every subset of
`x`. `∀ x ∃ P ∀ z ((∀ w (w ∈ z → w ∈ x)) → z ∈ P)`. -/
def powerSet : L.Sentence :=
  toSentence (∀ₛ "x", ∃ₛ "P", ∀ₛ "z", ((∀ₛ "w", (("w" ∈ₛ "z") ⟹ ("w" ∈ₛ "x"))) ⟹ ("z" ∈ₛ "P")))

/-- **Infinity**: there is a set `I` that contains an empty set and, with every `y`, contains
the successor `s = y ∪ {y}`.
`∃ I ((∃ e (e ∈ I ∧ ∀ z ¬ z ∈ e)) ∧ ∀ y (y ∈ I → ∃ s (s ∈ I ∧ ∀ z (z ∈ s ↔ (z ∈ y ∨ z = y)))))`. -/
def infinity : L.Sentence :=
  toSentence (∃ₛ "I", ((∃ₛ "e", (("e" ∈ₛ "I") ⊓ (∀ₛ "z", ∼("z" ∈ₛ "e")))) ⊓
    (∀ₛ "y", (("y" ∈ₛ "I") ⟹ (∃ₛ "s", (("s" ∈ₛ "I") ⊓
      (∀ₛ "z", (("z" ∈ₛ "s").iff (("z" ∈ₛ "y") ⊔ ("z" =ₛ "y"))))))))))

/-- **Choice** (choice-set form): every set `F` of nonempty, pairwise disjoint sets has a set `C`
meeting each member of `F` in exactly one element.
`∀ F (((∀ x (x ∈ F → ∃ y (y ∈ x))) ∧ (∀ x ∀ x' (x ∈ F → (x' ∈ F → (¬ x = x' →
¬ ∃ z (z ∈ x ∧ z ∈ x')))))) → ∃ C ∀ x (x ∈ F → ∃ z ((z ∈ x ∧ z ∈ C) ∧
∀ z' ((z' ∈ x ∧ z' ∈ C) → z' = z))))`. -/
def choice : L.Sentence :=
  toSentence (∀ₛ "F",
    (((∀ₛ "x", (("x" ∈ₛ "F") ⟹ (∃ₛ "y", ("y" ∈ₛ "x")))) ⊓
      (∀ₛ "x", ∀ₛ "x'", (("x" ∈ₛ "F") ⟹ (("x'" ∈ₛ "F") ⟹ (∼("x" =ₛ "x'") ⟹
        ∼(∃ₛ "z", (("z" ∈ₛ "x") ⊓ ("z" ∈ₛ "x'")))))))) ⟹
    (∃ₛ "C", ∀ₛ "x", (("x" ∈ₛ "F") ⟹ (∃ₛ "z", ((("z" ∈ₛ "x") ⊓ ("z" ∈ₛ "C")) ⊓
      (∀ₛ "z'", ((("z'" ∈ₛ "x") ⊓ ("z'" ∈ₛ "C")) ⟹ ("z'" =ₛ "z")))))))))

/-! ### The schemas (raw de Bruijn levels) -/

/-- The bound variable with de Bruijn level `i` as a term. -/
abbrev bv {n : ℕ} (i : Fin n) : L.Term (Empty ⊕ Fin n) := Term.var (Sum.inr i)

/-- **Separation schema**, instance for `φ(w₀, …, w_{k-1}, z)` (`&i = wᵢ` for `i < k`,
`&k = z`): `∀ w⃗ ∀ x ∃ y ∀ z (z ∈ y ↔ (z ∈ x ∧ φ(w⃗, z)))`.
In the body (context `k + 3`) the variables are `w⃗, x = &k, y = &(k+1), z = &(k+2)`. -/
def separation (k : ℕ) (φ : L.BoundedFormula Empty (k + 1)) : L.Sentence :=
  BoundedFormula.alls (n := k) <| ∀' ∃' ∀'
    ((Term.mem (bv L (Fin.last (k + 2))) (bv L (Fin.last (k + 1)).castSucc)).iff
      (Term.mem (bv L (Fin.last (k + 2))) (bv L (Fin.last k).castSucc.castSucc) ⊓
        reindex φ (Fin.snoc (α := fun _ ↦ Fin (k + 3))
          (fun i ↦ i.castSucc.castSucc.castSucc) (Fin.last (k + 2)))))

/-- The right-hand side `∃ B ∀ x (x ∈ A → ∃ y (y ∈ B ∧ φ(w⃗, x, y)))` shared by Replacement and
Collection, in the context `w⃗, A` of length `k + 1`. In its body (context `k + 4`) the variables
are `w⃗, A = &k, B = &(k+1), x = &(k+2), y = &(k+3)`. -/
def collectRHS (k : ℕ) (φ : L.BoundedFormula Empty (k + 2)) : L.BoundedFormula Empty (k + 1) :=
  ∃' ∀' (Term.mem (bv L (Fin.last (k + 2))) (bv L (Fin.last k).castSucc.castSucc) ⟹
    ∃' (Term.mem (bv L (Fin.last (k + 3))) (bv L (Fin.last (k + 1)).castSucc.castSucc) ⊓
      reindex φ (Fin.snoc (α := fun _ ↦ Fin (k + 4))
        (Fin.snoc (α := fun _ ↦ Fin (k + 4)) (fun i ↦ i.castSucc.castSucc.castSucc.castSucc)
          (Fin.last (k + 2)).castSucc) (Fin.last (k + 3)))))

/-- **Collection schema**, instance for `φ(w₀, …, w_{k-1}, x, y)` (`&i = wᵢ` for `i < k`,
`&k = x`, `&(k+1) = y`):
`∀ w⃗ ∀ A ((∀ x (x ∈ A → ∃ y φ(w⃗, x, y))) → ∃ B ∀ x (x ∈ A → ∃ y (y ∈ B ∧ φ(w⃗, x, y))))`.
On the left the variables are `w⃗, A = &k, x = &(k+1), y = &(k+2)`. -/
def collection (k : ℕ) (φ : L.BoundedFormula Empty (k + 2)) : L.Sentence :=
  BoundedFormula.alls (n := k) <| ∀'
    ((∀' (Term.mem (bv L (Fin.last (k + 1))) (bv L (Fin.last k).castSucc) ⟹
      ∃' reindex φ (Fin.snoc (α := fun _ ↦ Fin (k + 3))
        (Fin.snoc (α := fun _ ↦ Fin (k + 3)) (fun i ↦ i.castSucc.castSucc.castSucc)
          (Fin.last (k + 1)).castSucc) (Fin.last (k + 2))))) ⟹
      collectRHS L k φ)

/-- **Replacement schema**, instance for `φ(w₀, …, w_{k-1}, x, y)` (same variable order as
Collection): `∀ w⃗ ∀ A ((∀ x (x ∈ A → ∃! y φ(w⃗, x, y))) → ∃ B ∀ x (x ∈ A → ∃ y (y ∈ B ∧
φ(w⃗, x, y))))`, where `∃! y φ(y)` is written out as `∃ y (φ(y) ∧ ∀ y' (φ(y') → y' = y))`.
On the left the variables are `w⃗, A = &k, x = &(k+1), y = &(k+2), y' = &(k+3)`. -/
def replacement (k : ℕ) (φ : L.BoundedFormula Empty (k + 2)) : L.Sentence :=
  BoundedFormula.alls (n := k) <| ∀'
    ((∀' (Term.mem (bv L (Fin.last (k + 1))) (bv L (Fin.last k).castSucc) ⟹
      ∃' (reindex φ (Fin.snoc (α := fun _ ↦ Fin (k + 3))
          (Fin.snoc (α := fun _ ↦ Fin (k + 3)) (fun i ↦ i.castSucc.castSucc.castSucc)
            (Fin.last (k + 1)).castSucc) (Fin.last (k + 2))) ⊓
        ∀' (reindex φ (Fin.snoc (α := fun _ ↦ Fin (k + 4))
            (Fin.snoc (α := fun _ ↦ Fin (k + 4)) (fun i ↦ i.castSucc.castSucc.castSucc.castSucc)
              (Fin.last (k + 1)).castSucc.castSucc) (Fin.last (k + 3))) ⟹
          Term.bdEqual (bv L (Fin.last (k + 3))) (bv L (Fin.last (k + 2)).castSucc))))) ⟹
      collectRHS L k φ)

/-! ### The theories -/

/-- The theory **ZF** in the set language `L`: Extensionality, Foundation, Pairing, Union,
Power set, Infinity, and the Separation, Replacement and Collection schemas for **every**
`L`-formula (with any number of parameters). `ZF Lset` is ordinary ZF; for an expansion `L⁺` of
`Lset`, `ZF L⁺` is ZF with schemas over `L⁺`-formulas. -/
def ZF : L.Theory :=
  {extensionality L, foundation L, pairing L, union L, powerSet L, infinity L} ∪
    Set.range (fun p : Σ k, L.BoundedFormula Empty (k + 1) ↦ separation L p.1 p.2) ∪
    Set.range (fun p : Σ k, L.BoundedFormula Empty (k + 2) ↦ replacement L p.1 p.2) ∪
    Set.range (fun p : Σ k, L.BoundedFormula Empty (k + 2) ↦ collection L p.1 p.2)

/-- The theory **ZFC** in the set language `L`: `ZF L` plus the axiom of choice `choice L`. -/
def ZFC : L.Theory :=
  ZF L ∪ {choice L}

/-- Separation for a *named* formula: `φ` has free variables among the parameter names
`ps 0, …, ps (k-1)` and the separated variable `z` (in this order). The result is the
Separation instance `∀ w⃗ ∀ x ∃ y ∀ z (z ∈ y ↔ (z ∈ x ∧ φ))`. -/
def separationNamed (k : ℕ) (ps : Fin k → String) (z : String) (φ : L.Formula String) :
    L.Sentence :=
  separation L k (bindNames (Fin.snoc (α := fun _ ↦ String) ps z) φ)

/-- Replacement for a named formula with parameter names `ps`, argument `x` and value `y`. -/
def replacementNamed (k : ℕ) (ps : Fin k → String) (x y : String) (φ : L.Formula String) :
    L.Sentence :=
  replacement L k (bindNames (Fin.snoc (α := fun _ ↦ String)
    (Fin.snoc (α := fun _ ↦ String) ps x) y) φ)

/-- Collection for a named formula with parameter names `ps`, argument `x` and value `y`. -/
def collectionNamed (k : ℕ) (ps : Fin k → String) (x y : String) (φ : L.Formula String) :
    L.Sentence :=
  collection L k (bindNames (Fin.snoc (α := fun _ ↦ String)
    (Fin.snoc (α := fun _ ↦ String) ps x) y) φ)

/-- Every Separation instance is an axiom of `ZF L`. -/
theorem separation_mem_ZF (k : ℕ) (φ : L.BoundedFormula Empty (k + 1)) :
    separation L k φ ∈ ZF L :=
  Or.inl (Or.inl (Or.inr ⟨⟨k, φ⟩, rfl⟩))

/-- Every Replacement instance is an axiom of `ZF L`. -/
theorem replacement_mem_ZF (k : ℕ) (φ : L.BoundedFormula Empty (k + 2)) :
    replacement L k φ ∈ ZF L :=
  Or.inl (Or.inr ⟨⟨k, φ⟩, rfl⟩)

/-- Every Collection instance is an axiom of `ZF L`. -/
theorem collection_mem_ZF (k : ℕ) (φ : L.BoundedFormula Empty (k + 2)) :
    collection L k φ ∈ ZF L :=
  Or.inr ⟨⟨k, φ⟩, rfl⟩

/-- Example: Separation for the named formula `z ∈ w` (one parameter `w`) is an axiom of
`ZF Lset`. -/
theorem separationNamed_mem_example :
    separationNamed Lset 1 !["w"] "z" ("z" ∈ₛ "w") ∈ ZF Lset :=
  separation_mem_ZF _ _ _

end Axioms

/-! ### Shallow twins: what each axiom says in plain Lean -/

section Twins

variable {L : FirstOrder.Language.{u, v}} [IsSetLanguage L]
  {M : Type w} [L.Structure M] {r : M → M → Prop} [SetStructure L M r]

/-- Plain meaning of `extensionality`. -/
theorem realize_extensionality [Nonempty M] :
    M ⊨ extensionality L ↔ ∀ x y : M, (∀ z, r z x ↔ r z y) → x = y := by
  rw [extensionality, realize_toSentence _ _ fun _ ↦ Classical.arbitrary M]
  simp

/-- Plain meaning of `foundation`. -/
theorem realize_foundation [Nonempty M] :
    M ⊨ foundation L ↔ ∀ x : M, (∃ y, r y x) → ∃ y, r y x ∧ ¬ ∃ z, r z y ∧ r z x := by
  rw [foundation, realize_toSentence _ _ fun _ ↦ Classical.arbitrary M]
  simp

/-- Plain meaning of `pairing`. -/
theorem realize_pairing [Nonempty M] :
    M ⊨ pairing L ↔ ∀ x y : M, ∃ p, r x p ∧ r y p := by
  rw [pairing, realize_toSentence _ _ fun _ ↦ Classical.arbitrary M]
  simp

/-- Plain meaning of `union`. -/
theorem realize_union [Nonempty M] :
    M ⊨ union L ↔ ∀ F : M, ∃ U, ∀ Y x, r x Y ∧ r Y F → r x U := by
  rw [union, realize_toSentence _ _ fun _ ↦ Classical.arbitrary M]
  simp

/-- Plain meaning of `powerSet`. -/
theorem realize_powerSet [Nonempty M] :
    M ⊨ powerSet L ↔ ∀ x : M, ∃ P, ∀ z, (∀ w, r w z → r w x) → r z P := by
  rw [powerSet, realize_toSentence _ _ fun _ ↦ Classical.arbitrary M]
  simp

/-- Plain meaning of `infinity`. -/
theorem realize_infinity [Nonempty M] :
    M ⊨ infinity L ↔ ∃ I : M, (∃ e, r e I ∧ ∀ z, ¬ r z e) ∧
      ∀ y, r y I → ∃ s, r s I ∧ ∀ z, r z s ↔ r z y ∨ z = y := by
  rw [infinity, realize_toSentence _ _ fun _ ↦ Classical.arbitrary M]
  simp

/-- Plain meaning of `choice`. -/
theorem realize_choice [Nonempty M] :
    M ⊨ choice L ↔ ∀ F : M, ((∀ x, r x F → ∃ y, r y x) ∧
      (∀ x x', r x F → r x' F → x ≠ x' → ¬ ∃ z, r z x ∧ r z x')) →
      ∃ C, ∀ x, r x F → ∃ z, (r z x ∧ r z C) ∧ ∀ z', r z' x ∧ r z' C → z' = z := by
  rw [choice, realize_toSentence _ _ fun _ ↦ Classical.arbitrary M]
  simp

/-- Plain meaning of a Separation instance: for all parameters `w` and every `x` there is `y`
whose elements are exactly the `z ∈ x` with `φ(w, z)`. -/
theorem realize_separation (k : ℕ) (φ : L.BoundedFormula Empty (k + 1)) :
    M ⊨ separation L k φ ↔ ∀ (w : Fin k → M) (x : M), ∃ y : M, ∀ z : M,
      r z y ↔ (r z x ∧ φ.Realize default (Fin.snoc w z)) := by
  rw [separation, Sentence.Realize, BoundedFormula.realize_alls]
  simp [Fin.comp_snoc]
  simp [Function.comp_def]

/-- Plain meaning of a Collection instance. -/
theorem realize_collection (k : ℕ) (φ : L.BoundedFormula Empty (k + 2)) :
    M ⊨ collection L k φ ↔ ∀ (w : Fin k → M) (A : M),
      (∀ x, r x A → ∃ y, φ.Realize default (Fin.snoc (Fin.snoc w x) y)) →
      ∃ B : M, ∀ x, r x A → ∃ y, r y B ∧ φ.Realize default (Fin.snoc (Fin.snoc w x) y) := by
  rw [collection, Sentence.Realize, BoundedFormula.realize_alls]
  simp [collectRHS, Fin.comp_snoc]
  simp [Function.comp_def]

/-- Plain meaning of a Replacement instance (`∃!` written out). -/
theorem realize_replacement (k : ℕ) (φ : L.BoundedFormula Empty (k + 2)) :
    M ⊨ replacement L k φ ↔ ∀ (w : Fin k → M) (A : M),
      (∀ x, r x A → ∃ y, φ.Realize default (Fin.snoc (Fin.snoc w x) y) ∧
        ∀ y', φ.Realize default (Fin.snoc (Fin.snoc w x) y') → y' = y) →
      ∃ B : M, ∀ x, r x A → ∃ y, r y B ∧ φ.Realize default (Fin.snoc (Fin.snoc w x) y) := by
  rw [replacement, Sentence.Realize, BoundedFormula.realize_alls]
  simp [collectRHS, Fin.comp_snoc]
  simp [Function.comp_def]

end Twins

/-! ### `ZFSet.{0}` is a model of ZFC in every set language -/

section ZFSetModel

variable {L : FirstOrder.Language.{u, v}} [IsSetLanguage L] [L.Structure ZFSet.{0}]
  [SetStructure L ZFSet.{0} (· ∈ ·)]

/-- Collection holds in `ZFSet.{0}` for every `L`-formula, whatever the other symbols of `L`
mean: pick a witness for each `x ∈ A` by choice and take the image. -/
theorem zfset_realize_collection (k : ℕ) (φ : L.BoundedFormula Empty (k + 2)) :
    ZFSet.{0} ⊨ collection L k φ := by
  classical
  rw [realize_collection]
  intro w A h
  let f : ZFSet.{0} → ZFSet.{0} := fun x ↦ if hx : x ∈ A then Classical.choose (h x hx) else ∅
  let _ : ZFSet.Definable₁ f := Classical.allZFSetDefinable _
  refine ⟨ZFSet.image f A, fun x hx ↦ ⟨f x, ZFSet.mem_image.2 ⟨x, hx, rfl⟩, ?_⟩⟩
  simp only [f, hx, ↓reduceDIte]
  exact Classical.choose_spec (h x hx)

/-- Replacement holds in `ZFSet.{0}` for every `L`-formula (it follows from Collection). -/
theorem zfset_realize_replacement (k : ℕ) (φ : L.BoundedFormula Empty (k + 2)) :
    ZFSet.{0} ⊨ replacement L k φ := by
  rw [realize_replacement]
  intro w A h
  have := (realize_collection (M := ZFSet.{0}) k φ).1 (zfset_realize_collection k φ) w A
  exact this fun x hx ↦ (h x hx).imp fun _ hy ↦ hy.1

/-- Separation holds in `ZFSet.{0}` for every `L`-formula, by `ZFSet.sep`. -/
theorem zfset_realize_separation (k : ℕ) (φ : L.BoundedFormula Empty (k + 1)) :
    ZFSet.{0} ⊨ separation L k φ := by
  rw [realize_separation]
  intro w x
  exact ⟨ZFSet.sep _ x, fun z ↦ ZFSet.mem_sep⟩

/-- **Main theorem.** For every set language `L` and every `L`-structure on `ZFSet.{0}` that
interprets `memSymb` as Lean's `∈` (all other symbols may be arbitrary Lean relations and
functions), `ZFSet.{0}` is a model of `ZFC L`, schemas over all `L`-formulas included. -/
theorem zfset_model_ZFC_of : ZFSet.{0} ⊨ ZFC L := by
  rw [Theory.model_iff]
  rintro σ ((((hσ | ⟨⟨k, φ⟩, rfl⟩) | ⟨⟨k, φ⟩, rfl⟩) | ⟨⟨k, φ⟩, rfl⟩) | hσ)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [realize_extensionality]
      exact fun x y h ↦ ZFSet.ext h
    · rw [realize_foundation]
      rintro x ⟨y, hy⟩
      obtain ⟨m, hm, hmin⟩ := ZFSet.mem_wf.has_min {y | y ∈ x} ⟨y, hy⟩
      exact ⟨m, hm, fun ⟨z, hzm, hzx⟩ ↦ hmin z hzx hzm⟩
    · rw [realize_pairing]
      exact fun x y ↦ ⟨{x, y}, by simp, by simp⟩
    · rw [realize_union]
      exact fun F ↦ ⟨ZFSet.sUnion F, fun Y x h ↦ ZFSet.mem_sUnion_of_mem h.1 h.2⟩
    · rw [realize_powerSet]
      exact fun x ↦ ⟨ZFSet.powerset x, fun z hz ↦ ZFSet.mem_powerset.2 fun w hw ↦ hz w hw⟩
    · rw [realize_infinity]
      refine ⟨ZFSet.omega, ⟨∅, ZFSet.omega_zero, fun z ↦ ZFSet.notMem_empty z⟩,
        fun y hy ↦ ⟨insert y y, ZFSet.omega_succ hy, fun z ↦ ?_⟩⟩
      rw [ZFSet.mem_insert_iff, or_comm]
  · exact zfset_realize_separation k φ
  · exact zfset_realize_replacement k φ
  · exact zfset_realize_collection k φ
  · rw [Set.mem_singleton_iff] at hσ
    subst hσ
    rw [realize_choice]
    rintro F ⟨hne, hdisj⟩
    let c : ZFSet.{0} → ZFSet.{0} := fun x ↦ Classical.epsilon fun y ↦ y ∈ x
    let _ : ZFSet.Definable₁ c := Classical.allZFSetDefinable _
    have hc : ∀ x ∈ F, c x ∈ x := fun x hx ↦ Classical.epsilon_spec (hne x hx)
    refine ⟨ZFSet.image c F, fun x hx ↦ ⟨c x, ⟨hc x hx, ZFSet.mem_image.2 ⟨x, hx, rfl⟩⟩, ?_⟩⟩
    rintro z' ⟨hz'x, hz'C⟩
    obtain ⟨x', hx', rfl⟩ := ZFSet.mem_image.1 hz'C
    by_cases hxx : x = x'
    · rw [hxx]
    · exact (hdisj x x' hx hx' hxx ⟨c x', hz'x, hc x' hx'⟩).elim

/-- `ZFSet.{0}` is a model of `ZF L` (see `zfset_model_ZFC_of`). -/
theorem zfset_model_ZF_of : ZFSet.{0} ⊨ ZF L :=
  Theory.Model.mono zfset_model_ZFC_of Set.subset_union_left

end ZFSetModel

/-- **Main theorem.** `ZFSet.{0}` (Lean's model of set theory) is a model of `ZFC` in the plain
language of set theory. -/
theorem zfset_model_ZFC : ZFSet.{0} ⊨ ZFC Lset :=
  zfset_model_ZFC_of

/-- `ZFSet.{0}` is a model of `ZF` in the plain language of set theory. -/
theorem zfset_model_ZF : ZFSet.{0} ⊨ ZF Lset :=
  zfset_model_ZF_of

/-- The helper `separationNamed` gives the expected axiom: Separation for the named formula
`z ∈ w` says that for all `w, x` the set `{z ∈ x | z ∈ w}` exists. -/
theorem realize_separationNamed_example {M : Type w} [Lset.Structure M] {r : M → M → Prop}
    [SetStructure Lset M r] :
    M ⊨ separationNamed Lset 1 !["w"] "z" ("z" ∈ₛ "w") ↔
      ∀ w x : M, ∃ y : M, ∀ z : M, r z y ↔ (r z x ∧ r z w) := by
  rw [separationNamed, realize_separation]
  have h₁ : nameIdx (Fin.snoc (α := fun _ ↦ String) !["w"] "z") "z" = 1 := by decide
  have h₂ : nameIdx (Fin.snoc (α := fun _ ↦ String) !["w"] "z") "w" = 0 := by decide
  simp only [realize_bindNames, realize_memF, h₁, h₂]
  constructor
  · intro h w x
    simpa [Fin.snoc] using h ![w] x
  · intro h w x
    simpa [Fin.snoc] using h (w 0) x

end OnbCohen.Forcing
