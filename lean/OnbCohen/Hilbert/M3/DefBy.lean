import OnbCohen.Hilbert.FmlBuilders

/-!
# The explicit-formula definability calculus `DefBy` (M3, Push 32, part 1)

Design `m3-design.md` §2 with audit O16's amendment E2 (§10). Milestone M3 needs one closed
`Lset`-sentence whose meaning is proved **uniformly in `N`**. `NDef` (`Hilbert/NDef.lean`) hides
its formula behind `∃ φ` and cannot give that; here the formula is an explicit argument.

**Shape.** `DefBy N φ R` says: for every tuple `xs` from `N`, the formula
`φ : Lset.BoundedFormula Empty k` holds in `(N, ∈)` at `xs` exactly when `R` holds of the values
of `xs`, read **backwards**: `R`'s variable `i` is the formula's variable `rev i`, so the newest
bound variable is `R`'s variable `0` (`Matrix.vecCons`), as in de Bruijn notation (the `p = 0`
case of `NDef`). `DefByOn N C φ R` is the same for the tuples satisfying a guard `C` only (for
builders whose meaning needs `IsCut`, `IsCpx`, `IsIPS N h` or `w = ω`).

Quantifiers range over `N` (`∃ x ∈ N`); relations are only compared on tuples from `N`.

## Main definitions
* `DefBy N φ R`, `DefByOn N C φ R`.

## Main results
* Guarded calculus: `DefByOn.of_iff`, `mono`, `top`, `bot`, `and`, `not`, `imp`, `or`, `iff`,
  `and_of`, `imp_of` (the second meaning only needed where the first holds), `ex`, `all`
  (guard preserved), `ex_of`, `all_of` (`∃ x (D ∧ R)`, `∀ x (D → R)`, the meaning of `R` only
  needed where `D` holds), `atomOn`, `subst`; `DefByOn.toDefBy`, `DefBy.defByOn`.
* Unguarded calculus: `DefBy.of_iff`, `top`, `bot`, `and`, `not`, `imp`, `or`, `iff`, `ex`,
  `all`, `atom` (`reindex φ₀ (Fin.rev ∘ ρ)` for a forward-ordered formula `φ₀`), `subst`
  (`reindex φ (Fin.rev ∘ ρ ∘ Fin.rev)`).
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen

/-- **Explicit `N`-definability.** The formula `φ` (in `k` free variables, no parameters) defines
the relation `R` on `N`: free variable `i` of `R` is the formula's variable `rev i`, and the
quantifiers of `φ` range over `N`. -/
def DefBy (N : ZFSet.{0}) {k : ℕ} (φ : Lset.BoundedFormula Empty k)
    (R : (Fin k → ZFSet.{0}) → Prop) : Prop :=
  ∀ xs : Fin k → {x // x ∈ N}, (letI := setStr N; φ.Realize default xs) ↔
    R (fun i ↦ (xs (Fin.rev i)).1)

/-- **Guarded explicit `N`-definability.** As `DefBy`, for the tuples from `N` whose values
satisfy the guard `C` (same variable order as `R`). -/
def DefByOn (N : ZFSet.{0}) {k : ℕ} (C : (Fin k → ZFSet.{0}) → Prop)
    (φ : Lset.BoundedFormula Empty k) (R : (Fin k → ZFSet.{0}) → Prop) : Prop :=
  ∀ xs : Fin k → {x // x ∈ N}, C (fun i ↦ (xs (Fin.rev i)).1) →
    ((letI := setStr N; φ.Realize default xs) ↔ R (fun i ↦ (xs (Fin.rev i)).1))

variable {N : ZFSet.{0}}

/-- Reading a `Fin.snoc` backwards puts the new value in front. -/
theorem DefBy.rev_snoc {n : ℕ} (xs : Fin n → {x // x ∈ N}) (a : {x // x ∈ N}) :
    (fun i : Fin (n + 1) ↦ (Fin.snoc (α := fun _ ↦ {x // x ∈ N}) xs a (Fin.rev i)).1) =
      Matrix.vecCons a.1 fun i ↦ (xs (Fin.rev i)).1 := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp
  · simp [Fin.rev_succ]

/-! ### The guarded calculus -/

namespace DefByOn

variable {k : ℕ} {C C' : (Fin k → ZFSet.{0}) → Prop} {φ ψ : Lset.BoundedFormula Empty k}
  {R R' : (Fin k → ZFSet.{0}) → Prop}

/-- Change the relation on guarded tuples from `N`. -/
theorem of_iff (h : DefByOn N C φ R)
    (h' : ∀ v : Fin k → ZFSet.{0}, (∀ i, v i ∈ N) → C v → (R v ↔ R' v)) :
    DefByOn N C φ R' :=
  fun xs hC ↦ (h xs hC).trans (h' _ (fun i ↦ (xs (Fin.rev i)).2) hC)

/-- Strengthen the guard. -/
theorem mono (h : DefByOn N C φ R) (hC : ∀ v : Fin k → ZFSet.{0}, (∀ i, v i ∈ N) → C' v → C v) :
    DefByOn N C' φ R :=
  fun xs hC' ↦ h xs (hC _ (fun i ↦ (xs (Fin.rev i)).2) hC')

/-- Drop a guard that holds on all tuples from `N`. -/
theorem toDefBy (h : DefByOn N C φ R) (hC : ∀ v : Fin k → ZFSet.{0}, (∀ i, v i ∈ N) → C v) :
    DefBy N φ R :=
  fun xs ↦ h xs (hC _ fun i ↦ (xs (Fin.rev i)).2)

/-- `⊤` means `True`. -/
theorem top : DefByOn N C (⊤ : Lset.BoundedFormula Empty k) fun _ ↦ True :=
  fun _ _ ↦ by simp

/-- `⊥` means `False`. -/
theorem bot : DefByOn N C (⊥ : Lset.BoundedFormula Empty k) fun _ ↦ False :=
  fun _ _ ↦ by simp

/-- `φ ⊓ ψ` means `R ∧ R'`. -/
theorem and (h₁ : DefByOn N C φ R) (h₂ : DefByOn N C ψ R') :
    DefByOn N C (φ ⊓ ψ) fun v ↦ R v ∧ R' v :=
  fun xs hC ↦ by simp only [BoundedFormula.realize_inf, h₁ xs hC, h₂ xs hC]

/-- `∼φ` means `¬ R`. -/
theorem not (h : DefByOn N C φ R) : DefByOn N C (∼φ) fun v ↦ ¬ R v :=
  fun xs hC ↦ by simp only [BoundedFormula.realize_not, h xs hC]

/-- `φ ⟹ ψ` means `R → R'`. -/
theorem imp (h₁ : DefByOn N C φ R) (h₂ : DefByOn N C ψ R') :
    DefByOn N C (φ.imp ψ) fun v ↦ R v → R' v :=
  fun xs hC ↦ by simp only [BoundedFormula.realize_imp, h₁ xs hC, h₂ xs hC]

/-- `φ ⊔ ψ` means `R ∨ R'`. -/
theorem or (h₁ : DefByOn N C φ R) (h₂ : DefByOn N C ψ R') :
    DefByOn N C (φ ⊔ ψ) fun v ↦ R v ∨ R' v :=
  fun xs hC ↦ by simp only [BoundedFormula.realize_sup, h₁ xs hC, h₂ xs hC]

/-- `φ ⇔ ψ` means `R ↔ R'`. -/
theorem iff (h₁ : DefByOn N C φ R) (h₂ : DefByOn N C ψ R') :
    DefByOn N C (φ.iff ψ) fun v ↦ (R v ↔ R' v) :=
  fun xs hC ↦ by simp only [BoundedFormula.realize_iff, h₁ xs hC, h₂ xs hC]

/-- `φ ⊓ ψ` means `R ∧ R'`, where the meaning of `ψ` is only needed where `R` holds. -/
theorem and_of (h₁ : DefByOn N C φ R) (h₂ : DefByOn N (fun v ↦ C v ∧ R v) ψ R') :
    DefByOn N C (φ ⊓ ψ) fun v ↦ R v ∧ R' v := by
  intro xs hC
  let := setStr N
  rw [BoundedFormula.realize_inf, h₁ xs hC]
  exact and_congr_right fun hR ↦ h₂ xs ⟨hC, hR⟩

/-- `φ ⟹ ψ` means `R → R'`, where the meaning of `ψ` is only needed where `R` holds. -/
theorem imp_of (h₁ : DefByOn N C φ R) (h₂ : DefByOn N (fun v ↦ C v ∧ R v) ψ R') :
    DefByOn N C (φ.imp ψ) fun v ↦ R v → R' v := by
  intro xs hC
  let := setStr N
  rw [BoundedFormula.realize_imp, h₁ xs hC]
  exact imp_congr_right fun hR ↦ h₂ xs ⟨hC, hR⟩

/-- **`∃ x ∈ N`**, binding `R`'s variable `0`; the guard of the body must follow from the outer
guard for every new value `x ∈ N`. -/
theorem ex {C' : (Fin (k + 1) → ZFSet.{0}) → Prop} {φ : Lset.BoundedFormula Empty (k + 1)}
    {R : (Fin (k + 1) → ZFSet.{0}) → Prop} (h : DefByOn N C' φ R)
    (hC : ∀ x ∈ N, ∀ v : Fin k → ZFSet.{0}, C v → C' (Matrix.vecCons x v)) :
    DefByOn N C (∃' φ) fun v ↦ ∃ x ∈ N, R (Matrix.vecCons x v) := by
  intro xs hxs
  let := setStr N
  have key : ∀ a : {x // x ∈ N}, φ.Realize default (Fin.snoc xs a) ↔
      R (Matrix.vecCons a.1 fun i ↦ (xs (Fin.rev i)).1) := fun a ↦ by
    rw [h _ (by rw [DefBy.rev_snoc]; exact hC _ a.2 _ hxs), DefBy.rev_snoc]
  rw [BoundedFormula.realize_ex]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a.1, a.2, (key a).1 ha⟩, fun ⟨x, hx, hR⟩ ↦ ⟨⟨x, hx⟩, (key ⟨x, hx⟩).2 hR⟩⟩

/-- **`∀ x ∈ N`**, binding `R`'s variable `0` (guard as in `ex`). -/
theorem all {C' : (Fin (k + 1) → ZFSet.{0}) → Prop} {φ : Lset.BoundedFormula Empty (k + 1)}
    {R : (Fin (k + 1) → ZFSet.{0}) → Prop} (h : DefByOn N C' φ R)
    (hC : ∀ x ∈ N, ∀ v : Fin k → ZFSet.{0}, C v → C' (Matrix.vecCons x v)) :
    DefByOn N C (∀' φ) fun v ↦ ∀ x ∈ N, R (Matrix.vecCons x v) := by
  intro xs hxs
  let := setStr N
  have key : ∀ a : {x // x ∈ N}, φ.Realize default (Fin.snoc xs a) ↔
      R (Matrix.vecCons a.1 fun i ↦ (xs (Fin.rev i)).1) := fun a ↦ by
    rw [h _ (by rw [DefBy.rev_snoc]; exact hC _ a.2 _ hxs), DefBy.rev_snoc]
  rw [BoundedFormula.realize_all]
  exact ⟨fun ha x hx ↦ (key ⟨x, hx⟩).1 (ha ⟨x, hx⟩), fun hR a ↦ (key a).2 (hR a.1 a.2)⟩

/-- **Guarded `∃`**: `∃' (θ ⊓ φ)` means `∃ x ∈ N, D ∧ R`, where `θ` defines `D` and the meaning
`R` of `φ` is only needed where `D` holds. -/
theorem ex_of {θ φ : Lset.BoundedFormula Empty (k + 1)} {D R : (Fin (k + 1) → ZFSet.{0}) → Prop}
    (hD : DefByOn N (fun u ↦ C (Matrix.vecTail u)) θ D)
    (h : DefByOn N (fun u ↦ C (Matrix.vecTail u) ∧ D u) φ R) :
    DefByOn N C (∃' (θ ⊓ φ)) fun v ↦ ∃ x ∈ N, D (Matrix.vecCons x v) ∧ R (Matrix.vecCons x v) :=
  (hD.and_of h).ex fun _ _ _ hC ↦ by simpa using hC

/-- **Guarded `∀`**: `∀' (θ ⟹ φ)` means `∀ x ∈ N, D → R`, where `θ` defines `D` and the meaning
`R` of `φ` is only needed where `D` holds. -/
theorem all_of {θ φ : Lset.BoundedFormula Empty (k + 1)} {D R : (Fin (k + 1) → ZFSet.{0}) → Prop}
    (hD : DefByOn N (fun u ↦ C (Matrix.vecTail u)) θ D)
    (h : DefByOn N (fun u ↦ C (Matrix.vecTail u) ∧ D u) φ R) :
    DefByOn N C (∀' (θ.imp φ)) fun v ↦ ∀ x ∈ N, D (Matrix.vecCons x v) → R (Matrix.vecCons x v) :=
  (hD.imp_of h).all fun _ _ _ hC ↦ by simpa using hC

/-- **Guarded atoms.** A formula `φ₀` in `m` variables, read **forwards** (variable `j` of `φ₀`
has value `ys j`), with meaning `P` under the guard `G`; its variables placed on `R`'s variables
by `ρ`. The formula is `reindex φ₀ (Fin.rev ∘ ρ)`. -/
theorem atomOn {m : ℕ} (φ₀ : Lset.BoundedFormula Empty m) (G P : (Fin m → ZFSet.{0}) → Prop)
    (hP : ∀ ys : Fin m → {x // x ∈ N}, G (fun j ↦ (ys j).1) →
      ((letI := setStr N; φ₀.Realize default ys) ↔ P fun j ↦ (ys j).1))
    (ρ : Fin m → Fin k) :
    DefByOn N (fun v ↦ G fun j ↦ v (ρ j)) (reindex φ₀ (Fin.rev ∘ ρ)) fun v ↦ P fun j ↦ v (ρ j) :=
  fun xs hC ↦ by
    let := setStr N
    rw [realize_reindex]
    exact hP _ hC

/-- **Substitution**: the variables of `R` placed on the variables of a context of length `k` by
`ρ`. The formula is `reindex φ (Fin.rev ∘ ρ ∘ Fin.rev)`. -/
theorem subst {m : ℕ} {C : (Fin m → ZFSet.{0}) → Prop} {φ : Lset.BoundedFormula Empty m}
    {R : (Fin m → ZFSet.{0}) → Prop} (h : DefByOn N C φ R) (ρ : Fin m → Fin k) :
    DefByOn N (fun v ↦ C fun j ↦ v (ρ j)) (reindex φ (Fin.rev ∘ ρ ∘ Fin.rev))
      fun v ↦ R fun j ↦ v (ρ j) := by
  intro xs hC
  let := setStr N
  rw [realize_reindex, h _ (by simpa [Function.comp_def, Fin.rev_rev] using hC)]
  simp [Function.comp_def, Fin.rev_rev]

/-- Bind an existential variable while retaining a guard on the original variables. -/
theorem ex_tail {φ : Lset.BoundedFormula Empty (k + 1)}
    {R : (Fin (k + 1) → ZFSet.{0}) → Prop}
    (h : DefByOn N (C ∘ Matrix.vecTail) φ R) :
    DefByOn N C (∃' φ) fun v ↦ ∃ x ∈ N, R (Matrix.vecCons x v) :=
  h.ex fun _ _ _ hC ↦ hC

/-- Bind a universal variable while retaining a guard on the original variables. -/
theorem all_tail {φ : Lset.BoundedFormula Empty (k + 1)}
    {R : (Fin (k + 1) → ZFSet.{0}) → Prop}
    (h : DefByOn N (C ∘ Matrix.vecTail) φ R) :
    DefByOn N C (∀' φ) fun v ↦ ∀ x ∈ N, R (Matrix.vecCons x v) :=
  h.all fun _ _ _ hC ↦ hC

/-- Substitute variables and express the omega guard directly at its new index. -/
theorem substW {m : ℕ} {φ : Lset.BoundedFormula Empty (m + 1)}
    {R : (Fin (m + 1) → ZFSet.{0}) → Prop}
    (h : DefByOn N (fun v ↦ v 0 = ZFSet.omega) φ R) (ρ : Fin (m + 1) → Fin k) :
    DefByOn N (fun v ↦ v (ρ 0) = ZFSet.omega) (reindex φ (Fin.rev ∘ ρ ∘ Fin.rev))
      fun v ↦ R fun j ↦ v (ρ j) :=
  (h.subst ρ).mono fun _ _ hC ↦ hC

end DefByOn

/-! ### The unguarded calculus -/

namespace DefBy

variable {k : ℕ} {φ ψ : Lset.BoundedFormula Empty k} {R R' : (Fin k → ZFSet.{0}) → Prop}

/-- A definition is a guarded definition for any guard. -/
theorem defByOn (h : DefBy N φ R) (C : (Fin k → ZFSet.{0}) → Prop) : DefByOn N C φ R :=
  fun xs _ ↦ h xs

theorem iff_defByOn : DefBy N φ R ↔ DefByOn N (fun _ ↦ True) φ R :=
  ⟨fun h ↦ h.defByOn _, fun h ↦ h.toDefBy fun _ _ ↦ trivial⟩

/-- Change the relation on tuples from `N`. -/
theorem of_iff (h : DefBy N φ R) (h' : ∀ v : Fin k → ZFSet.{0}, (∀ i, v i ∈ N) → (R v ↔ R' v)) :
    DefBy N φ R' :=
  fun xs ↦ (h xs).trans (h' _ fun i ↦ (xs (Fin.rev i)).2)

/-- `⊤` means `True`. -/
theorem top : DefBy N (⊤ : Lset.BoundedFormula Empty k) fun _ ↦ True :=
  fun _ ↦ by simp

/-- `⊥` means `False`. -/
theorem bot : DefBy N (⊥ : Lset.BoundedFormula Empty k) fun _ ↦ False :=
  fun _ ↦ by simp

/-- `φ ⊓ ψ` means `R ∧ R'`. -/
theorem and (h₁ : DefBy N φ R) (h₂ : DefBy N ψ R') : DefBy N (φ ⊓ ψ) fun v ↦ R v ∧ R' v :=
  fun xs ↦ by simp only [BoundedFormula.realize_inf, h₁ xs, h₂ xs]

/-- `∼φ` means `¬ R`. -/
theorem not (h : DefBy N φ R) : DefBy N (∼φ) fun v ↦ ¬ R v :=
  fun xs ↦ by simp only [BoundedFormula.realize_not, h xs]

/-- `φ ⟹ ψ` means `R → R'`. -/
theorem imp (h₁ : DefBy N φ R) (h₂ : DefBy N ψ R') : DefBy N (φ.imp ψ) fun v ↦ R v → R' v :=
  fun xs ↦ by simp only [BoundedFormula.realize_imp, h₁ xs, h₂ xs]

/-- `φ ⊔ ψ` means `R ∨ R'`. -/
theorem or (h₁ : DefBy N φ R) (h₂ : DefBy N ψ R') : DefBy N (φ ⊔ ψ) fun v ↦ R v ∨ R' v :=
  fun xs ↦ by simp only [BoundedFormula.realize_sup, h₁ xs, h₂ xs]

/-- `φ ⇔ ψ` means `R ↔ R'`. -/
theorem iff (h₁ : DefBy N φ R) (h₂ : DefBy N ψ R') :
    DefBy N (φ.iff ψ) fun v ↦ (R v ↔ R' v) :=
  fun xs ↦ by simp only [BoundedFormula.realize_iff, h₁ xs, h₂ xs]

/-- **`∃ x ∈ N`**, binding `R`'s variable `0`. -/
theorem ex {φ : Lset.BoundedFormula Empty (k + 1)} {R : (Fin (k + 1) → ZFSet.{0}) → Prop}
    (h : DefBy N φ R) : DefBy N (∃' φ) fun v ↦ ∃ x ∈ N, R (Matrix.vecCons x v) :=
  ((h.defByOn fun _ ↦ True).ex (C := fun _ ↦ True) fun _ _ _ _ ↦ trivial).toDefBy
    fun _ _ ↦ trivial

/-- **`∀ x ∈ N`**, binding `R`'s variable `0`. -/
theorem all {φ : Lset.BoundedFormula Empty (k + 1)} {R : (Fin (k + 1) → ZFSet.{0}) → Prop}
    (h : DefBy N φ R) : DefBy N (∀' φ) fun v ↦ ∀ x ∈ N, R (Matrix.vecCons x v) :=
  ((h.defByOn fun _ ↦ True).all (C := fun _ ↦ True) fun _ _ _ _ ↦ trivial).toDefBy
    fun _ _ ↦ trivial

/-- **Atoms.** A formula `φ₀` in `m` variables, read **forwards** (variable `j` of `φ₀` has
value `ys j`), with meaning `P`; its variables placed on `R`'s variables by `ρ`. The formula is
`reindex φ₀ (Fin.rev ∘ ρ)`. -/
theorem atom {m : ℕ} (φ₀ : Lset.BoundedFormula Empty m) (P : (Fin m → ZFSet.{0}) → Prop)
    (hP : ∀ ys : Fin m → {x // x ∈ N}, (letI := setStr N; φ₀.Realize default ys) ↔
      P fun j ↦ (ys j).1)
    (ρ : Fin m → Fin k) :
    DefBy N (reindex φ₀ (Fin.rev ∘ ρ)) fun v ↦ P fun j ↦ v (ρ j) :=
  (DefByOn.atomOn (k := k) φ₀ (fun _ ↦ True) P (fun ys _ ↦ hP ys) ρ).toDefBy fun _ _ ↦ trivial

/-- **Substitution**: the variables of `R` placed on the variables of a context of length `k` by
`ρ`. The formula is `reindex φ (Fin.rev ∘ ρ ∘ Fin.rev)`. -/
theorem subst {m : ℕ} {φ : Lset.BoundedFormula Empty m} {R : (Fin m → ZFSet.{0}) → Prop}
    (h : DefBy N φ R) (ρ : Fin m → Fin k) :
    DefBy N (reindex φ (Fin.rev ∘ ρ ∘ Fin.rev)) fun v ↦ R fun j ↦ v (ρ j) :=
  ((h.defByOn fun _ ↦ True).subst ρ).toDefBy fun _ _ ↦ trivial

end DefBy

end OnbCohen.Hilbert
