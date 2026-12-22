import OnbCohen.Hilbert.CoreInstance
import OnbCohen.Hilbert.FmlTranslate
import OnbCohen.Hilbert.FmlBuilders
import OnbCohen.Forcing.Definability
import OnbCohen.Forcing.ModelZF

/-!
# A definability calculus over a transitive set (Stage 4, Push 28b, part 1)

Push 28b needs many relations on Cohen's `N` that are defined *in `N`* by set-theoretic formulas
(the lex enumeration, `S_e`, `L_e`, `Q_e`, the well-order, the family of pieces). Instead of
writing each deep `Lset`-formula by hand and proving a separate decoding lemma for it, this file
proves that the class of `N`-definable relations is closed under the logical operations. A
relation built from these combinators is then definable *by construction*, and its meaning is
the Lean predicate itself.

**Shape.** `NDef ps k R` says: some formula `φ : Lset.BoundedFormula Empty (p + k)` holds in
`(N, ∈)` at `Fin.append ps xs` exactly when `R` holds of the values of `xs`. The first `p`
variables are *parameters* with fixed values `ps` (for Cohen's `N`: the space `h`, `ω`, `Ev`, …);
the relation `R` mentions them as Lean constants. The free variables are numbered *backwards*
(`R`'s variable `i` is the formula's variable `rev i`), so the newest quantified variable is `R`'s
variable `0` (`Matrix.vecCons`), as in de Bruijn notation; `simp` evaluates `![x, …] i`.

Quantifiers range over `N` (`∃ x ∈ N`); relations are only compared on tuples from `N` (`of_iff`).

## Main results
* `NDef.atom`: any formula with a known meaning, its variables placed on parameters or free
  variables; `NDef.subst`: renaming free variables.
* `NDef.and`, `not`, `or`, `imp`, `iff`, `exN`, `allN`, `of_iff`; atoms `NDef.mem`, `NDef.eq`,
  `NDef.isPair`, `NDef.pairIn`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen

/-- `‖j x - j y‖ < 1/(m + 1)` for `n = m ∈ ω` (with `x, y ∈ X`). -/
def DistLtZ {N h : ZFSet.{0}} (hh : IsIPS N h) (x y n : ZFSet.{0}) : Prop :=
  ∃ (hx : x ∈ ipsX h) (hy : y ∈ ipsX h) (m : ℕ), n = natZ m ∧
    ‖embed hh ⟨x, hx⟩ - embed hh ⟨y, hy⟩‖ < 1 / ((m : ℝ) + 1)

section NDef

variable {N : ZFSet.{0}} {p : ℕ} (ps : Fin p → {x // x ∈ N})

/-- Where a variable of an atom sits: a parameter (`inl`) or a free variable (`inr`); its
position among the `p + k` variables of the formula. -/
def slot {k : ℕ} : Fin p ⊕ Fin k → Fin (p + k)
  | .inl c => Fin.castAdd k c
  | .inr i => Fin.natAdd p (Fin.rev i)

/-- The value of a slot: the parameter value, or the free variable's value. -/
def slotVal {k : ℕ} (v : Fin k → ZFSet.{0}) : Fin p ⊕ Fin k → ZFSet.{0} :=
  Sum.elim (fun c ↦ (ps c).1) v

@[simp] theorem slotVal_inl {k : ℕ} (v : Fin k → ZFSet.{0}) (c : Fin p) :
    slotVal ps v (.inl c) = (ps c).1 := rfl

@[simp] theorem slotVal_inr {k : ℕ} (v : Fin k → ZFSet.{0}) (i : Fin k) :
    slotVal ps v (.inr i) = v i := rfl

/-- A slot seen under one more bound variable. -/
def sh {k : ℕ} : Fin p ⊕ Fin k → Fin p ⊕ Fin (k + 1) := Sum.map id Fin.succ

@[simp] theorem slotVal_sh {k : ℕ} (v : Fin k → ZFSet.{0}) (x : ZFSet.{0}) (s : Fin p ⊕ Fin k) :
    slotVal ps (Matrix.vecCons x v) (sh s) = slotVal ps v s := by
  cases s <;> simp [sh, slotVal]

theorem append_slot {k : ℕ} (xs : Fin k → {x // x ∈ N}) (s : Fin p ⊕ Fin k) :
    (Fin.append ps xs (slot s)).1 = slotVal ps (fun i ↦ (xs (Fin.rev i)).1) s := by
  cases s with
  | inl c => simp [slot, slotVal]
  | inr i => simp [slot, slotVal]

/-- **`N`-definability with parameters `ps`.** Free variable `i` of `R` is the formula's variable
`p + rev i`; quantifiers of the formula range over `N`. -/
def NDef (k : ℕ) (R : (Fin k → ZFSet.{0}) → Prop) : Prop :=
  ∃ φ : Lset.BoundedFormula Empty (p + k), ∀ xs : Fin k → {x // x ∈ N},
    (letI := setStr N; φ.Realize default (Fin.append ps xs)) ↔ R fun i ↦ (xs (Fin.rev i)).1

variable {ps}

namespace NDef

variable {k : ℕ} {R R' : (Fin k → ZFSet.{0}) → Prop}

/-- Change the relation on tuples from `N`. -/
theorem of_iff (h : NDef ps k R) (h' : ∀ v : Fin k → ZFSet.{0}, (∀ i, v i ∈ N) → (R v ↔ R' v)) :
    NDef ps k R' := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, fun xs ↦ (hφ xs).trans (h' _ fun i ↦ (xs (Fin.rev i)).2)⟩

variable (ps) in
/-- **Atoms.** A formula `φ₀` in `m` variables with known meaning `P`, its variables placed on
parameters or free variables by `ρ`. -/
theorem atom {m : ℕ} (φ₀ : Lset.BoundedFormula Empty m) (P : (Fin m → ZFSet.{0}) → Prop)
    (hP : ∀ ys : Fin m → {x // x ∈ N}, (letI := setStr N; φ₀.Realize default ys) ↔
      P fun j ↦ (ys j).1)
    (ρ : Fin m → Fin p ⊕ Fin k) :
    NDef ps k fun v ↦ P fun j ↦ slotVal ps v (ρ j) := by
  refine ⟨reindex φ₀ (slot ∘ ρ), fun xs ↦ ?_⟩
  let := setStr N
  rw [realize_reindex, hP]
  simp only [Function.comp_apply, append_slot]

variable (ps) in
/-- **Guarded atoms**: as `atom`, when the meaning `P` of `φ₀` is only known under a guard `C`
(e.g. "variable `0` is the space `h`") that the placement `ρ` always satisfies. -/
theorem atomOn {m : ℕ} (φ₀ : Lset.BoundedFormula Empty m) (C P : (Fin m → ZFSet.{0}) → Prop)
    (hP : ∀ ys : Fin m → {x // x ∈ N}, C (fun j ↦ (ys j).1) →
      ((letI := setStr N; φ₀.Realize default ys) ↔ P fun j ↦ (ys j).1))
    (ρ : Fin m → Fin p ⊕ Fin k) (hC : ∀ v : Fin k → ZFSet.{0}, C fun j ↦ slotVal ps v (ρ j)) :
    NDef ps k fun v ↦ P fun j ↦ slotVal ps v (ρ j) := by
  refine ⟨reindex φ₀ (slot ∘ ρ), fun xs ↦ ?_⟩
  let := setStr N
  have hC' := hC fun i ↦ (xs (Fin.rev i)).1
  simp only [← append_slot] at hC'
  rw [realize_reindex]
  refine (hP (Fin.append ps xs ∘ slot ∘ ρ) hC').trans ?_
  simp only [Function.comp_apply, append_slot]

theorem append_comp_append {k m : ℕ} (xs : Fin k → {x // x ∈ N}) (g : Fin m → Fin (p + k)) :
    Fin.append ps xs ∘ Fin.append (Fin.castAdd k) g = Fin.append ps (Fin.append ps xs ∘ g) := by
  funext r
  refine Fin.addCases (fun c ↦ ?_) (fun j ↦ ?_) r <;> simp

/-- **Substitution**: the free variables of `R` are placed on parameters or free variables. -/
theorem subst {m : ℕ} {R : (Fin m → ZFSet.{0}) → Prop} (h : NDef ps m R)
    (ρ : Fin m → Fin p ⊕ Fin k) : NDef ps k fun v ↦ R fun j ↦ slotVal ps v (ρ j) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨reindex φ (Fin.append (Fin.castAdd k) fun r ↦ slot (ρ (Fin.rev r))), fun xs ↦ ?_⟩
  let := setStr N
  rw [realize_reindex, append_comp_append, hφ]
  simp only [Function.comp_apply, Fin.rev_rev, append_slot]

theorem and (h₁ : NDef ps k R) (h₂ : NDef ps k R') : NDef ps k fun v ↦ R v ∧ R' v := by
  obtain ⟨φ₁, h₁⟩ := h₁
  obtain ⟨φ₂, h₂⟩ := h₂
  exact ⟨φ₁ ⊓ φ₂, fun xs ↦ by simp only [BoundedFormula.realize_inf, h₁, h₂]⟩

theorem not (h : NDef ps k R) : NDef ps k fun v ↦ ¬ R v := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨∼φ, fun xs ↦ by simp only [BoundedFormula.realize_not, hφ]⟩

theorem imp (h₁ : NDef ps k R) (h₂ : NDef ps k R') : NDef ps k fun v ↦ R v → R' v := by
  obtain ⟨φ₁, h₁⟩ := h₁
  obtain ⟨φ₂, h₂⟩ := h₂
  exact ⟨φ₁.imp φ₂, fun xs ↦ by simp only [BoundedFormula.realize_imp, h₁, h₂]⟩

theorem or (h₁ : NDef ps k R) (h₂ : NDef ps k R') : NDef ps k fun v ↦ R v ∨ R' v :=
  ((h₁.not.imp h₂)).of_iff fun _ _ ↦ by tauto

theorem iff (h₁ : NDef ps k R) (h₂ : NDef ps k R') : NDef ps k fun v ↦ (R v ↔ R' v) :=
  ((h₁.imp h₂).and (h₂.imp h₁)).of_iff fun _ _ ↦ by tauto

theorem snoc_rev {n : ℕ} (xs : Fin n → {x // x ∈ N}) (a : {x // x ∈ N}) :
    (fun i : Fin (n + 1) ↦ (Fin.snoc (α := fun _ ↦ {x // x ∈ N}) xs a (Fin.rev i)).1) =
      Matrix.vecCons a.1 fun i ↦ (xs (Fin.rev i)).1 := by
  funext i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simp
  · simp [Fin.rev_succ]

/-- **`∃ x ∈ N`**, binding `R`'s variable `0`. -/
theorem exN {R : (Fin (k + 1) → ZFSet.{0}) → Prop} (h : NDef ps (k + 1) R) :
    NDef ps k fun v ↦ ∃ x ∈ N, R (Matrix.vecCons x v) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨∃' (φ : Lset.BoundedFormula Empty (p + k + 1)), fun xs ↦ ?_⟩
  let := setStr N
  rw [BoundedFormula.realize_ex]
  constructor
  · rintro ⟨a, ha⟩
    rw [← Fin.append_snoc, hφ, snoc_rev] at ha
    exact ⟨a.1, a.2, ha⟩
  · rintro ⟨x, hx, hR⟩
    refine ⟨⟨x, hx⟩, ?_⟩
    rw [← Fin.append_snoc, hφ, snoc_rev]
    exact hR

/-- **`∀ x ∈ N`**, binding `R`'s variable `0`. -/
theorem allN {R : (Fin (k + 1) → ZFSet.{0}) → Prop} (h : NDef ps (k + 1) R) :
    NDef ps k fun v ↦ ∀ x ∈ N, R (Matrix.vecCons x v) :=
  h.not.exN.not.of_iff fun _ _ ↦ by push Not; rfl

theorem const (P : Prop) : NDef ps k fun _ ↦ P := by
  by_cases hP : P
  · exact ⟨⊤, fun _ ↦ by simp [hP]⟩
  · exact ⟨⊥, fun _ ↦ by simp [hP]⟩

variable (ps) in
/-- Membership atom `a ∈ b`. -/
theorem mem (a b : Fin p ⊕ Fin k) :
    NDef ps k fun v ↦ slotVal ps v a ∈ slotVal ps v b := by
  have := atom ps (k := k) (Term.mem (bv Lset 0) (bv Lset 1) : Lset.BoundedFormula Empty 2)
    (fun ys ↦ ys 0 ∈ ys 1) (fun ys ↦ by simp; rfl) ![a, b]
  simpa using this

variable (ps) in
/-- Equality atom `a = b`. -/
theorem eq (a b : Fin p ⊕ Fin k) :
    NDef ps k fun v ↦ slotVal ps v a = slotVal ps v b := by
  have := atom ps (k := k) (Term.bdEqual (bv Lset 0) (bv Lset 1) : Lset.BoundedFormula Empty 2)
    (fun ys ↦ ys 0 = ys 1) (fun ys ↦ by
      simp only [BoundedFormula.realize_bdEqual, Term.realize_var, Sum.elim_inr, Forcing.bv]
      exact Subtype.ext_iff) ![a, b]
  simpa using this

/-! ### Atoms for pairs and for the space `h` -/

section Atoms

variable (hN : N.IsTransitive)
include hN

variable (ps) in
theorem isPair (a b c : Fin p ⊕ Fin k) :
    NDef ps k fun v ↦ slotVal ps v a = ZFSet.pair (slotVal ps v b) (slotVal ps v c) := by
  simpa using atom ps isPairBF (fun ys ↦ ys 0 = ZFSet.pair (ys 1) (ys 2))
    (realize_isPairBF hN) ![a, b, c]

variable (ps) in
theorem pairIn (a b c : Fin p ⊕ Fin k) :
    NDef ps k fun v ↦ ZFSet.pair (slotVal ps v a) (slotVal ps v b) ∈ slotVal ps v c := by
  simpa using atom ps pairInBF (fun ys ↦ ZFSet.pair (ys 0) (ys 1) ∈ ys 2)
    (realize_pairInBF hN) ![a, b, c]

/-- Pair-in-pair atom `((a, b), c) ∈ d` (for `N` closed under pairs). -/
theorem pair2In (hI : InsertClosed N) (h0 : (∅ : ZFSet.{0}) ∈ N) (a b c d : Fin p ⊕ Fin k) :
    NDef ps k fun v ↦
      ZFSet.pair (ZFSet.pair (slotVal ps v a) (slotVal ps v b)) (slotVal ps v c) ∈
        slotVal ps v d := by
  refine ((isPair ps hN (.inr 0) (sh a) (sh b)).and (pairIn ps hN (.inr 0) (sh c) (sh d))).exN
    |>.of_iff fun v hv ↦ ?_
  have hab : ZFSet.pair (slotVal ps v a) (slotVal ps v b) ∈ N := by
    refine hI.pair_mem h0 ?_ ?_ <;> [cases a; cases b] <;> simp [hv, Subtype.prop]
  simp only [slotVal_sh]
  exact ⟨fun ⟨q, _, hq, h⟩ ↦ hq ▸ h, fun h ↦ ⟨_, hab, rfl, h⟩⟩

variable {h : ZFSet.{0}} (hh : IsIPS N h) {c₀ : Fin p} (hc₀ : (ps c₀).1 = h)
include hh hc₀

theorem inX (a : Fin p ⊕ Fin k) : NDef ps k fun v ↦ slotVal ps v a ∈ ipsX h := by
  simpa using atomOn ps inXBF (fun ys ↦ ys 0 = h) (fun ys ↦ ys 1 ∈ ipsX h)
    (fun ys hy ↦ realize_inXBF hN hh ys hy) ![.inl c₀, a] (fun _ ↦ by simpa using hc₀)

theorem isZero (a : Fin p ⊕ Fin k) : NDef ps k fun v ↦ slotVal ps v a = vzero h := by
  simpa using atomOn ps isZeroVecBF (fun ys ↦ ys 0 = h) (fun ys ↦ ys 1 = vzero h)
    (fun ys hy ↦ realize_isZeroVecBF hN hh ys hy) ![.inl c₀, a] (fun _ ↦ by simpa using hc₀)

/-- `x, y ∈ X` and `c = ip(x, y)`. -/
theorem vipEq (a b c : Fin p ⊕ Fin k) :
    NDef ps k fun v ↦ slotVal ps v a ∈ ipsX h ∧ slotVal ps v b ∈ ipsX h ∧
      slotVal ps v c = vip h (slotVal ps v a) (slotVal ps v b) := by
  have key : ∀ ys : Fin 4 → {x // x ∈ N}, (ys 0).1 = h →
      ((letI := setStr N; (reindex inXBF ![0, 1] ⊓ (reindex inXBF ![0, 2] ⊓ vipEqBF)).Realize
        default ys) ↔
        (ys 1).1 ∈ ipsX h ∧ (ys 2).1 ∈ ipsX h ∧ (ys 3).1 = vip h (ys 1).1 (ys 2).1) := by
    intro ys hy
    let := setStr N
    simp only [BoundedFormula.realize_inf, realize_reindex]
    rw [realize_inXBF hN hh _ (by simpa using hy), realize_inXBF hN hh _ (by simpa using hy)]
    simp only [Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (realize_vipEqBF hN hh ys hy h1 h2).1 h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (realize_vipEqBF hN hh ys hy h1 h2).2 h3⟩
  simpa using atomOn ps _ (fun ys ↦ ys 0 = h)
    (fun ys ↦ ys 1 ∈ ipsX h ∧ ys 2 ∈ ipsX h ∧ ys 3 = vip h (ys 1) (ys 2)) key
    ![.inl c₀, a, b, c] (fun _ ↦ by simpa using hc₀)

omit hc₀ in
theorem realize_distAtom (ys : Fin 6 → {x // x ∈ N}) (h0 : (ys 0).1 = h)
    (h1 : (ys 1).1 = distPar) (h5 : (ys 5).1 = ZFSet.omega) :
    (letI := setStr N; (reindex inXBF ![0, 2] ⊓ (reindex inXBF ![0, 3] ⊓
      (Term.mem (bv Lset 4) (bv Lset 5) ⊓ reindex distLtBF ![0, 1, 2, 3, 4]))).Realize
        default ys) ↔ DistLtZ hh (ys 2).1 (ys 3).1 (ys 4).1 := by
  let := setStr N
  have hmem : (Term.mem (bv Lset 4) (bv Lset 5) : Lset.BoundedFormula Empty 6).Realize default ys
      ↔ (ys 4).1 ∈ (ys 5).1 := Iff.rfl
  simp only [BoundedFormula.realize_inf, realize_reindex, hmem]
  rw [realize_inXBF hN hh _ (by simpa using h0), realize_inXBF hN hh _ (by simpa using h0)]
  simp only [Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  have key : ∀ (hx : (ys 2).1 ∈ ipsX h) (hy : (ys 3).1 ∈ ipsX h) (m : ℕ),
      (ys 4).1 = natZ m → (distLtBF.Realize default (ys ∘ ![0, 1, 2, 3, 4]) ↔
        ‖embed hh ⟨(ys 2).1, hx⟩ - embed hh ⟨(ys 3).1, hy⟩‖ < 1 / ((m : ℝ) + 1)) :=
    fun hx hy m hm ↦ realize_distLtBF hN hh m (ys ∘ ![0, 1, 2, 3, 4]) h0 h1 hx hy hm
  constructor
  · rintro ⟨hx, hy, hn, hd⟩
    rw [h5] at hn
    obtain ⟨m, hm⟩ := mem_omega_iff.1 hn
    exact ⟨hx, hy, m, hm, (key hx hy m hm).1 hd⟩
  · rintro ⟨hx, hy, m, hm, hd⟩
    refine ⟨hx, hy, by rw [h5, hm]; exact mem_omega_iff.2 ⟨m, rfl⟩, (key hx hy m hm).2 hd⟩

/-- Distance atom; parameters `c₀ = h`, `c₁ = distPar`, `c₂ = ω`. -/
theorem distLt {c₁ c₂ : Fin p} (hc₁ : (ps c₁).1 = distPar) (hc₂ : (ps c₂).1 = ZFSet.omega)
    (a b n : Fin p ⊕ Fin k) :
    NDef ps k fun v ↦ DistLtZ hh (slotVal ps v a) (slotVal ps v b) (slotVal ps v n) := by
  simpa using atomOn ps _ (fun ys ↦ ys 0 = h ∧ ys 1 = distPar ∧ ys 5 = ZFSet.omega)
    (fun ys ↦ DistLtZ hh (ys 2) (ys 3) (ys 4))
    (fun ys hy ↦ realize_distAtom hN hh ys hy.1 hy.2.1 hy.2.2)
    ![.inl c₀, .inl c₁, a, b, n, .inl c₂] (fun _ ↦ by simp [hc₀, hc₁, hc₂])

end Atoms

end NDef

end NDef

end OnbCohen.Hilbert
