import OnbCohen.Hilbert.M3.Finite

/-!
# Addition, multiplication and order of `ω`, defined without parameters (M3, Push 33a, part 1)

Design `m3-design.md` §3a with audit O16's amendments E2, E4 (§10). Natural numbers are the
elements of a bound variable `w`; under the guard `w = ω` they are the `natZ n`. Addition and
multiplication are defined by **finite recursion sequences**: `c = a + b` iff there is a function
`f` on `succ b = b ∪ {b}` with `f(∅) = a`, `f(succ k) = succ (f k)` for `k ∈ b`, and `f(b) = c`
(multiplication: `f(∅) = ∅`, `f(succ k) = f(k) + a`). Both are instances of one iteration
builder `iterBF`, whose meaning `IterGraph` is decoded once (`iterGraph_iff`).

Hypotheses **(T)** throughout: `N.IsTransitive`, `ω ∈ N`, `InsertClosed N`.

## Main definitions
* `IterGraph N b c Base S`: the recursion-sequence statement on `ZFSet`s.
* `iterBF bs st`: the iteration builder, variables `(w, a, b, c)` (`R`'s variables `0, 1, 2, 3`).
* `natAddBF`, `natMulBF` (variables `(w, a, b, c)`), `natLtBF` (variables `(a, b)`).

## Main results
* `iterGraph_iff`: the recursion sequence computes `g^[j] i₀`.
* `defBy_iterBF`, `defBy_natAddBF`, `defBy_natMulBF` (raw meanings, any transitive `N`).
* `defByOn_natAddBF`, `defByOn_natMulBF`: under (T) and `w = ω`, `c = a + b` resp. `c = a · b` on
  natural numbers; `defBy_natLtBF`, `natZ_mem_natZ_iff`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen

variable {N : ZFSet.{0}}

/-! ### Natural numbers -/

/-- `natZ i ∈ natZ j ↔ i < j`. -/
theorem natZ_mem_natZ_iff {i j : ℕ} : natZ i ∈ natZ j ↔ i < j := by
  refine ⟨fun h ↦ ?_, natZ_mem_natZ⟩
  obtain ⟨k, hk, he⟩ := mem_natZ_iff'.1 h
  rwa [natZ_injective he]

theorem natZ_succ (n : ℕ) : natZ (n + 1) = insert (natZ n) (natZ n) := rfl

theorem natZ_mem_omega (n : ℕ) : natZ n ∈ ZFSet.omega := mem_omega_iff.2 ⟨n, rfl⟩

/-! ### Recursion sequences -/

/-- **Recursion sequence** (raw meaning of `iterBF`): there is `f ∈ N`, a function on
`s = b ∪ {b}` (with `s ∈ N`), satisfying the start condition `Base f`, with
`S (f k) (f (succ k))` for every `k ∈ b`, and `f(b) = c`. -/
def IterGraph (N b c : ZFSet.{0}) (Base : ZFSet.{0} → Prop) (S : ZFSet.{0} → ZFSet.{0} → Prop) :
    Prop :=
  ∃ f ∈ N, (∃ s ∈ N, s = insert b b ∧ IsFunOn s f) ∧ Base f ∧
    (∀ k ∈ N, k ∈ b → ∀ k' ∈ N, k' = insert k k → ∀ y ∈ N, ZFSet.pair k y ∈ f →
      ∀ y' ∈ N, ZFSet.pair k' y' ∈ f → S y y') ∧ ZFSet.pair b c ∈ f

/-- **The recursion sequence computes the iterate.** If the start condition says `f(∅) = i₀`
and the step relation is `y' = g y` on naturals, then `IterGraph` on `b = natZ j` says
`c = natZ (g^[j] i₀)`. -/
theorem iterGraph_iff (hN : N.IsTransitive) (hI : InsertClosed N) (h0 : (∅ : ZFSet.{0}) ∈ N)
    {Base : ZFSet.{0} → Prop} {S : ZFSet.{0} → ZFSet.{0} → Prop} {i₀ : ℕ} {g : ℕ → ℕ}
    (hB : ∀ f ∈ N, Base f ↔ ZFSet.pair ∅ (natZ i₀) ∈ f)
    (hS : ∀ m : ℕ, ∀ y' ∈ N, S (natZ m) y' ↔ y' = natZ (g m)) (j : ℕ) (c : ZFSet.{0}) :
    IterGraph N (natZ j) c Base S ↔ c = natZ (g^[j] i₀) := by
  have hnat := natZ_mem_of_insertClosed hI h0
  constructor
  · rintro ⟨f, hf, ⟨s, -, rfl, hfun⟩, hBf, hstep, hc⟩
    rw [← natZ_succ] at hfun
    have key : ∀ t ≤ j, ZFSet.pair (natZ t) (natZ (g^[t] i₀)) ∈ f := by
      intro t
      induction t with
      | zero => intro _; exact (hB f hf).1 hBf
      | succ t ih =>
        intro ht
        have hy := ih (by omega)
        have hdom : natZ (t + 1) ∈ natZ (j + 1) := natZ_mem_natZ_iff.2 (by omega)
        have hy' := pair_funApp_mem hfun hdom
        have hy'N := (pair_mem_N hN hf hy').2
        have := (hS _ _ hy'N).1 (hstep _ (hnat t) (natZ_mem_natZ_iff.2 (by omega)) _ (hnat _)
          rfl _ (hnat _) hy _ hy'N hy')
        rw [Function.iterate_succ_apply', ← this]
        exact hy'
    obtain ⟨y, -, huniq⟩ := hfun.2 _ (natZ_mem_natZ_iff.2 (Nat.lt_succ_self j))
    rw [huniq _ hc, huniq _ (key j le_rfl)]
  · rintro rfl
    obtain ⟨hfN, hfun⟩ := finGraph_mem hI h0 (k := j + 1) (fun t ↦ natZ (g^[t] i₀))
      fun _ ↦ hnat _
    refine ⟨_, hfN, ⟨_, hnat (j + 1), rfl, hfun⟩, (hB _ hfN).2 ?_, ?_, ?_⟩
    · exact (pair_mem_finGraph_iff _ (0 : Fin (j + 1)) _).2 rfl
    · intro k _ hk k' _ hk' y _ hy y' hy'N hy'
      obtain ⟨t, ht, rfl⟩ := mem_natZ_iff'.1 hk
      subst hk'
      rw [← natZ_succ] at hy'
      have e1 := (pair_mem_finGraph_iff _ (⟨t, by omega⟩ : Fin (j + 1)) _).1 hy
      have e2 := (pair_mem_finGraph_iff _ (⟨t + 1, by omega⟩ : Fin (j + 1)) _).1 hy'
      subst e1
      rw [hS _ _ hy'N, e2, Function.iterate_succ_apply']
    · exact (pair_mem_finGraph_iff _ (Fin.last j) _).2 rfl

/-! ### The iteration builder -/

/-- Membership `v a ∈ v b` as a formula (the formula of `DefBy.mem`). -/
abbrev memBF {k : ℕ} (a b : Fin k) : Lset.BoundedFormula Empty k :=
  Term.mem (bv Lset (Fin.rev a)) (bv Lset (Fin.rev b))

/-- **Iteration builder**, variables `(w, a, b, c)` (`R`'s variables `0, 1, 2, 3`):
`a, b, c ∈ w` and there is `f`, a function on `s = b ∪ {b}`, with the start condition
`bs(f, w, a)`, with `st(w, a, f k, f (succ k))` for every `k ∈ b`, and with `f(b) = c`.
Informally: `c` is obtained from the start value by `b` steps of `st`. -/
def iterBF (bs : Lset.BoundedFormula Empty 3) (st : Lset.BoundedFormula Empty 4) :
    Lset.BoundedFormula Empty 4 :=
  memBF 1 0 ⊓ (memBF 2 0 ⊓ (memBF 3 0 ⊓ ∃' (
    (∃' (reindex isSuccBF (Fin.rev ∘ ![0, 4]) ⊓ reindex funOnBF (Fin.rev ∘ ![1, 0]))) ⊓
    (reindex bs (Fin.rev ∘ ![0, 1, 2] ∘ Fin.rev) ⊓
    ((∀' ((memBF 0 4).imp (∀' ((reindex isSuccBF (Fin.rev ∘ ![0, 1])).imp
      (∀' ((reindex pairInBF (Fin.rev ∘ ![2, 0, 3])).imp
        (∀' ((reindex pairInBF (Fin.rev ∘ ![2, 0, 4])).imp
          (reindex st (Fin.rev ∘ ![5, 6, 1, 0] ∘ Fin.rev)))))))))) ⊓
    reindex pairInBF (Fin.rev ∘ ![3, 4, 0]))))))

/-- **Meaning of the iteration builder** (any transitive `N`): if `bs` defines `B` and `st`
defines `S`, then `iterBF bs st` defines `a, b, c ∈ w ∧ IterGraph N b c (B (f, w, a))
(S (w, a, ·, ·))`. -/
theorem defBy_iterBF (hN : N.IsTransitive) {bs : Lset.BoundedFormula Empty 3}
    {st : Lset.BoundedFormula Empty 4} {B : (Fin 3 → ZFSet.{0}) → Prop}
    {S : (Fin 4 → ZFSet.{0}) → Prop} (hbs : DefBy N bs B) (hst : DefBy N st S) :
    DefBy N (iterBF bs st) fun v ↦ v 1 ∈ v 0 ∧ v 2 ∈ v 0 ∧ v 3 ∈ v 0 ∧
      IterGraph N (v 2) (v 3) (fun f ↦ B ![f, v 0, v 1]) (fun y y' ↦ S ![v 0, v 1, y, y']) :=
  ((DefBy.mem 1 0).and ((DefBy.mem 2 0).and ((DefBy.mem 3 0).and
    ((((DefBy.isSucc hN 0 4).and (DefBy.funOn hN 1 0)).ex.and ((hbs.subst ![0, 1, 2]).and
      (((DefBy.mem 0 4).imp ((DefBy.isSucc hN 0 1).imp ((DefBy.pairIn hN 2 0 3).imp
        ((DefBy.pairIn hN 2 0 4).imp (hst.subst ![5, 6, 1, 0])).all).all).all).all.and
        (DefBy.pairIn hN 3 4 0)))).ex)))).of_iff fun v _ ↦ by
    have e3 : ∀ x, (fun j ↦ Matrix.vecCons x v (![0, 1, 2] j)) = ![x, v 0, v 1] := fun x ↦ by
      funext j; fin_cases j <;> rfl
    have e4 : ∀ x x₁ x₂ x₃ x₄, (fun j ↦ Matrix.vecCons x₄ (Matrix.vecCons x₃ (Matrix.vecCons x₂
        (Matrix.vecCons x₁ (Matrix.vecCons x v)))) (![5, 6, 1, 0] j)) = ![v 0, v 1, x₃, x₄] :=
      fun _ _ _ _ _ ↦ by funext j; fin_cases j <;> rfl
    simp only [IterGraph, e3, e4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-! ### Addition -/

/-- Start condition of addition, variables `(f, w, a)`: `∃ z (z = ∅ ∧ (z, a) ∈ f)`,
i.e. `f(∅) = a`. -/
def addBaseBF : Lset.BoundedFormula Empty 3 :=
  ∃' (reindex isEmptyBF (Fin.rev ∘ ![0]) ⊓ reindex pairInBF (Fin.rev ∘ ![0, 3, 1]))

/-- Step of addition, variables `(w, a, y, y')`: `y' = y ∪ {y}`. -/
def succStepBF : Lset.BoundedFormula Empty 4 :=
  reindex isSuccBF (Fin.rev ∘ ![3, 2])

/-- **Addition on `w`**, variables `(w, a, b, c)`: `a, b, c ∈ w` and there is a function `f` on
`b ∪ {b}` with `f(∅) = a`, `f(k ∪ {k}) = f(k) ∪ {f(k)}` for `k ∈ b`, and `f(b) = c`.
Informally (for `w = ω`): `c = a + b`. -/
def natAddBF : Lset.BoundedFormula Empty 4 :=
  iterBF addBaseBF succStepBF

/-- Raw meaning of `natAddBF` (any transitive `N`). -/
def NatAddRaw (N w a b c : ZFSet.{0}) : Prop :=
  a ∈ w ∧ b ∈ w ∧ c ∈ w ∧ IterGraph N b c (fun f ↦ ∃ z ∈ N, z = ∅ ∧ ZFSet.pair z a ∈ f)
    (fun y y' ↦ y' = insert y y)

theorem defBy_natAddBF (hN : N.IsTransitive) :
    DefBy N natAddBF fun v ↦ NatAddRaw N (v 0) (v 1) (v 2) (v 3) :=
  (defBy_iterBF hN ((DefBy.isEmpty hN 0).and (DefBy.pairIn hN 0 3 1)).ex
    (DefBy.isSucc hN 3 2)).of_iff fun v _ ↦ by
    simp only [NatAddRaw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- `∃ z ∈ N, z = ∅ ∧ (z, t) ∈ f` is `(∅, t) ∈ f`. -/
theorem exists_empty_pair_iff (h0 : (∅ : ZFSet.{0}) ∈ N) (t f : ZFSet.{0}) :
    (∃ z ∈ N, z = ∅ ∧ ZFSet.pair z t ∈ f) ↔ ZFSet.pair ∅ t ∈ f :=
  ⟨fun ⟨_, _, hz, h⟩ ↦ hz ▸ h, fun h ↦ ⟨∅, h0, rfl, h⟩⟩

/-- **Addition on `ω`.** -/
theorem natAddRaw_omega_iff (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N)
    {a b c : ZFSet.{0}} :
    NatAddRaw N ZFSet.omega a b c ↔
      ∃ i j l : ℕ, a = natZ i ∧ b = natZ j ∧ c = natZ l ∧ l = i + j := by
  have h0 := empty_mem_of_omega_mem hN hω
  have key : ∀ i j : ℕ, ∀ c, IterGraph N (natZ j) c
      (fun f ↦ ∃ z ∈ N, z = ∅ ∧ ZFSet.pair z (natZ i) ∈ f) (fun y y' ↦ y' = insert y y) ↔
        c = natZ (i + j) := fun i j c ↦ by
    rw [iterGraph_iff hN hI h0 (i₀ := i) (g := Nat.succ)
      (fun f _ ↦ exists_empty_pair_iff h0 _ f) (fun m _ _ ↦ Iff.rfl), Nat.succ_iterate]
  constructor
  · rintro ⟨ha, hb, -, hG⟩
    obtain ⟨i, rfl⟩ := mem_omega_iff.1 ha
    obtain ⟨j, rfl⟩ := mem_omega_iff.1 hb
    exact ⟨i, j, i + j, rfl, rfl, (key i j c).1 hG, rfl⟩
  · rintro ⟨i, j, l, rfl, rfl, rfl, rfl⟩
    exact ⟨natZ_mem_omega i, natZ_mem_omega j, natZ_mem_omega _, (key i j _).2 rfl⟩

/-- **Meaning of `natAddBF`** under (T) and the guard `w = ω`: `c = a + b` on naturals. -/
theorem defByOn_natAddBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega) natAddBF fun v ↦
      ∃ i j l : ℕ, v 1 = natZ i ∧ v 2 = natZ j ∧ v 3 = natZ l ∧ l = i + j :=
  ((defBy_natAddBF hN).defByOn _).of_iff fun v _ hC ↦ by
    rw [hC]; exact natAddRaw_omega_iff hN hω hI

/-! ### Multiplication -/

/-- Start condition of multiplication, variables `(f, w, a)`: `∃ z (z = ∅ ∧ (z, z) ∈ f)`,
i.e. `f(∅) = ∅`. -/
def mulBaseBF : Lset.BoundedFormula Empty 3 :=
  ∃' (reindex isEmptyBF (Fin.rev ∘ ![0]) ⊓ reindex pairInBF (Fin.rev ∘ ![0, 0, 1]))

/-- Step of multiplication, variables `(w, a, y, y')`: `natAdd(w, y, a, y')`, i.e. `y' = y + a`. -/
def addStepBF : Lset.BoundedFormula Empty 4 :=
  reindex natAddBF (Fin.rev ∘ ![0, 2, 1, 3] ∘ Fin.rev)

/-- **Multiplication on `w`**, variables `(w, a, b, c)`: `a, b, c ∈ w` and there is a function
`f` on `b ∪ {b}` with `f(∅) = ∅`, `f(k ∪ {k}) = f(k) + a` (by `natAddBF`) for `k ∈ b`, and
`f(b) = c`. Informally (for `w = ω`): `c = a · b`. -/
def natMulBF : Lset.BoundedFormula Empty 4 :=
  iterBF mulBaseBF addStepBF

/-- Raw meaning of `natMulBF` (any transitive `N`). -/
def NatMulRaw (N w a b c : ZFSet.{0}) : Prop :=
  a ∈ w ∧ b ∈ w ∧ c ∈ w ∧ IterGraph N b c (fun f ↦ ∃ z ∈ N, z = ∅ ∧ ZFSet.pair z z ∈ f)
    (fun y y' ↦ NatAddRaw N w y a y')

theorem defBy_natMulBF (hN : N.IsTransitive) :
    DefBy N natMulBF fun v ↦ NatMulRaw N (v 0) (v 1) (v 2) (v 3) :=
  (defBy_iterBF hN ((DefBy.isEmpty hN 0).and (DefBy.pairIn hN 0 0 1)).ex
    ((defBy_natAddBF hN).subst ![0, 2, 1, 3])).of_iff fun v _ ↦ by
    simp only [NatMulRaw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

theorem iterate_add_zero (i j : ℕ) : (fun m ↦ m + i)^[j] 0 = i * j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, Nat.mul_succ]

/-- **Multiplication on `ω`.** -/
theorem natMulRaw_omega_iff (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N)
    {a b c : ZFSet.{0}} :
    NatMulRaw N ZFSet.omega a b c ↔
      ∃ i j l : ℕ, a = natZ i ∧ b = natZ j ∧ c = natZ l ∧ l = i * j := by
  have h0 := empty_mem_of_omega_mem hN hω
  have hS : ∀ i m : ℕ, ∀ y' ∈ N, NatAddRaw N ZFSet.omega (natZ m) (natZ i) y' ↔
      y' = natZ (m + i) := fun i m y' _ ↦ by
    rw [natAddRaw_omega_iff hN hω hI]
    constructor
    · rintro ⟨i', j', l, h1, h2, rfl, rfl⟩
      rw [natZ_injective h1, natZ_injective h2]
    · rintro rfl
      exact ⟨m, i, _, rfl, rfl, rfl, rfl⟩
  have key : ∀ i j : ℕ, ∀ c, IterGraph N (natZ j) c
      (fun f ↦ ∃ z ∈ N, z = ∅ ∧ ZFSet.pair z z ∈ f)
      (fun y y' ↦ NatAddRaw N ZFSet.omega y (natZ i) y') ↔ c = natZ (i * j) := fun i j c ↦ by
    rw [iterGraph_iff hN hI h0 (i₀ := 0) (g := fun m ↦ m + i)
      (fun f _ ↦ ⟨fun ⟨_, _, hz, h⟩ ↦ by subst hz; exact h, fun h ↦ ⟨∅, h0, rfl, h⟩⟩) (hS i),
      iterate_add_zero]
  constructor
  · rintro ⟨ha, hb, -, hG⟩
    obtain ⟨i, rfl⟩ := mem_omega_iff.1 ha
    obtain ⟨j, rfl⟩ := mem_omega_iff.1 hb
    exact ⟨i, j, i * j, rfl, rfl, (key i j c).1 hG, rfl⟩
  · rintro ⟨i, j, l, rfl, rfl, rfl, rfl⟩
    exact ⟨natZ_mem_omega i, natZ_mem_omega j, natZ_mem_omega _, (key i j _).2 rfl⟩

/-- **Meaning of `natMulBF`** under (T) and the guard `w = ω`: `c = a · b` on naturals. -/
theorem defByOn_natMulBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega) natMulBF fun v ↦
      ∃ i j l : ℕ, v 1 = natZ i ∧ v 2 = natZ j ∧ v 3 = natZ l ∧ l = i * j :=
  ((defBy_natMulBF hN).defByOn _).of_iff fun v _ hC ↦ by
    rw [hC]; exact natMulRaw_omega_iff hN hω hI

/-! ### Order -/

/-- **Order of naturals**, variables `(a, b)`: `a ∈ b`. Informally (on `ω`): `a < b`. -/
def natLtBF : Lset.BoundedFormula Empty 2 :=
  memBF 0 1

theorem defBy_natLtBF : DefBy N natLtBF fun v ↦ v 0 ∈ v 1 :=
  DefBy.mem 0 1

/-- **Meaning of `natLtBF`** for `a, b ∈ ω`: `a < b` on naturals. -/
theorem defByOn_natLtBF :
    DefByOn N (fun v ↦ v 0 ∈ ZFSet.omega ∧ v 1 ∈ ZFSet.omega) natLtBF fun v ↦
      ∃ i j : ℕ, v 0 = natZ i ∧ v 1 = natZ j ∧ i < j :=
  (defBy_natLtBF.defByOn _).of_iff fun v _ ⟨h1, h2⟩ ↦ by
    obtain ⟨i, hi⟩ := mem_omega_iff.1 h1
    obtain ⟨j, hj⟩ := mem_omega_iff.1 h2
    rw [hi, hj, natZ_mem_natZ_iff]
    exact ⟨fun h ↦ ⟨i, j, rfl, rfl, h⟩, fun ⟨i', j', h1', h2', h⟩ ↦ by
      rwa [natZ_injective h1', natZ_injective h2']⟩

attribute [irreducible] natAddBF natMulBF

end OnbCohen.Hilbert
