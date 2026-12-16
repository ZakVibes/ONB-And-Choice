import OnbCohen.Interface

/-!
# Definable sets in `N` (Stage 2, Push 9a)

Stage 1 assumed several analytic facts about `N` as fields of `SymmetricSystem`
(`zero/add/ratSmul/I_smul_mem_level`, `exists_name_closure`, `exists_leastNorm`, `exists_proj`).
Stage 2 replaces them by a few uniform primitives and *proves* them (design: `stage2-design.md`,
Route 2).

**The formula language `Fml a b c`.** First-order formulas with `a` natural-number variables,
`b` vector variables (ranging over `H^N = inN`) and `c` set variables. Only absolute atoms occur,
and no names: parameters come in through the initial valuation. There is no set quantifier (Push
10a, Audit O5: the unused `exSet`, `innerZero` and `memSpanQ` were dropped), so set variables only
hold parameters given from outside, namely the traces `sval s` of `fix(E)`-fixed HS set names.
`Fml.Holds` evaluates a formula in Lean (`V[G]`) with the vector quantifier relativised to `inN`;
in the intended model this is truth in `N`. (So `Holds` no longer needs the fact that every subset
of `H^N` in `N` is named, which a set quantifier ranging over the named sets would have needed.)

**The primitives `DefData 𝔠`.** Separation in `N` + (F3) for `Fml`-definable sets (`sep`), the core
case of (F3) (`mem_level_of_singleton`), σ-completeness of `H` in `N` for `Fml`-defined nested
families (`sigma_complete`), a name for `S_E` (`exists_name_level`, Lemma ev(d)), and closure of
`inN` under `0`, `+` and `ℚ(i)`-scalars.

**Why no choice inside `N` can leak in.** Lean reasons classically in `V[G]`; an object gets
"into `N`" only through these fields, none of which is a choice principle.

**Proved here.** `DefData.zero_mem_level`, `add_mem_level`, `ratSmul_mem_level`,
`I_smul_mem_level` and `exists_name_closure`, with exactly the statements of the corresponding
`SymmetricSystem` fields; and the consistency instance `trivialDefData`.
-/

namespace OnbCohen

open Equiv

/-- First-order formulas over `N`'s Hilbert space with `a` natural-number variables, `b` vector
variables (ranging over `H^N`) and `c` set variables (not quantified: they hold set parameters
given from outside, i.e. traces of `fix(E)`-fixed HS set names).
Only absolute atoms; no names inside (parameters are passed as the initial valuation).
Variables are de Bruijn style: a quantifier binds variable `0` of its sort (`Fin.cons`). -/
inductive Fml : ℕ → ℕ → ℕ → Type where
  /-- `x_i + x_j = x_k`. Absolute: `N`'s addition is the restriction of the completion's. -/
  | add {a b c : ℕ} (i j k : Fin b) : Fml a b c
  /-- `(p + q i) • x_i = x_j` for rationals `p, q`. Absolute: the scalar is in `ℚ(i) ⊆ ℂ^N`, and
  `N`'s scalar multiplication is the restriction of the completion's. -/
  | smul {a b c : ℕ} (p q : ℚ) (i j : Fin b) : Fml a b c
  /-- `‖x_i - x_j‖ < 1/(n_k+1)`. Absolute: the norm of `N` is the restriction of the
  completion's, and the bound is rational. -/
  | distLt {a b c : ℕ} (i j : Fin b) (k : Fin a) : Fml a b c
  /-- `‖x_i‖² ≤ ‖x_j‖² + 1/(n_k+1)`. Absolute: norms of `N`-vectors are the same reals in `N`
  and `V[G]`, the bound is rational and `≤` on reals is absolute. -/
  | normSqLe {a b c : ℕ} (i j : Fin b) (k : Fin a) : Fml a b c
  /-- `x_i ∈ S_s`. Absolute: `S_s` is (the value of) a set in `N`. -/
  | mem {a b c : ℕ} (i : Fin b) (s : Fin c) : Fml a b c
  /-- `x_i ∈ hullQ S_s` (finite rational convex combinations of elements of `S_s`). Absolute:
  finite sequences of rationals and of elements of `S_s ⊆ H^N` are the same in `N` and `V[G]`
  (a finite sequence of elements of `N` is in `N`), and all coefficients are rational. -/
  | memHullQ {a b c : ℕ} (i : Fin b) (s : Fin c) : Fml a b c
  /-- Negation. -/
  | not {a b c : ℕ} : Fml a b c → Fml a b c
  /-- Conjunction. -/
  | and {a b c : ℕ} : Fml a b c → Fml a b c → Fml a b c
  /-- `∃ n : ℕ` (binds natural-number variable `0`). `ω` is absolute. -/
  | exNat {a b c : ℕ} : Fml (a + 1) b c → Fml a b c
  /-- `∃ y ∈ H^N` (binds vector variable `0`); relativised to `inN`. -/
  | exVec {a b c : ℕ} : Fml a (b + 1) c → Fml a b c

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Rational convex combinations of elements of `S` (finitely many). -/
def hullQ (S : Set H) : Set H :=
  {x | ∃ (n : ℕ) (w : Fin n → ℚ) (y : Fin n → H), (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
    (∀ i, y i ∈ S) ∧ x = ∑ i, ((w i : ℚ) : ℂ) • y i}

/-- Truth of a formula, evaluated in `V[G]` (Lean) with vector quantifiers relativised to `inN`.
Intended reading: this equals truth in `N`, because all atoms are absolute (the set parameters
are traces of HS set names, so they are in `N`). -/
def Fml.Holds (inN : Set H) :
    {a b c : ℕ} → Fml a b c → (Fin a → ℕ) → (Fin b → H) → (Fin c → Set H) → Prop
  | _, _, _, .add i j k, _, x, _ => x i + x j = x k
  | _, _, _, .smul p q i j, _, x, _ => ((p : ℂ) + (q : ℂ) * Complex.I) • x i = x j
  | _, _, _, .distLt i j k, n, x, _ => ‖x i - x j‖ < 1 / ((n k : ℝ) + 1)
  | _, _, _, .normSqLe i j k, n, x, _ => ‖x i‖ ^ 2 ≤ ‖x j‖ ^ 2 + 1 / ((n k : ℝ) + 1)
  | _, _, _, .mem i s, _, x, S => x i ∈ S s
  | _, _, _, .memHullQ i s, _, x, S => x i ∈ hullQ (S s)
  | _, _, _, .not φ, n, x, S => ¬ φ.Holds inN n x S
  | _, _, _, .and φ ψ, n, x, S => φ.Holds inN n x S ∧ ψ.Holds inN n x S
  | _, _, _, .exNat φ, n, x, S => ∃ m : ℕ, φ.Holds inN (Fin.cons m n) x S
  | _, _, _, .exVec φ, n, x, S => ∃ y ∈ inN, φ.Holds inN n (Fin.cons y x) S

variable {X : Type*} {a : ℕ → ℕ → X} [CompleteSpace H] {E₀ : Finset ℕ} {VN SN : Type*}
  [MulAction (Perm ℕ) VN] [MulAction (Perm ℕ) SN]

/-- **The Stage 2 primitives** for a symmetric core `𝔠` (design `stage2-design.md`, Route 2).
Since Push 9d `DefData` is over `SymmetricCore`, so the seven level-closure fields of
`SymmetricSystem` are not among its inputs. Each field is a textbook fact about Cohen's model
`N`; none is a choice principle. -/
structure DefData (𝔠 : SymmetricCore a H E₀ VN SN) : Prop where
  /-- `0 ∈ H^N`: `H` is a vector space in `N`, and `N`'s zero is the completion's. -/
  zero_mem_inN : (0 : H) ∈ 𝔠.inN
  /-- `H^N` is closed under `+`: `N`'s addition is the restriction of the completion's. -/
  add_mem_inN : ∀ {x y}, x ∈ 𝔠.inN → y ∈ 𝔠.inN → x + y ∈ 𝔠.inN
  /-- `H^N` is closed under `ℚ(i)`-scalars: `ℚ(i) ⊆ ℂ^N`, and `N`'s scalar multiplication is
  the restriction of the completion's. (Not closed under all of Lean's `ℂ`: Audit O.) -/
  smul_mem_inN : ∀ (p q : ℚ) {x}, x ∈ 𝔠.inN → ((p : ℂ) + (q : ℂ) * Complex.I) • x ∈ 𝔠.inN
  /-- **Separation in `N` + (F3).** A subset of `H^N` defined by an `Fml` from vector parameters
  in `S_E` and set parameters with `fix(E)`-fixed HS names has a `fix(E)`-fixed HS name. True in
  Cohen's model: the set is in `N` by ZF Separation in `N` (the formula is evaluated in `N`, since
  `Holds` is `N`-truth), and the name `{(ẋ, p) : p ⊩ ẋ ∈ Ḣ^N ∧ φ(ẋ, params)}` is fixed by
  `fix(E)` by the symmetry lemma (F1), as in the paper's proof of (F3); it is HS because its
  elements are. Here `ẋ` ranges over a fixed ground-model, permutation-invariant *reservoir* of HS vector names
  of rank below `θ` (every vector of `H^N` has a representative there, preserving any support it
  already has), so the new name has rank at most `θ` plus a finite overhead, below `κ`.
  (Collecting *all* HS names of rank below `κ` would not do: that name can reach rank `κ`.) -/
  sep : ∀ {E : Finset ℕ} {b c : ℕ}, E₀ ⊆ E → ∀ (φ : Fml 0 (b + 1) c) (v : Fin b → H)
    (s : Fin c → SN), (∀ i, v i ∈ 𝔠.S E) → (∀ j, 𝔠.sHS (s j) ∧ Fixed 𝔠.Gr E (s j)) →
    ∃ K, 𝔠.sHS K ∧ Fixed 𝔠.Gr E K ∧
      𝔠.sval K = {x | x ∈ 𝔠.inN ∧ φ.Holds 𝔠.inN ![] (Fin.cons x v) (𝔠.sval ∘ s)}
  /-- **(F3), core case.** If a `fix(E)`-fixed HS set name has value `{z}`, then `z ∈ S_E`.
  True in Cohen's model: this is the paper's (F3) for an element definable from `K̇`, namely
  "the unique element of `K̇^G ∩ H^N`" (not "of `K̇^G`": `K̇^G` may also contain non-vectors;
  `sval K = {z}` only says that the trace on `H^N` is a singleton, and uniqueness in the actual
  generic suffices). The canonical name `ż = {(τ, p) : p ⊩ τ ∈ the unique element of K̇ ∩ Ḣ^N}`,
  compressed into the reservoir of `sep` preserving `E`, is HS and, by the symmetry lemma (F1),
  fixed by `fix(E)`, and `ż^G = z`. -/
  mem_level_of_singleton : ∀ {E : Finset ℕ} {K : SN} {z : H}, E₀ ⊆ E → 𝔠.sHS K →
    Fixed 𝔠.Gr E K → 𝔠.sval K = {z} → z ∈ 𝔠.S E
  /-- **`H` is σ-complete in `N`** (BFK's form: a decreasing sequence of nonempty closed sets
  with diameters → 0 has nonempty intersection), restricted to `Fml`-defined families, which are
  in `N` by Separation (the sequence `n ↦ C n` is definable in `N` from the parameters).
  *Restricted on purpose:* the external version (all `V[G]`-sequences of named closed sets) is
  false, since balls around Gaussian-rational points can code a real not in `N`. "Closed" is
  closure in `N`, i.e. the completion's closure intersected with `inN`. -/
  sigma_complete : ∀ {E : Finset ℕ} {b c : ℕ}, E₀ ⊆ E → ∀ (φ : Fml 1 (b + 1) c)
    (v : Fin b → H) (s : Fin c → SN), (∀ i, v i ∈ 𝔠.S E) →
    (∀ j, 𝔠.sHS (s j) ∧ Fixed 𝔠.Gr E (s j)) →
    let C : ℕ → Set H := fun n ↦
      {x | x ∈ 𝔠.inN ∧ φ.Holds 𝔠.inN ![n] (Fin.cons x v) (𝔠.sval ∘ s)}
    (∀ n, (C n).Nonempty) → (∀ n, C (n + 1) ⊆ C n) → (∀ n, closure (C n) ∩ 𝔠.inN ⊆ C n) →
    (∀ ε > 0, ∃ n, ∀ x ∈ C n, ∀ y ∈ C n, ‖x - y‖ < ε) → ∃ z ∈ 𝔠.inN, ∀ n, z ∈ C n
  /-- **Lemma ev(d), first half.** `S_E` has a `fix(E)`-fixed HS name. True in Cohen's model:
  `{(ẋ, 1) : ẋ a fix(E)-fixed member of the reservoir}` (the reservoir of `sep`, not all names
  of rank below `κ`) is fixed by `fix(E)` (the action fixes each of these names pointwise) and
  HS; its value intersected with `H^N` is `S_E` (support-preserving representatives). `S_E` is about
  names, so `Fml` cannot define it; hence a separate field. -/
  exists_name_level : ∀ {E : Finset ℕ}, E₀ ⊆ E →
    ∃ L, 𝔠.sHS L ∧ Fixed 𝔠.Gr E L ∧ 𝔠.sval L = 𝔠.S E

namespace DefData

variable {𝔠 : SymmetricCore a H E₀ VN SN}

/-- **Definable elements lie in `S_E`.** If an `Fml` with parameters at level `E` defines a
single `N`-vector `z`, then `z ∈ S_E` (by `sep` and `mem_level_of_singleton`). -/
theorem mem_level_of_unique (D : DefData 𝔠) {E : Finset ℕ} {b c : ℕ} (hE : E₀ ⊆ E)
    (φ : Fml 0 (b + 1) c) (v : Fin b → H) (s : Fin c → SN) (hv : ∀ i, v i ∈ 𝔠.S E)
    (hs : ∀ j, 𝔠.sHS (s j) ∧ Fixed 𝔠.Gr E (s j)) {z : H} (hz : z ∈ 𝔠.inN)
    (h : ∀ x ∈ 𝔠.inN, φ.Holds 𝔠.inN ![] (Fin.cons x v) (𝔠.sval ∘ s) ↔ x = z) :
    z ∈ 𝔠.S E := by
  obtain ⟨K, hK, hKf, hKv⟩ := D.sep hE φ v s hv hs
  refine D.mem_level_of_singleton hE hK hKf (hKv.trans ?_)
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hx, hφ⟩; exact (h x hx).1 hφ
  · rintro rfl; exact ⟨hz, (h _ hz).2 rfl⟩

lemma mem_inN_of_mem_level {E : Finset ℕ} {x : H} (hx : x ∈ level 𝔠.Gr 𝔠.vHS 𝔠.vval E) :
    x ∈ 𝔠.inN := by
  obtain ⟨n, -, -, hn⟩ := hx; exact 𝔠.vval_mem hn

/-- Lemma ev(d): `0 ∈ S_E` (same statement as the `SymmetricSystem` field). -/
theorem zero_mem_level (D : DefData 𝔠) {E : Finset ℕ} (hE : E₀ ⊆ E) :
    (0 : H) ∈ level 𝔠.Gr 𝔠.vHS 𝔠.vval E :=
  D.mem_level_of_unique (b := 0) (c := 0) hE (Fml.add 0 0 0) ![] (fun j ↦ j.elim0)
    (fun i ↦ i.elim0) (fun j ↦ j.elim0) D.zero_mem_inN (fun x _ ↦ by
      simp only [Fml.Holds, Fin.cons_zero]
      constructor
      · intro h; simpa using h
      · rintro rfl; simp)

/-- Lemma ev(d): `S_E` is closed under addition (same statement as the field). -/
theorem add_mem_level (D : DefData 𝔠) {E : Finset ℕ} (hE : E₀ ⊆ E) {x y : H}
    (hx : x ∈ level 𝔠.Gr 𝔠.vHS 𝔠.vval E) (hy : y ∈ level 𝔠.Gr 𝔠.vHS 𝔠.vval E) :
    x + y ∈ level 𝔠.Gr 𝔠.vHS 𝔠.vval E :=
  D.mem_level_of_unique (c := 0) hE (Fml.add 1 2 0) ![x, y] (fun j ↦ j.elim0)
    (by intro i; fin_cases i <;> simpa) (fun j ↦ j.elim0)
    (D.add_mem_inN (mem_inN_of_mem_level hx) (mem_inN_of_mem_level hy)) (fun z _ ↦ by
      simp only [Fml.Holds]
      constructor
      · intro h; simpa using h.symm
      · rintro rfl; simp)

/-- Lemma ev(d): `S_E` is closed under rational scalars (same statement as the field). -/
theorem ratSmul_mem_level (D : DefData 𝔠) {E : Finset ℕ} (hE : E₀ ⊆ E) (c : ℚ) {x : H}
    (hx : x ∈ level 𝔠.Gr 𝔠.vHS 𝔠.vval E) : (c : ℂ) • x ∈ level 𝔠.Gr 𝔠.vHS 𝔠.vval E := by
  have hc : ((c : ℂ) + ((0 : ℚ) : ℂ) * Complex.I) = (c : ℂ) := by simp
  refine D.mem_level_of_unique (c := 0) hE (Fml.smul c 0 1 0) ![x] (fun j ↦ j.elim0)
    (by intro i; fin_cases i; simpa) (fun j ↦ j.elim0) ?_ (fun z _ ↦ ?_)
  · simpa [hc] using D.smul_mem_inN c 0 (mem_inN_of_mem_level hx)
  · simp only [Fml.Holds, hc]
    constructor
    · intro h; simpa using h.symm
    · rintro rfl; simp

/-- Lemma ev(d): `S_E` is closed under multiplication by `i` (same statement as the field). -/
theorem I_smul_mem_level (D : DefData 𝔠) {E : Finset ℕ} (hE : E₀ ⊆ E) {x : H}
    (hx : x ∈ level 𝔠.Gr 𝔠.vHS 𝔠.vval E) : Complex.I • x ∈ level 𝔠.Gr 𝔠.vHS 𝔠.vval E := by
  have hc : ((((0 : ℚ) : ℂ)) + ((1 : ℚ) : ℂ) * Complex.I) = Complex.I := by simp
  refine D.mem_level_of_unique (c := 0) hE (Fml.smul 0 1 1 0) ![x] (fun j ↦ j.elim0)
    (by intro i; fin_cases i; simpa) (fun j ↦ j.elim0) ?_ (fun z _ ↦ ?_)
  · simpa [hc] using D.smul_mem_inN 0 1 (mem_inN_of_mem_level hx)
  · simp only [Fml.Holds, hc]
    constructor
    · intro h; simpa using h.symm
    · rintro rfl; simp

/-- Lemma ev(d): `L_E ∩ H^N = cl S_E ∩ H^N` has a `fix(E)`-fixed HS name (same statement as
the `SymmetricSystem` field). The set is defined by `∀ n ∃ y ∈ S_E, ‖x - y‖ < 1/(n+1)` from
the name of `S_E` (`exists_name_level`), so `sep` names it. -/
theorem exists_name_closure (D : DefData 𝔠) {E : Finset ℕ} (hE : E₀ ⊆ E) :
    ∃ L, 𝔠.sHS L ∧ Fixed 𝔠.Gr E L ∧
      𝔠.sval L = closure (level 𝔠.Gr 𝔠.vHS 𝔠.vval E) ∩ 𝔠.inN := by
  obtain ⟨L₀, hL₀, hL₀f, hL₀v⟩ := D.exists_name_level hE
  -- `¬ ∃ n, ¬ ∃ y ∈ H^N, y ∈ S ∧ ‖x - y‖ < 1/(n+1)`; inside, `y` is vector `0`, `x` is `1`.
  let φ : Fml 0 1 1 := .not (.exNat (.not (.exVec (.and (.mem 0 0) (.distLt 1 0 0)))))
  obtain ⟨K, hK, hKf, hKv⟩ := D.sep (b := 0) hE φ ![] ![L₀] (fun i ↦ i.elim0)
    (by intro j; fin_cases j; exact ⟨hL₀, hL₀f⟩)
  refine ⟨K, hK, hKf, hKv.trans ?_⟩
  ext x
  simp only [φ, Fml.Holds, Set.mem_ofPred_eq, Set.mem_inter_iff, Function.comp_apply,
    Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero, hL₀v]
  push Not
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨Metric.mem_closure_iff.2 fun ε hε ↦ ?_, hx⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨y, -, hy, hxy⟩ := h n
    exact ⟨y, hy, by rw [dist_eq_norm]; exact hxy.trans hn⟩
  · rintro ⟨hx, hxN⟩
    refine ⟨hxN, fun n ↦ ?_⟩
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨y, mem_inN_of_mem_level hy, hy, by rwa [dist_eq_norm] at hxy⟩

end DefData

/-! ### Consistency: `DefData` for `trivialSystem` -/

/-- **Consistency of the Stage 2 primitives.** `trivialSystem` (where `inN = H`, every set is
named and every vector lies in every level) carries `DefData` for every complete `H`:
σ-completeness is completeness of `H` (a Cauchy sequence of points `x_n ∈ C_n`).
The instance is trivial (`N = V[G]`), so it does not test Cohen symmetry. (`gaussSystem` does
*not* carry `DefData`: it has only three kinds of named sets, so `sep` fails, e.g. for the open
unit ball.) -/
theorem trivialDefData {X : Type*} (a : ℕ → ℕ → X) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (E₀ : Finset ℕ) :
    DefData (trivialSystem a H E₀).toSymmetricCore where
  zero_mem_inN := Set.mem_univ _
  add_mem_inN _ _ := Set.mem_univ _
  smul_mem_inN _ _ _ _ := Set.mem_univ _
  sep {_ _ _} _ φ v s _ _ := ⟨⟨_⟩, trivial, fun _ _ _ ↦ rfl, rfl⟩
  mem_level_of_singleton {_ _ z} _ _ _ _ := ⟨⟨z⟩, trivial, fun _ _ _ ↦ rfl, rfl⟩
  exists_name_level {E} _ := ⟨⟨_⟩, trivial, fun _ _ _ ↦ rfl, rfl⟩
  sigma_complete {E b c} _ φ v s _ _ := by
    intro C hne hdec hcl hdiam
    choose x hx using hne
    have hanti : Antitone C := antitone_nat_of_succ_le hdec
    have hcau : CauchySeq x := by
      refine Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := hdiam ε hε
      exact ⟨N, fun n hn ↦ by rw [dist_eq_norm]; exact hN _ (hanti hn (hx n)) _ (hx N)⟩
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcau
    refine ⟨z, Set.mem_univ _, fun n ↦ hcl n ⟨?_, Set.mem_univ _⟩⟩
    exact mem_closure_of_tendsto hz
      (Filter.eventually_atTop.2 ⟨n, fun m hm ↦ hanti hm (hx m)⟩)

/-- The interface with the Stage 2 primitives has an instance (on `ℂ`, any generic, any `E₀`). -/
theorem defData_nonempty {X : Type*} (a : ℕ → ℕ → X) (E₀ : Finset ℕ) :
    ∃ 𝔠 : SymmetricCore a ℂ E₀ (TrivName ℂ) (TrivName (Set ℂ)), DefData 𝔠 :=
  ⟨(trivialSystem a ℂ E₀).toSymmetricCore, trivialDefData a ℂ E₀⟩

end OnbCohen
