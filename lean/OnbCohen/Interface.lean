import OnbCohen.Conditions

/-!
# The symmetric-system interface (Stage 1, Push 5)

The general forcing facts that the note `onb-cohen.tex` cites as standard, stated as the fields of
one structure `SymmetricSystem`. Lemma O (4.1) and Corollary CS (5.1) are **not** fields: they are
to be proved from this interface (Push 6).

**Viewpoint.** Lean's logic plays `V[G]`, so Lean's `ℂ` is `ℂ^{V[G]}`, which is strictly bigger
than `ℂ^N` (a real coding the sequence of generic reals lies in `V[G]` but not in `N`). Hence the
vectors `H^N` of the Hilbert space `H ∈ N` are *not* closed under Lean's scalars (Audit O), and
Lean's type `H` is read as the **`V[G]`-completion of `H^N`** (so `[CompleteSpace H]` is
assumed), with `inN : Set H` the subset `H^N` (dense in the intended reading, but no field says so
yet: the final assembly must add it, Audit O2). Norm, inner product and the closure of a set
of `N`-vectors, intersected with `inN`, are those of `N` (they are absolute). Every name value
lies in `inN`. The generic is given by its rows `a : ℕ → ℕ → X` (for an arbitrary value type
`X`, e.g. `Bool` in Cohen's model or stage-`α` values in the Holy–Schilhan model), and `p ∈ G`
is `InG a p`.

**Names.** `VN` is a type of names for vectors and `SN` a type of names for sets of vectors, each
with an action of `Perm ℕ`. In the intended model these are the `ℙ`-names of rank below a fixed
limit cutoff `κ > max(θ, rk Ḣ) + ω²` (so they form a set, not a class; a limit, so that the
finitely many extra ranks of constructions like the orbit name stay below it), built in `V[G]`, with the
recursive action `π ẋ = {(π ẏ, π p)}`, and `HS` is "lies in `V` and is hereditarily symmetric".
Only the permutations in the subgroup `Gr` (intended: `Sym(ω) ∩ V`) are used for symmetry; a
permutation not in `V` would send `V`-names to non-names, so every symmetry field is restricted to
`Gr`. `Gr` contains all transpositions, which is all the paper's arguments need (Steps 5–6, F2).

**Statements.** `Stmt` is the small language of the statements forced in Lemma O and
Corollary CS. Each is a bounded statement about vectors of `H`, so its truth in `N` is its truth
in `V[G]`; `Stmt.Holds` *defines* that truth from the values of the names.

**Supports.** `level Gr vHS vval E` is the paper's `S_E` (values of HS names fixed by `fix(E)`;
a subset of `inN`), and `SymmetricSystem.L E = closure (S E)` is the closure of `L_E` in the
completion (the paper's `L_E` is `L E ∩ inN`, which is dense in `L E`, so orthogonality to either
is the same). Both are definitions, not fields.
-/

namespace OnbCohen

open Equiv

/-! ### Fixedness -/

/-- `x` is fixed by every permutation of `fix(E)` that lies in the permutation group `Gr`. -/
def Fixed {X : Type*} [MulAction (Perm ℕ) X] (Gr : Subgroup (Perm ℕ)) (E : Finset ℕ) (x : X) :
    Prop :=
  ∀ π ∈ fix E, π ∈ Gr → π • x = x

lemma Fixed.mono {X : Type*} [MulAction (Perm ℕ) X] {Gr : Subgroup (Perm ℕ)} {E E' : Finset ℕ}
    {x : X} (hx : Fixed Gr E x) (h : E ⊆ E') : Fixed Gr E' x :=
  fun π hπ hG ↦ hx π (fix_anti h hπ) hG

/-- If `x` is fixed by `fix(E)` and `π ∈ Gr`, then `π x` is fixed by `fix(π[E])`
(`π fix(E) π⁻¹ = fix(π[E])`). -/
lemma Fixed.smul {X : Type*} [MulAction (Perm ℕ) X] {Gr : Subgroup (Perm ℕ)} {E : Finset ℕ}
    {x : X} (hx : Fixed Gr E x) {π : Perm ℕ} (hπ : π ∈ Gr) : Fixed Gr (E.image π) (π • x) := by
  intro σ hσ hσG
  have h1 : π⁻¹ * σ * π ∈ fix E := by
    intro n hn
    have : σ (π n) = π n := hσ _ (Finset.mem_image_of_mem π hn)
    simp [Perm.mul_apply, this]
  have h2 : π⁻¹ * σ * π ∈ Gr := Gr.mul_mem (Gr.mul_mem (Gr.inv_mem hπ) hσG) hπ
  have h3 := hx _ h1 h2
  calc σ • π • x = π • (π⁻¹ * σ * π) • x := by
        rw [← mul_smul, ← mul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
    _ = π • x := by rw [h3]

/-! ### Ground-model permutations: finite agreement -/

/-- A group containing all transpositions contains, for any permutation `π` and finite `X`, a
permutation agreeing with `π` on `X` (a product of transpositions). Used to replace the
permutations built in `Conditions.lean` by ground-model ones. -/
theorem exists_mem_eqOn (Gr : Subgroup (Perm ℕ)) (hswap : ∀ i j : ℕ, swap i j ∈ Gr)
    (π : Perm ℕ) (X : Finset ℕ) : ∃ σ ∈ Gr, ∀ x ∈ X, σ x = π x := by
  classical
  induction X using Finset.induction_on with
  | empty => exact ⟨1, Gr.one_mem, by simp⟩
  | insert y X hy ih =>
    obtain ⟨σ, hσG, hσ⟩ := ih
    refine ⟨swap (σ y) (π y) * σ, Gr.mul_mem (hswap _ _) hσG, ?_⟩
    intro x hx
    rw [Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · simp [Perm.mul_apply]
    · have hxy : x ≠ y := fun h ↦ hy (h ▸ hx)
      rw [Perm.mul_apply, hσ x hx]
      refine swap_apply_of_ne_of_ne ?_ ?_
      · rw [← hσ x hx]; exact fun h ↦ hxy (σ.injective h)
      · exact fun h ↦ hxy (π.injective h)

/-- The action on a condition only depends on the permutation on the rows of the condition. -/
lemma Cond.smul_congr {X : Type*} {π σ : Perm ℕ} {p : Cond X}
    (h : ∀ n ∈ p.rows, π n = σ n) :
    π • p = σ • p := by
  refine Cond.ext' fun ⟨n, m⟩ ↦ ?_
  rw [Cond.smul_apply, Cond.smul_apply]
  by_cases hn : π⁻¹ n ∈ p.rows
  · have h1 := h _ hn
    rw [perm_apply_inv] at h1
    have : σ⁻¹ n = π⁻¹ n := by rw [Perm.inv_eq_iff_eq]; exact h1
    rw [this]
  · by_cases hn' : σ⁻¹ n ∈ p.rows
    · have h1 := h _ hn'
      rw [perm_apply_inv] at h1
      have : π⁻¹ n = σ⁻¹ n := by rw [Perm.inv_eq_iff_eq]; exact h1.symm
      exact absurd (this ▸ hn') hn
    · rw [Cond.apply_eq_none_of_not_mem_rows hn, Cond.apply_eq_none_of_not_mem_rows hn']

/-- The empty condition (in every generic). -/
def Cond.empty {X : Type*} : Cond X := ⟨fun _ ↦ none, by simp⟩

lemma inG_empty {X : Type*} (a : ℕ → ℕ → X) : InG a (Cond.empty : Cond X) :=
  fun _ _ _ h ↦ by simp [Cond.empty] at h

/-! ### Statements -/

/-- The statements forced in Lemma O and Corollary CS (names `VN` for vectors, `SN` for sets):
* `inH ẋ`: `ẋ ∈ Ḣ`;
* `orth ẋ L̇`: `ẋ ∈ Ḣ` and `ẋ ⊥` every vector of `L̇ ∩ Ḣ`;
* `reIpGt ẋ ẏ c`: `ẋ, ẏ ∈ Ḣ` and `Re⟨ẋ, ẏ⟩ > c` (`c` rational, a check name);
* `normCombLt [(λⱼ, ẋⱼ)] ε`: all `ẋⱼ ∈ Ḣ` and `‖Σ λⱼ ẋⱼ‖ < ε` (rational `λⱼ`, `ε`);
* `and φ ψ`. -/
inductive Stmt (VN SN : Type*) where
  | inH (x : VN)
  | orth (x : VN) (L : SN)
  | reIpGt (x y : VN) (c : ℚ)
  | normCombLt (l : List (ℚ × VN)) (ε : ℚ)
  | and (φ ψ : Stmt VN SN)

namespace Stmt

section Action

variable {VN SN : Type*} [MulAction (Perm ℕ) VN] [MulAction (Perm ℕ) SN]

/-- Permutations act on statements through their names (rationals are check names, fixed). -/
def smul (π : Perm ℕ) : Stmt VN SN → Stmt VN SN
  | inH x => inH (π • x)
  | orth x L => orth (π • x) (π • L)
  | reIpGt x y c => reIpGt (π • x) (π • y) c
  | normCombLt l ε => normCombLt (l.map fun t ↦ (t.1, π • t.2)) ε
  | and φ ψ => and (smul π φ) (smul π ψ)

lemma one_smul' (φ : Stmt VN SN) : smul 1 φ = φ := by
  induction φ with
  | inH x => simp [smul]
  | orth x L => simp [smul]
  | reIpGt x y c => simp [smul]
  | normCombLt l ε => simp [smul]
  | and φ ψ ihφ ihψ => simp [smul, ihφ, ihψ]

lemma mul_smul' (π σ : Perm ℕ) (φ : Stmt VN SN) : smul (π * σ) φ = smul π (smul σ φ) := by
  induction φ with
  | inH x => simp [smul, mul_smul]
  | orth x L => simp [smul, mul_smul]
  | reIpGt x y c => simp [smul, mul_smul]
  | normCombLt l ε => simp [smul, mul_smul, List.map_map, Function.comp_def]
  | and φ ψ ihφ ihψ => simp [smul, ihφ, ihψ]

instance : MulAction (Perm ℕ) (Stmt VN SN) where
  smul := smul
  one_smul := one_smul'
  mul_smul := mul_smul'

@[simp] lemma smul_inH (π : Perm ℕ) (x : VN) : π • (inH x : Stmt VN SN) = inH (π • x) := rfl
@[simp] lemma smul_orth (π : Perm ℕ) (x : VN) (L : SN) :
    π • (orth x L : Stmt VN SN) = orth (π • x) (π • L) := rfl
@[simp] lemma smul_reIpGt (π : Perm ℕ) (x y : VN) (c : ℚ) :
    π • (reIpGt x y c : Stmt VN SN) = reIpGt (π • x) (π • y) c := rfl
@[simp] lemma smul_normCombLt (π : Perm ℕ) (l : List (ℚ × VN)) (ε : ℚ) :
    π • (normCombLt l ε : Stmt VN SN) = normCombLt (l.map fun t ↦ (t.1, π • t.2)) ε := rfl
@[simp] lemma smul_and (π : Perm ℕ) (φ ψ : Stmt VN SN) : π • and φ ψ = and (π • φ) (π • ψ) := rfl

/-- If the actions on names are trivial, so is the action on statements. -/
lemma smul_eq_self_of_trivial (hV : ∀ (π : Perm ℕ) (x : VN), π • x = x)
    (hS : ∀ (π : Perm ℕ) (L : SN), π • L = L) (π : Perm ℕ) (φ : Stmt VN SN) : π • φ = φ := by
  induction φ with
  | inH x => simp [hV]
  | orth x L => simp [hV, hS]
  | reIpGt x y c => simp [hV]
  | normCombLt l ε => simp [hV]
  | and φ ψ ihφ ihψ => simp [ihφ, ihψ]

/-! Fixedness of statements from fixedness of their names. -/

variable {Gr : Subgroup (Perm ℕ)} {E : Finset ℕ}

lemma fixed_inH {x : VN} (hx : Fixed Gr E x) : Fixed Gr E (inH x : Stmt VN SN) :=
  fun π hπ hG ↦ by simp [hx π hπ hG]

lemma fixed_orth {x : VN} {L : SN} (hx : Fixed Gr E x) (hL : Fixed Gr E L) :
    Fixed Gr E (orth x L : Stmt VN SN) :=
  fun π hπ hG ↦ by simp [hx π hπ hG, hL π hπ hG]

lemma fixed_reIpGt {x y : VN} (hx : Fixed Gr E x) (hy : Fixed Gr E y) (c : ℚ) :
    Fixed Gr E (reIpGt x y c : Stmt VN SN) :=
  fun π hπ hG ↦ by simp [hx π hπ hG, hy π hπ hG]

lemma fixed_normCombLt {l : List (ℚ × VN)} (hl : ∀ t ∈ l, Fixed Gr E t.2) (ε : ℚ) :
    Fixed Gr E (normCombLt l ε : Stmt VN SN) := by
  intro π hπ hG
  simp only [smul_normCombLt, normCombLt.injEq, and_true]
  conv_rhs => rw [← List.map_id l]
  refine List.map_congr_left fun t ht ↦ ?_
  simp [hl t ht π hπ hG]

lemma fixed_and {φ ψ : Stmt VN SN} (hφ : Fixed Gr E φ) (hψ : Fixed Gr E ψ) :
    Fixed Gr E (and φ ψ) :=
  fun π hπ hG ↦ by simp [hφ π hπ hG, hψ π hπ hG]

end Action

section HS

variable {VN SN : Type*}

/-- All names occurring in the statement satisfy the HS predicates. -/
def AllHS (vHS : VN → Prop) (sHS : SN → Prop) : Stmt VN SN → Prop
  | inH x => vHS x
  | orth x L => vHS x ∧ sHS L
  | reIpGt x y _ => vHS x ∧ vHS y
  | normCombLt l _ => ∀ t ∈ l, vHS t.2
  | and φ ψ => AllHS vHS sHS φ ∧ AllHS vHS sHS ψ

lemma AllHS.smul [MulAction (Perm ℕ) VN] [MulAction (Perm ℕ) SN] {vHS : VN → Prop}
    {sHS : SN → Prop} {π : Perm ℕ} (hV : ∀ x, vHS x → vHS (π • x))
    (hS : ∀ L, sHS L → sHS (π • L)) {φ : Stmt VN SN} (h : φ.AllHS vHS sHS) :
    (π • φ).AllHS vHS sHS := by
  induction φ with
  | inH x => exact hV x h
  | orth x L => exact ⟨hV x h.1, hS L h.2⟩
  | reIpGt x y c => exact ⟨hV x h.1, hV y h.2⟩
  | normCombLt l ε =>
    intro t ht
    simp only [List.mem_map] at ht
    obtain ⟨s, hs, rfl⟩ := ht
    exact hV _ (h s hs)
  | and φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩

/-- Truth of a statement, defined from the values of its names (`vval ẋ = some h` means
`ẋ^G = h ∈ H^N`; `sval L̇ = L̇^G ∩ H^N`). These statements are bounded in `H^N` with rational
parameters, so truth in `N` equals truth in `V[G]`. Orthogonality is `⟪y, x⟫ = 0` for `y ∈ L`,
as in `Submodule.mem_orthogonal`. -/
def Holds {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (vval : VN → Option H) (sval : SN → Set H) : Stmt VN SN → Prop
  | inH x => ∃ h, vval x = some h
  | orth x L => ∃ h, vval x = some h ∧ ∀ y ∈ sval L, inner ℂ y h = 0
  | reIpGt x y c => ∃ hx hy, vval x = some hx ∧ vval y = some hy ∧ (c : ℝ) < (inner ℂ hx hy).re
  | normCombLt l ε => (∀ t ∈ l, ∃ h, vval t.2 = some h) ∧
      ‖(l.map fun t ↦ (t.1 : ℂ) • (vval t.2).getD 0).sum‖ < (ε : ℝ)
  | and φ ψ => Holds vval sval φ ∧ Holds vval sval ψ

end HS

end Stmt

/-- The paper's `S_E`: the vectors of `H` with an HS name fixed by `fix(E)`. -/
def level {H VN : Type*} [MulAction (Perm ℕ) VN] (Gr : Subgroup (Perm ℕ)) (vHS : VN → Prop)
    (vval : VN → Option H) (E : Finset ℕ) : Set H :=
  {h | ∃ x, vHS x ∧ Fixed Gr E x ∧ vval x = some h}

/-! ### The interface -/

/-- **The core of a symmetric system** (Stage 2, Push 9d; generalized in Push H4a): all fields of
`SymmetricSystem` except the seven closure facts about the levels `S_E` (`zero_mem_level`,
`add_mem_level`, `ratSmul_mem_level`, `I_smul_mem_level`, `exists_name_closure`,
`exists_leastNorm`, `exists_proj`), which Stage 2 derives from `DefData` (see `DefData.toSystem`
in `Stage2.lean`). The fields are the forcing facts (truth lemma, F1, F2), the names and their
values, and the orbit name of Step 2 (`exists_level` was dropped in Push H4a and is passed as an
explicit hypothesis only to the theorems that need `⋃_E S_E = inN`). Their meaning is exactly as
in `SymmetricSystem`. -/
structure SymmetricCore {X : Type*} (a : ℕ → ℕ → X) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (E₀ : Finset ℕ) (VN SN : Type*)
    [MulAction (Perm ℕ) VN] [MulAction (Perm ℕ) SN] where
  /-- The ground-model permutations `Sym(ω) ∩ V` (§2.2). -/
  Gr : Subgroup (Perm ℕ)
  /-- Transpositions lie in `V` (they are finite objects). -/
  swap_mem : ∀ i j : ℕ, swap i j ∈ Gr
  /-- Hereditarily symmetric vector names. -/
  vHS : VN → Prop
  /-- Hereditarily symmetric set names. -/
  sHS : SN → Prop
  /-- `HS` is closed under the action of `Sym(ω) ∩ V` (standard: `π` maps symmetric names to
  symmetric names because the filter of subgroups is normal). -/
  vHS_smul : ∀ π ∈ Gr, ∀ x, vHS x → vHS (π • x)
  /-- Same for set names. -/
  sHS_smul : ∀ π ∈ Gr, ∀ L, sHS L → sHS (π • L)
  /-- The vectors of `H^N`, inside its `V[G]`-completion `H`. -/
  inN : Set H
  /-- The value of a vector name: `some (ẋ^G)` if `ẋ^G ∈ H^N`, else `none`. -/
  vval : VN → Option H
  /-- Values of vector names are vectors of `N`. -/
  vval_mem : ∀ {x : VN} {h : H}, vval x = some h → h ∈ inN
  /-- The value of a set name, intersected with `H^N`: `L̇^G ∩ H^N`. -/
  sval : SN → Set H
  /-- Values of set names consist of vectors of `N`. -/
  sval_subset : ∀ L : SN, sval L ⊆ inN
  /-- The symmetric forcing relation `p ⊩ φ` (relativized to `N`) for our statements. -/
  Forces : Cond X → Stmt VN SN → Prop
  /-- Stronger conditions force more (`p ⊆ q` means `q` extends `p`). Standard. -/
  forces_mono : ∀ {p q : Cond X} {φ : Stmt VN SN}, p ⊆ q → Forces p φ → Forces q φ
  /-- `p ⊩ φ ∧ ψ` iff `p ⊩ φ` and `p ⊩ ψ`. Standard (definition of forcing). -/
  forces_and : ∀ {p : Cond X} {φ ψ : Stmt VN SN},
    Forces p (.and φ ψ) ↔ Forces p φ ∧ Forces p ψ
  /-- Truth lemma, forcing ⟹ truth: if `p ∈ G` and `p ⊩ φ` (names in HS) then `N ⊨ φ`. -/
  truth : ∀ {p : Cond X} {φ : Stmt VN SN}, φ.AllHS vHS sHS → InG a p → Forces p φ →
    φ.Holds vval sval
  /-- Truth lemma, truth ⟹ forcing: if `N ⊨ φ` (names in HS) then some `p ∈ G` forces `φ`. -/
  exists_forces : ∀ {φ : Stmt VN SN}, φ.AllHS vHS sHS → φ.Holds vval sval →
    ∃ p, InG a p ∧ Forces p φ
  /-- (F1) Symmetry lemma, for ground-model `π` fixing `Ḣ` (i.e. `π ∈ fix(E₀)`: every statement
  mentions `Ḣ`, its operations or inner product). The converse follows using `π⁻¹`. -/
  forces_smul : ∀ {π : Perm ℕ} {p : Cond X} {φ : Stmt VN SN},
    π ∈ Gr → π ∈ fix E₀ → φ.AllHS vHS sHS → Forces p φ → Forces (π • p) (π • φ)
  /-- (F2) Restriction (Jech, Lemma 5.24): if the names of `φ` are HS and fixed by `fix(E)` with
  `E₀ ⊆ E` (so `Ḣ` is fixed too), then `p ⊩ φ` implies `p_E ⊩ φ`. -/
  forces_restrict : ∀ {E : Finset ℕ} {p : Cond X} {φ : Stmt VN SN},
    E₀ ⊆ E → φ.AllHS vHS sHS → Fixed Gr E φ → Forces p φ → Forces (p.restrict E) φ
  /-- Step 2's orbit name `K̇ = {(π ẋ, π q) : π ∈ fix(D) ∩ V}`: it lies in `V` (rank below `κ`), is
  HS (its elements `π ẋ` are HS) and is fixed by `fix(D)`; its value `K̇^G ∩ H^N` is computed by
  the definition of `K̇^G`. -/
  exists_orbit_name : ∀ {x : VN}, vHS x → ∀ (D : Finset ℕ) (q : Cond X),
    ∃ K, sHS K ∧ Fixed Gr D K ∧
      sval K = {h | ∃ π ∈ fix D, π ∈ Gr ∧ InG a (π • q) ∧ vval (π • x) = some h}

/-- **A symmetric system** for a symmetric model `N` over value type `X`, the Hilbert space
`H ∈ N` (with names `Ḣ` fixed by `fix(E₀)`) and the generic with rows `a`. Lean's `H` is the
`V[G]`-completion of `H^N`, and `inN` is `H^N` (see the module docstring). Every field is a
standard forcing or choice-free Hilbert-space fact cited in §2–§3 of the note; Lemma O and
Corollary CS are not assumed. Density of the generic (F4) is *not* a field: it is the separate
hypothesis `Dense a`. Since Push 9d it `extends SymmetricCore` by the seven closure facts about
`S_E`. -/
structure SymmetricSystem {X : Type*} (a : ℕ → ℕ → X) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (E₀ : Finset ℕ) (VN SN : Type*)
    [MulAction (Perm ℕ) VN] [MulAction (Perm ℕ) SN] extends
    SymmetricCore a H E₀ VN SN where
  /-- Lemma ev(d) / (F3): `0 ∈ S_E` (`0` is definable from `Ḣ`). -/
  zero_mem_level : ∀ {E : Finset ℕ}, E₀ ⊆ E → (0 : H) ∈ level Gr vHS vval E
  /-- Lemma ev(d) / (F3): `S_E` is closed under addition (the sum is definable from the two
  names and `Ḣ`, all fixed by `fix(E)`). -/
  add_mem_level : ∀ {E : Finset ℕ}, E₀ ⊆ E → ∀ {x y : H}, x ∈ level Gr vHS vval E →
    y ∈ level Gr vHS vval E → x + y ∈ level Gr vHS vval E
  /-- Lemma ev(d) / (F3): `S_E` is closed under rational scalars. -/
  ratSmul_mem_level : ∀ {E : Finset ℕ}, E₀ ⊆ E → ∀ (c : ℚ) {x : H},
    x ∈ level Gr vHS vval E → (c : ℂ) • x ∈ level Gr vHS vval E
  /-- Lemma ev(d) / (F3): `S_E` is closed under multiplication by `i` (with the rationals: under
  `ℚ(i)`-scalars). -/
  I_smul_mem_level : ∀ {E : Finset ℕ}, E₀ ⊆ E → ∀ {x : H},
    x ∈ level Gr vHS vval E → Complex.I • x ∈ level Gr vHS vval E
  /-- Lemma ev(d): `L_E = cl S_E` (closure in `H^N`) has an HS name fixed by `fix(E)` (by (F3),
  since `S_E ∈ N` has one, via the evaluation map `Ev`). The closure in `H^N` is the closure in
  the completion intersected with `H^N`. -/
  exists_name_closure : ∀ {E : Finset ℕ}, E₀ ⊆ E →
    ∃ L, sHS L ∧ Fixed Gr E L ∧ sval L = closure (level Gr vHS vval E) ∩ inN
  /-- (H1) + (F3), as used in Step 3: if `K ⊆ H^N` is nonempty with an HS name fixed by `fix(E)`,
  its closed convex hull `C^N` in `N` has a least-norm point `z` (H1, by σ-completeness, in `N`),
  and `z`, being definable from `K̇` and `Ḣ`, lies in `S_E` (F3). The closed convex hull `C` in
  the completion (real weights from `V[G]`) is bigger than `C^N`, but `C^N ⊆ C` is dense in it
  (rational convex combinations are dense in `C`), so `z` is also the least-norm point of `C`. -/
  exists_leastNorm : ∀ {E : Finset ℕ} {K : SN}, E₀ ⊆ E → sHS K → Fixed Gr E K →
    (sval K).Nonempty → ∃ z ∈ closure (convexHull ℝ (sval K)),
      (∀ w ∈ closure (convexHull ℝ (sval K)), ‖z‖ ≤ ‖w‖) ∧ z ∈ level Gr vHS vval E
  /-- (H2) + (F3), as used in Corollary CS: for `E₀ ⊆ D ⊆ E` and `v ∈ S_E`, the orthogonal
  projection `w = P_D v` exists (H2 in `N`) and lies in `S_E` (definable from `v` and `L̇_D`,
  both fixed by `fix(E)`). Here `w ∈ L_D` and `v - w ⊥ L_D`; by continuity also `v - w ⊥` the
  closure of `S_D` in the completion. -/
  exists_proj : ∀ {D E : Finset ℕ}, E₀ ⊆ D → D ⊆ E → ∀ v ∈ level Gr vHS vval E,
    ∃ w ∈ level Gr vHS vval E, w ∈ closure (level Gr vHS vval D) ∧
      ∀ y ∈ closure (level Gr vHS vval D), inner ℂ y (v - w) = 0

namespace SymmetricCore

variable {X : Type*} {a : ℕ → ℕ → X} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {E₀ : Finset ℕ} {VN SN : Type*}
  [MulAction (Perm ℕ) VN] [MulAction (Perm ℕ) SN] (𝔠 : SymmetricCore a H E₀ VN SN)

/-- Truth in `N` of a statement (core version; `SymmetricSystem.Holds` is the same). -/
abbrev Holds (φ : Stmt VN SN) : Prop := φ.Holds 𝔠.vval 𝔠.sval

/-- All names of `φ` are HS (core version). -/
abbrev AllHS (φ : Stmt VN SN) : Prop := φ.AllHS 𝔠.vHS 𝔠.sHS

/-- `S_E` (core version; `SymmetricSystem.S` is the same). -/
abbrev S (E : Finset ℕ) : Set H := level 𝔠.Gr 𝔠.vHS 𝔠.vval E

/-- `L_E = cl S_E` (core version). -/
abbrev L (E : Finset ℕ) : Set H := closure (𝔠.S E)

end SymmetricCore

namespace SymmetricSystem

variable {X : Type*} {a : ℕ → ℕ → X} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {E₀ : Finset ℕ} {VN SN : Type*}
  [MulAction (Perm ℕ) VN] [MulAction (Perm ℕ) SN] (𝔖 : SymmetricSystem a H E₀ VN SN)

/-- Truth in `N` of a statement. -/
abbrev Holds (φ : Stmt VN SN) : Prop := φ.Holds 𝔖.vval 𝔖.sval

/-- All names of `φ` are HS. -/
abbrev AllHS (φ : Stmt VN SN) : Prop := φ.AllHS 𝔖.vHS 𝔖.sHS

/-- `S_E`. -/
abbrev S (E : Finset ℕ) : Set H := level 𝔖.Gr 𝔖.vHS 𝔖.vval E

/-- `L_E = cl S_E`. -/
abbrev L (E : Finset ℕ) : Set H := closure (𝔖.S E)

lemma S_mono {E E' : Finset ℕ} (h : E ⊆ E') : 𝔖.S E ⊆ 𝔖.S E' := by
  rintro v ⟨x, hx, hfix, hv⟩
  exact ⟨x, hx, hfix.mono h, hv⟩

lemma L_mono {E E' : Finset ℕ} (h : E ⊆ E') : 𝔖.L E ⊆ 𝔖.L E' :=
  closure_mono (𝔖.S_mono h)

lemma S_subset_L (E : Finset ℕ) : 𝔖.S E ⊆ 𝔖.L E := subset_closure

lemma S_subset_inN (E : Finset ℕ) : 𝔖.S E ⊆ 𝔖.inN := by
  rintro v ⟨x, -, -, hv⟩
  exact 𝔖.vval_mem hv

/-- `S_E ⊆ L_E ∩ H^N`: the value of the name of `L_E` contains `S_E`. -/
lemma S_subset_L_inter_inN (E : Finset ℕ) : 𝔖.S E ⊆ 𝔖.L E ∩ 𝔖.inN :=
  fun _ hv ↦ ⟨𝔖.S_subset_L E hv, 𝔖.S_subset_inN E hv⟩

/-- Orthogonality to `S_E` gives orthogonality to its closure `L_E` (continuity). -/
lemma orth_L_of_orth_S {E : Finset ℕ} {h : H} (h0 : ∀ y ∈ 𝔖.S E, inner ℂ y h = 0) :
    ∀ y ∈ 𝔖.L E, inner ℂ y h = 0 := fun _ hy ↦
  closure_minimal (t := {y | inner ℂ y h = 0}) h0
    (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hy

lemma allHS_smul {π : Perm ℕ} (hπ : π ∈ 𝔖.Gr) {φ : Stmt VN SN} (h : 𝔖.AllHS φ) :
    𝔖.AllHS (π • φ) :=
  Stmt.AllHS.smul (𝔖.vHS_smul π hπ) (𝔖.sHS_smul π hπ) h

/-- (F1) as an equivalence. -/
lemma forces_smul_iff {π : Perm ℕ} (hπG : π ∈ 𝔖.Gr) (hπ : π ∈ fix E₀) {p : Cond X}
    {φ : Stmt VN SN} (h : 𝔖.AllHS φ) : 𝔖.Forces (π • p) (π • φ) ↔ 𝔖.Forces p φ := by
  refine ⟨fun hf ↦ ?_, 𝔖.forces_smul hπG hπ h⟩
  have := 𝔖.forces_smul (𝔖.Gr.inv_mem hπG) ((fix E₀).inv_mem hπ) (𝔖.allHS_smul hπG h) hf
  simpa [smul_smul] using this

/-- **Step 1 pattern.** A true statement with HS names fixed by `fix(E)`, `E₀ ⊆ E`, is forced by
a condition in `G` whose rows lie in `E` (truth lemma + F2). -/
theorem exists_forces_rows {E : Finset ℕ} (hE : E₀ ⊆ E) {φ : Stmt VN SN} (hHS : 𝔖.AllHS φ)
    (hfix : Fixed 𝔖.Gr E φ) (hφ : 𝔖.Holds φ) :
    ∃ p, InG a p ∧ p.rows ⊆ E ∧ 𝔖.Forces p φ := by
  obtain ⟨p, hpG, hp⟩ := 𝔖.exists_forces hHS hφ
  refine ⟨p.restrict E, hpG.restrict E, fun n hn ↦ ?_, 𝔖.forces_restrict hE hHS hfix hp⟩
  exact (Finset.mem_inter.1 (Cond.rows_restrict_subset p E hn)).1

/-- A ground-model permutation agreeing with a given one on a finite set. -/
lemma exists_mem_Gr_eqOn (π : Perm ℕ) (X : Finset ℕ) : ∃ σ ∈ 𝔖.Gr, ∀ x ∈ X, σ x = π x :=
  exists_mem_eqOn 𝔖.Gr 𝔖.swap_mem π X

/-! ### `L_E` is a closed subspace with an orthogonal projection -/

section Subspace

variable {E : Finset ℕ}

lemma add_mem_L (hE : E₀ ⊆ E) {x y : H} (hx : x ∈ 𝔖.L E) (hy : y ∈ 𝔖.L E) :
    x + y ∈ 𝔖.L E :=
  map_mem_closure₂ continuous_add hx hy fun _ hu _ hv ↦ 𝔖.add_mem_level hE hu hv

lemma ratSmul_mem_L (hE : E₀ ⊆ E) (c : ℚ) {x : H} (hx : x ∈ 𝔖.L E) : (c : ℂ) • x ∈ 𝔖.L E :=
  map_mem_closure (continuous_const_smul _) hx fun _ hu ↦ 𝔖.ratSmul_mem_level hE c hu

lemma I_smul_mem_L (hE : E₀ ⊆ E) {x : H} (hx : x ∈ 𝔖.L E) : Complex.I • x ∈ 𝔖.L E :=
  map_mem_closure (continuous_const_smul _) hx fun _ hu ↦ 𝔖.I_smul_mem_level hE hu

lemma realSmul_mem_L (hE : E₀ ⊆ E) (r : ℝ) {x : H} (hx : x ∈ 𝔖.L E) : (r : ℂ) • x ∈ 𝔖.L E := by
  have hT : IsClosed {r : ℝ | (r : ℂ) • x ∈ 𝔖.L E} :=
    isClosed_closure.preimage (Complex.continuous_ofReal.smul continuous_const)
  have hQ : Set.range (Rat.cast : ℚ → ℝ) ⊆ {r : ℝ | (r : ℂ) • x ∈ 𝔖.L E} := by
    rintro _ ⟨q, rfl⟩
    change ((q : ℝ) : ℂ) • x ∈ 𝔖.L E
    rw [Complex.ofReal_ratCast]
    exact 𝔖.ratSmul_mem_L hE q hx
  have := closure_minimal hQ hT
  rw [Rat.denseRange_cast.closure_range] at this
  exact this (Set.mem_univ r)

lemma smul_mem_L (hE : E₀ ⊆ E) (c : ℂ) {x : H} (hx : x ∈ 𝔖.L E) : c • x ∈ 𝔖.L E := by
  have h1 := 𝔖.realSmul_mem_L hE c.re hx
  have h2 := 𝔖.realSmul_mem_L hE c.im (𝔖.I_smul_mem_L hE hx)
  have := 𝔖.add_mem_L hE h1 h2
  rwa [smul_smul, ← add_smul, Complex.re_add_im] at this

/-- `L_E` as a (closed) complex subspace, for `E₀ ⊆ E`. -/
def Lsub (E : Finset ℕ) (hE : E₀ ⊆ E) : Submodule ℂ H where
  carrier := 𝔖.L E
  zero_mem' := subset_closure (𝔖.zero_mem_level hE)
  add_mem' := 𝔖.add_mem_L hE
  smul_mem' c _ hx := 𝔖.smul_mem_L hE c hx

lemma coe_Lsub (hE : E₀ ⊆ E) : (𝔖.Lsub E hE : Set H) = 𝔖.L E := rfl

lemma isClosed_Lsub (hE : E₀ ⊆ E) : IsClosed (𝔖.Lsub E hE : Set H) := isClosed_closure

/-- `L_E` has an orthogonal projection in Mathlib's sense: it is closed in the complete space `H`.
(On `L_E ∩ H^N` this projection is the paper's `P_E`, by `exists_proj`.) -/
instance hasOrthogonalProjection (hE : E₀ ⊆ E) : (𝔖.Lsub E hE).HasOrthogonalProjection := by
  have : CompleteSpace (𝔖.Lsub E hE) := (𝔖.isClosed_Lsub hE).completeSpace_coe
  infer_instance

end Subspace

end SymmetricSystem

/-! ### Consistency: a trivial instance -/

/-- Names with the trivial permutation action (for the consistency check only). -/
structure TrivName (α : Type*) where
  /-- The named object. -/
  val : α

instance {α : Type*} : MulAction (Perm ℕ) (TrivName α) where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

lemma TrivName.smul_eq {α : Type*} (π : Perm ℕ) (x : TrivName α) : π • x = x := rfl

/-- **Consistency of the interface.** Every complete complex inner product space carries a
symmetric system: names are the vectors (and sets) themselves with the trivial action, everything
is HS, `Ḣ` is fixed by everything, and `p ⊩ φ` means "`φ` is true". (Here `S_E = inN = H` for
every `E`, i.e. `N = V[G]`; see `gaussSystem` for an instance with `inN ≠ H`.) So the fields are not
contradictory. -/
noncomputable def trivialSystem {X : Type*} (a : ℕ → ℕ → X) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (E₀ : Finset ℕ) :
    SymmetricSystem a H E₀ (TrivName H) (TrivName (Set H)) where
  Gr := ⊤
  swap_mem _ _ := Subgroup.mem_top _
  vHS _ := True
  sHS _ := True
  vHS_smul _ _ _ _ := trivial
  sHS_smul _ _ _ _ := trivial
  inN := Set.univ
  vval := fun x ↦ some x.val
  vval_mem _ := Set.mem_univ _
  sval := fun L ↦ L.val
  sval_subset _ := Set.subset_univ _
  Forces := fun _ φ ↦ φ.Holds (fun x : TrivName H ↦ some x.val) (fun L : TrivName (Set H) ↦ L.val)
  forces_mono _ h := h
  forces_and := Iff.rfl
  truth _ _ h := h
  exists_forces _ h := ⟨Cond.empty, inG_empty a, h⟩
  forces_smul {π _ φ} _ _ _ h := by
    rwa [Stmt.smul_eq_self_of_trivial TrivName.smul_eq TrivName.smul_eq π φ]
  forces_restrict _ _ _ h := h
  zero_mem_level _ := ⟨⟨0⟩, trivial, fun _ _ _ ↦ rfl, rfl⟩
  add_mem_level {_} _ {x y} _ _ := ⟨⟨x + y⟩, trivial, fun _ _ _ ↦ rfl, rfl⟩
  ratSmul_mem_level {_} _ c {x} _ := ⟨⟨(c : ℂ) • x⟩, trivial, fun _ _ _ ↦ rfl, rfl⟩
  I_smul_mem_level {_} _ {x} _ := ⟨⟨Complex.I • x⟩, trivial, fun _ _ _ ↦ rfl, rfl⟩
  exists_name_closure {E} _ := ⟨⟨closure (level ⊤ (fun _ ↦ True)
    (fun x : TrivName H ↦ some x.val) E)⟩, trivial, fun _ _ _ ↦ rfl, (Set.inter_univ _).symm⟩
  exists_orbit_name {x} _ D q := ⟨⟨{h | ∃ π ∈ fix D, π ∈ (⊤ : Subgroup (Perm ℕ)) ∧
    InG a (π • q) ∧ some (π • x).val = some h}⟩, trivial, fun _ _ _ ↦ rfl, rfl⟩
  exists_leastNorm {E K} _ _ _ hne := by
    let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
    set C := closure (convexHull ℝ K.val)
    have hCne : C.Nonempty := (hne.mono (subset_convexHull ℝ _)).mono subset_closure
    obtain ⟨z, hzC, hz⟩ := exists_norm_eq_iInf_of_complete_convex hCne
      isClosed_closure.isComplete (convex_convexHull ℝ _).closure 0
    refine ⟨z, hzC, fun w hw ↦ ?_, ⟨z⟩, trivial, fun _ _ _ ↦ rfl, rfl⟩
    have hle : ⨅ w : C, ‖(0 : H) - w‖ ≤ ‖(0 : H) - w‖ :=
      ciInf_le ⟨0, by rintro _ ⟨w', rfl⟩; exact norm_nonneg _⟩ (⟨w, hw⟩ : C)
    rw [← hz] at hle
    simpa using hle
  exists_proj {D E} _ _ v _ := ⟨v, ⟨⟨v⟩, trivial, fun _ _ _ ↦ rfl, rfl⟩,
    subset_closure ⟨⟨v⟩, trivial, fun _ _ _ ↦ rfl, rfl⟩, fun _ _ ↦ by simp⟩

/-- In `trivialSystem`, every vector lies in level `∅`. -/
lemma trivialSystem_exists_level {X : Type*} (a : ℕ → ℕ → X) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (E₀ : Finset ℕ) :
    ∀ h ∈ (trivialSystem a H E₀).inN,
      ∃ E, h ∈ level (trivialSystem a H E₀).Gr (trivialSystem a H E₀).vHS
        (trivialSystem a H E₀).vval E :=
  fun h _ ↦ ⟨∅, ⟨h⟩, trivial, fun _ _ _ ↦ rfl, rfl⟩

/-- The interface has an instance (here on `ℂ` itself, for any generic and any `E₀`). -/
theorem symmetricSystem_nonempty {X : Type*} (a : ℕ → ℕ → X) (E₀ : Finset ℕ) :
    Nonempty (SymmetricSystem a ℂ E₀ (TrivName ℂ) (TrivName (Set ℂ))) :=
  ⟨trivialSystem a ℂ E₀⟩

/-! ### Consistency with a strictly smaller `N`-part: `ℚ(i)` inside `ℂ`

The trivial instance has `inN = H` (that is, `N = V[G]`), which hid the scalar bug of Audit O. Here
`H = ℂ` plays the completion and the Gaussian rationals `ℚ(i)` play `H^N`: a dense, proper subset
closed under `ℚ(i)`-scalars but not under `ℂ`-scalars. Names are elements of `ℚ(i)` and three
kinds of set names (`∅`, `ℚ(i)`, singletons), all with the trivial action; `p ⊩ φ` means
"`φ` is true". -/

/-- The Gaussian rationals `ℚ(i) ⊆ ℂ`. -/
def gaussRat : Set ℂ := {z | ∃ p q : ℚ, (p : ℂ) + q * Complex.I = z}

lemma zero_mem_gaussRat : (0 : ℂ) ∈ gaussRat := ⟨0, 0, by simp⟩

lemma add_mem_gaussRat {x y : ℂ} (hx : x ∈ gaussRat) (hy : y ∈ gaussRat) :
    x + y ∈ gaussRat := by
  obtain ⟨p, q, rfl⟩ := hx
  obtain ⟨p', q', rfl⟩ := hy
  exact ⟨p + p', q + q', by push_cast; ring⟩

lemma ratSmul_mem_gaussRat (c : ℚ) {x : ℂ} (hx : x ∈ gaussRat) : (c : ℂ) • x ∈ gaussRat := by
  obtain ⟨p, q, rfl⟩ := hx
  exact ⟨c * p, c * q, by rw [smul_eq_mul]; push_cast; ring⟩

lemma I_smul_mem_gaussRat {x : ℂ} (hx : x ∈ gaussRat) : Complex.I • x ∈ gaussRat := by
  obtain ⟨p, q, rfl⟩ := hx
  refine ⟨-q, p, ?_⟩
  rw [smul_eq_mul]
  push_cast
  linear_combination (-(q : ℂ)) * Complex.I_mul_I

/-- `√2 ∉ ℚ(i)`: the `N`-part is a proper subset. -/
lemma sqrt_two_not_mem_gaussRat : ((Real.sqrt 2 : ℝ) : ℂ) ∉ gaussRat := by
  rintro ⟨p, q, h⟩
  have h' : (p : ℝ) = Real.sqrt 2 := by simpa using congrArg Complex.re h
  exact irrational_sqrt_two ⟨p, h'⟩

/-- Set names for `gaussSystem`: `∅`, all of `ℚ(i)`, or a singleton of `ℚ(i)`. -/
inductive GaussSetName where
  | empty
  | all
  | single (z : gaussRat)

instance : MulAction (Perm ℕ) GaussSetName where
  smul _ L := L
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The value of a set name of `gaussSystem`. -/
def GaussSetName.val : GaussSetName → Set ℂ
  | empty => ∅
  | all => gaussRat
  | single z => {(z : ℂ)}

/-- The value of a vector name of `gaussSystem`. -/
def gaussVval (x : TrivName gaussRat) : Option ℂ := some (x.val : ℂ)

lemma mem_level_gauss {E : Finset ℕ} {h : ℂ} :
    h ∈ level ⊤ (fun _ ↦ True) gaussVval E ↔ h ∈ gaussRat := by
  refine ⟨?_, fun hh ↦ ⟨⟨⟨h, hh⟩⟩, trivial, fun _ _ _ ↦ rfl, rfl⟩⟩
  rintro ⟨x, -, -, hx⟩
  rw [gaussVval, Option.some.injEq] at hx
  exact hx ▸ x.val.2

/-- **Consistency with `inN ≠ H`.** A symmetric system on `ℂ` whose `N`-part is `ℚ(i)`. -/
noncomputable def gaussSystem {X : Type*} (a : ℕ → ℕ → X) (E₀ : Finset ℕ) :
    SymmetricSystem a ℂ E₀ (TrivName gaussRat) GaussSetName where
  Gr := ⊤
  swap_mem _ _ := Subgroup.mem_top _
  vHS _ := True
  sHS _ := True
  vHS_smul _ _ _ _ := trivial
  sHS_smul _ _ _ _ := trivial
  inN := gaussRat
  vval := gaussVval
  vval_mem {x _} hx := by
    rw [gaussVval, Option.some.injEq] at hx
    exact hx ▸ x.val.2
  sval := GaussSetName.val
  sval_subset L := by
    cases L with
    | empty => exact Set.empty_subset _
    | all => exact subset_rfl
    | single z => exact Set.singleton_subset_iff.2 z.2
  Forces _ φ := φ.Holds gaussVval GaussSetName.val
  forces_mono _ h := h
  forces_and := Iff.rfl
  truth _ _ h := h
  exists_forces _ h := ⟨Cond.empty, inG_empty a, h⟩
  forces_smul {π _ φ} _ _ _ h := by
    rwa [Stmt.smul_eq_self_of_trivial TrivName.smul_eq (fun _ _ ↦ rfl) π φ]
  forces_restrict _ _ _ h := h
  zero_mem_level _ := mem_level_gauss.2 zero_mem_gaussRat
  add_mem_level _ _ _ hx hy :=
    mem_level_gauss.2 (add_mem_gaussRat (mem_level_gauss.1 hx) (mem_level_gauss.1 hy))
  ratSmul_mem_level _ c _ hx := mem_level_gauss.2 (ratSmul_mem_gaussRat c (mem_level_gauss.1 hx))
  I_smul_mem_level _ _ hx := mem_level_gauss.2 (I_smul_mem_gaussRat (mem_level_gauss.1 hx))
  exists_name_closure _ := ⟨.all, trivial, fun _ _ _ ↦ rfl,
    Set.ext fun _ ↦ ⟨fun hh ↦ ⟨subset_closure (mem_level_gauss.2 hh), hh⟩, fun hh ↦ hh.2⟩⟩
  exists_orbit_name {x} _ D q := by
    classical
    by_cases hP : ∃ π ∈ fix D, InG a (π • q)
    · refine ⟨.single x.val, trivial, fun _ _ _ ↦ rfl, Set.ext fun h ↦ ?_⟩
      obtain ⟨π, hπ, hπq⟩ := hP
      simp only [GaussSetName.val, Set.mem_singleton_iff, Set.mem_ofPred_eq, gaussVval,
        TrivName.smul_eq, Option.some.injEq]
      exact ⟨fun hh ↦ ⟨π, hπ, Subgroup.mem_top _, hπq, hh.symm⟩,
        fun ⟨_, _, _, _, hh⟩ ↦ hh.symm⟩
    · refine ⟨.empty, trivial, fun _ _ _ ↦ rfl, Set.ext fun h ↦ ?_⟩
      simp only [GaussSetName.val, Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff]
      exact fun ⟨π, hπ, _, hπq, _⟩ ↦ hP ⟨π, hπ, hπq⟩
  exists_leastNorm {E K} _ _ _ hne := by
    cases K with
    | empty => exact absurd hne Set.not_nonempty_empty
    | all =>
      exact ⟨0, subset_closure (subset_convexHull ℝ _ zero_mem_gaussRat),
        fun w _ ↦ by simp, mem_level_gauss.2 zero_mem_gaussRat⟩
    | single z =>
      refine ⟨z, ?_, fun w hw ↦ ?_, mem_level_gauss.2 z.2⟩
      · simp [GaussSetName.val, convexHull_singleton]
      · simp only [GaussSetName.val, convexHull_singleton, closure_singleton,
          Set.mem_singleton_iff] at hw
        rw [hw]
  exists_proj _ _ v hv := ⟨v, hv, subset_closure (mem_level_gauss.2 (mem_level_gauss.1 hv)),
    fun _ _ ↦ by simp⟩

/-- In `gaussSystem`, every element of `inN` lies in level `∅`. -/
lemma gaussSystem_exists_level {X : Type*} (a : ℕ → ℕ → X) (E₀ : Finset ℕ) :
    ∀ h ∈ (gaussSystem a E₀).inN,
      ∃ E, h ∈ level (gaussSystem a E₀).Gr (gaussSystem a E₀).vHS
        (gaussSystem a E₀).vval E :=
  fun _ hh ↦ ⟨∅, mem_level_gauss.2 hh⟩

/-- In `gaussSystem` the `N`-part is a proper subset of `H = ℂ`. -/
theorem gaussSystem_inN_ne_univ {X : Type*} (a : ℕ → ℕ → X) (E₀ : Finset ℕ) :
    (gaussSystem a E₀).inN ≠ Set.univ := fun h ↦
  sqrt_two_not_mem_gaussRat (h ▸ Set.mem_univ _ : _ ∈ (gaussSystem a E₀).inN)

end OnbCohen
