import Mathlib

/-!
# Conditions, permutations and the generic (Stage 1, Push 4; generalized in Push H4a)

The concrete combinatorial layer of the note `onb-cohen.tex` (§2.2 and Steps 5–6 of Lemma O),
generalized from bits `Bool` to an arbitrary value type `X`.

**Representation.** A condition over `X` is a function `ℕ × ℕ → Option X` with finite support
(`p (n, m) = some b` means entry `m` of row `n` is `b`; `none` means "undecided"). We chose this
over a `Finset (ℕ × ℕ × X)` because then
* being a partial *function* is automatic (no functionality invariant to carry around),
* the permutation action, restriction and union are pointwise formulas, so every equality of
  conditions is proved by `ext ⟨n, m⟩` and a case split, and
* "q extends p" (`p ⊆ q`) is simply `p x = some b → q x = some b`.

The finite support is kept as a proof field (`finite_supp`); it gives `rows p : Finset ℕ`.
Restriction is to a `Finset ℕ` throughout (the paper only restricts to finite sets). The group
`Perm ℕ` acts on rows only, leaving values untouched.
-/

namespace OnbCohen

open Equiv

/-- A condition with values in `X`: a finite partial function `ℕ × ℕ → X`
(row `n`, index `m`). -/
@[ext]
structure Cond (X : Type*) where
  /-- The partial function; `none` = undefined. -/
  toFun : ℕ × ℕ → Option X
  /-- Only finitely many entries are defined. -/
  finite_supp : {x | toFun x ≠ none}.Finite

namespace Cond

variable {X : Type*}

instance : CoeFun (Cond X) (fun _ ↦ ℕ × ℕ → Option X) := ⟨Cond.toFun⟩

@[simp] lemma toFun_eq_coe (p : Cond X) : p.toFun = ⇑p := rfl

lemma ext' {p q : Cond X} (h : ∀ x, p x = q x) : p = q := Cond.ext (funext h)

/-! ### Extension order and compatibility -/

/-- `p ⊆ q`: `q` extends `p` (as graphs). In forcing notation this is `q ≤ p`. -/
instance : HasSubset (Cond X) := ⟨fun p q ↦ ∀ x b, p x = some b → q x = some b⟩

lemma subset_def {p q : Cond X} : p ⊆ q ↔ ∀ x b, p x = some b → q x = some b := Iff.rfl

@[refl] lemma subset_refl (p : Cond X) : p ⊆ p := fun _ _ h ↦ h

lemma subset_trans {p q r : Cond X} (h₁ : p ⊆ q) (h₂ : q ⊆ r) : p ⊆ r :=
  fun x b h ↦ h₂ x b (h₁ x b h)

lemma subset_antisymm {p q : Cond X} (h₁ : p ⊆ q) (h₂ : q ⊆ p) : p = q := by
  refine ext' fun x ↦ ?_
  cases hp : p x with
  | none =>
    cases hq : q x with
    | none => rfl
    | some b => simp [h₂ x b hq] at hp
  | some b => exact (h₁ x b hp).symm

/-- Two conditions are compatible if they agree wherever both are defined. -/
def Compatible (p q : Cond X) : Prop := ∀ x b c, p x = some b → q x = some c → b = c

lemma Compatible.symm {p q : Cond X} (h : Compatible p q) : Compatible q p :=
  fun x b c hb hc ↦ (h x c b hc hb).symm

lemma Compatible.mono {p q p' q' : Cond X} (h : Compatible p q) (hp : p' ⊆ p) (hq : q' ⊆ q) :
    Compatible p' q' :=
  fun x b c hb hc ↦ h x b c (hp x b hb) (hq x c hc)

lemma compatible_of_subset {p q r : Cond X} (hp : p ⊆ r) (hq : q ⊆ r) : Compatible p q := by
  intro x b c hb hc
  have := (hp x b hb).symm.trans (hq x c hc)
  simpa using this

/-! ### Union -/

/-- The union of two conditions (left-biased; it is the union of graphs when they are
compatible, see `subset_union_right`). -/
def union (p q : Cond X) : Cond X where
  toFun x := (p x).or (q x)
  finite_supp := by
    refine (p.finite_supp.union q.finite_supp).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    cases h : p x <;> simp_all

instance : Union (Cond X) := ⟨union⟩

@[simp] lemma union_apply (p q : Cond X) (x : ℕ × ℕ) : (p ∪ q) x = (p x).or (q x) := rfl

lemma subset_union_left (p q : Cond X) : p ⊆ p ∪ q := by
  intro x b h
  simp [h]

lemma subset_union_right {p q : Cond X} (h : Compatible p q) : q ⊆ p ∪ q := by
  intro x b hb
  cases hp : p x with
  | none => simp [hp, hb]
  | some c => simp [hp, h x c b hp hb]

lemma union_subset {p q r : Cond X} (hp : p ⊆ r) (hq : q ⊆ r) : p ∪ q ⊆ r := by
  intro x b h
  cases hx : p x with
  | none => simp only [union_apply, hx, Option.none_or] at h; exact hq x b h
  | some c => simp only [union_apply, hx, Option.some_or, Option.some.injEq] at h; subst h;
                exact hp x c hx

/-! ### Rows -/

/-- The rows (first coordinates) on which `p` is defined somewhere. -/
noncomputable def rows (p : Cond X) : Finset ℕ := p.finite_supp.toFinset.image Prod.fst

lemma mem_rows {p : Cond X} {n : ℕ} : n ∈ p.rows ↔ ∃ m, p (n, m) ≠ none := by
  simp [rows]

lemma mem_rows_of_apply {p : Cond X} {n m : ℕ} {b : X} (h : p (n, m) = some b) :
    n ∈ p.rows :=
  mem_rows.2 ⟨m, by simp [h]⟩

lemma apply_eq_none_of_not_mem_rows {p : Cond X} {n : ℕ} (h : n ∉ p.rows) (m : ℕ) :
    p (n, m) = none := by
  by_contra h'
  exact h (mem_rows.2 ⟨m, h'⟩)

/-- Row `n` of `p`, a finite partial function `ℕ → X`. -/
def row (p : Cond X) (n : ℕ) : ℕ → Option X := fun m ↦ p (n, m)

lemma row_finite (p : Cond X) (n : ℕ) : {m | p.row n m ≠ none}.Finite :=
  (p.finite_supp.preimage (Set.injOn_of_injective (Prod.mk_right_injective n))).subset
    fun _ h ↦ h

/-! ### Restriction -/

/-- `p.restrict E` is `p_E = p ↾ (E × ω)`: keep the entries whose row lies in `E`. -/
def restrict (p : Cond X) (E : Finset ℕ) : Cond X where
  toFun x := if x.1 ∈ E then p x else none
  finite_supp := p.finite_supp.subset fun x hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    split_ifs at hx <;> simp_all

@[simp] lemma restrict_apply (p : Cond X) (E : Finset ℕ) (x : ℕ × ℕ) :
    p.restrict E x = if x.1 ∈ E then p x else none := rfl

lemma restrict_subset (p : Cond X) (E : Finset ℕ) : p.restrict E ⊆ p := by
  intro x b h
  simp only [restrict_apply] at h
  split_ifs at h
  exact h

lemma restrict_mono {p q : Cond X} (h : p ⊆ q) (E : Finset ℕ) :
    p.restrict E ⊆ q.restrict E := by
  intro x b hb
  simp only [restrict_apply] at hb ⊢
  split_ifs at hb ⊢
  exact h x b hb

lemma restrict_mono_right (p : Cond X) {E F : Finset ℕ} (h : E ⊆ F) :
    p.restrict E ⊆ p.restrict F := by
  intro x b hb
  simp only [restrict_apply] at hb ⊢
  split_ifs at hb with h1
  simpa only [h h1, ↓reduceIte] using hb

lemma restrict_union (p q : Cond X) (E : Finset ℕ) :
    (p ∪ q).restrict E = p.restrict E ∪ q.restrict E := by
  refine ext' fun x ↦ ?_
  simp only [restrict_apply, union_apply]
  split_ifs <;> simp

lemma restrict_restrict (p : Cond X) (E F : Finset ℕ) :
    (p.restrict E).restrict F = p.restrict (E ∩ F) := by
  refine ext' fun x ↦ ?_
  simp only [restrict_apply, Finset.mem_inter]
  split_ifs <;> simp_all

lemma restrict_eq_self {p : Cond X} {E : Finset ℕ} (h : p.rows ⊆ E) : p.restrict E = p := by
  refine ext' fun ⟨n, m⟩ ↦ ?_
  simp only [restrict_apply]
  split_ifs with hn
  · rfl
  · exact (apply_eq_none_of_not_mem_rows (fun h' ↦ hn (h h')) m).symm

lemma restrict_rows (p : Cond X) : p.restrict p.rows = p := restrict_eq_self subset_rfl

lemma rows_restrict_subset (p : Cond X) (E : Finset ℕ) :
    (p.restrict E).rows ⊆ E ∩ p.rows := by
  intro n hn
  obtain ⟨m, hm⟩ := mem_rows.1 hn
  simp only [restrict_apply] at hm
  split_ifs at hm with h
  · exact Finset.mem_inter.2 ⟨h, mem_rows.2 ⟨m, hm⟩⟩
  · exact absurd rfl hm

lemma rows_union (p q : Cond X) : (p ∪ q).rows = p.rows ∪ q.rows := by
  ext n
  simp only [mem_rows, union_apply, Finset.mem_union]
  constructor
  · rintro ⟨m, hm⟩
    cases hp : p (n, m) with
    | none => simp only [hp, Option.none_or] at hm; exact Or.inr ⟨m, hm⟩
    | some b => exact Or.inl ⟨m, by simp [hp]⟩
  · rintro (⟨m, hm⟩ | ⟨m, hm⟩)
    · exact ⟨m, by cases hp : p (n, m) <;> simp_all⟩
    · exact ⟨m, by cases hp : p (n, m) <;> simp_all⟩

/-- A condition whose rows lie in `E ∪ F` is the union of its restrictions to `E` and `F`. -/
lemma restrict_union_restrict {p : Cond X} {E F : Finset ℕ} (h : p.rows ⊆ E ∪ F) :
    p.restrict E ∪ p.restrict F = p := by
  refine ext' fun ⟨n, m⟩ ↦ ?_
  simp only [union_apply, restrict_apply]
  by_cases hE : n ∈ E
  · cases hp : p (n, m) <;> simp [hE]
  · by_cases hF : n ∈ F
    · simp [hE, hF]
    · have : n ∉ p.rows := fun hn ↦ by simpa [hE, hF] using h hn
      simp [hE, hF, apply_eq_none_of_not_mem_rows this m]

/-! ### The permutation action -/

/-- `(π • p) (π n, m) = p (n, m)`. -/
def smul (π : Perm ℕ) (p : Cond X) : Cond X where
  toFun x := p (π⁻¹ x.1, x.2)
  finite_supp := by
    refine (p.finite_supp.image (Prod.map π id)).subset ?_
    rintro ⟨n, m⟩ hx
    exact ⟨(π⁻¹ n, m), hx, by simp⟩

instance : SMul (Perm ℕ) (Cond X) := ⟨smul⟩

@[simp] lemma smul_apply (π : Perm ℕ) (p : Cond X) (n m : ℕ) :
    (π • p) (n, m) = p (π⁻¹ n, m) :=
  rfl

lemma smul_apply' (π : Perm ℕ) (p : Cond X) (x : ℕ × ℕ) :
    (π • p) x = p (π⁻¹ x.1, x.2) := rfl

lemma smul_apply_self (π : Perm ℕ) (p : Cond X) (n m : ℕ) :
    (π • p) (π n, m) = p (n, m) := by
  simp

instance : MulAction (Perm ℕ) (Cond X) where
  one_smul p := ext' fun _ ↦ by simp [smul_apply']
  mul_smul π σ p := ext' fun ⟨n, m⟩ ↦ by simp [mul_inv_rev, Perm.mul_apply]

lemma mem_rows_smul {π : Perm ℕ} {p : Cond X} {n : ℕ} :
    n ∈ (π • p).rows ↔ π⁻¹ n ∈ p.rows := by
  simp [mem_rows]

lemma rows_smul (π : Perm ℕ) (p : Cond X) : (π • p).rows = p.rows.image π := by
  ext n
  rw [mem_rows_smul, Finset.mem_image]
  constructor
  · intro h; exact ⟨π⁻¹ n, h, by simp⟩
  · rintro ⟨k, hk, rfl⟩; simpa using hk

lemma smul_restrict (π : Perm ℕ) (p : Cond X) (E : Finset ℕ) :
    π • p.restrict E = (π • p).restrict (E.image π) := by
  refine ext' fun ⟨n, m⟩ ↦ ?_
  simp only [smul_apply, restrict_apply]
  have : π⁻¹ n ∈ E ↔ n ∈ E.image π := by
    rw [Finset.mem_image]
    exact ⟨fun h ↦ ⟨_, h, by simp⟩, by rintro ⟨k, hk, rfl⟩; simpa using hk⟩
  simp only [this]

lemma smul_subset_smul {π : Perm ℕ} {p q : Cond X} (h : p ⊆ q) : π • p ⊆ π • q :=
  fun ⟨n, m⟩ b hb ↦ h (π⁻¹ n, m) b hb

lemma smul_subset_smul_iff {π : Perm ℕ} {p q : Cond X} : π • p ⊆ π • q ↔ p ⊆ q := by
  refine ⟨fun h ↦ ?_, smul_subset_smul⟩
  have := smul_subset_smul (π := π⁻¹) h
  simpa [smul_smul] using this

lemma smul_union (π : Perm ℕ) (p q : Cond X) : π • (p ∪ q) = π • p ∪ π • q :=
  ext' fun _ ↦ rfl

lemma Compatible.smul {p q : Cond X} (h : Compatible p q) (π : Perm ℕ) :
    Compatible (π • p) (π • q) :=
  fun ⟨n, m⟩ b c hb hc ↦ h (π⁻¹ n, m) b c hb hc

lemma compatible_smul_iff {π : Perm ℕ} {p q : Cond X} :
    Compatible (π • p) (π • q) ↔ Compatible p q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul π⟩
  simpa [smul_smul] using h.smul π⁻¹

end Cond

/-! ### `fix(E)` -/

/-- `fix(E)`: the permutations fixing every point of the finite set `E`. -/
def fix (E : Finset ℕ) : Subgroup (Perm ℕ) where
  carrier := {π | ∀ n ∈ E, π n = n}
  one_mem' _ _ := rfl
  mul_mem' hπ hσ n hn := by simp [Perm.mul_apply, hσ n hn, hπ n hn]
  inv_mem' hπ n hn := by
    have := hπ n hn
    rw [Perm.inv_eq_iff_eq]
    exact this.symm

@[simp] lemma perm_apply_inv (π : Perm ℕ) (n : ℕ) : π (π⁻¹ n) = n := by simp

@[simp] lemma perm_inv_apply (π : Perm ℕ) (n : ℕ) : π⁻¹ (π n) = n := by simp

lemma mem_fix {π : Perm ℕ} {E : Finset ℕ} : π ∈ fix E ↔ ∀ n ∈ E, π n = n := Iff.rfl

lemma fix_anti {E E' : Finset ℕ} (h : E ⊆ E') : fix E' ≤ fix E :=
  fun _ hπ n hn ↦ hπ n (h hn)

lemma inv_apply_of_mem_fix {π : Perm ℕ} {E : Finset ℕ} (hπ : π ∈ fix E)
    {n : ℕ} (hn : n ∈ E) :
    π⁻¹ n = n :=
  (inv_mem hπ) n hn

/-- A permutation fixing `E` does not change `p_E`. -/
lemma restrict_smul_of_mem_fix {X : Type*} {π : Perm ℕ} {E : Finset ℕ} (hπ : π ∈ fix E)
    (p : Cond X) : (π • p).restrict E = p.restrict E := by
  refine Cond.ext' fun ⟨n, m⟩ ↦ ?_
  simp only [Cond.restrict_apply, Cond.smul_apply]
  split_ifs with hn
  · rw [inv_apply_of_mem_fix hπ hn]
  · rfl

/-- A permutation fixing `E` fixes every condition whose rows lie in `E`. -/
lemma smul_eq_self_of_mem_fix {X : Type*} {π : Perm ℕ} {E : Finset ℕ} (hπ : π ∈ fix E)
    {p : Cond X} (hp : p.rows ⊆ E) : π • p = p := by
  refine Cond.ext' fun ⟨n, m⟩ ↦ ?_
  rw [Cond.smul_apply]
  by_cases hn : n ∈ E
  · rw [inv_apply_of_mem_fix hπ hn]
  · have h1 : π⁻¹ n ∉ E := fun h ↦ by
      have h2 := hπ _ h
      rw [Perm.coe_inv, Equiv.apply_symm_apply] at h2
      exact hn (h2 ▸ h)
    rw [Cond.apply_eq_none_of_not_mem_rows (fun h ↦ h1 (hp h)),
      Cond.apply_eq_none_of_not_mem_rows (fun h ↦ hn (hp h))]

/-! ### The generic -/

/-- `p ∈ G` for the generic given by the rows `a n : ℕ → X`: every entry of `p` is matched by
`a`. -/
def InG {X : Type*} (a : ℕ → ℕ → X) (p : Cond X) : Prop :=
  ∀ n m b, p (n, m) = some b → a n m = b

lemma InG.mono {X : Type*} {a : ℕ → ℕ → X} {p q : Cond X} (hq : InG a q) (h : p ⊆ q) :
    InG a p :=
  fun n m b hb ↦ hq n m b (h _ b hb)

lemma InG.restrict {X : Type*} {a : ℕ → ℕ → X} {p : Cond X} (hp : InG a p)
    (E : Finset ℕ) :
    InG a (p.restrict E) :=
  hp.mono (p.restrict_subset E)

lemma InG.union {X : Type*} {a : ℕ → ℕ → X} {p q : Cond X} (hp : InG a p) (hq : InG a q) :
    InG a (p ∪ q) := by
  intro n m b h
  cases hx : p (n, m) with
  | none => simp only [Cond.union_apply, hx, Option.none_or] at h; exact hq n m b h
  | some c =>
    simp only [Cond.union_apply, hx, Option.some_or, Option.some.injEq] at h
    subst h; exact hp n m c hx

lemma inG_union_iff {X : Type*} {a : ℕ → ℕ → X} {p q : Cond X} (h : Cond.Compatible p q) :
    InG a (p ∪ q) ↔ InG a p ∧ InG a q :=
  ⟨fun hpq ↦ ⟨hpq.mono (Cond.subset_union_left p q), hpq.mono (Cond.subset_union_right h)⟩,
    fun h ↦ h.1.union h.2⟩

/-- Two conditions in the generic are compatible. -/
lemma InG.compatible {X : Type*} {a : ℕ → ℕ → X} {p q : Cond X}
    (hp : InG a p) (hq : InG a q) :
    Cond.Compatible p q :=
  fun ⟨n, m⟩ b c hb hc ↦ (hp n m b hb).symm.trans (hq n m c hc)

/-- The row-matching criterion (Step 5): `π p ∈ G` iff for every entry `p (n, m) = b`,
the row `a (π n)` has entry `m` equal to `b`. -/
lemma inG_smul_iff {X : Type*} {a : ℕ → ℕ → X} {π : Perm ℕ} {p : Cond X} :
    InG a (π • p) ↔ ∀ n m b, p (n, m) = some b → a (π n) m = b := by
  constructor
  · intro h n m b hb
    exact h (π n) m b (by simpa using hb)
  · intro h n m b hb
    simpa using h (π⁻¹ n) m b hb

/-! ### Density (F4) -/

/-- (F4) Density of the generic: for every finite `F ⊆ ℕ` and finite partial functions
`s₁, …, s_k : ℕ → X`, there are distinct `n₁, …, n_k ∉ F` with each row `a nᵢ`
extending `sᵢ`. (A hypothesis about `a`; it holds for a generic sequence.) -/
def Dense {X : Type*} (a : ℕ → ℕ → X) : Prop :=
  ∀ (F : Finset ℕ) (k : ℕ) (s : Fin k → ℕ → Option X),
    (∀ i, {m | s i m ≠ none}.Finite) →
    ∃ n : Fin k → ℕ, Function.Injective n ∧
      ∀ i, n i ∉ F ∧ ∀ m b, s i m = some b → a (n i) m = b

/-- (F4) indexed by a finite set `R` of row numbers instead of `Fin k`. -/
lemma Dense.finset {X : Type*} {a : ℕ → ℕ → X} (hd : Dense a) (F R : Finset ℕ)
    (s : ℕ → ℕ → Option X) (hs : ∀ i ∈ R, {m | s i m ≠ none}.Finite) :
    ∃ n : ℕ → ℕ, Set.InjOn n R ∧
      ∀ i ∈ R, n i ∉ F ∧ ∀ m b, s i m = some b → a (n i) m = b := by
  classical
  let e := R.equivFin
  obtain ⟨n', hinj, hn'⟩ := hd F R.card (fun j ↦ s (e.symm j)) (fun j ↦ hs _ (e.symm j).2)
  refine ⟨fun i ↦ if h : i ∈ R then n' (e ⟨i, h⟩) else 0, ?_, ?_⟩
  · intro i hi j hj h
    simp only [Finset.mem_coe] at hi hj
    simp only [hi, hj, ↓reduceDIte] at h
    simpa using hinj h
  · intro i hi
    simp only [hi, ↓reduceDIte]
    refine ⟨(hn' _).1, fun m b hb ↦ (hn' _).2 m b ?_⟩
    simpa using hb

/-! ### Extending a finite injection to a permutation fixing `K` -/

/-- A finite injection `f : Γ → ℕ` with `Γ` and `f[Γ]` both disjoint from `K` extends to a
permutation fixing `K` pointwise. (Built as a product of transpositions, one per point of `Γ`.) -/
theorem exists_perm_fix_extend (K Γ : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f Γ)
    (hΓ : ∀ γ ∈ Γ, γ ∉ K) (hfΓ : ∀ γ ∈ Γ, f γ ∉ K) :
    ∃ σ ∈ fix K, ∀ γ ∈ Γ, σ γ = f γ := by
  classical
  induction Γ using Finset.induction_on with
  | empty => exact ⟨1, one_mem _, by simp⟩
  | insert γ Γ' hγ ih =>
    obtain ⟨σ', hσ'K, hσ'⟩ := ih (hf.mono (by simp))
      (fun x hx ↦ hΓ x (by simp [hx])) (fun x hx ↦ hfΓ x (by simp [hx]))
    have hγK : γ ∉ K := hΓ γ (by simp)
    refine ⟨swap (σ' γ) (f γ) * σ', ?_, ?_⟩
    · intro k hk
      rw [Perm.mul_apply, hσ'K k hk]
      refine swap_apply_of_ne_of_ne ?_ ?_
      · intro h
        have : σ' k = σ' γ := by rw [hσ'K k hk]; exact h
        exact hγK (σ'.injective this ▸ hk)
      · intro h
        exact hfΓ γ (by simp) (h ▸ hk)
    · intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · simp [Perm.mul_apply]
      · rw [Perm.mul_apply, hσ' x hx]
        have hxγ : x ≠ γ := fun h ↦ hγ (h ▸ hx)
        refine swap_apply_of_ne_of_ne ?_ ?_
        · rw [← hσ' x hx]
          exact fun h ↦ hxγ (σ'.injective h)
        · exact fun h ↦ hxγ (hf (by simp [hx]) (by simp) h)

/-! ### Step 6 of Lemma O -/

/-- **Step 6 (permutation extension).** If `Γ` and `τ[Γ]` are disjoint from `K`, some
`σ ∈ fix(K)` agrees with `τ` on `Γ`. -/
theorem exists_mem_fix_eqOn (K Γ : Finset ℕ) (τ : Perm ℕ) (hΓK : Disjoint Γ K)
    (hτΓK : Disjoint (Γ.image τ) K) : ∃ σ ∈ fix K, ∀ γ ∈ Γ, σ γ = τ γ :=
  exists_perm_fix_extend K Γ τ (τ.injective.injOn)
    (fun _ hγ ↦ Finset.disjoint_left.1 hΓK hγ)
    (fun _ hγ ↦ Finset.disjoint_left.1 hτΓK (Finset.mem_image_of_mem τ hγ))

/-- If `σ` agrees with `τ` on `Γ`, then `τ⁻¹ σ ∈ fix(Γ)`. -/
lemma inv_mul_mem_fix {σ τ : Perm ℕ} {Γ : Finset ℕ} (h : ∀ γ ∈ Γ, σ γ = τ γ) :
    τ⁻¹ * σ ∈ fix Γ := by
  intro γ hγ
  rw [Perm.mul_apply, h γ hγ, perm_inv_apply]

/-- The form used in the paper: if moreover `τ ∈ fix(D)` and `σ ∈ fix(K)` with `D ⊆ K`, then
`τ⁻¹ σ ∈ fix(D ∪ Γ)` (in the paper `τ = ρπⱼ`, `K = D ∪ F`). -/
lemma inv_mul_mem_fix_union {σ τ : Perm ℕ} {D K Γ : Finset ℕ} (hDK : D ⊆ K)
    (hσ : σ ∈ fix K) (hτ : τ ∈ fix D) (h : ∀ γ ∈ Γ, σ γ = τ γ) :
    τ⁻¹ * σ ∈ fix (D ∪ Γ) := by
  intro x hx
  rcases Finset.mem_union.1 hx with hx | hx
  · rw [Perm.mul_apply, hσ x (hDK hx), inv_apply_of_mem_fix hτ hx]
  · exact inv_mul_mem_fix h x hx

/-- Step 6: if `σ ∈ fix(K)` agrees with `τ` on `Γ`, `Γ ∩ K = ∅` and the rows of `q` lie in
`K ∪ Γ`, then `σ q = q_K ∪ τ (q_Γ)`. -/
lemma smul_eq_restrict_union {X : Type*} {σ τ : Perm ℕ} {K Γ : Finset ℕ} (hσ : σ ∈ fix K)
    (h : ∀ γ ∈ Γ, σ γ = τ γ) (hΓK : Disjoint Γ K) {q : Cond X}
    (hq : q.rows ⊆ K ∪ Γ) :
    σ • q = q.restrict K ∪ τ • q.restrict Γ := by
  refine Cond.ext' fun ⟨x, m⟩ ↦ ?_
  simp only [Cond.smul_apply, Cond.union_apply, Cond.restrict_apply]
  by_cases hxK : x ∈ K
  · have hτ : τ⁻¹ x ∉ Γ := by
      intro hγ
      have h1 := h _ hγ
      rw [perm_apply_inv] at h1
      have h2 : σ x = x := hσ x hxK
      have : τ⁻¹ x = x := σ.injective (h1.trans h2.symm)
      exact Finset.disjoint_left.1 hΓK hγ (by rw [this]; exact hxK)
    simp only [hxK, hτ, ↓reduceIte, inv_apply_of_mem_fix hσ hxK]
    cases q (x, m) <;> rfl
  · simp only [hxK, ↓reduceIte, Option.none_or]
    by_cases hγ : τ⁻¹ x ∈ Γ
    · simp only [hγ, ↓reduceIte]
      have h1 := h _ hγ
      rw [perm_apply_inv] at h1
      have : σ⁻¹ x = τ⁻¹ x := by rw [Perm.inv_eq_iff_eq]; exact h1.symm
      rw [this]
    · simp only [hγ, ↓reduceIte]
      by_contra hne
      have hrow := Cond.mem_rows.2 ⟨m, hne⟩
      rcases Finset.mem_union.1 (hq hrow) with hK | hΓ
      · have h1 := hσ _ hK
        rw [perm_apply_inv] at h1
        rw [← h1] at hK
        exact hxK hK
      · have h1 := h _ hΓ
        rw [perm_apply_inv] at h1
        have : τ⁻¹ x = σ⁻¹ x := by rw [Perm.inv_eq_iff_eq]; exact h1
        exact hγ (this ▸ hΓ)

/-- Step 6, conclusion: with `σ` as above, `σ q ∈ G` as soon as `q ∈ G` and
`τ (q_Γ) ∈ G`. -/
lemma inG_smul_of_eqOn {X : Type*} {a : ℕ → ℕ → X} {σ τ : Perm ℕ} {K Γ : Finset ℕ}
    (hσ : σ ∈ fix K) (h : ∀ γ ∈ Γ, σ γ = τ γ) (hΓK : Disjoint Γ K) {q : Cond X}
    (hq : q.rows ⊆ K ∪ Γ) (hqG : InG a q) (hτq : InG a (τ • q.restrict Γ)) :
    InG a (σ • q) := by
  rw [smul_eq_restrict_union hσ h hΓK hq]
  exact (hqG.restrict K).union hτq

/-! ### Step 5 of Lemma O -/

/-- **Step 5.** Let `R ∩ D = ∅`, `r ∈ G` with rows in `D ∪ R`, and `a` dense. Then some
`ρ ∈ fix(D)` (a product of transpositions `(i n'ᵢ)`, `i ∈ R`) has `ρ r ∈ G` and moves `R`
off `D ∪ S`, for any given finite `S` (the paper takes `S = F ∪ Γ ∪ R`). -/
theorem step5 {X : Type*} {a : ℕ → ℕ → X} (hd : Dense a) {D R : Finset ℕ} (S : Finset ℕ)
    (hRD : Disjoint R D) {r : Cond X} (hr : r.rows ⊆ D ∪ R) (hG : InG a r) :
    ∃ ρ ∈ fix D, InG a (ρ • r) ∧ Disjoint (R.image ρ) (D ∪ S) := by
  obtain ⟨n, hinj, hn⟩ := hd.finset (D ∪ S) R r.row (fun i _ ↦ r.row_finite i)
  obtain ⟨ρ, hρD, hρ⟩ := exists_perm_fix_extend D R n hinj
    (fun _ hi ↦ Finset.disjoint_left.1 hRD hi)
    (fun i hi h ↦ (hn i hi).1 (Finset.mem_union_left _ h))
  refine ⟨ρ, hρD, ?_, ?_⟩
  · rw [inG_smul_iff]
    intro y m b hb
    rcases Finset.mem_union.1 (hr (Cond.mem_rows_of_apply hb)) with hy | hy
    · rw [hρD y hy]; exact hG y m b hb
    · rw [hρ y hy]; exact (hn y hy).2 m b hb
  · rw [Finset.disjoint_left]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
    rw [hρ i hi]
    exact (hn i hi).1

end OnbCohen
