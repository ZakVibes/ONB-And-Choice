import OnbCohen.Forcing.TruthAtoms

/-!
# The truth lemma for all formulas

Push 15b of the Stage 3 design (`stage3-design.md`, §10, audit O8). Fix symmetric forcing data
`D`, a countable elementary `Lset.sum (Lfrc D)`-substructure `S` of V = `ZFSet.{0}`, and any
`G ⊆ M` with `IsGenericM S G`. The symmetric extension at `G` is

  `N = modelNOf S G = {(coll τ)^G : τ ∈ S an HS name}`   (`modelN S = modelNOf S (genericG S)`),

an `Lset`-structure with **real membership** (`NOf S G`, the subtype of `modelNOf S G`).

## Main results

* V-level: `frc_not_imp` (`p ⊩ ¬(φ → ψ) ↔ p ⊩ φ ∧ p ⊩ ¬ψ`) and `denseBelow_all_or` (densely
  many conditions force `∀ φ` or force `¬ φ(τ)` for some HS name `τ`).
* **The truth lemma** `truth_lemma`: for every `φ : Lset.BoundedFormula Empty n` and HS names
  `xs : Fin n → S`,
  `N ⊨ φ[(coll xs)^G] ↔ ∃ p ∈ S, coll p ∈ G ∧ p ⊩ φ[xs]` (forcing in V, at hull elements).
* `truth_sentence`: `N ⊨ φ ↔ ∃ p ∈ S, coll p ∈ G ∧ p ⊩ φ` for sentences; `truth_lemma_frcM`:
  the same with the transported symbol `frcM` at collapsed arguments.

## Strategy (design §10, O8)

`D.Frc` is only ever evaluated at hull elements (preimages in `S`). Induction on `φ`:
atoms are `truth_eq`/`truth_mem` (Push 15a); `→` and `∀` (true ⇒ forced) meet a dense set
defined by an `L⁺`-formula with the symbols `frc (φ → ψ)`, `frc ¬(φ → ψ)` resp. `frc (∀ φ)`,
`frc ¬φ`, `isName`, `hs` (H4 `exists_G_of_denseBelow`), with the parameters `xs i` bound to the
string variables `pn i` (`"vv"`, `"vvv"`, …). In the bad case of `∀`, Tarski–Vaught
(`Hull.exists_mem_of_realize`) gives the counterexample name `τ` inside `S`.
-/

open FirstOrder FirstOrder.Language

namespace OnbCohen.Forcing

namespace SymForcingData

open Named

variable {𝒢 : Type} [Group 𝒢] {D : SymForcingData 𝒢}

/-! ### Two V-level facts about `D.Frc` -/

section VLevel

variable {α : Type*} {n : ℕ}

/-- `p ⊩ ¬(φ → ψ)` iff `p ⊩ φ` and `p ⊩ ¬ψ` (for `p ∈ P`). -/
theorem frc_not_imp {p : ZFSet.{0}} (hp : p ∈ D.P) (φ ψ : Lset.BoundedFormula α n)
    (v : α → ZFSet.{0}) (xs : Fin n → ZFSet.{0}) :
    D.Frc p (φ.imp ψ).not v xs ↔ D.Frc p φ v xs ∧ D.Frc p ψ.not v xs := by
  rw [frc_not, frc_not]
  constructor
  · intro h
    refine ⟨D.frc_of_denseBelow hp φ v xs fun q hq hqp ↦ ?_, fun q hq hqp hψ ↦ ?_⟩
    · have := h q hq hqp
      simp only [frc_imp, not_forall, exists_prop] at this
      obtain ⟨r, hr, hrq, hrφ, -⟩ := this
      exact ⟨r, hr, hrq, hrφ⟩
    · exact h q hq hqp fun r hr hrq _ ↦ D.frc_mono hq hr hrq ψ v xs hψ
  · rintro ⟨hφ, hψ⟩ q hq hqp h
    exact hψ q hq hqp (h q hq (D.le_refl q hq) (D.frc_mono hp hq hqp φ v xs hφ))

/-- Densely many conditions force `∀ φ`, or force `¬ φ(τ)` for some hereditarily symmetric
name `τ`. -/
theorem denseBelow_all_or (p : ZFSet.{0}) (φ : Lset.BoundedFormula α (n + 1))
    (v : α → ZFSet.{0}) (xs : Fin n → ZFSet.{0}) :
    D.DenseBelow (fun r ↦ D.Frc r φ.all v xs ∨
      ∃ τ, D.IsName τ ∧ D.HS τ ∧ D.Frc r φ.not v (Fin.snoc xs τ)) p := by
  intro q hq _
  by_cases hall : D.Frc q φ.all v xs
  · exact ⟨q, hq, D.le_refl q hq, Or.inl hall⟩
  simp only [frc_all, not_forall] at hall
  obtain ⟨τ, hτ, hτ', hn⟩ := hall
  have : ¬ D.DenseBelow (fun r ↦ D.Frc r φ v (Fin.snoc xs τ)) q :=
    fun hd ↦ hn (D.frc_of_denseBelow hq φ v _ hd)
  simp only [DenseBelow, not_forall, not_exists, not_and] at this
  obtain ⟨r, hr, hrq, hbad⟩ := this
  exact ⟨r, hr, hrq, Or.inr ⟨τ, hτ, hτ', fun s hs hsr hsφ ↦ hbad s hs hsr hsφ⟩⟩

end VLevel

/-! ### Parameter variables and formulas of `L⁺` -/

/-- The string variable for the `i`-th parameter: `"v"` repeated `i + 2` times. -/
def pn (i : ℕ) : String := String.ofList (List.replicate (i + 2) 'v')

theorem pn_length (i : ℕ) : (pn i).length = i + 2 := by simp [pn]

theorem pn_injective : Function.Injective pn := fun i j h ↦ by
  have := congrArg String.length h
  simp only [pn_length] at this
  omega

theorem pn_ne {i : ℕ} {s : String} (hs : s.length = 1) : pn i ≠ s := fun h ↦ by
  have := congrArg String.length h
  rw [pn_length, hs] at this
  omega

@[simp] theorem pn_ne_x (i : ℕ) : pn i ≠ "x" := pn_ne rfl
@[simp] theorem pn_ne_y (i : ℕ) : pn i ≠ "y" := pn_ne rfl
@[simp] theorem pn_ne_t (i : ℕ) : pn i ≠ "t" := pn_ne rfl
@[simp] theorem pn_ne_A (i : ℕ) : pn i ≠ "A" := pn_ne rfl

variable (D) in
/-- `p ⊩ φ[names]` as an atomic `L⁺`-formula (the symbol `frc φ`). -/
def frcAtF {n : ℕ} (φ : Lset.BoundedFormula Empty n) (p : String) (names : Fin n → String) :
    (Lset.sum (Lfrc D)).Formula String :=
  Relations.formula (Sum.inr (D.rFrc φ))
    (Fin.cons (Term.var p) fun i ↦ Term.var (names i) :
      Fin (n + 1) → (Lset.sum (Lfrc D)).Term String)

theorem realize_frcAtF {n : ℕ} (φ : Lset.BoundedFormula Empty n) (p : String)
    (names : Fin n → String) (v : String → ZFSet.{0}) :
    (frcAtF D φ p names).Realize v ↔ D.Frc (v p) φ default (v ∘ names) := by
  simp only [frcAtF, Formula.Realize, Relations.formula, Relations.boundedFormula,
    BoundedFormula.Realize]
  have : (fun i ↦ Term.realize (Sum.elim v (default : Fin 0 → ZFSet.{0}))
      (Term.relabel Sum.inl ((Fin.cons (Term.var p) fun i ↦ Term.var (names i) :
        Fin (n + 1) → (Lset.sum (Lfrc D)).Term String) i))) = Fin.cons (v p) (v ∘ names) := by
    funext i
    refine Fin.cases rfl (fun j ↦ rfl) i
  have h := relMap_frc D φ (v p) (v ∘ names)
  rw [← this] at h
  exact h

variable (D) in
/-- `x` is a name. -/
def isNameAt (x : String) : (Lset.sum (Lfrc D)).Formula String :=
  Relations.formula₁ (Sum.inr D.rIsName) (Term.var x)

variable (D) in
/-- `x` is hereditarily symmetric. -/
def hsAt (x : String) : (Lset.sum (Lfrc D)).Formula String :=
  Relations.formula₁ (Sum.inr D.rHS) (Term.var x)

@[simp]
theorem realize_isNameAt (x : String) (v : String → ZFSet.{0}) :
    (isNameAt D x).Realize v ↔ D.IsName (v x) := by
  simp [isNameAt, Formula.Realize, Relations.formula₁, Relations.formula,
    Relations.boundedFormula, BoundedFormula.Realize]

@[simp]
theorem realize_hsAt (x : String) (v : String → ZFSet.{0}) :
    (hsAt D x).Realize v ↔ D.HS (v x) := by
  simp [hsAt, Formula.Realize, Relations.formula₁, Relations.formula,
    Relations.boundedFormula, BoundedFormula.Realize]

/-- The parameter names `pn 0, …, pn (n-1)`. -/
abbrev pns (n : ℕ) : Fin n → String := fun i ↦ pn i

variable (D) in
/-- `x ⊩ θ[params] ∨ x ⊩ ¬θ[params]`. -/
def decF {n : ℕ} (θ : Lset.BoundedFormula Empty n) : (Lset.sum (Lfrc D)).Formula String :=
  frcAtF D θ "x" (pns n) ⊔ frcAtF D θ.not "x" (pns n)

variable (D) in
/-- `t` is an HS name with `x ⊩ ¬φ[params, t]`. -/
def witF {n : ℕ} (φ : Lset.BoundedFormula Empty (n + 1)) : (Lset.sum (Lfrc D)).Formula String :=
  isNameAt D "t" ⊓ (hsAt D "t" ⊓ frcAtF D φ.not "x" (Fin.snoc (pns n) "t"))

theorem realize_witF {n : ℕ} (φ : Lset.BoundedFormula Empty (n + 1)) (w : String → ZFSet.{0}) :
    (witF D φ).Realize w ↔ D.IsName (w "t") ∧ D.HS (w "t") ∧
      D.Frc (w "x") φ.not default (Fin.snoc (fun i : Fin n ↦ w (pn i)) (w "t")) := by
  simp only [witF, Formula.realize_inf, realize_isNameAt, realize_hsAt, realize_frcAtF,
    Fin.comp_snoc]
  rfl

variable (D) in
/-- `x ⊩ ∀ φ[params]`, or some HS name `t` has `x ⊩ ¬φ[params, t]`. -/
def allDecF {n : ℕ} (φ : Lset.BoundedFormula Empty (n + 1)) :
    (Lset.sum (Lfrc D)).Formula String :=
  frcAtF D φ.all "x" (pns n) ⊔ exF "t" (witF D φ)

/-! ### The parameter assignment -/

section Params

variable (S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0})

/-- The parameter assignment: `"A" ↦ P`, `pn i ↦ xs i`, everything else `↦ P`. -/
noncomputable def pv {n : ℕ} (xs : Fin n → S) : String → S := fun s ↦
  if s = "A" then ⟨D.P, P_mem_hull S⟩ else
    if h : ∃ i : Fin n, pn i = s then xs h.choose else ⟨D.P, P_mem_hull S⟩

theorem pv_A {n : ℕ} (xs : Fin n → S) : (pv S xs "A").1 = D.P := by
  simp [pv]

@[simp]
theorem pv_pn {n : ℕ} (xs : Fin n → S) (i : Fin n) : pv S xs (pn i) = xs i := by
  have h : ∃ j : Fin n, pn j = pn i := ⟨i, rfl⟩
  rw [pv, ite_eq_right (pn_ne_A _), dite_eq_left h]
  exact congrArg xs (Fin.ext (pn_injective h.choose_spec))

end Params

/-! ### The symmetric extension at a generic `G` -/

section Truth

variable (S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0}) [Countable S]
  (G : Set (Hull.Model S))

/-- The symmetric extension `N = {σ^G : σ ∈ M, IsNameM σ ∧ HSM σ}` at any `G`. -/
noncomputable def modelNOf : ZFSet.{0} :=
  ZFSet.range fun σ : {σ : Hull.Model S // IsNameM S σ ∧ HSM S σ} ↦ val (GzOf S G) σ.1.1

theorem modelN_eq_modelNOf : modelN S = modelNOf S (genericG S) := rfl

variable {S G}

/-- The elements of `N` are the values of the collapses of the HS names of `S`. -/
theorem mem_modelNOf {y : ZFSet.{0}} :
    y ∈ modelNOf S G ↔
      ∃ τ : S, D.IsName τ.1 ∧ D.HS τ.1 ∧ val (GzOf S G) (coll S τ).1 = y := by
  rw [modelNOf, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨σ, h1, h2⟩, rfl⟩
    obtain ⟨τ, rfl⟩ := exists_coll S σ
    exact ⟨τ, (IsNameM_collapse S τ).1 h1, (HSM_collapse S τ).1 h2, rfl⟩
  · rintro ⟨τ, h1, h2, rfl⟩
    exact ⟨⟨coll S τ, (IsNameM_collapse S τ).2 h1, (HSM_collapse S τ).2 h2⟩, rfl⟩

theorem val_coll_mem_modelNOf {τ : S} (h1 : D.IsName τ.1) (h2 : D.HS τ.1) :
    val (GzOf S G) (coll S τ).1 ∈ modelNOf S G :=
  mem_modelNOf.2 ⟨τ, h1, h2, rfl⟩

variable (S G) in
/-- `N` as a type; an `Lset`-structure with real membership. -/
abbrev NOf : Type 1 := {y : ZFSet.{0} // y ∈ modelNOf S G}

instance lsetStructure_NOf : Lset.Structure (NOf S G) := Lset.structureOf fun a b ↦ a.1 ∈ b.1

omit [Countable S] in
theorem snoc_val {n : ℕ} (xs : Fin n → S) (τ : S) :
    (fun i ↦ (Fin.snoc (α := fun _ ↦ S) xs τ i).1) =
      Fin.snoc (α := fun _ ↦ ZFSet.{0}) (fun i ↦ (xs i).1) τ.1 := by
  funext i
  refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp

/-- Induction form of the truth lemma (any assignment `ys` into `N` matching `xs`). -/
theorem truth_aux (hG : IsGenericM S G) {n : ℕ} (φ : Lset.BoundedFormula Empty n) :
    ∀ (xs : Fin n → S) (ys : Fin n → NOf S G), (∀ i, D.IsName (xs i).1 ∧ D.HS (xs i).1) →
      (∀ i, (ys i).1 = val (GzOf S G) (coll S (xs i)).1) →
      (φ.Realize default ys ↔ ∃ p : S, coll S p ∈ G ∧ D.Frc p.1 φ default (fun i ↦ (xs i).1)) := by
  induction φ with
  | falsum =>
    intro xs ys _ _
    simp [BoundedFormula.Realize, Frc]
  | equal t₁ t₂ =>
    intro xs ys hxs hys
    obtain ⟨b₁, rfl⟩ := lset_term_eq_var t₁
    obtain ⟨b₂, rfl⟩ := lset_term_eq_var t₂
    rcases b₁ with e | i
    · exact e.elim
    rcases b₂ with e | j
    · exact e.elim
    simp only [BoundedFormula.Realize, Term.realize_var, Sum.elim_inr, frc_equal]
    rw [Subtype.ext_iff, hys, hys]
    exact truth_eq hG (hxs i).1 (hxs j).1
  | rel R ts =>
    intro xs ys hxs hys
    cases R
    obtain ⟨b₀, h₀⟩ := lset_term_eq_var (ts 0)
    obtain ⟨b₁, h₁⟩ := lset_term_eq_var (ts 1)
    rcases b₀ with e | i
    · exact e.elim
    rcases b₁ with e | j
    · exact e.elim
    change ((ts 0).realize (Sum.elim default ys)).1 ∈ ((ts 1).realize (Sum.elim default ys)).1 ↔
      ∃ p : S, coll S p ∈ G ∧ D.frcMem p.1 ((ts 0).realize (Sum.elim default fun i ↦ (xs i).1))
        ((ts 1).realize (Sum.elim default fun i ↦ (xs i).1))
    rw [h₀, h₁]
    simp only [Term.realize_var, Sum.elim_inr, hys]
    exact truth_mem hG (hxs i).1 (hxs j).1
  | imp φ ψ ihφ ihψ =>
    intro xs ys hxs hys
    simp only [BoundedFormula.realize_imp]
    rw [ihφ xs ys hxs hys, ihψ xs ys hxs hys]
    constructor
    · intro h
      obtain ⟨q₀, hq₀G, hQ, -⟩ := exists_G_of_denseBelow hG (decF D (φ.imp ψ)) (pv S xs)
        (pv_A S xs) _ (fun a b ↦ by
          simp only [decF, Formula.realize_sup, realize_frcAtF, Function.update_self]
          simp only [Function.comp_def, ne_eq, pn_ne_x, pn_ne_y, not_false_eq_true,
            Function.update_of_ne, pv_pn])
        (Gp_one hG) (D.denseBelow_decide _ (φ.imp ψ) default fun i ↦ (xs i).1)
      rcases hQ with hf | hn
      · exact ⟨q₀, hq₀G, hf⟩
      · exfalso
        have hq₀P := Gp_P hG hq₀G
        obtain ⟨hφ, hψn⟩ := (frc_not_imp hq₀P φ ψ _ _).1 hn
        obtain ⟨p', hp'G, hp'⟩ := h ⟨q₀, hq₀G, hφ⟩
        obtain ⟨r, hrG, hrq, hrp⟩ := Gp_directed hG hq₀G hp'G
        have hrP := Gp_P hG hrG
        exact hψn r.1 hrP hrq (D.frc_mono (Gp_P hG hp'G) hrP hrp ψ _ _ hp')
    · rintro ⟨p, hpG, hp⟩ ⟨q, hqG, hq⟩
      obtain ⟨r, hrG, hrp, hrq⟩ := Gp_directed hG hpG hqG
      have hrP := Gp_P hG hrG
      exact ⟨r, hrG, hp r.1 hrP hrp (D.frc_mono (Gp_P hG hqG) hrP hrq φ _ _ hq)⟩
  | all φ ih =>
    intro xs ys hxs hys
    have hsx : ∀ τ : S, D.IsName τ.1 → D.HS τ.1 →
        ∀ i, D.IsName (Fin.snoc (α := fun _ ↦ S) xs τ i).1 ∧
          D.HS (Fin.snoc (α := fun _ ↦ S) xs τ i).1 := fun τ h1 h2 i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using ⟨h1, h2⟩
      · simpa using hxs j
    have hsy : ∀ (τ : S) (y : NOf S G), y.1 = val (GzOf S G) (coll S τ).1 →
        ∀ i, (Fin.snoc (α := fun _ ↦ NOf S G) ys y i).1 =
          val (GzOf S G) (coll S (Fin.snoc (α := fun _ ↦ S) xs τ i)).1 := fun τ y hy i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using hy
      · simpa using hys j
    simp only [BoundedFormula.realize_all]
    constructor
    · intro h
      obtain ⟨q₀, hq₀G, hQ, -⟩ := exists_G_of_denseBelow hG (allDecF D φ) (pv S xs)
        (pv_A S xs) _ (fun a b ↦ by
          simp only [allDecF, Formula.realize_sup, realize_frcAtF, realize_exF, realize_witF,
            Function.update_self]
          simp only [Function.comp_def, ne_eq, pn_ne_x, pn_ne_y, pn_ne_t, not_false_eq_true,
            Function.update_of_ne, String.reduceEq, Function.update_self, pv_pn])
        (Gp_one hG) (D.denseBelow_all_or _ φ default fun i ↦ (xs i).1)
      rcases hQ with hf | hn
      · exact ⟨q₀, hq₀G, hf⟩
      · exfalso
        obtain ⟨τ, hτ⟩ := Hull.exists_mem_of_realize S (witF D φ) "t"
          (Function.update (pv S xs) "x" q₀) (by
            obtain ⟨τ, h1, h2, h3⟩ := hn
            refine ⟨τ, ?_⟩
            rw [realize_witF]
            simp only [Function.comp_update, ne_eq, pn_ne_x, pn_ne_t, not_false_eq_true,
              Function.update_of_ne, String.reduceEq, Function.update_self, Function.comp_apply,
              pv_pn]
            exact ⟨h1, h2, h3⟩)
        rw [realize_witF] at hτ
        simp only [Function.comp_update, ne_eq, pn_ne_x, pn_ne_t, not_false_eq_true,
          Function.update_of_ne, String.reduceEq, Function.update_self, Function.comp_apply,
          pv_pn] at hτ
        obtain ⟨h1, h2, h3⟩ := hτ
        have hy := val_coll_mem_modelNOf (G := G) h1 h2
        obtain ⟨p', hp'G, hp'⟩ :=
          (ih _ _ (hsx τ h1 h2) (hsy τ ⟨_, hy⟩ rfl)).1 (h ⟨_, hy⟩)
        rw [snoc_val] at hp'
        obtain ⟨r, hrG, hrq, hrp⟩ := Gp_directed hG hq₀G hp'G
        have hrP := Gp_P hG hrG
        exact h3 r.1 hrP hrq (D.frc_mono (Gp_P hG hp'G) hrP hrp φ _ _ hp')
    · rintro ⟨p, hpG, hp⟩ y
      obtain ⟨τ, h1, h2, hy⟩ := mem_modelNOf.1 y.2
      refine (ih _ _ (hsx τ h1 h2) (hsy τ y hy.symm)).2 ⟨p, hpG, ?_⟩
      rw [snoc_val]
      exact hp τ.1 h1 h2

/-- **The truth lemma.** For `G` generic over `M`, a formula `φ` of `Lset` with `n` bound
variables and hereditarily symmetric names `xs : Fin n → S` (hull elements):
`N ⊨ φ[(coll xs)^G]` (real membership in `N = modelNOf S G`) iff some `p ∈ S` with
`coll p ∈ G` forces `φ[xs]` in V. -/
theorem truth_lemma (hG : IsGenericM S G) {n : ℕ} (φ : Lset.BoundedFormula Empty n)
    (xs : Fin n → S) (hxs : ∀ i, D.IsName (xs i).1 ∧ D.HS (xs i).1) :
    φ.Realize default (fun i ↦ (⟨val (GzOf S G) (coll S (xs i)).1,
        val_coll_mem_modelNOf (hxs i).1 (hxs i).2⟩ : NOf S G)) ↔
      ∃ p : S, coll S p ∈ G ∧ D.Frc p.1 φ default (fun i ↦ (xs i).1) :=
  truth_aux hG φ xs _ hxs fun _ ↦ rfl

/-- **The truth lemma, transported form**: the same with the forcing symbol `frcM` of the
collapsed model at collapsed arguments (design §10 item 3). -/
theorem truth_lemma_frcM (hG : IsGenericM S G) {n : ℕ} (φ : Lset.BoundedFormula Empty n)
    (xs : Fin n → S) (hxs : ∀ i, D.IsName (xs i).1 ∧ D.HS (xs i).1) :
    φ.Realize default (fun i ↦ (⟨val (GzOf S G) (coll S (xs i)).1,
        val_coll_mem_modelNOf (hxs i).1 (hxs i).2⟩ : NOf S G)) ↔
      ∃ p : S, coll S p ∈ G ∧ frcM S φ (coll S p) (coll S ∘ xs) :=
  (truth_lemma hG φ xs hxs).trans
    (exists_congr fun p ↦ and_congr_right fun _ ↦ (frcM_collapse S φ p xs).symm)

/-- **The truth lemma for sentences**: `N ⊨ φ` iff some `p ∈ S` with `coll p ∈ G` forces `φ`
in V. -/
theorem truth_sentence (hG : IsGenericM S G) (φ : Lset.Sentence) :
    NOf S G ⊨ φ ↔ ∃ p : S, coll S p ∈ G ∧ D.FrcS p.1 φ := by
  have h := truth_aux hG φ Fin.elim0 default (fun i ↦ i.elim0) (fun i ↦ i.elim0)
  have he : (fun i : Fin 0 ↦ (Fin.elim0 i : S).1) = default := funext fun i ↦ i.elim0
  rw [he] at h
  exact h

end Truth

end SymForcingData

end OnbCohen.Forcing
