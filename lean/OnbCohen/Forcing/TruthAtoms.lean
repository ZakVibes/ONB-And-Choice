import OnbCohen.Forcing.ModelN

/-!
# The truth lemma for atomic formulas

Push 15a of the Stage 3 design (`stage3-design.md`, §10, audit O8). Fix symmetric forcing data
`D`, an elementary `Lset.sum (Lfrc D)`-substructure `S` of V = `ZFSet.{0}` (countable), and any
`G ⊆ M` with `IsGenericM S G` (e.g. `genericG S`); `GzOf S G` is `G` as a `ZFSet`
(`Gz S = GzOf S (genericG S)`). For names `σ, τ ∈ S`:

* `truth_eq`: `(coll σ)^G = (coll τ)^G ↔ ∃ p ∈ S, coll p ∈ G ∧ p ⊩ σ = τ` (in V);
* `truth_mem`: the same for `∈` and `D.frcMem`;
* `truth_eq_frcM`, `truth_mem_frcM`: the same with the transported symbol `frcM` at the
  collapses.

## Strategy (design §10, O8)

`D.Frc`, `D.frcEq`, `D.IsName` are **never evaluated at collapsed sets**: everything is stated at
hull elements (preimages in `S`), where they are honest V-facts (equal to the transported `frcM`
by `frcM_collapse`). The two bridges between V and `M` are:

* **Tarski–Vaught** (`Hull.exists_mem_of_realize`): a V-witness for a named
  `Lset.sum (Lfrc D)`-formula with parameters in `S` can be found in `S`. The formulas use the
  symbols `P`, `le` and `frc φ` for the atoms `eqAt` (`&0 = &1`) and `notMemAt` (`¬ &0 ∈ &1`)
  (`PAt`, `leAt`, `eqFrcAt`, `notMemFrcAt`), plus `pairInF` for `(a, b) ∈ t` and `exPairF`.
* **Definable dense sets** (`sep_mem_hull` (H1), `denseBelowM_coll` (H3),
  `exists_G_of_denseBelow` (H4)): a property defined by such a formula and dense below
  `p₀ ∈ G` in V is met by `G` below `p₀`, at a condition of `S`. `exists_G_pair` packages this
  with Tarski–Vaught for witness pairs. `mem_val_coll` (H2) describes the elements of
  `(coll σ)^G` through pairs of `σ` lying in `S`; `Gp_up`, `Gp_directed` are the filter laws.

"Forced ⇒ true" (`val_eq_of_frcEq`, `val_mem_of_frcMem`) is Kunen's induction on the left name.
"True ⇒ forced" (`exists_frcEq_of_val_eq`, `exists_frcMem_of_val_mem`, proved together by
induction on the left name) uses the dense set `EqDecide σ τ` (`denseBelow_eqDecide`): `q` forces
`σ = τ`, or `q` lies below an active pair `(a, b)` of one side with `q ⊩ ¬ (a ∈ other side)`.
Decision density alone would not suffice (design §10 item 4).
-/

open FirstOrder FirstOrder.Language

namespace OnbCohen.Forcing

namespace SymForcingData

open Named

variable {𝒢 : Type} [Group 𝒢] {D : SymForcingData 𝒢}

/-! ### Named formulas -/

/-- The atomic formula `&0 = &1` of `Lset`. -/
def eqAt : Lset.BoundedFormula Empty 2 :=
  BoundedFormula.equal (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))

/-- The atomic formula `&0 ∈ &1` of `Lset`. -/
def memAt : Lset.BoundedFormula Empty 2 :=
  BoundedFormula.rel SetRel.mem ![Term.var (Sum.inr 0), Term.var (Sum.inr 1)]

/-- The formula `¬ (&0 ∈ &1)` of `Lset`. -/
def notMemAt : Lset.BoundedFormula Empty 2 := memAt.not

theorem frc_eqAt (p a b : ZFSet.{0}) : D.Frc p (eqAt) default ![a, b] ↔ D.frcEq p a b :=
  Iff.rfl

theorem frc_notMemAt (p a b : ZFSet.{0}) :
    D.Frc p (notMemAt) default ![a, b] ↔ ∀ q ∈ D.P, D.le q p → ¬ D.frcMem q a b :=
  Iff.rfl

variable (D) in
/-- `P x`. -/
def PAt (x : String) : (Lset.sum (Lfrc D)).Formula String :=
  Relations.formula₁ (Sum.inr D.rP) (Term.var x)

variable (D) in
/-- `x ≤ y`. -/
def leAt (x y : String) : (Lset.sum (Lfrc D)).Formula String :=
  Relations.formula₂ (Sum.inr D.rLe) (Term.var x) (Term.var y)

variable (D) in
/-- `p ⊩ a = b` (the symbol `frc (eqAt)`). -/
def eqFrcAt (p a b : String) : (Lset.sum (Lfrc D)).Formula String :=
  Relations.formula (Sum.inr (D.rFrc (eqAt))) ![Term.var p, Term.var a, Term.var b]

variable (D) in
/-- `p ⊩ ¬ (a ∈ b)` (the symbol `frc (notMemAt)`). -/
def notMemFrcAt (p a b : String) : (Lset.sum (Lfrc D)).Formula String :=
  Relations.formula (Sum.inr (D.rFrc (notMemAt))) ![Term.var p, Term.var a, Term.var b]

@[simp]
theorem realize_PAt (x : String) (v : String → ZFSet.{0}) :
    (PAt D x).Realize v ↔ v x ∈ D.P := by
  simp [PAt, Formula.Realize, Relations.formula₁, Relations.formula,
    Relations.boundedFormula, BoundedFormula.Realize]

@[simp]
theorem realize_leAt (x y : String) (v : String → ZFSet.{0}) :
    (leAt D x y).Realize v ↔ D.le (v x) (v y) := by
  simp [leAt, Formula.Realize, Relations.formula₂, Relations.formula,
    Relations.boundedFormula, BoundedFormula.Realize]

@[simp]
theorem realize_eqFrcAt (p a b : String) (v : String → ZFSet.{0}) :
    (eqFrcAt D p a b).Realize v ↔ D.frcEq (v p) (v a) (v b) := by
  simp only [eqFrcAt, Formula.Realize, Relations.formula, Relations.boundedFormula,
    BoundedFormula.Realize]
  exact (relMap_frc D (eqAt) (v p) ![v a, v b]).trans (frc_eqAt _ _ _)


@[simp]
theorem realize_notMemFrcAt (p a b : String) (v : String → ZFSet.{0}) :
    (notMemFrcAt D p a b).Realize v ↔ ∀ q ∈ D.P, D.le q (v p) → ¬ D.frcMem q (v a) (v b) := by
  simp only [notMemFrcAt, Formula.Realize, Relations.formula, Relations.boundedFormula,
    BoundedFormula.Realize]
  exact (relMap_frc D notMemAt (v p) ![v a, v b]).trans (frc_notMemAt _ _ _)

variable (D) in
/-- `(a, b) ∈ t` (Kuratowski pair), free variables `"a"`, `"b"`, `t`. -/
def pairInF (t : String) : (Lset.sum (Lfrc D)).Formula String :=
  exF "_z" (allF "_u" ((memF "_u" "_z").iff
    (allF "_w" ((memF "_w" "_u").iff (eqF "_w" "a")) ⊔
      allF "_w" ((memF "_w" "_u").iff (eqF "_w" "a" ⊔ eqF "_w" "b")))) ⊓ memF "_z" t)

theorem realize_pairInF (t : String) (ht : t ≠ "_z") (v : String → ZFSet.{0}) :
    (pairInF D t).Realize v ↔ ZFSet.pair (v "a") (v "b") ∈ v t := by
  simp only [pairInF, realize_exF, Formula.realize_inf, realize_allF, Formula.realize_iff,
    Formula.realize_sup, realize_memF, realize_eqF, Function.update_self, ne_eq,
    String.reduceEq, not_false_eq_true, Function.update_of_ne, Function.update_of_ne ht]
  have h1 : ∀ u A : ZFSet.{0}, (∀ w, w ∈ u ↔ w = A) ↔ u = {A} := fun u A ↦ by
    simp [ZFSet.ext_iff]
  have h2 : ∀ u A B : ZFSet.{0}, (∀ w, w ∈ u ↔ w = A ∨ w = B) ↔ u = {A, B} := fun u A B ↦ by
    simp [ZFSet.ext_iff]
  simp only [h1, h2]
  constructor
  · rintro ⟨z, rfl, hzt⟩
    exact hzt
  · intro h
    exact ⟨_, rfl, h⟩

variable (D) in
/-- `∃ a b, (a, b) ∈ t ∧ x ≤ b ∧ ψ` (free variables `t`, `"x"` and those of `ψ` other than
`"a"`, `"b"`). -/
def exPairF (t : String) (ψ : (Lset.sum (Lfrc D)).Formula String) :
    (Lset.sum (Lfrc D)).Formula String :=
  exF "a" (exF "b" (pairInF D t ⊓ (leAt D "x" "b" ⊓ ψ)))

theorem realize_exPairF (t : String) (ht : t ≠ "a" ∧ t ≠ "b" ∧ t ≠ "_z")
    (ψ : (Lset.sum (Lfrc D)).Formula String) (v : String → ZFSet.{0}) :
    (exPairF D t ψ).Realize v ↔ ∃ a b, ZFSet.pair a b ∈ v t ∧ D.le (v "x") b ∧
      ψ.Realize (Function.update (Function.update v "a" a) "b" b) := by
  simp only [exPairF, realize_exF, Formula.realize_inf, realize_pairInF t ht.2.2, realize_leAt,
    Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne,
    Function.update_of_ne ht.1, Function.update_of_ne ht.2.1]

/-! ### A dense set for completeness (in V) -/

variable (D) in
/-- The property of the dense set used for "true ⇒ forced" (design §10 item 4): `q` forces
`σ = τ`, or `q` is below an *active* pair `(a, b)` of one side whose `a` is forced by `q` not
to be in the other side. -/
def EqDecide (σ τ q : ZFSet.{0}) : Prop :=
  D.frcEq q σ τ ∨
    (∃ a b, ZFSet.pair a b ∈ σ ∧ D.le q b ∧ ∀ r ∈ D.P, D.le r q → ¬ D.frcMem r a τ) ∨
    (∃ a b, ZFSet.pair a b ∈ τ ∧ D.le q b ∧ ∀ r ∈ D.P, D.le r q → ¬ D.frcMem r a σ)

/-- `EqDecide σ τ` is dense below every condition (no assumption on `σ`, `τ`). -/
theorem denseBelow_eqDecide (σ τ p : ZFSet.{0}) : D.DenseBelow (D.EqDecide σ τ) p := by
  intro q hq _
  by_cases hf : D.frcEq q σ τ
  · exact ⟨q, hq, D.le_refl q hq, Or.inl hf⟩
  rw [frcEq_iff] at hf
  simp only [not_and_or, not_forall] at hf
  rcases hf with ⟨π₁, s₁, h₁, hd⟩ | ⟨π₂, s₂, h₂, hd⟩
  · simp only [DenseBelow, not_forall, not_exists, not_and] at hd
    obtain ⟨r, hr, hrq, hbad⟩ := hd
    obtain ⟨hrs, -⟩ := hbad r hr (D.le_refl r hr)
    refine ⟨r, hr, hrq, Or.inr (Or.inl ⟨π₁, s₁, h₁, hrs, fun r' hr' hr'r hm ↦ ?_⟩)⟩
    obtain ⟨r'', hr'', hr''r', π, s, hπs, hr''s, he⟩ := hm r' hr' (D.le_refl r' hr')
    have hr''r := D.le_trans _ hr'' _ hr' _ hr hr''r' hr'r
    exact (hbad r'' hr'' hr''r).2 π s hπs hr''s he
  · simp only [DenseBelow, not_forall, not_exists, not_and] at hd
    obtain ⟨r, hr, hrq, hbad⟩ := hd
    obtain ⟨hrs, -⟩ := hbad r hr (D.le_refl r hr)
    refine ⟨r, hr, hrq, Or.inr (Or.inr ⟨π₂, s₂, h₂, hrs, fun r' hr' hr'r hm ↦ ?_⟩)⟩
    obtain ⟨r'', hr'', hr''r', π, s, hπs, hr''s, he⟩ := hm r' hr' (D.le_refl r' hr')
    have hr''r := D.le_trans _ hr'' _ hr' _ hr hr''r' hr'r
    exact (hbad r'' hr'' hr''r).2 π s hπs hr''s ((D.frcEq_comm _ _ _).1 he)

variable (D) in
/-- The named formula for `EqDecide (s) (t) (x)`. -/
def eqDecideF : (Lset.sum (Lfrc D)).Formula String :=
  eqFrcAt D "x" "s" "t" ⊔
    (exPairF D "s" (notMemFrcAt D "x" "a" "t") ⊔ exPairF D "t" (notMemFrcAt D "x" "a" "s"))

theorem realize_eqDecideF (w : String → ZFSet.{0}) :
    (eqDecideF D).Realize w ↔ D.EqDecide (w "s") (w "t") (w "x") := by
  have hs : "s" ≠ "a" ∧ "s" ≠ "b" ∧ "s" ≠ "_z" := by simp
  have ht : "t" ≠ "a" ∧ "t" ≠ "b" ∧ "t" ≠ "_z" := by simp
  simp only [eqDecideF, Formula.realize_sup, realize_eqFrcAt, realize_exPairF "s" hs,
    realize_exPairF "t" ht, realize_notMemFrcAt, Function.update_self, ne_eq, String.reduceEq,
    not_false_eq_true, Function.update_of_ne, EqDecide]

/-! ### Hull lemmas: separation and witnesses -/

section HullLemmas

variable (S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0})

/-- **(H1) Definable subsets lie in the hull.** If the named formula `φ` (variable `"x"`,
parameters from `S` via `v`, not using `"y"`) defines `Q`, then `{x ∈ v "A" : Q x} ∈ S`. -/
theorem sep_mem_hull (φ : (Lset.sum (Lfrc D)).Formula String) (v : String → S)
    (Q : ZFSet.{0} → Prop)
    (hφ : ∀ a b : ZFSet.{0},
      φ.Realize (Function.update (Function.update (Subtype.val ∘ v) "y" b) "x" a) ↔ Q a) :
    (v "A").1.sep Q ∈ S := by
  obtain ⟨c, hc⟩ := Hull.exists_mem_of_realize S
    (allF "x" ((memF "x" "y").iff (memF "x" "A" ⊓ φ))) "y" v ⟨(v "A").1.sep Q, by
      rw [realize_allF]
      intro a
      simp only [Formula.realize_iff, Formula.realize_inf, realize_memF, Function.update_self,
        ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, Function.comp_apply,
        hφ, ZFSet.mem_sep]⟩
  have : c.1 = (v "A").1.sep Q := by
    ext a
    rw [realize_allF] at hc
    have := hc a
    simp only [Formula.realize_iff, Formula.realize_inf, realize_memF, Function.update_self,
      ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, Function.comp_apply,
      hφ] at this
    rw [ZFSet.mem_sep]
    exact this
  exact this ▸ c.2

/-- **Tarski–Vaught for pairs.** A witness pair of `exPairF t ψ` with parameters in `S` can be
chosen with both components in `S`. -/
theorem exists_pair_hull (t : String) (ht : t ≠ "a" ∧ t ≠ "b" ∧ t ≠ "_z")
    (ψ : (Lset.sum (Lfrc D)).Formula String) (v : String → S)
    (h : (exPairF D t ψ).Realize (Subtype.val ∘ v)) :
    ∃ a b : S, ZFSet.pair a.1 b.1 ∈ (v t).1 ∧ D.le (v "x").1 b.1 ∧
      ψ.Realize (Function.update (Function.update (Subtype.val ∘ v) "a" a.1) "b" b.1) := by
  rw [exPairF, realize_exF] at h
  obtain ⟨a, ha⟩ := Hull.exists_mem_of_realize S _ "a" v h
  rw [realize_exF, ← Function.comp_update] at ha
  obtain ⟨b, hb⟩ := Hull.exists_mem_of_realize S _ "b" _ ha
  rw [Function.comp_update, Formula.realize_inf, Formula.realize_inf, realize_pairInF t ht.2.2,
    realize_leAt] at hb
  simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
    Function.update_of_ne, Function.update_of_ne ht.1, Function.update_of_ne ht.2.1,
    Function.comp_apply] at hb
  exact ⟨a, b, hb.1, hb.2.1, hb.2.2⟩

end HullLemmas

/-! ### The generic filter at the level of preimages -/

section Generic

variable (S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0}) [Countable S]
  {G : Set (Hull.Model S)}

/-- A filter `G ⊆ M` as a `ZFSet` (for `G = genericG S` this is `Gz S`). -/
noncomputable def GzOf (G : Set (Hull.Model S)) : ZFSet.{0} := ZFSet.range fun g : G ↦ g.1.1

theorem Gz_eq_GzOf : Gz S = GzOf S (genericG S) := rfl

/-- `coll x ∈ G` read off from the `ZFSet` `GzOf S G`. -/
theorem coll_mem_GzOf {x : S} : (coll S x).1 ∈ GzOf S G ↔ coll S x ∈ G := by
  rw [GzOf, ZFSet.mem_range]
  constructor
  · rintro ⟨g, hg⟩
    exact (Subtype.ext hg : g.1 = coll S x) ▸ g.2
  · intro h
    exact ⟨⟨_, h⟩, rfl⟩

/-- **(H2) Elements of a collapsed name**, at hull level: for a name `σ ∈ S`, the elements of
`(coll σ)^G` are the values `(coll π)^G` with `π, s ∈ S`, `(π, s) ∈ σ` and `coll s ∈ G`. -/
theorem mem_val_coll {σ : S} (hσ : D.IsName σ.1) (z : ZFSet.{0}) :
    z ∈ val (GzOf S G) (coll S σ).1 ↔
      ∃ π s : S, ZFSet.pair π.1 s.1 ∈ σ.1 ∧ coll S s ∈ G ∧ z = val (GzOf S G) (coll S π).1 := by
  rw [mem_val_iff]
  constructor
  · rintro ⟨τ, p, hτp, hp, rfl⟩
    obtain ⟨a, b, hab, -, -, he⟩ := mem_coll_of_isNameM S ((IsNameM_collapse S σ).2 hσ) hτp
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 he
    exact ⟨a, b, hab, (coll_mem_GzOf S).1 hp, rfl⟩
  · rintro ⟨π, s, hπs, hs, rfl⟩
    refine ⟨(coll S π).1, (coll S s).1, ?_, (coll_mem_GzOf S).2 hs, rfl⟩
    have h := (Hull.collapse_mem_collapse_iff S ⟨_, Hull.pair_mem S π.2 s.2⟩ σ).2 hπs
    rwa [Hull.collapse_pair] at h

/-- Conversely, a pair `(π, s) ∈ σ` from `S` with `coll s ∈ G` gives an element. -/
theorem val_mem_val_coll {σ π s : S} (hσ : D.IsName σ.1) (h : ZFSet.pair π.1 s.1 ∈ σ.1)
    (hs : coll S s ∈ G) : val (GzOf S G) (coll S π).1 ∈ val (GzOf S G) (coll S σ).1 :=
  (mem_val_coll S hσ _).2 ⟨π, s, h, hs, rfl⟩

variable {S}

theorem Gp_P (hG : IsGenericM S G) {p : S} (hp : coll S p ∈ G) : p.1 ∈ D.P :=
  (PM_collapse S p).1 (hG.subset_PM _ hp)

/-- `G` is upward closed, at hull level. -/
theorem Gp_up (hG : IsGenericM S G) {p q : S} (hp : coll S p ∈ G) (hq : q.1 ∈ D.P)
    (hpq : D.le p.1 q.1) : coll S q ∈ G :=
  hG.up_closed _ hp _ ((PM_collapse S q).2 hq) ((leM_collapse S p q).2 hpq)

/-- `G` is directed, at hull level. -/
theorem Gp_directed (hG : IsGenericM S G) {p q : S} (hp : coll S p ∈ G) (hq : coll S q ∈ G) :
    ∃ r : S, coll S r ∈ G ∧ D.le r.1 p.1 ∧ D.le r.1 q.1 := by
  obtain ⟨r, hrG, hrp, hrq⟩ := hG.directed _ hp _ hq
  obtain ⟨r, rfl⟩ := exists_coll S r
  exact ⟨r, hrG, (leM_collapse S r p).1 hrp, (leM_collapse S r q).1 hrq⟩

theorem Gp_one (hG : IsGenericM S G) : coll S ⟨D.one, one_mem_hull S⟩ ∈ G := hG.one_mem

variable (S) in
/-- **(H3) Density transfers to `M`.** If the conditions in `E ∈ S` are dense below `p₀ ∈ S`
in V, then `coll E` is dense below `coll p₀` in `M` (witnesses in `S` by Tarski–Vaught). -/
theorem denseBelowM_coll {E p₀ : S} (hd : D.DenseBelow (· ∈ E.1) p₀.1) :
    DenseBelowM S (coll S E) (coll S p₀) := by
  intro r hr hrp
  obtain ⟨r, rfl⟩ := exists_coll S r
  rw [PM_collapse] at hr
  rw [leM_collapse] at hrp
  obtain ⟨q, hq, hqr, hqE⟩ := hd r.1 hr hrp
  obtain ⟨q', hq'⟩ := Hull.exists_mem_of_realize S
    (memF "q" "E" ⊓ (PAt D "q" ⊓ leAt D "q" "r")) "q" (fun s ↦ if s = "E" then E else r)
    ⟨q, by simp only [Formula.realize_inf, realize_memF, realize_PAt, realize_leAt,
      Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne,
      Function.comp_apply, ↓reduceIte]; exact ⟨hqE, hq, hqr⟩⟩
  simp only [Formula.realize_inf, realize_memF, realize_PAt, realize_leAt,
    Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne,
    Function.comp_apply, ↓reduceIte] at hq'
  exact ⟨coll S q', (PM_collapse S q').2 hq'.2.1, (leM_collapse S q' r).2 hq'.2.2,
    (Hull.collapse_mem_collapse_iff S q' E).2 hq'.1⟩

/-- **(H4) Generic witnesses for definable dense properties.** If `p₀ ∈ S` has `coll p₀ ∈ G`
and the property `Q`, defined by a named formula `φ` (variable `"x"`, parameters `v` in `S`
with `v "A" = P`, not using `"y"`), is dense below `p₀` in V, then some `q₀ ∈ S` with
`coll q₀ ∈ G` has `Q q₀` and `q₀ ≤ p₀`. -/
theorem exists_G_of_denseBelow (hG : IsGenericM S G) (φ : (Lset.sum (Lfrc D)).Formula String)
    (v : String → S) (hA : (v "A").1 = D.P) (Q : ZFSet.{0} → Prop)
    (hφ : ∀ a b : ZFSet.{0},
      φ.Realize (Function.update (Function.update (Subtype.val ∘ v) "y" b) "x" a) ↔ Q a)
    {p₀ : S} (hp₀ : coll S p₀ ∈ G) (hd : D.DenseBelow Q p₀.1) :
    ∃ q₀ : S, coll S q₀ ∈ G ∧ Q q₀.1 ∧ D.le q₀.1 p₀.1 := by
  let E : S := ⟨(v "A").1.sep Q, sep_mem_hull S φ v Q hφ⟩
  have hdE : D.DenseBelow (· ∈ E.1) p₀.1 := fun q hq hqp ↦ by
    obtain ⟨r, hr, hrq, hQ⟩ := hd q hq hqp
    exact ⟨r, hr, hrq, ZFSet.mem_sep.2 ⟨hA ▸ hr, hQ⟩⟩
  obtain ⟨q, hqG, hqE, hqp⟩ := hG.meets_denseBelow _ hp₀ _ (denseBelowM_coll S hdE)
  obtain ⟨q₀, rfl⟩ := exists_coll S q
  have hm : q₀.1 ∈ E.1 := (Hull.collapse_mem_collapse_iff S q₀ E).1 hqE
  exact ⟨q₀, hqG, (ZFSet.mem_sep.1 hm).2, (leM_collapse S q₀ p₀).1 hqp⟩

variable (S) in
/-- The parameter assignment `"A" ↦ P`, `"p" ↦ π`, everything else `↦ t`. -/
noncomputable def asg (π t : S) : String → S :=
  fun s ↦ if s = "A" then ⟨D.P, P_mem_hull S⟩ else if s = "p" then π else t

/-- **Generic witness pairs.** If densely many `q ≤ p₀` have a pair `(a, b) ∈ t` with `q ≤ b`
and `R q π a` (for `R` defined by a named formula `ψ` in the variables `"x"`, `"p"`, `"a"`),
then there are `q₀, a, b ∈ S` with `coll q₀ ∈ G`, `q₀ ≤ p₀`, `(a, b) ∈ t`, `q₀ ≤ b` and
`R q₀ π a`. -/
theorem exists_G_pair (hG : IsGenericM S G) (ψ : (Lset.sum (Lfrc D)).Formula String)
    (R : ZFSet.{0} → ZFSet.{0} → ZFSet.{0} → Prop)
    (hψ : ∀ w : String → ZFSet.{0}, ψ.Realize w ↔ R (w "x") (w "p") (w "a"))
    {p₀ π t : S} (hp₀ : coll S p₀ ∈ G)
    (hd : D.DenseBelow (fun q ↦ ∃ a b, ZFSet.pair a b ∈ t.1 ∧ D.le q b ∧ R q π.1 a) p₀.1) :
    ∃ q₀ a b : S, coll S q₀ ∈ G ∧ D.le q₀.1 p₀.1 ∧ ZFSet.pair a.1 b.1 ∈ t.1 ∧
      D.le q₀.1 b.1 ∧ R q₀.1 π.1 a.1 := by
  have ht : "t" ≠ "a" ∧ "t" ≠ "b" ∧ "t" ≠ "_z" := by simp
  obtain ⟨q₀, hq₀G, hQ, hle⟩ := exists_G_of_denseBelow hG (exPairF D "t" ψ) (asg S π t) rfl _
    (fun a b ↦ by
      rw [realize_exPairF "t" ht]
      simp [asg, hψ]) hp₀ hd
  obtain ⟨a, b, hab, hq₀b, hR⟩ := exists_pair_hull S "t" ht ψ (Function.update (asg S π t) "x" q₀)
    (by
      rw [realize_exPairF "t" ht]
      simpa [asg, hψ, Function.comp_update] using hQ)
  simp only [asg, Function.comp_update, hψ, Function.update_self, ne_eq, String.reduceEq,
    not_false_eq_true, Function.update_of_ne, Function.comp_apply, ↓reduceIte] at hab hq₀b hR
  exact ⟨q₀, a, b, hq₀G, hle, hab, hq₀b, hR⟩

/-! ### The truth lemma for atoms, "forced implies true" -/

/-- Induction form of `val_eq_of_frcEq`. -/
private theorem val_eq_of_frcEq_aux (hG : IsGenericM S G) (x : ZFSet.{0}) :
    ∀ σ τ p : S, σ.1 = x → D.IsName σ.1 → D.IsName τ.1 → coll S p ∈ G →
      D.frcEq p.1 σ.1 τ.1 → val (GzOf S G) (coll S σ).1 = val (GzOf S G) (coll S τ).1 := by
  induction x using transGen_induction with
  | h x ih =>
  rintro σ τ p rfl hσ hτ hp h
  rw [frcEq_iff] at h
  have hσ' := ((D.isName_iff' σ.1).1 hσ).2
  have hτ' := ((D.isName_iff' τ.1).1 hτ).2
  have hpP := Gp_P hG hp
  ext z
  constructor
  · intro hz
    obtain ⟨π₁, s₁, h₁, hs₁, rfl⟩ := (mem_val_coll S hσ z).1 hz
    obtain ⟨hs₁P, hπ₁⟩ := hσ' _ _ h₁
    obtain ⟨r₀, hr₀G, hr₀p, hr₀s⟩ := Gp_directed hG hp hs₁
    have hr₀P := Gp_P hG hr₀G
    obtain ⟨q₀, a, b, hq₀G, -, hab, hq₀b, he⟩ := exists_G_pair hG (eqFrcAt D "x" "p" "a")
      (fun q x y ↦ D.frcEq q x y) (fun w ↦ realize_eqFrcAt _ _ _ w) (π := π₁) (t := τ) hr₀G
      (fun q hq hqr ↦ by
        obtain ⟨r, hr, hrq, hS⟩ :=
          h.1 π₁.1 s₁.1 h₁ q hq (D.le_trans _ hq _ hr₀P _ hpP hqr hr₀p)
        exact ⟨r, hr, hrq, hS (D.le_trans _ hr _ hq _ hs₁P hrq
          (D.le_trans _ hq _ hr₀P _ hs₁P hqr hr₀s))⟩)
    obtain ⟨hbP, haN⟩ := hτ' _ _ hab
    rw [ih π₁.1 (transGen_of_pair_mem h₁) π₁ a q₀ rfl hπ₁ haN hq₀G he]
    exact val_mem_val_coll S hτ hab (Gp_up hG hq₀G hbP hq₀b)
  · intro hz
    obtain ⟨π₂, s₂, h₂, hs₂, rfl⟩ := (mem_val_coll S hτ z).1 hz
    obtain ⟨hs₂P, hπ₂⟩ := hτ' _ _ h₂
    obtain ⟨r₀, hr₀G, hr₀p, hr₀s⟩ := Gp_directed hG hp hs₂
    have hr₀P := Gp_P hG hr₀G
    obtain ⟨q₀, a, b, hq₀G, -, hab, hq₀b, he⟩ := exists_G_pair hG (eqFrcAt D "x" "a" "p")
      (fun q x y ↦ D.frcEq q y x) (fun w ↦ realize_eqFrcAt _ _ _ w) (π := π₂) (t := σ) hr₀G
      (fun q hq hqr ↦ by
        obtain ⟨r, hr, hrq, hS⟩ :=
          h.2 π₂.1 s₂.1 h₂ q hq (D.le_trans _ hq _ hr₀P _ hpP hqr hr₀p)
        exact ⟨r, hr, hrq, hS (D.le_trans _ hr _ hq _ hs₂P hrq
          (D.le_trans _ hq _ hr₀P _ hs₂P hqr hr₀s))⟩)
    obtain ⟨hbP, haN⟩ := hσ' _ _ hab
    rw [← ih a.1 (transGen_of_pair_mem hab) a π₂ q₀ rfl haN hπ₂ hq₀G he]
    exact val_mem_val_coll S hσ hab (Gp_up hG hq₀G hbP hq₀b)

/-- **Truth lemma, `=`, forced ⇒ true (T1=).** For names `σ, τ ∈ S` and `p ∈ S` with
`coll p ∈ G`: if `p ⊩ σ = τ` (in V) then `(coll σ)^G = (coll τ)^G`. -/
theorem val_eq_of_frcEq (hG : IsGenericM S G) {σ τ p : S} (hσ : D.IsName σ.1)
    (hτ : D.IsName τ.1) (hp : coll S p ∈ G) (h : D.frcEq p.1 σ.1 τ.1) :
    val (GzOf S G) (coll S σ).1 = val (GzOf S G) (coll S τ).1 :=
  val_eq_of_frcEq_aux hG σ.1 σ τ p rfl hσ hτ hp h

/-- **Truth lemma, `∈`, forced ⇒ true (T1∈).** For names `σ, τ ∈ S` and `p ∈ S` with
`coll p ∈ G`: if `p ⊩ σ ∈ τ` (in V) then `(coll σ)^G ∈ (coll τ)^G`. -/
theorem val_mem_of_frcMem (hG : IsGenericM S G) {σ τ p : S} (hσ : D.IsName σ.1)
    (hτ : D.IsName τ.1) (hp : coll S p ∈ G) (h : D.frcMem p.1 σ.1 τ.1) :
    val (GzOf S G) (coll S σ).1 ∈ val (GzOf S G) (coll S τ).1 := by
  obtain ⟨q₀, a, b, hq₀G, -, hab, hq₀b, he⟩ := exists_G_pair hG (eqFrcAt D "x" "p" "a")
    (fun q x y ↦ D.frcEq q x y) (fun w ↦ realize_eqFrcAt _ _ _ w) (π := σ) (t := τ) hp h
  obtain ⟨hbP, haN⟩ := ((D.isName_iff' τ.1).1 hτ).2 _ _ hab
  rw [val_eq_of_frcEq hG hσ haN hq₀G he]
  exact val_mem_val_coll S hτ hab (Gp_up hG hq₀G hbP hq₀b)

/-! ### The truth lemma for atoms, "true implies forced" -/

variable (S) in
/-- The parameter assignment `"A" ↦ P`, `"s" ↦ σ`, everything else `↦ τ`. -/
noncomputable def asg2 (σ τ : S) : String → S :=
  fun s ↦ if s = "A" then ⟨D.P, P_mem_hull S⟩ else if s = "s" then σ else τ

/-- Induction form of `T2=` and `T2∈` together (induction on the left name). -/
private theorem frc_of_val_aux (hG : IsGenericM S G) (x : ZFSet.{0}) :
    ∀ σ : S, σ.1 = x → D.IsName σ.1 →
      (∀ τ : S, D.IsName τ.1 → val (GzOf S G) (coll S σ).1 = val (GzOf S G) (coll S τ).1 →
        ∃ p : S, coll S p ∈ G ∧ D.frcEq p.1 σ.1 τ.1) ∧
      (∀ τ : S, D.IsName τ.1 → val (GzOf S G) (coll S σ).1 ∈ val (GzOf S G) (coll S τ).1 →
        ∃ p : S, coll S p ∈ G ∧ D.frcMem p.1 σ.1 τ.1) := by
  induction x using transGen_induction with
  | h x ih =>
  rintro σ rfl hσ
  have hσ' := ((D.isName_iff' σ.1).1 hσ).2
  have hEq : ∀ τ : S, D.IsName τ.1 →
      val (GzOf S G) (coll S σ).1 = val (GzOf S G) (coll S τ).1 →
        ∃ p : S, coll S p ∈ G ∧ D.frcEq p.1 σ.1 τ.1 := by
    intro τ hτ he
    have hτ' := ((D.isName_iff' τ.1).1 hτ).2
    have hs : "s" ≠ "a" ∧ "s" ≠ "b" ∧ "s" ≠ "_z" := by simp
    have ht : "t" ≠ "a" ∧ "t" ≠ "b" ∧ "t" ≠ "_z" := by simp
    obtain ⟨q₀, hq₀G, hQ, -⟩ := exists_G_of_denseBelow hG (eqDecideF D) (asg2 S σ τ) rfl
      (D.EqDecide σ.1 τ.1) (fun a b ↦ by rw [realize_eqDecideF]; simp [asg2]) (Gp_one hG)
      (denseBelow_eqDecide _ _ _)
    have hq₀P := Gp_P hG hq₀G
    rcases hQ with hf | hb | hb
    · exact ⟨q₀, hq₀G, hf⟩
    · exfalso
      obtain ⟨a, b, hab, hq₀b, hbad⟩ := exists_pair_hull S "s" hs (notMemFrcAt D "x" "a" "t")
        (Function.update (asg2 S σ τ) "x" q₀)
        (by rw [realize_exPairF "s" hs]; simpa [asg2, Function.comp_update] using hb)
      simp only [asg2, Function.comp_update, realize_notMemFrcAt, Function.update_self, ne_eq,
        String.reduceEq, not_false_eq_true, Function.update_of_ne, Function.comp_apply,
        ↓reduceIte] at hab hq₀b hbad
      obtain ⟨hbP, haN⟩ := hσ' _ _ hab
      have hm : val (GzOf S G) (coll S a).1 ∈ val (GzOf S G) (coll S τ).1 :=
        he ▸ val_mem_val_coll S hσ hab (Gp_up hG hq₀G hbP hq₀b)
      obtain ⟨p', hp'G, hp'⟩ := (ih a.1 (transGen_of_pair_mem hab) a rfl haN).2 τ hτ hm
      obtain ⟨r, hrG, hrq, hrp⟩ := Gp_directed hG hq₀G hp'G
      have hrP := Gp_P hG hrG
      exact hbad r.1 hrP hrq (D.frcMem_mono (Gp_P hG hp'G) hrP hrp hp')
    · exfalso
      obtain ⟨a, b, hab, hq₀b, hbad⟩ := exists_pair_hull S "t" ht (notMemFrcAt D "x" "a" "s")
        (Function.update (asg2 S σ τ) "x" q₀)
        (by rw [realize_exPairF "t" ht]; simpa [asg2, Function.comp_update] using hb)
      simp only [asg2, Function.comp_update, realize_notMemFrcAt, Function.update_self, ne_eq,
        String.reduceEq, not_false_eq_true, Function.update_of_ne, Function.comp_apply,
        ↓reduceIte] at hab hq₀b hbad
      obtain ⟨hbP, haN⟩ := hτ' _ _ hab
      have hm : val (GzOf S G) (coll S a).1 ∈ val (GzOf S G) (coll S σ).1 :=
        he.symm ▸ val_mem_val_coll S hτ hab (Gp_up hG hq₀G hbP hq₀b)
      obtain ⟨π₁, s₁, h₁, hs₁G, hae⟩ := (mem_val_coll S hσ _).1 hm
      obtain ⟨hs₁P, hπ₁⟩ := hσ' _ _ h₁
      obtain ⟨p', hp'G, hp'⟩ :=
        (ih π₁.1 (transGen_of_pair_mem h₁) π₁ rfl hπ₁).1 a haN hae.symm
      obtain ⟨r₁, hr₁G, hr₁q, hr₁s⟩ := Gp_directed hG hq₀G hs₁G
      obtain ⟨r, hrG, hrr₁, hrp⟩ := Gp_directed hG hr₁G hp'G
      have hrP := Gp_P hG hrG
      have hr₁P := Gp_P hG hr₁G
      have hp'P := Gp_P hG hp'G
      refine hbad r.1 hrP (D.le_trans _ hrP _ hr₁P _ hq₀P hrr₁ hr₁q)
        (D.denseBelow_of_forall fun q hq hqr ↦ ⟨π₁.1, s₁.1, h₁, ?_, ?_⟩)
      · exact D.le_trans _ hq _ hrP _ hs₁P hqr (D.le_trans _ hrP _ hr₁P _ hs₁P hrr₁ hr₁s)
      · exact (D.frcEq_comm _ _ _).1
          (D.frcEq_mono hp'P hq (D.le_trans _ hq _ hrP _ hp'P hqr hrp) hp')
  refine ⟨hEq, fun τ hτ hm ↦ ?_⟩
  obtain ⟨π, s, hπs, hsG, he⟩ := (mem_val_coll S hτ _).1 hm
  obtain ⟨hsP, hπ⟩ := ((D.isName_iff' τ.1).1 hτ).2 _ _ hπs
  obtain ⟨p', hp'G, hp'⟩ := hEq π hπ he
  obtain ⟨r, hrG, hrs, hrp⟩ := Gp_directed hG hsG hp'G
  have hrP := Gp_P hG hrG
  have hp'P := Gp_P hG hp'G
  exact ⟨r, hrG, D.denseBelow_of_forall fun q hq hqr ↦ ⟨π.1, s.1, hπs,
    D.le_trans _ hq _ hrP _ hsP hqr hrs,
    D.frcEq_mono hp'P hq (D.le_trans _ hq _ hrP _ hp'P hqr hrp) hp'⟩⟩

/-- **Truth lemma, `=`, true ⇒ forced (T2=).** For names `σ, τ ∈ S`: if
`(coll σ)^G = (coll τ)^G` then some `p ∈ S` with `coll p ∈ G` has `p ⊩ σ = τ` (in V). -/
theorem exists_frcEq_of_val_eq (hG : IsGenericM S G) {σ τ : S} (hσ : D.IsName σ.1)
    (hτ : D.IsName τ.1)
    (h : val (GzOf S G) (coll S σ).1 = val (GzOf S G) (coll S τ).1) :
    ∃ p : S, coll S p ∈ G ∧ D.frcEq p.1 σ.1 τ.1 :=
  (frc_of_val_aux hG σ.1 σ rfl hσ).1 τ hτ h

/-- **Truth lemma, `∈`, true ⇒ forced (T2∈).** For names `σ, τ ∈ S`: if
`(coll σ)^G ∈ (coll τ)^G` then some `p ∈ S` with `coll p ∈ G` has `p ⊩ σ ∈ τ` (in V). -/
theorem exists_frcMem_of_val_mem (hG : IsGenericM S G) {σ τ : S} (hσ : D.IsName σ.1)
    (hτ : D.IsName τ.1)
    (h : val (GzOf S G) (coll S σ).1 ∈ val (GzOf S G) (coll S τ).1) :
    ∃ p : S, coll S p ∈ G ∧ D.frcMem p.1 σ.1 τ.1 :=
  (frc_of_val_aux hG σ.1 σ rfl hσ).2 τ hτ h

/-- **Truth lemma for `=`** (atomic, hull level): for names `σ, τ ∈ S`,
`(coll σ)^G = (coll τ)^G` iff some `p ∈ S` with `coll p ∈ G` forces `σ = τ` in V. -/
theorem truth_eq (hG : IsGenericM S G) {σ τ : S} (hσ : D.IsName σ.1) (hτ : D.IsName τ.1) :
    val (GzOf S G) (coll S σ).1 = val (GzOf S G) (coll S τ).1 ↔
      ∃ p : S, coll S p ∈ G ∧ D.frcEq p.1 σ.1 τ.1 :=
  ⟨exists_frcEq_of_val_eq hG hσ hτ, fun ⟨_, hp, h⟩ ↦ val_eq_of_frcEq hG hσ hτ hp h⟩

/-- **Truth lemma for `∈`** (atomic, hull level): for names `σ, τ ∈ S`,
`(coll σ)^G ∈ (coll τ)^G` iff some `p ∈ S` with `coll p ∈ G` forces `σ ∈ τ` in V. -/
theorem truth_mem (hG : IsGenericM S G) {σ τ : S} (hσ : D.IsName σ.1) (hτ : D.IsName τ.1) :
    val (GzOf S G) (coll S σ).1 ∈ val (GzOf S G) (coll S τ).1 ↔
      ∃ p : S, coll S p ∈ G ∧ D.frcMem p.1 σ.1 τ.1 :=
  ⟨exists_frcMem_of_val_mem hG hσ hτ, fun ⟨_, hp, h⟩ ↦ val_mem_of_frcMem hG hσ hτ hp h⟩

/-- `truth_eq` phrased with the **transported** forcing symbol at collapsed arguments:
`(coll σ)^G = (coll τ)^G` iff some `p ∈ G` has `p ⊩^M σ = τ` (`frcM`, design §10 item 3). -/
theorem truth_eq_frcM (hG : IsGenericM S G) {σ τ : S} (hσ : D.IsName σ.1)
    (hτ : D.IsName τ.1) :
    val (GzOf S G) (coll S σ).1 = val (GzOf S G) (coll S τ).1 ↔
      ∃ p : S, coll S p ∈ G ∧ frcM S eqAt (coll S p) (coll S ∘ ![σ, τ]) :=
  (truth_eq hG hσ hτ).trans
    (exists_congr fun p ↦ and_congr_right fun _ ↦ (frcM_collapse S eqAt p ![σ, τ]).symm)

/-- `truth_mem` phrased with the transported forcing symbol `frcM` for `&0 ∈ &1`. -/
theorem truth_mem_frcM (hG : IsGenericM S G) {σ τ : S} (hσ : D.IsName σ.1)
    (hτ : D.IsName τ.1) :
    val (GzOf S G) (coll S σ).1 ∈ val (GzOf S G) (coll S τ).1 ↔
      ∃ p : S, coll S p ∈ G ∧ frcM S memAt (coll S p) (coll S ∘ ![σ, τ]) :=
  (truth_mem hG hσ hτ).trans
    (exists_congr fun p ↦ and_congr_right fun _ ↦ (frcM_collapse S memAt p ![σ, τ]).symm)

variable (S) in
/-- The value at `genericG S` of a hereditarily symmetric name of `S` lies in `N = modelN S`. -/
theorem val_coll_mem_modelN {σ : S} (hσ : D.IsName σ.1) (hs : D.HS σ.1) :
    val (GzOf S (genericG S)) (coll S σ).1 ∈ modelN S :=
  (mem_modelN S).2 ⟨_, (IsNameM_collapse S σ).2 hσ, (HSM_collapse S σ).2 hs, rfl⟩

end Generic

end SymForcingData

end OnbCohen.Forcing
