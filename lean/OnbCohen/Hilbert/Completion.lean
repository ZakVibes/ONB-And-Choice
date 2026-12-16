import OnbCohen.Hilbert.Predicates

/-!
# The Lean Hilbert-space completion of an internal inner product space (Stage 4, Push 23)

Design `stage4-design.md` §3 and audit O12 §5. Given a set `N : ZFSet.{0}` and a space `h`
satisfying `IsIPS N h`, we construct the complex Hilbert space `HilbCompletion N h hh` (playing the
`V[G]`-completion `H` of `H^N` in Stage 1–2) and the canonical embedding `embed hh : Vec h → H`.

## Construction
1. `Vec h := {x // x ∈ ipsX h}` is the carrier subtype.
2. `preInner h` on `Vec h →₀ ℂ` is `⟨∑ aᵢ xᵢ, ∑ bⱼ yⱼ⟩ = ∑ conj aᵢ * bⱼ * decIp h xᵢ yⱼ`.
   Positive semidefiniteness is proved first on `ℚ(i)`-combinations (using `IsIPS.has_gaussRat`
   and `IsIPS.ip_self_nonneg`), then extended to all `ℂ`-combinations by continuity and density of
   `ℚ(i)` in `ℂ`.
3. Wrapping `Vec h →₀ ℂ` in `PreHilb N h hh` gives `PreInnerProductSpace.Core ℂ`, hence
   `SeminormedAddCommGroup` and `InnerProductSpace ℂ`.
4. `HilbCompletion N h hh := UniformSpace.Completion (PreHilb N h hh)` automatically quotients by
   inseparable (null) vectors and completes, yielding `[NormedAddCommGroup H]`,
   `[InnerProductSpace ℂ H]`, and `[CompleteSpace H]` directly via Mathlib's
   `UniformSpace.Completion`.

## Main results
* `inner_embed`: `⟪embed hh x, embed hh y⟫_ℂ = decIp h x.1 y.1`.
* `embed_vzero`, `embed_vadd`, `embed_vsmul`, `embed_vsub`: `embed` preserves `0`, `+`, `ℂ^N`-smul,
  and `-`.
* `norm_sub_embed_sq`: `‖embed hh x - embed hh y‖ ^ 2 = distSq h x.1 y.1` (isometry).
* `embed_injective`: `embed hh` is injective.
* `zero_mem_range_embed`, `add_mem_range_embed`, `smul_gaussRat_mem_range_embed`: `Set.range embed`
  satisfies `DefData`'s `inN` closure properties.
* `closure_range_embed_eq_univ` (**A1**): `closure (Set.range (embed hh)) = Set.univ`.
-/

open ZFSet Filter Topology

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen

/-! ### Formal finite `ℂ`-linear combinations and the pre-inner product -/

/-- The carrier subtype of vectors belonging to `ipsX h`. -/
abbrev Vec (h : ZFSet.{0}) := {x : ZFSet.{0} // x ∈ ipsX h}

/-- The sesquilinear form on `Vec h →₀ ℂ`:
`⟨∑ aᵢ xᵢ, ∑ bⱼ yⱼ⟩ = ∑ conj aᵢ * bⱼ * decIp h xᵢ yⱼ`. -/
noncomputable def preInner (h : ZFSet.{0}) (f g : Vec h →₀ ℂ) : ℂ :=
  f.sum fun x a ↦ g.sum fun y b ↦ starRingEnd ℂ a * b * decIp h x.1 y.1

section PreInner

theorem preInner_conj_symm {N h : ZFSet.{0}} (hh : IsIPS N h) (f g : Vec h →₀ ℂ) :
    starRingEnd ℂ (preInner h g f) = preInner h f g := by
  simp only [preInner, Finsupp.sum, map_sum, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hh.ip_conj_symm y.1 y.2 x.1 x.2]
  ring

theorem preInner_add_left {h : ZFSet.{0}} (f₁ f₂ g : Vec h →₀ ℂ) :
    preInner h (f₁ + f₂) g = preInner h f₁ g + preInner h f₂ g := by
  simp only [preInner]
  refine Finsupp.sum_add_index' (fun x ↦ ?_) (fun x a₁ a₂ ↦ ?_)
  · simp [Finsupp.sum]
  · simp only [Finsupp.sum, map_add, add_mul, Finset.sum_add_distrib]

theorem preInner_smul_left {h : ZFSet.{0}} (f g : Vec h →₀ ℂ) (r : ℂ) :
    preInner h (r • f) g = starRingEnd ℂ r * preInner h f g := by
  simp only [preInner]
  rw [Finsupp.sum_smul_index' (fun x ↦ by simp [Finsupp.sum])]
  simp only [Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [smul_eq_mul, map_mul]
  ring

theorem preInner_single {h : ZFSet.{0}} (x y : Vec h) (a b : ℂ) :
    preInner h (Finsupp.single x a) (Finsupp.single y b) =
      starRingEnd ℂ a * b * decIp h x.1 y.1 := by
  simp only [preInner]
  rw [Finsupp.sum_single_index (by simp [Finsupp.sum]),
    Finsupp.sum_single_index (by simp)]

/-- Auxiliary induction: a finite `ℚ(i)`-linear combination of elements of `S ⊆ X` realizes an
element `v ∈ X` whose inner product with every `z ∈ X` is the corresponding linear combination. -/
private theorem exists_vec_gaussRat_sum {N h : ZFSet.{0}} (hh : IsIPS N h)
    (S : Finset (Vec h)) (p q : Vec h → ℚ) :
    ∃ v ∈ ipsX h, ∀ z ∈ ipsX h,
      decIp h z v = ∑ y ∈ S, ((p y : ℂ) + (q y : ℂ) * Complex.I) * decIp h z y.1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨vzero h, hh.vzero_mem, fun z hz ↦ ?_⟩
    simp [hh.ip_zero_right hz]
  | @insert y₀ S hy₀ ih =>
    obtain ⟨v, hv, hsum⟩ := ih
    let c₀ := cpxRatCut (p y₀) (q y₀)
    have hc₀ : c₀ ∈ CN N := hh.has_gaussRat.mem_CN (p y₀) (q y₀)
    refine ⟨vadd h (vsmul h c₀ y₀.1) v, hh.vadd_mem (hh.vsmul_mem hc₀ y₀.2) hv, fun z hz ↦ ?_⟩
    rw [hh.ip_add_right z hz _ (hh.vsmul_mem hc₀ y₀.2) v hv,
      hh.ip_smul_right c₀ hc₀ z hz y₀.1 y₀.2, decC_cpxRatCut, hsum z hz,
      Finset.sum_insert hy₀]

/-- Positive semidefiniteness on finite `ℚ(i)`-combinations. -/
private theorem gaussRat_quadForm_nonneg {N h : ZFSet.{0}} (hh : IsIPS N h)
    (S : Finset (Vec h)) (p q : Vec h → ℚ) :
    0 ≤ (∑ x ∈ S, ∑ y ∈ S,
      starRingEnd ℂ ((p x : ℂ) + (q x : ℂ) * Complex.I) *
        ((p y : ℂ) + (q y : ℂ) * Complex.I) * decIp h x.1 y.1).re := by
  obtain ⟨v, hv, hsum⟩ := exists_vec_gaussRat_sum hh S p q
  have hvv : decIp h v v =
      ∑ x ∈ S, ∑ y ∈ S,
        starRingEnd ℂ ((p x : ℂ) + (q x : ℂ) * Complex.I) *
          ((p y : ℂ) + (q y : ℂ) * Complex.I) * decIp h x.1 y.1 := by
    calc decIp h v v
        = ∑ y ∈ S, ((p y : ℂ) + (q y : ℂ) * Complex.I) * decIp h v y.1 := hsum v hv
      _ = ∑ y ∈ S, ((p y : ℂ) + (q y : ℂ) * Complex.I) *
            starRingEnd ℂ (decIp h y.1 v) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [hh.ip_conj_symm y.1 y.2 v hv]
      _ = ∑ y ∈ S, ((p y : ℂ) + (q y : ℂ) * Complex.I) *
            starRingEnd ℂ (∑ x ∈ S, ((p x : ℂ) + (q x : ℂ) * Complex.I) * decIp h y.1 x.1) := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [hsum y.1 y.2]
      _ = ∑ y ∈ S, ∑ x ∈ S,
            starRingEnd ℂ ((p x : ℂ) + (q x : ℂ) * Complex.I) *
              ((p y : ℂ) + (q y : ℂ) * Complex.I) * decIp h x.1 y.1 := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [map_mul, hh.ip_conj_symm y.1 y.2 x.1 x.2]
          ring
      _ = ∑ x ∈ S, ∑ y ∈ S,
            starRingEnd ℂ ((p x : ℂ) + (q x : ℂ) * Complex.I) *
              ((p y : ℂ) + (q y : ℂ) * Complex.I) * decIp h x.1 y.1 := Finset.sum_comm
  rw [← hvv]
  exact hh.ip_self_nonneg v hv

/-- **Positive semidefiniteness** of `preInner h` on all of `Vec h →₀ ℂ`, proved by density of
`ℚ(i)` in `ℂ` and continuity of the quadratic form. -/
theorem preInner_self_nonneg {N h : ZFSet.{0}} (hh : IsIPS N h) (f : Vec h →₀ ℂ) :
    0 ≤ (preInner h f f).re := by
  classical
  set S := f.support
  let Φ : (S → ℂ) → ℝ := fun c ↦
    (∑ x : S, ∑ y : S, starRingEnd ℂ (c x) * c y * decIp h x.1.1 y.1.1).re
  have hcont : Continuous Φ := by
    dsimp only [Φ]
    fun_prop
  -- Approximate `f` on `S` by a sequence of Gaussian-rational tuples.
  have happrox : ∀ (n : ℕ) (x : S),
      ∃ p q : ℚ, ‖f x.1 - ((p : ℂ) + (q : ℂ) * Complex.I)‖ < 1 / ((n : ℝ) + 1) :=
    fun n x ↦ exists_gaussRat_approx (f x.1) (by positivity)
  let pSeq : ℕ → S → ℚ := fun n x ↦ (happrox n x).choose
  let qSeq : ℕ → S → ℚ := fun n x ↦ (happrox n x).choose_spec.choose
  let cSeq : ℕ → S → ℂ := fun n x ↦ (pSeq n x : ℂ) + (qSeq n x : ℂ) * Complex.I
  have hnonneg : ∀ n, 0 ≤ Φ (cSeq n) := by
    intro n
    let p : Vec h → ℚ := fun x ↦ if hx : x ∈ S then pSeq n ⟨x, hx⟩ else 0
    let q : Vec h → ℚ := fun x ↦ if hx : x ∈ S then qSeq n ⟨x, hx⟩ else 0
    have hq := gaussRat_quadForm_nonneg hh S p q
    have heq :
        (∑ x : S, ∑ y : S, starRingEnd ℂ (cSeq n x) * cSeq n y * decIp h x.1.1 y.1.1) =
        ∑ x ∈ S, ∑ y ∈ S,
          starRingEnd ℂ ((p x : ℂ) + (q x : ℂ) * Complex.I) *
            ((p y : ℂ) + (q y : ℂ) * Complex.I) * decIp h x.1 y.1 := by
      rw [← Finset.sum_attach S]
      simp only [Finset.univ_eq_attach]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [cSeq, p, q, dite_eq_left x.2, dite_eq_left y.2]
    simpa only [Φ, heq] using hq
  have htend : Tendsto cSeq atTop (𝓝 fun x : S ↦ f x.1) := by
    rw [tendsto_pi_nhds]
    intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
    refine ⟨N₀, fun n hn ↦ ?_⟩
    rw [dist_comm, dist_eq_norm]
    have h1 := (happrox n x).choose_spec.choose_spec
    have h2 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((N₀ : ℝ) + 1) := by
      gcongr
    exact lt_of_lt_of_le h1 (h2.trans (le_of_lt hN₀))
  have hlim : 0 ≤ Φ (fun x : S ↦ f x.1) :=
    ge_of_tendsto' (hcont.tendsto _ |>.comp htend) hnonneg
  have hEq : preInner h f f =
      ∑ x : S, ∑ y : S, starRingEnd ℂ (f x.1) * f y.1 * decIp h x.1.1 y.1.1 := by
    simp only [preInner, Finsupp.sum]
    rw [← Finset.sum_attach S]
    simp only [Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_attach S]
  rw [hEq]
  exact hlim

end PreInner

/-! ### The pre-Hilbert space wrapper and its completion -/

/-- Wrapper around `Vec h →₀ ℂ` carrying the `IsIPS N h` pre-inner product structure without
polluting global typeclass instances on `Finsupp`. -/
@[ext]
structure PreHilb (N h : ZFSet.{0}) (hh : IsIPS N h) where
  /-- The underlying finitely supported `ℂ`-combination of elements of `ipsX h`. -/
  toFinsupp : Vec h →₀ ℂ

namespace PreHilb

noncomputable section

variable {N h : ZFSet.{0}} {hh : IsIPS N h}

section Instances

/-- Underlying `AddCommGroup` on `PreHilb`, kept local so that `seminormedAddCommGroup`
is the unique exported `AddCommGroup` instance (avoiding instance diamonds on `Completion`). -/
@[instance_reducible]
private def addCommGroup : AddCommGroup (PreHilb N h hh) where
  zero := ⟨0⟩
  add f g := ⟨f.toFinsupp + g.toFinsupp⟩
  neg f := ⟨-f.toFinsupp⟩
  sub f g := ⟨f.toFinsupp - g.toFinsupp⟩
  nsmul n f := ⟨n • f.toFinsupp⟩
  zsmul n f := ⟨n • f.toFinsupp⟩
  add_assoc a b c := by ext; exact _root_.add_assoc _ _ _
  zero_add a := by ext; exact _root_.zero_add _
  add_zero a := by ext; exact _root_.add_zero _
  nsmul_zero a := by ext; exact zero_nsmul _
  nsmul_succ n a := by ext; exact succ_nsmul _ _
  zsmul_zero' a := by ext; exact zero_zsmul _
  zsmul_succ' n a := by
    ext x
    change ((Int.ofNat n.succ : ℤ) • a.toFinsupp) x =
      ((Int.ofNat n : ℤ) • a.toFinsupp) x + a.toFinsupp x
    simp
    ring
  zsmul_neg' n a := by
    ext x
    change ((Int.negSucc n : ℤ) • a.toFinsupp) x =
      -(((Int.ofNat n.succ : ℤ) • a.toFinsupp) x)
    simp [Int.negSucc_eq]
    ring
  neg_add_cancel a := by ext; exact _root_.neg_add_cancel _
  add_comm a b := by ext; exact _root_.add_comm _ _
  sub_eq_add_neg a b := by ext; exact _root_.sub_eq_add_neg _ _

attribute [local instance] addCommGroup

@[instance_reducible]
private def moduleC : Module ℂ (PreHilb N h hh) where
  smul c f := ⟨c • f.toFinsupp⟩
  one_smul a := by ext; exact _root_.one_smul _ _
  mul_smul r s a := by
    ext x
    exact mul_assoc r s (a.toFinsupp x)
  smul_zero r := by ext; exact _root_.smul_zero _
  smul_add r a b := by ext; exact _root_.smul_add _ _ _
  add_smul r s a := by ext; exact _root_.add_smul _ _ _
  zero_smul a := by ext; exact _root_.zero_smul _ _

attribute [local instance] moduleC

/-- The `PreInnerProductSpace.Core ℂ` structure on `PreHilb N h hh`. -/
@[instance_reducible]
private def preCore : PreInnerProductSpace.Core ℂ (PreHilb N h hh) where
  inner f g := preInner h f.toFinsupp g.toFinsupp
  conj_inner_symm f g := preInner_conj_symm hh f.toFinsupp g.toFinsupp
  re_inner_nonneg f := preInner_self_nonneg hh f.toFinsupp
  add_left f₁ f₂ g := preInner_add_left f₁.toFinsupp f₂.toFinsupp g.toFinsupp
  smul_left f g r := preInner_smul_left f.toFinsupp g.toFinsupp r

attribute [local instance] preCore

instance seminormedAddCommGroup : SeminormedAddCommGroup (PreHilb N h hh) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)

instance innerProductSpace : InnerProductSpace ℂ (PreHilb N h hh) :=
  InnerProductSpace.ofCore preCore

end Instances

@[simp] theorem toFinsupp_zero : (0 : PreHilb N h hh).toFinsupp = 0 := rfl
@[simp] theorem toFinsupp_add (f g : PreHilb N h hh) :
    (f + g).toFinsupp = f.toFinsupp + g.toFinsupp := rfl
@[simp] theorem toFinsupp_smul (c : ℂ) (f : PreHilb N h hh) :
    (c • f).toFinsupp = c • f.toFinsupp := rfl

/-- Basis element `δ_x` in `PreHilb N h hh` corresponding to `x : Vec h`. -/
def ofVec (x : Vec h) : PreHilb N h hh :=
  ⟨Finsupp.single x 1⟩

@[simp] theorem inner_ofVec (x y : Vec h) :
    @inner ℂ _ _ (ofVec (hh := hh) x) (ofVec (hh := hh) y) = decIp h x.1 y.1 := by
  change preInner h (Finsupp.single x 1) (Finsupp.single y 1) = decIp h x.1 y.1
  rw [preInner_single]
  simp

theorem eq_sum_ofVec (f : PreHilb N h hh) :
    f = ∑ x ∈ f.toFinsupp.support, f.toFinsupp x • ofVec x := by
  ext y
  have hsum : ∀ (S : Finset (Vec h)) (c : Vec h → ℂ),
      (∑ x ∈ S, c x • ofVec (hh := hh) x).toFinsupp =
      ∑ x ∈ S, Finsupp.single x (c x) := by
    intro S c
    classical
    induction S using Finset.induction_on with
    | empty => simp [toFinsupp_zero]
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, toFinsupp_add, ih, toFinsupp_smul]
      simp [ofVec]
  rw [hsum]
  change f.toFinsupp y = (f.toFinsupp.sum Finsupp.single) y
  rw [Finsupp.sum_single]

end

end PreHilb

/-! ### The Hilbert-space completion `H` and canonical embedding `j` -/

/-- **The Lean Hilbert-space completion `H` of an internal inner product space `h` in `N`.**
Constructed as `UniformSpace.Completion (PreHilb N h hh)`, which automatically quotients by
inseparable (null) vectors and completes, carrying Mathlib's `NormedAddCommGroup`,
`InnerProductSpace ℂ`, and `CompleteSpace` instances. -/
abbrev HilbCompletion (N h : ZFSet.{0}) (hh : IsIPS N h) :=
  UniformSpace.Completion (PreHilb N h hh)

/-- Canonical embedding `j : Vec h → HilbCompletion N h hh` of `N`'s vectors into `H`. -/
noncomputable def embed {N h : ZFSet.{0}} (hh : IsIPS N h) (x : Vec h) :
    HilbCompletion N h hh :=
  (PreHilb.ofVec (hh := hh) x : HilbCompletion N h hh)

section CompletionProps

variable {N h : ZFSet.{0}} (hh : IsIPS N h)

@[simp] theorem inner_embed (x y : Vec h) :
    @inner ℂ _ _ (embed hh x) (embed hh y) = decIp h x.1 y.1 := by
  rw [embed, embed, UniformSpace.Completion.inner_coe, PreHilb.inner_ofVec]

/-- Zero preservation: `j(0_h) = 0`. -/
theorem embed_vzero : embed hh ⟨vzero h, hh.vzero_mem⟩ = 0 := by
  rw [← norm_eq_zero]
  have hsq : ‖embed hh ⟨vzero h, hh.vzero_mem⟩‖ ^ 2 = 0 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_embed,
      hh.ip_zero_right hh.vzero_mem, map_zero]
  exact sq_eq_zero_iff.1 hsq

/-- Additivity: `j(add(x, y)) = j(x) + j(y)`. -/
theorem embed_vadd (x y : Vec h) :
    embed hh ⟨vadd h x.1 y.1, hh.vadd_mem x.2 y.2⟩ = embed hh x + embed hh y := by
  rw [← sub_eq_zero, ← norm_eq_zero]
  have hxy : vadd h x.1 y.1 ∈ ipsX h := hh.vadd_mem x.2 y.2
  have hinner :
      @inner ℂ _ _ (embed hh ⟨vadd h x.1 y.1, hxy⟩ - (embed hh x + embed hh y))
        (embed hh ⟨vadd h x.1 y.1, hxy⟩ - (embed hh x + embed hh y)) = 0 := by
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_embed]
    rw [hh.ip_add_left x.2 y.2 hxy, hh.ip_add_left x.2 y.2 x.2, hh.ip_add_left x.2 y.2 y.2,
      hh.ip_add_right x.1 x.2 x.1 x.2 y.1 y.2, hh.ip_add_right y.1 y.2 x.1 x.2 y.1 y.2]
    ring
  have hsq : ‖embed hh ⟨vadd h x.1 y.1, hxy⟩ - (embed hh x + embed hh y)‖ ^ 2 = 0 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), hinner, map_zero]
  exact sq_eq_zero_iff.1 hsq

/-- `ℂ^N`-linearity: `j(smul(c, x)) = decC c • j(x)` for every `c ∈ CN N`. -/
theorem embed_vsmul {c : ZFSet.{0}} (hc : c ∈ CN N) (x : Vec h) :
    embed hh ⟨vsmul h c x.1, hh.vsmul_mem hc x.2⟩ = decC c • embed hh x := by
  rw [← sub_eq_zero, ← norm_eq_zero]
  have hcx : vsmul h c x.1 ∈ ipsX h := hh.vsmul_mem hc x.2
  have hinner :
      @inner ℂ _ _ (embed hh ⟨vsmul h c x.1, hcx⟩ - decC c • embed hh x)
        (embed hh ⟨vsmul h c x.1, hcx⟩ - decC c • embed hh x) = 0 := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, inner_embed]
    rw [hh.ip_smul_left hc x.2 hcx, hh.ip_smul_left hc x.2 x.2,
      hh.ip_smul_right c hc x.1 x.2 x.1 x.2]
    ring
  have hsq : ‖embed hh ⟨vsmul h c x.1, hcx⟩ - decC c • embed hh x‖ ^ 2 = 0 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), hinner, map_zero]
  exact sq_eq_zero_iff.1 hsq

/-- Subtraction preservation: `j(x - y) = j(x) - j(y)`. -/
theorem embed_vsub (x y : Vec h) :
    embed hh ⟨vsub h x.1 y.1, hh.vsub_mem x.2 y.2⟩ = embed hh x - embed hh y := by
  have hm1 := hh.has_gaussRat.mem_CN (-1) 0
  calc embed hh ⟨vsub h x.1 y.1, hh.vsub_mem x.2 y.2⟩
      = embed hh x + embed hh ⟨vsmul h (cpxRatCut (-1) 0) y.1, hh.vsmul_mem hm1 y.2⟩ :=
        embed_vadd hh x ⟨vsmul h (cpxRatCut (-1) 0) y.1, hh.vsmul_mem hm1 y.2⟩
    _ = embed hh x + decC (cpxRatCut (-1) 0) • embed hh y := by rw [embed_vsmul hh hm1 y]
    _ = embed hh x - embed hh y := by simp [sub_eq_add_neg]

/-- **Isometry:** `‖j x - j y‖² = distSq h x y` (decoded `Re ⟨x - y, x - y⟩`). -/
theorem norm_sub_embed_sq (x y : Vec h) :
    ‖embed hh x - embed hh y‖ ^ 2 = distSq h x.1 y.1 := by
  rw [← embed_vsub hh x y, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_embed]
  rfl

/-- Squared norm of an embedded vector: `‖j x‖² = Re ⟨x, x⟩` (audit O13, B3). -/
theorem norm_embed_sq (x : Vec h) : ‖embed hh x‖ ^ 2 = (decIp h x.1 x.1).re := by
  rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), inner_embed]
  rfl

/-- Embedding commutes with finite `N`-linear combinations `linCombN` (audit O13, B3). -/
theorem embed_linCombN (l : List (ZFSet.{0} × ZFSet.{0}))
    (hl : ∀ p ∈ l, p.1 ∈ CN N ∧ p.2 ∈ ipsX h) :
    embed hh ⟨linCombN h l, linCombN_mem hh l hl⟩ =
      (l.attach.map fun ⟨p, hp⟩ ↦ decC p.1 • embed hh ⟨p.2, (hl p hp).2⟩).sum := by
  induction l with
  | nil => simpa [linCombN] using embed_vzero hh
  | cons p rest ih =>
    have hp := hl p List.mem_cons_self
    have hrest := fun q hq ↦ hl q (List.mem_cons_of_mem p hq)
    simp only [linCombN, List.attach_cons, List.map_cons, List.sum_cons, List.map_map]
    rw [embed_vadd hh ⟨vsmul h p.1 p.2, hh.vsmul_mem hp.1 hp.2⟩
      ⟨linCombN h rest, linCombN_mem hh rest hrest⟩,
      embed_vsmul hh hp.1 ⟨p.2, hp.2⟩, ih hrest]
    rfl

/-- **Injectivity** of `embed hh`. -/
theorem embed_injective : Function.Injective (embed hh) := by
  intro x y heq
  have h0 : distSq h x.1 y.1 = 0 := by
    rw [← norm_sub_embed_sq hh x y, heq, sub_self, norm_zero, sq, mul_zero]
  exact Subtype.ext ((hh.distSq_eq_zero_iff x.2 y.2).1 h0)

/-! ### `DefData` closure properties and Axiom A1 (`closure (Set.range embed) = Set.univ`) -/

theorem zero_mem_range_embed : (0 : HilbCompletion N h hh) ∈ Set.range (embed hh) :=
  ⟨⟨vzero h, hh.vzero_mem⟩, embed_vzero hh⟩

theorem add_mem_range_embed {u v : HilbCompletion N h hh}
    (hu : u ∈ Set.range (embed hh)) (hv : v ∈ Set.range (embed hh)) :
    u + v ∈ Set.range (embed hh) := by
  obtain ⟨x, rfl⟩ := hu
  obtain ⟨y, rfl⟩ := hv
  exact ⟨⟨vadd h x.1 y.1, hh.vadd_mem x.2 y.2⟩, embed_vadd hh x y⟩

theorem smul_gaussRat_mem_range_embed (p q : ℚ) {u : HilbCompletion N h hh}
    (hu : u ∈ Set.range (embed hh)) :
    ((p : ℂ) + (q : ℂ) * Complex.I) • u ∈ Set.range (embed hh) := by
  obtain ⟨x, rfl⟩ := hu
  have hc := hh.has_gaussRat.mem_CN p q
  refine ⟨⟨vsmul h (cpxRatCut p q) x.1, hh.vsmul_mem hc x.2⟩, ?_⟩
  rw [embed_vsmul hh hc x, decC_cpxRatCut]

private theorem sum_mem_range_embed {ι : Type*} (S : Finset ι) (g : ι → HilbCompletion N h hh)
    (hg : ∀ i ∈ S, g i ∈ Set.range (embed hh)) :
    ∑ i ∈ S, g i ∈ Set.range (embed hh) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa using zero_mem_range_embed hh
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_range_embed hh (hg a (Finset.mem_insert_self a S))
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private theorem coe_sum_ofVec (T : Finset (Vec h)) (c : Vec h → ℂ) :
    ((∑ x ∈ T, c x • PreHilb.ofVec (hh := hh) x : PreHilb N h hh) : HilbCompletion N h hh) =
      ∑ x ∈ T, c x • embed hh x := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [UniformSpace.Completion.coe_zero]
  | @insert a T ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, UniformSpace.Completion.coe_add,
      UniformSpace.Completion.coe_smul, ih, embed]

/-- **Axiom A1:** `Set.range (embed hh)` (i.e. `inN`) is dense in `HilbCompletion N h hh`. -/
theorem closure_range_embed_eq_univ :
    closure (Set.range (embed hh)) = Set.univ := by
  have hcoe_sub :
      Set.range ((↑) : PreHilb N h hh → HilbCompletion N h hh) ⊆
        closure (Set.range (embed hh)) := by
    rintro _ ⟨f, rfl⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    set S := f.toFinsupp.support
    have hcoe_f : (f : HilbCompletion N h hh) = ∑ x ∈ S, f.toFinsupp x • embed hh x := by
      conv_lhs => rw [PreHilb.eq_sum_ofVec f]
      exact coe_sum_ofVec hh S f.toFinsupp
    -- Choose Gaussian-rational approximations for each coefficient on `S`.
    have hδ : 0 < ε / ((S.card : ℝ) + 1) := by positivity
    have hcoeff : ∀ x : Vec h, ∃ a b : ℚ,
        ‖f.toFinsupp x - ((a : ℂ) + (b : ℂ) * Complex.I)‖ * ‖embed hh x‖ <
          ε / ((S.card : ℝ) + 1) := by
      intro x
      have hden : (0 : ℝ) < ‖embed hh x‖ + 1 := by positivity
      obtain ⟨a, b, hab⟩ := exists_gaussRat_approx (f.toFinsupp x) (div_pos hδ hden)
      refine ⟨a, b, ?_⟩
      calc ‖f.toFinsupp x - ((a : ℂ) + (b : ℂ) * Complex.I)‖ * ‖embed hh x‖
          ≤ ‖f.toFinsupp x - ((a : ℂ) + (b : ℂ) * Complex.I)‖ * (‖embed hh x‖ + 1) := by
            gcongr; linarith
        _ < (ε / ((S.card : ℝ) + 1) / (‖embed hh x‖ + 1)) * (‖embed hh x‖ + 1) :=
            mul_lt_mul_of_pos_right hab hden
        _ = ε / ((S.card : ℝ) + 1) := div_mul_cancel₀ _ (ne_of_gt hden)
    let aF : Vec h → ℚ := fun x ↦ (hcoeff x).choose
    let bF : Vec h → ℚ := fun x ↦ (hcoeff x).choose_spec.choose
    let w : HilbCompletion N h hh :=
      ∑ x ∈ S, ((aF x : ℂ) + (bF x : ℂ) * Complex.I) • embed hh x
    refine ⟨w, sum_mem_range_embed hh S _ fun x _ ↦
      smul_gaussRat_mem_range_embed hh (aF x) (bF x) ⟨x, rfl⟩, ?_⟩
    rw [dist_eq_norm, hcoe_f]
    have hdiff :
        (∑ x ∈ S, f.toFinsupp x • embed hh x) - w =
        ∑ x ∈ S, (f.toFinsupp x - ((aF x : ℂ) + (bF x : ℂ) * Complex.I)) • embed hh x := by
      simp only [w, ← Finset.sum_sub_distrib, ← sub_smul]
    rw [hdiff]
    calc ‖∑ x ∈ S, (f.toFinsupp x - ((aF x : ℂ) + (bF x : ℂ) * Complex.I)) • embed hh x‖
        ≤ ∑ x ∈ S, ‖(f.toFinsupp x - ((aF x : ℂ) + (bF x : ℂ) * Complex.I)) • embed hh x‖ :=
          norm_sum_le _ _
      _ = ∑ x ∈ S, ‖f.toFinsupp x - ((aF x : ℂ) + (bF x : ℂ) * Complex.I)‖ * ‖embed hh x‖ := by
          refine Finset.sum_congr rfl fun x _ ↦ norm_smul _ _
      _ ≤ ∑ _x ∈ S, ε / ((S.card : ℝ) + 1) :=
          Finset.sum_le_sum fun x _ ↦ le_of_lt (hcoeff x).choose_spec.choose_spec
      _ = (S.card : ℝ) * (ε / ((S.card : ℝ) + 1)) := by simp
      _ < ((S.card : ℝ) + 1) * (ε / ((S.card : ℝ) + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) hδ
      _ = ε := mul_div_cancel₀ _ (by positivity)
  have huniv :
      closure (Set.range ((↑) : PreHilb N h hh → HilbCompletion N h hh)) = Set.univ :=
    UniformSpace.Completion.denseRange_coe.closure_eq
  exact Set.eq_univ_of_univ_subset (huniv ▸ closure_minimal hcoe_sub isClosed_closure)

include hh in
/-- Equivalence of `ℚ(i)`-span density and `ℂ^N`-span density for an orthonormal subset `B ⊆ X`
(audit O13, B2). -/
theorem dense_span_gaussRat_iff_CN {B : ZFSet.{0}} (hsub : B ⊆ ipsX h)
    (horth : ∀ b ∈ B, ∀ b' ∈ B, open Classical in decIp h b b' = if b = b' then 1 else 0) :
    (∀ x ∈ ipsX h, ∀ ε : ℚ, 0 < ε → ∃ l : List (ZFSet.{0} × ZFSet.{0}),
      (∀ p ∈ l, p.1 ∈ CN N ∧ (∃ a b : ℚ, decC p.1 = (a : ℂ) + (b : ℂ) * Complex.I) ∧
        p.2 ∈ B) ∧ distSq h x (linCombN h l) < (ε : ℝ) ^ 2) ↔
    (∀ x ∈ ipsX h, ∀ ε : ℚ, 0 < ε → ∃ l : List (ZFSet.{0} × ZFSet.{0}),
      (∀ p ∈ l, p.1 ∈ CN N ∧ p.2 ∈ B) ∧ distSq h x (linCombN h l) < (ε : ℝ) ^ 2) := by
  constructor
  · intro hQ x hx ε hε
    obtain ⟨l, hl, hdist⟩ := hQ x hx ε hε
    exact ⟨l, fun p hp ↦ ⟨(hl p hp).1, (hl p hp).2.2⟩, hdist⟩
  · intro hC x hx ε hε
    have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    obtain ⟨l, hl, hdist⟩ := hC x hx (ε / 2) (by positivity)
    set δ : ℝ := (ε : ℝ) / (2 * ((l.length : ℝ) + 1))
    have hδ : 0 < δ := by positivity
    -- Every basis vector in `B` has norm `1`.
    have hnormB : ∀ b (hb : b ∈ B), ‖embed hh ⟨b, hsub hb⟩‖ = 1 := by
      intro b hb
      have hsq : ‖embed hh ⟨b, hsub hb⟩‖ ^ 2 = 1 := by
        rw [norm_embed_sq hh ⟨b, hsub hb⟩]
        have := horth b hb b hb
        simp only [↓reduceIte] at this
        simp [this]
      nlinarith [norm_nonneg (embed hh ⟨b, hsub hb⟩)]
    -- Perturb each coefficient in a list `m` to a Gaussian rational within `δ`.
    have hpert : ∀ (m : List (ZFSet.{0} × ZFSet.{0}))
        (hm : ∀ p ∈ m, p.1 ∈ CN N ∧ p.2 ∈ B),
        ∃ m' : List (ZFSet.{0} × ZFSet.{0}),
          ∃ hm' : (∀ p ∈ m', p.1 ∈ CN N ∧
            (∃ a b : ℚ, decC p.1 = (a : ℂ) + (b : ℂ) * Complex.I) ∧ p.2 ∈ B),
          ‖embed hh ⟨linCombN h m, linCombN_mem hh m fun p hp ↦ ⟨(hm p hp).1, hsub (hm p hp).2⟩⟩ -
            embed hh ⟨linCombN h m', linCombN_mem hh m' fun p hp ↦
              ⟨(hm' p hp).1, hsub (hm' p hp).2.2⟩⟩‖ ≤ (m.length : ℝ) * δ := by
      intro m
      induction m with
      | nil =>
        intro _
        refine ⟨[], (fun _ hp ↦ nomatch hp), ?_⟩
        simp [linCombN]
      | cons p rest ih =>
        intro hm
        have hp := hm p List.mem_cons_self
        have hrest : ∀ q ∈ rest, q.1 ∈ CN N ∧ q.2 ∈ B :=
          fun q hq ↦ hm q (List.mem_cons_of_mem p hq)
        obtain ⟨m', hm', hle⟩ := ih hrest
        obtain ⟨a, b, hab⟩ := exists_gaussRat_approx (decC p.1) hδ
        let c' := cpxRatCut a b
        have hc' : c' ∈ CN N := hh.has_gaussRat.mem_CN a b
        have hm'_cons : ∀ q ∈ (c', p.2) :: m', q.1 ∈ CN N ∧
            (∃ a' b' : ℚ, decC q.1 = (a' : ℂ) + (b' : ℂ) * Complex.I) ∧ q.2 ∈ B := by
          intro q hq
          rcases List.mem_cons.1 hq with rfl | hq'
          · exact ⟨hc', ⟨a, b, decC_cpxRatCut a b⟩, hp.2⟩
          · exact hm' q hq'
        refine ⟨(c', p.2) :: m', hm'_cons, ?_⟩
        have hrestX : ∀ q ∈ rest, q.1 ∈ CN N ∧ q.2 ∈ ipsX h :=
          fun q hq ↦ ⟨(hrest q hq).1, hsub (hrest q hq).2⟩
        have hm'X : ∀ q ∈ m', q.1 ∈ CN N ∧ q.2 ∈ ipsX h :=
          fun q hq ↦ ⟨(hm' q hq).1, hsub (hm' q hq).2.2⟩
        simp only [linCombN, List.length_cons, Nat.cast_add, Nat.cast_one]
        rw [embed_vadd hh ⟨vsmul h p.1 p.2, hh.vsmul_mem hp.1 (hsub hp.2)⟩
            ⟨linCombN h rest, linCombN_mem hh rest hrestX⟩,
          embed_vadd hh ⟨vsmul h c' p.2, hh.vsmul_mem hc' (hsub hp.2)⟩
            ⟨linCombN h m', linCombN_mem hh m' hm'X⟩,
          embed_vsmul hh hp.1 ⟨p.2, hsub hp.2⟩,
          embed_vsmul hh hc' ⟨p.2, hsub hp.2⟩]
        have hrearr :
            (decC p.1 • embed hh ⟨p.2, hsub hp.2⟩ +
              embed hh ⟨linCombN h rest, linCombN_mem hh rest hrestX⟩) -
            (decC c' • embed hh ⟨p.2, hsub hp.2⟩ +
              embed hh ⟨linCombN h m', linCombN_mem hh m' hm'X⟩) =
            (decC p.1 - decC c') • embed hh ⟨p.2, hsub hp.2⟩ +
            (embed hh ⟨linCombN h rest, linCombN_mem hh rest hrestX⟩ -
              embed hh ⟨linCombN h m', linCombN_mem hh m' hm'X⟩) := by
          rw [sub_smul]
          abel
        rw [hrearr]
        calc ‖(decC p.1 - decC c') • embed hh ⟨p.2, hsub hp.2⟩ +
              (embed hh ⟨linCombN h rest, linCombN_mem hh rest hrestX⟩ -
                embed hh ⟨linCombN h m', linCombN_mem hh m' hm'X⟩)‖
            ≤ ‖(decC p.1 - decC c') • embed hh ⟨p.2, hsub hp.2⟩‖ +
              ‖embed hh ⟨linCombN h rest, linCombN_mem hh rest hrestX⟩ -
                embed hh ⟨linCombN h m', linCombN_mem hh m' hm'X⟩‖ := norm_add_le _ _
          _ = ‖decC p.1 - decC c'‖ * ‖embed hh ⟨p.2, hsub hp.2⟩‖ +
              ‖embed hh ⟨linCombN h rest, linCombN_mem hh rest hrestX⟩ -
                embed hh ⟨linCombN h m', linCombN_mem hh m' hm'X⟩‖ := by rw [norm_smul]
          _ = ‖decC p.1 - ((a : ℂ) + (b : ℂ) * Complex.I)‖ +
              ‖embed hh ⟨linCombN h rest, linCombN_mem hh rest hrestX⟩ -
                embed hh ⟨linCombN h m', linCombN_mem hh m' hm'X⟩‖ := by
              rw [hnormB p.2 hp.2, mul_one, decC_cpxRatCut]
          _ ≤ δ + (rest.length : ℝ) * δ := add_le_add (le_of_lt hab) hle
          _ = ((rest.length : ℝ) + 1) * δ := by ring
    obtain ⟨l', hl', hpert_le⟩ := hpert l hl
    refine ⟨l', hl', ?_⟩
    have hlX : ∀ p ∈ l, p.1 ∈ CN N ∧ p.2 ∈ ipsX h :=
      fun p hp ↦ ⟨(hl p hp).1, hsub (hl p hp).2⟩
    have hl'X : ∀ p ∈ l', p.1 ∈ CN N ∧ p.2 ∈ ipsX h :=
      fun p hp ↦ ⟨(hl' p hp).1, hsub (hl' p hp).2.2⟩
    have hnorm1 : ‖embed hh ⟨x, hx⟩ - embed hh ⟨linCombN h l, linCombN_mem hh l hlX⟩‖ <
        (ε : ℝ) / 2 := by
      have hsq : ‖embed hh ⟨x, hx⟩ - embed hh ⟨linCombN h l, linCombN_mem hh l hlX⟩‖ ^ 2 <
          ((ε : ℝ) / 2) ^ 2 := by
        rw [norm_sub_embed_sq hh]
        simpa [Rat.cast_div, Rat.cast_ofNat] using hdist
      nlinarith [norm_nonneg (embed hh ⟨x, hx⟩ - embed hh ⟨linCombN h l, linCombN_mem hh l hlX⟩)]
    have hnorm2 : ‖embed hh ⟨linCombN h l, linCombN_mem hh l hlX⟩ -
        embed hh ⟨linCombN h l', linCombN_mem hh l' hl'X⟩‖ < (ε : ℝ) / 2 := by
      have hlt : (l.length : ℝ) * δ < (ε : ℝ) / 2 := by
        have hpos : (0 : ℝ) < (l.length : ℝ) + 1 := by positivity
        dsimp only [δ]
        calc (l.length : ℝ) * ((ε : ℝ) / (2 * ((l.length : ℝ) + 1)))
            < ((l.length : ℝ) + 1) * ((ε : ℝ) / (2 * ((l.length : ℝ) + 1))) := by gcongr; linarith
          _ = (ε : ℝ) / 2 := by field_simp
      exact lt_of_le_of_lt hpert_le hlt
    have htot : ‖embed hh ⟨x, hx⟩ - embed hh ⟨linCombN h l', linCombN_mem hh l' hl'X⟩‖ <
        (ε : ℝ) := by
      calc ‖embed hh ⟨x, hx⟩ - embed hh ⟨linCombN h l', linCombN_mem hh l' hl'X⟩‖
          = ‖(embed hh ⟨x, hx⟩ - embed hh ⟨linCombN h l, linCombN_mem hh l hlX⟩) +
              (embed hh ⟨linCombN h l, linCombN_mem hh l hlX⟩ -
                embed hh ⟨linCombN h l', linCombN_mem hh l' hl'X⟩)‖ := by abel_nf
        _ ≤ ‖embed hh ⟨x, hx⟩ - embed hh ⟨linCombN h l, linCombN_mem hh l hlX⟩‖ +
              ‖embed hh ⟨linCombN h l, linCombN_mem hh l hlX⟩ -
                embed hh ⟨linCombN h l', linCombN_mem hh l' hl'X⟩‖ := norm_add_le _ _
        _ < (ε : ℝ) / 2 + (ε : ℝ) / 2 := add_lt_add hnorm1 hnorm2
        _ = (ε : ℝ) := add_halves _
    rw [← norm_sub_embed_sq hh ⟨x, hx⟩ ⟨linCombN h l', linCombN_mem hh l' hl'X⟩]
    nlinarith [norm_nonneg (embed hh ⟨x, hx⟩ - embed hh ⟨linCombN h l', linCombN_mem hh l' hl'X⟩)]

end CompletionProps

end OnbCohen.Hilbert
