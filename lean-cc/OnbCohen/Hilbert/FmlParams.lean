import OnbCohen.Hilbert.Translate

/-!
# V-set parameters for the `Fml` translation (Stage 4, Push 25)

Stage 2's formulas `Fml` (`Definable.lean`) quantify over natural numbers (`exNat`) and use the
ω-indexed rational bounds `1/(n+1)` (`distLt`, `normSqLe`), Gaussian-rational scalars `p + q i`
(`smul`) and finite rational convex combinations (`memHullQ`). Their set-theoretic translation
(`FmlTranslate.lean`) reads all of this from **five fixed V-sets**, so that it needs no
per-formula constant slots and never uses general cut arithmetic (audit O12, A7):

* `ZFSet.omega` (the range of `exNat`);
* `distPar = {(n, t) : t < (1/(n+1))²}` (for `distLt`: `dec r < q ↔ ∃ t < q, t ∉ r`);
* `shiftPar = {((n, u), t) : u + 1/(n+1) ≤ t}` (for `normSqLe`:
  `dec r₁ ≤ dec r₂ + q ↔ ¬ ∃ t ∈ r₁, ∃ u ∉ r₂, u + q ≤ t`);
* `gqPar = {(encode (p, q), cpxRatCut p q)}` (Gaussian scalar `p + q i` looked up by a natural);
* `invPar = {(n, cpxRatCut (1/(n+1)) 0)}` (the scalar `1/(n+1)` of `memHullQ`'s averages).

Naturals are von Neumann `natZ n`, rationals `ratZ q`.

## Main results
* Membership characterisations `pair_mem_distPar`, `pair_pair_mem_shiftPar`, `pair_mem_gqPar`,
  `pair_mem_invPar`.
* `FmlParams` (the five sets), `countable_fmlParams`, `FmlParamsIn N`.
* Seed and collapse (Push 26/27): `collapse_fmlParams` — if the five sets and every `ratCut q`
  are in the hull `S`, the collapse fixes each of them (so their check names have value
  themselves).
* `InsertClosed N` (`∀ x y ∈ N, insert x y ∈ N`): the one closure property of `N` the decoding of
  `memHullQ` needs (a finite sequence of partial sums must be an element of `N`). It holds when
  `N` is transitive and `N ⊨ ZF` (Pairing + Union are absolute); for Cohen's `N` it is to be
  derived from `NOf_ZF` in Push 30, like O13's B1.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen

/-! ### The five parameter sets -/

/-- The rational bound `1/(n+1)`. -/
def invQ (n : ℕ) : ℚ := 1 / ((n : ℚ) + 1)

theorem invQ_pos (n : ℕ) : 0 < invQ n := by unfold invQ; positivity

@[simp] theorem invQ_cast (n : ℕ) : ((invQ n : ℚ) : ℝ) = 1 / ((n : ℝ) + 1) := by
  simp [invQ]

/-- `distPar = {(natZ n, ratZ t) : t < (1/(n+1))²}`. -/
noncomputable def distPar : ZFSet.{0} :=
  ZFSet.range fun p : {p : ℕ × ℚ // p.2 < invQ p.1 ^ 2} ↦
    ZFSet.pair (natZ p.1.1) (ratZ p.1.2)

/-- `shiftPar = {((natZ n, ratZ u), ratZ t) : u + 1/(n+1) ≤ t}`. -/
noncomputable def shiftPar : ZFSet.{0} :=
  ZFSet.range fun p : {p : ℕ × ℚ × ℚ // p.2.1 + invQ p.1 ≤ p.2.2} ↦
    ZFSet.pair (ZFSet.pair (natZ p.1.1) (ratZ p.1.2.1)) (ratZ p.1.2.2)

/-- `gqPar = {(natZ (encode (p, q)), cpxRatCut p q)}`. -/
noncomputable def gqPar : ZFSet.{0} :=
  ZFSet.range fun p : ℚ × ℚ ↦ ZFSet.pair (natZ (Encodable.encode p)) (cpxRatCut p.1 p.2)

/-- `invPar = {(natZ n, cpxRatCut (1/(n+1)) 0)}`. -/
noncomputable def invPar : ZFSet.{0} :=
  ZFSet.range fun n : ℕ ↦ ZFSet.pair (natZ n) (cpxRatCut (invQ n) 0)

/-! ### Membership characterisations -/

theorem pair_mem_distPar {n : ℕ} {t : ZFSet.{0}} :
    ZFSet.pair (natZ n) t ∈ distPar ↔ ∃ t₀ : ℚ, t₀ < invQ n ^ 2 ∧ t = ratZ t₀ := by
  rw [distPar, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨n', t₀⟩, ht⟩, heq⟩
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 heq
    obtain rfl := natZ_injective h1
    exact ⟨t₀, ht, h2.symm⟩
  · rintro ⟨t₀, ht, rfl⟩
    exact ⟨⟨(n, t₀), ht⟩, rfl⟩

theorem pair_pair_mem_shiftPar {n : ℕ} {u t : ZFSet.{0}} :
    ZFSet.pair (ZFSet.pair (natZ n) u) t ∈ shiftPar ↔
      ∃ u₀ t₀ : ℚ, u₀ + invQ n ≤ t₀ ∧ u = ratZ u₀ ∧ t = ratZ t₀ := by
  rw [shiftPar, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨n', u₀, t₀⟩, ht⟩, heq⟩
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 heq
    obtain ⟨h3, h4⟩ := ZFSet.pair_inj.1 h1
    obtain rfl := natZ_injective h3
    exact ⟨u₀, t₀, ht, h4.symm, h2.symm⟩
  · rintro ⟨u₀, t₀, ht, rfl, rfl⟩
    exact ⟨⟨(n, u₀, t₀), ht⟩, rfl⟩

theorem pair_mem_gqPar {e : ℕ} {c : ZFSet.{0}} :
    ZFSet.pair (natZ e) c ∈ gqPar ↔
      ∃ p : ℚ × ℚ, Encodable.encode p = e ∧ c = cpxRatCut p.1 p.2 := by
  rw [gqPar, ZFSet.mem_range]
  constructor
  · rintro ⟨p, heq⟩
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 heq
    exact ⟨p, natZ_injective h1, h2.symm⟩
  · rintro ⟨p, rfl, rfl⟩
    exact ⟨p, rfl⟩

/-- The `gqPar` entry at `encode (p, q)` is exactly `cpxRatCut p q`. -/
theorem pair_encode_mem_gqPar {p q : ℚ} {c : ZFSet.{0}} :
    ZFSet.pair (natZ (Encodable.encode (p, q))) c ∈ gqPar ↔ c = cpxRatCut p q := by
  rw [pair_mem_gqPar]
  constructor
  · rintro ⟨p', hp', rfl⟩
    obtain rfl := Encodable.encode_injective hp'
    rfl
  · rintro rfl; exact ⟨(p, q), rfl, rfl⟩

theorem pair_mem_invPar {n : ℕ} {c : ZFSet.{0}} :
    ZFSet.pair (natZ n) c ∈ invPar ↔ c = cpxRatCut (invQ n) 0 := by
  rw [invPar, ZFSet.mem_range]
  constructor
  · rintro ⟨n', heq⟩
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 heq
    obtain rfl := natZ_injective h1
    exact h2.symm
  · rintro rfl; exact ⟨n, rfl⟩

/-! ### The parameter set and the hypotheses on `N` -/

/-- The five V-sets read by the `Fml` translation. -/
noncomputable def FmlParams : Set ZFSet.{0} :=
  {ZFSet.omega, distPar, shiftPar, gqPar, invPar}

theorem countable_fmlParams : FmlParams.Countable := by
  simp only [FmlParams]
  exact ((((Set.countable_singleton _).insert _).insert _).insert _).insert _

/-- `N` contains the five parameter sets. For Cohen's `N` this follows from the seed and
`collapse_fmlParams` (check names); for a transitive `N ⊨ ZF` with `ω ∈ N` it holds because each
set is definable from `ω` by an absolute formula (not formalised here). -/
def FmlParamsIn (N : ZFSet.{0}) : Prop :=
  ∀ z ∈ FmlParams, z ∈ N

/-- `N` is closed under `insert` (`{x} ∪ y`). True for transitive `N ⊨ ZF` (Pairing, Union). -/
def InsertClosed (N : ZFSet.{0}) : Prop :=
  ∀ x ∈ N, ∀ y ∈ N, insert x y ∈ N

theorem InsertClosed.pair_mem {N : ZFSet.{0}} (hI : InsertClosed N) (h0 : (∅ : ZFSet.{0}) ∈ N)
    {x y : ZFSet.{0}} (hx : x ∈ N) (hy : y ∈ N) : ZFSet.pair x y ∈ N := by
  have hs : ∀ z ∈ N, ({z} : ZFSet.{0}) ∈ N := fun z hz ↦ by
    rw [← LawfulSingleton.insert_empty_eq z]; exact hI z hz ∅ h0
  exact hI _ (hs x hx) _ (hs _ (hI x hx _ (hs y hy)))

/-! ### Seed and collapse (for Pushes 26–27) -/

section Hull

variable {L' : FirstOrder.Language.{0, 0}} [L'.Structure ZFSet.{0}]
  (S : (Lset.sum L').ElementarySubstructure ZFSet.{0})

private theorem cpxRatCut_mem_hull (hCut : ∀ q : ℚ, ratCut q ∈ S) (a b : ℚ) :
    cpxRatCut a b ∈ S :=
  Hull.pair_mem S (hCut a) (hCut b)

variable [Small.{0} S]

private theorem collapse_cpxRatCut (hCut : ∀ q : ℚ, ratCut q ∈ S) (a b : ℚ) :
    Hull.collapse S ⟨cpxRatCut a b, cpxRatCut_mem_hull S hCut a b⟩ = cpxRatCut a b :=
  collapse_stmtParams S hCut _ (Or.inr ⟨(a, b), rfl⟩)

private theorem collapse_pair_natZ (hCut : ∀ q : ℚ, ratCut q ∈ S) (n : ℕ) (a b : ℚ) :
    ∃ h : ZFSet.pair (natZ n) (cpxRatCut a b) ∈ S,
      Hull.collapse S ⟨_, h⟩ = ZFSet.pair (natZ n) (cpxRatCut a b) := by
  refine ⟨Hull.pair_mem S (Hull.mem_of_isHF S (isHF_natZ n)) (cpxRatCut_mem_hull S hCut a b), ?_⟩
  rw [Hull.collapse_pair S ⟨natZ n, Hull.mem_of_isHF S (isHF_natZ n)⟩
    ⟨cpxRatCut a b, cpxRatCut_mem_hull S hCut a b⟩, collapse_cpxRatCut S hCut,
    Hull.collapse_isHF S (isHF_natZ n)]

private theorem hf_fixed {y : ZFSet.{0}} (hy : IsHF y) :
    ∃ h : y ∈ S, Hull.collapse S ⟨y, h⟩ = y :=
  ⟨Hull.mem_of_isHF S hy, Hull.collapse_isHF S hy⟩

/-- **Seed obligation.** If the five parameter sets and every rational cut `ratCut q` lie in the
hull `S` (a countable seed), the Mostowski collapse fixes each parameter set. (Elements of
`distPar` and `shiftPar` are hereditarily finite; those of `gqPar` and `invPar` are pairs of a
natural and a Gaussian-rational code, fixed by Push 24's `collapse_stmtParams`.) -/
theorem collapse_fmlParams (hCut : ∀ q : ℚ, ratCut q ∈ S) (hSeed : ∀ z ∈ FmlParams, z ∈ S) :
    ∀ (z : ZFSet.{0}) (hz : z ∈ FmlParams), Hull.collapse S ⟨z, hSeed z hz⟩ = z := by
  intro z hz
  have hz' := hz
  simp only [FmlParams, Set.mem_insert_iff, Set.mem_singleton_iff] at hz'
  rcases hz' with rfl | rfl | rfl | rfl | rfl
  · exact Hull.collapse_omega S _
  · refine Hull.collapse_eq_self S _ fun y hy ↦ ?_
    obtain ⟨⟨⟨n, t⟩, _⟩, rfl⟩ := ZFSet.mem_range.1 hy
    exact hf_fixed S (isHF_pair (isHF_natZ n) (isHF_ratZ t))
  · refine Hull.collapse_eq_self S _ fun y hy ↦ ?_
    obtain ⟨⟨⟨n, u, t⟩, _⟩, rfl⟩ := ZFSet.mem_range.1 hy
    exact hf_fixed S (isHF_pair (isHF_pair (isHF_natZ n) (isHF_ratZ u)) (isHF_ratZ t))
  · refine Hull.collapse_eq_self S _ fun y hy ↦ ?_
    obtain ⟨⟨a, b⟩, rfl⟩ := ZFSet.mem_range.1 hy
    exact collapse_pair_natZ S hCut _ a b
  · refine Hull.collapse_eq_self S _ fun y hy ↦ ?_
    obtain ⟨n, rfl⟩ := ZFSet.mem_range.1 hy
    exact collapse_pair_natZ S hCut n _ 0

end Hull

end OnbCohen.Hilbert
