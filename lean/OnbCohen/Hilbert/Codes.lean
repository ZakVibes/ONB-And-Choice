import OnbCohen.Cohen.HF
import OnbCohen.Cohen.Instance

/-!
# Concrete codes for `ℚ`, Dedekind cuts `ℝ^N`, and complexes `ℂ^N` (Stage 4, Push 23)

Design `stage4-design.md` §2 and audit O12 §4 (amendment A7). Everything here is stated for an
arbitrary transitive set `N : ZFSet.{0}` (no forcing, no hull).

## Main definitions
* `intZ`, `ratZ`, `QZ`: injective hereditarily finite (`IsHF`) codes of `ℤ` and `ℚ` built from
  von Neumann naturals `natZ`, and the set `QZ := ZFSet.range ratZ`.
* `IsCut N r`, `RN N`, `dec r : ℝ`: Dedekind cuts of `ℚ` belonging to `N` (nonempty proper
  downward-closed subsets of `QZ` with no greatest element) and their real decoding
  `dec r := sSup {q | ratZ q ∈ r}`.
* `IsCpx N c`, `CN N`, `decC c : ℂ`: Kuratowski pairs of cuts belonging to `N` and their complex
  decoding.
* `ratCut`, `cpxRatCut`, `HasGaussRat N`: canonical cuts for rationals and Gaussian rationals, and
  the condition that `N` contains all Gaussian rational codes (automatic when `N` is transitive,
  `N ⊨ ZF`, and `ω ∈ N`).

## Main results
* `ratZ_injective`, `isHF_ratZ`, `mem_QZ`.
* `ratZ_mem_iff_lt_dec`, `dec_injective`, `dec_le_iff`, `dec_lt_iff`, `dec_le_add_iff` (O12).
* `decC_injective`, `decC_cpxRatCut`, `eq_cpxRatCut_of_isCpx`.
-/

open ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen

/-! ### Kuratowski pair projections -/

/-- First projection of a Kuratowski pair (`∅` on non-pairs). -/
noncomputable def fstZ (p : ZFSet.{0}) : ZFSet.{0} :=
  open Classical in
  if h : ∃ a b, p = ZFSet.pair a b then h.choose else ∅

/-- Second projection of a Kuratowski pair (`∅` on non-pairs). -/
noncomputable def sndZ (p : ZFSet.{0}) : ZFSet.{0} :=
  open Classical in
  if h : ∃ a b, p = ZFSet.pair a b then h.choose_spec.choose else ∅

@[simp] theorem fstZ_pair (a b : ZFSet.{0}) : fstZ (ZFSet.pair a b) = a := by
  classical
  have h : ∃ a' b', ZFSet.pair a b = ZFSet.pair a' b' := ⟨a, b, rfl⟩
  rw [fstZ, dite_eq_left h]
  exact (ZFSet.pair_inj.1 h.choose_spec.choose_spec).1.symm

@[simp] theorem sndZ_pair (a b : ZFSet.{0}) : sndZ (ZFSet.pair a b) = b := by
  classical
  have h : ∃ a' b', ZFSet.pair a b = ZFSet.pair a' b' := ⟨a, b, rfl⟩
  rw [sndZ, dite_eq_left h]
  exact (ZFSet.pair_inj.1 h.choose_spec.choose_spec).2.symm

/-- Both coordinates of a Kuratowski pair in a transitive set `N` lie in `N`. -/
theorem mem_of_pair_mem_N {N a b : ZFSet.{0}} (hN : N.IsTransitive) (h : ZFSet.pair a b ∈ N) :
    a ∈ N ∧ b ∈ N := by
  have h2 : ({a, b} : ZFSet.{0}) ∈ N :=
    hN.mem_trans (show ({a, b} : ZFSet.{0}) ∈ ZFSet.pair a b by simp [ZFSet.pair]) h
  exact ⟨hN.mem_trans (by simp) h2, hN.mem_trans (by simp) h2⟩

/-! ### Hereditarily finite codes of `ℤ` and `ℚ` -/

/-- Code of an integer as a Kuratowski pair `(sign, natZ n)`:
`Int.ofNat n ↦ (0, n)` and `Int.negSucc n ↦ (1, n)`. -/
def intZ : ℤ → ZFSet.{0}
  | Int.ofNat n => ZFSet.pair (natZ 0) (natZ n)
  | Int.negSucc n => ZFSet.pair (natZ 1) (natZ n)

theorem isHF_intZ (z : ℤ) : IsHF (intZ z) := by
  cases z with
  | ofNat n => exact isHF_pair (isHF_natZ 0) (isHF_natZ n)
  | negSucc n => exact isHF_pair (isHF_natZ 1) (isHF_natZ n)

theorem intZ_injective : Function.Injective intZ := by
  intro z₁ z₂ h
  cases z₁ with
  | ofNat n₁ =>
    cases z₂ with
    | ofNat n₂ =>
      obtain ⟨_, h2⟩ := ZFSet.pair_inj.1 h
      rw [natZ_injective h2]
    | negSucc n₂ =>
      obtain ⟨h1, _⟩ := ZFSet.pair_inj.1 h
      exact absurd (natZ_injective h1) (by decide)
  | negSucc n₁ =>
    cases z₂ with
    | ofNat n₂ =>
      obtain ⟨h1, _⟩ := ZFSet.pair_inj.1 h
      exact absurd (natZ_injective h1) (by decide)
    | negSucc n₂ =>
      obtain ⟨_, h2⟩ := ZFSet.pair_inj.1 h
      rw [natZ_injective h2]

/-- Code of a rational number as the Kuratowski pair `(intZ q.num, natZ q.den)`. -/
def ratZ (q : ℚ) : ZFSet.{0} :=
  ZFSet.pair (intZ q.num) (natZ q.den)

theorem isHF_ratZ (q : ℚ) : IsHF (ratZ q) :=
  isHF_pair (isHF_intZ q.num) (isHF_natZ q.den)

theorem ratZ_injective : Function.Injective ratZ := by
  intro q₁ q₂ h
  obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 h
  exact Rat.ext (intZ_injective h1) (natZ_injective h2)

/-- The set of all rational codes `ratZ q` (`q : ℚ`). -/
noncomputable def QZ : ZFSet.{0} :=
  ZFSet.range ratZ

@[simp] theorem mem_QZ {x : ZFSet.{0}} : x ∈ QZ ↔ ∃ q : ℚ, x = ratZ q := by
  simp only [QZ, ZFSet.mem_range, eq_comm]

theorem ratZ_mem_QZ (q : ℚ) : ratZ q ∈ QZ :=
  mem_QZ.2 ⟨q, rfl⟩

/-! ### Dedekind cuts and real decoding -/

/-- `r` is a Dedekind cut of `ℚ` (coded via `ratZ`) belonging to `N`:
`r ∈ N`, `r ⊆ QZ`, nonempty, not all of `QZ`, downward closed, and with no greatest element. -/
def IsCut (N r : ZFSet.{0}) : Prop :=
  r ∈ N ∧
  r ⊆ QZ ∧
  (∃ q : ℚ, ratZ q ∈ r) ∧
  (∃ q : ℚ, ratZ q ∉ r) ∧
  (∀ q₁ q₂ : ℚ, q₁ ≤ q₂ → ratZ q₂ ∈ r → ratZ q₁ ∈ r) ∧
  (∀ q : ℚ, ratZ q ∈ r → ∃ q' : ℚ, q < q' ∧ ratZ q' ∈ r)

/-- The set of Dedekind cuts belonging to `N`. -/
def RN (N : ZFSet.{0}) : ZFSet.{0} :=
  N.sep (IsCut N)

@[simp] theorem mem_RN {N r : ZFSet.{0}} : r ∈ RN N ↔ IsCut N r := by
  rw [RN, ZFSet.mem_sep]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Decode a Dedekind cut `r` to a real number `sSup {q : ℝ | ratZ q ∈ r}`. -/
noncomputable def dec (r : ZFSet.{0}) : ℝ :=
  sSup ((fun q : ℚ ↦ (q : ℝ)) '' {q : ℚ | ratZ q ∈ r})

theorem IsCut.image_nonempty {N r : ZFSet.{0}} (hr : IsCut N r) :
    ((fun q : ℚ ↦ (q : ℝ)) '' {q : ℚ | ratZ q ∈ r}).Nonempty := by
  obtain ⟨q, hq⟩ := hr.2.2.1
  exact ⟨(q : ℝ), q, hq, rfl⟩

theorem IsCut.image_bddAbove {N r : ZFSet.{0}} (hr : IsCut N r) :
    BddAbove ((fun q : ℚ ↦ (q : ℝ)) '' {q : ℚ | ratZ q ∈ r}) := by
  obtain ⟨u, hu⟩ := hr.2.2.2.1
  refine ⟨(u : ℝ), ?_⟩
  rintro x ⟨q, hq, rfl⟩
  have hlt : q < u := by
    by_contra hle
    exact hu (hr.2.2.2.2.1 u q (not_lt.1 hle) hq)
  exact Rat.cast_le.2 (le_of_lt hlt)

/-- Fundamental cut characterization: `ratZ q ∈ r ↔ (q : ℝ) < dec r`. -/
theorem ratZ_mem_iff_lt_dec {N r : ZFSet.{0}} (hr : IsCut N r) (q : ℚ) :
    ratZ q ∈ r ↔ (q : ℝ) < dec r := by
  constructor
  · intro hq
    obtain ⟨q', hlt, hq'⟩ := hr.2.2.2.2.2 q hq
    have hq'_le : (q' : ℝ) ≤ dec r := le_csSup hr.image_bddAbove ⟨q', hq', rfl⟩
    exact lt_of_lt_of_le (by exact_mod_cast hlt) hq'_le
  · intro hlt
    obtain ⟨x, ⟨q', hq', rfl⟩, hqq'⟩ := exists_lt_of_lt_csSup hr.image_nonempty hlt
    have hqlt : q < q' := Rat.cast_lt.1 hqq'
    exact hr.2.2.2.2.1 q q' (le_of_lt hqlt) hq'

/-- `dec` is injective on Dedekind cuts of `N`. -/
theorem dec_injective {N r₁ r₂ : ZFSet.{0}} (h1 : IsCut N r₁) (h2 : IsCut N r₂)
    (heq : dec r₁ = dec r₂) : r₁ = r₂ := by
  ext x
  constructor
  · intro hx
    obtain ⟨q, rfl⟩ := mem_QZ.1 (h1.2.1 hx)
    rw [ratZ_mem_iff_lt_dec h2, ← heq]
    exact (ratZ_mem_iff_lt_dec h1 q).1 hx
  · intro hx
    obtain ⟨q, rfl⟩ := mem_QZ.1 (h2.2.1 hx)
    rw [ratZ_mem_iff_lt_dec h1, heq]
    exact (ratZ_mem_iff_lt_dec h2 q).1 hx

/-- O12 decoding helper: `dec r ≤ q ↔ ratZ q ∉ r`. -/
theorem dec_le_iff {N r : ZFSet.{0}} (hr : IsCut N r) (q : ℚ) :
    dec r ≤ (q : ℝ) ↔ ratZ q ∉ r := by
  rw [ratZ_mem_iff_lt_dec hr, not_lt]

/-- O12 decoding fact: `dec r < q ↔ ∃ q' < q, ratZ q' ∉ r`. -/
theorem dec_lt_iff {N r : ZFSet.{0}} (hr : IsCut N r) (q : ℚ) :
    dec r < (q : ℝ) ↔ ∃ q' : ℚ, q' < q ∧ ratZ q' ∉ r := by
  constructor
  · intro hlt
    obtain ⟨q', h1, h2⟩ := exists_rat_btwn hlt
    refine ⟨q', by exact_mod_cast h2, ?_⟩
    rw [ratZ_mem_iff_lt_dec hr]
    exact not_lt.2 (le_of_lt h1)
  · rintro ⟨q', hlt, hnot⟩
    have hle : dec r ≤ (q' : ℝ) := (dec_le_iff hr q').2 hnot
    exact lt_of_le_of_lt hle (by exact_mod_cast hlt)

/-- O12 decoding fact: `dec r₁ ≤ dec r₂ + q ↔ ∀ t, ratZ t ∈ r₁ → ratZ (t - q) ∈ r₂`. -/
theorem dec_le_add_iff {N r₁ r₂ : ZFSet.{0}} (h1 : IsCut N r₁) (h2 : IsCut N r₂) (q : ℚ) :
    dec r₁ ≤ dec r₂ + (q : ℝ) ↔ ∀ t : ℚ, ratZ t ∈ r₁ → ratZ (t - q) ∈ r₂ := by
  constructor
  · intro hle t ht
    rw [ratZ_mem_iff_lt_dec h2, Rat.cast_sub]
    have ht' : (t : ℝ) < dec r₁ := (ratZ_mem_iff_lt_dec h1 t).1 ht
    linarith
  · intro hall
    by_contra hlt
    push Not at hlt
    obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn hlt
    have ht_mem : ratZ t ∈ r₁ := (ratZ_mem_iff_lt_dec h1 t).2 ht2
    have hsub : (t : ℝ) - (q : ℝ) < dec r₂ := by
      have := (ratZ_mem_iff_lt_dec h2 (t - q)).1 (hall t ht_mem)
      rwa [Rat.cast_sub] at this
    linarith

/-! ### Canonical cuts for reals and rationals -/

/-- The canonical Dedekind cut of a real number `x : ℝ`. -/
noncomputable def realCut (x : ℝ) : ZFSet.{0} :=
  QZ.sep fun z ↦ ∃ q : ℚ, (q : ℝ) < x ∧ z = ratZ q

theorem ratZ_mem_realCut (x : ℝ) (q : ℚ) : ratZ q ∈ realCut x ↔ (q : ℝ) < x := by
  rw [realCut, ZFSet.mem_sep]
  constructor
  · rintro ⟨_, q', hlt, heq⟩
    rwa [ratZ_injective heq]
  · intro hlt
    exact ⟨ratZ_mem_QZ q, q, hlt, rfl⟩

theorem realCut_subset_QZ (x : ℝ) : realCut x ⊆ QZ :=
  fun _ h ↦ (ZFSet.mem_sep.1 h).1

theorem isCut_realCut {N : ZFSet.{0}} {x : ℝ} (hmem : realCut x ∈ N) : IsCut N (realCut x) := by
  refine ⟨hmem, realCut_subset_QZ x, ?_, ?_, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := exists_rat_lt x
    exact ⟨q, (ratZ_mem_realCut x q).2 hq⟩
  · obtain ⟨q, hq⟩ := exists_rat_gt x
    exact ⟨q, fun h ↦ not_lt.2 (le_of_lt hq) ((ratZ_mem_realCut x q).1 h)⟩
  · intro q₁ q₂ hle h2
    rw [ratZ_mem_realCut] at h2 ⊢
    exact lt_of_le_of_lt (by exact_mod_cast hle) h2
  · intro q hq
    rw [ratZ_mem_realCut] at hq
    obtain ⟨q', h1, h2⟩ := exists_rat_btwn hq
    exact ⟨q', by exact_mod_cast h1, (ratZ_mem_realCut x q').2 h2⟩

@[simp] theorem dec_realCut (x : ℝ) : dec (realCut x) = x := by
  have hne : ((fun q : ℚ ↦ (q : ℝ)) '' {q : ℚ | ratZ q ∈ realCut x}).Nonempty := by
    obtain ⟨q, hq⟩ := exists_rat_lt x
    exact ⟨(q : ℝ), q, (ratZ_mem_realCut x q).2 hq, rfl⟩
  have hbdd : BddAbove ((fun q : ℚ ↦ (q : ℝ)) '' {q : ℚ | ratZ q ∈ realCut x}) := by
    refine ⟨x, ?_⟩
    rintro _ ⟨q, hq, rfl⟩
    exact le_of_lt ((ratZ_mem_realCut x q).1 hq)
  apply le_antisymm
  · refine csSup_le hne ?_
    rintro _ ⟨q, hq, rfl⟩
    exact le_of_lt ((ratZ_mem_realCut x q).1 hq)
  · by_contra hlt
    push Not at hlt
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn hlt
    have hle : (q : ℝ) ≤ dec (realCut x) :=
      le_csSup hbdd ⟨q, (ratZ_mem_realCut x q).2 h2, rfl⟩
    linarith

/-- Every cut `r` of `N` equals `realCut (dec r)`. -/
theorem eq_realCut_of_isCut {N r : ZFSet.{0}} (hr : IsCut N r) : r = realCut (dec r) := by
  ext z
  constructor
  · intro hz
    obtain ⟨q, rfl⟩ := mem_QZ.1 (hr.2.1 hz)
    exact (ratZ_mem_realCut (dec r) q).2 ((ratZ_mem_iff_lt_dec hr q).1 hz)
  · intro hz
    obtain ⟨q, rfl⟩ := mem_QZ.1 (realCut_subset_QZ (dec r) hz)
    exact (ratZ_mem_iff_lt_dec hr q).2 ((ratZ_mem_realCut (dec r) q).1 hz)

/-- The canonical Dedekind cut of a rational `q : ℚ`: `{ratZ t | t < q}`. -/
noncomputable def ratCut (q : ℚ) : ZFSet.{0} :=
  QZ.sep fun z ↦ ∃ t : ℚ, t < q ∧ z = ratZ t

theorem ratCut_eq_realCut (q : ℚ) : ratCut q = realCut (q : ℝ) := by
  ext z
  simp only [ratCut, realCut, ZFSet.mem_sep]
  constructor
  · rintro ⟨hz, t, hlt, rfl⟩
    exact ⟨hz, t, by exact_mod_cast hlt, rfl⟩
  · rintro ⟨hz, t, hlt, rfl⟩
    exact ⟨hz, t, by exact_mod_cast hlt, rfl⟩

@[simp] theorem dec_ratCut (q : ℚ) : dec (ratCut q) = (q : ℝ) := by
  rw [ratCut_eq_realCut, dec_realCut]

theorem isCut_ratCut {N : ZFSet.{0}} {q : ℚ} (hmem : ratCut q ∈ N) : IsCut N (ratCut q) := by
  rw [ratCut_eq_realCut] at hmem ⊢
  exact isCut_realCut hmem

/-! ### Complex codes and complex decoding -/

/-- `c` is a complex code of `N`: `c ∈ N` and `c` is a Kuratowski pair `(r₁, r₂)` of cuts in `N`. -/
def IsCpx (N c : ZFSet.{0}) : Prop :=
  c ∈ N ∧ ∃ r₁ r₂, IsCut N r₁ ∧ IsCut N r₂ ∧ c = ZFSet.pair r₁ r₂

/-- The set of complex codes belonging to `N`. -/
def CN (N : ZFSet.{0}) : ZFSet.{0} :=
  N.sep (IsCpx N)

@[simp] theorem mem_CN {N c : ZFSet.{0}} : c ∈ CN N ↔ IsCpx N c := by
  rw [CN, ZFSet.mem_sep]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩

/-- Decode a complex code `c = (r₁, r₂)` to `⟨dec r₁, dec r₂⟩ : ℂ`. -/
noncomputable def decC (c : ZFSet.{0}) : ℂ :=
  ⟨dec (fstZ c), dec (sndZ c)⟩

@[simp] theorem decC_pair (r₁ r₂ : ZFSet.{0}) :
    decC (ZFSet.pair r₁ r₂) = ⟨dec r₁, dec r₂⟩ := by
  simp [decC]

/-- `decC` is injective on complex codes of `N`. -/
theorem decC_injective {N c₁ c₂ : ZFSet.{0}} (h1 : IsCpx N c₁) (h2 : IsCpx N c₂)
    (heq : decC c₁ = decC c₂) : c₁ = c₂ := by
  obtain ⟨_, r₁, i₁, hr₁, hi₁, rfl⟩ := h1
  obtain ⟨_, r₂, i₂, hr₂, hi₂, rfl⟩ := h2
  simp only [decC_pair, Complex.ext_iff] at heq
  rw [dec_injective hr₁ hr₂ heq.1, dec_injective hi₁ hi₂ heq.2]

/-- Canonical complex code of `z : ℂ`. -/
noncomputable def cpxCut (z : ℂ) : ZFSet.{0} :=
  ZFSet.pair (realCut z.re) (realCut z.im)

@[simp] theorem decC_cpxCut (z : ℂ) : decC (cpxCut z) = z := by
  apply Complex.ext <;> simp [cpxCut]

theorem isCpx_cpxCut {N : ZFSet.{0}} (hN : N.IsTransitive) {z : ℂ} (hmem : cpxCut z ∈ N) :
    IsCpx N (cpxCut z) := by
  have ⟨hre, him⟩ := mem_of_pair_mem_N hN hmem
  exact ⟨hmem, realCut z.re, realCut z.im, isCut_realCut hre, isCut_realCut him, rfl⟩

theorem eq_cpxCut_of_isCpx {N c : ZFSet.{0}} (hc : IsCpx N c) : c = cpxCut (decC c) := by
  obtain ⟨_, r₁, r₂, hr₁, hr₂, rfl⟩ := hc
  simp only [cpxCut, decC_pair]
  rw [← eq_realCut_of_isCut hr₁, ← eq_realCut_of_isCut hr₂]

/-- Canonical complex code of a Gaussian rational `a + b i` (`a, b : ℚ`). -/
noncomputable def cpxRatCut (a b : ℚ) : ZFSet.{0} :=
  ZFSet.pair (ratCut a) (ratCut b)

theorem cpxRatCut_eq_cpxCut (a b : ℚ) :
    cpxRatCut a b = cpxCut ((a : ℂ) + (b : ℂ) * Complex.I) := by
  simp [cpxRatCut, cpxCut, ratCut_eq_realCut]

@[simp] theorem decC_cpxRatCut (a b : ℚ) :
    decC (cpxRatCut a b) = (a : ℂ) + (b : ℂ) * Complex.I := by
  rw [cpxRatCut_eq_cpxCut, decC_cpxCut]

theorem eq_cpxRatCut_of_isCpx {N c : ZFSet.{0}} {a b : ℚ} (hc : IsCpx N c)
    (heq : decC c = (a : ℂ) + (b : ℂ) * Complex.I) : c = cpxRatCut a b := by
  rw [eq_cpxCut_of_isCpx hc, heq, ← cpxRatCut_eq_cpxCut]

/-- `N` contains the Dedekind-cut code of every Gaussian rational `a + b i` (`a, b : ℚ`).
This holds automatically whenever `N` is transitive, `N ⊨ ZF`, and `ω ∈ N`. -/
def HasGaussRat (N : ZFSet.{0}) : Prop :=
  ∀ a b : ℚ, IsCpx N (cpxRatCut a b)

theorem HasGaussRat.mem_CN {N : ZFSet.{0}} (hG : HasGaussRat N) (a b : ℚ) :
    cpxRatCut a b ∈ CN N :=
  Hilbert.mem_CN.2 (hG a b)

/-- Density of Gaussian rationals in `ℂ`: every `z : ℂ` is approximated within `ε > 0`
by some `(a : ℂ) + (b : ℂ) * I` with `a, b : ℚ`. -/
theorem exists_gaussRat_approx (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b : ℚ, ‖z - ((a : ℂ) + (b : ℂ) * Complex.I)‖ < ε := by
  have h2 : 0 < ε / 2 := by linarith
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show z.re - ε / 2 < z.re by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show z.im - ε / 2 < z.im by linarith)
  refine ⟨a, b, ?_⟩
  have hre : |(z - ((a : ℂ) + (b : ℂ) * Complex.I)).re| < ε / 2 := by
    simp only [Complex.sub_re, Complex.add_re, Complex.ratCast_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.ratCast_im, Complex.I_im, mul_one, sub_self, add_zero]
    rw [abs_lt]
    constructor <;> linarith
  have him : |(z - ((a : ℂ) + (b : ℂ) * Complex.I)).im| < ε / 2 := by
    simp only [Complex.sub_im, Complex.add_im, Complex.ratCast_im, Complex.mul_im,
      Complex.ratCast_re, Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
    rw [abs_lt]
    constructor <;> linarith
  calc ‖z - ((a : ℂ) + (b : ℂ) * Complex.I)‖
      ≤ |(z - ((a : ℂ) + (b : ℂ) * Complex.I)).re| +
        |(z - ((a : ℂ) + (b : ℂ) * Complex.I)).im| := Complex.norm_le_abs_re_add_abs_im _
    _ < ε / 2 + ε / 2 := add_lt_add hre him
    _ = ε := add_halves ε

end OnbCohen.Hilbert
