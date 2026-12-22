import OnbCohen.Hilbert.CohenHull6

/-!
# Real and complex cut arithmetic in Cohen's `N` (Stage 4, Push 30b, part 2)

Using the rational-arithmetic parameters `ratAddPar`, `ratNegPar`, `ratMulPar` seeded in
`CohenHull6`, we prove `CpxClosed (modelNOf S G)` for every `CohenHull6 S` and generic `G`:

* **Real cut arithmetic (any transitive `N ∋ QZ`):**
  - `RealAddCut`: `q < dec u + dec v ↔ ∃ a ∈ u, ∃ b ∈ v, q < a + b`.
  - `RealNegCut`: `q < -dec v ↔ ∃ b ∉ v, q < -b`.
  - `RealMulCut` (four-corner interval formula, valid for all signs including zero):
    `q < dec u * dec v ↔ ∃ a₁ ∈ u, a₂ ∉ u, b₁ ∈ v, b₂ ∉ v` with all four products
    `a₁*b₁, a₁*b₂, a₂*b₁, a₂*b₂ > q`.
* **Extensional equality predicates (`IsRealAdd`, `IsRealNeg`, `IsRealMul`):** express equality
  of cuts inside `N` (used in `CpxGraphs.lean` to define `cpxAdd`, `cpxSmul`, `cpxIp`).
* **Closure of Cohen's `N` (`cpxClosed_modelNOf`):** Separation on `QZ` gives real `+`, `-`, `*`
  cuts in `N` (`realCut_add_mem`, `realCut_neg_mem`, `realCut_mul_mem`), and Pairing gives
  complex `+`, `*`, `conj`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen

/-! ### Bounded-quantifier cut-arithmetic predicates (any transitive `N ∋ QZ`) -/

/-- `w = ratZ q` with `q < a + b` for some `ratZ a ∈ u`, `ratZ b ∈ v`. -/
def RealAddCut (N rA u v w : ZFSet.{0}) : Prop :=
  ∃ a ∈ N, ∃ b ∈ N, a ∈ u ∧ b ∈ v ∧ ZFSet.pair (ZFSet.pair a b) w ∈ rA

/-- `w = ratZ q` with `q < -b` for some `ratZ b ∉ v`. -/
def RealNegCut (N rN v w : ZFSet.{0}) : Prop :=
  ∃ b ∈ N, ZFSet.pair b w ∈ rN ∧ b ∉ v

/-- Four-corner characterisation of `w = ratZ q` with `q < dec u * dec v` (all signs). -/
def RealMulCut (N rM u v w : ZFSet.{0}) : Prop :=
  ∃ a₁ ∈ N, ∃ a₂ ∈ N, ∃ b₁ ∈ N, ∃ b₂ ∈ N,
    a₁ ∈ u ∧ a₂ ∉ u ∧ b₁ ∈ v ∧ b₂ ∉ v ∧
    ZFSet.pair (ZFSet.pair a₁ b₁) w ∈ rM ∧
    ZFSet.pair (ZFSet.pair a₁ b₂) w ∈ rM ∧
    ZFSet.pair (ZFSet.pair a₂ b₁) w ∈ rM ∧
    ZFSet.pair (ZFSet.pair a₂ b₂) w ∈ rM

/-- Extensional equality `r₃ = realCut (dec r₁ + dec r₂)` bounded by `N`. -/
def IsRealAdd (N rA r₁ r₂ r₃ : ZFSet.{0}) : Prop :=
  ∀ w ∈ N, w ∈ r₃ ↔ RealAddCut N rA r₁ r₂ w

/-- Extensional equality `r₃ = realCut (-dec r₂)` bounded by `N`. -/
def IsRealNeg (N rN r₂ r₃ : ZFSet.{0}) : Prop :=
  ∀ w ∈ N, w ∈ r₃ ↔ RealNegCut N rN r₂ w

/-- Extensional equality `r₃ = realCut (dec r₁ * dec r₂)` bounded by `N`. -/
def IsRealMul (N rM r₁ r₂ r₃ : ZFSet.{0}) : Prop :=
  ∀ w ∈ N, w ∈ r₃ ↔ RealMulCut N rM r₁ r₂ w

section CutLemmas

variable {N : ZFSet.{0}} (hN : N.IsTransitive) (hQZ : QZ ∈ N)
include hN hQZ

theorem realAddCut_iff {u v w : ZFSet.{0}} (hu : IsCut N u) (hv : IsCut N v) :
    RealAddCut N ratAddPar u v w ↔ w ∈ realCut (dec u + dec v) := by
  have hratN : ∀ q : ℚ, ratZ q ∈ N := fun q ↦ hN.mem_trans (ratZ_mem_QZ q) hQZ
  constructor
  · rintro ⟨a, -, b, -, ha, hb, hpar⟩
    obtain ⟨a₀, b₀, q₀, hlt, rfl, rfl, rfl⟩ := pair_pair_mem_ratAddPar.1 hpar
    have ha' : (a₀ : ℝ) < dec u := (ratZ_mem_iff_lt_dec hu a₀).1 ha
    have hb' : (b₀ : ℝ) < dec v := (ratZ_mem_iff_lt_dec hv b₀).1 hb
    have hltR : (q₀ : ℝ) < (a₀ : ℝ) + (b₀ : ℝ) := by exact_mod_cast hlt
    exact (ratZ_mem_realCut _ q₀).2 (by linarith)
  · intro hw
    obtain ⟨q, rfl⟩ := mem_QZ.1 (realCut_subset_QZ _ hw)
    have hq : (q : ℝ) < dec u + dec v := (ratZ_mem_realCut _ q).1 hw
    set δ := (dec u + dec v - (q : ℝ)) / 3
    have hδ : 0 < δ := by positivity
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show dec u - δ < dec u by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show dec v - δ < dec v by linarith)
    have hlt : q < a + b := by
      have : (q : ℝ) < ((a + b : ℚ) : ℝ) := by push_cast; dsimp only [δ] at ha1 hb1; linarith
      exact_mod_cast this
    exact ⟨ratZ a, hratN a, ratZ b, hratN b,
      (ratZ_mem_iff_lt_dec hu a).2 ha2, (ratZ_mem_iff_lt_dec hv b).2 hb2,
      pair_pair_mem_ratAddPar.2 ⟨a, b, q, hlt, rfl, rfl, rfl⟩⟩

theorem realNegCut_iff {v w : ZFSet.{0}} (hv : IsCut N v) :
    RealNegCut N ratNegPar v w ↔ w ∈ realCut (-dec v) := by
  have hratN : ∀ q : ℚ, ratZ q ∈ N := fun q ↦ hN.mem_trans (ratZ_mem_QZ q) hQZ
  constructor
  · rintro ⟨b, -, hpar, hb⟩
    obtain ⟨b₀, q₀, hlt, rfl, rfl⟩ := pair_mem_ratNegPar.1 hpar
    have hb' : dec v ≤ (b₀ : ℝ) := (dec_le_iff hv b₀).2 hb
    have hltR : (q₀ : ℝ) < -(b₀ : ℝ) := by exact_mod_cast hlt
    exact (ratZ_mem_realCut _ q₀).2 (by linarith)
  · intro hw
    obtain ⟨q, rfl⟩ := mem_QZ.1 (realCut_subset_QZ _ hw)
    have hq : (q : ℝ) < -dec v := (ratZ_mem_realCut _ q).1 hw
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show dec v < -(q : ℝ) by linarith)
    have hlt : q < -b := by
      have : (q : ℝ) < ((-b : ℚ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    exact ⟨ratZ b, hratN b, pair_mem_ratNegPar.2 ⟨b, q, hlt, rfl, rfl⟩,
      (dec_le_iff hv b).1 (le_of_lt hb1)⟩

theorem realMulCut_iff {u v w : ZFSet.{0}} (hu : IsCut N u) (hv : IsCut N v) :
    RealMulCut N ratMulPar u v w ↔ w ∈ realCut (dec u * dec v) := by
  have hratN : ∀ q : ℚ, ratZ q ∈ N := fun q ↦ hN.mem_trans (ratZ_mem_QZ q) hQZ
  constructor
  · rintro ⟨a₁, -, a₂, -, b₁, -, b₂, -, ha₁, ha₂, hb₁, hb₂, h11, h12, h21, h22⟩
    obtain ⟨a₁', b₁', q, hq11, rfl, rfl, rfl⟩ := pair_pair_mem_ratMulPar.1 h11
    obtain ⟨a₂', b₂', q', hq22, rfl, rfl, hqq'⟩ := pair_pair_mem_ratMulPar.1 h22
    obtain rfl := ratZ_injective hqq'
    obtain ⟨a₁'', b₂'', q'', hq12, ea1, eb2, eq12⟩ := pair_pair_mem_ratMulPar.1 h12
    rw [← ratZ_injective ea1, ← ratZ_injective eb2, ← ratZ_injective eq12] at hq12
    obtain ⟨a₂'', b₁'', q''', hq21, ea2, eb1, eq21⟩ := pair_pair_mem_ratMulPar.1 h21
    rw [← ratZ_injective ea2, ← ratZ_injective eb1, ← ratZ_injective eq21] at hq21
    have ha1R : (a₁' : ℝ) < dec u := (ratZ_mem_iff_lt_dec hu a₁').1 ha₁
    have ha2R : dec u ≤ (a₂' : ℝ) := (dec_le_iff hu a₂').2 ha₂
    have hb1R : (b₁' : ℝ) < dec v := (ratZ_mem_iff_lt_dec hv b₁').1 hb₁
    have hb2R : dec v ≤ (b₂' : ℝ) := (dec_le_iff hv b₂').2 hb₂
    have h11R : (q : ℝ) < (a₁' : ℝ) * (b₁' : ℝ) := by exact_mod_cast hq11
    have h12R : (q : ℝ) < (a₁' : ℝ) * (b₂' : ℝ) := by exact_mod_cast hq12
    have h21R : (q : ℝ) < (a₂' : ℝ) * (b₁' : ℝ) := by exact_mod_cast hq21
    have h22R : (q : ℝ) < (a₂' : ℝ) * (b₂' : ℝ) := by exact_mod_cast hq22
    refine (ratZ_mem_realCut _ q).2 ?_
    by_cases hy : 0 ≤ dec v
    · by_cases ha : 0 ≤ (a₁' : ℝ) <;> nlinarith
    · by_cases ha : 0 ≤ (a₂' : ℝ) <;> nlinarith
  · intro hw
    obtain ⟨q, rfl⟩ := mem_QZ.1 (realCut_subset_QZ _ hw)
    have hq : (q : ℝ) < dec u * dec v := (ratZ_mem_realCut _ q).1 hw
    set x := dec u
    set y := dec v
    set M : ℝ := |x| + |y| + 1
    have hM : 0 < M := by positivity
    set δ : ℝ := min 1 ((x * y - (q : ℝ)) / M)
    have hδ0 : 0 < δ := lt_min zero_lt_one (div_pos (sub_pos.2 hq) hM)
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδM : δ * M ≤ x * y - (q : ℝ) := by
      calc δ * M ≤ ((x * y - (q : ℝ)) / M) * M :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
        _ = x * y - (q : ℝ) := div_mul_cancel₀ _ (ne_of_gt hM)
    have hcorner : ∀ a b : ℚ, |(a : ℝ) - x| < δ → |(b : ℝ) - y| < δ → q < a * b := by
      intro a b ha hb
      have hdiff : |(a : ℝ) * (b : ℝ) - x * y| < x * y - (q : ℝ) := by
        have hid : (a : ℝ) * (b : ℝ) - x * y =
            ((a : ℝ) - x) * y + x * ((b : ℝ) - y) + ((a : ℝ) - x) * ((b : ℝ) - y) := by ring
        have htri : |(a : ℝ) * (b : ℝ) - x * y| ≤
            |(a : ℝ) - x| * |y| + |x| * |(b : ℝ) - y| + |(a : ℝ) - x| * |(b : ℝ) - y| := by
          rw [hid]
          calc |((a : ℝ) - x) * y + x * ((b : ℝ) - y) + ((a : ℝ) - x) * ((b : ℝ) - y)|
              ≤ |((a : ℝ) - x) * y + x * ((b : ℝ) - y)| + |((a : ℝ) - x) * ((b : ℝ) - y)| :=
                abs_add_le _ _
            _ ≤ |((a : ℝ) - x) * y| + |x * ((b : ℝ) - y)| + |((a : ℝ) - x) * ((b : ℝ) - y)| := by
                gcongr; exact abs_add_le _ _
            _ = |(a : ℝ) - x| * |y| + |x| * |(b : ℝ) - y| + |(a : ℝ) - x| * |(b : ℝ) - y| := by
                simp only [abs_mul]
        have hprod : |(a : ℝ) - x| * |(b : ℝ) - y| < δ * 1 := by
          nlinarith [abs_nonneg ((a : ℝ) - x), abs_nonneg ((b : ℝ) - y)]
        have h1 : |(a : ℝ) - x| * |y| ≤ δ * |y| :=
          mul_le_mul_of_nonneg_right ha.le (abs_nonneg y)
        have h2 : |x| * |(b : ℝ) - y| ≤ |x| * δ :=
          mul_le_mul_of_nonneg_left hb.le (abs_nonneg x)
        have hsum : δ * |y| + |x| * δ + δ * 1 = δ * M := by simp only [M]; ring
        linarith
      have hltR : (q : ℝ) < ((a * b : ℚ) : ℝ) := by
        have := (abs_lt.1 hdiff).1
        push_cast
        linarith
      exact_mod_cast hltR
    obtain ⟨a₁, ha₁1, ha₁2⟩ := exists_rat_btwn (show x - δ < x by linarith)
    obtain ⟨a₂, ha₂1, ha₂2⟩ := exists_rat_btwn (show x < x + δ by linarith)
    obtain ⟨b₁, hb₁1, hb₁2⟩ := exists_rat_btwn (show y - δ < y by linarith)
    obtain ⟨b₂, hb₂1, hb₂2⟩ := exists_rat_btwn (show y < y + δ by linarith)
    have ha₁d : |(a₁ : ℝ) - x| < δ := abs_lt.2 ⟨by linarith, by linarith⟩
    have ha₂d : |(a₂ : ℝ) - x| < δ := abs_lt.2 ⟨by linarith, by linarith⟩
    have hb₁d : |(b₁ : ℝ) - y| < δ := abs_lt.2 ⟨by linarith, by linarith⟩
    have hb₂d : |(b₂ : ℝ) - y| < δ := abs_lt.2 ⟨by linarith, by linarith⟩
    refine ⟨ratZ a₁, hratN a₁, ratZ a₂, hratN a₂, ratZ b₁, hratN b₁, ratZ b₂, hratN b₂,
      (ratZ_mem_iff_lt_dec hu a₁).2 ha₁2, (dec_le_iff hu a₂).1 ha₂1.le,
      (ratZ_mem_iff_lt_dec hv b₁).2 hb₁2, (dec_le_iff hv b₂).1 hb₂1.le,
      pair_pair_mem_ratMulPar.2 ⟨a₁, b₁, q, hcorner a₁ b₁ ha₁d hb₁d, rfl, rfl, rfl⟩,
      pair_pair_mem_ratMulPar.2 ⟨a₁, b₂, q, hcorner a₁ b₂ ha₁d hb₂d, rfl, rfl, rfl⟩,
      pair_pair_mem_ratMulPar.2 ⟨a₂, b₁, q, hcorner a₂ b₁ ha₂d hb₁d, rfl, rfl, rfl⟩,
      pair_pair_mem_ratMulPar.2 ⟨a₂, b₂, q, hcorner a₂ b₂ ha₂d hb₂d, rfl, rfl, rfl⟩⟩

theorem isRealAdd_iff {r₁ r₂ r₃ : ZFSet.{0}} (h₁ : IsCut N r₁) (h₂ : IsCut N r₂) (h₃ : r₃ ∈ N) :
    IsRealAdd N ratAddPar r₁ r₂ r₃ ↔ r₃ = realCut (dec r₁ + dec r₂) := by
  constructor
  · intro h
    ext w
    constructor
    · intro hw
      exact (realAddCut_iff hN hQZ h₁ h₂).1 ((h w (hN.mem_trans hw h₃)).1 hw)
    · intro hw
      exact (h w (hN.mem_trans (realCut_subset_QZ _ hw) hQZ)).2
        ((realAddCut_iff hN hQZ h₁ h₂).2 hw)
  · rintro rfl w _
    exact (realAddCut_iff hN hQZ h₁ h₂).symm

theorem isRealNeg_iff {r₂ r₃ : ZFSet.{0}} (h₂ : IsCut N r₂) (h₃ : r₃ ∈ N) :
    IsRealNeg N ratNegPar r₂ r₃ ↔ r₃ = realCut (-dec r₂) := by
  constructor
  · intro h
    ext w
    constructor
    · intro hw
      exact (realNegCut_iff hN hQZ h₂).1 ((h w (hN.mem_trans hw h₃)).1 hw)
    · intro hw
      exact (h w (hN.mem_trans (realCut_subset_QZ _ hw) hQZ)).2
        ((realNegCut_iff hN hQZ h₂).2 hw)
  · rintro rfl w _
    exact (realNegCut_iff hN hQZ h₂).symm

theorem isRealMul_iff {r₁ r₂ r₃ : ZFSet.{0}} (h₁ : IsCut N r₁) (h₂ : IsCut N r₂) (h₃ : r₃ ∈ N) :
    IsRealMul N ratMulPar r₁ r₂ r₃ ↔ r₃ = realCut (dec r₁ * dec r₂) := by
  constructor
  · intro h
    ext w
    constructor
    · intro hw
      exact (realMulCut_iff hN hQZ h₁ h₂).1 ((h w (hN.mem_trans hw h₃)).1 hw)
    · intro hw
      exact (h w (hN.mem_trans (realCut_subset_QZ _ hw) hQZ)).2
        ((realMulCut_iff hN hQZ h₁ h₂).2 hw)
  · rintro rfl w _
    exact (realMulCut_iff hN hQZ h₁ h₂).symm

end CutLemmas

/-! ### `CpxClosed N` for Cohen's `N` -/

section Cohen

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)} (hS : CohenHull6 S) (hG : IsGenericM S G)
include hS hG

/-- The three rational-arithmetic parameters in `modelNOf S G`:
`0 ↦ ratAddPar`, `1 ↦ ratNegPar`, `2 ↦ ratMulPar`. -/
noncomputable def psArith : Fin 3 → {x // x ∈ modelNOf S G} :=
  ![⟨ratAddPar, ratAddPar_mem_modelNOf hS hG⟩,
    ⟨ratNegPar, ratNegPar_mem_modelNOf hS hG⟩,
    ⟨ratMulPar, ratMulPar_mem_modelNOf hS hG⟩]

theorem ndef_realAddCut :
    NDef (psArith hS hG) 3 fun v ↦ RealAddCut (modelNOf S G) ratAddPar (v 1) (v 2) (v 0) := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hI := insertClosed_modelNOf hG
  have h0 := empty_mem_N hG
  let ps := psArith hS hG
  refine (((NDef.mem ps (k := 5) (.inr 1) (.inr 3)).and
    ((NDef.mem ps (k := 5) (.inr 0) (.inr 4)).and
      (NDef.pair2In (ps := ps) (k := 5) hN hI h0 (.inr 1) (.inr 0) (.inr 2) (.inl 0)))).exN.exN)
    |>.of_iff fun v _ ↦ by
      simp [RealAddCut, ps, psArith]

theorem ndef_realNegCut :
    NDef (psArith hS hG) 2 fun v ↦ RealNegCut (modelNOf S G) ratNegPar (v 1) (v 0) := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  let ps := psArith hS hG
  refine (((NDef.pairIn ps (k := 3) hN (.inr 0) (.inr 1) (.inl 1)).and
    (NDef.mem ps (k := 3) (.inr 0) (.inr 2)).not).exN).of_iff fun v _ ↦ by
      simp [RealNegCut, ps, psArith]

theorem ndef_realMulCut :
    NDef (psArith hS hG) 3 fun v ↦ RealMulCut (modelNOf S G) ratMulPar (v 1) (v 2) (v 0) := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hI := insertClosed_modelNOf hG
  have h0 := empty_mem_N hG
  let ps := psArith hS hG
  refine (((NDef.mem ps (k := 7) (.inr 3) (.inr 5)).and
    ((NDef.mem ps (k := 7) (.inr 2) (.inr 5)).not.and
    ((NDef.mem ps (k := 7) (.inr 1) (.inr 6)).and
    ((NDef.mem ps (k := 7) (.inr 0) (.inr 6)).not.and
    ((NDef.pair2In (ps := ps) (k := 7) hN hI h0 (.inr 3) (.inr 1) (.inr 4) (.inl 2)).and
    ((NDef.pair2In (ps := ps) (k := 7) hN hI h0 (.inr 3) (.inr 0) (.inr 4) (.inl 2)).and
    ((NDef.pair2In (ps := ps) (k := 7) hN hI h0 (.inr 2) (.inr 1) (.inr 4) (.inl 2)).and
      (NDef.pair2In (ps := ps) (k := 7) hN hI h0 (.inr 2) (.inr 0) (.inr 4)
        (.inl 2))))))))).exN.exN.exN.exN).of_iff fun v _ ↦ by
      simp [RealMulCut, ps, psArith]

/-- Closure of Cohen's `N` under real-cut addition. -/
theorem realCut_add_mem {u v : ZFSet.{0}} (hu : IsCut (modelNOf S G) u)
    (hv : IsCut (modelNOf S G) v) :
    realCut (dec u + dec v) ∈ modelNOf S G := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hQZ := QZ_mem_modelNOf hS.toCohenHull5 hG
  have hsep := sep_mem_N hG (ndef_realAddCut hS hG) ![u, v]
    (fun i ↦ by fin_cases i <;> [exact hu.1; exact hv.1]) hQZ
  convert hsep using 1
  ext w
  rw [ZFSet.mem_sep]
  change w ∈ realCut (dec u + dec v) ↔ w ∈ QZ ∧ RealAddCut (modelNOf S G) ratAddPar u v w
  rw [realAddCut_iff hN hQZ hu hv]
  exact ⟨fun hw ↦ ⟨realCut_subset_QZ _ hw, hw⟩, fun h ↦ h.2⟩

/-- Closure of Cohen's `N` under real-cut negation. -/
theorem realCut_neg_mem {v : ZFSet.{0}} (hv : IsCut (modelNOf S G) v) :
    realCut (-dec v) ∈ modelNOf S G := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hQZ := QZ_mem_modelNOf hS.toCohenHull5 hG
  have hsep := sep_mem_N hG (ndef_realNegCut hS hG) ![v]
    (fun i ↦ by fin_cases i; exact hv.1) hQZ
  convert hsep using 1
  ext w
  rw [ZFSet.mem_sep]
  change w ∈ realCut (-dec v) ↔ w ∈ QZ ∧ RealNegCut (modelNOf S G) ratNegPar v w
  rw [realNegCut_iff hN hQZ hv]
  exact ⟨fun hw ↦ ⟨realCut_subset_QZ _ hw, hw⟩, fun h ↦ h.2⟩

/-- Closure of Cohen's `N` under real-cut multiplication (arbitrary signs). -/
theorem realCut_mul_mem {u v : ZFSet.{0}} (hu : IsCut (modelNOf S G) u)
    (hv : IsCut (modelNOf S G) v) :
    realCut (dec u * dec v) ∈ modelNOf S G := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hQZ := QZ_mem_modelNOf hS.toCohenHull5 hG
  have hsep := sep_mem_N hG (ndef_realMulCut hS hG) ![u, v]
    (fun i ↦ by fin_cases i <;> [exact hu.1; exact hv.1]) hQZ
  convert hsep using 1
  ext w
  rw [ZFSet.mem_sep]
  change w ∈ realCut (dec u * dec v) ↔ w ∈ QZ ∧ RealMulCut (modelNOf S G) ratMulPar u v w
  rw [realMulCut_iff hN hQZ hu hv]
  exact ⟨fun hw ↦ ⟨realCut_subset_QZ _ hw, hw⟩, fun h ↦ h.2⟩

/-- **`CpxClosed N`** for Cohen's `N` (any `CohenHull6` hull, any generic `G`). -/
theorem cpxClosed_modelNOf : CpxClosed (modelNOf S G) where
  hasGaussRat := hasGaussRat_modelNOf hS.toCohenHull4 hG
  add_mem := by
    intro x y hx hy
    obtain ⟨_, x₁, x₂, hx₁, hx₂, rfl⟩ := mem_CN.1 hx
    obtain ⟨_, y₁, y₂, hy₁, hy₂, rfl⟩ := mem_CN.1 hy
    simpa [cpxCut] using
      pair_mem_N' hG (realCut_add_mem hS hG hx₁ hy₁) (realCut_add_mem hS hG hx₂ hy₂)
  mul_mem := by
    intro x y hx hy
    obtain ⟨_, x₁, x₂, hx₁, hx₂, rfl⟩ := mem_CN.1 hx
    obtain ⟨_, y₁, y₂, hy₁, hy₂, rfl⟩ := mem_CN.1 hy
    have hp1 : IsCut (modelNOf S G) (realCut (dec x₁ * dec y₁)) :=
      isCut_realCut (realCut_mul_mem hS hG hx₁ hy₁)
    have hp2 : IsCut (modelNOf S G) (realCut (dec x₂ * dec y₂)) :=
      isCut_realCut (realCut_mul_mem hS hG hx₂ hy₂)
    have hnp2 : IsCut (modelNOf S G) (realCut (-dec (realCut (dec x₂ * dec y₂)))) :=
      isCut_realCut (realCut_neg_mem hS hG hp2)
    have hre : realCut (dec x₁ * dec y₁ - dec x₂ * dec y₂) ∈ modelNOf S G := by
      have h := realCut_add_mem hS hG hp1 hnp2
      simpa [sub_eq_add_neg] using h
    have hq1 : IsCut (modelNOf S G) (realCut (dec x₁ * dec y₂)) :=
      isCut_realCut (realCut_mul_mem hS hG hx₁ hy₂)
    have hq2 : IsCut (modelNOf S G) (realCut (dec x₂ * dec y₁)) :=
      isCut_realCut (realCut_mul_mem hS hG hx₂ hy₁)
    have him : realCut (dec x₁ * dec y₂ + dec x₂ * dec y₁) ∈ modelNOf S G := by
      have h := realCut_add_mem hS hG hq1 hq2
      simpa using h
    simpa [cpxCut] using pair_mem_N' hG hre him
  conj_mem := by
    intro x hx
    obtain ⟨_, x₁, x₂, hx₁, hx₂, rfl⟩ := mem_CN.1 hx
    have h1 : realCut (dec x₁) ∈ modelNOf S G := by
      rw [← eq_realCut_of_isCut hx₁]; exact hx₁.1
    simpa [cpxCut] using pair_mem_N' hG h1 (realCut_neg_mem hS hG hx₂)

end Cohen

end OnbCohen.Hilbert
