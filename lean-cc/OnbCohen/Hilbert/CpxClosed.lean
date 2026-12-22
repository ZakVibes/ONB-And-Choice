import OnbCohen.Hilbert.Sanity

/-!
# `ℂ^N` with only the complex cuts `N` really has (Stage 4, Push 30, part 2)

Audit O13 §7 and §8 item 1 (and O13b C1): `Sanity.lean`'s one-dimensional space `cpxIPS N`
assumed `∀ z : ℂ, cpxCut z ∈ N`, which no countable `N` satisfies. Here the same space is treated
under the two closure properties O13 §8.1 proposes instead:

* `CpxClosed N`: Gaussian rationals, and the cut of `x + y`, `x * y`, `conj x` for codes
  `x, y ∈ CN N`, lie in `N`;
* `CpxLimClosed N`: the cut of the limit of a shrinking sequence `C ∈ N` of nonempty sets of codes
  lies in `N`.

Main results (any transitive `N`): `isIPS_cpxIPS'`, `isSigmaHilbN_cpxIPS'`, `isONBN_cpxIPS'`
(basis `{cpxCut 1}`), and `exists_ne_vzero_cpxIPS'` (the space is not `{0}`). The old
`∀ z, cpxCut z ∈ N` hypothesis implies both properties (`cpxClosed_of_allCpx`,
`cpxLimClosed_of_allCpx`).

*Deviation from O13 §8.1:* none in the definitions (verbatim). The proofs use `cpxCut 0`,
`cpxCut 1`, `cpxCut (-x)` and `cpxCut (conj x * y)` and obtain them from the four fields, so
`Sanity.lean`'s graphs `cpxAdd`, `cpxSmul`, `cpxIp` are reused unchanged.
-/

open ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen

/-- `N` contains the Gaussian rationals and is closed under `+`, `*`, `conj` on its complex codes
(audit O13 §8.1, verbatim). -/
structure CpxClosed (N : ZFSet.{0}) : Prop where
  hasGaussRat : HasGaussRat N
  add_mem : ∀ {x y}, x ∈ CN N → y ∈ CN N → cpxCut (decC x + decC y) ∈ N
  mul_mem : ∀ {x y}, x ∈ CN N → y ∈ CN N → cpxCut (decC x * decC y) ∈ N
  conj_mem : ∀ {x}, x ∈ CN N → cpxCut (starRingEnd ℂ (decC x)) ∈ N

/-- `N` contains the cut of the limit of every shrinking sequence `C ∈ N` of nonempty sets of
complex codes (audit O13 §8.1, verbatim). -/
def CpxLimClosed (N : ZFSet.{0}) : Prop :=
  ∀ C ∈ N, IsFunOn ZFSet.omega C → (∀ n : ℕ, funApp C (natZ n) ⊆ CN N) →
    (∀ n : ℕ, ∃ x, x ∈ funApp C (natZ n)) →
    (∀ n : ℕ, funApp C (natZ (n + 1)) ⊆ funApp C (natZ n)) →
    (∀ ε : ℚ, 0 < ε → ∃ n : ℕ, ∀ x ∈ funApp C (natZ n), ∀ y ∈ funApp C (natZ n),
      ‖decC x - decC y‖ < (ε : ℝ)) →
    ∀ z : ℂ, (∀ ε : ℚ, 0 < ε → ∃ n : ℕ, ∀ x ∈ funApp C (natZ n),
      ‖decC x - z‖ < (ε : ℝ)) → cpxCut z ∈ N

section OfAll

variable {N : ZFSet.{0}} (hN : N.IsTransitive) (hAll : ∀ z : ℂ, cpxCut z ∈ N)
include hN hAll

theorem cpxClosed_of_allCpx : CpxClosed N :=
  ⟨hasGaussRat_of_allCpx hN hAll, fun _ _ ↦ hAll _, fun _ _ ↦ hAll _, fun _ ↦ hAll _⟩

end OfAll

theorem cpxLimClosed_of_allCpx {N : ZFSet.{0}} (hAll : ∀ z : ℂ, cpxCut z ∈ N) :
    CpxLimClosed N :=
  fun _ _ _ _ _ _ _ z _ ↦ hAll z

section OneDim'

variable {N : ZFSet.{0}} (hN : N.IsTransitive) (hC : CpxClosed N)
include hN hC

theorem CpxClosed.memCN {z : ℂ} (hz : cpxCut z ∈ N) : cpxCut z ∈ CN N :=
  mem_CN.2 (isCpx_cpxCut hN hz)

theorem CpxClosed.ratCN (a b : ℚ) {z : ℂ} (hz : z = (a : ℂ) + (b : ℂ) * Complex.I) :
    cpxCut z ∈ CN N := by
  rw [hz, ← cpxRatCut_eq_cpxCut]
  exact hC.hasGaussRat.mem_CN a b

theorem CpxClosed.zeroCN : cpxCut 0 ∈ CN N := hC.ratCN hN 0 0 (by simp)

theorem CpxClosed.oneCN : cpxCut 1 ∈ CN N := hC.ratCN hN 1 0 (by simp)

theorem CpxClosed.addCN {x y : ZFSet.{0}} (hx : x ∈ CN N) (hy : y ∈ CN N) :
    cpxCut (decC x + decC y) ∈ CN N := hC.memCN hN (hC.add_mem hx hy)

theorem CpxClosed.mulCN {x y : ZFSet.{0}} (hx : x ∈ CN N) (hy : y ∈ CN N) :
    cpxCut (decC x * decC y) ∈ CN N := hC.memCN hN (hC.mul_mem hx hy)

theorem CpxClosed.ipCN {x y : ZFSet.{0}} (hx : x ∈ CN N) (hy : y ∈ CN N) :
    cpxCut (starRingEnd ℂ (decC x) * decC y) ∈ CN N := by
  have h := hC.mulCN hN (hC.memCN hN (hC.conj_mem hx)) hy
  rwa [decC_cpxCut] at h

theorem CpxClosed.negCN {x : ZFSet.{0}} (hx : x ∈ CN N) : cpxCut (-decC x) ∈ CN N := by
  have h := hC.mulCN hN (hC.hasGaussRat.mem_CN (-1) 0) hx
  simpa using h

private theorem cpxAdd_fun' : IsFunOn (ZFSet.prod (CN N) (CN N)) (cpxAdd N) := by
  refine ⟨fun z hz ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨p, hp, y, _, rfl⟩ := ZFSet.mem_prod.1 (ZFSet.mem_sep.1 hz).1
    exact ⟨p, hp, y, rfl⟩
  · obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.1 ha
    refine ⟨cpxCut (decC x + decC y), ?_, fun y' hy' ↦ ?_⟩
    · exact ZFSet.mem_sep.2 ⟨ZFSet.pair_mem_prod.2
        ⟨ZFSet.pair_mem_prod.2 ⟨hx, hy⟩, hC.addCN hN hx hy⟩, x, y, rfl⟩
    · obtain ⟨_, x', y'', heq⟩ := ZFSet.mem_sep.1 hy'
      obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 heq
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 h1
      exact h2

private theorem cpxSmul_fun' : IsFunOn (ZFSet.prod (CN N) (CN N)) (cpxSmul N) := by
  refine ⟨fun z hz ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨p, hp, y, _, rfl⟩ := ZFSet.mem_prod.1 (ZFSet.mem_sep.1 hz).1
    exact ⟨p, hp, y, rfl⟩
  · obtain ⟨c, hc, x, hx, rfl⟩ := ZFSet.mem_prod.1 ha
    refine ⟨cpxCut (decC c * decC x), ?_, fun y' hy' ↦ ?_⟩
    · exact ZFSet.mem_sep.2 ⟨ZFSet.pair_mem_prod.2
        ⟨ZFSet.pair_mem_prod.2 ⟨hc, hx⟩, hC.mulCN hN hc hx⟩, c, x, rfl⟩
    · obtain ⟨_, c', x', heq⟩ := ZFSet.mem_sep.1 hy'
      obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 heq
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 h1
      exact h2

private theorem cpxIp_fun' : IsFunOn (ZFSet.prod (CN N) (CN N)) (cpxIp N) := by
  refine ⟨fun z hz ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨p, hp, y, _, rfl⟩ := ZFSet.mem_prod.1 (ZFSet.mem_sep.1 hz).1
    exact ⟨p, hp, y, rfl⟩
  · obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.1 ha
    refine ⟨cpxCut (starRingEnd ℂ (decC x) * decC y), ?_, fun y' hy' ↦ ?_⟩
    · exact ZFSet.mem_sep.2 ⟨ZFSet.pair_mem_prod.2
        ⟨ZFSet.pair_mem_prod.2 ⟨hx, hy⟩, hC.ipCN hN hx hy⟩, x, y, rfl⟩
    · obtain ⟨_, x', y'', heq⟩ := ZFSet.mem_sep.1 hy'
      obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 heq
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 h1
      exact h2

theorem vadd_cpxIPS' {x y : ZFSet.{0}} (hx : x ∈ CN N) (hy : y ∈ CN N) :
    vadd (cpxIPS N) x y = cpxCut (decC x + decC y) := by
  rw [vadd, cpxIPS, ipsAdd_packIPS]
  exact funApp_eq_of_mem (cpxAdd_fun' hN hC) (ZFSet.pair_mem_prod.2 ⟨hx, hy⟩)
    (ZFSet.mem_sep.2 ⟨ZFSet.pair_mem_prod.2
      ⟨ZFSet.pair_mem_prod.2 ⟨hx, hy⟩, hC.addCN hN hx hy⟩, x, y, rfl⟩)

theorem vsmul_cpxIPS' {c x : ZFSet.{0}} (hc : c ∈ CN N) (hx : x ∈ CN N) :
    vsmul (cpxIPS N) c x = cpxCut (decC c * decC x) := by
  rw [vsmul, cpxIPS, ipsSmul_packIPS]
  exact funApp_eq_of_mem (cpxSmul_fun' hN hC) (ZFSet.pair_mem_prod.2 ⟨hc, hx⟩)
    (ZFSet.mem_sep.2 ⟨ZFSet.pair_mem_prod.2
      ⟨ZFSet.pair_mem_prod.2 ⟨hc, hx⟩, hC.mulCN hN hc hx⟩, c, x, rfl⟩)

theorem decIp_cpxIPS' {x y : ZFSet.{0}} (hx : x ∈ CN N) (hy : y ∈ CN N) :
    decIp (cpxIPS N) x y = starRingEnd ℂ (decC x) * decC y := by
  have hvip : vip (cpxIPS N) x y = cpxCut (starRingEnd ℂ (decC x) * decC y) := by
    rw [vip, cpxIPS, ipsIp_packIPS]
    exact funApp_eq_of_mem (cpxIp_fun' hN hC) (ZFSet.pair_mem_prod.2 ⟨hx, hy⟩)
      (ZFSet.mem_sep.2 ⟨ZFSet.pair_mem_prod.2
        ⟨ZFSet.pair_mem_prod.2 ⟨hx, hy⟩, hC.ipCN hN hx hy⟩, x, y, rfl⟩)
  rw [decIp, hvip, decC_cpxCut]

theorem vzero_cpxIPS' : vzero (cpxIPS N) = cpxCut 0 := by
  have h0 : IsZeroVec (cpxIPS N) (cpxCut 0) := by
    refine ⟨by simpa [cpxIPS] using hC.zeroCN hN, fun x hx ↦ ?_⟩
    simp only [cpxIPS, ipsX_packIPS] at hx
    rw [vadd_cpxIPS' hN hC (hC.zeroCN hN) hx, decC_cpxCut, zero_add,
      ← eq_cpxCut_of_isCpx (mem_CN.1 hx)]
  have huniq : ∀ z, IsZeroVec (cpxIPS N) z → z = cpxCut 0 := by
    intro z hz
    have hzCN : z ∈ CN N := by simpa [cpxIPS] using hz.1
    have h1 := hz.2 (cpxCut 0) (by simpa [cpxIPS] using hC.zeroCN hN)
    rw [vadd_cpxIPS' hN hC hzCN (hC.zeroCN hN), decC_cpxCut, add_zero,
      ← eq_cpxCut_of_isCpx (mem_CN.1 hzCN)] at h1
    exact h1
  classical
  have hex : ∃ z, IsZeroVec (cpxIPS N) z := ⟨cpxCut 0, h0⟩
  rw [vzero, dite_eq_left hex]
  exact huniq _ hex.choose_spec

theorem distSq_cpxIPS' {x y : ZFSet.{0}} (hx : x ∈ CN N) (hy : y ∈ CN N) :
    distSq (cpxIPS N) x y = ‖decC x - decC y‖ ^ 2 := by
  have hm1 : cpxRatCut (-1) 0 ∈ CN N := hC.hasGaussRat.mem_CN (-1) 0
  have hsub : vsub (cpxIPS N) x y = cpxCut (decC x - decC y) := by
    rw [vsub, vsmul_cpxIPS' hN hC hm1 hy, vadd_cpxIPS' hN hC hx (hC.mulCN hN hm1 hy),
      decC_cpxCut, decC_cpxRatCut]
    congr 1; ring
  have hd : cpxCut (decC x - decC y) ∈ CN N := by
    have := hC.addCN hN hx (hC.negCN hN hy)
    rwa [decC_cpxCut, ← sub_eq_add_neg] at this
  rw [distSq, hsub, decIp_cpxIPS' hN hC hd hd, decC_cpxCut, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.ofReal_re]

/-- `cpxIPS N` (`ℂ^N` over itself) satisfies `IsIPS N`, for `CpxClosed N`. -/
theorem isIPS_cpxIPS' (hmem : cpxIPS N ∈ N) : IsIPS N (cpxIPS N) where
  mem_N := hmem
  is_tuple := by simp [cpxIPS]
  has_gaussRat := hC.hasGaussRat
  add_fun := by simpa [cpxIPS] using cpxAdd_fun' hN hC
  add_sub := fun _ hz ↦ by
    simp only [cpxIPS, ipsAdd_packIPS, ipsX_packIPS, cpxAdd, ZFSet.mem_sep] at hz ⊢
    exact hz.1
  smul_fun := by simpa [cpxIPS] using cpxSmul_fun' hN hC
  smul_sub := fun _ hz ↦ by
    simp only [cpxIPS, ipsSmul_packIPS, ipsX_packIPS, cpxSmul, ZFSet.mem_sep] at hz ⊢
    exact hz.1
  ip_fun := by simpa [cpxIPS] using cpxIp_fun' hN hC
  ip_sub := fun _ hz ↦ by
    simp only [cpxIPS, ipsIp_packIPS, ipsX_packIPS, cpxIp, ZFSet.mem_sep] at hz ⊢
    exact hz.1
  exists_zero := ⟨cpxCut 0, by
    refine ⟨by simpa [cpxIPS] using hC.zeroCN hN, fun x hx ↦ ?_⟩
    simp only [cpxIPS, ipsX_packIPS] at hx
    rw [vadd_cpxIPS' hN hC (hC.zeroCN hN) hx, decC_cpxCut, zero_add,
      ← eq_cpxCut_of_isCpx (mem_CN.1 hx)]⟩
  add_comm := fun x hx y hy ↦ by
    simp only [cpxIPS, ipsX_packIPS] at hx hy
    rw [vadd_cpxIPS' hN hC hx hy, vadd_cpxIPS' hN hC hy hx, add_comm]
  add_assoc := fun x hx y hy z hz ↦ by
    simp only [cpxIPS, ipsX_packIPS] at hx hy hz
    rw [vadd_cpxIPS' hN hC hx hy, vadd_cpxIPS' hN hC (hC.addCN hN hx hy) hz,
      vadd_cpxIPS' hN hC hy hz, vadd_cpxIPS' hN hC hx (hC.addCN hN hy hz),
      decC_cpxCut, decC_cpxCut, add_assoc]
  exists_neg := fun x hx ↦ by
    simp only [cpxIPS, ipsX_packIPS] at hx
    refine ⟨cpxCut (-decC x), by simpa [cpxIPS] using hC.negCN hN hx, ?_⟩
    rw [vadd_cpxIPS' hN hC hx (hC.negCN hN hx), decC_cpxCut, add_neg_cancel,
      vzero_cpxIPS' hN hC]
  one_smul := fun c hc hc1 x hx ↦ by
    simp only [cpxIPS, ipsX_packIPS] at hx
    rw [vsmul_cpxIPS' hN hC hc hx, hc1, one_mul, ← eq_cpxCut_of_isCpx (mem_CN.1 hx)]
  mul_smul := fun c₁ hc₁ c₂ hc₂ c₃ hc₃ hdec x hx ↦ by
    simp only [cpxIPS, ipsX_packIPS] at hx
    rw [vsmul_cpxIPS' hN hC hc₃ hx, vsmul_cpxIPS' hN hC hc₂ hx,
      vsmul_cpxIPS' hN hC hc₁ (hC.mulCN hN hc₂ hx), decC_cpxCut, hdec, mul_assoc]
  add_smul := fun c₁ hc₁ c₂ hc₂ c₃ hc₃ hdec x hx ↦ by
    simp only [cpxIPS, ipsX_packIPS] at hx
    rw [vsmul_cpxIPS' hN hC hc₃ hx, vsmul_cpxIPS' hN hC hc₁ hx, vsmul_cpxIPS' hN hC hc₂ hx,
      vadd_cpxIPS' hN hC (hC.mulCN hN hc₁ hx) (hC.mulCN hN hc₂ hx),
      decC_cpxCut, decC_cpxCut, hdec, add_mul]
  smul_add := fun c hc x hx y hy ↦ by
    simp only [cpxIPS, ipsX_packIPS] at hx hy
    rw [vadd_cpxIPS' hN hC hx hy, vsmul_cpxIPS' hN hC hc (hC.addCN hN hx hy),
      vsmul_cpxIPS' hN hC hc hx, vsmul_cpxIPS' hN hC hc hy,
      vadd_cpxIPS' hN hC (hC.mulCN hN hc hx) (hC.mulCN hN hc hy),
      decC_cpxCut, decC_cpxCut, decC_cpxCut, mul_add]
  ip_conj_symm := fun x hx y hy ↦ by
    simp only [cpxIPS, ipsX_packIPS] at hx hy
    rw [decIp_cpxIPS' hN hC hx hy, decIp_cpxIPS' hN hC hy hx, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  ip_add_right := fun x hx y hy z hz ↦ by
    simp only [cpxIPS, ipsX_packIPS] at hx hy hz
    rw [vadd_cpxIPS' hN hC hy hz, decIp_cpxIPS' hN hC hx (hC.addCN hN hy hz),
      decIp_cpxIPS' hN hC hx hy, decIp_cpxIPS' hN hC hx hz, decC_cpxCut, mul_add]
  ip_smul_right := fun c hc x hx y hy ↦ by
    simp only [cpxIPS, ipsX_packIPS] at hx hy
    rw [vsmul_cpxIPS' hN hC hc hy, decIp_cpxIPS' hN hC hx (hC.mulCN hN hc hy),
      decIp_cpxIPS' hN hC hx hy, decC_cpxCut]
    ring
  ip_self_nonneg := fun x hx ↦ by
    simp only [cpxIPS, ipsX_packIPS] at hx
    rw [decIp_cpxIPS' hN hC hx hx, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    positivity
  ip_self_eq_zero := fun x hx h0 ↦ by
    simp only [cpxIPS, ipsX_packIPS] at hx
    rw [decIp_cpxIPS' hN hC hx hx, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_eq_zero, sq_eq_zero_iff, norm_eq_zero] at h0
    rw [vzero_cpxIPS' hN hC, eq_cpxCut_of_isCpx (mem_CN.1 hx), h0]

/-- `cpxIPS N` satisfies BFK `σ`-completeness `IsSigmaHilbN N`, for `CpxClosed N` and
`CpxLimClosed N` (the limit's cut is supplied by `CpxLimClosed`, not by `∀ z, cpxCut z ∈ N`). -/
theorem isSigmaHilbN_cpxIPS' (hLim : CpxLimClosed N) (hmem : cpxIPS N ∈ N) :
    IsSigmaHilbN N (cpxIPS N) where
  isIPS := isIPS_cpxIPS' hN hC hmem
  complete := by
    intro C hCN hfun hsub hne hclosed hdec hdiam
    have hsub' : ∀ n : ℕ, funApp C (natZ n) ⊆ CN N := fun n ↦ by
      simpa [cpxIPS] using hsub n
    have hmono : ∀ {m n}, m ≤ n → funApp C (natZ n) ⊆ funApp C (natZ m) := by
      intro m n hle
      induction hle with
      | refl => exact fun _ h ↦ h
      | step _ ih => exact fun _ h ↦ ih (hdec _ h)
    -- diameters in decoded norms
    have hdiam' : ∀ ε : ℚ, 0 < ε → ∃ n : ℕ, ∀ x ∈ funApp C (natZ n),
        ∀ y ∈ funApp C (natZ n), ‖decC x - decC y‖ < (ε : ℝ) := by
      intro ε hε
      obtain ⟨n, hn⟩ := hdiam ε hε
      refine ⟨n, fun x hx y hy ↦ ?_⟩
      have h := hn x hx y hy
      rw [distSq_cpxIPS' hN hC (hsub' n hx) (hsub' n hy)] at h
      have hεR : (0 : ℝ) ≤ (ε : ℝ) := by exact_mod_cast hε.le
      nlinarith [norm_nonneg (decC x - decC y)]
    let u : ℕ → ZFSet.{0} := fun n ↦ (hne n).choose
    have hu : ∀ n, u n ∈ funApp C (natZ n) := fun n ↦ (hne n).choose_spec
    have huCN : ∀ n, u n ∈ CN N := fun n ↦ hsub' n (hu n)
    have hCauchy : CauchySeq (fun n ↦ decC (u n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
      have hqpos : (0 : ℚ) < q := by exact_mod_cast hq0
      obtain ⟨N₀, hN₀⟩ := hdiam' q hqpos
      refine ⟨N₀, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      exact lt_trans (hN₀ (u m) (hmono hm (hu m)) (u n) (hmono hn (hu n))) hqε
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hCauchy
    -- every element of a late `C n` is close to `z`
    have hconv : ∀ ε : ℚ, 0 < ε → ∃ n : ℕ, ∀ x ∈ funApp C (natZ n),
        ‖decC x - z‖ < (ε : ℝ) := by
      intro ε hε
      have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
      obtain ⟨n, hn⟩ := hdiam' (ε / 2) (by positivity)
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hz ((ε : ℝ) / 2) (by positivity)
      refine ⟨n, fun x hx ↦ ?_⟩
      set k := max n N₁
      have h1 := hn x hx (u k) (hmono (le_max_left n N₁) (hu k))
      have h2 : ‖decC (u k) - z‖ < (ε : ℝ) / 2 := by
        rw [← dist_eq_norm]; exact hN₁ k (le_max_right n N₁)
      have h1' : ‖decC x - decC (u k)‖ < (ε : ℝ) / 2 := by
        simpa [Rat.cast_div] using h1
      calc ‖decC x - z‖ = ‖(decC x - decC (u k)) + (decC (u k) - z)‖ := by ring_nf
        _ ≤ ‖decC x - decC (u k)‖ + ‖decC (u k) - z‖ := norm_add_le _ _
        _ < (ε : ℝ) / 2 + (ε : ℝ) / 2 := add_lt_add h1' h2
        _ = (ε : ℝ) := add_halves _
    have hzN : cpxCut z ∈ N := hLim C hCN hfun hsub' hne hdec hdiam' z hconv
    have hzCN : cpxCut z ∈ CN N := hC.memCN hN hzN
    refine ⟨cpxCut z, by simpa [cpxIPS] using hzCN, fun n ↦ ?_⟩
    refine hclosed n (cpxCut z) (by simpa [cpxIPS] using hzCN) ?_
    intro ε hε
    have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hz (ε : ℝ) hεR
    set k := max n N₁
    refine ⟨u k, hmono (le_max_left n N₁) (hu k), ?_⟩
    rw [distSq_cpxIPS' hN hC hzCN (huCN k), decC_cpxCut]
    have hdist : ‖z - decC (u k)‖ < (ε : ℝ) := by
      rw [← dist_eq_norm, dist_comm]
      exact hN₁ k (le_max_right n N₁)
    nlinarith [norm_nonneg (z - decC (u k))]

/-- `B = {cpxCut 1}` is an orthonormal basis of `cpxIPS N`, for `CpxClosed N`. -/
theorem isONBN_cpxIPS' (hB : ({cpxCut 1} : ZFSet.{0}) ∈ N) :
    IsONBN N (cpxIPS N) {cpxCut 1} where
  mem_N := hB
  subset_X := fun z hz ↦ by
    rw [ZFSet.mem_singleton] at hz
    subst hz
    simpa [cpxIPS] using hC.oneCN hN
  orthonormal := fun b hb b' hb' ↦ by
    rw [ZFSet.mem_singleton] at hb hb'
    subst hb hb'
    simp [decIp_cpxIPS' hN hC (hC.oneCN hN) (hC.oneCN hN)]
  dense_span := by
    intro x hx ε hε
    simp only [cpxIPS, ipsX_packIPS] at hx
    have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    obtain ⟨a, b, hab⟩ := exists_gaussRat_approx (decC x) hεR
    have hc : cpxRatCut a b ∈ CN N := hC.hasGaussRat.mem_CN a b
    have hab' : cpxCut ((a : ℂ) + (b : ℂ) * Complex.I) ∈ CN N := hC.ratCN hN a b rfl
    refine ⟨[(cpxRatCut a b, cpxCut 1)], ?_, ?_⟩
    · intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact ⟨hc, ⟨a, b, decC_cpxRatCut a b⟩, ZFSet.mem_singleton.2 rfl⟩
    · have hcomb : linCombN (cpxIPS N) [(cpxRatCut a b, cpxCut 1)] =
          cpxCut ((a : ℂ) + (b : ℂ) * Complex.I) := by
        rw [linCombN, linCombN, vzero_cpxIPS' hN hC,
          vsmul_cpxIPS' hN hC hc (hC.oneCN hN),
          vadd_cpxIPS' hN hC (hC.mulCN hN hc (hC.oneCN hN)) (hC.zeroCN hN),
          decC_cpxCut, decC_cpxCut, decC_cpxCut, decC_cpxRatCut, mul_one, add_zero]
      rw [hcomb, distSq_cpxIPS' hN hC hx hab', decC_cpxCut]
      nlinarith [norm_nonneg (decC x - ((a : ℂ) + (b : ℂ) * Complex.I))]

/-- `cpxIPS N` is not the zero space: `cpxCut 1 ≠ 0` in it. -/
theorem exists_ne_vzero_cpxIPS' :
    ∃ x ∈ ipsX (cpxIPS N), x ≠ vzero (cpxIPS N) := by
  refine ⟨cpxCut 1, by simpa [cpxIPS] using hC.oneCN hN, ?_⟩
  rw [vzero_cpxIPS' hN hC]
  intro h
  have := congrArg decC h
  simp at this

end OneDim'

end OnbCohen.Hilbert
