import OnbCohen.Hilbert.Completion

/-!
# Sanity instances for `IsSigmaHilbN` and `IsONBN` (Stage 4, Push 23)

Design `stage4-design.md` §2 (non-vacuity). We verify that the shallow predicates `IsIPS`,
`IsSigmaHilbN`, and `IsONBN` are non-vacuous by exhibiting two spaces:

1. **The trivial 0-dimensional space `trivialIPS N`** (`X = {∅}`): satisfies `IsSigmaHilbN` in
   **any** transitive set `N` containing `trivialIPS N` and all Gaussian rational codes
   (`HasGaussRat N`), with `B = ∅` as an orthonormal basis (`isONBN_trivialIPS`).
2. **The 1-dimensional space `cpxIPS N`** (`X = CN N`, i.e. `ℂ^N` over itself): satisfies
   `IsSigmaHilbN` in any transitive set `N` containing `cpxIPS N` and all complex cuts
   `cpxCut z` (`z : ℂ`), with `B = {cpxCut 1}` as an orthonormal basis (`isONBN_cpxIPS`).
3. **A concrete transitive witness `powTower 18`** (18-fold powerset of `ZFSet.omega`) containing
   both spaces and their orthonormal bases (`exists_trivial_sigmaHilbN`,
   `exists_nontrivial_sigmaHilbN`).
-/

open ZFSet Filter Topology

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen

/-! ### Sanity instance 1: the trivial space `({∅}, …)` with `B = ∅` -/

/-- Addition graph on `{∅}`. -/
def trivialAdd : ZFSet.{0} :=
  {ZFSet.pair (ZFSet.pair ∅ ∅) ∅}

/-- Scalar multiplication graph `CN N × {∅} → {∅}`. -/
noncomputable def trivialSmul (N : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.prod (ZFSet.prod (CN N) {∅}) {∅}

/-- Inner product graph `{∅} × {∅} → {cpxRatCut 0 0}`. -/
noncomputable def trivialIp : ZFSet.{0} :=
  {ZFSet.pair (ZFSet.pair ∅ ∅) (cpxRatCut 0 0)}

/-- The trivial 0-dimensional inner product space `({∅}, …)` in `N`. -/
noncomputable def trivialIPS (N : ZFSet.{0}) : ZFSet.{0} :=
  packIPS {∅} trivialAdd (trivialSmul N) trivialIp

section Trivial

variable {N : ZFSet.{0}}

private theorem trivialAdd_fun :
    IsFunOn (ZFSet.prod {∅} {∅}) trivialAdd := by
  refine ⟨fun z hz ↦ ?_, fun a ha ↦ ?_⟩
  · rw [trivialAdd, ZFSet.mem_singleton] at hz
    exact ⟨ZFSet.pair ∅ ∅, ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_singleton.2 rfl,
      ZFSet.mem_singleton.2 rfl⟩, ∅, hz⟩
  · obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.1 ha
    rw [ZFSet.mem_singleton] at hx hy
    subst hx hy
    refine ⟨∅, by simp [trivialAdd], fun y' hy' ↦ ?_⟩
    rw [trivialAdd, ZFSet.mem_singleton] at hy'
    exact (ZFSet.pair_inj.1 hy').2

private theorem trivialSmul_fun :
    IsFunOn (ZFSet.prod (CN N) {∅}) (trivialSmul N) := by
  refine ⟨fun z hz ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨p, hp, y, _, rfl⟩ := ZFSet.mem_prod.1 hz
    exact ⟨p, hp, y, rfl⟩
  · refine ⟨∅, ZFSet.pair_mem_prod.2 ⟨ha, ZFSet.mem_singleton.2 rfl⟩, fun y' hy' ↦ ?_⟩
    exact ZFSet.mem_singleton.1 (ZFSet.pair_mem_prod.1 hy').2

private theorem trivialIp_fun :
    IsFunOn (ZFSet.prod {∅} {∅}) trivialIp := by
  refine ⟨fun z hz ↦ ?_, fun a ha ↦ ?_⟩
  · rw [trivialIp, ZFSet.mem_singleton] at hz
    exact ⟨ZFSet.pair ∅ ∅, ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_singleton.2 rfl,
      ZFSet.mem_singleton.2 rfl⟩, cpxRatCut 0 0, hz⟩
  · obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.1 ha
    rw [ZFSet.mem_singleton] at hx hy
    subst hx hy
    refine ⟨cpxRatCut 0 0, by simp [trivialIp], fun y' hy' ↦ ?_⟩
    rw [trivialIp, ZFSet.mem_singleton] at hy'
    exact (ZFSet.pair_inj.1 hy').2

@[simp] theorem vadd_trivial : vadd (trivialIPS N) ∅ ∅ = ∅ := by
  rw [vadd, trivialIPS, ipsAdd_packIPS]
  exact funApp_eq_of_mem trivialAdd_fun
    (ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_singleton.2 rfl, ZFSet.mem_singleton.2 rfl⟩)
    (by simp [trivialAdd])

@[simp] theorem vsmul_trivial {c : ZFSet.{0}} (hc : c ∈ CN N) :
    vsmul (trivialIPS N) c ∅ = ∅ := by
  rw [vsmul, trivialIPS, ipsSmul_packIPS]
  exact funApp_eq_of_mem trivialSmul_fun
    (ZFSet.pair_mem_prod.2 ⟨hc, ZFSet.mem_singleton.2 rfl⟩)
    (ZFSet.pair_mem_prod.2 ⟨ZFSet.pair_mem_prod.2 ⟨hc, ZFSet.mem_singleton.2 rfl⟩,
      ZFSet.mem_singleton.2 rfl⟩)

@[simp] theorem vip_trivial : vip (trivialIPS N) ∅ ∅ = cpxRatCut 0 0 := by
  rw [vip, trivialIPS, ipsIp_packIPS]
  exact funApp_eq_of_mem trivialIp_fun
    (ZFSet.pair_mem_prod.2 ⟨ZFSet.mem_singleton.2 rfl, ZFSet.mem_singleton.2 rfl⟩)
    (by simp [trivialIp])

@[simp] theorem decIp_trivial : decIp (trivialIPS N) ∅ ∅ = 0 := by
  simp [decIp]

private theorem isZeroVec_trivial : IsZeroVec (trivialIPS N) ∅ := by
  refine ⟨by simp [trivialIPS], fun x hx ↦ ?_⟩
  simp only [trivialIPS, ipsX_packIPS, ZFSet.mem_singleton] at hx
  subst hx
  exact vadd_trivial

private theorem vzero_trivial : vzero (trivialIPS N) = ∅ := by
  have huniq : ∀ z, IsZeroVec (trivialIPS N) z → z = ∅ := fun z hz ↦
    ZFSet.mem_singleton.1 (by simpa [trivialIPS] using hz.1)
  classical
  have hex : ∃ z, IsZeroVec (trivialIPS N) z := ⟨∅, isZeroVec_trivial⟩
  rw [vzero, dite_eq_left hex]
  exact huniq _ hex.choose_spec

/-- The trivial space `({∅}, …)` satisfies `IsIPS N` whenever `trivialIPS N ∈ N` and
`HasGaussRat N`. -/
theorem isIPS_trivialIPS (hmem : trivialIPS N ∈ N) (hG : HasGaussRat N) :
    IsIPS N (trivialIPS N) where
  mem_N := hmem
  is_tuple := by simp [trivialIPS]
  has_gaussRat := hG
  add_fun := by simpa [trivialIPS] using trivialAdd_fun
  add_sub := by
    intro z hz
    simp only [trivialIPS, ipsAdd_packIPS, ipsX_packIPS, trivialAdd, ZFSet.mem_singleton] at hz ⊢
    rw [hz]
    exact ZFSet.pair_mem_prod.2 ⟨ZFSet.pair_mem_prod.2
      ⟨ZFSet.mem_singleton.2 rfl, ZFSet.mem_singleton.2 rfl⟩, ZFSet.mem_singleton.2 rfl⟩
  smul_fun := by simpa [trivialIPS] using trivialSmul_fun (N := N)
  smul_sub := by simp [trivialIPS, trivialSmul]
  ip_fun := by simpa [trivialIPS] using trivialIp_fun
  ip_sub := by
    intro z hz
    simp only [trivialIPS, ipsIp_packIPS, ipsX_packIPS, trivialIp, ZFSet.mem_singleton] at hz ⊢
    rw [hz]
    exact ZFSet.pair_mem_prod.2 ⟨ZFSet.pair_mem_prod.2
      ⟨ZFSet.mem_singleton.2 rfl, ZFSet.mem_singleton.2 rfl⟩, hG.mem_CN 0 0⟩
  exists_zero := ⟨∅, isZeroVec_trivial⟩
  add_comm := by
    intro x hx y hy
    simp only [trivialIPS, ipsX_packIPS, ZFSet.mem_singleton] at hx hy
    subst hx hy; rfl
  add_assoc := by
    intro x hx y hy z hz
    simp only [trivialIPS, ipsX_packIPS, ZFSet.mem_singleton] at hx hy hz
    subst hx hy hz; simp
  exists_neg := by
    intro x hx
    simp only [trivialIPS, ipsX_packIPS, ZFSet.mem_singleton] at hx
    subst hx
    exact ⟨∅, by simp [trivialIPS], by rw [vadd_trivial, vzero_trivial]⟩
  one_smul := by
    intro c hc _ x hx
    simp only [trivialIPS, ipsX_packIPS, ZFSet.mem_singleton] at hx
    subst hx; exact vsmul_trivial hc
  mul_smul := by
    intro c₁ hc₁ c₂ hc₂ c₃ hc₃ _ x hx
    simp only [trivialIPS, ipsX_packIPS, ZFSet.mem_singleton] at hx
    subst hx; simp [vsmul_trivial hc₁, vsmul_trivial hc₂, vsmul_trivial hc₃]
  add_smul := by
    intro c₁ hc₁ c₂ hc₂ c₃ hc₃ _ x hx
    simp only [trivialIPS, ipsX_packIPS, ZFSet.mem_singleton] at hx
    subst hx; simp [vsmul_trivial hc₁, vsmul_trivial hc₂, vsmul_trivial hc₃]
  smul_add := by
    intro c hc x hx y hy
    simp only [trivialIPS, ipsX_packIPS, ZFSet.mem_singleton] at hx hy
    subst hx hy; simp [vsmul_trivial hc]
  ip_conj_symm := by
    intro x hx y hy
    simp only [trivialIPS, ipsX_packIPS, ZFSet.mem_singleton] at hx hy
    subst hx hy; simp
  ip_add_right := by
    intro x hx y hy z hz
    simp only [trivialIPS, ipsX_packIPS, ZFSet.mem_singleton] at hx hy hz
    subst hx hy hz; simp
  ip_smul_right := by
    intro c hc x hx y hy
    simp only [trivialIPS, ipsX_packIPS, ZFSet.mem_singleton] at hx hy
    subst hx hy; simp [vsmul_trivial hc]
  ip_self_nonneg := by
    intro x hx
    simp only [trivialIPS, ipsX_packIPS, ZFSet.mem_singleton] at hx
    subst hx; simp
  ip_self_eq_zero := by
    intro x hx _
    simp only [trivialIPS, ipsX_packIPS, ZFSet.mem_singleton] at hx
    subst hx
    exact vzero_trivial.symm

/-- The trivial space `({∅}, …)` satisfies `IsSigmaHilbN N`. -/
theorem isSigmaHilbN_trivialIPS (hmem : trivialIPS N ∈ N) (hG : HasGaussRat N) :
    IsSigmaHilbN N (trivialIPS N) where
  isIPS := isIPS_trivialIPS hmem hG
  complete := by
    intro C _ _ hsub hne _ _ _
    refine ⟨∅, by simp [trivialIPS], fun n ↦ ?_⟩
    obtain ⟨x, hx⟩ := hne n
    have hx0 : x = ∅ := ZFSet.mem_singleton.1 (by simpa [trivialIPS] using hsub n hx)
    exact hx0 ▸ hx

/-- `B = ∅` is an orthonormal basis of `trivialIPS N` in any transitive `N` containing it. -/
theorem isONBN_trivialIPS (hN : N.IsTransitive) (hmem : trivialIPS N ∈ N) (hG : HasGaussRat N) :
    IsONBN N (trivialIPS N) ∅ where
  mem_N := by
    have hX : ({∅} : ZFSet.{0}) ∈ N := (mem_of_pair_mem_N hN hmem).1
    exact hN.mem_trans (ZFSet.mem_singleton.2 rfl) hX
  subset_X := fun _ h ↦ absurd h (ZFSet.notMem_empty _)
  orthonormal := fun _ hb ↦ absurd hb (ZFSet.notMem_empty _)
  dense_span := by
    intro x hx ε hε
    have hh := isIPS_trivialIPS hmem hG
    simp only [trivialIPS, ipsX_packIPS, ZFSet.mem_singleton] at hx
    subst hx
    refine ⟨[], fun _ hp ↦ absurd hp List.not_mem_nil, ?_⟩
    rw [linCombN, vzero_trivial, hh.distSq_self (by simp [trivialIPS])]
    positivity

end Trivial

/-! ### Sanity instance 2: the 1-dimensional space `ℂ^N` with `B = {1}` -/

/-- Addition graph on `CN N` decoding to `z₁ + z₂`. -/
noncomputable def cpxAdd (N : ZFSet.{0}) : ZFSet.{0} :=
  (ZFSet.prod (ZFSet.prod (CN N) (CN N)) (CN N)).sep fun z ↦
    ∃ x y, z = ZFSet.pair (ZFSet.pair x y) (cpxCut (decC x + decC y))

/-- Scalar multiplication graph on `CN N × CN N` decoding to `c * z`. -/
noncomputable def cpxSmul (N : ZFSet.{0}) : ZFSet.{0} :=
  (ZFSet.prod (ZFSet.prod (CN N) (CN N)) (CN N)).sep fun z ↦
    ∃ c x, z = ZFSet.pair (ZFSet.pair c x) (cpxCut (decC c * decC x))

/-- Inner product graph on `CN N × CN N` decoding to `conj x * y` (linear in the 2nd slot). -/
noncomputable def cpxIp (N : ZFSet.{0}) : ZFSet.{0} :=
  (ZFSet.prod (ZFSet.prod (CN N) (CN N)) (CN N)).sep fun z ↦
    ∃ x y, z = ZFSet.pair (ZFSet.pair x y) (cpxCut (starRingEnd ℂ (decC x) * decC y))

/-- The 1-dimensional Hilbert space `ℂ^N` over itself. -/
noncomputable def cpxIPS (N : ZFSet.{0}) : ZFSet.{0} :=
  packIPS (CN N) (cpxAdd N) (cpxSmul N) (cpxIp N)

section OneDim

variable {N : ZFSet.{0}} (hN : N.IsTransitive) (hAll : ∀ z : ℂ, cpxCut z ∈ N)
include hN hAll

theorem cpxCut_mem_CN (z : ℂ) : cpxCut z ∈ CN N :=
  mem_CN.2 (isCpx_cpxCut hN (hAll z))

theorem hasGaussRat_of_allCpx : HasGaussRat N := by
  intro a b
  rw [cpxRatCut_eq_cpxCut]
  exact isCpx_cpxCut hN (hAll _)

private theorem cpxAdd_fun :
    IsFunOn (ZFSet.prod (CN N) (CN N)) (cpxAdd N) := by
  refine ⟨fun z hz ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨p, hp, y, _, rfl⟩ := ZFSet.mem_prod.1 (ZFSet.mem_sep.1 hz).1
    exact ⟨p, hp, y, rfl⟩
  · obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.1 ha
    refine ⟨cpxCut (decC x + decC y), ?_, fun y' hy' ↦ ?_⟩
    · exact ZFSet.mem_sep.2 ⟨ZFSet.pair_mem_prod.2
        ⟨ZFSet.pair_mem_prod.2 ⟨hx, hy⟩, cpxCut_mem_CN hN hAll _⟩, x, y, rfl⟩
    · obtain ⟨_, x', y'', heq⟩ := ZFSet.mem_sep.1 hy'
      obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 heq
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 h1
      exact h2

private theorem cpxSmul_fun :
    IsFunOn (ZFSet.prod (CN N) (CN N)) (cpxSmul N) := by
  refine ⟨fun z hz ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨p, hp, y, _, rfl⟩ := ZFSet.mem_prod.1 (ZFSet.mem_sep.1 hz).1
    exact ⟨p, hp, y, rfl⟩
  · obtain ⟨c, hc, x, hx, rfl⟩ := ZFSet.mem_prod.1 ha
    refine ⟨cpxCut (decC c * decC x), ?_, fun y' hy' ↦ ?_⟩
    · exact ZFSet.mem_sep.2 ⟨ZFSet.pair_mem_prod.2
        ⟨ZFSet.pair_mem_prod.2 ⟨hc, hx⟩, cpxCut_mem_CN hN hAll _⟩, c, x, rfl⟩
    · obtain ⟨_, c', x', heq⟩ := ZFSet.mem_sep.1 hy'
      obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 heq
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 h1
      exact h2

private theorem cpxIp_fun :
    IsFunOn (ZFSet.prod (CN N) (CN N)) (cpxIp N) := by
  refine ⟨fun z hz ↦ ?_, fun a ha ↦ ?_⟩
  · obtain ⟨p, hp, y, _, rfl⟩ := ZFSet.mem_prod.1 (ZFSet.mem_sep.1 hz).1
    exact ⟨p, hp, y, rfl⟩
  · obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.1 ha
    refine ⟨cpxCut (starRingEnd ℂ (decC x) * decC y), ?_, fun y' hy' ↦ ?_⟩
    · exact ZFSet.mem_sep.2 ⟨ZFSet.pair_mem_prod.2
        ⟨ZFSet.pair_mem_prod.2 ⟨hx, hy⟩, cpxCut_mem_CN hN hAll _⟩, x, y, rfl⟩
    · obtain ⟨_, x', y'', heq⟩ := ZFSet.mem_sep.1 hy'
      obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 heq
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 h1
      exact h2

private theorem vadd_cpxIPS {x y : ZFSet.{0}} (hx : x ∈ CN N) (hy : y ∈ CN N) :
    vadd (cpxIPS N) x y = cpxCut (decC x + decC y) := by
  rw [vadd, cpxIPS, ipsAdd_packIPS]
  exact funApp_eq_of_mem (cpxAdd_fun hN hAll) (ZFSet.pair_mem_prod.2 ⟨hx, hy⟩)
    (ZFSet.mem_sep.2 ⟨ZFSet.pair_mem_prod.2
      ⟨ZFSet.pair_mem_prod.2 ⟨hx, hy⟩, cpxCut_mem_CN hN hAll _⟩, x, y, rfl⟩)

private theorem vsmul_cpxIPS {c x : ZFSet.{0}} (hc : c ∈ CN N) (hx : x ∈ CN N) :
    vsmul (cpxIPS N) c x = cpxCut (decC c * decC x) := by
  rw [vsmul, cpxIPS, ipsSmul_packIPS]
  exact funApp_eq_of_mem (cpxSmul_fun hN hAll) (ZFSet.pair_mem_prod.2 ⟨hc, hx⟩)
    (ZFSet.mem_sep.2 ⟨ZFSet.pair_mem_prod.2
      ⟨ZFSet.pair_mem_prod.2 ⟨hc, hx⟩, cpxCut_mem_CN hN hAll _⟩, c, x, rfl⟩)

private theorem decIp_cpxIPS {x y : ZFSet.{0}} (hx : x ∈ CN N) (hy : y ∈ CN N) :
    decIp (cpxIPS N) x y = starRingEnd ℂ (decC x) * decC y := by
  have hvip : vip (cpxIPS N) x y = cpxCut (starRingEnd ℂ (decC x) * decC y) := by
    rw [vip, cpxIPS, ipsIp_packIPS]
    exact funApp_eq_of_mem (cpxIp_fun hN hAll) (ZFSet.pair_mem_prod.2 ⟨hx, hy⟩)
      (ZFSet.mem_sep.2 ⟨ZFSet.pair_mem_prod.2
        ⟨ZFSet.pair_mem_prod.2 ⟨hx, hy⟩, cpxCut_mem_CN hN hAll _⟩, x, y, rfl⟩)
  rw [decIp, hvip, decC_cpxCut]

private theorem vzero_cpxIPS : vzero (cpxIPS N) = cpxCut 0 := by
  have h0 : IsZeroVec (cpxIPS N) (cpxCut 0) := by
    refine ⟨by simpa [cpxIPS] using cpxCut_mem_CN hN hAll 0, fun x hx ↦ ?_⟩
    simp only [cpxIPS, ipsX_packIPS] at hx
    rw [vadd_cpxIPS hN hAll (cpxCut_mem_CN hN hAll 0) hx, decC_cpxCut, zero_add,
      ← eq_cpxCut_of_isCpx (mem_CN.1 hx)]
  have huniq : ∀ z, IsZeroVec (cpxIPS N) z → z = cpxCut 0 := by
    intro z hz
    have hzCN : z ∈ CN N := by simpa [cpxIPS] using hz.1
    have h1 := hz.2 (cpxCut 0) (by simpa [cpxIPS] using cpxCut_mem_CN hN hAll 0)
    rw [vadd_cpxIPS hN hAll hzCN (cpxCut_mem_CN hN hAll 0), decC_cpxCut, add_zero,
      ← eq_cpxCut_of_isCpx (mem_CN.1 hzCN)] at h1
    exact h1
  classical
  have hex : ∃ z, IsZeroVec (cpxIPS N) z := ⟨cpxCut 0, h0⟩
  rw [vzero, dite_eq_left hex]
  exact huniq _ hex.choose_spec

private theorem distSq_cpxIPS {x y : ZFSet.{0}} (hx : x ∈ CN N) (hy : y ∈ CN N) :
    distSq (cpxIPS N) x y = ‖decC x - decC y‖ ^ 2 := by
  have hm1 : cpxRatCut (-1) 0 ∈ CN N := (hasGaussRat_of_allCpx hN hAll).mem_CN (-1) 0
  have hsub : vsub (cpxIPS N) x y = cpxCut (decC x - decC y) := by
    rw [vsub, vsmul_cpxIPS hN hAll hm1 hy, vadd_cpxIPS hN hAll hx (cpxCut_mem_CN hN hAll _),
      decC_cpxCut, decC_cpxRatCut]
    congr 1; ring
  rw [distSq, hsub, decIp_cpxIPS hN hAll (cpxCut_mem_CN hN hAll _) (cpxCut_mem_CN hN hAll _),
    decC_cpxCut, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- `cpxIPS N` (`ℂ^N` over itself) satisfies `IsIPS N`. -/
theorem isIPS_cpxIPS (hmem : cpxIPS N ∈ N) : IsIPS N (cpxIPS N) where
  mem_N := hmem
  is_tuple := by simp [cpxIPS]
  has_gaussRat := hasGaussRat_of_allCpx hN hAll
  add_fun := by simpa [cpxIPS] using cpxAdd_fun hN hAll
  add_sub := fun _ hz ↦ by
    simp only [cpxIPS, ipsAdd_packIPS, ipsX_packIPS, cpxAdd, ZFSet.mem_sep] at hz ⊢
    exact hz.1
  smul_fun := by simpa [cpxIPS] using cpxSmul_fun hN hAll
  smul_sub := fun _ hz ↦ by
    simp only [cpxIPS, ipsSmul_packIPS, ipsX_packIPS, cpxSmul, ZFSet.mem_sep] at hz ⊢
    exact hz.1
  ip_fun := by simpa [cpxIPS] using cpxIp_fun hN hAll
  ip_sub := fun _ hz ↦ by
    simp only [cpxIPS, ipsIp_packIPS, ipsX_packIPS, cpxIp, ZFSet.mem_sep] at hz ⊢
    exact hz.1
  exists_zero := ⟨cpxCut 0, by
    refine ⟨by simpa [cpxIPS] using cpxCut_mem_CN hN hAll 0, fun x hx ↦ ?_⟩
    simp only [cpxIPS, ipsX_packIPS] at hx
    rw [vadd_cpxIPS hN hAll (cpxCut_mem_CN hN hAll 0) hx, decC_cpxCut, zero_add,
      ← eq_cpxCut_of_isCpx (mem_CN.1 hx)]⟩
  add_comm := fun x hx y hy ↦ by
    simp only [cpxIPS, ipsX_packIPS] at hx hy
    rw [vadd_cpxIPS hN hAll hx hy, vadd_cpxIPS hN hAll hy hx, add_comm]
  add_assoc := fun x hx y hy z hz ↦ by
    simp only [cpxIPS, ipsX_packIPS] at hx hy hz
    rw [vadd_cpxIPS hN hAll hx hy, vadd_cpxIPS hN hAll (cpxCut_mem_CN hN hAll _) hz,
      vadd_cpxIPS hN hAll hy hz, vadd_cpxIPS hN hAll hx (cpxCut_mem_CN hN hAll _),
      decC_cpxCut, decC_cpxCut, add_assoc]
  exists_neg := fun x hx ↦ by
    simp only [cpxIPS, ipsX_packIPS] at hx
    refine ⟨cpxCut (-decC x), by simpa [cpxIPS] using cpxCut_mem_CN hN hAll _, ?_⟩
    rw [vadd_cpxIPS hN hAll hx (cpxCut_mem_CN hN hAll _), decC_cpxCut, add_neg_cancel,
      vzero_cpxIPS hN hAll]
  one_smul := fun c hc hc1 x hx ↦ by
    simp only [cpxIPS, ipsX_packIPS] at hx
    rw [vsmul_cpxIPS hN hAll hc hx, hc1, one_mul, ← eq_cpxCut_of_isCpx (mem_CN.1 hx)]
  mul_smul := fun c₁ hc₁ c₂ hc₂ c₃ hc₃ hdec x hx ↦ by
    simp only [cpxIPS, ipsX_packIPS] at hx
    rw [vsmul_cpxIPS hN hAll hc₃ hx, vsmul_cpxIPS hN hAll hc₂ hx,
      vsmul_cpxIPS hN hAll hc₁ (cpxCut_mem_CN hN hAll _), decC_cpxCut, hdec, mul_assoc]
  add_smul := fun c₁ hc₁ c₂ hc₂ c₃ hc₃ hdec x hx ↦ by
    simp only [cpxIPS, ipsX_packIPS] at hx
    rw [vsmul_cpxIPS hN hAll hc₃ hx, vsmul_cpxIPS hN hAll hc₁ hx, vsmul_cpxIPS hN hAll hc₂ hx,
      vadd_cpxIPS hN hAll (cpxCut_mem_CN hN hAll _) (cpxCut_mem_CN hN hAll _),
      decC_cpxCut, decC_cpxCut, hdec, add_mul]
  smul_add := fun c hc x hx y hy ↦ by
    simp only [cpxIPS, ipsX_packIPS] at hx hy
    rw [vadd_cpxIPS hN hAll hx hy, vsmul_cpxIPS hN hAll hc (cpxCut_mem_CN hN hAll _),
      vsmul_cpxIPS hN hAll hc hx, vsmul_cpxIPS hN hAll hc hy,
      vadd_cpxIPS hN hAll (cpxCut_mem_CN hN hAll _) (cpxCut_mem_CN hN hAll _),
      decC_cpxCut, decC_cpxCut, decC_cpxCut, mul_add]
  ip_conj_symm := fun x hx y hy ↦ by
    simp only [cpxIPS, ipsX_packIPS] at hx hy
    rw [decIp_cpxIPS hN hAll hx hy, decIp_cpxIPS hN hAll hy hx, map_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
  ip_add_right := fun x hx y hy z hz ↦ by
    simp only [cpxIPS, ipsX_packIPS] at hx hy hz
    rw [vadd_cpxIPS hN hAll hy hz, decIp_cpxIPS hN hAll hx (cpxCut_mem_CN hN hAll _),
      decIp_cpxIPS hN hAll hx hy, decIp_cpxIPS hN hAll hx hz, decC_cpxCut, mul_add]
  ip_smul_right := fun c hc x hx y hy ↦ by
    simp only [cpxIPS, ipsX_packIPS] at hx hy
    rw [vsmul_cpxIPS hN hAll hc hy, decIp_cpxIPS hN hAll hx (cpxCut_mem_CN hN hAll _),
      decIp_cpxIPS hN hAll hx hy, decC_cpxCut]
    ring
  ip_self_nonneg := fun x hx ↦ by
    simp only [cpxIPS, ipsX_packIPS] at hx
    rw [decIp_cpxIPS hN hAll hx hx, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    positivity
  ip_self_eq_zero := fun x hx h0 ↦ by
    simp only [cpxIPS, ipsX_packIPS] at hx
    rw [decIp_cpxIPS hN hAll hx hx, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_eq_zero, sq_eq_zero_iff, norm_eq_zero] at h0
    rw [vzero_cpxIPS hN hAll, eq_cpxCut_of_isCpx (mem_CN.1 hx), h0]

/-- `cpxIPS N` (`ℂ^N`) satisfies BFK `σ`-completeness `IsSigmaHilbN N`. -/
theorem isSigmaHilbN_cpxIPS (hmem : cpxIPS N ∈ N) : IsSigmaHilbN N (cpxIPS N) where
  isIPS := isIPS_cpxIPS hN hAll hmem
  complete := by
    intro C _ _ hsub hne hclosed hdec hdiam
    have hmono : ∀ {m n}, m ≤ n → funApp C (natZ n) ⊆ funApp C (natZ m) := by
      intro m n hle
      induction hle with
      | refl => exact fun _ h ↦ h
      | step _ ih => exact fun _ h ↦ ih (hdec _ h)
    let u : ℕ → ZFSet.{0} := fun n ↦ (hne n).choose
    have hu : ∀ n, u n ∈ funApp C (natZ n) := fun n ↦ (hne n).choose_spec
    have huCN : ∀ n, u n ∈ CN N := fun n ↦ by simpa [cpxIPS] using hsub n (hu n)
    have hCauchy : CauchySeq (fun n ↦ decC (u n)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
      have hqpos : (0 : ℚ) < q := by exact_mod_cast hq0
      obtain ⟨N₀, hN₀⟩ := hdiam q hqpos
      refine ⟨N₀, fun m hm n hn ↦ ?_⟩
      have hds := hN₀ (u m) (hmono hm (hu m)) (u n) (hmono hn (hu n))
      rw [distSq_cpxIPS hN hAll (huCN m) (huCN n)] at hds
      have hlt : ‖decC (u m) - decC (u n)‖ < (q : ℝ) := by
        nlinarith [norm_nonneg (decC (u m) - decC (u n))]
      rw [dist_eq_norm]
      exact lt_trans hlt hqε
    obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hCauchy
    refine ⟨cpxCut z, by simpa [cpxIPS] using cpxCut_mem_CN hN hAll z, fun n ↦ ?_⟩
    refine hclosed n (cpxCut z) (by simpa [cpxIPS] using cpxCut_mem_CN hN hAll z) ?_
    intro ε hε
    have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hz (ε : ℝ) hεR
    set k := max n N₁
    refine ⟨u k, hmono (le_max_left n N₁) (hu k), ?_⟩
    rw [distSq_cpxIPS hN hAll (cpxCut_mem_CN hN hAll z) (huCN k), decC_cpxCut]
    have hdist : ‖z - decC (u k)‖ < (ε : ℝ) := by
      rw [← dist_eq_norm, dist_comm]
      exact hN₁ k (le_max_right n N₁)
    nlinarith [norm_nonneg (z - decC (u k))]

/-- `B = {cpxCut 1}` is an orthonormal basis of `cpxIPS N`. -/
theorem isONBN_cpxIPS (hB : ({cpxCut 1} : ZFSet.{0}) ∈ N) :
    IsONBN N (cpxIPS N) {cpxCut 1} where
  mem_N := hB
  subset_X := fun z hz ↦ by
    rw [ZFSet.mem_singleton] at hz
    subst hz
    simpa [cpxIPS] using cpxCut_mem_CN hN hAll 1
  orthonormal := fun b hb b' hb' ↦ by
    rw [ZFSet.mem_singleton] at hb hb'
    subst hb hb'
    simp [decIp_cpxIPS hN hAll (cpxCut_mem_CN hN hAll 1) (cpxCut_mem_CN hN hAll 1)]
  dense_span := by
    intro x hx ε hε
    simp only [cpxIPS, ipsX_packIPS] at hx
    have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    obtain ⟨a, b, hab⟩ := exists_gaussRat_approx (decC x) hεR
    have hc : cpxRatCut a b ∈ CN N := (hasGaussRat_of_allCpx hN hAll).mem_CN a b
    refine ⟨[(cpxRatCut a b, cpxCut 1)], ?_, ?_⟩
    · intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact ⟨hc, ⟨a, b, decC_cpxRatCut a b⟩, ZFSet.mem_singleton.2 rfl⟩
    · have hcomb : linCombN (cpxIPS N) [(cpxRatCut a b, cpxCut 1)] =
          cpxCut ((a : ℂ) + (b : ℂ) * Complex.I) := by
        rw [linCombN, linCombN, vzero_cpxIPS hN hAll,
          vsmul_cpxIPS hN hAll hc (cpxCut_mem_CN hN hAll 1),
          vadd_cpxIPS hN hAll (cpxCut_mem_CN hN hAll _) (cpxCut_mem_CN hN hAll 0),
          decC_cpxCut, decC_cpxCut, decC_cpxCut, decC_cpxRatCut, mul_one, add_zero]
      rw [hcomb, distSq_cpxIPS hN hAll hx (cpxCut_mem_CN hN hAll _), decC_cpxCut]
      nlinarith [norm_nonneg (decC x - ((a : ℂ) + (b : ℂ) * Complex.I))]

end OneDim

/-! ### Concrete transitive model `powTower 18` witnessing non-vacuity -/

/-- `n`-fold powerset of `ZFSet.omega`. Every `powTower n` is transitive and cumulative. -/
noncomputable def powTower : ℕ → ZFSet.{0}
  | 0 => ZFSet.omega
  | n + 1 => (powTower n).powerset

theorem isTransitive_omega : (ZFSet.omega : ZFSet.{0}).IsTransitive := by
  intro x hx y hy
  obtain ⟨n, rfl⟩ := mem_omega_iff.1 hx
  clear hx
  induction n generalizing y with
  | zero => exact absurd hy (ZFSet.notMem_empty y)
  | succ n ih =>
    rcases ZFSet.mem_insert_iff.1 hy with rfl | hy'
    · exact mem_omega_iff.2 ⟨n, rfl⟩
    · exact ih hy'

theorem isTransitive_powTower (n : ℕ) : (powTower n).IsTransitive := by
  induction n with
  | zero => exact isTransitive_omega
  | succ n ih =>
    intro x hx y hy
    rw [powTower, ZFSet.mem_powerset] at hx ⊢
    exact fun z hz ↦ ih.mem_trans hz (hx hy)

theorem powTower_subset_succ (n : ℕ) : powTower n ⊆ powTower (n + 1) := by
  intro x hx
  rw [powTower, ZFSet.mem_powerset]
  exact fun y hy ↦ (isTransitive_powTower n).mem_trans hy hx

theorem powTower_mono {m n : ℕ} (h : m ≤ n) : powTower m ⊆ powTower n := by
  induction h with
  | refl => exact fun _ hx ↦ hx
  | step _ ih => exact fun _ hx ↦ powTower_subset_succ _ (ih hx)

theorem singleton_mem_powTower {n : ℕ} {a : ZFSet.{0}} (ha : a ∈ powTower n) :
    ({a} : ZFSet.{0}) ∈ powTower (n + 1) := by
  rw [powTower, ZFSet.mem_powerset]
  intro z hz
  rw [ZFSet.mem_singleton] at hz
  exact hz ▸ ha

theorem pair_mem_powTower {n : ℕ} {a b : ZFSet.{0}} (ha : a ∈ powTower n) (hb : b ∈ powTower n) :
    ZFSet.pair a b ∈ powTower (n + 2) := by
  have h1 : ({a} : ZFSet.{0}) ∈ powTower (n + 1) := singleton_mem_powTower ha
  have h2 : ({a, b} : ZFSet.{0}) ∈ powTower (n + 1) := by
    rw [powTower, ZFSet.mem_powerset]
    intro z hz
    rcases ZFSet.mem_insert_iff.1 hz with rfl | hz'
    · exact ha
    · exact (ZFSet.mem_singleton.1 hz') ▸ hb
  rw [powTower, ZFSet.mem_powerset]
  intro z hz
  simp only [ZFSet.pair, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact h1
  · exact h2

theorem prod_subset_powTower {n : ℕ} {A B : ZFSet.{0}}
    (hA : A ⊆ powTower n) (hB : B ⊆ powTower n) :
    ZFSet.prod A B ⊆ powTower (n + 2) := by
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.1 hz
  exact pair_mem_powTower (hA ha) (hB hb)

theorem ratZ_mem_powTower4 (q : ℚ) : ratZ q ∈ powTower 4 := by
  have hnat : ∀ k : ℕ, natZ k ∈ powTower 0 := fun k ↦ mem_omega_iff.2 ⟨k, rfl⟩
  have hint : ∀ z : ℤ, intZ z ∈ powTower 2 := by
    intro z
    cases z with
    | ofNat k => exact pair_mem_powTower (hnat 0) (hnat k)
    | negSucc k => exact pair_mem_powTower (hnat 1) (hnat k)
  exact pair_mem_powTower (hint q.num) (powTower_mono (by omega) (hnat q.den))

theorem QZ_subset_powTower4 : QZ ⊆ powTower 4 := by
  intro z hz
  obtain ⟨q, rfl⟩ := mem_QZ.1 hz
  exact ratZ_mem_powTower4 q

theorem cpxCut_mem_powTower7 (z : ℂ) : cpxCut z ∈ powTower 7 := by
  have hre : realCut z.re ∈ powTower 5 :=
    ZFSet.mem_powerset.2 fun _ h ↦ QZ_subset_powTower4 (realCut_subset_QZ _ h)
  have him : realCut z.im ∈ powTower 5 :=
    ZFSet.mem_powerset.2 fun _ h ↦ QZ_subset_powTower4 (realCut_subset_QZ _ h)
  exact pair_mem_powTower hre him

theorem CN_subset_powTower7 (N : ZFSet.{0}) : CN N ⊆ powTower 7 := by
  intro c hc
  rw [eq_cpxCut_of_isCpx (mem_CN.1 hc)]
  exact cpxCut_mem_powTower7 (decC c)

private theorem packIPS_mem_powTower18 {X add smul ip : ZFSet.{0}}
    (hX : X ∈ powTower 12) (hadd : add ∈ powTower 12)
    (hsmul : smul ∈ powTower 12) (hip : ip ∈ powTower 12) :
    packIPS X add smul ip ∈ powTower 18 := by
  have h1 : ZFSet.pair smul ip ∈ powTower 14 := pair_mem_powTower hsmul hip
  have h2 : ZFSet.pair add (ZFSet.pair smul ip) ∈ powTower 16 :=
    pair_mem_powTower (powTower_mono (by omega) hadd) h1
  exact pair_mem_powTower (powTower_mono (by omega) hX) h2

/-- **Non-vacuity (trivial space):** there is a transitive `N` containing a `σ`-complete space
with empty ONB. -/
theorem exists_trivial_sigmaHilbN :
    ∃ N h B : ZFSet.{0}, N.IsTransitive ∧ IsSigmaHilbN N h ∧ IsONBN N h B := by
  let N := powTower 18
  have hN : N.IsTransitive := isTransitive_powTower 18
  have hAll : ∀ z : ℂ, cpxCut z ∈ N := fun z ↦ powTower_mono (by omega) (cpxCut_mem_powTower7 z)
  have hG : HasGaussRat N := hasGaussRat_of_allCpx hN hAll
  have hempty0 : (∅ : ZFSet.{0}) ∈ powTower 0 := mem_omega_iff.2 ⟨0, rfl⟩
  have hXsub : ({∅} : ZFSet.{0}) ⊆ powTower 7 := fun z hz ↦ by
    rw [ZFSet.mem_singleton] at hz; subst hz; exact powTower_mono (by omega) hempty0
  have hX : ({∅} : ZFSet.{0}) ∈ powTower 12 :=
    powTower_mono (m := 8) (by omega) (ZFSet.mem_powerset.2 hXsub)
  have hadd : trivialAdd ∈ powTower 12 :=
    powTower_mono (m := 5) (by omega) (singleton_mem_powTower
      (pair_mem_powTower (pair_mem_powTower hempty0 hempty0)
        (powTower_mono (m := 0) (by omega) hempty0)))
  have hsmul : trivialSmul N ∈ powTower 12 :=
    ZFSet.mem_powerset.2
      (prod_subset_powTower (prod_subset_powTower (CN_subset_powTower7 N) hXsub)
        (fun _ hz ↦ powTower_mono (m := 7) (by omega) (hXsub hz)))
  have hip : trivialIp ∈ powTower 12 := by
    have h00 : cpxRatCut 0 0 ∈ powTower 7 := by
      rw [cpxRatCut_eq_cpxCut]; exact cpxCut_mem_powTower7 _
    exact powTower_mono (m := 10) (by omega) (singleton_mem_powTower
      (pair_mem_powTower (pair_mem_powTower (powTower_mono (m := 0) (by omega) hempty0)
        (powTower_mono (m := 0) (by omega) hempty0)) (powTower_mono (m := 7) (by omega) h00)))
  have hmem : trivialIPS N ∈ N := packIPS_mem_powTower18 hX hadd hsmul hip
  exact ⟨N, trivialIPS N, ∅, hN, isSigmaHilbN_trivialIPS hmem hG, isONBN_trivialIPS hN hmem hG⟩

/-- **Non-vacuity (1-dimensional space `ℂ`):** there is a transitive `N` containing a nontrivial
`σ`-complete Hilbert space with a 1-element orthonormal basis. -/
theorem exists_nontrivial_sigmaHilbN :
    ∃ N h B : ZFSet.{0}, N.IsTransitive ∧ IsSigmaHilbN N h ∧ IsONBN N h B ∧ ∃ b, b ∈ B := by
  let N := powTower 18
  have hN : N.IsTransitive := isTransitive_powTower 18
  have hAll : ∀ z : ℂ, cpxCut z ∈ N := fun z ↦ powTower_mono (by omega) (cpxCut_mem_powTower7 z)
  have hCN7 : CN N ⊆ powTower 7 := CN_subset_powTower7 N
  have hCN : CN N ∈ powTower 12 :=
    powTower_mono (m := 8) (by omega) (ZFSet.mem_powerset.2 hCN7)
  have hprod11 : ZFSet.prod (ZFSet.prod (CN N) (CN N)) (CN N) ⊆ powTower 11 :=
    prod_subset_powTower (prod_subset_powTower hCN7 hCN7)
      (fun _ hz ↦ powTower_mono (m := 7) (by omega) (hCN7 hz))
  have hadd : cpxAdd N ∈ powTower 12 :=
    ZFSet.mem_powerset.2 fun _ hz ↦ hprod11 (ZFSet.mem_sep.1 hz).1
  have hsmul : cpxSmul N ∈ powTower 12 :=
    ZFSet.mem_powerset.2 fun _ hz ↦ hprod11 (ZFSet.mem_sep.1 hz).1
  have hip : cpxIp N ∈ powTower 12 :=
    ZFSet.mem_powerset.2 fun _ hz ↦ hprod11 (ZFSet.mem_sep.1 hz).1
  have hmem : cpxIPS N ∈ N := packIPS_mem_powTower18 hCN hadd hsmul hip
  have hB : ({cpxCut 1} : ZFSet.{0}) ∈ N :=
    powTower_mono (by omega) (singleton_mem_powTower (cpxCut_mem_powTower7 1))
  exact ⟨N, cpxIPS N, {cpxCut 1}, hN, isSigmaHilbN_cpxIPS hN hAll hmem,
    isONBN_cpxIPS hN hAll hB, cpxCut 1, ZFSet.mem_singleton.2 rfl⟩

end OnbCohen.Hilbert
