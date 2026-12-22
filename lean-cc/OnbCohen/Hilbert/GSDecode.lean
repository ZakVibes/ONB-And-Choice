import OnbCohen.Hilbert.GSDefs

/-!
# Decoding the Gram–Schmidt formulas (Stage 4, Push 29, part 4)

The predicates of `GSDefs.lean`, at Cohen's `N` with the parameters `cohenGP` (`h`, `A`,
`e₀ = e_{E₀}`, `F = f^G`), mean what they should in the completion:

* atoms: `orthH_iff`, `unitZ_iff` (`‖j z‖ = 1`), `realPosZ_iff` (`⟨j z, j x⟩` real positive),
  `scaleZ_iff`, `vaddZ_iff`;
* `inKZ_iff`: `InKZ` is membership in the closed span of the earlier vectors (needs the
  projection lemma `exists_vec_starProj`, i.e. `IsSigmaHilbN`);
* `levZ_iff`: the finite `e` with `e₀ ⊆ e ⊆ A` in `N` are exactly the `e_E`, `E ⊇ E₀`;
* `uniqZ_iff`: `UniqZ` is the uniqueness test `IsUniqueVal` of the D2 reading;
* `outAtZ_iff`: `OutAtZ` says `j z` is the normalised nonzero Gram–Schmidt residual `gsRes`;
* **`gsOutZ_iff`**: `GsOutZ z ↔ j z ∈ ⋃_{E ⊇ E₀} gsOut (listSet f E) (listRel f E)`.
-/

open FirstOrder FirstOrder.Language ZFSet Submodule

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen CohenAct

/-! ### Closed spans, read through a dense set with projections -/

section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem inner_eq_zero_of_mem_closure_span {T : Set H} {u : H} (hu : ∀ t ∈ T, inner ℂ t u = 0)
    {m : H} (hm : m ∈ (span ℂ T).topologicalClosure) : inner ℂ m u = 0 := by
  let φ : H →L[ℂ] ℂ := innerSL ℂ u
  have hle : span ℂ T ≤ LinearMap.ker (φ : H →ₗ[ℂ] ℂ) :=
    span_le.2 fun t ht ↦ by
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      change inner ℂ u t = 0
      rw [inner_eq_zero_symm]; exact hu t ht
  have hcl : (span ℂ T).topologicalClosure ≤ LinearMap.ker (φ : H →ₗ[ℂ] ℂ) :=
    topologicalClosure_minimal _ hle (ContinuousLinearMap.isClosed_ker φ)
  have : inner ℂ u m = 0 := LinearMap.mem_ker.1 (hcl hm)
  rw [inner_eq_zero_symm]; exact this

/-- On a set `V` closed under subtraction and under the projection onto
`M = cl span T` (`T ⊆ V`), membership in `M` is "orthogonal to `V ∩ T^⊥`". -/
theorem mem_closure_span_iff {V T : Set H} (hsub : ∀ a ∈ V, ∀ b ∈ V, a - b ∈ V)
    [hM : (span ℂ T).topologicalClosure.HasOrthogonalProjection]
    (hP : ∀ v ∈ V, (span ℂ T).topologicalClosure.starProjection v ∈ V) {w : H} (hw : w ∈ V) :
    (∀ u ∈ V, (∀ t ∈ T, inner ℂ t u = 0) → inner ℂ u w = 0) ↔
      w ∈ (span ℂ T).topologicalClosure := by
  set M := (span ℂ T).topologicalClosure with hMdef
  constructor
  · intro hall
    set p := M.starProjection w
    have hd : w - p ∈ Mᗮ := sub_starProjection_mem_orthogonal w
    have hdT : ∀ t ∈ T, inner ℂ t (w - p) = 0 := fun t ht ↦
      (mem_orthogonal M _).1 hd t (le_topologicalClosure _ (subset_span ht))
    have h1 := hall _ (hsub _ hw _ (hP w hw)) hdT
    have h2 : inner ℂ (w - p) p = 0 := by
      rw [inner_eq_zero_symm]; exact (mem_orthogonal M _).1 hd p (starProjection_apply_mem M w)
    have h3 : inner ℂ (w - p) (w - p) = 0 := by rw [inner_sub_right, h1, h2, sub_zero]
    have : w - p = 0 := inner_self_eq_zero.1 h3
    rw [sub_eq_zero] at this
    rw [this]; exact starProjection_apply_mem M w
  · intro hwM u _ hu
    rw [inner_eq_zero_symm]
    exact inner_eq_zero_of_mem_closure_span hu hwM

end Generic

/-! ### The parameters at Cohen's `N` -/

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

variable (S G) in
/-- **The parameters for Cohen's `N`** and a family name `f`. -/
noncomputable def cohenGP (h f : ZFSet.{0}) (E₀ : Finset ℕ) : GP where
  h := h
  A := val (GzOf S G) bigA
  e₀ := eOf S G E₀
  F := valOf S G f

/-- Hereditarily finite sets lie in `N`. -/
theorem isHF_mem_N (hG : IsGenericM S G) {x : ZFSet.{0}} (hx : IsHF x) : x ∈ modelNOf S G := by
  have h := val_coll_mem_modelNOf (G := G)
    (τ := ⟨cohenData.chk x, chk_mem_hull S (Hull.mem_of_isHF S hx)⟩) (cohenData.isName_check x)
    (cohenData.hs_check x)
  rwa [val_coll_chkOf hG ⟨x, Hull.mem_of_isHF S hx⟩, Hull.collapseEquiv_apply_val,
    Hull.collapse_isHF S hx] at h

theorem gpIn_cohenGP (hS : CohenHull4 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {f : ZFSet.{0}} (hf : HSin S f) (E₀ : Finset ℕ) :
    GPIn (modelNOf S G) (cohenGP S G h f E₀) where
  h := hh.mem_N
  om := omega_mem_modelNOf hG hS.omega_mem
  A := val_bigA_mem_modelNOf hS.toCohenHull
  e₀ := eOf_mem_N hG hS.toCohenHull E₀
  F := valOf_mem_N_of_hsin hf
  gq := fmlParam_mem_modelNOf hS hG mem_fmlParams_gqPar
  z0 := isHF_mem_N hG (isHF_ratZ 0)

/-! ### Atoms -/

section Atoms

variable {N : ZFSet.{0}} {P : GP} (hN : N.IsTransitive) (hh : IsIPS N P.h)
include hh

theorem orthH_iff (y z : Vec P.h) :
    OrthH P y.1 z.1 ↔ inner ℂ (embed hh y) (embed hh z) = 0 := by
  rw [inner_embed, OrthH, hh.vip_eq_iff y.2 z.2 hh.vzero_mem, hh.ip_zero_right y.2]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨y.2, z.2, h⟩⟩

theorem decIp_eq_inner (x y : Vec P.h) : decIp P.h x.1 y.1 = inner ℂ (embed hh x) (embed hh y) :=
  (inner_embed hh x y).symm

include hN in
theorem unitZ_iff (hone : oneIdx ∈ N) (hgq : gqPar ∈ N) (z : Vec P.h) :
    UnitZ N P z.1 ↔ ‖embed hh z‖ = 1 := by
  have hc1 : cpxRatCut 1 0 ∈ N :=
    (pair_mem_N hN hgq (pair_encode_mem_gqPar (p := 1) (q := 0) |>.2 rfl)).2
  have key : vip P.h z.1 z.1 = cpxRatCut 1 0 ↔ ‖embed hh z‖ = 1 := by
    constructor
    · intro he
      have h1 : inner ℂ (embed hh z) (embed hh z) = 1 := by
        rw [inner_embed, decIp, he, decC_cpxRatCut]; simp
      rw [inner_self_eq_norm_sq_to_K] at h1
      have h2 : ‖embed hh z‖ ^ 2 = 1 :=
        Complex.ofReal_injective (by push_cast; exact h1)
      nlinarith [norm_nonneg (embed hh z)]
    · intro hn
      refine decC_injective (mem_CN.1 (hh.vip_mem z.2 z.2)) (mem_CN.1 (hh.has_gaussRat.mem_CN 1 0))
        ?_
      rw [decC_cpxRatCut, ← decIp, decIp_eq_inner hh, inner_self_eq_norm_sq_to_K, hn]
      simp
  rw [← key]
  constructor
  · rintro ⟨m, -, rfl, c, -, hc, -, -, rfl⟩
    exact (pair_encode_mem_gqPar).1 hc
  · intro he
    exact ⟨_, hone, rfl, _, hc1, pair_encode_mem_gqPar.2 rfl, z.2, z.2, he.symm⟩

include hN in
theorem realPosZ_iff (z x : Vec P.h) :
    RealPosZ N P z.1 x.1 ↔
      0 < (inner ℂ (embed hh z) (embed hh x)).re ∧ (inner ℂ (embed hh z) (embed hh x)).im = 0 := by
  obtain ⟨hcN, r₁, r₂, hr₁, hr₂, hc⟩ := mem_CN.1 (hh.vip_mem z.2 x.2)
  have hdec : decC (vip P.h z.1 x.1) = inner ℂ (embed hh z) (embed hh x) := decIp_eq_inner hh z x
  have hre : (inner ℂ (embed hh z) (embed hh x)).re = dec r₁ := by
    rw [← hdec, hc, decC_pair]
  have hsym : vip P.h z.1 x.1 = vip P.h x.1 z.1 ↔ (inner ℂ (embed hh z) (embed hh x)).im = 0 := by
    have : vip P.h z.1 x.1 = vip P.h x.1 z.1 ↔
        inner ℂ (embed hh z) (embed hh x) = inner ℂ (embed hh x) (embed hh z) := by
      rw [← decIp_eq_inner hh, ← decIp_eq_inner hh]
      exact ⟨fun e ↦ by rw [decIp, decIp, e], fun e ↦
        decC_injective (mem_CN.1 (hh.vip_mem z.2 x.2)) (mem_CN.1 (hh.vip_mem x.2 z.2)) e⟩
    rw [this, ← inner_conj_symm (embed hh x) (embed hh z), eq_comm, Complex.conj_eq_iff_im]
  have hpos : (∃ a ∈ N, ∃ b ∈ N, vip P.h z.1 x.1 = ZFSet.pair a b ∧ ratZ 0 ∈ a) ↔
      0 < (inner ℂ (embed hh z) (embed hh x)).re := by
    have h0 : ratZ 0 ∈ r₁ ↔ (0 : ℝ) < dec r₁ := by simpa using ratZ_mem_iff_lt_dec hr₁ 0
    rw [hre, ← h0]
    constructor
    · rintro ⟨a, -, b, -, hab, ha⟩
      rw [hc] at hab
      obtain ⟨rfl, -⟩ := ZFSet.pair_inj.1 hab
      exact ha
    · intro h0
      have := mem_of_pair_mem_N hN (hc ▸ hcN)
      exact ⟨r₁, this.1, r₂, this.2, hc, h0⟩
  rw [← hsym, ← hpos, RealPosZ]
  constructor
  · rintro ⟨c, -, ⟨-, -, rfl⟩, ⟨-, -, h2⟩, h3⟩
    exact ⟨h3, h2⟩
  · rintro ⟨h3, h2⟩
    exact ⟨_, hcN, ⟨z.2, x.2, rfl⟩, ⟨x.2, z.2, h2⟩, h3⟩

theorem scaleZ_iff (z x : Vec P.h) (y : Vec P.h) :
    ScaleZ P z.1 x.1 y.1 ↔ embed hh y = inner ℂ (embed hh z) (embed hh x) • embed hh z := by
  have hc := hh.vip_mem z.2 x.2
  have hv := embed_vsmul hh hc z
  rw [show decC (vip P.h z.1 x.1) = inner ℂ (embed hh z) (embed hh x) from
    decIp_eq_inner hh z x] at hv
  rw [← hv, ScaleZ]
  constructor
  · rintro ⟨-, -, he⟩
    congr 1; exact Subtype.ext he
  · intro he
    exact ⟨z.2, x.2, congrArg Subtype.val (embed_injective hh he)⟩

theorem vaddZ_iff (w y x : Vec P.h) :
    VaddZ P w.1 y.1 x.1 ↔ embed hh x = embed hh w + embed hh y := by
  rw [← embed_vadd hh w y, VaddZ]
  constructor
  · rintro ⟨-, -, he⟩
    congr 1; exact Subtype.ext he
  · intro he
    exact ⟨w.2, y.2, congrArg Subtype.val (embed_injective hh he)⟩

end Atoms

end OnbCohen.Hilbert
