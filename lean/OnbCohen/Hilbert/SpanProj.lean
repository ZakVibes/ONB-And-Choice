import OnbCohen.Projection

/-!
# Projections onto closed spans of named sets (Stage 4, Push 29, part 1)

Audit O12, amendment A9: A4 (`gs_named`) projects onto `gsSpan`, the closed span of an arbitrary
set of `N`-vectors, which Stage 2's `exists_proj` (onto `closure S_D`) does not cover. This file
proves the general fact from `DefData` alone, with no internal H2:

* `closure_convexHull_eq_of_gaussClosed`: if `A ∋ 0` is closed under Gaussian-rational scalars
  (`GaussClosed A`), its closed real convex hull is the closed complex span of `A`.
* `DefData.exists_nearest`: for a named set `K` fixed by `fix E` and `v ∈ S_E`, the closed convex
  hull of `sval K` has a point nearest to `v`, and it lies in `S_E` (Push 9b's least-norm point of
  the translate `v - sval K`, separated by `sep`).
* `DefData.starProj_mem_level`: for a `GaussClosed` named set, the orthogonal projection of
  `v ∈ S_E` onto the closed complex span of `sval K` lies in `S_E` (in particular in `H^N`).
-/

namespace OnbCohen

open Equiv Submodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `A` contains `0` and is closed under multiplication by Gaussian rationals `p + q i`. -/
def GaussClosed (A : Set H) : Prop :=
  (0 : H) ∈ A ∧ ∀ a ∈ A, ∀ p q : ℚ, ((p : ℂ) + (q : ℂ) * Complex.I) • a ∈ A

section GaussClosed

variable {A : Set H} (hA : GaussClosed A)
include hA

theorem gaussSmul_mem_convexHull (p q : ℚ) {x : H} (hx : x ∈ convexHull ℝ A) :
    ((p : ℂ) + (q : ℂ) * Complex.I) • x ∈ convexHull ℝ A := by
  let f : H →ₗ[ℝ] H :=
    LinearMap.restrictScalars ℝ (((p : ℂ) + (q : ℂ) * Complex.I) • (LinearMap.id : H →ₗ[ℂ] H))
  have hf : f x = ((p : ℂ) + (q : ℂ) * Complex.I) • x := rfl
  have h1 : f x ∈ convexHull ℝ (f '' A) := by
    rw [← LinearMap.image_convexHull]; exact ⟨x, hx, rfl⟩
  rw [hf] at h1
  refine convexHull_mono ?_ h1
  rintro _ ⟨a, ha, rfl⟩
  exact hA.2 a ha p q

theorem add_mem_convexHull {x y : H} (hx : x ∈ convexHull ℝ A) (hy : y ∈ convexHull ℝ A) :
    x + y ∈ convexHull ℝ A := by
  have hm : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ convexHull ℝ A :=
    convex_convexHull ℝ A hx hy (by norm_num) (by norm_num) (by norm_num)
  have h2 := gaussSmul_mem_convexHull hA 2 0 hm
  convert h2 using 1
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) (1 / 2 : ℝ) x,
    RCLike.real_smul_eq_coe_smul (K := ℂ) (1 / 2 : ℝ) y, smul_add, smul_smul, smul_smul]
  norm_num

theorem add_mem_closure_convexHull {x y : H} (hx : x ∈ closure (convexHull ℝ A))
    (hy : y ∈ closure (convexHull ℝ A)) : x + y ∈ closure (convexHull ℝ A) :=
  map_mem_closure₂ continuous_add hx hy fun _ hu _ hw ↦ add_mem_convexHull hA hu hw

theorem gaussSmul_mem_closure_convexHull (p q : ℚ) {x : H}
    (hx : x ∈ closure (convexHull ℝ A)) :
    ((p : ℂ) + (q : ℂ) * Complex.I) • x ∈ closure (convexHull ℝ A) :=
  map_mem_closure (continuous_const_smul _) hx fun _ hu ↦ gaussSmul_mem_convexHull hA p q hu

theorem realSmul_mem_closure_convexHull (t : ℝ) {x : H}
    (hx : x ∈ closure (convexHull ℝ A)) : (t : ℂ) • x ∈ closure (convexHull ℝ A) := by
  rw [← closure_closure (s := convexHull ℝ A)]
  refine map_mem_closure (f := fun r : ℝ ↦ (r : ℂ) • x) (by fun_prop)
    (Rat.denseRange_cast t) ?_
  rintro _ ⟨q, rfl⟩
  simpa using gaussSmul_mem_closure_convexHull hA q 0 hx

theorem smul_mem_closure_convexHull (c : ℂ) {x : H} (hx : x ∈ closure (convexHull ℝ A)) :
    c • x ∈ closure (convexHull ℝ A) := by
  have hc : c • x = (c.re : ℂ) • x + (c.im : ℂ) • (Complex.I • x) := by
    rw [smul_smul, ← add_smul]
    congr 1
    exact (Complex.re_add_im c).symm
  have hI : Complex.I • x ∈ closure (convexHull ℝ A) := by
    simpa using gaussSmul_mem_closure_convexHull hA 0 1 hx
  rw [hc]
  exact add_mem_closure_convexHull hA (realSmul_mem_closure_convexHull hA _ hx)
    (realSmul_mem_closure_convexHull hA _ hI)

/-- The closed convex hull of a `GaussClosed` set, as a complex subspace. -/
noncomputable def closureConvexHullSubmodule : Submodule ℂ H where
  carrier := closure (convexHull ℝ A)
  add_mem' := add_mem_closure_convexHull hA
  zero_mem' := subset_closure (subset_convexHull ℝ A hA.1)
  smul_mem' c _ hx := smul_mem_closure_convexHull hA c hx

/-- **The closed convex hull of a `GaussClosed` set is its closed complex span.** -/
theorem closure_convexHull_eq_of_gaussClosed :
    closure (convexHull ℝ A) = ((span ℂ A).topologicalClosure : Set H) := by
  rw [Submodule.topologicalClosure_coe]
  apply le_antisymm
  · refine closure_mono (convexHull_min subset_span ?_)
    exact ((span ℂ A).restrictScalars ℝ).convex
  · refine closure_minimal ?_ isClosed_closure
    have : span ℂ A ≤ closureConvexHullSubmodule hA :=
      span_le.2 fun a ha ↦ subset_closure (subset_convexHull ℝ A ha)
    exact this

end GaussClosed

variable {X : Type*} {a : ℕ → ℕ → X} [CompleteSpace H] {E₀ : Finset ℕ} {VN SN : Type*}
  [MulAction (Perm ℕ) VN] [MulAction (Perm ℕ) SN]

namespace DefData

variable {𝔠 : SymmetricCore a H E₀ VN SN}

/-- **Nearest point in a named closed convex hull** (H1 for a translate): for `K` named and
fixed by `fix E` and `v ∈ S_E`, some `w ∈ S_E` in the closed convex hull of `sval K` is nearest
to `v`. -/
theorem exists_nearest (D : DefData 𝔠) {E : Finset ℕ} (hE : E₀ ⊆ E) {K : SN} (hK : 𝔠.sHS K)
    (hKf : Fixed 𝔠.Gr E K) (hne : (𝔠.sval K).Nonempty) {v : H}
    (hv : v ∈ level 𝔠.Gr 𝔠.vHS 𝔠.vval E) :
    ∃ w ∈ level 𝔠.Gr 𝔠.vHS 𝔠.vval E, w ∈ closure (convexHull ℝ (𝔠.sval K)) ∧
      ∀ u ∈ closure (convexHull ℝ (𝔠.sval K)), ‖v - w‖ ≤ ‖v - u‖ := by
  set A := 𝔠.sval K with hAdef
  have hAN : A ⊆ 𝔠.inN := 𝔠.sval_subset K
  have hvN : v ∈ 𝔠.inN := mem_inN_of_mem_level hv
  have hsubN : ∀ {x y : H}, x ∈ 𝔠.inN → y ∈ 𝔠.inN → x - y ∈ 𝔠.inN := by
    intro x y hx hy
    have := D.add_mem_inN hx (D.smul_mem_inN (-1) 0 hy)
    simpa [sub_eq_add_neg] using this
  -- `K' = v - A`.
  let φ : Fml 0 2 1 := .exVec (.and (.mem 0 0) (.add 1 0 2))
  obtain ⟨K', hK', hK'f, hK'v⟩ := D.sep (b := 1) hE φ ![v] ![K]
    (by intro i; fin_cases i; simpa using hv) (by intro j; fin_cases j; exact ⟨hK, hKf⟩)
  have hK'mem : ∀ x, x ∈ 𝔠.sval K' ↔ x ∈ 𝔠.inN ∧ ∃ y ∈ 𝔠.inN, y ∈ A ∧ x + y = v := by
    intro x
    rw [hK'v]
    simp only [φ, Fml.Holds, Set.mem_ofPred_eq, Function.comp_apply, Fin.cons_zero,
      Fin.cons_one, Matrix.cons_val_zero]
    rfl
  -- `K' ⊆ P = {x | v - x ∈ closure (convexHull A)}`, closed and convex.
  set C := closure (convexHull ℝ A) with hC
  set P : Set H := {x | v - x ∈ C} with hP
  have hK'P : 𝔠.sval K' ⊆ P := by
    intro x hx
    obtain ⟨-, y, -, hyA, hxy⟩ := (hK'mem x).1 hx
    change v - x ∈ C
    rw [← hxy, add_sub_cancel_left]
    exact subset_closure (subset_convexHull ℝ A hyA)
  have hPc : IsClosed P := isClosed_closure.preimage (by fun_prop)
  have hCconv : Convex ℝ C := (convex_convexHull ℝ A).closure
  have hPconv : Convex ℝ P := by
    intro x hx y hy s t hs ht hst
    change v - (s • x + t • y) ∈ C
    have : v - (s • x + t • y) = s • (v - x) + t • (v - y) := by
      rw [smul_sub, smul_sub]
      calc v - (s • x + t • y) = (s + t) • v - (s • x + t • y) := by rw [hst, one_smul]
        _ = _ := by rw [add_smul]; abel
    rw [this]
    exact hCconv hx hy hs ht hst
  have hhullP : closure (convexHull ℝ (𝔠.sval K')) ⊆ P :=
    closure_minimal (convexHull_min hK'P hPconv) hPc
  -- `v - u ∈ closure (convexHull K')` for `u ∈ C`.
  set Q : Set H := {u | v - u ∈ convexHull ℝ (𝔠.sval K')} with hQ
  have hAQ : A ⊆ Q := fun y hy ↦ subset_convexHull ℝ _ ((hK'mem _).2
    ⟨hsubN hvN (hAN hy), y, hAN hy, hy, sub_add_cancel v y⟩)
  have hQconv : Convex ℝ Q := by
    intro x hx y hy s t hs ht hst
    change v - (s • x + t • y) ∈ convexHull ℝ (𝔠.sval K')
    have : v - (s • x + t • y) = s • (v - x) + t • (v - y) := by
      rw [smul_sub, smul_sub]
      calc v - (s • x + t • y) = (s + t) • v - (s • x + t • y) := by rw [hst, one_smul]
        _ = _ := by rw [add_smul]; abel
    rw [this]
    exact convex_convexHull ℝ _ hx hy hs ht hst
  have hCQ : ∀ u ∈ C, v - u ∈ closure (convexHull ℝ (𝔠.sval K')) := fun u hu ↦
    map_mem_closure (f := fun u ↦ v - u) (by fun_prop) hu (convexHull_min hAQ hQconv)
  obtain ⟨y₀, hy₀⟩ := hne
  have hne' : (𝔠.sval K').Nonempty :=
    ⟨v - y₀, (hK'mem _).2 ⟨hsubN hvN (hAN hy₀), y₀, hAN hy₀, hy₀, sub_add_cancel v y₀⟩⟩
  obtain ⟨z, hzC, hzmin, hzS⟩ := D.exists_leastNorm hE hK' hK'f hne'
  refine ⟨v - z, ?_, hhullP hzC, fun u hu ↦ ?_⟩
  · have := D.add_mem_level hE hv (D.ratSmul_mem_level hE (-1) hzS)
    simpa [sub_eq_add_neg] using this
  · rw [sub_sub_cancel]
    exact hzmin _ (hCQ u hu)

/-- **Projection onto the closed span of a named `GaussClosed` set stays in `S_E`.** -/
theorem starProj_mem_level (D : DefData 𝔠) {E : Finset ℕ} (hE : E₀ ⊆ E) {K : SN}
    (hK : 𝔠.sHS K) (hKf : Fixed 𝔠.Gr E K) (hA : GaussClosed (𝔠.sval K)) {v : H}
    (hv : v ∈ level 𝔠.Gr 𝔠.vHS 𝔠.vval E) :
    haveI : (span ℂ (𝔠.sval K)).topologicalClosure.HasOrthogonalProjection := by
      have : CompleteSpace (span ℂ (𝔠.sval K)).topologicalClosure :=
        (Submodule.isClosed_topologicalClosure _).completeSpace_coe
      infer_instance
    (span ℂ (𝔠.sval K)).topologicalClosure.starProjection v ∈
      level 𝔠.Gr 𝔠.vHS 𝔠.vval E := by
  set M := (span ℂ (𝔠.sval K)).topologicalClosure with hM
  have : CompleteSpace M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨w, hwS, hwC, hwmin⟩ := D.exists_nearest hE hK hKf ⟨0, hA.1⟩ hv
  rw [closure_convexHull_eq_of_gaussClosed hA] at hwC hwmin
  have hmin : ‖v - w‖ = ⨅ m : M, ‖v - (m : H)‖ := by
    refine le_antisymm (le_ciInf fun m ↦ hwmin m m.2) (ciInf_le ⟨0, ?_⟩ (⟨w, hwC⟩ : M))
    rintro _ ⟨m, rfl⟩; exact norm_nonneg _
  have horth := (Submodule.norm_eq_iInf_iff_inner_eq_zero M hwC).1 hmin
  convert hwS
  exact Submodule.eq_starProjection_of_mem_of_inner_eq_zero hwC horth

end DefData

end OnbCohen
