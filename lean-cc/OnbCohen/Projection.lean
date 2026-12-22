import OnbCohen.LeastNorm

/-!
# (H2) + (F3): the orthogonal projection (Stage 2, Push 9c)

Proves `DefData.exists_proj`, with exactly the statement of the `SymmetricSystem` field
`exists_proj`, from the Stage 2 primitives `DefData` (and Push 9b's `DefData.exists_leastNorm`).

**Subspace facts** (section `ClosureLevel`, from the `DefData.*_mem_level` theorems only):
`M = closure S_D` contains `0` and is closed under `+` and all complex scalars (ℚ-scalars and
`i` pass to the closure by continuity; real scalars by density of `ℚ` in `ℝ`). Packaged as the
submodule `DefData.closureSubmodule`. (Push 9d did not need them to rebuild `Lsub`: `DefData.toSystem` supplies the old fields.)

**Plan.** Name `L = M ∩ H^N` (`exists_name_closure`, fixed by `fix(D)`, hence by `fix(E)`), then
`K' = {x ∈ H^N | ∃ y ∈ H^N, y ∈ L ∧ x + y = v}` with `sep` (the translate `v - L`). Its closed
convex hull lies in `P = {x | v - x ∈ M}` (closed, convex) and contains `v - m` for every
`m ∈ M` (approximate `m` by `S_D`). The least-norm point `z` of that hull (Push 9b) lies in
`S_E`; so does `w = v - z`, which lies in `M` and is nearest to `v` among the points of `M`.
Mathlib's `Submodule.norm_eq_iInf_iff_inner_eq_zero` gives `v - w ⊥ M`.
-/

namespace OnbCohen

open Equiv

variable {X : Type*} {a : ℕ → ℕ → X} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {E₀ : Finset ℕ} {VN SN : Type*}
  [MulAction (Perm ℕ) VN] [MulAction (Perm ℕ) SN]

namespace DefData

variable {𝔠 : SymmetricCore a H E₀ VN SN}

/-! ### `closure S_E` is a closed complex subspace -/

section ClosureLevel

variable (D : DefData 𝔠) {E : Finset ℕ} (hE : E₀ ⊆ E)
include D hE

theorem zero_mem_closure_level : (0 : H) ∈ closure (level 𝔠.Gr 𝔠.vHS 𝔠.vval E) :=
  subset_closure (D.zero_mem_level hE)

theorem add_mem_closure_level {x y : H} (hx : x ∈ closure (level 𝔠.Gr 𝔠.vHS 𝔠.vval E))
    (hy : y ∈ closure (level 𝔠.Gr 𝔠.vHS 𝔠.vval E)) :
    x + y ∈ closure (level 𝔠.Gr 𝔠.vHS 𝔠.vval E) :=
  map_mem_closure₂ continuous_add hx hy fun _ hu _ hw ↦ D.add_mem_level hE hu hw

theorem ratSmul_mem_closure_level (c : ℚ) {x : H}
    (hx : x ∈ closure (level 𝔠.Gr 𝔠.vHS 𝔠.vval E)) :
    (c : ℂ) • x ∈ closure (level 𝔠.Gr 𝔠.vHS 𝔠.vval E) :=
  map_mem_closure (continuous_const_smul _) hx fun _ hu ↦ D.ratSmul_mem_level hE c hu

theorem I_smul_mem_closure_level {x : H} (hx : x ∈ closure (level 𝔠.Gr 𝔠.vHS 𝔠.vval E)) :
    Complex.I • x ∈ closure (level 𝔠.Gr 𝔠.vHS 𝔠.vval E) :=
  map_mem_closure (continuous_const_smul _) hx fun _ hu ↦ D.I_smul_mem_level hE hu

/-- Real scalars, by density of `ℚ` in `ℝ`. -/
theorem realSmul_mem_closure_level (t : ℝ) {x : H}
    (hx : x ∈ closure (level 𝔠.Gr 𝔠.vHS 𝔠.vval E)) :
    (t : ℂ) • x ∈ closure (level 𝔠.Gr 𝔠.vHS 𝔠.vval E) := by
  rw [← closure_closure (s := level 𝔠.Gr 𝔠.vHS 𝔠.vval E)]
  refine map_mem_closure (f := fun r : ℝ ↦ (r : ℂ) • x) (by fun_prop)
    (Rat.denseRange_cast t) ?_
  rintro _ ⟨q, rfl⟩
  simpa using D.ratSmul_mem_closure_level hE q hx

/-- All complex scalars: `c = re c + (im c) i`. -/
theorem smul_mem_closure_level (c : ℂ) {x : H}
    (hx : x ∈ closure (level 𝔠.Gr 𝔠.vHS 𝔠.vval E)) :
    c • x ∈ closure (level 𝔠.Gr 𝔠.vHS 𝔠.vval E) := by
  have hc : c • x = (c.re : ℂ) • x + (c.im : ℂ) • (Complex.I • x) := by
    rw [smul_smul, ← add_smul]
    congr 1
    exact (Complex.re_add_im c).symm
  rw [hc]
  exact D.add_mem_closure_level hE (D.realSmul_mem_closure_level hE _ hx)
    (D.realSmul_mem_closure_level hE _ (D.I_smul_mem_closure_level hE hx))

/-- `closure S_E` as a complex subspace (built from `DefData` only). -/
def closureSubmodule : Submodule ℂ H where
  carrier := closure (level 𝔠.Gr 𝔠.vHS 𝔠.vval E)
  add_mem' := D.add_mem_closure_level hE
  zero_mem' := D.zero_mem_closure_level hE
  smul_mem' c _ hx := D.smul_mem_closure_level hE c hx


@[simp] lemma coe_closureSubmodule :
    (D.closureSubmodule hE : Set H) = closure (level 𝔠.Gr 𝔠.vHS 𝔠.vval E) := rfl


lemma isClosed_closureSubmodule :
    IsClosed (D.closureSubmodule hE : Set H) := isClosed_closure

end ClosureLevel

/-! ### The projection -/

/-- **(H2) + (F3)** (same statement as the `SymmetricSystem` field `exists_proj`): for
`E₀ ⊆ D ⊆ E` and `v ∈ S_E`, the orthogonal projection `w` of `v` onto `closure S_D` exists and
lies in `S_E`. -/
theorem exists_proj (Dd : DefData 𝔠) {D E : Finset ℕ} (hD : E₀ ⊆ D) (hDE : D ⊆ E) :
    ∀ v ∈ level 𝔠.Gr 𝔠.vHS 𝔠.vval E, ∃ w ∈ level 𝔠.Gr 𝔠.vHS 𝔠.vval E,
      w ∈ closure (level 𝔠.Gr 𝔠.vHS 𝔠.vval D) ∧
        ∀ y ∈ closure (level 𝔠.Gr 𝔠.vHS 𝔠.vval D), inner ℂ y (v - w) = 0 := by
  intro v hv
  have hE : E₀ ⊆ E := hD.trans hDE
  set M := closure (level 𝔠.Gr 𝔠.vHS 𝔠.vval D) with hM
  have hvN : v ∈ 𝔠.inN := mem_inN_of_mem_level hv
  -- `N`-vectors are closed under subtraction.
  have hsubN : ∀ {x y : H}, x ∈ 𝔠.inN → y ∈ 𝔠.inN → x - y ∈ 𝔠.inN := by
    intro x y hx hy
    have := Dd.add_mem_inN hx (Dd.smul_mem_inN (-1) 0 hy)
    simpa [sub_eq_add_neg] using this
  -- The name of `M ∩ H^N`, fixed by `fix(E)`.
  obtain ⟨L, hL, hLf, hLv⟩ := Dd.exists_name_closure hD
  have hLfE : Fixed 𝔠.Gr E L := hLf.mono hDE
  -- `K' = v - (M ∩ H^N)`.
  let φ : Fml 0 2 1 := .exVec (.and (.mem 0 0) (.add 1 0 2))
  obtain ⟨K, hK, hKf, hKv⟩ := Dd.sep (b := 1) hE φ ![v] ![L]
    (by intro i; fin_cases i; simpa using hv) (by intro j; fin_cases j; exact ⟨hL, hLfE⟩)
  have hKmem : ∀ x, x ∈ 𝔠.sval K ↔ x ∈ 𝔠.inN ∧ ∃ y ∈ 𝔠.inN, y ∈ M ∩ 𝔠.inN ∧ x + y = v := by
    intro x
    rw [hKv]
    simp only [φ, Fml.Holds, Set.mem_ofPred_eq, Function.comp_apply, Fin.cons_zero,
      Fin.cons_one, Matrix.cons_val_zero, hLv]
    rfl
  -- `K' ⊆ P = {x | v - x ∈ M}`, closed and convex.
  set P : Set H := {x | v - x ∈ M} with hP
  have hKP : 𝔠.sval K ⊆ P := by
    intro x hx
    obtain ⟨-, y, -, ⟨hyM, -⟩, hxy⟩ := (hKmem x).1 hx
    change v - x ∈ M
    rwa [← hxy, add_sub_cancel_left]
  have hPc : IsClosed P := isClosed_closure.preimage (by fun_prop)
  have hPconv : Convex ℝ P := by
    intro x hx y hy s t hs ht hst
    change v - (s • x + t • y) ∈ M
    have : v - (s • x + t • y) = ((s : ℂ) • (v - x)) + ((t : ℂ) • (v - y)) := by
      rw [Complex.coe_smul, Complex.coe_smul, smul_sub, smul_sub]
      calc v - (s • x + t • y) = (s + t) • v - (s • x + t • y) := by rw [hst, one_smul]
        _ = _ := by rw [add_smul]; abel
    rw [this]
    exact Dd.add_mem_closure_level hD (Dd.realSmul_mem_closure_level hD s hx)
      (Dd.realSmul_mem_closure_level hD t hy)
  have hhullP : closure (convexHull ℝ (𝔠.sval K)) ⊆ P :=
    closure_minimal (convexHull_min hKP hPconv) hPc
  -- `v - s ∈ K'` for `s ∈ S_D`, hence `v - m ∈ closure K'` for `m ∈ M`.
  have hSK : Set.MapsTo (fun s ↦ v - s) (level 𝔠.Gr 𝔠.vHS 𝔠.vval D) (𝔠.sval K) := by
    intro s hs
    have hsN : s ∈ 𝔠.inN := mem_inN_of_mem_level hs
    exact (hKmem _).2 ⟨hsubN hvN hsN, s, hsN, ⟨subset_closure hs, hsN⟩, sub_add_cancel v s⟩
  have hMK : ∀ m ∈ M, v - m ∈ closure (convexHull ℝ (𝔠.sval K)) := fun m hm ↦
    closure_mono (subset_convexHull ℝ _) (map_mem_closure (by fun_prop) hm hSK)
  have hne : (𝔠.sval K).Nonempty := ⟨_, hSK (Dd.zero_mem_level hD)⟩
  obtain ⟨z, hzC, hzmin, hzS⟩ := Dd.exists_leastNorm hE hK hKf hne
  refine ⟨v - z, ?_, hhullP hzC, ?_⟩
  · have := Dd.add_mem_level hE hv (Dd.ratSmul_mem_level hE (-1) hzS)
    simpa [sub_eq_add_neg] using this
  -- Orthogonality from minimality.
  intro y hy
  set K₀ := Dd.closureSubmodule hD with hK₀
  have hw : v - z ∈ K₀ := hhullP hzC
  have hmin : ‖v - (v - z)‖ = ⨅ m : K₀, ‖v - (m : H)‖ := by
    refine le_antisymm (le_ciInf fun m ↦ ?_) (ciInf_le ⟨0, ?_⟩ (⟨v - z, hw⟩ : K₀))
    · rw [sub_sub_cancel]; exact hzmin _ (hMK m m.2)
    · rintro _ ⟨m, rfl⟩; exact norm_nonneg _
  have h := (Submodule.norm_eq_iInf_iff_inner_eq_zero K₀ hw).1 hmin y hy
  rw [← inner_conj_symm, h, map_zero]

end DefData

end OnbCohen
