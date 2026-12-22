import OnbCohen.Hilbert.SpanProj

/-!
# Normalising vectors of `S_E` (Stage 4, Push 29, part 6)

A4 needs the normalised Gram–Schmidt residuals `ρ / ‖ρ‖` to be `N`-vectors. `H^N` is closed
only under the scalars of `N`, and `‖ρ‖⁻¹` is one of them, but `DefData` exposes only
Gaussian-rational scalars. This file derives the closure from `DefData` alone:

* `eq_of_nearest_unitBall`: in an inner product space, for `‖u‖ ≥ 1` the point `u / ‖u‖` is the
  only point of a set `C ⊆ closedBall 0 1` containing it that is as near to `u` as `u / ‖u‖`;
* `DefData.normalize_mem_level`: for `v ∈ S_E`, `v ≠ 0`, also `‖v‖⁻¹ • v ∈ S_E` (the nearest
  point to `n • v` of the closed convex hull of the named set `{x ∈ H^N : ‖x‖ ≤ 1}`).
-/

namespace OnbCohen

open Equiv Submodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Uniqueness of the nearest point of the unit ball.** -/
theorem eq_of_nearest_unitBall {C : Set H} (hC : C ⊆ Metric.closedBall 0 1) {u w : H}
    (hu : 1 ≤ ‖u‖) (htC : ((‖u‖⁻¹ : ℝ) : ℂ) • u ∈ C) (hwC : w ∈ C)
    (hmin : ‖u - w‖ ≤ ‖u - ((‖u‖⁻¹ : ℝ) : ℂ) • u‖) : w = ((‖u‖⁻¹ : ℝ) : ℂ) • u := by
  set t := ((‖u‖⁻¹ : ℝ) : ℂ) • u with ht
  have hupos : 0 < ‖u‖ := by linarith
  have hinv : ‖u‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hu
  have hut : ‖u - t‖ = ‖u‖ - 1 := by
    have : u - t = ((1 - ‖u‖⁻¹ : ℝ) : ℂ) • u := by
      rw [ht, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    rw [this, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith), sub_mul, one_mul,
      inv_mul_cancel₀ hupos.ne']
  have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 (hC hwC)
  have ht1 : ‖t‖ ≤ 1 := mem_closedBall_zero_iff.1 (hC htC)
  set a := u - w with ha
  set b := u - t with hb
  have hab : ‖a + b‖ ≥ 2 * (‖u‖ - 1) := by
    have e : a + b = (2 : ℂ) • u - (w + t) := by rw [ha, hb, two_smul]; abel
    have h2 : ‖(2 : ℂ) • u‖ = 2 * ‖u‖ := by rw [norm_smul]; norm_num
    have := norm_sub_norm_le ((2 : ℂ) • u) (w + t)
    have := norm_add_le w t
    rw [e]; linarith
  have hpar := parallelogram_law_with_norm ℂ a b
  have hK : 0 ≤ ‖u‖ - 1 := by linarith
  have ha' : ‖a‖ ≤ ‖u‖ - 1 := hut ▸ hmin
  have h0 : ‖a - b‖ * ‖a - b‖ ≤ 0 := by
    nlinarith [norm_nonneg a, norm_nonneg (a + b), norm_nonneg (a - b)]
  have : a - b = 0 := norm_eq_zero.1 (by nlinarith [norm_nonneg (a - b)])
  rw [ha, hb] at this
  have e2 : t - w = 0 := by rw [← this]; abel
  exact (sub_eq_zero.1 e2).symm

variable {X : Type*} {a : ℕ → ℕ → X} [CompleteSpace H] {E₀ : Finset ℕ} {VN SN : Type*}
  [MulAction (Perm ℕ) VN] [MulAction (Perm ℕ) SN]

namespace DefData

variable {𝔠 : SymmetricCore a H E₀ VN SN}

/-- **`S_E` is closed under normalisation**: `v ∈ S_E`, `v ≠ 0` give `‖v‖⁻¹ • v ∈ S_E`. -/
theorem normalize_mem_level (D : DefData 𝔠) {E : Finset ℕ} (hE : E₀ ⊆ E) {v : H}
    (hv : v ∈ level 𝔠.Gr 𝔠.vHS 𝔠.vval E) (hv0 : v ≠ 0) :
    ((‖v‖ : ℂ))⁻¹ • v ∈ level 𝔠.Gr 𝔠.vHS 𝔠.vval E := by
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  obtain ⟨n, hn⟩ := exists_nat_ge (‖v‖⁻¹)
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (inv_pos.2 hvpos) hn
  set u := ((n : ℚ) : ℂ) • v with hudef
  have hu : u ∈ level 𝔠.Gr 𝔠.vHS 𝔠.vval E := D.ratSmul_mem_level hE n hv
  have hun : ‖u‖ = n * ‖v‖ := by
    rw [hudef, norm_smul]; simp
  have hu1 : 1 ≤ ‖u‖ := by
    rw [hun]
    calc (1 : ℝ) = ‖v‖⁻¹ * ‖v‖ := (inv_mul_cancel₀ hvpos.ne').symm
      _ ≤ n * ‖v‖ := by gcongr
  have hupos : 0 < ‖u‖ := by linarith
  -- the named unit ball of `H^N`
  obtain ⟨K, hK, hKf, hKv⟩ := D.sep (b := 0) (c := 0) hE
    (Fml.exNat (Fml.exVec (Fml.and (Fml.add 0 0 0) (Fml.normSqLe 1 0 0)))) ![] ![]
    (fun i ↦ i.elim0) (fun j ↦ j.elim0)
  have hball : ∀ x, x ∈ 𝔠.sval K ↔ x ∈ 𝔠.inN ∧ ‖x‖ ≤ 1 := by
    intro x
    rw [hKv]
    simp only [Set.mem_ofPred_eq, Fml.Holds]
    refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro ⟨m, y, -, hyy, hle⟩
      simp only [Fin.cons_zero, Fin.cons_one] at hyy hle
      have hy : y = 0 := by simpa using hyy
      rw [hy, norm_zero] at hle
      have hm : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; simp
      by_contra hx
      push Not at hx
      nlinarith
    · intro hx
      refine ⟨0, 0, D.zero_mem_inN, ?_, ?_⟩
      · simp
      · simp only [Fin.cons_zero, Fin.cons_one, norm_zero]
        simp only [CharP.cast_eq_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, div_one]
        nlinarith [norm_nonneg x]
  have hne : (𝔠.sval K).Nonempty := ⟨0, (hball 0).2 ⟨D.zero_mem_inN, by simp⟩⟩
  obtain ⟨w, hwL, hwC, hwmin⟩ := D.exists_nearest hE hK hKf hne hu
  have hCb : closure (convexHull ℝ (𝔠.sval K)) ⊆ Metric.closedBall 0 1 :=
    closure_minimal (convexHull_min (fun x hx ↦ mem_closedBall_zero_iff.2 ((hball x).1 hx).2)
      (convex_closedBall 0 1)) Metric.isClosed_closedBall
  have htC : ((‖u‖⁻¹ : ℝ) : ℂ) • u ∈ closure (convexHull ℝ (𝔠.sval K)) := by
    refine closure_mono (subset_convexHull ℝ _) (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
    have hεu := div_pos hε hupos
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
      (show max 0 (‖u‖⁻¹ - ε / ‖u‖) < ‖u‖⁻¹ from max_lt (inv_pos.2 hupos) (by linarith))
    have hq0 : (0 : ℝ) ≤ q := (le_max_left _ _).trans hq1.le
    have hq3 : ‖u‖⁻¹ - ε / ‖u‖ < q := (le_max_right _ _).trans_lt hq1
    refine ⟨((q : ℚ) : ℂ) • u, (hball _).2 ⟨?_, ?_⟩, ?_⟩
    · simpa using D.smul_mem_inN q 0 (mem_inN_of_mem_level hu)
    · rw [norm_smul]
      have : ‖((q : ℚ) : ℂ)‖ = q := by
        rw [show ((q : ℚ) : ℂ) = ((q : ℝ) : ℂ) by simp, Complex.norm_real,
          Real.norm_of_nonneg hq0]
      rw [this]
      calc (q : ℝ) * ‖u‖ ≤ ‖u‖⁻¹ * ‖u‖ := by gcongr
        _ = 1 := inv_mul_cancel₀ hupos.ne'
    · rw [dist_eq_norm]
      have e : ((‖u‖⁻¹ : ℝ) : ℂ) • u - ((q : ℚ) : ℂ) • u = ((‖u‖⁻¹ - q : ℝ) : ℂ) • u := by
        rw [← sub_smul]; congr 1; push_cast; ring
      rw [e, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      have : (‖u‖⁻¹ - q) * ‖u‖ < ε / ‖u‖ * ‖u‖ := by gcongr; linarith
      rwa [div_mul_cancel₀ _ hupos.ne'] at this
  have hwt := eq_of_nearest_unitBall hCb hu1 htC hwC (hwmin _ htC)
  have ht : ((‖u‖⁻¹ : ℝ) : ℂ) • u = ((‖v‖ : ℂ))⁻¹ • v := by
    rw [hudef, smul_smul, hun]
    congr 1
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
    have : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast hvpos.ne'
    push_cast
    field_simp
  rw [← ht, ← hwt]
  exact hwL

end DefData

end OnbCohen
