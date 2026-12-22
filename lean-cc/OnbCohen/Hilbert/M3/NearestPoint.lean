import OnbCohen.Hilbert.M3.CauchySentence
import OnbCohen.HS.DCSeq

/-!
# Nearest points inside a transitive model of ZF, without choice

`N` is a transitive set with `ω ∈ N` and `N ⊨ ZF`, `h ∈ N` a Cauchy-complete inner product space
of `N`, and `C ∈ N` a sequence of sets shrinking to a "missing point" `x*` of the completion of
`h` (the completion is taken outside `N`).

For `W ∈ N` a nonempty midpoint-closed set of vectors that `N` can well-order, the point of the
closure of `W` nearest to `x*` is an actual vector of `h`, and it is definable in `N` from
`h, P, W` where `P` is the table of distances to `x*`. No choice in `N` is used: the one
well-order of `W` picks a minimising sequence.

## Main results
* `exists_small_diam`: the parallelogram estimate, in any complex inner product space.
* `exists_distTab`, `exists_epsTab`: the two tables are in `N`.
* `IsNear`, `exists_isNear`, `IsNear.unique`, `IsNear.close`, `exists_defBy_mem_near`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen OnbCohen.HS

/-! ### Geometry -/

/-- Points of a midpoint-closed set that are almost nearest to `x` are close to each other. -/
theorem exists_small_diam {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : Set E} (x : E) (hA : A.Nonempty)
    (hmid : ∀ a ∈ A, ∀ b ∈ A, ∃ m ∈ A, m + m = a + b) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℚ, 0 < r ∧ (∃ a ∈ A, ‖a - x‖ < r) ∧
      ∀ a ∈ A, ∀ b ∈ A, ‖a - x‖ ≤ r → ‖b - x‖ ≤ r → ‖a - b‖ < ε := by
  set D := Metric.infDist x A with hD
  have hD0 : 0 ≤ D := Metric.infDist_nonneg
  have hlt : D < Real.sqrt (D ^ 2 + ε ^ 2 / 4) := by
    apply Real.lt_sqrt_of_sq_lt
    nlinarith [sq_pos_of_pos hε]
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
  have hr0 : (0 : ℝ) < r := lt_of_le_of_lt hD0 hr1
  have hrsq : (r : ℝ) ^ 2 < D ^ 2 + ε ^ 2 / 4 := (Real.lt_sqrt hr0.le).1 hr2
  refine ⟨r, by exact_mod_cast hr0, ?_, fun a ha b hb har hbr ↦ ?_⟩
  · obtain ⟨a, ha, h⟩ := (Metric.infDist_lt_iff hA).1 hr1
    exact ⟨a, ha, by rwa [← dist_eq_norm, dist_comm]⟩
  · obtain ⟨m, hm, hmm⟩ := hmid a ha b hb
    have h1 : D ≤ ‖m - x‖ := by
      rw [← dist_eq_norm, dist_comm]
      exact Metric.infDist_le_dist_of_mem hm
    have h2 := parallelogram_law_with_norm ℂ (a - x) (b - x)
    have h3 : (a - x) + (b - x) = (2 : ℝ) • (m - x) := by
      rw [two_smul]
      calc (a - x) + (b - x) = (a + b) - (x + x) := by abel
        _ = (m - x) + (m - x) := by rw [← hmm]; abel
    have h4 : (a - x) - (b - x) = a - b := by abel
    rw [h3, h4, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h2
    have h5 : ‖a - b‖ ^ 2 < ε ^ 2 := by
      nlinarith [norm_nonneg (a - x), norm_nonneg (b - x), norm_nonneg (m - x),
        mul_self_le_mul_self (norm_nonneg (a - x)) har,
        mul_self_le_mul_self (norm_nonneg (b - x)) hbr, mul_self_le_mul_self hD0 h1]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h5

/-! ### The distance atom, with its guards inside the formula -/

/-- `x`, `y` are vectors of the space `h` of `N`, `e` codes a rational `ε` and
`‖x - y‖² < ε²`. -/
def Dst (N w h x y e : ZFSet.{0}) : Prop :=
  ((w = ZFSet.omega ∧ IsIPS N h) ∧ (x ∈ ipsX h ∧ y ∈ ipsX h)) ∧
    ∃ ε : ℚ, e = ratZ ε ∧ distSq h x y < (ε : ℝ) ^ 2

variable {N : ZFSet.{0}}

theorem exists_defBy_dst (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N)
    (hG : HasGaussRat N) : ∃ φ : Lset.BoundedFormula Empty 5,
      DefBy N φ fun v ↦ Dst N (v 0) (v 1) (v 2) (v 3) (v 4) := by
  have h0 : DefByOn N (fun _ : Fin 5 → ZFSet.{0} ↦ True) _ fun v ↦ v 0 = ZFSet.omega :=
    (DefBy.isOmega hN hω (0 : Fin 5)).defByOn _
  have h1 := h0.and_of (((defByOn_isIPSBF hN hω hI hG).substW (![0, 1] : Fin 2 → Fin 5)).mono
    fun _ _ h ↦ h.2)
  have h2 := h1.and_of (((defByOn_spaceMemAt hN (1 : Fin 5) 2).and
    (defByOn_spaceMemAt hN (1 : Fin 5) 3)).mono fun _ _ h ↦ h.2.2)
  have h3 := h2.and_of ((M3.defByOn_distLtBF hN hω hI).mono
    fun _ _ h ↦ ⟨h.2.1.1, h.2.1.2, h.2.2.1, h.2.2.2⟩)
  exact ⟨_, h3.toDefBy fun _ _ ↦ trivial⟩

theorem dst_iff {h x y : ZFSet.{0}} (hh : IsIPS N h) (hx : x ∈ ipsX h) (hy : y ∈ ipsX h)
    (ε : ℚ) : Dst N ZFSet.omega h x y (ratZ ε) ↔ distSq h x y < (ε : ℝ) ^ 2 := by
  constructor
  · rintro ⟨-, q, hq, hlt⟩
    rwa [ratZ_injective hq]
  · exact fun hlt ↦ ⟨⟨⟨rfl, hh⟩, hx, hy⟩, ε, rfl, hlt⟩

/-! ### Vectors in the completion -/

section Completion

variable {h : ZFSet.{0}} (hh : IsIPS N h)

/-- The vector `t` in the completion (`0` if `t` is not a vector of `h`). -/
noncomputable def jv (t : ZFSet.{0}) : HilbCompletion N h hh :=
  open Classical in if ht : t ∈ ipsX h then embed hh ⟨t, ht⟩ else 0

theorem jv_of_mem {t : ZFSet.{0}} (ht : t ∈ ipsX h) : jv hh t = embed hh ⟨t, ht⟩ := by
  rw [jv, dite_eq_left ht]

theorem distSq_lt_iff {x y : ZFSet.{0}} (hx : x ∈ ipsX h) (hy : y ∈ ipsX h) (ε : ℚ) :
    distSq h x y < (ε : ℝ) ^ 2 ↔ ‖jv hh x - jv hh y‖ < |(ε : ℝ)| := by
  rw [jv_of_mem hh hx, jv_of_mem hh hy, ← norm_sub_embed_sq hh ⟨x, hx⟩ ⟨y, hy⟩, sq_lt_sq,
    abs_norm]

theorem jv_injOn {x y : ZFSet.{0}} (hx : x ∈ ipsX h) (hy : y ∈ ipsX h)
    (e : jv hh x = jv hh y) : x = y := by
  rw [jv_of_mem hh hx, jv_of_mem hh hy] at e
  exact congrArg Subtype.val (embed_injective hh e)

end Completion

/-! ### The two tables -/

section Tables

variable (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
  (hZF : letI := setStr N; {x // x ∈ N} ⊨ ZF Lset)
include hN hω hZF

/-- `t` is within `|q|` of the missing point of `C`: some `C_m` is within `|q|` of `t`. -/
def Within (h C : ZFSet.{0}) (q : ℚ) (t : ZFSet.{0}) : Prop :=
  t ∈ ipsX h ∧ ∃ m : ℕ, ∀ c ∈ funApp C (natZ m), distSq h t c < (q : ℝ) ^ 2

/-- The set of all codes of rationals is contained in an element of `N`. -/
private theorem exists_rat_bound : ∃ A ∈ N, ∀ q : ℚ, ratZ q ∈ A := by
  refine ⟨_, prod_mem_of_ZF hN hω hZF (prod_mem_of_ZF hN hω hZF hω hω) hω, fun q ↦ ?_⟩
  refine ZFSet.pair_mem_prod.2 ⟨?_, natZ_mem_omega _⟩
  generalize q.num = i
  cases i <;> exact ZFSet.pair_mem_prod.2 ⟨natZ_mem_omega _, natZ_mem_omega _⟩

/-- **The table of distances to the missing point is in `N`.** -/
theorem exists_distTab {h C : ZFSet.{0}} (hhN : h ∈ N) (hh : IsIPS N h) (hC : C ∈ N)
    (hCf : IsFunOn ZFSet.omega C) (hsub : ∀ n : ℕ, funApp C (natZ n) ⊆ ipsX h)
    (hne : ∀ n : ℕ, ∃ x, x ∈ funApp C (natZ n)) :
    ∃ P ∈ N, ∀ a t, ZFSet.pair a t ∈ P ↔ ∃ q : ℚ, a = ratZ q ∧ Within h C q t := by
  have hI := insertClosed_of_ZF_set hN hZF
  obtain ⟨φ, hφ⟩ := exists_defBy_dst hN hω hI (hasGaussRat_of_ZF hN hω hZF)
  obtain ⟨A, hAN, hA⟩ := exists_rat_bound hN hω hZF
  have hXN : ipsX h ∈ N := hh.ipsX_mem_N hN
  -- context after the binders: `c, D, n, t, q, z, ω, h, C`
  have hd : DefBy N _ (fun v : Fin 4 → ZFSet.{0} ↦ ∃ q ∈ N, ∃ t ∈ N, v 0 = ZFSet.pair q t ∧
      ∃ n ∈ N, ∃ D ∈ N, ZFSet.pair n D ∈ v 3 ∧ ∀ c ∈ N, c ∈ D → Dst N (v 1) (v 2) t c q) :=
    ((DefBy.isPair hN (k := 6) 2 1 0).and
      (((DefBy.pairIn hN (k := 8) 1 0 7).and
        ((DefBy.mem (k := 9) 0 1).imp (hφ.subst (k := 9) ![6, 7, 3, 0, 4])).all).ex.ex)).ex.ex
  have hP := sep_mem_of_defBy hN hZF hd ![ZFSet.omega, h, C]
    (fun i ↦ by fin_cases i <;> assumption) (prod_mem_of_ZF hN hω hZF hAN hXN)
  refine ⟨_, hP, fun a t ↦ ?_⟩
  rw [ZFSet.mem_sep, ZFSet.pair_mem_prod]
  constructor
  · rintro ⟨-, q, -, t', -, he, n, -, D, -, hnD, hD⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 he
    obtain ⟨n', hn', y, hy⟩ := hCf.1 _ hnD
    obtain ⟨rfl, -⟩ := ZFSet.pair_inj.1 hy
    obtain ⟨m, rfl⟩ := mem_omega_iff.1 hn'
    have hDe : funApp C (natZ m) = D := funApp_eq_of_mem hCf hn' hnD
    obtain ⟨c, hc⟩ := hne m
    have hCmN : funApp C (natZ m) ∈ N := hDe ▸ (pair_mem_N hN hC hnD).2
    obtain ⟨⟨-, ht, -⟩, q, rfl, -⟩ := hD c (hN.mem_trans hc hCmN) (hDe ▸ hc)
    refine ⟨q, rfl, ht, m, fun c hc ↦ ?_⟩
    exact (dst_iff hh ht (hsub m hc) q).1 (hD c (hN.mem_trans hc hCmN) (hDe ▸ hc))
  · rintro ⟨q, rfl, ht, m, hm⟩
    have hp := pair_funApp_mem hCf (natZ_mem_omega m)
    exact ⟨⟨hA q, ht⟩, ratZ q, hN.mem_trans (hA q) hAN, t, hN.mem_trans ht hXN, rfl,
      natZ m, hN.mem_trans (natZ_mem_omega m) hω, _, (pair_mem_N hN hC hp).2, hp,
      fun c _ hc ↦ (dst_iff hh ht (hsub m hc) q).2 (hm c hc)⟩

/-- The tolerances `1/(k+1)`. -/
def tol (k : ℕ) : ℚ := ((k + 1 : ℕ) : ℚ)⁻¹

omit hN hω hZF in
theorem tol_pos (k : ℕ) : 0 < tol k := by
  rw [tol]; positivity

omit hN hω hZF in
theorem exists_tol_lt {ε : ℝ} (hε : 0 < ε) : ∃ k, ∀ j, k ≤ j → (tol j : ℝ) < ε := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine ⟨k, fun j hj ↦ lt_of_le_of_lt ?_ hk⟩
  have h1 : (k : ℝ) ≤ j := by exact_mod_cast hj
  rw [tol, one_div]
  push_cast
  exact inv_anti₀ (by positivity) (by linarith)

omit hN hω hZF in
private theorem ratZ_tol (k : ℕ) : ratZ (tol k) = ZFSet.pair (intZ 1) (natZ (k + 1)) := by
  have h1 : (tol k).num = 1 := by
    rw [tol]; exact Rat.inv_natCast_num_of_pos (Nat.succ_pos k)
  have h2 : (tol k).den = k + 1 := by
    rw [tol]; exact Rat.inv_natCast_den_of_pos (Nat.succ_pos k)
  rw [ratZ, h1, h2]

/-- **The table `k ↦ 1/(k+1)` is in `N`.** -/
theorem exists_epsTab : ∃ e ∈ N, ∀ a b, ZFSet.pair a b ∈ e ↔
    ∃ k : ℕ, a = natZ k ∧ b = ratZ (tol k) := by
  have hI := insertClosed_of_ZF_set hN hZF
  obtain ⟨A, hAN, hA⟩ := exists_rat_bound hN hω hZF
  have h1N : intZ 1 ∈ N := intZ_mem_of_insertClosed hI (empty_mem_of_omega_mem hN hω) 1
  have hd : DefBy N _ (fun v : Fin 2 → ZFSet.{0} ↦ ∃ a ∈ N, ∃ b ∈ N, ∃ s ∈ N,
      v 0 = ZFSet.pair a b ∧ b = ZFSet.pair (v 1) s ∧ s = insert a a) :=
    ((DefBy.isPair hN (k := 5) 3 2 1).and
      ((DefBy.isPair hN 1 4 0).and (DefBy.isSucc hN 0 2))).ex.ex.ex
  have he := sep_mem_of_defBy hN hZF hd ![intZ 1] (fun i ↦ by fin_cases i; exact h1N)
    (prod_mem_of_ZF hN hω hZF hω hAN)
  refine ⟨_, he, fun a b ↦ ?_⟩
  rw [ZFSet.mem_sep, ZFSet.pair_mem_prod]
  constructor
  · rintro ⟨⟨ha, -⟩, a', -, b', -, s, -, e1, e2, e3⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e1
    obtain ⟨k, rfl⟩ := mem_omega_iff.1 ha
    refine ⟨k, rfl, ?_⟩
    rw [ratZ_tol, natZ_succ, ← e3]
    exact e2
  · rintro ⟨k, rfl, rfl⟩
    exact ⟨⟨natZ_mem_omega k, hA _⟩, natZ k, hN.mem_trans (natZ_mem_omega k) hω, _,
      hN.mem_trans (hA _) hAN, natZ (k + 1), hN.mem_trans (natZ_mem_omega _) hω, rfl,
      ratZ_tol k, natZ_succ k⟩

end Tables

/-! ### Nearest points -/

/-- `y` is the point of the closure of `W` nearest to the missing point of `C`. -/
def IsNear (h C W y : ZFSet.{0}) : Prop :=
  y ∈ ipsX h ∧ ∀ k : ℕ, ∃ q : ℚ, (∃ s ∈ W, Within h C q s) ∧
    ∀ s ∈ W, Within h C q s → distSq h s y < (tol k : ℝ) ^ 2

section Near

variable {h : ZFSet.{0}} (hh : IsIPS N h) {C : ZFSet.{0}}

/-- `x` is the missing point: the sets `C_n` shrink to `x` in the completion. -/
def ShrinksTo (C : ZFSet.{0}) (x : HilbCompletion N h hh) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, ∀ c ∈ funApp C (natZ m), ‖jv hh c - x‖ < ε

variable (hsub : ∀ n : ℕ, funApp C (natZ n) ⊆ ipsX h)
  (hne : ∀ n : ℕ, ∃ x, x ∈ funApp C (natZ n))
  (hdec : ∀ n : ℕ, funApp C (natZ (n + 1)) ⊆ funApp C (natZ n))

theorem Within.mono {q r : ℚ} (hqr : |(q : ℝ)| ≤ |(r : ℝ)|) {t : ZFSet.{0}}
    (ht : Within h C q t) : Within h C r t :=
  ⟨ht.1, ht.2.imp fun _ hm c hc ↦ (hm c hc).trans_le (sq_le_sq.2 hqr)⟩

include hsub in
theorem within_of_norm_lt {x : HilbCompletion N h hh} (hx : ShrinksTo hh C x) {q : ℚ}
    {t : ZFSet.{0}} (ht : t ∈ ipsX h) (hlt : ‖jv hh t - x‖ < |(q : ℝ)|) : Within h C q t := by
  obtain ⟨m, hm⟩ := hx _ (sub_pos.2 hlt)
  refine ⟨ht, m, fun c hc ↦ (distSq_lt_iff hh ht (hsub m hc) q).2 ?_⟩
  calc ‖jv hh t - jv hh c‖ ≤ ‖jv hh t - x‖ + ‖x - jv hh c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < |(q : ℝ)| := by
      have := hm c hc
      rw [norm_sub_rev] at this
      linarith

include hdec in
private theorem mono_C {n m : ℕ} (hnm : n ≤ m) : funApp C (natZ m) ⊆ funApp C (natZ n) := by
  induction m, hnm using Nat.le_induction with
  | base => exact fun _ hx ↦ hx
  | succ m _ ih => exact fun _ hx ↦ ih (hdec m hx)

include hsub hne hdec in
theorem Within.norm_le {x : HilbCompletion N h hh} (hx : ShrinksTo hh C x) {q : ℚ}
    {t : ZFSet.{0}} (ht : Within h C q t) : ‖jv hh t - x‖ ≤ |(q : ℝ)| := by
  obtain ⟨htX, m, hm⟩ := ht
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := hx ε hε
  obtain ⟨c, hc⟩ := hne (max m n)
  have h1 := (distSq_lt_iff hh htX (hsub _ hc) q).1 (hm c (mono_C hdec (le_max_left m n) hc))
  have h2 := hn c (mono_C hdec (le_max_right m n) hc)
  calc ‖jv hh t - x‖ ≤ ‖jv hh t - jv hh c‖ + ‖jv hh c - x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ |(q : ℝ)| + ε := by linarith

variable {W : ZFSet.{0}} (hW : W ⊆ ipsX h)

include hh hW in
/-- There is at most one nearest point. -/
theorem IsNear.unique {y y' : ZFSet.{0}} (hy : IsNear h C W y) (hy' : IsNear h C W y') :
    y = y' := by
  refine jv_injOn hh hy.1 hy'.1 (sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg _))))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_tol_lt (half_pos hε)
  obtain ⟨q, ⟨s, hsW, hs⟩, hq⟩ := hy.2 k
  obtain ⟨q', ⟨s', hsW', hs'⟩, hq'⟩ := hy'.2 k
  obtain ⟨u, huW, hu, hu'⟩ : ∃ u ∈ W, Within h C q u ∧ Within h C q' u := by
    rcases le_total |(q : ℝ)| |(q' : ℝ)| with hle | hle
    · exact ⟨s, hsW, hs, hs.mono hle⟩
    · exact ⟨s', hsW', hs'.mono hle, hs'⟩
  have h1 := (distSq_lt_iff hh (hW huW) hy.1 _).1 (hq u huW hu)
  have h2 := (distSq_lt_iff hh (hW huW) hy'.1 _).1 (hq' u huW hu')
  rw [abs_of_pos (by exact_mod_cast tol_pos k)] at h1 h2
  have h3 := hk k le_rfl
  rw [norm_sub_rev] at h1
  calc ‖jv hh y - jv hh y'‖ ≤ ‖jv hh y - jv hh u‖ + ‖jv hh u - jv hh y'‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 0 + ε := by linarith

include hsub hne hdec hW in
/-- If `W` has a point within `ε` of the missing point, the nearest point is within `2ε`. -/
theorem IsNear.close {x : HilbCompletion N h hh} (hx : ShrinksTo hh C x) {y : ZFSet.{0}}
    (hy : IsNear h C W y) {ε : ℚ} (hε : 0 < ε) {c : ZFSet.{0}} (hcW : c ∈ W)
    (hc : ‖jv hh c - x‖ < ε) : ‖jv hh y - x‖ < 2 * ε := by
  have hεR : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨k, hk⟩ := exists_tol_lt hεR
  obtain ⟨q, ⟨s, hsW, hs⟩, hq⟩ := hy.2 k
  obtain ⟨u, huW, hu, hux⟩ : ∃ u ∈ W, Within h C q u ∧ ‖jv hh u - x‖ ≤ ε := by
    rcases le_total |(q : ℝ)| |(ε : ℝ)| with hle | hle
    · exact ⟨s, hsW, hs, (hs.norm_le hh hsub hne hdec hx).trans
        (hle.trans (abs_of_pos hεR).le)⟩
    · exact ⟨c, hcW, (within_of_norm_lt hh hsub hx (hW hcW)
        (by rwa [abs_of_pos hεR])).mono hle, hc.le⟩
  have h1 := (distSq_lt_iff hh (hW huW) hy.1 _).1 (hq u huW hu)
  rw [abs_of_pos (by exact_mod_cast tol_pos k), norm_sub_rev] at h1
  have h3 := hk k le_rfl
  calc ‖jv hh y - x‖ ≤ ‖jv hh y - jv hh u‖ + ‖jv hh u - x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < 2 * ε := by linarith

end Near

section InModel

variable (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
  (hZF : letI := setStr N; {x // x ∈ N} ⊨ ZF Lset)
include hN hω hZF

/-- **The nearest point exists in the space.** `W ∈ N` is a nonempty midpoint-closed set of
vectors with a well-order `o ∈ N`; the space is only Cauchy-complete in `N`. -/
theorem exists_isNear {h C W o : ZFSet.{0}} (hhN : h ∈ N) (hc : IsCauchyHilbN N h) (hC : C ∈ N)
    (hCf : IsFunOn ZFSet.omega C) (hsub : ∀ n : ℕ, funApp C (natZ n) ⊆ ipsX h)
    (hne : ∀ n : ℕ, ∃ x, x ∈ funApp C (natZ n))
    (hdec : ∀ n : ℕ, funApp C (natZ (n + 1)) ⊆ funApp C (natZ n))
    {x : HilbCompletion N h hc.isIPS} (hx : ShrinksTo hc.isIPS C x)
    (hWN : W ∈ N) (hW : W ⊆ ipsX h) (hWne : ∃ s, s ∈ W)
    (hmid : ∀ a ∈ W, ∀ b ∈ W, ∃ m ∈ W, vadd h m m = vadd h a b)
    (hoN : o ∈ N) (hmin : ∀ A ⊆ W, (∃ s, s ∈ A) → ∃ s ∈ A, ∀ s' ∈ A, ZFSet.pair s' s ∉ o)
    (htri : ∀ s ∈ W, ∀ s' ∈ W, s ≠ s' → ZFSet.pair s s' ∈ o ∨ ZFSet.pair s' s ∈ o) :
    ∃ y, IsNear h C W y := by
  have hh := hc.isIPS
  have hI := insertClosed_of_ZF_set hN hZF
  obtain ⟨φ, hφ⟩ := exists_defBy_dst hN hω hI (hasGaussRat_of_ZF hN hω hZF)
  obtain ⟨P, hPN, hP⟩ := exists_distTab hN hω hZF hhN hh hC hCf hsub hne
  obtain ⟨e, heN, he⟩ := exists_epsTab hN hω hZF
  have hnat : ∀ n : ℕ, natZ n ∈ N := fun n ↦ hN.mem_trans (natZ_mem_omega n) hω
  have hrat : ∀ q : ℚ, ratZ q ∈ N := ratZ_mem_of_insertClosed hI (empty_mem_of_omega_mem hN hω)
  have hWel : ∀ s ∈ W, s ∈ N := fun s hs ↦ hN.mem_trans hs hWN
  -- `T = {(k, t) : t` is `|q|`-near for some `q` whose `|q|`-near part of `W` is `1/(k+1)`-small`}`
  -- context: `s', s, q, ε, t, k, z, ω, h, P, W, e`
  have hd : DefBy N _ (fun v : Fin 6 → ZFSet.{0} ↦ ∃ k ∈ N, ∃ t ∈ N, ∃ ε ∈ N, ∃ q ∈ N,
      (v 0 = ZFSet.pair k t ∧ (ZFSet.pair k ε ∈ v 5 ∧ (t ∈ v 4 ∧ ZFSet.pair q t ∈ v 3))) ∧
      ∀ s ∈ N, ∀ s' ∈ N, (s ∈ v 4 ∧ s' ∈ v 4) ∧ (ZFSet.pair q s ∈ v 3 ∧ ZFSet.pair q s' ∈ v 3) →
        Dst N (v 1) (v 2) s s' ε) :=
    (((DefBy.isPair hN (k := 10) 4 3 2).and ((DefBy.pairIn hN 3 1 9).and
      ((DefBy.mem 2 8).and (DefBy.pairIn hN 0 2 7)))).and
      ((((DefBy.mem (k := 12) 1 10).and (DefBy.mem 0 10)).and
        ((DefBy.pairIn hN 2 1 9).and (DefBy.pairIn hN 2 0 9))).imp
        (hφ.subst (k := 12) ![7, 8, 1, 0, 3])).all.all).ex.ex.ex.ex
  have hTN := sep_mem_of_defBy hN hZF hd ![ZFSet.omega, h, P, W, e]
    (fun i ↦ by fin_cases i <;> assumption) (prod_mem_of_ZF hN hω hZF hω hWN)
  set T : ZFSet.{0} := (ZFSet.prod ZFSet.omega W).sep _ with hTdef
  have hT : ∀ (k : ℕ) (t : ZFSet.{0}), ZFSet.pair (natZ k) t ∈ T ↔ t ∈ W ∧ ∃ q : ℚ,
      Within h C q t ∧ ∀ s ∈ W, ∀ s' ∈ W, Within h C q s → Within h C q s' →
        distSq h s s' < (tol k : ℝ) ^ 2 := by
    intro k t
    rw [hTdef, ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨-, k', -, t', -, ε, -, q, -, ⟨e1, e2, htW, hqt⟩, hall⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e1
      obtain ⟨j, hj, rfl⟩ := (he _ _).1 e2
      obtain rfl := natZ_injective hj
      obtain ⟨q, rfl, hqt'⟩ := (hP _ _).1 hqt
      refine ⟨htW, q, hqt', fun s hs s' hs' h1 h2 ↦ ?_⟩
      exact (dst_iff hh (hW hs) (hW hs') _).1 (hall s (hWel s hs) s' (hWel s' hs')
        ⟨⟨hs, hs'⟩, (hP _ _).2 ⟨q, rfl, h1⟩, (hP _ _).2 ⟨q, rfl, h2⟩⟩)
    · rintro ⟨htW, q, hqt, hall⟩
      refine ⟨⟨natZ_mem_omega k, htW⟩, natZ k, hnat k, t, hWel t htW, ratZ (tol k), hrat _,
        ratZ q, hrat q, ⟨rfl, (he _ _).2 ⟨k, rfl, rfl⟩, htW, (hP _ _).2 ⟨q, rfl, hqt⟩⟩, ?_⟩
      rintro s - s' - ⟨⟨hs, hs'⟩, h1, h2⟩
      obtain ⟨q1, e1, h1⟩ := (hP _ _).1 h1
      obtain ⟨q2, e2, h2⟩ := (hP _ _).1 h2
      obtain rfl := ratZ_injective e1
      obtain rfl := ratZ_injective e2
      exact (dst_iff hh (hW hs) (hW hs') _).2 (hall s hs s' hs' h1 h2)
  -- every row of `T` is nonempty
  have hTne : ∀ k : ℕ, ∃ t, ZFSet.pair (natZ k) t ∈ T := by
    intro k
    have hmid' : ∀ a ∈ jv hh '' {t | t ∈ W}, ∀ b ∈ jv hh '' {t | t ∈ W},
        ∃ m ∈ jv hh '' {t | t ∈ W}, m + m = a + b := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      obtain ⟨m, hm, hmm⟩ := hmid a ha b hb
      refine ⟨_, ⟨m, hm, rfl⟩, ?_⟩
      rw [jv_of_mem hh (hW hm), jv_of_mem hh (hW ha), jv_of_mem hh (hW hb), ← embed_vadd,
        ← embed_vadd]
      exact congrArg _ (Subtype.ext hmm)
    obtain ⟨s₀, hs₀⟩ := hWne
    obtain ⟨r, hr0, ⟨_, ⟨t, ht, rfl⟩, htr⟩, hsmall⟩ := exists_small_diam x
      (A := jv hh '' {t | t ∈ W}) ⟨_, s₀, hs₀, rfl⟩ hmid' (ε := (tol k : ℝ))
      (by exact_mod_cast tol_pos k)
    have habs : |(r : ℝ)| = r := abs_of_pos (by exact_mod_cast hr0)
    refine ⟨t, (hT k t).2 ⟨ht, r, within_of_norm_lt hh hsub hx (hW ht) (by rwa [habs]), ?_⟩⟩
    intro s hs s' hs' h1 h2
    rw [distSq_lt_iff hh (hW hs) (hW hs'), abs_of_pos (by exact_mod_cast tol_pos k)]
    exact hsmall _ ⟨s, hs, rfl⟩ _ ⟨s', hs', rfl⟩
      (habs ▸ h1.norm_le hh hsub hne hdec hx) (habs ▸ h2.norm_le hh hsub hne hdec hx)
  -- the sequence of least elements
  have hd' : DefBy N _ (fun v : Fin 3 → ZFSet.{0} ↦ ∃ k ∈ N, ∃ t ∈ N, v 0 = ZFSet.pair k t ∧
      ∀ s ∈ N, ZFSet.pair k s ∈ v 1 → ¬ ZFSet.pair s t ∈ v 2) :=
    ((DefBy.isPair hN (k := 5) 2 1 0).and
      ((DefBy.pairIn hN (k := 6) 2 0 4).imp (DefBy.pairIn hN 0 1 5).not).all).ex.ex
  have hfN := sep_mem_of_defBy hN hZF hd' ![T, o] (fun i ↦ by fin_cases i <;> assumption) hTN
  set f : ZFSet.{0} := T.sep _ with hfdef
  have hf : ∀ (k : ℕ) (t : ZFSet.{0}), ZFSet.pair (natZ k) t ∈ f ↔
      ZFSet.pair (natZ k) t ∈ T ∧ ∀ s, ZFSet.pair (natZ k) s ∈ T → ZFSet.pair s t ∉ o := by
    intro k t
    rw [hfdef, ZFSet.mem_sep]
    refine and_congr_right fun htT ↦ ⟨?_, fun hall ↦ ?_⟩
    · rintro ⟨k', -, t', -, e1, hall⟩ s hs
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e1
      exact hall s (pair_mem_N hN hTN hs).2 hs
    · exact ⟨natZ k, hnat k, t, (pair_mem_N hN hTN htT).2, rfl, fun s _ hs ↦ hall s hs⟩
  have hff : IsFunOn ZFSet.omega f := by
    refine ⟨fun z hz ↦ ?_, fun n hn ↦ ?_⟩
    · obtain ⟨j, hj, y, -, rfl⟩ := ZFSet.mem_prod.1 (ZFSet.mem_sep.1 (ZFSet.mem_sep.1 hz).1).1
      exact ⟨j, hj, y, rfl⟩
    · obtain ⟨k, rfl⟩ := mem_omega_iff.1 hn
      obtain ⟨t, ht, hleast⟩ := hmin (W.sep fun t ↦ ZFSet.pair (natZ k) t ∈ T)
        (fun t ht ↦ (ZFSet.mem_sep.1 ht).1) (by
          obtain ⟨t, ht⟩ := hTne k
          exact ⟨t, ZFSet.mem_sep.2 ⟨((hT k t).1 ht).1, ht⟩⟩)
      have hin : ∀ s, ZFSet.pair (natZ k) s ∈ T →
          s ∈ W.sep fun t ↦ ZFSet.pair (natZ k) t ∈ T := fun s hs ↦
        ZFSet.mem_sep.2 ⟨((hT k s).1 hs).1, hs⟩
      obtain ⟨htW, htT⟩ := ZFSet.mem_sep.1 ht
      refine ⟨t, (hf k t).2 ⟨htT, fun s hs ↦ hleast s (hin s hs)⟩, fun t' ht' ↦ ?_⟩
      obtain ⟨htT', hleast'⟩ := (hf k t').1 ht'
      by_contra hne'
      rcases htri t' ((hT k t').1 htT').1 t htW hne' with h1 | h1
      · exact hleast t' (hin t' htT') h1
      · exact hleast' t htT h1
  have hfa : ∀ k : ℕ, ZFSet.pair (natZ k) (funApp f (natZ k)) ∈ T := fun k ↦
    ((hf k _).1 (pair_funApp_mem hff (natZ_mem_omega k))).1
  have hfW : ∀ k : ℕ, funApp f (natZ k) ∈ W := fun k ↦ ((hT k _).1 (hfa k)).1
  have habsT : ∀ k : ℕ, |(tol k : ℝ)| = tol k := fun k ↦
    abs_of_pos (by exact_mod_cast tol_pos k)
  -- it is a Cauchy sequence
  obtain ⟨y, hyX, hy⟩ := hc.complete f hfN hff (fun n ↦ hW (hfW n)) (fun ε hε ↦ by
    obtain ⟨n, hn⟩ := exists_tol_lt (ε := (ε : ℝ)) (by exact_mod_cast hε)
    refine ⟨n, fun m k hm hk ↦ ?_⟩
    obtain ⟨-, q, hq, hqs⟩ := (hT m _).1 (hfa m)
    obtain ⟨-, q', hq', hqs'⟩ := (hT k _).1 (hfa k)
    rw [distSq_lt_iff hh (hW (hfW m)) (hW (hfW k)), abs_of_pos (by exact_mod_cast hε)]
    rcases le_total |(q : ℝ)| |(q' : ℝ)| with hle | hle
    · have := (distSq_lt_iff hh (hW (hfW m)) (hW (hfW k)) _).1
        (hqs' _ (hfW m) _ (hfW k) (hq.mono hle) hq')
      rw [habsT] at this
      exact this.trans (hn k hk)
    · have := (distSq_lt_iff hh (hW (hfW m)) (hW (hfW k)) _).1
        (hqs _ (hfW m) _ (hfW k) hq (hq'.mono hle))
      rw [habsT] at this
      exact this.trans (hn m hm))
  -- its limit is the nearest point
  refine ⟨y, hyX, fun k ↦ ?_⟩
  have hk0 : (0 : ℝ) < tol k := by exact_mod_cast tol_pos k
  obtain ⟨n, hn⟩ := exists_tol_lt (half_pos hk0)
  obtain ⟨m, hm⟩ := hy (tol k / 2) (half_pos (tol_pos k))
  obtain ⟨-, q, hq, hqs⟩ := (hT (max n m) _).1 (hfa (max n m))
  refine ⟨q, ⟨_, hfW (max n m), hq⟩, fun s hs hsq ↦ ?_⟩
  have h1 := (distSq_lt_iff hh (hW hs) (hW (hfW _)) _).1 (hqs s hs _ (hfW (max n m)) hsq hq)
  have h2 := (distSq_lt_iff hh (hW (hfW _)) hyX _).1 (hm (max n m) (le_max_right _ _))
  rw [habsT] at h1
  rw [abs_of_pos (by exact_mod_cast half_pos (tol_pos k))] at h2
  push_cast at h2
  have h3 := hn (max n m) (le_max_left _ _)
  rw [distSq_lt_iff hh (hW hs) hyX, habsT]
  calc ‖jv hh s - jv hh y‖ ≤ ‖jv hh s - jv hh (funApp f (natZ (max n m)))‖ +
        ‖jv hh (funApp f (natZ (max n m))) - jv hh y‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < tol k := by linarith

/-- **The nearest point is definable**: one formula describes its elements from the parameters
`ω, h, P, W, e`. -/
theorem exists_defBy_mem_near : ∃ φ : Lset.BoundedFormula Empty 6,
    ∃ R : (Fin 6 → ZFSet.{0}) → Prop, DefBy N φ R ∧
      ∀ {h C W P e y : ZFSet.{0}}, IsIPS N h → W ∈ N → W ⊆ ipsX h →
        (∀ a t, ZFSet.pair a t ∈ P ↔ ∃ q : ℚ, a = ratZ q ∧ Within h C q t) →
        (∀ a b, ZFSet.pair a b ∈ e ↔ ∃ k : ℕ, a = natZ k ∧ b = ratZ (tol k)) →
        IsNear h C W y →
        ∀ z, z ∈ y ↔ R (Matrix.vecCons z ![ZFSet.omega, h, P, W, e]) := by
  have hI := insertClosed_of_ZF_set hN hZF
  have hnat : ∀ n : ℕ, natZ n ∈ N := fun n ↦ hN.mem_trans (natZ_mem_omega n) hω
  have hrat : ∀ q : ℚ, ratZ q ∈ N := ratZ_mem_of_insertClosed hI (empty_mem_of_omega_mem hN hω)
  obtain ⟨φ, hφ⟩ := exists_defBy_dst hN hω hI (hasGaussRat_of_ZF hN hω hZF)
  -- context: `s, q, ε, k, y, z, ω, h, P, W, e`
  have hd : DefBy N _ (fun v : Fin 6 → ZFSet.{0} ↦ ∃ y ∈ N, v 0 ∈ y ∧
      ∀ k ∈ N, ∀ ε ∈ N, ZFSet.pair k ε ∈ v 5 → ∃ q ∈ N,
        (∃ s ∈ N, s ∈ v 4 ∧ ZFSet.pair q s ∈ v 3) ∧
        ∀ s ∈ N, s ∈ v 4 ∧ ZFSet.pair q s ∈ v 3 → Dst N (v 1) (v 2) s y ε) :=
    ((DefBy.mem (k := 7) 1 0).and
      ((DefBy.pairIn hN (k := 9) 1 0 8).imp
        ((((DefBy.mem (k := 11) 0 9).and (DefBy.pairIn hN 1 0 8)).ex.and
          (((DefBy.mem (k := 11) 0 9).and (DefBy.pairIn hN 1 0 8)).imp
            (hφ.subst (k := 11) ![6, 7, 0, 4, 2])).all).ex)).all.all).ex
  refine ⟨_, _, hd, ?_⟩
  intro h C W P e y hh hWN hW hP he hy z
  have hWel : ∀ s ∈ W, s ∈ N := fun s hs ↦ hN.mem_trans hs hWN
  constructor
  · intro hz
    refine ⟨y, hh.mem_N_of_mem_ipsX hN hy.1, hz, ?_⟩
    rintro k - ε - hkε
    obtain ⟨j, rfl, rfl⟩ := (he _ _).1 hkε
    obtain ⟨q, ⟨s, hsW, hs⟩, hq⟩ := hy.2 j
    refine ⟨ratZ q, hrat q, ⟨s, hWel s hsW, hsW, (hP _ _).2 ⟨q, rfl, hs⟩⟩, ?_⟩
    rintro s' - ⟨hs'W, hs'⟩
    obtain ⟨q', e1, hs'⟩ := (hP _ _).1 hs'
    obtain rfl := ratZ_injective e1
    exact (dst_iff hh (hW hs'W) hy.1 _).2 (hq s' hs'W hs')
  · rintro ⟨y', -, hz, hall⟩
    have hy'X : y' ∈ ipsX h := by
      obtain ⟨q, -, ⟨s, hsN, hs⟩, hq⟩ := hall (natZ 0) (hnat 0) (ratZ (tol 0)) (hrat _)
        ((he _ _).2 ⟨0, rfl, rfl⟩)
      exact (hq s hsN hs).1.2.2
    have hy' : IsNear h C W y' := by
      refine ⟨hy'X, fun k ↦ ?_⟩
      obtain ⟨q, -, ⟨s, -, hsW, hs⟩, hq⟩ := hall (natZ k) (hnat k) (ratZ (tol k)) (hrat _)
        ((he _ _).2 ⟨k, rfl, rfl⟩)
      obtain ⟨q, rfl, hsq⟩ := (hP _ _).1 hs
      exact ⟨q, ⟨s, hsW, hsq⟩, fun s' hs'W hs' ↦ (dst_iff hh (hW hs'W) hy'X _).1
        (hq s' (hWel s' hs'W) ⟨hs'W, (hP _ _).2 ⟨q, rfl, hs'⟩⟩)⟩
    rw [hy.unique hh hW hy']
    exact hz

end InModel

end OnbCohen.Hilbert
