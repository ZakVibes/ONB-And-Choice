import OnbCohen.Definable

/-!
# (H1) + (F3): the least-norm point (Stage 2, Push 9b)

Proves `DefData.exists_leastNorm`, with exactly the statement of the `SymmetricSystem` field
`exists_leastNorm`, from the Stage 2 primitives `DefData`.

**Plan** (design `stage2-design.md`). For `A = K̇^G ∩ H^N` let `T = closure (hullQ A)` (closure in
the completion) and `C^N = T ∩ H^N`, the closed rational convex hull of `A` in `N`.
* *Analysis, no `DefData`* (section `NearSet`): for a closed convex `T`, a set `N` with
  `T ⊆ closure (T ∩ N)` and a base point `v`, the sets
  `nearSet T N v n = {x ∈ T ∩ N : ∀ y ∈ T ∩ N, ‖x - v‖² ≤ ‖y - v‖² + 1/(n+1)}`
  are nonempty, nested, closed in `N`, with diameters → 0 (parallelogram law), and a point in all
  of them is the unique nearest point of `T` to `v`. Stated for a general base point `v`; only
  `v = 0` is used (Push 9c's `exists_proj` calls `exists_leastNorm` on a translate instead).
* *Density* (section `HullQ`): `closure (hullQ A) = closure (convexHull ℝ A)` (rational weights
  approximate real ones), so `T` is Lean's closed convex hull.
* *Definability*: `nearSet T inN 0 n` is defined by one `Fml 1 1 1` (`leastF`) from the set
  parameter `K̇`, so `sigma_complete` gives a point `z` in all of them; `z` is the unique `N`-vector
  satisfying `∀ n, leastF`, so `mem_level_of_unique` puts it in `S_E`.
-/

namespace OnbCohen

open Equiv

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### The parallelogram step -/

/-- The parallelogram step of H1: if `‖x‖², ‖y‖² ≤ d² + ε` and `‖x + y‖ ≥ 2d`, then
`‖x - y‖² ≤ 4ε`. -/
theorem sub_sq_le_of_mid {x y : H} {d ε : ℝ} (hd : 0 ≤ d) (hx : ‖x‖ ^ 2 ≤ d ^ 2 + ε)
    (hy : ‖y‖ ^ 2 ≤ d ^ 2 + ε) (hm : 2 * d ≤ ‖x + y‖) : ‖x - y‖ ^ 2 ≤ 4 * ε := by
  have hp := parallelogram_law_with_norm ℂ x y
  have h2 : (2 * d) ^ 2 ≤ ‖x + y‖ ^ 2 := pow_le_pow_left₀ (by linarith) hm 2
  nlinarith [hp, h2]

lemma norm_mid_sub (x y v : H) :
    ‖((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) - v‖ = ‖(x - v) + (y - v)‖ / 2 := by
  have : ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) - v = (1 / 2 : ℝ) • ((x - v) + (y - v)) := by
    module
  rw [this, norm_smul, Real.norm_of_nonneg (by norm_num)]
  ring

/-! ### Nearest points via nested approximate sets -/

section NearSet

variable (T N : Set H) (v : H)

/-- The `n`-th approximate nearest-point set of `T ∩ N` to `v`. -/
def nearSet (n : ℕ) : Set H :=
  {x | x ∈ T ∩ N ∧ ∀ y ∈ T ∩ N, ‖x - v‖ ^ 2 ≤ ‖y - v‖ ^ 2 + 1 / ((n : ℝ) + 1)}

variable {T N v}

omit [InnerProductSpace ℂ H] in
/-- The defining inequality extends from `T ∩ N` to `T` (by density and continuity). -/
lemma nearSet_ext (hd : T ⊆ closure (T ∩ N)) {n : ℕ} {x : H} (hx : x ∈ nearSet T N v n) :
    ∀ y ∈ T, ‖x - v‖ ^ 2 ≤ ‖y - v‖ ^ 2 + 1 / ((n : ℝ) + 1) := by
  intro y hy
  have h : T ∩ N ⊆ {y | ‖x - v‖ ^ 2 ≤ ‖y - v‖ ^ 2 + 1 / ((n : ℝ) + 1)} := hx.2
  exact closure_minimal h (isClosed_le continuous_const (by fun_prop)) (hd hy)

omit [InnerProductSpace ℂ H] in
lemma nearSet_nonempty (hne : (T ∩ N).Nonempty) (n : ℕ) : (nearSet T N v n).Nonempty := by
  set f : H → ℝ := fun y ↦ ‖y - v‖ ^ 2 with hf
  have hbdd : BddBelow (f '' (T ∩ N)) := ⟨0, by rintro _ ⟨y, -, rfl⟩; positivity⟩
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hlt : sInf (f '' (T ∩ N)) < sInf (f '' (T ∩ N)) + 1 / ((n : ℝ) + 1) := by linarith
  obtain ⟨_, ⟨x, hx, rfl⟩, hlt'⟩ := exists_lt_of_csInf_lt (hne.image f) hlt
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  have := csInf_le hbdd (Set.mem_image_of_mem f hy)
  simp only [hf] at hlt' this
  linarith

omit [InnerProductSpace ℂ H] in
lemma nearSet_succ (n : ℕ) : nearSet T N v (n + 1) ⊆ nearSet T N v n := by
  rintro x ⟨hx, h⟩
  refine ⟨hx, fun y hy ↦ (h y hy).trans ?_⟩
  have : 1 / (((n + 1 : ℕ) : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity); push_cast; linarith
  linarith

omit [InnerProductSpace ℂ H] in
lemma nearSet_closed (hT : IsClosed T) (n : ℕ) :
    closure (nearSet T N v n) ∩ N ⊆ nearSet T N v n := by
  rintro x ⟨hx, hxN⟩
  refine ⟨⟨closure_minimal (fun y (hy : y ∈ nearSet T N v n) ↦ hy.1.1) hT hx, hxN⟩,
    fun y hy ↦ ?_⟩
  exact closure_minimal (t := {x | ‖x - v‖ ^ 2 ≤ ‖y - v‖ ^ 2 + 1 / ((n : ℝ) + 1)})
    (fun z (hz : z ∈ nearSet T N v n) ↦ hz.2 y hy) (isClosed_le (by fun_prop) continuous_const) hx

lemma mid_mem (hT : Convex ℝ T) {x y : H} (hx : x ∈ T) (hy : y ∈ T) :
    (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ T :=
  hT hx hy (by norm_num) (by norm_num) (by norm_num)

/-- Diameters → 0 (parallelogram law). -/
lemma nearSet_diam (hT : Convex ℝ T) (hd : T ⊆ closure (T ∩ N)) :
    ∀ ε > 0, ∃ n, ∀ x ∈ nearSet T N v n, ∀ y ∈ nearSet T N v n, ‖x - y‖ < ε := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / ε ^ 2)
  refine ⟨n, fun x hx y hy ↦ ?_⟩
  have hm := mid_mem hT hx.1.1 hy.1.1
  have h1 := nearSet_ext hd hx _ hm
  have h2 := nearSet_ext hd hy _ hm
  rw [norm_mid_sub] at h1 h2
  have key := sub_sq_le_of_mid (x := x - v) (y := y - v) (by positivity) h1 h2 (by linarith)
  rw [sub_sub_sub_cancel_right] at key
  have hε2 : 0 < ε ^ 2 := by positivity
  have h4 : 4 < (n : ℝ) * ε ^ 2 := by rwa [div_lt_iff₀ hε2] at hn
  have h5 : 4 * (1 / ((n : ℝ) + 1)) < ε ^ 2 := by
    rw [mul_one_div, div_lt_iff₀ (by positivity)]; nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (key.trans_lt h5)

omit [InnerProductSpace ℂ H] in
/-- A point in all the approximate sets is a nearest point of `T` to `v`. -/
lemma nearSet_min (hd : T ⊆ closure (T ∩ N)) {x : H} (hx : ∀ n, x ∈ nearSet T N v n) :
    ∀ w ∈ T, ‖x - v‖ ≤ ‖w - v‖ := by
  intro w hw
  have h : ‖x - v‖ ^ 2 ≤ ‖w - v‖ ^ 2 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
    have := nearSet_ext hd (hx n) w hw
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- The point in all the approximate sets is unique. -/
lemma nearSet_unique (hT : Convex ℝ T) (hd : T ⊆ closure (T ∩ N)) {x y : H}
    (hx : ∀ n, x ∈ nearSet T N v n) (hy : ∀ n, y ∈ nearSet T N v n) : x = y := by
  have hxT := (hx 0).1.1
  have hyT := (hy 0).1.1
  have hxy := nearSet_min hd hx y hyT
  have hyx := nearSet_min hd hy x hxT
  have hym := nearSet_min hd hy _ (mid_mem hT hxT hyT)
  rw [norm_mid_sub] at hym
  have key := sub_sq_le_of_mid (x := x - v) (y := y - v) (d := ‖y - v‖) (ε := 0)
    (norm_nonneg _) (by rw [add_zero]; exact pow_le_pow_left₀ (norm_nonneg _) hxy 2)
    (by rw [add_zero]) (by linarith)
  rw [sub_sub_sub_cancel_right, mul_zero] at key
  have : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

end NearSet

/-! ### Rational convex hulls are dense in real ones -/

section HullQ

lemma ratCast_smul (q : ℚ) (u : H) : (q : ℝ) • u = (q : ℂ) • u := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  norm_cast

lemma subset_hullQ {A : Set H} : A ⊆ hullQ A := fun x hx ↦
  ⟨1, fun _ ↦ 1, fun _ ↦ x, by simp, by simp, fun _ ↦ hx, by simp⟩

lemma hullQ_comb {A : Set H} {x y : H} (hx : x ∈ hullQ A) (hy : y ∈ hullQ A) {q : ℚ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : (q : ℂ) • x + ((1 - q : ℚ) : ℂ) • y ∈ hullQ A := by
  obtain ⟨n, w, u, hw0, hw1, hu, rfl⟩ := hx
  obtain ⟨m, w', u', hw0', hw1', hu', rfl⟩ := hy
  refine ⟨n + m, Fin.append (fun i ↦ q * w i) (fun j ↦ (1 - q) * w' j), Fin.append u u',
    fun i ↦ ?_, ?_, fun i ↦ ?_, ?_⟩
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
    · simp only [Fin.append_left]; exact mul_nonneg hq0 (hw0 i)
    · simp only [Fin.append_right]; exact mul_nonneg (by linarith) (hw0' j)
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, ← Finset.mul_sum, hw1, hw1']
    ring
  · refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) i
    · simp only [Fin.append_left]; exact hu i
    · simp only [Fin.append_right]; exact hu' j
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, Finset.smul_sum, smul_smul]
    push_cast
    rfl

lemma hullQ_subset_convexHull (A : Set H) : hullQ A ⊆ convexHull ℝ A := by
  rintro _ ⟨n, w, y, hw0, hw1, hy, rfl⟩
  simp only [← ratCast_smul]
  exact (convex_convexHull ℝ A).sum_mem (fun i _ ↦ by exact_mod_cast hw0 i)
    (by exact_mod_cast hw1) (fun i _ ↦ subset_convexHull ℝ A (hy i))

lemma mem_closure_ratIcc {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    a ∈ closure {t : ℝ | ∃ q : ℚ, 0 ≤ q ∧ q ≤ 1 ∧ (q : ℝ) = t} := by
  rcases h1.lt_or_eq with h1 | rfl
  · refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_min (by linarith : a < a + ε) h1)
    have hm1 := min_le_left (a + ε) 1
    have hm2 := min_le_right (a + ε) 1
    refine ⟨q, ⟨q, ?_, ?_, rfl⟩, ?_⟩
    · exact_mod_cast (h0.trans hq1.le)
    · exact_mod_cast (hq2.trans_le hm2).le
    · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · exact subset_closure ⟨1, by norm_num, le_rfl, by simp⟩

/-- The closure of the rational convex hull is (real) convex. -/
lemma convex_closure_hullQ (A : Set H) : Convex ℝ (closure (hullQ A)) := by
  intro x hx y hy a b ha hb hab
  have hrat : ∀ q : ℚ, 0 ≤ q → q ≤ 1 →
      (q : ℝ) • x + (1 - (q : ℝ)) • y ∈ closure (hullQ A) := by
    intro q hq0 hq1
    refine map_mem_closure₂ (f := fun u w : H ↦ (q : ℝ) • u + (1 - (q : ℝ)) • w)
      (u := hullQ A) (by fun_prop) hx hy (fun u hu w hw ↦ ?_)
    have h1 : (1 - (q : ℝ)) = ((1 - q : ℚ) : ℝ) := by push_cast; ring
    simp only [h1, ratCast_smul]
    exact hullQ_comb hu hw hq0 hq1
  have hb' : b = 1 - a := by linarith
  subst hb'
  rw [← closure_closure (s := hullQ A)]
  refine map_mem_closure (f := fun t : ℝ ↦ t • x + (1 - t) • y) (by fun_prop)
    (mem_closure_ratIcc ha (by linarith)) ?_
  rintro _ ⟨q, hq0, hq1, rfl⟩
  exact hrat q hq0 hq1

/-- **Density of rational convex combinations:** `closure (hullQ A) = closure (convexHull ℝ A)`. -/
theorem closure_hullQ (A : Set H) : closure (hullQ A) = closure (convexHull ℝ A) :=
  le_antisymm (closure_mono (hullQ_subset_convexHull A))
    (closure_minimal (convexHull_min (subset_hullQ.trans subset_closure)
      (convex_closure_hullQ A)) isClosed_closure)

end HullQ

/-! ### The defining formula -/

/-- `x_i ∈ closure (hullQ S_s)`, written `∀ n ∃ y ∈ H^N, y ∈ hullQ S_s ∧ ‖x_i - y‖ < 1/(n+1)`. -/
def Fml.closHullQ {a b c : ℕ} (i : Fin b) (s : Fin c) : Fml a b c :=
  .not (.exNat (.not (.exVec (.and (.memHullQ 0 s) (.distLt i.succ 0 0)))))

lemma Fml.holds_closHullQ {inN : Set H} {a b c : ℕ} (i : Fin b) (s : Fin c)
    (n : Fin a → ℕ) (x : Fin b → H) (S : Fin c → Set H) (hS : hullQ (S s) ⊆ inN) :
    (Fml.closHullQ i s).Holds inN n x S ↔ x i ∈ closure (hullQ (S s)) := by
  simp only [Fml.closHullQ, Fml.Holds, Fin.cons_zero, Fin.cons_succ]
  push Not
  constructor
  · intro h
    refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨y, -, hy, hxy⟩ := h m
    exact ⟨y, hy, by rw [dist_eq_norm]; exact hxy.trans hm⟩
  · intro hx m
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx (1 / ((m : ℝ) + 1)) (by positivity)
    exact ⟨y, hS hy, hy, by rwa [dist_eq_norm] at hxy⟩

/-- `x ∈ C^N ∧ ∀ y ∈ C^N, ‖x‖² ≤ ‖y‖² + 1/(n+1)` with `C^N = closure (hullQ S_0) ∩ H^N`
(vector `0` is `x`, natural number `0` is `n`). -/
def Fml.leastF : Fml 1 1 1 :=
  .and (Fml.closHullQ 0 0) (.not (.exVec (.and (Fml.closHullQ 0 0) (.not (.normSqLe 1 0 0)))))

lemma Fml.holds_leastF {inN : Set H} (n : Fin 1 → ℕ) (x : Fin 1 → H)
    (S : Fin 1 → Set H) (hS : hullQ (S 0) ⊆ inN) :
    Fml.leastF.Holds inN n x S ↔ x 0 ∈ closure (hullQ (S 0)) ∧
      ∀ y ∈ inN, y ∈ closure (hullQ (S 0)) → ‖x 0‖ ^ 2 ≤ ‖y‖ ^ 2 + 1 / ((n 0 : ℝ) + 1) := by
  simp only [Fml.leastF, Fml.Holds, Fml.holds_closHullQ (hS := hS), Fin.cons_zero, Fin.cons_one]
  push Not
  rfl

/-! ### The least-norm point -/

variable {X : Type*} {a : ℕ → ℕ → X} [CompleteSpace H] {E₀ : Finset ℕ} {VN SN : Type*}
  [MulAction (Perm ℕ) VN] [MulAction (Perm ℕ) SN]

namespace DefData

variable {𝔠 : SymmetricCore a H E₀ VN SN}

/-- Rational convex combinations of `N`-vectors are `N`-vectors. -/
lemma hullQ_subset_inN (D : DefData 𝔠) {A : Set H} (hA : A ⊆ 𝔠.inN) : hullQ A ⊆ 𝔠.inN := by
  rintro _ ⟨n, w, y, -, -, hy, rfl⟩
  refine Finset.sum_induction _ (· ∈ 𝔠.inN) (fun _ _ ↦ D.add_mem_inN) D.zero_mem_inN
    fun i _ ↦ ?_
  simpa using D.smul_mem_inN (w i) 0 (hA (hy i))

/-- **(H1) + (F3)** (same statement as the `SymmetricSystem` field `exists_leastNorm`): the
closed convex hull of a nonempty `fix(E)`-named `K ⊆ H^N` has a least-norm point, and it lies
in `S_E`. -/
theorem exists_leastNorm (D : DefData 𝔠) {E : Finset ℕ} {K : SN} (hE : E₀ ⊆ E)
    (hK : 𝔠.sHS K) (hKf : Fixed 𝔠.Gr E K) (hne : (𝔠.sval K).Nonempty) :
    ∃ z ∈ closure (convexHull ℝ (𝔠.sval K)),
      (∀ w ∈ closure (convexHull ℝ (𝔠.sval K)), ‖z‖ ≤ ‖w‖) ∧
        z ∈ level 𝔠.Gr 𝔠.vHS 𝔠.vval E := by
  set A := 𝔠.sval K with hA
  set T := closure (hullQ A) with hTdef
  have hAN : A ⊆ 𝔠.inN := 𝔠.sval_subset K
  have hQN : hullQ A ⊆ 𝔠.inN := D.hullQ_subset_inN hAN
  have hTconv : Convex ℝ T := convex_closure_hullQ A
  have hd : T ⊆ closure (T ∩ 𝔠.inN) :=
    closure_mono fun y hy ↦ ⟨subset_closure hy, hQN hy⟩
  have hTne : (T ∩ 𝔠.inN).Nonempty := by
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, subset_closure (subset_hullQ hy), hAN hy⟩
  have hs : ∀ j : Fin 1, 𝔠.sHS (![K] j) ∧ Fixed 𝔠.Gr E (![K] j) := by
    intro j; fin_cases j; exact ⟨hK, hKf⟩
  have hC : ∀ (n : ℕ) (x : H), (x ∈ 𝔠.inN ∧ Fml.leastF.Holds 𝔠.inN ![n]
      (Fin.cons x ![]) (𝔠.sval ∘ ![K])) ↔ x ∈ nearSet T 𝔠.inN 0 n := by
    intro n x
    rw [Fml.holds_leastF _ _ _ hQN]
    simp only [nearSet, sub_zero, Fin.cons_zero, Matrix.cons_val_zero, Function.comp_apply,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxN, hxT, h⟩; exact ⟨⟨hxT, hxN⟩, fun y hy ↦ h y hy.2 hy.1⟩
    · rintro ⟨⟨hxT, hxN⟩, h⟩; exact ⟨hxN, hxT, fun y hyN hyT ↦ h y ⟨hyT, hyN⟩⟩
  have hCe : ∀ n, {x | x ∈ 𝔠.inN ∧ Fml.leastF.Holds 𝔠.inN ![n]
      (Fin.cons x ![]) (𝔠.sval ∘ ![K])} = nearSet T 𝔠.inN 0 n :=
    fun n ↦ Set.ext (hC n)
  obtain ⟨z, hzN, hz⟩ := D.sigma_complete hE Fml.leastF ![] ![K] (fun i ↦ i.elim0) hs
    (fun n ↦ by simp only [hCe]; exact nearSet_nonempty hTne n)
    (fun n ↦ by simp only [hCe]; exact nearSet_succ n)
    (fun n ↦ by simp only [hCe]; exact nearSet_closed isClosed_closure n)
    (by simp only [hCe]; exact nearSet_diam hTconv hd)
  have hzn : ∀ n, z ∈ nearSet T 𝔠.inN 0 n := fun n ↦ (hC n z).1 (hz n)
  rw [← closure_hullQ]
  refine ⟨z, (hzn 0).1.1, fun w hw ↦ by simpa using nearSet_min hd hzn w hw, ?_⟩
  refine D.mem_level_of_unique (b := 0) hE (.not (.exNat (.not Fml.leastF))) ![] ![K]
    (fun i ↦ i.elim0) hs hzN fun x hx ↦ ?_
  simp only [Fml.Holds, not_exists, not_not]
  constructor
  · intro h
    exact nearSet_unique hTconv hd (fun m ↦ (hC m x).1 ⟨hx, h m⟩) hzn
  · rintro rfl m
    exact (hz m).2

end DefData

end OnbCohen
