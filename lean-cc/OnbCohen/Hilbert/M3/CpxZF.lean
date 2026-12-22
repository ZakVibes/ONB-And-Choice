import OnbCohen.HS.HOmegaTrivial
import OnbCohen.Hilbert.CpxClosed

/-!
# `ℂ^N` in every transitive model of `ZF` (Push H6)

For every transitive set `N ∋ ω` with `N ⊨ ZF Lset` the one-dimensional complex space
`cpxIPS N` (`Hilbert/Sanity.lean`) is an element of `N`, it is Cauchy-complete and σ-complete in
the sense of `N`, it is not the zero space, and `{cpxCut 1}` is an orthonormal basis of it.
Nothing but `ZF` in `N` is used: each set is obtained by Separation in `N`
(`sep_mem_of_defBy`) with an explicit `DefBy` formula built from the M3 formulas for the order
and arithmetic of rational codes.

## Main results
* `realCut_add_mem_of_ZF`, `realCut_mul_mem_of_ZF`, `realCut_neg_mem_of_ZF`: the cuts of `N`
  are closed under `+`, `*`, `-`.
* `cpxClosed_of_ZF : CpxClosed N`.
* `cpxCut_mem_of_stages`: the cut of a limit along a set `S ∈ N` of pairs `(n, c)`.
* `cpxLimClosed_of_ZF : CpxLimClosed N`.
* `cpxAdd_mem_of_ZF`, `cpxSmul_mem_of_ZF`, `cpxIp_mem_of_ZF`, `cpxIPS_mem_of_ZF`.
* `isCauchyHilbN_cpxIPS_of_ZF : IsCauchyHilbN N (cpxIPS N)`.
* `cpxIPS_nonvacuous_of_ZF`: the five facts together.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.Named OnbCohen.Cohen OnbCohen.HS

/-! ### Rational codes inside `ω × ω × ω` -/

/-- The set `(ω × ω) × ω`, which contains every rational code. -/
noncomputable def ratBox : ZFSet.{0} :=
  ZFSet.prod (ZFSet.prod ZFSet.omega ZFSet.omega) ZFSet.omega

theorem QZ_subset_ratBox : QZ ⊆ ratBox := by
  intro z hz
  obtain ⟨q, rfl⟩ := mem_QZ.1 hz
  refine ZFSet.pair_mem_prod.2 ⟨?_, natZ_mem_omega _⟩
  generalize q.num = i
  cases i <;> exact ZFSet.pair_mem_prod.2 ⟨natZ_mem_omega _, natZ_mem_omega _⟩

/-- The cut of a real `x` as a subset of any set `A ⊇ QZ`. -/
theorem realCut_eq_sep {A : ZFSet.{0}} (hQ : QZ ⊆ A) (x : ℝ) :
    realCut x = A.sep fun z ↦ ∃ q : ℚ, z = ratZ q ∧ (q : ℝ) < x := by
  ext z
  simp only [realCut, ZFSet.mem_sep]
  constructor
  · rintro ⟨hz, q, hlt, rfl⟩
    exact ⟨hQ hz, q, rfl, hlt⟩
  · rintro ⟨-, q, rfl, hlt⟩
    exact ⟨ratZ_mem_QZ q, q, hlt, rfl⟩

variable {N : ZFSet.{0}} (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)

section Unguard

include hN hω

/-- Turn the guard `v 0 = ω` of a guarded definition into a conjunct. -/
private theorem unguard {k : ℕ} {φ : Lset.BoundedFormula Empty (k + 1)}
    {R : (Fin (k + 1) → ZFSet.{0}) → Prop}
    (h : DefByOn N (fun v ↦ v 0 = ZFSet.omega) φ R) :
    ∃ ψ : Lset.BoundedFormula Empty (k + 1), DefBy N ψ fun v ↦ v 0 = ZFSet.omega ∧ R v :=
  ⟨_, (((DefBy.isOmega hN hω (k := k + 1) 0).defByOn fun _ ↦ True).and_of
    (h.mono fun _ _ h ↦ h.2)).toDefBy fun _ _ ↦ trivial⟩

end Unguard

variable (hZF : letI := setStr N; {x // x ∈ N} ⊨ ZF Lset)
include hN hω hZF

theorem ratBox_mem_of_ZF : ratBox ∈ N :=
  prod_mem_of_ZF hN hω hZF (prod_mem_of_ZF hN hω hZF hω hω) hω

/-! ### Arithmetic of cuts by Separation -/

/-- The cut of `dec r + dec s` is in `N`: it is `{q | ∃ a ∈ r, ∃ b ∈ s, q < a + b}`. -/
theorem realCut_add_mem_of_isCut {r s : ZFSet.{0}} (hr : IsCut N r) (hs : IsCut N s) :
    realCut (dec r + dec s) ∈ N := by
  have hI := insertClosed_of_ZF_set hN hZF
  obtain ⟨ψ, hψ⟩ := unguard hN hω (defByOn_ratLtSumBF hN hω hI)
  have hd : DefBy N _ (fun v : Fin 4 → ZFSet.{0} ↦ ∃ a ∈ N, ∃ b ∈ N, a ∈ v 2 ∧ b ∈ v 3 ∧
      v 1 = ZFSet.omega ∧ ∃ a' b' q : ℚ, a = ratZ a' ∧ b = ratZ b' ∧ v 0 = ratZ q ∧
        q < a' + b') :=
    (((DefBy.mem (k := 6) 1 4).and ((DefBy.mem 0 5).and
      (hψ.subst (![3, 1, 0, 2] : Fin 4 → Fin 6)))).ex.ex).of_iff fun v _ ↦ by
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsep := sep_mem_of_defBy hN hZF hd ![ZFSet.omega, r, s]
    (fun i ↦ by fin_cases i <;> first | exact hω | exact hr.1 | exact hs.1)
    (ratBox_mem_of_ZF hN hω hZF)
  convert hsep using 1
  rw [realCut_eq_sep QZ_subset_ratBox]
  ext z
  simp only [ZFSet.mem_sep, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨q, rfl, hq⟩
    obtain ⟨a, ha1, ha2⟩ :=
      exists_rat_btwn (show dec r - (dec r + dec s - q) / 2 < dec r by linarith)
    obtain ⟨b, hb1, hb2⟩ :=
      exists_rat_btwn (show dec s - (dec r + dec s - q) / 2 < dec s by linarith)
    have ha := (ratZ_mem_iff_lt_dec hr a).2 ha2
    have hb := (ratZ_mem_iff_lt_dec hs b).2 hb2
    have hlt : (q : ℝ) < ((a + b : ℚ) : ℝ) := by push_cast; linarith
    exact ⟨ratZ a, hN.mem_trans ha hr.1, ratZ b, hN.mem_trans hb hs.1, ha, hb, trivial, a, b, q,
      rfl, rfl, rfl, by exact_mod_cast hlt⟩
  · rintro ⟨_, -, _, -, ha, hb, -, a, b, q, rfl, rfl, rfl, hlt⟩
    have ha' := (ratZ_mem_iff_lt_dec hr a).1 ha
    have hb' := (ratZ_mem_iff_lt_dec hs b).1 hb
    have hlt' : (q : ℝ) < ((a + b : ℚ) : ℝ) := by exact_mod_cast hlt
    push_cast at hlt'
    exact ⟨q, rfl, by linarith⟩

/-- The cut of `dec r * dec s` is in `N` (Separation by `ltProdBF`). -/
theorem realCut_mul_mem_of_isCut {r s : ZFSet.{0}} (hr : IsCut N r) (hs : IsCut N s) :
    realCut (dec r * dec s) ∈ N := by
  have hI := insertClosed_of_ZF_set hN hZF
  have hc := defByOn_isCutBF hN hω hI
  have c2 := hc.substW (![1, 2] : Fin 2 → Fin 4)
  have c3 := hc.substW (![1, 3] : Fin 2 → Fin 4)
  have hp := (defByOn_ltProdBF hN hω hI).subst (![1, 0, 2, 3] : Fin 4 → Fin 4)
  have hd : DefBy N _ (fun v : Fin 4 → ZFSet.{0} ↦ v 1 = ZFSet.omega ∧
      (IsCut N (v 2) ∧ IsCut N (v 3)) ∧
        ∃ q : ℚ, v 0 = ratZ q ∧ (q : ℝ) < dec (v 2) * dec (v 3)) :=
    (((DefBy.isOmega hN hω (k := 4) 1).defByOn fun _ ↦ True).and_of
      (((c2.and c3).mono fun _ _ h ↦ h.2).and_of
        (hp.mono fun _ _ h ↦ ⟨h.1.2, h.2.1, h.2.2⟩))).toDefBy fun _ _ ↦ trivial
  have hsep := sep_mem_of_defBy hN hZF hd ![ZFSet.omega, r, s]
    (fun i ↦ by fin_cases i <;> first | exact hω | exact hr.1 | exact hs.1)
    (ratBox_mem_of_ZF hN hω hZF)
  convert hsep using 1
  rw [realCut_eq_sep QZ_subset_ratBox]
  ext z
  rw [ZFSet.mem_sep, ZFSet.mem_sep]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ ⟨rfl, ⟨hr, hs⟩, h⟩, fun h ↦ h.2.2⟩

/-- The cut of `-dec r` is in `N`: it is `{q | ∃ b ∉ r, q < -b}`. -/
theorem realCut_neg_mem_of_isCut {r : ZFSet.{0}} (hr : IsCut N r) : realCut (-dec r) ∈ N := by
  have hI := insertClosed_of_ZF_set hN hZF
  have h0 := empty_mem_of_omega_mem hN hω
  obtain ⟨ψ, hψ⟩ := unguard hN hω (defByOn_ratLtNegBF hN hω hI)
  have hd : DefBy N _ (fun v : Fin 3 → ZFSet.{0} ↦ ∃ b ∈ N, b ∉ v 2 ∧
      v 1 = ZFSet.omega ∧ ∃ b' q : ℚ, b = ratZ b' ∧ v 0 = ratZ q ∧ q < -b') :=
    (((DefBy.mem (k := 4) 0 3).not.and
      (hψ.subst (![2, 0, 1] : Fin 3 → Fin 4))).ex).of_iff fun v _ ↦ by
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsep := sep_mem_of_defBy hN hZF hd ![ZFSet.omega, r]
    (fun i ↦ by fin_cases i <;> first | exact hω | exact hr.1)
    (ratBox_mem_of_ZF hN hω hZF)
  convert hsep using 1
  rw [realCut_eq_sep QZ_subset_ratBox]
  ext z
  simp only [ZFSet.mem_sep, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨q, rfl, hq⟩
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show dec r < -(q : ℝ) by linarith)
    have hlt : (q : ℝ) < ((-b : ℚ) : ℝ) := by push_cast; linarith
    exact ⟨ratZ b, ratZ_mem_of_insertClosed hI h0 b, (dec_le_iff hr b).1 hb1.le, trivial, b, q,
      rfl, rfl, by exact_mod_cast hlt⟩
  · rintro ⟨_, -, hb, -, b, q, rfl, rfl, hlt⟩
    have hb' := (dec_le_iff hr b).2 hb
    have hlt' : (q : ℝ) < ((-b : ℚ) : ℝ) := by exact_mod_cast hlt
    push_cast at hlt'
    exact ⟨q, rfl, by linarith⟩

/-- Cuts of `N` are closed under addition. -/
theorem realCut_add_mem_of_ZF {x y : ℝ} (hx : realCut x ∈ N) (hy : realCut y ∈ N) :
    realCut (x + y) ∈ N := by
  simpa using realCut_add_mem_of_isCut hN hω hZF (isCut_realCut hx) (isCut_realCut hy)

/-- Cuts of `N` are closed under multiplication. -/
theorem realCut_mul_mem_of_ZF {x y : ℝ} (hx : realCut x ∈ N) (hy : realCut y ∈ N) :
    realCut (x * y) ∈ N := by
  simpa using realCut_mul_mem_of_isCut hN hω hZF (isCut_realCut hx) (isCut_realCut hy)

/-- Cuts of `N` are closed under negation. -/
theorem realCut_neg_mem_of_ZF {x : ℝ} (hx : realCut x ∈ N) : realCut (-x) ∈ N := by
  simpa using realCut_neg_mem_of_isCut hN hω hZF (isCut_realCut hx)

omit hN hω hZF in
/-- The cuts of the real and imaginary part of a complex code of `N` are in `N`. -/
theorem realCut_re_im_mem_of_mem_CN {c : ZFSet.{0}} (hc : c ∈ CN N) :
    realCut (decC c).re ∈ N ∧ realCut (decC c).im ∈ N := by
  obtain ⟨-, r₁, r₂, h1, h2, rfl⟩ := mem_CN.1 hc
  rw [decC_pair]
  refine ⟨?_, ?_⟩
  · change realCut (dec r₁) ∈ N
    rw [← eq_realCut_of_isCut h1]
    exact h1.1
  · change realCut (dec r₂) ∈ N
    rw [← eq_realCut_of_isCut h2]
    exact h2.1

/-- Every transitive `N ∋ ω` with `N ⊨ ZF` is closed under `+`, `*`, `conj` on its complex
codes. -/
theorem cpxClosed_of_ZF : CpxClosed N := by
  have hI := insertClosed_of_ZF_set hN hZF
  have h0 := empty_mem_of_omega_mem hN hω
  have key : ∀ {z : ℂ}, realCut z.re ∈ N → realCut z.im ∈ N → cpxCut z ∈ N :=
    fun h1 h2 ↦ hI.pair_mem h0 h1 h2
  have add : ∀ {x y : ℝ}, realCut x ∈ N → realCut y ∈ N → realCut (x + y) ∈ N :=
    fun hx hy ↦ realCut_add_mem_of_ZF hN hω hZF hx hy
  have mul : ∀ {x y : ℝ}, realCut x ∈ N → realCut y ∈ N → realCut (x * y) ∈ N :=
    fun hx hy ↦ realCut_mul_mem_of_ZF hN hω hZF hx hy
  have neg : ∀ {x : ℝ}, realCut x ∈ N → realCut (-x) ∈ N :=
    fun hx ↦ realCut_neg_mem_of_ZF hN hω hZF hx
  refine ⟨hasGaussRat_of_ZF hN hω hZF, fun {x y} hx hy ↦ ?_, fun {x y} hx hy ↦ ?_,
    fun {x} hx ↦ ?_⟩
  · obtain ⟨a1, a2⟩ := realCut_re_im_mem_of_mem_CN hx
    obtain ⟨b1, b2⟩ := realCut_re_im_mem_of_mem_CN hy
    refine key ?_ ?_
    · rw [Complex.add_re]
      exact add a1 b1
    · rw [Complex.add_im]
      exact add a2 b2
  · obtain ⟨a1, a2⟩ := realCut_re_im_mem_of_mem_CN hx
    obtain ⟨b1, b2⟩ := realCut_re_im_mem_of_mem_CN hy
    refine key ?_ ?_
    · rw [Complex.mul_re, sub_eq_add_neg]
      exact add (mul a1 b1) (neg (mul a2 b2))
    · rw [Complex.mul_im]
      exact add (mul a1 b2) (mul a2 b1)
  · obtain ⟨a1, a2⟩ := realCut_re_im_mem_of_mem_CN hx
    refine key ?_ ?_
    · rw [Complex.conj_re]
      exact a1
    · rw [Complex.conj_im]
      exact neg a2

/-! ### Limits along a set of stages -/

/-- The real form of `cpxCut_mem_of_stages`. `S ∈ N` is a set of pairs `(n, c)`, `g c` is a real
coordinate of `c`, read off by the formula for `Co r c` ("the cut `r` is that coordinate of
`c`"). If the nonempty stages `{c | (n, c) ∈ S}` shrink to `x` (`hU`) and each of them comes
arbitrarily close to `x` (`hD`), then the cut of `x` is in `N`: it is
`{q | ∃ n, stage n ≠ ∅ ∧ ∃ q' > q, ∀ c in stage n, q' < g c}`. -/
private theorem realCut_mem_of_stages {S : ZFSet.{0}} (hS : S ∈ N)
    {ψ : Lset.BoundedFormula Empty 2} {Co : ZFSet.{0} → ZFSet.{0} → Prop}
    (hco : DefBy N ψ fun v ↦ Co (v 0) (v 1)) (g : ZFSet.{0} → ℝ)
    (hg : ∀ n c, ZFSet.pair n c ∈ S →
      ∃ r, IsCut N r ∧ Co r c ∧ dec r = g c ∧ ∀ r', Co r' c → r' = r)
    (x : ℝ)
    (hU : ∀ ε : ℚ, 0 < ε → ∃ n, (∃ c, ZFSet.pair n c ∈ S) ∧
      ∀ c, ZFSet.pair n c ∈ S → |g c - x| < (ε : ℝ))
    (hD : ∀ n, (∃ c, ZFSet.pair n c ∈ S) → ∀ ε : ℚ, 0 < ε →
      ∃ c, ZFSet.pair n c ∈ S ∧ |g c - x| < (ε : ℝ)) :
    realCut x ∈ N := by
  have hI := insertClosed_of_ZF_set hN hZF
  have h0 := empty_mem_of_omega_mem hN hω
  obtain ⟨φlt, hlt⟩ := unguard hN hω (defByOn_ratLtBF hN hω hI)
  have hd : DefBy N _ (fun v : Fin 3 → ZFSet.{0} ↦ ∃ n ∈ N,
      (∃ c ∈ N, ZFSet.pair n c ∈ v 2) ∧ ∃ q' ∈ N,
        (v 1 = ZFSet.omega ∧ ∃ a b : ℚ, v 0 = ratZ a ∧ q' = ratZ b ∧ a < b) ∧
          ∀ c ∈ N, ZFSet.pair n c ∈ v 2 → ∃ r ∈ N, Co r c ∧ q' ∈ r) :=
    ((((DefBy.pairIn hN (k := 5) 1 0 4).ex).and
      (((hlt.subst (![3, 2, 0] : Fin 3 → Fin 5)).and
        (((DefBy.pairIn hN (k := 6) 2 0 5).imp
          (((hco.subst (![0, 1] : Fin 2 → Fin 7)).and (DefBy.mem 2 0)).ex)).all)).ex)).ex).of_iff
      fun v _ ↦ by simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsep := sep_mem_of_defBy hN hZF hd ![ZFSet.omega, S]
    (fun i ↦ by fin_cases i <;> first | exact hω | exact hS)
    (ratBox_mem_of_ZF hN hω hZF)
  convert hsep using 1
  rw [realCut_eq_sep QZ_subset_ratBox]
  ext z
  simp only [ZFSet.mem_sep, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨q, rfl, hq⟩
    obtain ⟨q', hq1, hq2⟩ := exists_rat_btwn hq
    obtain ⟨ε, hε1, hε2⟩ := exists_rat_btwn (sub_pos.2 hq2)
    obtain ⟨n, ⟨c₀, hc₀⟩, hall⟩ := hU ε (by exact_mod_cast hε1)
    refine ⟨n, (pair_mem_N hN hS hc₀).1, ⟨c₀, (pair_mem_N hN hS hc₀).2, hc₀⟩, ratZ q',
      ratZ_mem_of_insertClosed hI h0 q', ⟨trivial, q, q', rfl, rfl, by exact_mod_cast hq1⟩,
      fun c _ hc ↦ ?_⟩
    obtain ⟨r, hr, hco', hdec, -⟩ := hg n c hc
    have h1 := abs_lt.1 (hall c hc)
    exact ⟨r, hr.1, hco', (ratZ_mem_iff_lt_dec hr q').2 (by rw [hdec]; linarith)⟩
  · rintro ⟨n, -, ⟨c₀, -, hc₀⟩, _, -, ⟨-, a, b, rfl, rfl, hab⟩, hall⟩
    refine ⟨a, rfl, ?_⟩
    have hb : (b : ℝ) ≤ x := by
      by_contra hlt
      have hlt := not_le.1 hlt
      obtain ⟨ε, hε1, hε2⟩ := exists_rat_btwn (sub_pos.2 hlt)
      obtain ⟨c, hc, hclose⟩ := hD n ⟨c₀, hc₀⟩ ε (by exact_mod_cast hε1)
      obtain ⟨r, hr, -, hdec, huniq⟩ := hg n c hc
      obtain ⟨r', -, hco', hmem⟩ := hall c (pair_mem_N hN hS hc).2 hc
      rw [huniq r' hco'] at hmem
      have h1 := (ratZ_mem_iff_lt_dec hr b).1 hmem
      have h2 := abs_lt.1 hclose
      rw [hdec] at h1
      linarith
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    linarith

/-- **Limits along a set of stages.** Let `S ∈ N` be a set of pairs `(n, c)` with `c` a complex
code. If the nonempty stages `{c | (n, c) ∈ S}` shrink to `z : ℂ` (`hU`) and each nonempty stage
comes arbitrarily close to `z` (`hD`), then the cut of `z` is in `N`. -/
theorem cpxCut_mem_of_stages {S : ZFSet.{0}} (hS : S ∈ N)
    (hsub : ∀ n c, ZFSet.pair n c ∈ S → c ∈ CN N) (z : ℂ)
    (hU : ∀ ε : ℚ, 0 < ε → ∃ n, (∃ c, ZFSet.pair n c ∈ S) ∧
      ∀ c, ZFSet.pair n c ∈ S → ‖decC c - z‖ < (ε : ℝ))
    (hD : ∀ n, (∃ c, ZFSet.pair n c ∈ S) → ∀ ε : ℚ, 0 < ε →
      ∃ c, ZFSet.pair n c ∈ S ∧ ‖decC c - z‖ < (ε : ℝ)) :
    cpxCut z ∈ N := by
  have hI := insertClosed_of_ZF_set hN hZF
  have h0 := empty_mem_of_omega_mem hN hω
  have hre : ∀ c : ZFSet.{0}, |(decC c).re - z.re| ≤ ‖decC c - z‖ := fun c ↦ by
    simpa using Complex.abs_re_le_norm (decC c - z)
  have him : ∀ c : ZFSet.{0}, |(decC c).im - z.im| ≤ ‖decC c - z‖ := fun c ↦ by
    simpa using Complex.abs_im_le_norm (decC c - z)
  refine hI.pair_mem h0 ?_ ?_
  · refine realCut_mem_of_stages hN hω hZF hS (Co := fun r c ↦ ∃ b, c = ZFSet.pair r b)
      (DefBy.isFst hN (k := 2) 0 1) (fun c ↦ (decC c).re) (fun n c hc ↦ ?_) z.re
      (fun ε hε ↦ ?_) (fun n hn ε hε ↦ ?_)
    · obtain ⟨-, r₁, r₂, h1, h2, rfl⟩ := mem_CN.1 (hsub n c hc)
      exact ⟨r₁, h1, ⟨r₂, rfl⟩, by simp, fun r' ⟨b, hb⟩ ↦ (ZFSet.pair_inj.1 hb).1.symm⟩
    · obtain ⟨n, hne, hall⟩ := hU ε hε
      exact ⟨n, hne, fun c hc ↦ lt_of_le_of_lt (hre c) (hall c hc)⟩
    · obtain ⟨c, hc, hcl⟩ := hD n hn ε hε
      exact ⟨c, hc, lt_of_le_of_lt (hre c) hcl⟩
  · refine realCut_mem_of_stages hN hω hZF hS (Co := fun r c ↦ ∃ a, c = ZFSet.pair a r)
      (DefBy.isSnd hN (k := 2) 0 1) (fun c ↦ (decC c).im) (fun n c hc ↦ ?_) z.im
      (fun ε hε ↦ ?_) (fun n hn ε hε ↦ ?_)
    · obtain ⟨-, r₁, r₂, h1, h2, rfl⟩ := mem_CN.1 (hsub n c hc)
      exact ⟨r₂, h2, ⟨r₁, rfl⟩, by simp, fun r' ⟨b, hb⟩ ↦ (ZFSet.pair_inj.1 hb).2.symm⟩
    · obtain ⟨n, hne, hall⟩ := hU ε hε
      exact ⟨n, hne, fun c hc ↦ lt_of_le_of_lt (him c) (hall c hc)⟩
    · obtain ⟨c, hc, hcl⟩ := hD n hn ε hε
      exact ⟨c, hc, lt_of_le_of_lt (him c) hcl⟩

omit hω in
/-- Separation for the set of pairs `(n, x)` with `x` in the `n`-th value of the family `C`. -/
private theorem famStage_mem {A C : ZFSet.{0}} (hA : A ∈ N) (hC : C ∈ N) :
    A.sep (fun p ↦ ∃ n ∈ N, ∃ x ∈ N, p = ZFSet.pair n x ∧
      ∃ D ∈ N, ZFSet.pair n D ∈ C ∧ x ∈ D) ∈ N := by
  have hd : DefBy N _ (fun v : Fin 2 → ZFSet.{0} ↦ ∃ n ∈ N, ∃ x ∈ N,
      v 0 = ZFSet.pair n x ∧ ∃ D ∈ N, ZFSet.pair n D ∈ v 1 ∧ x ∈ D) :=
    (((DefBy.isPair hN (k := 4) 2 1 0).and
      (((DefBy.pairIn hN (k := 5) 2 0 4).and (DefBy.mem 1 0)).ex)).ex.ex).of_iff fun v _ ↦ by
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
    sep_mem_of_defBy hN hZF hd ![C] (fun i ↦ by fin_cases i; exact hC) hA

omit hω in
/-- Separation for the set of pairs `(n, x)` with `x = f(m)` for some `m ≥ n`. -/
private theorem tailStage_mem {A f : ZFSet.{0}} (hA : A ∈ N) (hf : f ∈ N) :
    A.sep (fun p ↦ ∃ n ∈ N, ∃ x ∈ N, p = ZFSet.pair n x ∧
      ∃ m ∈ N, (n ∈ m ∨ n = m) ∧ ZFSet.pair m x ∈ f) ∈ N := by
  have hd : DefBy N _ (fun v : Fin 2 → ZFSet.{0} ↦ ∃ n ∈ N, ∃ x ∈ N,
      v 0 = ZFSet.pair n x ∧ ∃ m ∈ N, (n ∈ m ∨ n = m) ∧ ZFSet.pair m x ∈ v 1) :=
    (((DefBy.isPair hN (k := 4) 2 1 0).and
      ((((DefBy.mem (k := 5) 2 0).or (DefBy.eq 2 0)).and
        (DefBy.pairIn hN 0 1 4)).ex)).ex.ex).of_iff fun v _ ↦ by
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
    sep_mem_of_defBy hN hZF hd ![f] (fun i ↦ by fin_cases i; exact hf) hA

/-- Every transitive `N ∋ ω` with `N ⊨ ZF` contains the cut of the limit of every shrinking
sequence `C ∈ N` of sets of complex codes. -/
theorem cpxLimClosed_of_ZF : CpxLimClosed N := by
  intro C hCN hCf hsub hne hdec _ z hlim
  have hnat : ∀ n : ℕ, natZ n ∈ N := fun n ↦ hN.mem_trans (natZ_mem_omega n) hω
  have hCNN := CN_mem_of_ZF hN hω hZF
  have hmono : ∀ n m : ℕ, n ≤ m → funApp C (natZ m) ⊆ funApp C (natZ n) := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun _ hx ↦ hx
    | succ m _ ih => exact fun _ hx ↦ ih (hdec m hx)
  let S : ZFSet.{0} := (ZFSet.prod ZFSet.omega (CN N)).sep fun p ↦
    ∃ n ∈ N, ∃ x ∈ N, p = ZFSet.pair n x ∧ ∃ D ∈ N, ZFSet.pair n D ∈ C ∧ x ∈ D
  have hSN : S ∈ N := famStage_mem hN hZF (prod_mem_of_ZF hN hω hZF hω hCNN) hCN
  have hS_iff : ∀ (n : ℕ) (x : ZFSet.{0}),
      ZFSet.pair (natZ n) x ∈ S ↔ x ∈ funApp C (natZ n) := by
    intro n x
    simp only [S, ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨-, n', -, x', -, heq, D, -, hD, hxD⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 heq
      rw [funApp_eq_of_mem hCf (natZ_mem_omega n) hD]
      exact hxD
    · intro hx
      have hp := pair_funApp_mem hCf (natZ_mem_omega n)
      exact ⟨⟨natZ_mem_omega n, hsub n hx⟩, natZ n, hnat n, x,
        hN.mem_trans (hsub n hx) hCNN, rfl, _, (pair_mem_N hN hCN hp).2, hp, hx⟩
  have hS_nat : ∀ n c, ZFSet.pair n c ∈ S → ∃ k : ℕ, n = natZ k := fun n c h ↦
    mem_omega_iff.1 (ZFSet.pair_mem_prod.1 (ZFSet.mem_sep.1 h).1).1
  refine cpxCut_mem_of_stages hN hω hZF hSN
    (fun n c h ↦ (ZFSet.pair_mem_prod.1 (ZFSet.mem_sep.1 h).1).2) z ?_ ?_
  · intro ε hε
    obtain ⟨n, hn⟩ := hlim ε hε
    obtain ⟨x, hx⟩ := hne n
    exact ⟨natZ n, ⟨x, (hS_iff n x).2 hx⟩, fun c hc ↦ hn c ((hS_iff n c).1 hc)⟩
  · rintro n ⟨c₀, hc₀⟩ ε hε
    obtain ⟨k, rfl⟩ := hS_nat n c₀ hc₀
    obtain ⟨m, hm⟩ := hlim ε hε
    obtain ⟨x, hx⟩ := hne (max k m)
    exact ⟨x, (hS_iff k x).2 (hmono k _ (le_max_left k m) hx),
      hm x (hmono m _ (le_max_right k m) hx)⟩

/-! ### The graphs of `+`, `·`, `⟨·,·⟩` and the space `ℂ^N` -/

/-- Turn the guard of a relation between three complex codes into conjuncts. -/
private theorem cpxRel_defBy {φ : Lset.BoundedFormula Empty 4}
    {R : (Fin 4 → ZFSet.{0}) → Prop}
    (h : DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsCpx N (v 1) ∧ IsCpx N (v 2) ∧ IsCpx N (v 3))
      φ R) :
    ∃ ψ : Lset.BoundedFormula Empty 4, DefBy N ψ fun v ↦ v 0 = ZFSet.omega ∧
      (IsCpx N (v 1) ∧ IsCpx N (v 2) ∧ IsCpx N (v 3)) ∧ R v := by
  have hI := insertClosed_of_ZF_set hN hZF
  have hc := defByOn_isCpxBF hN hω hI
  have c1 := hc.substW (![0, 1] : Fin 2 → Fin 4)
  have c2 := hc.substW (![0, 2] : Fin 2 → Fin 4)
  have c3 := hc.substW (![0, 3] : Fin 2 → Fin 4)
  exact ⟨_, (((DefBy.isOmega hN hω (k := 4) 0).defByOn fun _ ↦ True).and_of
    (((c1.and (c2.and c3)).mono fun _ _ h ↦ h.2).and_of
      (h.mono fun _ _ h' ↦ ⟨h'.1.2, h'.2.1, h'.2.2.1, h'.2.2.2⟩))).toDefBy fun _ _ ↦ trivial⟩

/-- The graph on `CN N × CN N` of a binary operation on `ℂ` whose relation between codes is
defined by a formula is an element of `N` (Separation over `(CN N × CN N) × CN N`). -/
private theorem cpxGraph_mem {op : ℂ → ℂ → ℂ}
    (hop : ∃ ψ : Lset.BoundedFormula Empty 4, DefBy N ψ fun v ↦ v 0 = ZFSet.omega ∧
      (IsCpx N (v 1) ∧ IsCpx N (v 2) ∧ IsCpx N (v 3)) ∧
        decC (v 3) = op (decC (v 1)) (decC (v 2))) :
    (ZFSet.prod (ZFSet.prod (CN N) (CN N)) (CN N)).sep (fun z ↦
      ∃ x y, z = ZFSet.pair (ZFSet.pair x y) (cpxCut (op (decC x) (decC y)))) ∈ N := by
  obtain ⟨ψ, hψ⟩ := hop
  have hI := insertClosed_of_ZF_set hN hZF
  have h0 := empty_mem_of_omega_mem hN hω
  have hCNN := CN_mem_of_ZF hN hω hZF
  have hd : DefBy N _ (fun v : Fin 2 → ZFSet.{0} ↦ ∃ x ∈ N, ∃ y ∈ N, ∃ w ∈ N, ∃ p ∈ N,
      (v 0 = ZFSet.pair p w ∧ p = ZFSet.pair x y) ∧ v 1 = ZFSet.omega ∧
        (IsCpx N x ∧ IsCpx N y ∧ IsCpx N w) ∧ decC w = op (decC x) (decC y)) :=
    ((((DefBy.isPair hN (k := 6) 4 0 1).and (DefBy.isPair hN 0 3 2)).and
      (hψ.subst (![5, 3, 2, 1] : Fin 4 → Fin 6))).ex.ex.ex.ex).of_iff fun v _ ↦ by
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hsep := sep_mem_of_defBy hN hZF hd ![ZFSet.omega] (fun i ↦ by fin_cases i; exact hω)
    (prod_mem_of_ZF hN hω hZF (prod_mem_of_ZF hN hω hZF hCNN hCNN) hCNN)
  convert hsep using 1
  ext z
  simp only [ZFSet.mem_sep, Matrix.cons_val_zero, Matrix.cons_val_one]
  refine and_congr_right fun hz ↦ ⟨?_, ?_⟩
  · rintro ⟨x, y, rfl⟩
    obtain ⟨hxy, hw⟩ := ZFSet.pair_mem_prod.1 hz
    obtain ⟨hx, hy⟩ := ZFSet.pair_mem_prod.1 hxy
    have hx' := mem_CN.1 hx
    have hy' := mem_CN.1 hy
    have hw' := mem_CN.1 hw
    exact ⟨x, hx'.1, y, hy'.1, _, hw'.1, _, hI.pair_mem h0 hx'.1 hy'.1, ⟨rfl, rfl⟩, trivial,
      ⟨hx', hy', hw'⟩, decC_cpxCut _⟩
  · rintro ⟨x, -, y, -, w, -, _, -, ⟨rfl, rfl⟩, -, ⟨-, -, hw⟩, he⟩
    exact ⟨x, y, by rw [← he, ← eq_cpxCut_of_isCpx hw]⟩

/-- The addition graph of `ℂ^N` is an element of `N`. -/
theorem cpxAdd_mem_of_ZF : cpxAdd N ∈ N :=
  cpxGraph_mem hN hω hZF (op := fun a b ↦ a + b)
    (cpxRel_defBy hN hω hZF (defByOn_cpxAddBF hN hω (insertClosed_of_ZF_set hN hZF)))

/-- The scalar multiplication graph of `ℂ^N` is an element of `N`. -/
theorem cpxSmul_mem_of_ZF : cpxSmul N ∈ N :=
  cpxGraph_mem hN hω hZF (op := fun a b ↦ a * b)
    (cpxRel_defBy hN hω hZF (defByOn_cpxMulBF hN hω (insertClosed_of_ZF_set hN hZF)))

/-- The inner product graph of `ℂ^N` is an element of `N`. -/
theorem cpxIp_mem_of_ZF : cpxIp N ∈ N := by
  have hI := insertClosed_of_ZF_set hN hZF
  have hC := cpxClosed_of_ZF hN hω hZF
  have ct := (defByOn_isCpxBF hN hω hI).substW (![1, 0] : Fin 2 → Fin 5)
  have hconj := (defByOn_cpxConjBF hN hω hI).subst (![1, 2, 0] : Fin 3 → Fin 5)
  have hmul := (defByOn_cpxMulBF hN hω hI).subst (![1, 0, 3, 4] : Fin 4 → Fin 5)
  have hex := DefByOn.ex_of (C := fun v : Fin 4 → ZFSet.{0} ↦
      v 0 = ZFSet.omega ∧ IsCpx N (v 1) ∧ IsCpx N (v 2) ∧ IsCpx N (v 3))
    (ct.mono fun _ _ h ↦ h.1)
    ((hconj.mono fun _ _ h ↦ ⟨h.1.1, h.1.2.1, h.2⟩).and
      (hmul.mono fun _ _ h ↦ ⟨h.1.1, h.2, h.1.2.2.1, h.1.2.2.2⟩))
  refine cpxGraph_mem hN hω hZF (op := fun a b ↦ starRingEnd ℂ a * b)
    (cpxRel_defBy hN hω hZF (hex.of_iff fun v _ hG ↦ ?_))
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨t, -, -, h1, h2⟩
    rw [h2, ← h1]
  · intro h
    have hm := hC.conj_mem (mem_CN.2 hG.2.1)
    exact ⟨_, hm, isCpx_cpxCut hN hm, by rw [decC_cpxCut], by rw [decC_cpxCut]; exact h⟩

/-- The one-dimensional space `ℂ^N` is an element of `N`. -/
theorem cpxIPS_mem_of_ZF : cpxIPS N ∈ N := by
  have hI := insertClosed_of_ZF_set hN hZF
  have h0 := empty_mem_of_omega_mem hN hω
  exact hI.pair_mem h0 (CN_mem_of_ZF hN hω hZF) (hI.pair_mem h0 (cpxAdd_mem_of_ZF hN hω hZF)
    (hI.pair_mem h0 (cpxSmul_mem_of_ZF hN hω hZF) (cpxIp_mem_of_ZF hN hω hZF)))

/-! ### Cauchy completeness -/

/-- `ℂ^N` is Cauchy-complete in the sense of `N`. A Cauchy sequence `f ∈ N` of codes converges
in `ℂ`; the cut of its limit is in `N` by `cpxCut_mem_of_stages` applied to the tails of `f`. -/
theorem isCauchyHilbN_cpxIPS_of_ZF : IsCauchyHilbN N (cpxIPS N) := by
  have hC := cpxClosed_of_ZF hN hω hZF
  have hmem := cpxIPS_mem_of_ZF hN hω hZF
  refine ⟨isIPS_cpxIPS' hN hC hmem, fun f hfN hf hX hCau ↦ ?_⟩
  have hnat : ∀ n : ℕ, natZ n ∈ N := fun n ↦ hN.mem_trans (natZ_mem_omega n) hω
  have hCNN := CN_mem_of_ZF hN hω hZF
  have hX' : ∀ n : ℕ, funApp f (natZ n) ∈ CN N := fun n ↦ by simpa [cpxIPS] using hX n
  have hCau' : ∀ ε : ℚ, 0 < ε → ∃ n : ℕ, ∀ m k : ℕ, n ≤ m → n ≤ k →
      ‖decC (funApp f (natZ m)) - decC (funApp f (natZ k))‖ < (ε : ℝ) := by
    intro ε hε
    obtain ⟨n, hn⟩ := hCau ε hε
    refine ⟨n, fun m k hm hk ↦ ?_⟩
    have h := hn m k hm hk
    rw [distSq_cpxIPS' hN hC (hX' m) (hX' k)] at h
    exact lt_of_pow_lt_pow_left₀ 2 (by exact_mod_cast hε.le) h
  have hcs : CauchySeq fun n : ℕ ↦ decC (funApp f (natZ n)) := by
    refine Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_
    obtain ⟨ε', h1, h2⟩ := exists_rat_btwn hε
    obtain ⟨n, hn⟩ := hCau' ε' (by exact_mod_cast h1)
    exact ⟨n, fun m hm ↦ by rw [dist_eq_norm]; exact (hn m n hm le_rfl).trans h2⟩
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcs
  have hlim : ∀ ε : ℚ, 0 < ε → ∃ n : ℕ, ∀ m : ℕ, n ≤ m →
      ‖decC (funApp f (natZ m)) - z‖ < (ε : ℝ) := by
    intro ε hε
    obtain ⟨n, hn⟩ := Metric.tendsto_atTop.1 hz ε (by exact_mod_cast hε)
    exact ⟨n, fun m hm ↦ by rw [← dist_eq_norm]; exact hn m hm⟩
  -- The set `S` of pairs `(n, f(m))` with `m ≥ n`.
  let S : ZFSet.{0} := (ZFSet.prod ZFSet.omega (CN N)).sep fun p ↦
    ∃ n ∈ N, ∃ x ∈ N, p = ZFSet.pair n x ∧ ∃ m ∈ N, (n ∈ m ∨ n = m) ∧ ZFSet.pair m x ∈ f
  have hSN : S ∈ N := tailStage_mem hN hZF (prod_mem_of_ZF hN hω hZF hω hCNN) hfN
  have hS_iff : ∀ (n : ℕ) (x : ZFSet.{0}),
      ZFSet.pair (natZ n) x ∈ S ↔ ∃ m : ℕ, n ≤ m ∧ x = funApp f (natZ m) := by
    intro n x
    simp only [S, ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨-, n', -, x', -, heq, m, -, hnm, hmx⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 heq
      obtain ⟨m', hm', y, hy⟩ := hf.1 _ hmx
      obtain ⟨j, rfl⟩ := mem_omega_iff.1 hm'
      obtain ⟨rfl, -⟩ := ZFSet.pair_inj.1 hy
      exact ⟨j, natZ_mem_or_eq_iff.1 hnm, (funApp_eq_of_mem hf (natZ_mem_omega j) hmx).symm⟩
    · rintro ⟨m, hnm, rfl⟩
      have hp := pair_funApp_mem hf (natZ_mem_omega m)
      exact ⟨⟨natZ_mem_omega n, hX' m⟩, natZ n, hnat n, _, hN.mem_trans (hX' m) hCNN, rfl,
        natZ m, hnat m, natZ_mem_or_eq_iff.2 hnm, hp⟩
  have hS_nat : ∀ n c, ZFSet.pair n c ∈ S → ∃ k : ℕ, n = natZ k := fun n c h ↦
    mem_omega_iff.1 (ZFSet.pair_mem_prod.1 (ZFSet.mem_sep.1 h).1).1
  have hzN : cpxCut z ∈ N := by
    refine cpxCut_mem_of_stages hN hω hZF hSN
      (fun n c h ↦ (ZFSet.pair_mem_prod.1 (ZFSet.mem_sep.1 h).1).2) z ?_ ?_
    · intro ε hε
      obtain ⟨n, hn⟩ := hlim ε hε
      refine ⟨natZ n, ⟨_, (hS_iff n _).2 ⟨n, le_rfl, rfl⟩⟩, fun c hc ↦ ?_⟩
      obtain ⟨m, hm, rfl⟩ := (hS_iff n c).1 hc
      exact hn m hm
    · rintro n ⟨c₀, hc₀⟩ ε hε
      obtain ⟨k, rfl⟩ := hS_nat n c₀ hc₀
      obtain ⟨m, hm⟩ := hlim ε hε
      exact ⟨_, (hS_iff k _).2 ⟨max k m, le_max_left k m, rfl⟩, hm _ (le_max_right k m)⟩
  have hzC : cpxCut z ∈ CN N := hC.memCN hN hzN
  refine ⟨cpxCut z, by simpa [cpxIPS] using hzC, fun ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := hlim ε hε
  refine ⟨n, fun m hm ↦ ?_⟩
  rw [distSq_cpxIPS' hN hC (hX' m) hzC, decC_cpxCut]
  exact pow_lt_pow_left₀ (hn m hm) (norm_nonneg _) two_ne_zero

/-! ### Non-vacuity -/

/-- **Non-vacuity for every transitive model of ZF**: `ℂ^N` is an element of `N`, Cauchy-complete
and σ-complete in `N`'s sense, nonzero, with orthonormal basis `{1}`. -/
theorem cpxIPS_nonvacuous_of_ZF :
    cpxIPS N ∈ N ∧ IsCauchyHilbN N (cpxIPS N) ∧ IsSigmaHilbN N (cpxIPS N) ∧
      IsONBN N (cpxIPS N) {cpxCut 1} ∧ ∃ x ∈ ipsX (cpxIPS N), x ≠ vzero (cpxIPS N) := by
  have hC := cpxClosed_of_ZF hN hω hZF
  have hmem := cpxIPS_mem_of_ZF hN hω hZF
  have hI := insertClosed_of_ZF_set hN hZF
  have h0 := empty_mem_of_omega_mem hN hω
  have hB : ({cpxCut 1} : ZFSet.{0}) ∈ N := by
    rw [← LawfulSingleton.insert_empty_eq (cpxCut 1)]
    exact hI _ (mem_CN.1 (hC.oneCN hN)).1 ∅ h0
  exact ⟨hmem, isCauchyHilbN_cpxIPS_of_ZF hN hω hZF,
    isSigmaHilbN_cpxIPS' hN hC (cpxLimClosed_of_ZF hN hω hZF) hmem,
    isONBN_cpxIPS' hN hC hB, exists_ne_vzero_cpxIPS' hN hC⟩

end OnbCohen.Hilbert
