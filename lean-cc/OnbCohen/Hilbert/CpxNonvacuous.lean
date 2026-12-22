import OnbCohen.Hilbert.CpxClosed
import OnbCohen.Hilbert.M2

/-!
# Limit cuts in Cohen's `N` (Stage 4, Push 30, part 3)

Audit O13 §5 (limit-cut formula) and §7, O13b C1: towards the non-vacuity of M2's ONB clause in
the actual model `N = modelNOf cohenHull5 (genericG cohenHull5)`.

* `limCut_iff`: O13 §5's limit-cut formula. For a shrinking sequence `C ∈ N` of nonempty sets of
  complex codes converging to `z : ℂ`,
  `q < Re z ↔ ∃ q' > q, ∃ n ∈ ω, ∀ x ∈ C(n), ratZ q' ∈ fst x` (and `Im`, `snd`), with `q < q'`
  read through the parameter `shiftPar` (`u + 1/(n+1) ≤ t`).
* `cpxLimClosed_modelNOf`: **`CpxLimClosed N`** for every `CohenHull5` hull and generic `G`, by
  Separation on `QZ ∈ N` (no choice) and Pairing.
* `singleton_cpxCut_one_mem`: `{cpxCut 1} ∈ N`; `CN_mem_modelNOf`: `CN N ∈ N` (cuts defined in
  `N` by `CutDef`); `trivialIPS_mem_modelNOf`.
* `cohen_M2_nonvacuous_trivial`: the zero space is a σ-complete space of the M2 model (basis `∅`).
* `cohen_M2_cpx_facts`: `HasGaussRat`, `CpxLimClosed`, `CN N ∈ N`, `{cpxCut 1} ∈ N` there.
* `cohen_M2_nonvacuous_of_cpxClosed`: `ℂ^N` with basis `{cpxCut 1}` in the M2 model, **assuming**
  `CpxClosed N` and `cpxIPS N ∈ N` (not yet proved for Cohen's `N`: they need the graphs of
  rational `+` and `*` in `N`, which the hull `cohenHull5` does not contain as parameters).
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen

/-! ### The limit-cut formula (any transitive `N`) -/

/-- Real (`sel = true`) or imaginary (`sel = false`) part. -/
def cmpC (sel : Bool) (w : ℂ) : ℝ := if sel then w.re else w.im

/-- O13 §5's defining formula for the cut of the limit's real/imaginary part, with all
quantifiers bounded by `N`; `q < q'` is read through `sP` (`= shiftPar`). -/
def LimCut (N C sP om : ZFSet.{0}) (sel : Bool) (w : ZFSet.{0}) : Prop :=
  ∃ q' ∈ N, (∃ n ∈ N, ZFSet.pair (ZFSet.pair n w) q' ∈ sP) ∧
    ∃ n ∈ N, n ∈ om ∧ ∀ Cn ∈ N, ZFSet.pair n Cn ∈ C → ∀ x ∈ N, x ∈ Cn →
      ∃ a ∈ N, ∃ b ∈ N, x = ZFSet.pair a b ∧ q' ∈ (if sel then a else b)

theorem lt_of_mem_shiftPar {n w q' : ZFSet.{0}} (h : ZFSet.pair (ZFSet.pair n w) q' ∈ shiftPar) :
    ∃ u t : ℚ, u < t ∧ w = ratZ u ∧ q' = ratZ t := by
  rw [shiftPar, ZFSet.mem_range] at h
  obtain ⟨⟨⟨m, u, t⟩, hut⟩, heq⟩ := h
  obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 heq
  obtain ⟨-, h4⟩ := ZFSet.pair_inj.1 h1
  exact ⟨u, t, lt_of_lt_of_le (lt_add_of_pos_right u (invQ_pos m)) hut, h4.symm, h2.symm⟩

theorem ratZ_mem_sel_iff {N r₁ r₂ : ZFSet.{0}} (h₁ : IsCut N r₁) (h₂ : IsCut N r₂) (sel : Bool)
    (t : ℚ) : ratZ t ∈ (if sel then r₁ else r₂) ↔
      (t : ℝ) < cmpC sel (decC (ZFSet.pair r₁ r₂)) := by
  cases sel <;> simp [cmpC, ratZ_mem_iff_lt_dec h₁, ratZ_mem_iff_lt_dec h₂]

theorem abs_cmpC_sub_le (sel : Bool) (a b : ℂ) : |cmpC sel a - cmpC sel b| ≤ ‖a - b‖ := by
  cases sel
  · simpa [cmpC] using Complex.abs_im_le_norm (a - b)
  · simpa [cmpC] using Complex.abs_re_le_norm (a - b)

/-- **The limit-cut formula** (O13 §5). -/
theorem limCut_iff {N C : ZFSet.{0}} (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hQZ : QZ ∈ N) (hCN : C ∈ N) (hfun : IsFunOn ZFSet.omega C)
    (hsub : ∀ n : ℕ, funApp C (natZ n) ⊆ CN N)
    (hne : ∀ n : ℕ, ∃ x, x ∈ funApp C (natZ n))
    (hdec : ∀ n : ℕ, funApp C (natZ (n + 1)) ⊆ funApp C (natZ n)) {z : ℂ}
    (hconv : ∀ ε : ℚ, 0 < ε → ∃ n : ℕ, ∀ x ∈ funApp C (natZ n), ‖decC x - z‖ < (ε : ℝ))
    (sel : Bool) (q : ℚ) :
    LimCut N C shiftPar ZFSet.omega sel (ratZ q) ↔ (q : ℝ) < cmpC sel z := by
  have hmono : ∀ {m n}, m ≤ n → funApp C (natZ n) ⊆ funApp C (natZ m) := by
    intro m n hle
    induction hle with
    | refl => exact fun _ h ↦ h
    | step _ ih => exact fun _ h ↦ ih (hdec _ h)
  have hnatω : ∀ k : ℕ, natZ k ∈ ZFSet.omega := fun k ↦ mem_omega_iff.2 ⟨k, rfl⟩
  have hratN : ∀ t : ℚ, ratZ t ∈ N := fun t ↦ hN.mem_trans (ratZ_mem_QZ t) hQZ
  constructor
  · rintro ⟨q', -, ⟨n₀, -, hsh⟩, n, -, hnω, hall⟩
    obtain ⟨u, t, hut, hu, rfl⟩ := lt_of_mem_shiftPar hsh
    obtain rfl := ratZ_injective hu
    obtain ⟨k, rfl⟩ := mem_omega_iff.1 hnω
    refine lt_of_lt_of_le (b := (t : ℝ)) (by exact_mod_cast hut) (le_of_not_gt fun hlt ↦ ?_)
    obtain ⟨ε, hε0, hε⟩ := exists_rat_btwn (sub_pos.2 hlt)
    obtain ⟨m, hm⟩ := hconv ε (by exact_mod_cast hε0)
    obtain ⟨x, hx⟩ := hne (max k m)
    have hxk := hmono (le_max_left k m) hx
    have hxm := hmono (le_max_right k m) hx
    have hCk := pair_funApp_mem hfun (hnatω k)
    have hCkN : funApp C (natZ k) ∈ N := (mem_of_pair_mem_N hN (hN.mem_trans hCk hCN)).2
    obtain ⟨a, -, b, -, hxab, hta⟩ := hall _ hCkN hCk x (hN.mem_trans hxk hCkN) hxk
    obtain ⟨_, r₁, r₂, h₁, h₂, rfl⟩ := mem_CN.1 (hsub _ hxk)
    obtain ⟨e1, e2⟩ := ZFSet.pair_inj.1 hxab
    rw [← e1, ← e2] at hta
    have h1 := (ratZ_mem_sel_iff h₁ h₂ sel t).1 hta
    have h2 := hm _ hxm
    have h3 := abs_cmpC_sub_le sel (decC (ZFSet.pair r₁ r₂)) z
    have h4 := abs_lt.1 (lt_of_le_of_lt h3 h2)
    linarith [h4.2]
  · intro hq
    obtain ⟨t, hqt, htz⟩ := exists_rat_btwn hq
    have hqt' : q < t := by exact_mod_cast hqt
    obtain ⟨n₀, hn₀⟩ := exists_nat_one_div_lt (sub_pos.2 hqt')
    have hsh : ZFSet.pair (ZFSet.pair (natZ n₀) (ratZ q)) (ratZ t) ∈ shiftPar :=
      pair_pair_mem_shiftPar.2 ⟨q, t, by unfold invQ; linarith, rfl, rfl⟩
    obtain ⟨ε, hε0, hε⟩ := exists_rat_btwn (sub_pos.2 htz)
    obtain ⟨m, hm⟩ := hconv ε (by exact_mod_cast hε0)
    refine ⟨ratZ t, hratN t, ⟨natZ n₀, hN.mem_trans (hnatω n₀) hω, hsh⟩, natZ m,
      hN.mem_trans (hnatω m) hω, hnatω m, fun Cn _ hpair x _ hx ↦ ?_⟩
    obtain rfl := funApp_eq_of_mem hfun (hnatω m) hpair
    obtain ⟨_, r₁, r₂, h₁, h₂, rfl⟩ := mem_CN.1 (hsub _ hx)
    refine ⟨r₁, h₁.1, r₂, h₂.1, rfl, (ratZ_mem_sel_iff h₁ h₂ sel t).2 ?_⟩
    have h2 := hm _ hx
    have h3 := abs_cmpC_sub_le sel (decC (ZFSet.pair r₁ r₂)) z
    have h4 := abs_lt.1 (lt_of_le_of_lt h3 h2)
    linarith [h4.1]


/-! ### Cuts defined with bounded quantifiers (any transitive `N`) -/

/-- `IsCut` with all quantifiers bounded by `N`, `<` read through `sP` (`= shiftPar`), rationals
as elements of `Q` (`= QZ`). -/
def CutDef (N Q sP r : ZFSet.{0}) : Prop :=
  (∀ w ∈ N, w ∈ r → w ∈ Q) ∧ (∃ w ∈ N, w ∈ r) ∧ (∃ w ∈ N, w ∈ Q ∧ w ∉ r) ∧
    (∀ w₁ ∈ N, ∀ w₂ ∈ N, w₁ ∈ Q → w₂ ∈ r →
      (∃ n ∈ N, ZFSet.pair (ZFSet.pair n w₁) w₂ ∈ sP) → w₁ ∈ r) ∧
    (∀ w ∈ N, w ∈ r → ∃ w' ∈ N, w' ∈ r ∧ ∃ n ∈ N, ZFSet.pair (ZFSet.pair n w) w' ∈ sP)

theorem shiftLt_iff {N : ZFSet.{0}} (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (a b : ℚ) :
    (∃ n ∈ N, ZFSet.pair (ZFSet.pair n (ratZ a)) (ratZ b) ∈ shiftPar) ↔ a < b := by
  constructor
  · rintro ⟨n, -, hn⟩
    obtain ⟨u, t, hut, hu, ht⟩ := lt_of_mem_shiftPar hn
    rwa [ratZ_injective hu, ratZ_injective ht]
  · intro hab
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hab)
    exact ⟨natZ n, hN.mem_trans (mem_omega_iff.2 ⟨n, rfl⟩) hω,
      pair_pair_mem_shiftPar.2 ⟨a, b, by unfold invQ; linarith, rfl, rfl⟩⟩

theorem cutDef_iff {N r : ZFSet.{0}} (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hQZ : QZ ∈ N) (hr : r ∈ N) : CutDef N QZ shiftPar r ↔ IsCut N r := by
  have hratN : ∀ t : ℚ, ratZ t ∈ N := fun t ↦ hN.mem_trans (ratZ_mem_QZ t) hQZ
  constructor
  · rintro ⟨hsub, ⟨w, -, hw⟩, ⟨w', -, hw'Q, hw'⟩, hdown, hmax⟩
    have hsub' : r ⊆ QZ := fun x hx ↦ hsub x (hN.mem_trans hx hr) hx
    obtain ⟨q, rfl⟩ := mem_QZ.1 (hsub' hw)
    obtain ⟨q', rfl⟩ := mem_QZ.1 hw'Q
    refine ⟨hr, hsub', ⟨q, hw⟩, ⟨q', hw'⟩, fun q₁ q₂ hle h₂ ↦ ?_, fun q₁ h₁ ↦ ?_⟩
    · rcases hle.lt_or_eq with hlt | rfl
      · exact hdown _ (hratN q₁) _ (hratN q₂) (ratZ_mem_QZ q₁) h₂
          ((shiftLt_iff hN hω q₁ q₂).2 hlt)
      · exact h₂
    · obtain ⟨w, -, hw, n, hn, hsh⟩ := hmax _ (hratN q₁) h₁
      obtain ⟨t, rfl⟩ := mem_QZ.1 (hsub' hw)
      exact ⟨t, (shiftLt_iff hN hω q₁ t).1 ⟨n, hn, hsh⟩, hw⟩
  · rintro ⟨-, hsub, ⟨q, hq⟩, ⟨q', hq'⟩, hdown, hmax⟩
    refine ⟨fun w _ hw ↦ hsub hw, ⟨_, hratN q, hq⟩, ⟨_, hratN q', ratZ_mem_QZ q', hq'⟩,
      fun w₁ _ w₂ _ h₁ h₂ hlt ↦ ?_, fun w _ hw ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := mem_QZ.1 h₁
      obtain ⟨b, rfl⟩ := mem_QZ.1 (hsub h₂)
      exact hdown a b ((shiftLt_iff hN hω a b).1 hlt).le h₂
    · obtain ⟨a, rfl⟩ := mem_QZ.1 (hsub hw)
      obtain ⟨b, hab, hb⟩ := hmax a hw
      exact ⟨_, hratN b, hb, (shiftLt_iff hN hω a b).2 hab⟩

/-! ### Cohen's `N` -/

section Cohen

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- A hull element fixed by the collapse is in `N` (the value of its check name). -/
theorem mem_modelNOf_of_fixed (hG : IsGenericM S G) {z : ZFSet.{0}} (hz : z ∈ S)
    (hfix : (coll S ⟨z, hz⟩).1 = z) : z ∈ modelNOf S G := by
  have h := val_coll_mem_modelNOf (G := G) (τ := ⟨cohenData.chk z, chk_mem_hull S hz⟩)
    (cohenData.isName_check z) (cohenData.hs_check z)
  rwa [val_coll_chkOf hG ⟨z, hz⟩, hfix] at h

theorem QZ_mem_modelNOf (hS : CohenHull5 S) (hG : IsGenericM S G) : QZ ∈ modelNOf S G := by
  refine mem_modelNOf_of_fixed hG hS.QZ_mem ?_
  refine Hull.collapse_eq_self S ⟨QZ, hS.QZ_mem⟩ fun y hy ↦ ?_
  obtain ⟨q, rfl⟩ := mem_QZ.1 hy
  exact ⟨ratZ_mem_hull S q, collapse_ratZ S q⟩

theorem shiftPar_mem_modelNOf (hS : CohenHull4 S) (hG : IsGenericM S G) :
    shiftPar ∈ modelNOf S G := by
  have hmem : shiftPar ∈ FmlParams := by simp [FmlParams]
  exact mem_modelNOf_of_fixed hG (hS.fmlParams_mem _ hmem)
    (collapse_fmlParams S hS.ratCut_mem hS.fmlParams_mem shiftPar hmem)

/-- `LimCut` is definable in `N` (parameters `C`, `shiftPar`, `ω` as free variables 1–3). -/
theorem ndef_limCut (hG : IsGenericM S G) (sel : Bool) :
    NDef (ps0 (S := S) (G := G)) 4 fun v ↦
      LimCut (modelNOf S G) (v 1) (v 2) (v 3) sel (v 0) := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hI := insertClosed_modelNOf hG
  have h0 := empty_mem_N hG
  cases sel
  · refine ((NDef.pair2In (ps := ps0) (k := 6) hN hI h0 (.inr 0) (.inr 2) (.inr 1) (.inr 4)).exN.and
      ((NDef.mem ps0 (k := 6) (.inr 0) (.inr 5)).and
        ((NDef.pairIn ps0 (k := 7) hN (.inr 1) (.inr 0) (.inr 4)).imp
          ((NDef.mem ps0 (k := 8) (.inr 0) (.inr 1)).imp
            ((NDef.isPair ps0 (k := 10) hN (.inr 2) (.inr 1) (.inr 0)).and
              (NDef.mem ps0 (k := 10) (.inr 5) (.inr 0))).exN.exN).allN).allN).exN).exN.of_iff
      fun v _ ↦ ?_
    simp [LimCut]
  · refine ((NDef.pair2In (ps := ps0) (k := 6) hN hI h0 (.inr 0) (.inr 2) (.inr 1) (.inr 4)).exN.and
      ((NDef.mem ps0 (k := 6) (.inr 0) (.inr 5)).and
        ((NDef.pairIn ps0 (k := 7) hN (.inr 1) (.inr 0) (.inr 4)).imp
          ((NDef.mem ps0 (k := 8) (.inr 0) (.inr 1)).imp
            ((NDef.isPair ps0 (k := 10) hN (.inr 2) (.inr 1) (.inr 0)).and
              (NDef.mem ps0 (k := 10) (.inr 5) (.inr 1))).exN.exN).allN).allN).exN).exN.of_iff
      fun v _ ↦ ?_
    simp [LimCut]

/-- The cut of `Re`/`Im` of a limit is in `N` (Separation on `QZ`, with `limCut_iff`). -/
theorem realCut_lim_mem (hS : CohenHull5 S) (hG : IsGenericM S G) {C : ZFSet.{0}}
    (hCN : C ∈ modelNOf S G) (hfun : IsFunOn ZFSet.omega C)
    (hsub : ∀ n : ℕ, funApp C (natZ n) ⊆ CN (modelNOf S G))
    (hne : ∀ n : ℕ, ∃ x, x ∈ funApp C (natZ n))
    (hdec : ∀ n : ℕ, funApp C (natZ (n + 1)) ⊆ funApp C (natZ n)) {z : ℂ}
    (hconv : ∀ ε : ℚ, 0 < ε → ∃ n : ℕ, ∀ x ∈ funApp C (natZ n), ‖decC x - z‖ < (ε : ℝ))
    (sel : Bool) : realCut (cmpC sel z) ∈ modelNOf S G := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hω := omega_mem_modelNOf hG hS.omega_mem
  have hQZ := QZ_mem_modelNOf hS hG
  have hsep := sep_mem_N hG (ndef_limCut hG sel) ![C, shiftPar, ZFSet.omega]
    (fun i ↦ by
      fin_cases i
      · exact hCN
      · exact shiftPar_mem_modelNOf hS.toCohenHull4 hG
      · exact hω) hQZ
  convert hsep using 1
  ext w
  rw [ZFSet.mem_sep]
  change w ∈ realCut _ ↔ w ∈ QZ ∧ LimCut _ C shiftPar ZFSet.omega sel w
  constructor
  · intro hw
    obtain ⟨q, rfl⟩ := mem_QZ.1 (realCut_subset_QZ _ hw)
    exact ⟨ratZ_mem_QZ q, (limCut_iff hN hω hQZ hCN hfun hsub hne hdec hconv sel q).2
      ((ratZ_mem_realCut _ q).1 hw)⟩
  · rintro ⟨hw, hL⟩
    obtain ⟨q, rfl⟩ := mem_QZ.1 hw
    exact (ratZ_mem_realCut _ q).2
      ((limCut_iff hN hω hQZ hCN hfun hsub hne hdec hconv sel q).1 hL)

/-- **`CpxLimClosed N`** for Cohen's `N` (any `CohenHull5` hull, any generic `G`): the limit's
cut is defined in `N` by O13 §5's formula, by Separation on `QZ` and Pairing (no choice). -/
theorem cpxLimClosed_modelNOf (hS : CohenHull5 S) (hG : IsGenericM S G) :
    CpxLimClosed (modelNOf S G) := by
  intro C hCN hfun hsub hne hdec _ z hconv
  exact pair_mem_N' hG (realCut_lim_mem hS hG hCN hfun hsub hne hdec hconv true)
    (realCut_lim_mem hS hG hCN hfun hsub hne hdec hconv false)

/-- `{cpxCut 1} ∈ N` for Cohen's `N`. -/
theorem singleton_cpxCut_one_mem (hS : CohenHull4 S) (hG : IsGenericM S G) :
    ({cpxCut 1} : ZFSet.{0}) ∈ modelNOf S G := by
  have h1 : cpxCut 1 ∈ modelNOf S G := by
    have := mem_modelNOf_of_stmtParams hS hG (Or.inr ⟨((1 : ℚ), (0 : ℚ)), rfl⟩)
    simpa [cpxRatCut_eq_cpxCut] using this
  have he : ({cpxCut 1} : ZFSet.{0}) = insert (cpxCut 1) ∅ := by
    ext; simp
  rw [he]
  exact insertClosed_modelNOf hG _ h1 _ (empty_mem_N hG)

/-- `CutDef` is definable in `N` (variable `0` the cut, `1` = `QZ`, `2` = `shiftPar`). -/
theorem ndef_cutDef (hG : IsGenericM S G) :
    NDef (ps0 (S := S) (G := G)) 3 fun v ↦ CutDef (modelNOf S G) (v 1) (v 2) (v 0) := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hI := insertClosed_modelNOf hG
  have h0 := empty_mem_N hG
  refine (((NDef.mem ps0 (k := 4) (.inr 0) (.inr 1)).imp
      (NDef.mem ps0 (k := 4) (.inr 0) (.inr 2))).allN.and
    ((NDef.mem ps0 (k := 4) (.inr 0) (.inr 1)).exN.and
    (((NDef.mem ps0 (k := 4) (.inr 0) (.inr 2)).and
      (NDef.mem ps0 (k := 4) (.inr 0) (.inr 1)).not).exN.and
    (((NDef.mem ps0 (k := 5) (.inr 1) (.inr 3)).imp
      ((NDef.mem ps0 (k := 5) (.inr 0) (.inr 2)).imp
        ((NDef.pair2In (ps := ps0) (k := 6) hN hI h0 (.inr 0) (.inr 2) (.inr 1) (.inr 5)).exN.imp
          (NDef.mem ps0 (k := 5) (.inr 1) (.inr 2))))).allN.allN.and
    ((NDef.mem ps0 (k := 4) (.inr 0) (.inr 1)).imp
      ((NDef.mem ps0 (k := 5) (.inr 0) (.inr 2)).and
        (NDef.pair2In (ps := ps0) (k := 6) hN hI h0 (.inr 0) (.inr 2) (.inr 1)
          (.inr 5)).exN).exN).allN)))).of_iff fun v _ ↦ ?_
  simp [CutDef]

/-- "`c` is a pair of `CutDef` cuts" is definable in `N` (`0` = `c`, `1` = `QZ`, `2` =
`shiftPar`). -/
theorem ndef_cpxDef (hG : IsGenericM S G) :
    NDef (ps0 (S := S) (G := G)) 3 fun v ↦ ∃ r₁ ∈ modelNOf S G, ∃ r₂ ∈ modelNOf S G,
      v 0 = ZFSet.pair r₁ r₂ ∧ CutDef (modelNOf S G) (v 1) (v 2) r₁ ∧
        CutDef (modelNOf S G) (v 1) (v 2) r₂ := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  refine ((NDef.isPair ps0 (k := 5) hN (.inr 2) (.inr 1) (.inr 0)).and
    (((ndef_cutDef hG).subst ![.inr 1, .inr 3, .inr 4]).and
      ((ndef_cutDef hG).subst ![.inr 0, .inr 3, .inr 4]))).exN.exN.of_iff fun v _ ↦ ?_
  simp

/-- **`CN N ∈ N`** for Cohen's `N` (Power set, Product, Separation in `N`; no new hull
parameters). -/
theorem CN_mem_modelNOf (hS : CohenHull5 S) (hG : IsGenericM S G) :
    CN (modelNOf S G) ∈ modelNOf S G := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hω := omega_mem_modelNOf hG hS.omega_mem
  have hQZ := QZ_mem_modelNOf hS hG
  have hsP := shiftPar_mem_modelNOf hS.toCohenHull4 hG
  obtain ⟨PQ, hPQ, hPQe⟩ := powSub_mem_N hG hQZ
  have hX := prod_mem_N hG hPQ hPQ
  have hsep := sep_mem_N hG (ndef_cpxDef hG) ![QZ, shiftPar]
    (fun i ↦ by
      fin_cases i
      · exact hQZ
      · exact hsP) hX
  convert hsep using 1
  ext c
  rw [ZFSet.mem_sep, mem_CN]
  change _ ↔ _ ∧ ∃ r₁ ∈ modelNOf S G, ∃ r₂ ∈ modelNOf S G, c = ZFSet.pair r₁ r₂ ∧
    CutDef (modelNOf S G) QZ shiftPar r₁ ∧ CutDef (modelNOf S G) QZ shiftPar r₂
  constructor
  · rintro ⟨-, r₁, r₂, h₁, h₂, rfl⟩
    exact ⟨ZFSet.pair_mem_prod.2 ⟨(hPQe _).2 ⟨h₁.1, h₁.2.1⟩, (hPQe _).2 ⟨h₂.1, h₂.2.1⟩⟩,
      r₁, h₁.1, r₂, h₂.1, rfl, (cutDef_iff hN hω hQZ h₁.1).2 h₁,
      (cutDef_iff hN hω hQZ h₂.1).2 h₂⟩
  · rintro ⟨hcX, r₁, hr₁, r₂, hr₂, rfl, h₁, h₂⟩
    exact ⟨hN.mem_trans hcX hX, r₁, r₂, (cutDef_iff hN hω hQZ hr₁).1 h₁,
      (cutDef_iff hN hω hQZ hr₂).1 h₂, rfl⟩

theorem singleton_mem_modelNOf (hG : IsGenericM S G) {x : ZFSet.{0}} (hx : x ∈ modelNOf S G) :
    ({x} : ZFSet.{0}) ∈ modelNOf S G := by
  have he : ({x} : ZFSet.{0}) = insert x ∅ := by ext; simp
  rw [he]
  exact insertClosed_modelNOf hG _ hx _ (empty_mem_N hG)

/-- The trivial space `trivialIPS N` is an element of Cohen's `N`. -/
theorem trivialIPS_mem_modelNOf (hS : CohenHull5 S) (hG : IsGenericM S G) :
    trivialIPS (modelNOf S G) ∈ modelNOf S G := by
  have h0 := empty_mem_N hG
  have hs0 := singleton_mem_modelNOf hG h0
  have hp00 := pair_mem_N' hG h0 h0
  have hc00 : cpxRatCut 0 0 ∈ modelNOf S G :=
    mem_modelNOf_of_stmtParams hS.toCohenHull4 hG (Or.inr ⟨((0 : ℚ), (0 : ℚ)), rfl⟩)
  have hadd : trivialAdd ∈ modelNOf S G :=
    singleton_mem_modelNOf hG (pair_mem_N' hG hp00 h0)
  have hsmul : trivialSmul (modelNOf S G) ∈ modelNOf S G :=
    prod_mem_N hG (prod_mem_N hG (CN_mem_modelNOf hS hG) hs0) hs0
  have hip : trivialIp ∈ modelNOf S G :=
    singleton_mem_modelNOf hG (pair_mem_N' hG hp00 hc00)
  exact pair_mem_N' hG hs0 (pair_mem_N' hG hadd (pair_mem_N' hG hsmul hip))

end Cohen

/-! ### Non-vacuity of M2's ONB clause in the M2 model -/

/-- **The trivial space is a σ-complete space of the M2 model, with basis `∅`.** For
`N = modelNOf cohenHull5 (genericG cohenHull5)` (the model of `cohen_model_M2`):
`trivialIPS N ∈ N` (its scalar graph ranges over all of `CN N`, which is in `N`), it satisfies
`IsSigmaHilbN N`, and `∅` satisfies `IsONBN`. -/
theorem cohen_M2_nonvacuous_trivial :
    let N := modelNOf cohenHull5 (genericG cohenHull5)
    trivialIPS N ∈ N ∧ IsSigmaHilbN N (trivialIPS N) ∧ IsONBN N (trivialIPS N) ∅ := by
  have hG := isGenericM_genericG cohenHull5
  have hmem := trivialIPS_mem_modelNOf cohenHull5_spec hG
  have hGR := hasGaussRat_modelNOf cohenHull5_spec.toCohenHull4 hG
  exact ⟨hmem, isSigmaHilbN_trivialIPS hmem hGR,
    isONBN_trivialIPS isTransitive_modelNOf hmem hGR⟩

/-- **What the M2 model already provides for `ℂ^N`** (O13 §7, O13b C1): for
`N = modelNOf cohenHull5 (genericG cohenHull5)`, `N` has all Gaussian rationals, is closed under
limits of shrinking sequences of complex codes (`CpxLimClosed`, O13 §5's formula), and contains
`CN N` and `{cpxCut 1}`. -/
theorem cohen_M2_cpx_facts :
    let N := modelNOf cohenHull5 (genericG cohenHull5)
    HasGaussRat N ∧ CpxLimClosed N ∧ CN N ∈ N ∧ ({cpxCut 1} : ZFSet.{0}) ∈ N := by
  have hG := isGenericM_genericG cohenHull5
  exact ⟨hasGaussRat_modelNOf cohenHull5_spec.toCohenHull4 hG,
    cpxLimClosed_modelNOf cohenHull5_spec hG, CN_mem_modelNOf cohenHull5_spec hG,
    singleton_cpxCut_one_mem cohenHull5_spec.toCohenHull4 hG⟩

/-- **Non-vacuity in the M2 model with a nontrivial space, conditional form.** For
`N = modelNOf cohenHull5 (genericG cohenHull5)`: *if* `CpxClosed N` (closure of `N`'s complex
codes under `+`, `*`, `conj`) and `cpxIPS N ∈ N`, then `ℂ^N` is a nonzero σ-complete space of `N`
with orthonormal basis `{cpxCut 1}`. The remaining hypotheses are **not yet proved** for Cohen's
`N` (they need rational arithmetic inside `N`; see the Push 30 report). -/
theorem cohen_M2_nonvacuous_of_cpxClosed
    (hC : CpxClosed (modelNOf cohenHull5 (genericG cohenHull5)))
    (hmem : cpxIPS (modelNOf cohenHull5 (genericG cohenHull5)) ∈
      modelNOf cohenHull5 (genericG cohenHull5)) :
    let N := modelNOf cohenHull5 (genericG cohenHull5)
    IsSigmaHilbN N (cpxIPS N) ∧ IsONBN N (cpxIPS N) {cpxCut 1} ∧
      ∃ x ∈ ipsX (cpxIPS N), x ≠ vzero (cpxIPS N) := by
  have hG := isGenericM_genericG cohenHull5
  have hN := isTransitive_modelNOf (S := cohenHull5) (G := genericG cohenHull5)
  exact ⟨isSigmaHilbN_cpxIPS' hN hC (cpxLimClosed_modelNOf cohenHull5_spec hG) hmem,
    isONBN_cpxIPS' hN hC (singleton_cpxCut_one_mem cohenHull5_spec.toCohenHull4 hG),
    exists_ne_vzero_cpxIPS' hN hC⟩

end OnbCohen.Hilbert
