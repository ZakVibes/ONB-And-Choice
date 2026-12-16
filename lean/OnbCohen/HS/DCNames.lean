import OnbCohen.HS.DCStep
import OnbCohen.HS.CCC
import OnbCohen.HS.NotAC

/-!
# L11 step 1b: the countable closed set of names, in `V` and reflected into `S` (Push H2c1)

Design `hs-design.md` §4, L11 step 1 (with amendment A4: `⊥ < α`).

## Main results
* `exists_dcNames_V` (**C + α**, in `V`): for HS names `X`, `R`, `x0`, there exist a countable
  set `c` of HS names containing `x0` and a stage `α > ⊥` such that `X`, `R` and every member of
  `c` satisfy `LowFix α`, and for every `z ∈ c` and condition `p`, some `q ⊇ p` and `w ∈ c`
  satisfy `code q ⊩ dcStepF[z, w, X, R]`.
* `exists_dcNames`: the same reflected into an elementary hull `S` (`HSHull S`) with parameters
  `X`, `R`, `x0 ∈ S`, yielding `c : S` (with `c.1 ⊆ S` by `subset_hull_of_countable`) and a
  stage `α` of `S` (`StIn S α`) with `⊥ < α`.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Forcing.Named OnbCohen.Cohen

/-! ### The countable closed set of names in `V` -/

section InV

/-- One closure step in `V`: by density (`exists_frc_dcStepF`) and ccc
(`HCond.exists_maximal_antichain`), every HS name `z` has a countable set `s` of HS names such
that every condition `p` has an extension `q ⊇ p` forcing `dcStepF[z, w, X, R]` for some
`w ∈ s`. -/
private theorem exists_step_countable {z : ZFSet.{0}} (hz : hsData.IsName z ∧ hsData.HS z)
    (X R : ZFSet.{0}) :
    ∃ s : Set ZFSet.{0}, s.Countable ∧ (∀ w ∈ s, hsData.IsName w ∧ hsData.HS w) ∧
      ∀ p : HCond, ∃ q : HCond, p ⊆ q ∧ ∃ w ∈ s,
        hsData.Frc (code q) dcStepF default ![z, w, X, R] := by
  let D : Set HCond :=
    {q | ∃ w, hsData.IsName w ∧ hsData.HS w ∧ hsData.Frc (code q) dcStepF default ![z, w, X, R]}
  have hD : ∀ p, ∃ q ∈ D, p ⊆ q := fun p ↦ by
    obtain ⟨q, hpq, w, hw1, hw2, hf⟩ := exists_frc_dcStepF hz X R p
    exact ⟨q, ⟨w, hw1, hw2, hf⟩, hpq⟩
  obtain ⟨A, hAD, hAc, -, hApred⟩ := HCond.exists_maximal_antichain D hD
  have hex : ∀ a : A, ∃ w, hsData.IsName w ∧ hsData.HS w ∧
      hsData.Frc (code a.1) dcStepF default ![z, w, X, R] := fun a ↦ hAD a.2
  choose wit hwit using hex
  have : Countable A := Set.countable_coe_iff.2 hAc
  refine ⟨Set.range wit, Set.countable_range wit, ?_, fun p ↦ ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨(hwit a).1, (hwit a).2.1⟩
  · obtain ⟨a, haA, hcomp⟩ := hApred p
    refine ⟨p ∪ a, HCond.subset_union_left p a, wit ⟨a, haA⟩, ⟨⟨a, haA⟩, rfl⟩, ?_⟩
    exact hsData.frc_mono (code_mem_hsP a) (code_mem_hsP (p ∪ a))
      (le_code_iff.2 (HCond.subset_union_right hcomp)) dcStepF default _ (hwit ⟨a, haA⟩).2.2

/-- **(C + α), in `V`.** Every triple of HS names `X`, `R`, `x0` sits inside a countable closed
set `c` of HS names, with a strict upper bound `α > ⊥` on all supports (`LowFix α`). -/
theorem exists_dcNames_V {X R x0 : ZFSet.{0}} (hX : hsData.IsName X ∧ hsData.HS X)
    (hR : hsData.IsName R ∧ hsData.HS R) (hx0 : hsData.IsName x0 ∧ hsData.HS x0) :
    ∃ (c : ZFSet.{0}) (α : Stage), ⊥ < α ∧ LowFix α X ∧ LowFix α R ∧ x0 ∈ c ∧
      (∃ g : ℕ → ZFSet.{0}, ∀ y ∈ c, ∃ n, g n = y) ∧
      (∀ z ∈ c, hsData.IsName z ∧ hsData.HS z ∧ LowFix α z) ∧
      ∀ z ∈ c, ∀ p : HCond, ∃ q : HCond, p ⊆ q ∧ ∃ w ∈ c,
        hsData.Frc (code q) dcStepF default ![z, w, X, R] := by
  classical
  let step : ZFSet.{0} → Set ZFSet.{0} := fun z ↦
    if h : hsData.IsName z ∧ hsData.HS z then (exists_step_countable h X R).choose else ∅
  have hstep_c : ∀ z, (step z).Countable := fun z ↦ by
    by_cases h : hsData.IsName z ∧ hsData.HS z
    · simp only [step, h]
      exact (exists_step_countable h X R).choose_spec.1
    · simp only [step, h, ↓reduceDIte]
      exact Set.countable_empty
  have hstep_hs : ∀ z, ∀ w ∈ step z, hsData.IsName w ∧ hsData.HS w := fun z w hw ↦ by
    by_cases h : hsData.IsName z ∧ hsData.HS z
    · simp only [step, h] at hw
      exact (exists_step_countable h X R).choose_spec.2.1 w hw
    · simp only [step, h, ↓reduceDIte] at hw
      exact False.elim hw
  have hstep_cl : ∀ {z}, (hsData.IsName z ∧ hsData.HS z) →
      ∀ p : HCond, ∃ q : HCond, p ⊆ q ∧ ∃ w ∈ step z,
        hsData.Frc (code q) dcStepF default ![z, w, X, R] := fun {z} hz ↦ by
    simp only [step, hz]
    exact (exists_step_countable hz X R).choose_spec.2.2
  let cn : ℕ → Set ZFSet.{0} := Nat.rec {x0} fun _ prev ↦ prev ∪ ⋃ z ∈ prev, step z
  have hcn_c : ∀ n, (cn n).Countable := fun n ↦ by
    induction n with
    | zero => exact Set.countable_singleton x0
    | succ n ih => exact ih.union (ih.biUnion fun z _ ↦ hstep_c z)
  have hcn_hs : ∀ n, ∀ z ∈ cn n, hsData.IsName z ∧ hsData.HS z := fun n ↦ by
    induction n with
    | zero =>
      intro z hz
      exact (Set.mem_singleton_iff.1 hz) ▸ hx0
    | succ n ih =>
      rintro z (hz | hz)
      · exact ih z hz
      · obtain ⟨u, -, hzu⟩ := Set.mem_iUnion₂.1 hz
        exact hstep_hs u z hzu
  let C : Set ZFSet.{0} := ⋃ n, cn n
  have hC_c : C.Countable := Set.countable_iUnion hcn_c
  have hx0C : x0 ∈ C := Set.mem_iUnion.2 ⟨0, Set.mem_singleton x0⟩
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.1 hC_c
  let g : ℕ → ZFSet.{0} := fun n ↦ if f n ∈ C then f n else x0
  have hg_mem : ∀ n, g n ∈ C := fun n ↦ by
    by_cases h : f n ∈ C <;> simp [g, h, hx0C]
  have hg_surj : ∀ y ∈ C, ∃ n, g n = y := fun y hy ↦ by
    obtain ⟨n, hn⟩ := hf hy
    exact ⟨n, by simp [g, hn, hy]⟩
  let c : ZFSet.{0} := ZFSet.range g
  have hmem_c : ∀ y, y ∈ c ↔ y ∈ C := fun y ↦ by
    rw [ZFSet.mem_range]
    exact ⟨fun ⟨n, hn⟩ ↦ hn ▸ hg_mem n, fun hy ↦ hg_surj y hy⟩
  have hC_hs : ∀ z ∈ C, hsData.IsName z ∧ hsData.HS z := fun z hz ↦ by
    obtain ⟨n, hzn⟩ := Set.mem_iUnion.1 hz
    exact hcn_hs n z hzn
  obtain ⟨βX, hβX⟩ := exists_lowFix_of_mem_F ((hsData.hs_iff X).1 hX.2).1
  obtain ⟨βR, hβR⟩ := exists_lowFix_of_mem_F ((hsData.hs_iff R).1 hR.2).1
  have hexβ : ∀ n : ℕ, ∃ β : Stage, LowFix β (g n) := fun n ↦
    exists_lowFix_of_mem_F ((hsData.hs_iff (g n)).1 (hC_hs (g n) (hg_mem n)).2).1
  choose βn hβn using hexβ
  let seq : ℕ → Stage := fun k ↦ match k with
    | 0 => βX
    | 1 => βR
    | n + 2 => βn n
  obtain ⟨α, hα0, hα⟩ := exists_stage_gt_seq seq
  refine ⟨c, α, hα0, hβX.mono (le_of_lt (hα 0)), hβR.mono (le_of_lt (hα 1)),
    (hmem_c x0).2 hx0C, ⟨g, fun y hy ↦ ZFSet.mem_range.1 hy⟩, ?_, ?_⟩
  · intro z hz
    have hzC := (hmem_c z).1 hz
    obtain ⟨n, rfl⟩ := ZFSet.mem_range.1 hz
    exact ⟨(hC_hs _ hzC).1, (hC_hs _ hzC).2, (hβn n).mono (le_of_lt (hα (n + 2)))⟩
  · intro z hz p
    obtain ⟨n, hzn⟩ := Set.mem_iUnion.1 ((hmem_c z).1 hz)
    obtain ⟨q, hpq, w, hw, hf⟩ := hstep_cl (hcn_hs n z hzn) p
    exact ⟨q, hpq, w, (hmem_c w).2 (Set.mem_iUnion.2
      ⟨n + 1, Or.inr (Set.mem_iUnion₂.2 ⟨z, hzn, hw⟩)⟩), hf⟩

end InV

/-! ### Reflection into the elementary hull `S` -/

section Reflection

/-- The set `{(ordZ β, natZ n) : β < α, n : ℕ}` in `V`, whose `sgOf` is `fix (lowLabels α)`. -/
private noncomputable def lowLabelsZ (α : Stage) : ZFSet.{0} :=
  ZFSet.range fun p : {β : Stage // β < α} × ℕ ↦ labZ (p.1.1, p.2)

private theorem mem_lowLabelsZ {α : Stage} {z : ZFSet.{0}} :
    z ∈ lowLabelsZ α ↔ ∃ β < α, ∃ n : ℕ, z = labZ (β, n) := by
  rw [lowLabelsZ, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨β, hβ⟩, n⟩, rfl⟩
    exact ⟨β, hβ, n, rfl⟩
  · rintro ⟨β, hβ, n, rfl⟩
    exact ⟨⟨⟨β, hβ⟩, n⟩, rfl⟩

private theorem sgOf_lowLabelsZ (α : Stage) :
    hsData.sgOf (lowLabelsZ α) = fix (lowLabels α) := by
  rw [hsData_sgOf]
  refine hsSg_eq_fix fun ℓ ↦ ?_
  rw [mem_lowLabelsZ]
  constructor
  · rintro ⟨β, hβ, n, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (labZ_injective h)
    exact hβ
  · intro hℓ
    exact ⟨ℓ.1, hℓ, ℓ.2, rfl⟩

/-- Atomic `L⁺`-formula `q ⊩ dcStepF[z, u, X, R]`. -/
noncomputable def dcStepFrcAt (q z u X R : String) : (Lset.sum (Lfrc hsData)).Formula String :=
  frcAtF hsData dcStepF q ![z, u, X, R]

@[simp]
theorem realize_dcStepFrcAt (q z u X R : String) (v : String → ZFSet.{0}) :
    (dcStepFrcAt q z u X R).Realize v ↔
      hsData.Frc (v q) dcStepF default ![v z, v u, v X, v R] := by
  rw [dcStepFrcAt, realize_frcAtF]
  have h : v ∘ ![z, u, X, R] = ![v z, v u, v X, v R] := by
    funext i
    fin_cases i <;> rfl
  rw [h]

/-- "`a ∈ W`, `emp ∈ a`, and some `e` of pairs `(b, n)` with `b ∈ a` stabilizes `X`, `R` and
every member of `x`" (free variables `"a"`, `"W"`, `"emp"`, `"X"`, `"R"`, `"x"`). -/
noncomputable def dcStageF : (Lset.sum (Lfrc hsData)).Formula String :=
  memF "a" "W" ⊓ memF "emp" "a" ⊓
    exF "e" (stabAt hsData "e" "X" ⊓ stabAt hsData "e" "R" ⊓
      allF "z" (memF "z" "x" ⟹ stabAt hsData "e" "z") ⊓
      allF "z" (memF "z" "e" ⟹
        exF "b" (memF "b" "a" ⊓ exF "n" (pairEqAt "z" "b" "n"))))

theorem realize_dcStageF (v : String → ZFSet.{0}) :
    dcStageF.Realize v ↔ v "a" ∈ v "W" ∧ v "emp" ∈ v "a" ∧
      ∃ e : ZFSet.{0},
        (∀ π ∈ hsData.sgOf e, hsData.actName π (v "X") = v "X") ∧
        (∀ π ∈ hsData.sgOf e, hsData.actName π (v "R") = v "R") ∧
        (∀ z ∈ v "x", ∀ π ∈ hsData.sgOf e, hsData.actName π z = z) ∧
        ∀ z ∈ e, ∃ b ∈ v "a", ∃ n, z = ZFSet.pair b n := by
  simp only [dcStageF, Formula.realize_inf, realize_exF, realize_allF, Formula.realize_imp,
    realize_memF, realize_stabAt, realize_pairEqAt, Function.update_self, ne_eq,
    String.reduceEq, not_false_eq_true, Function.update_of_ne, and_assoc]

/-- "`x0 ∈ x`, `x` is enumerated by a functional set on `w`, every element of `x` is an HS name,
`x` is closed under forcing `dcStepF` over all conditions in `P`, and `dcStageF` holds for some
stage `a`" (free variables `"x"`, `"x0"`, `"w"`, `"W"`, `"emp"`, `"X"`, `"R"`). -/
noncomputable def dcNamesF : (Lset.sum (Lfrc hsData)).Formula String :=
  memF "x0" "x" ⊓
    exF "f" (ctblF hsData) ⊓
    allF "z" (memF "z" "x" ⟹ (isNameAt hsData "z" ⊓ hsAt hsData "z")) ⊓
    allF "z" (memF "z" "x" ⟹ allF "p" (PAt hsData "p" ⟹
      exF "q" (PAt hsData "q" ⊓ leAt hsData "q" "p" ⊓
        exF "u" (memF "u" "x" ⊓ dcStepFrcAt "q" "z" "u" "X" "R")))) ⊓
    exF "a" dcStageF

theorem realize_dcNamesF (v : String → ZFSet.{0}) :
    dcNamesF.Realize v ↔
      v "x0" ∈ v "x" ∧
      (∃ f : ZFSet.{0}, (∀ y ∈ v "x", ∃ n ∈ v "w", ZFSet.pair n y ∈ f) ∧
        ∀ n y z, ZFSet.pair n y ∈ f → ZFSet.pair n z ∈ f → y = z) ∧
      (∀ z ∈ v "x", hsData.IsName z ∧ hsData.HS z) ∧
      (∀ z ∈ v "x", ∀ p ∈ hsData.P, ∃ q ∈ hsData.P, hsData.le q p ∧
        ∃ u ∈ v "x", hsData.Frc q dcStepF default ![z, u, v "X", v "R"]) ∧
      ∃ a : ZFSet.{0}, dcStageF.Realize (Function.update v "a" a) := by
  simp only [dcNamesF, Formula.realize_inf, realize_exF, realize_allF, Formula.realize_imp,
    realize_memF, realize_ctblF, realize_isNameAt, realize_hsAt, realize_PAt, realize_leAt,
    realize_dcStepFrcAt, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
    Function.update_of_ne, and_assoc]

/-- **L11 step 1, reflected into the hull `S`.** For HS names `X`, `R`, `x0 ∈ S`, there exist
`c : S` (with every element of `c` in `S` and HS) and a stage `α` of `S` with `⊥ < α` such that
`X`, `R` and every member of `c` satisfy `LowFix α`, `x0 ∈ c`, and for every `z ∈ c` and condition
`p` of `V`, some `q ⊇ p` and `w ∈ c` satisfy `code q ⊩ dcStepF[z, w, X, R]`. -/
theorem exists_dcNames {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}}
    (hS : HSHull S) (X R x0 : S) (hX : hsData.IsName X.1 ∧ hsData.HS X.1)
    (hR : hsData.IsName R.1 ∧ hsData.HS R.1) (hx0 : hsData.IsName x0.1 ∧ hsData.HS x0.1) :
    ∃ (c : S) (α : Stage), StIn S α ∧ ⊥ < α ∧ LowFix α X.1 ∧ LowFix α R.1 ∧ x0.1 ∈ c.1 ∧
      (∀ z ∈ c.1, z ∈ S ∧ hsData.IsName z ∧ hsData.HS z ∧ LowFix α z) ∧
      ∀ z ∈ c.1, ∀ p : HCond, ∃ q : HCond, p ⊆ q ∧ ∃ w ∈ c.1,
        hsData.Frc (code q) dcStepF default ![z, w, X.1, R.1] := by
  classical
  let v0 : String → S := fun s ↦
    if s = "X" then X
    else if s = "R" then R
    else if s = "x0" then x0
    else if s = "w" then ⟨ZFSet.omega, hS.omega_mem⟩
    else if s = "W" then ⟨omega1Z, hS.omega1Z_mem⟩
    else ⟨∅, Hull.empty_mem S⟩
  obtain ⟨cV, αV, hαV0, hLowXV, hLowRV, hx0V, ⟨gV, hgV⟩, hcV_hs, hcV_cl⟩ :=
    exists_dcNames_V hX hR hx0
  obtain ⟨c, hc⟩ := Hull.exists_mem_of_realize S dcNamesF "x" v0 ⟨cV, by
    rw [realize_dcNamesF]
    simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
      Function.update_of_ne, Function.comp_apply, v0, ↓reduceIte]
    refine ⟨hx0V, ?_, fun z hz ↦ ⟨(hcV_hs z hz).1, (hcV_hs z hz).2.1⟩, ?_, ?_⟩
    · refine ⟨ZFSet.range fun n : ℕ ↦ ZFSet.pair (natZ n) (gV n), fun y hy ↦ ?_, ?_⟩
      · obtain ⟨n, rfl⟩ := hgV y hy
        exact ⟨natZ n, mem_omega_iff.2 ⟨n, rfl⟩, ZFSet.mem_range.2 ⟨n, rfl⟩⟩
      · intro n y z hy hz
        obtain ⟨m, hm⟩ := ZFSet.mem_range.1 hy
        obtain ⟨m', hm'⟩ := ZFSet.mem_range.1 hz
        obtain ⟨e1, e2⟩ := ZFSet.pair_inj.1 hm
        obtain ⟨e1', e2'⟩ := ZFSet.pair_inj.1 hm'
        rw [← e2, ← e2', natZ_injective (e1.trans e1'.symm)]
    · intro z hz p hp
      obtain ⟨p₀, rfl⟩ := mem_hsP.1 hp
      obtain ⟨q₀, hpq, w, hw, hf⟩ := hcV_cl z hz p₀
      exact ⟨code q₀, code_mem_hsP q₀, le_code_iff.2 hpq, w, hw, hf⟩
    · refine ⟨ordZ αV, ?_⟩
      rw [realize_dcStageF]
      simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
        Function.update_of_ne, Function.comp_apply, ↓reduceIte]
      refine ⟨ordZ_mem_omega1Z αV, ordZ_bot ▸ ordZ_mem_ordZ hαV0, lowLabelsZ αV,
        fun π hπ ↦ ?_, fun π hπ ↦ ?_, fun z hz π hπ ↦ ?_, fun z hz ↦ ?_⟩
      · rw [sgOf_lowLabelsZ] at hπ
        exact (hsData.mem_sym π _).1 (hLowXV hπ)
      · rw [sgOf_lowLabelsZ] at hπ
        exact (hsData.mem_sym π _).1 (hLowRV hπ)
      · rw [sgOf_lowLabelsZ] at hπ
        exact (hsData.mem_sym π _).1 ((hcV_hs z hz).2.2 hπ)
      · obtain ⟨β, hβ, n, rfl⟩ := mem_lowLabelsZ.1 hz
        exact ⟨ordZ β, ordZ_mem_ordZ hβ, natZ n, rfl⟩⟩
  rw [realize_dcNamesF] at hc
  simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
    Function.update_of_ne, Function.comp_apply, v0, ↓reduceIte] at hc
  obtain ⟨hx0c, hctbl, hchs, hccl, hstage⟩ := hc
  have hc_sub : ∀ z ∈ c.1, z ∈ S := by
    obtain ⟨f, hf1, hf2⟩ := hctbl
    refine subset_hull_of_countable S hS.omega_mem c.2
      ⟨fun n ↦ if h : ∃ y, ZFSet.pair (natZ n) y ∈ f then h.choose else ∅, fun y hy ↦ ?_⟩
    obtain ⟨m, hm, hmy⟩ := hf1 y hy
    obtain ⟨n, rfl⟩ := mem_omega_iff.1 hm
    have hex : ∃ y', ZFSet.pair (natZ n) y' ∈ f := ⟨y, hmy⟩
    exact ⟨n, by dsimp only; rw [dite_eq_left hex]; exact hf2 _ _ _ hex.choose_spec hmy⟩
  let vc : String → S := Function.update v0 "x" c
  have hvc : (Subtype.val ∘ vc) = Function.update (Subtype.val ∘ v0) "x" c.1 := by
    funext s
    by_cases hs : s = "x"
    · subst hs; simp [vc]
    · simp [vc, hs]
  obtain ⟨a, ha⟩ := Hull.exists_mem_of_realize S dcStageF "a" vc (by
    rw [hvc]
    exact hstage)
  rw [realize_dcStageF] at ha
  simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
    Function.update_of_ne, Function.comp_apply, vc, v0, ↓reduceIte] at ha
  obtain ⟨haW, haemp, e, hstabX, hstabR, hstabc, he⟩ := ha
  obtain ⟨α, hα⟩ := mem_omega1Z.1 haW
  have hSt : StIn S α := by rw [StIn, ← hα]; exact a.2
  have hα0 : ⊥ < α := by rw [← ordZ_mem_ordZ_iff, ordZ_bot, ← hα]; exact haemp
  have hfix_le : fix (lowLabels α) ≤ hsData.sgOf e := by
    intro π hπ
    rw [hsData_sgOf, mem_hsSg]
    intro β n hβn
    obtain ⟨b, hb, n', hn'⟩ := he _ hβn
    rw [hα] at hb
    have hβ : β < α := by
      rw [← ordZ_mem_ordZ_iff, (ZFSet.pair_inj.1 hn').1]
      exact hb
    exact mem_fix'.1 hπ β n hβ
  refine ⟨c, α, hSt, hα0,
    fun π hπ ↦ (hsData.mem_sym π _).2 (hstabX π (hfix_le hπ)),
    fun π hπ ↦ (hsData.mem_sym π _).2 (hstabR π (hfix_le hπ)),
    hx0c,
    fun z hz ↦ ⟨hc_sub z hz, (hchs z hz).1, (hchs z hz).2,
      fun π hπ ↦ (hsData.mem_sym π _).2 (hstabc z hz π (hfix_le hπ))⟩,
    fun z hz p ↦ ?_⟩
  obtain ⟨q', hq'P, hle, w, hw, hf⟩ := hccl z hz (code p) (code_mem_hsP p)
  obtain ⟨q, rfl⟩ := mem_hsP.1 hq'P
  exact ⟨q, le_code_iff.1 hle, w, hw, hf⟩

end Reflection

end OnbCohen.HS
