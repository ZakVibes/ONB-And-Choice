import OnbCohen.HS.Identify

/-!
# L7: fresh rows in the generic (Push H3a, checkpoint 2)

Design `hs-design.md` §4, L7 (= Note Lemma 4.6). Given a condition `s` with stages `≤ α` (`α` in
the hull `S`) whose part `s↾(α, D)` lies in `G`, and a finite forbidden set `X` of rows, there is
`π ∈ stagePermFix α D` sending every stage-`α` row of `s` outside `D` off `X` with `π • s ∈ G`.

Because `s` has stages `≤ α`, elements of `stagePerm α` do not change the values of `s`, only the
row indices at stage `α`. Hence we pick one fresh matching row at a time via a single definable
dense property (`freshRowF`, `exists_fresh_row`), iterate over `s.rows α \ D` by `Finset`
induction (`exists_fresh_rows_finset`), and extend the resulting finite injection to
`π ∈ stagePermFix α D` via `exists_stagePermFix_extend`.

## Main results
* `exists_fresh_row`: one row `m` of `s` at stage `α` is matched by some row `r ∉ Y` of `cOf S G`.
* `exists_fresh_rows`: **L7.** Full form with fixed rows `D` and `InG (cOf S G) (s.restrictAt α D)`.
* `exists_fresh_rows_stage`: special case `D = ∅` for a condition supported solely at stage `α`.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Forcing.Named

/-! ### One-row density formula -/

/-- "There is `r ∈ w` with `r ∉ M` such that every entry of row `m` of `s` at stage `a` appears
on row `r` of `x` at stage `a`" (free variables `"w"`, `"M"`, `"a"`, `"m"`, `"s"`, `"x"`). -/
noncomputable def freshRowF : (Lset.sum (Lfrc hsData)).Formula String :=
  exF "r" (memF "r" "w" ⊓ (memF "r" "M").not ⊓
    allF "k" (allF "v" (allF "u" (allF "c"
      (pairEqAt "u" "m" "k" ⟹ pairEqAt "c" "a" "u" ⟹ pairAt hsData "c" "v" "s" ⟹
        exF "u'" (exF "c'"
          (pairEqAt "u'" "r" "k" ⊓ pairEqAt "c'" "a" "u'" ⊓ pairAt hsData "c'" "v" "x")))))))

theorem realize_freshRowF (v : String → ZFSet.{0}) :
    freshRowF.Realize v ↔ ∃ r ∈ v "w", r ∉ v "M" ∧
      ∀ k val, ZFSet.pair (ZFSet.pair (v "a") (ZFSet.pair (v "m") k)) val ∈ v "s" →
        ZFSet.pair (ZFSet.pair (v "a") (ZFSet.pair r k)) val ∈ v "x" := by
  simp only [freshRowF, realize_exF, Formula.realize_inf, Formula.realize_not, realize_memF,
    realize_allF, Formula.realize_imp, realize_pairEqAt, realize_pairAt,
    Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne]
  constructor
  · rintro ⟨r, ⟨hrw, hrM⟩, hall⟩
    refine ⟨r, hrw, hrM, fun k val h ↦ ?_⟩
    obtain ⟨u', c', ⟨rfl, rfl⟩, hx⟩ := hall k val _ _ rfl rfl h
    exact hx
  · rintro ⟨r, hrw, hrM, hall⟩
    refine ⟨r, ⟨hrw, hrM⟩, fun k val u c hu hc h ↦ ?_⟩
    subst hu
    subst hc
    exact ⟨_, _, ⟨rfl, rfl⟩, hall k val h⟩

/-- Every condition `p` extends to a condition `q` copying row `m` of `s` at stage `α` onto a
fresh row `r ≥ M`. -/
theorem exists_ext_fresh_row (p : HCond) {α : Stage} {s : HCond} (hs : ∀ β ∈ s.supp, β ≤ α)
    (m M : ℕ) :
    ∃ q : HCond, p ⊆ q ∧ ∃ r ∈ ZFSet.omega, r ∉ natZ M ∧
      ∀ k val, ZFSet.pair (ZFSet.pair (ordZ α) (ZFSet.pair (natZ m) k)) val ∈ code s →
        ZFSet.pair (ZFSet.pair (ordZ α) (ZFSet.pair r k)) val ∈ code q := by
  classical
  let r : ℕ := max M ((p.rows α).sup id + 1)
  have hrM : M ≤ r := le_max_left _ _
  have hr_not_p : r ∉ p.rows α := fun h ↦ by
    have hlt : r < r := lt_of_lt_of_le
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) h)) (le_max_right _ _)
    exact lt_irrefl r hlt
  let s_m : HCond := s.filter fun β n ↦ β = α ∧ n = m
  have hs_m_supp : ∀ β ∈ s_m.supp, β ≤ α :=
    fun β hβ ↦ hs β (HCond.supp_mono (HCond.filter_subset s _) hβ)
  let τ : HPerm := single α (Equiv.swap m r)
  have hτ : τ ∈ stagePerm α := single_mem_stagePerm α _
  let t : HCond := τ • s_m
  have hcompat : HCond.Compatible p t := by
    rintro ⟨β, n, k⟩ v w hv hw
    rw [HCond.smul_apply_of_mem_stagePerm hτ hs_m_supp] at hw
    simp only [s_m, HCond.filter_apply] at hw
    split_ifs at hw with h1
    obtain ⟨rfl, h2⟩ := h1
    have hnr : n = r := by
      have h3 : τ β ((τ β)⁻¹ n) = τ β m := congrArg (τ β) h2
      simpa [τ, perm_apply_inv, Equiv.swap_apply_left] using h3
    subst hnr
    exact absurd (HCond.mem_rows_of_apply hv) hr_not_p
  refine ⟨p ∪ t, HCond.subset_union_left p t, natZ r, mem_omega_iff.2 ⟨r, rfl⟩, ?_, ?_⟩
  · intro h
    obtain ⟨j, hj, hje⟩ := Cohen.mem_natZ_iff.1 h
    have : r = j := Cohen.natZ_injective hje
    omega
  · intro k val hk
    obtain ⟨β', n', k', v', hs', he⟩ := mem_code.1 hk
    simp only [ent, ZFSet.pair_inj] at he
    obtain ⟨⟨hβ, hn, rfl⟩, rfl⟩ := he
    obtain rfl := ordZ_injective hβ
    obtain rfl := Cohen.natZ_injective hn
    have hinv : (τ α)⁻¹ r = m := by
      rw [Perm.inv_eq_iff_eq]
      simp [τ, Equiv.swap_apply_left]
    have ht : t (α, r, k') = some v' := by
      rw [HCond.smul_apply_of_mem_stagePerm hτ hs_m_supp, hinv,
        HCond.filter_apply_of_pos s ⟨rfl, rfl⟩]
      exact hs'
    have hq : (p ∪ t) (α, r, k') = some v' := HCond.subset_union_right hcompat _ _ ht
    exact ent_mem_code.2 hq

/-! ### Fresh rows in the hull -/

section HullFreshRows

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- **One fresh row.** For a condition `s` with stages `≤ α` (`α` in `S`), a row `m` and a finite
forbidden set `Y`, some row `r ∉ Y` of `cOf S G` at stage `α` matches every entry of row `m` of
`s`. -/
theorem exists_fresh_row (hS : HSHull S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    {s : HCond} (hs : ∀ β ∈ s.supp, β ≤ α) (m : ℕ) (Y : Finset ℕ) :
    ∃ r : ℕ, r ∉ Y ∧ ∀ k v, s (α, m, k) = some v → cOf S G α r k = v := by
  classical
  have hsS : code s ∈ S :=
    (code_mem_hull_iff hS.omega_mem).2 fun β hβ ↦ hα.of_le hS.omega_mem (hs β hβ)
  let M : ℕ := Y.sup id + 1
  have hM : ∀ y ∈ Y, y < M := fun y hy ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hy)
  obtain ⟨q, hqG, rz, hrz_w, hrz_M, hall⟩ := exists_condG_of_dense hG freshRowF
    (fun name ↦ if name = "A" then ⟨hsP, P_mem_hull (D := hsData) S⟩
      else if name = "w" then ⟨ZFSet.omega, hS.omega_mem⟩
      else if name = "M" then ⟨natZ M, Hull.natZ_mem S M⟩
      else if name = "a" then ⟨ordZ α, hα⟩
      else if name = "m" then ⟨natZ m, Hull.natZ_mem S m⟩
      else ⟨code s, hsS⟩) (by simp)
    (fun x ↦ ∃ r ∈ ZFSet.omega, r ∉ natZ M ∧
      ∀ k val, ZFSet.pair (ZFSet.pair (ordZ α) (ZFSet.pair (natZ m) k)) val ∈ code s →
        ZFSet.pair (ZFSet.pair (ordZ α) (ZFSet.pair r k)) val ∈ x)
    (fun a b ↦ by
      rw [realize_freshRowF]
      simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
        Function.update_of_ne, Function.comp_apply, ↓reduceIte])
    (fun p ↦ exists_ext_fresh_row p hs m M)
  obtain ⟨r, rfl⟩ := mem_omega_iff.1 hrz_w
  refine ⟨r, fun hrY ↦ hrz_M (Cohen.natZ_mem_natZ (hM r hrY)), fun k v hsm ↦ ?_⟩
  have hq : q (α, r, k) = some v := ent_mem_code.1 (hall (natZ k) (valZ v) (ent_mem_code.2 hsm))
  exact cOf_eq hG hqG hq

/-- Iterate `exists_fresh_row` over a finite set `R` of rows to get an injection off `Y` matching
each row of `s` at stage `α`. -/
theorem exists_fresh_rows_finset (hS : HSHull S) (hG : IsGenericM S G) {α : Stage}
    (hα : StIn S α) {s : HCond} (hs : ∀ β ∈ s.supp, β ≤ α) (R Y : Finset ℕ) :
    ∃ f : ℕ → ℕ, Set.InjOn f R ∧ (∀ m ∈ R, f m ∉ Y) ∧
      ∀ m ∈ R, ∀ k v, s (α, m, k) = some v → cOf S G α (f m) k = v := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨id, by simp, by simp, by simp⟩
  | insert m R hm ih =>
    obtain ⟨f, hfinj, hfY, hfc⟩ := ih
    obtain ⟨r, hr, hrc⟩ := exists_fresh_row hS hG hα hs m (Y ∪ R.image f)
    have hrY : r ∉ Y := fun h ↦ hr (Finset.mem_union_left _ h)
    have hrIm : r ∉ R.image f := fun h ↦ hr (Finset.mem_union_right _ h)
    refine ⟨Function.update f m r, ?_, ?_, ?_⟩
    · intro a ha b hb hab
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 ha) with rfl | haR <;>
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hb) with rfl | hbR
      · rfl
      · have hba : b ≠ a := fun h ↦ hm (h ▸ hbR)
        simp only [Function.update_self, Function.update_of_ne hba] at hab
        exact absurd (hab ▸ Finset.mem_image_of_mem f hbR) hrIm
      · have hab' : a ≠ b := fun h ↦ hm (h ▸ haR)
        simp only [Function.update_self, Function.update_of_ne hab'] at hab
        exact absurd (hab.symm ▸ Finset.mem_image_of_mem f haR) hrIm
      · have ham : a ≠ m := fun h ↦ hm (h ▸ haR)
        have hbm : b ≠ m := fun h ↦ hm (h ▸ hbR)
        simp only [Function.update_of_ne ham, Function.update_of_ne hbm] at hab
        exact hfinj (Finset.mem_coe.2 haR) (Finset.mem_coe.2 hbR) hab
    · intro m' hm'
      rcases Finset.mem_insert.1 hm' with rfl | hm'R
      · simpa using hrY
      · have hne : m' ≠ m := fun h ↦ hm (h ▸ hm'R)
        rw [Function.update_of_ne hne]
        exact hfY m' hm'R
    · intro m' hm' k v hsm'
      rcases Finset.mem_insert.1 hm' with rfl | hm'R
      · simpa using hrc k v hsm'
      · have hne : m' ≠ m := fun h ↦ hm (h ▸ hm'R)
        rw [Function.update_of_ne hne]
        exact hfc m' hm'R k v hsm'

/-- **L7, fresh rows.** For a condition `s` with stages `≤ α` (`α` in `S`) whose part `s↾(α, D)`
is in `G` and any finite `X`, some `π ∈ stagePermFix α D` sends every stage-`α` row of `s` outside
`D` off `X`, with `π • s ∈ G`. -/
theorem exists_fresh_rows (hS : HSHull S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    {s : HCond} (hs : ∀ β ∈ s.supp, β ≤ α) (D X : Finset ℕ)
    (hD : InG (cOf S G) (s.restrictAt α D)) :
    ∃ π ∈ stagePermFix α (D : Set ℕ),
      (∀ n ∈ s.rows α, n ∉ D → π α n ∉ X) ∧ InG (cOf S G) (π • s) := by
  classical
  obtain ⟨f, hfinj, hfY, hfc⟩ := exists_fresh_rows_finset hS hG hα hs (s.rows α \ D) (D ∪ X)
  obtain ⟨π, hπD, hπf⟩ := exists_stagePermFix_extend α D (s.rows α \ D) f hfinj
    (fun m hm ↦ (Finset.mem_sdiff.1 hm).2)
    (fun m hm hD' ↦ hfY m hm (Finset.mem_union_left _ hD'))
  refine ⟨π, hπD, fun n hn hnD ↦ ?_, ?_⟩
  · have hnR : n ∈ s.rows α \ D := Finset.mem_sdiff.2 ⟨hn, hnD⟩
    rw [hπf n hnR]
    exact fun hX ↦ hfY n hnR (Finset.mem_union_right _ hX)
  · intro β n k v hv
    rw [HCond.smul_apply_of_mem_stagePerm hπD.1 hs] at hv
    have hβα : β ≤ α := hs β (HCond.mem_supp_of_apply hv)
    rcases hβα.lt_or_eq with hlt | rfl
    · rw [hπD.1 β hlt.ne] at hv
      have hres : s.restrictAt α D (β, n, k) = some v := by
        rwa [HCond.restrictAt_apply_of_lt s D hlt]
      exact hD β n k v hres
    · set m : ℕ := (π β)⁻¹ n
      have hmn : π β m = n := perm_apply_inv (π β) n
      by_cases hmD : m ∈ D
      · have heq : n = m := by rw [← hmn, hπD.2 m hmD]
        have hres : s.restrictAt β D (β, n, k) = some v := by
          rw [HCond.restrictAt_apply_self s β (heq ▸ hmD), heq]
          exact hv
        exact hD β n k v hres
      · have hmR : m ∈ s.rows β \ D := Finset.mem_sdiff.2 ⟨HCond.mem_rows_of_apply hv, hmD⟩
        have hfm : f m = n := by rw [← hπf m hmR, hmn]
        rw [← hfm]
        exact hfc m hmR k v hv

/-- **L7, special case `D = ∅` for a single-stage condition.** If `s` uses only stage `α`
(`α` in `S`), some `π ∈ stagePerm α` moves all stage-`α` rows of `s` off `X`, with `π • s ∈ G`. -/
theorem exists_fresh_rows_stage (hS : HSHull S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    {s : HCond} (hs : ∀ β ∈ s.supp, β = α) (X : Finset ℕ) :
    ∃ π ∈ stagePerm α, (∀ n ∈ s.rows α, π α n ∉ X) ∧ InG (cOf S G) (π • s) := by
  have hD : InG (cOf S G) (s.restrictAt α ∅) := by
    have hempty : s.restrictAt α ∅ = ∅ := HCond.ext' fun ⟨β, n, k⟩ ↦ by
      rcases lt_trichotomy β α with hlt | rfl | hgt
      · rw [HCond.restrictAt_apply_of_lt s ∅ hlt]
        have hns : β ∉ s.supp := fun h ↦ hlt.ne (hs β h)
        exact HCond.apply_eq_none_of_not_mem_supp hns n k
      · exact HCond.restrictAt_apply_self_of_not_mem s β (Finset.notMem_empty n) k
      · exact HCond.restrictAt_apply_of_gt s ∅ hgt n k
    rw [hempty]
    exact inG_empty
  obtain ⟨π, hπ, hX, hG'⟩ :=
    exists_fresh_rows hS hG hα (fun β hβ ↦ (hs β hβ).le) ∅ X hD
  refine ⟨π, ?_, fun n hn ↦ hX n hn (Finset.notMem_empty n), hG'⟩
  simpa only [Finset.coe_empty, stagePermFix_empty] using hπ

end HullFreshRows

end OnbCohen.HS
