import OnbCohen.Hilbert.GSProj
import OnbCohen.Hilbert.Normalize
import OnbCohen.HS.NModelHS
import OnbCohen.HS.StageDef

/-!
# Projections onto closed spans and normalization stay in `N` (Push H4f, Step 1)

HS counterparts of `Hilbert/GSProj.lean` (`exists_vec_starProj`) and `Hilbert/Normalize.lean`
(`DefData.normalize_mem_level`), without needing a fixed space name `Hd` or base stage `α₀` in the
statements:

* `exists_vec_starProj_HS`: for every `Y ∈ modelNOf S G` and `v : Vec h`, the orthogonal projection
  of `embed hh v` onto `(span ℂ (vecSet hh Y)).topologicalClosure` is `embed hh w` for some
  `w : Vec h`.
* `exists_vec_normalize_HS`: for every `v : Vec h` with `embed hh v ≠ 0`,
  `‖embed hh v‖⁻¹ • embed hh v` is `embed hh w` for some `w : Vec h`.
-/

open FirstOrder FirstOrder.Language ZFSet Submodule

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen OnbCohen.Hilbert

section GSProjHS

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

private lemma mem_fmlParams_gqParH' : gqPar ∈ FmlParams := by simp [FmlParams]

/-- Parameter vector `![h, gqPar, Y]` in `modelNOf S G` for `GaussSet h Y`. -/
private noncomputable def gsPsH (hS : HSHull2 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Y : ZFSet.{0}} (hY : Y ∈ modelNOf S G) :
    Fin 3 → {x // x ∈ modelNOf S G} :=
  ![⟨h, hh.mem_N⟩, ⟨gqPar, fmlParam_mem_modelNOfH hS hG mem_fmlParams_gqParH'⟩, ⟨Y, hY⟩]

private theorem ndef_gaussMemH (hS : HSHull2 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Y : ZFSet.{0}} (hY : Y ∈ modelNOf S G) :
    NDef (gsPsH hS hG hh hY) 1 fun v ↦ v 0 ∈ ipsX h ∧
      (v 0 = vzero h ∨ ∃ y ∈ modelNOf S G, y ∈ Y ∧ GqSmulZ h y (v 0)) := by
  have hN : (modelNOf S G).IsTransitive := isTransitive_modelNOf
  refine ((NDef.inX (ps := gsPsH hS hG hh hY) hN hh (k := 1) (c₀ := 0) rfl (.inr 0)).and
    ((NDef.isZero (ps := gsPsH hS hG hh hY) hN hh (c₀ := 0) rfl (.inr 0)).or
      ((NDef.mem (gsPsH hS hG hh hY) (k := 2) (.inr 0) (.inl 2)).and
        (NDef.gqSmul (ps := gsPsH hS hG hh hY) hN hh (c₀ := 0) (c₁ := 1) rfl rfl
          (.inr 0) (.inr 1))).exN)).of_iff fun v _ ↦ ?_
  simp [gsPsH]

private theorem mem_gaussSet_iff_ndef (hY : Y ∈ modelNOf S G) (z : ZFSet.{0}) :
    z ∈ GaussSet h Y ↔
      z ∈ ipsX h ∧ (z = vzero h ∨ ∃ y ∈ modelNOf S G, y ∈ Y ∧ GqSmulZ h y z) := by
  have hN : (modelNOf S G).IsTransitive := isTransitive_modelNOf
  rw [GaussSet, ZFSet.mem_sep]
  refine and_congr_right fun _ ↦ ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · rcases h1 with h1 | ⟨y, hyY, hy⟩
    · exact Or.inl h1
    · exact Or.inr ⟨y, hN.mem_trans hyY hY, hyY, hy⟩
  · rcases h1 with h1 | ⟨y, -, hyY, hy⟩
    · exact Or.inl h1
    · exact Or.inr ⟨y, hyY, hy⟩

/-- `GaussSet h Y ∈ modelNOf S G` for every `Y ∈ modelNOf S G`. -/
theorem gaussSet_mem_modelNOf (hS : HSHull2 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Y : ZFSet.{0}} (hY : Y ∈ modelNOf S G) :
    GaussSet h Y ∈ modelNOf S G := by
  have hN : (modelNOf S G).IsTransitive := isTransitive_modelNOf
  have hsep := sep_mem_of_ndef hN (NOf_ZF hG hS.omega_mem) (ndef_gaussMemH hS hG hh hY)
    ![] (fun i ↦ i.elim0) (hh.ipsX_mem_N hN)
  convert hsep using 1
  ext z
  rw [ZFSet.mem_sep, mem_gaussSet_iff_ndef hY]
  simp only [Matrix.cons_val_zero]
  exact ⟨fun hz ↦ ⟨hz.1, hz⟩, fun hz ↦ hz.2⟩

/-- `GaussSet h Y` inherits any support `e` shared by `h` and `Y`. -/
theorem hasSupp_gaussSet (hS : HSHull2 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Y : ZFSet.{0}} (hY : Y ∈ modelNOf S G) {e : Set Label}
    (hhS : HasSupp S G e h) (hYS : HasSupp S G e Y) :
    HasSupp S G e (GaussSet h Y) := by
  refine hasSupp_set_of_ndef hG (ps := gsPsH hS hG hh hY) (fun i ↦ ?_)
    (ndef_gaussMemH hS hG hh hY) (gaussSet_mem_modelNOf hS hG hh hY) fun z ↦ ?_
  · fin_cases i
    · exact hhS
    · exact ⟨⟨hsData.chk gqPar, chk_mem_hull S (hS.fmlParams_mem _ mem_fmlParams_gqParH')⟩,
        hsData.isName_check _, hsData.hs_check _,
        val_coll_chk_fmlParamH hS hG mem_fmlParams_gqParH', le_sym_checkH _ _⟩
    · exact hYS
  · simpa only [Matrix.cons_val_zero] using mem_gaussSet_iff_ndef hY z

/-- A stage of the hull below which finitely many given elements of `N` are all supported. -/
theorem exists_stage_lowSupp (l : List ZFSet.{0}) (hl : ∀ x ∈ l, x ∈ modelNOf S G) :
    ∃ α, StIn S α ∧ ∀ x ∈ l, HasSupp S G (lowLabels α) x := by
  have : NoMaxOrder Stage := Cardinal.noMaxOrder (Cardinal.aleph0_le_aleph 0)
  induction l with
  | nil => exact ⟨⊥, stIn_bot S, fun x hx ↦ absurd hx List.not_mem_nil⟩
  | cons x l ih =>
    obtain ⟨α, hα, hall⟩ := ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)
    obtain ⟨E, hES, hE⟩ := exists_hasSupp_finset (hl x List.mem_cons_self)
    obtain ⟨β, hβ, hβle⟩ := exists_stage_bound E hES
    have hx : HasSupp S G (lowLabels (Order.succ β)) x :=
      hE.mono fun ℓ hℓ ↦
        show ℓ.1 < Order.succ β from (hβle ℓ (Finset.mem_coe.1 hℓ)).trans_lt (Order.lt_succ β)
    rcases le_total α (Order.succ β) with hle | hle
    · refine ⟨Order.succ β, hβ.succ, fun y hy ↦ ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy'
      · exact hx
      · exact (hall y hy').mono fun ℓ hℓ ↦
          show ℓ.1 < Order.succ β from lt_of_lt_of_le (show ℓ.1 < α from hℓ) hle
    · refine ⟨α, hα, fun y hy ↦ ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy'
      · exact hx.mono fun ℓ hℓ ↦
          show ℓ.1 < α from lt_of_lt_of_le (show ℓ.1 < Order.succ β from hℓ) hle
      · exact hall y hy'

/-- A stage of the hull below which three given elements of `N` are all supported. -/
theorem exists_stage_lowSupp₃ {a b c : ZFSet.{0}} (ha : a ∈ modelNOf S G)
    (hb : b ∈ modelNOf S G) (hc : c ∈ modelNOf S G) :
    ∃ α, StIn S α ∧ HasSupp S G (lowLabels α) a ∧ HasSupp S G (lowLabels α) b ∧
      HasSupp S G (lowLabels α) c := by
  have hl : ∀ x ∈ [a, b, c], x ∈ modelNOf S G := by
    intro x hx
    rcases List.mem_cons.1 hx with h1 | hx
    · exact h1 ▸ ha
    rcases List.mem_cons.1 hx with h1 | hx
    · exact h1 ▸ hb
    rcases List.mem_cons.1 hx with h1 | hx
    · exact h1 ▸ hc
    · exact absurd hx List.not_mem_nil
  obtain ⟨α, hα, hall⟩ := exists_stage_lowSupp (S := S) (G := G) [a, b, c] hl
  exact ⟨α, hα, hall a List.mem_cons_self,
    hall b (List.mem_cons_of_mem _ List.mem_cons_self),
    hall c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩

/-- A vector supported below `α` lies in level `∅` of the stage-`α` core. -/
theorem embed_mem_level_empty_of_lowSupp (hS : HSHull2 S) (hG : IsGenericM S G) {α : Stage}
    (hα : StIn S α) {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}}
    (hHd : Hd ∈ S ∧ hsData.IsName Hd ∧ hsData.HS Hd) (hHdv : hval S G Hd = h)
    (hE₀ : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ ((∅ : Finset ℕ) : Set ℕ))) ≤
      hsData.sym Hd) (v : Vec h) (hv : HasSupp S G (lowLabels α) v.1) :
    embed hh v ∈ level (hsCore hS hG hα hh hHd hHdv (E₀ := ∅) hE₀).Gr
      (hsCore hS hG hα hh hHd hHdv (E₀ := ∅) hE₀).vHS
      (hsCore hS hG hα hh hHd hHdv (E₀ := ∅) hE₀).vval ∅ :=
  (hsCore_level_iff hS hG hα hh hHd hHdv hE₀ ∅ (embed hh v)).2
    ⟨v, rfl, hv.mono Set.subset_union_left⟩

/-- A vector of level `∅` of the stage-`α` core is `embed hh w` for some `w : Vec h`. -/
theorem exists_vec_of_mem_level_empty (hS : HSHull2 S) (hG : IsGenericM S G) {α : Stage}
    (hα : StIn S α) {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}}
    (hHd : Hd ∈ S ∧ hsData.IsName Hd ∧ hsData.HS Hd) (hHdv : hval S G Hd = h)
    (hE₀ : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ ((∅ : Finset ℕ) : Set ℕ))) ≤
      hsData.sym Hd) {u : HilbCompletion (modelNOf S G) h hh}
    (hu : u ∈ level (hsCore hS hG hα hh hHd hHdv (E₀ := ∅) hE₀).Gr
      (hsCore hS hG hα hh hHd hHdv (E₀ := ∅) hE₀).vHS
      (hsCore hS hG hα hh hHd hHdv (E₀ := ∅) hE₀).vval ∅) :
    ∃ w : Vec h, embed hh w = u := by
  obtain ⟨w, hw, -⟩ := (hsCore_level_iff hS hG hα hh hHd hHdv hE₀ ∅ u).1 hu
  exact ⟨w, hw.symm⟩

/-- The projection lemma at a stage `α` below which `h`, `Y` and `v` are supported. -/
theorem exists_vec_starProj_stage (hS : HSHull2 S) (hG : IsGenericM S G) {α : Stage}
    (hα : StIn S α) {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}}
    (hHd : Hd ∈ S ∧ hsData.IsName Hd ∧ hsData.HS Hd) (hHdv : hval S G Hd = h)
    (hE₀ : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ ((∅ : Finset ℕ) : Set ℕ))) ≤
      hsData.sym Hd) (hσ : IsSigmaHilbN (modelNOf S G) h)
    {Y : ZFSet.{0}} (hY : Y ∈ modelNOf S G) (hhLow : HasSupp S G (lowLabels α) h)
    (hYLow : HasSupp S G (lowLabels α) Y) (v : Vec h) (hvLow : HasSupp S G (lowLabels α) v.1) :
    haveI : (span ℂ (vecSet hh Y)).topologicalClosure.HasOrthogonalProjection := by
      have : CompleteSpace (span ℂ (vecSet hh Y)).topologicalClosure :=
        (Submodule.isClosed_topologicalClosure _).completeSpace_coe
      infer_instance
    ∃ w : Vec h, embed hh w =
      (span ℂ (vecSet hh Y)).topologicalClosure.starProjection (embed hh v) := by
  obtain ⟨K, hK1, hK2, hKv, hKfix⟩ := hasSupp_gaussSet hS hG hh hY hhLow hYLow
  have hKfix' : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ ((∅ : Finset ℕ) : Set ℕ))) ≤
      hsData.sym K.1 := (fix_anti Set.subset_union_left).trans hKfix
  have hKHS : (hsCore hS hG hα hh hHd hHdv (E₀ := ∅) hE₀).sHS K.1 :=
    hSat_of_fix_le ⟨K.2, hK1, hK2⟩ hKfix'
  have hKFix := fixed_GrH_of_fix_le (S := S) (α := α) (E := ∅) (σ := K.1) hKfix'
  have hsval : (hsCore hS hG hα hh hHd hHdv (E₀ := ∅) hE₀).sval K.1 =
      vecSet hh (GaussSet h Y) := by
    have h1 : svalH (α := α) hh K.1 = svalOf (SN := StName α) hh (hval S G) K.1 :=
      svalH_of_mem hh K.2
    have h2 : hval S G K.1 = GaussSet h Y := (hval_of_mem K.2).trans hKv
    change svalH (α := α) hh K.1 = _
    rw [h1]
    change embed hh '' {y : Vec h | y.1 ∈ hval S G K.1} = _
    rw [h2]
    rfl
  have hGC : GaussClosed ((hsCore hS hG hα hh hHd hHdv (E₀ := ∅) hE₀).sval K.1) := by
    rw [hsval]; exact gaussClosed_gaussSet hh Y
  have hvLvl := embed_mem_level_empty_of_lowSupp hS hG hα hh hHd hHdv hE₀ v hvLow
  have hmem := (hsDefData hS hG hα hh hHd hHdv (E₀ := ∅) hE₀ hσ).starProj_mem_level
    Finset.Subset.rfl hKHS hKFix hGC hvLvl
  obtain ⟨w, hw⟩ := exists_vec_of_mem_level_empty hS hG hα hh hHd hHdv hE₀ hmem
  have hsp : span ℂ ((hsCore hS hG hα hh hHd hHdv (E₀ := ∅) hE₀).sval K.1) =
      span ℂ (vecSet hh Y) := by
    rw [hsval, span_gaussSet]
  refine ⟨w, hw.trans ?_⟩
  congr 2
  rw [hsp]

/-- **Projections onto closed spans of sets of `N` stay in `N`.** For every `Y ∈ modelNOf S G`
and `v : Vec h`, the orthogonal projection of `embed hh v` onto the closed span of
`vecSet hh Y` lies in `Set.range (embed hh)`. -/
theorem exists_vec_starProj_HS (hS : HSHull2 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) (hσ : IsSigmaHilbN (modelNOf S G) h)
    {Y : ZFSet.{0}} (hY : Y ∈ modelNOf S G) (v : Vec h) :
    haveI : (span ℂ (vecSet hh Y)).topologicalClosure.HasOrthogonalProjection := by
      have : CompleteSpace (span ℂ (vecSet hh Y)).topologicalClosure :=
        (Submodule.isClosed_topologicalClosure _).completeSpace_coe
      infer_instance
    ∃ w : Vec h, embed hh w =
      (span ℂ (vecSet hh Y)).topologicalClosure.starProjection (embed hh v) := by
  have hvN : v.1 ∈ modelNOf S G := hh.mem_N_of_mem_ipsX isTransitive_modelNOf v.2
  obtain ⟨α, hα, hhLow, hYLow, hvLow⟩ := exists_stage_lowSupp₃ hh.mem_N hY hvN
  obtain ⟨Hd, hHd1, hHd2, hHdv, hHdfix⟩ := id hhLow
  exact exists_vec_starProj_stage hS hG hα hh ⟨Hd.2, hHd1, hHd2⟩
    ((hval_of_mem Hd.2).trans hHdv) ((fix_anti Set.subset_union_left).trans hHdfix) hσ hY
    hhLow hYLow v hvLow

/-- **Normalization stays in `N`.** For every nonzero `v : Vec h`, `‖embed hh v‖⁻¹ • embed hh v`
lies in `Set.range (embed hh)`. -/
theorem exists_vec_normalize_HS (hS : HSHull2 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) (hσ : IsSigmaHilbN (modelNOf S G) h) (v : Vec h)
    (hv : embed hh v ≠ 0) :
    ∃ w : Vec h, embed hh w = ((‖embed hh v‖ : ℂ))⁻¹ • embed hh v := by
  have hvN : v.1 ∈ modelNOf S G := hh.mem_N_of_mem_ipsX isTransitive_modelNOf v.2
  obtain ⟨α, hα, hhLow, -, hvLow⟩ := exists_stage_lowSupp₃ hh.mem_N hvN hvN
  obtain ⟨Hd, hHd1, hHd2, hHdv, hHdfix⟩ := hhLow
  have hHd : Hd.1 ∈ S ∧ hsData.IsName Hd.1 ∧ hsData.HS Hd.1 := ⟨Hd.2, hHd1, hHd2⟩
  have hHdv' : hval S G Hd.1 = h := (hval_of_mem Hd.2).trans hHdv
  have hE₀ : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ ((∅ : Finset ℕ) : Set ℕ))) ≤
      hsData.sym Hd.1 := (fix_anti Set.subset_union_left).trans hHdfix
  have hvLvl := embed_mem_level_empty_of_lowSupp hS hG hα hh hHd hHdv' hE₀ v hvLow
  have hmem := (hsDefData hS hG hα hh hHd hHdv' (E₀ := ∅) hE₀ hσ).normalize_mem_level
    Finset.Subset.rfl hvLvl hv
  exact exists_vec_of_mem_level_empty hS hG hα hh hHd hHdv' hE₀ hmem

end GSProjHS

end OnbCohen.HS
