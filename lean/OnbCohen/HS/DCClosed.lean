import OnbCohen.HS.DCOrbit
import OnbCohen.HS.DCNames
import OnbCohen.Cohen.Group

/-!
# L11 step 3: closure of `Ż^G ∩ X^G` and packaging for H2d (Push H2c2)

Design `hs-design.md` §4 L11 steps 2–3 and §11 C2.

## Main results
* `dcNextF`, `realize_dcNextF`: the `L⁺`-formula
  `∃ u ∈ c, ∃ w, actR(g, u, w) ∧ x ⊩ dcStepF[a, w, X, R]`, defining the `π`-image of the dense
  step set for `a = π · z` from parameters `c, g, a, X, R ∈ S`.
* `zName_closed`: if `E` fixes `X` and `R`, `e = labsetZ E`, `Zs = zName c e`, every `z ∈ c` is
  an HS name in `S`, and `c` satisfies the density clause of `exists_dcNames`, then whenever
  `R^G` is total on `X^G`, every `y ∈ Zs^G ∩ X^G` has an `R^G`-successor `y' ∈ Zs^G ∩ X^G`.
* `exists_dcClosed`: packages `exists_dcNames`, `exists_finset_fix_le_sym_of_lowFix`, `zName`,
  and `zName_closed` into the single theorem Push H2d starts from.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Forcing.Named

/-! ### Closure of `Ż^G ∩ X^G` -/

/-- The `L⁺`-formula `∃ u ∈ c, ∃ w, actR(g, u, w) ∧ x ⊩ dcStepF[a, w, X, R]`
(free variables `"x"`, `"c"`, `"g"`, `"a"`, `"X"`, `"R"`). -/
noncomputable def dcNextF : (Lset.sum (Lfrc hsData)).Formula String :=
  exF "u" (memF "u" "c" ⊓
    exF "w" (hsData.actRAt "g" "u" "w" ⊓ dcStepFrcAt "x" "a" "w" "X" "R"))

theorem realize_dcNextF (v : String → ZFSet.{0}) :
    dcNextF.Realize v ↔
      ∃ u ∈ v "c", ∃ w, w = hsData.actName (hsData.gOf (v "g")) u ∧
        hsData.Frc (v "x") dcStepF default ![v "a", w, v "X", v "R"] := by
  simp only [dcNextF, realize_exF, Formula.realize_inf, realize_memF, realize_actRAt,
    realize_dcStepFrcAt, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
    Function.update_of_ne]

/-- **L11 step 3 (closure of `Ż^G ∩ X^G`).** Under the hypotheses of `exists_dcNames` and a
finite support `E` fixing `X` and `R`, if `R^G` is total on `X^G` then `Ż^G ∩ X^G` is closed
under taking an `R^G`-successor. -/
theorem zName_closed {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
    {G : Set (Hull.Model S)} (_hS : HSHull S) (hG : IsGenericM S G) {X R c e Zs : S}
    {E : Finset Label} (he : e.1 = labsetZ E) (hZ : Zs.1 = zName c.1 e.1)
    (hX : hsData.IsName X.1 ∧ hsData.HS X.1) (hR : hsData.IsName R.1 ∧ hsData.HS R.1)
    (hEX : fix (E : Set Label) ≤ hsData.sym X.1) (hER : fix (E : Set Label) ≤ hsData.sym R.1)
    (hc : ∀ z ∈ c.1, z ∈ S ∧ hsData.IsName z ∧ hsData.HS z)
    (hstep : ∀ z ∈ c.1, ∀ p : HCond, ∃ q : HCond, p ⊆ q ∧ ∃ w ∈ c.1,
      hsData.Frc (code q) dcStepF default ![z, w, X.1, R.1]) :
    ∀ y ∈ val (GzOf S G) (coll S Zs).1, y ∈ val (GzOf S G) (coll S X).1 →
      (∀ x ∈ val (GzOf S G) (coll S X).1, ∃ y' ∈ val (GzOf S G) (coll S X).1,
        ZFSet.pair x y' ∈ val (GzOf S G) (coll S R).1) →
      ∃ y' ∈ val (GzOf S G) (coll S Zs).1,
        y' ∈ val (GzOf S G) (coll S X).1 ∧ ZFSet.pair y y' ∈ val (GzOf S G) (coll S R).1 := by
  intro y hyZ hyX htot
  have hcN : ∀ z ∈ c.1, hsData.IsName z := fun z hz ↦ (hc z hz).2.1
  have hcHS : ∀ z ∈ c.1, hsData.HS z := fun z hz ↦ (hc z hz).2.2
  obtain ⟨a, ha_orb, rfl⟩ := (mem_val_coll_zName hG hZ hcN).1 hyZ
  have haN : hsData.IsName a.1 := isName_of_mem_zOrbit hcN ha_orb
  have haHS : hsData.HS a.1 := hs_of_mem_zOrbit hcHS ha_orb
  obtain ⟨z, -, g, hgS, hzc, hg_sg, ha_eq⟩ :=
    exists_mem_hull_of_mem_zOrbit S c.2 e.2 a.2 ha_orb
  let π : HPerm := hsData.gOf g
  have hπE : π ∈ fix (E : Set Label) := by
    have h := hg_sg
    rw [he, hsData_sgOf_labsetZ] at h
    exact h
  have hπX : hsData.actName π X.1 = X.1 := (hsData.mem_sym π X.1).1 (hEX hπE)
  have hπR : hsData.actName π R.1 = R.1 := (hsData.mem_sym π R.1).1 (hER hπE)
  let Q : ZFSet.{0} → Prop := fun q' ↦
    ∃ u ∈ c.1, ∃ w, w = hsData.actName π u ∧
      hsData.Frc q' dcStepF default ![a.1, w, X.1, R.1]
  let v : String → S := fun s ↦
    if s = "A" then ⟨hsP, P_mem_hull S⟩
    else if s = "c" then c
    else if s = "g" then ⟨g, hgS⟩
    else if s = "a" then a
    else if s = "X" then X
    else R
  have hφ : ∀ q' b : ZFSet.{0},
      dcNextF.Realize (Function.update (Function.update (Subtype.val ∘ v) "y" b) "x" q') ↔
        Q q' := fun q' b ↦ by
    rw [realize_dcNextF]
    simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
      Function.update_of_ne, Function.comp_apply, v, ↓reduceIte, Q, π]
  have hd : ∀ p : HCond, ∃ q : HCond, p ⊆ q ∧ Q (code q) := by
    intro p
    obtain ⟨q₀, hq₀, u, huc, hf⟩ := hstep z hzc (π⁻¹ • p)
    refine ⟨π • q₀, ?_, u, huc, hsData.actName π u, rfl, ?_⟩
    · have h := (HCond.smul_subset_smul_iff (π := π)).2 hq₀
      rwa [smul_inv_smul] at h
    · have hf' := (hsData.frc_actName_iff π (code_mem_hsP q₀) dcStepF
        (fun i ↦ i.elim) fun i ↦ by
          fin_cases i
          · exact hcN z hzc
          · exact hcN u huc
          · exact hX.1
          · exact hR.1).1 hf
      rw [hsData_act, hact_code] at hf'
      have hv_eq : hsData.actName π ∘ (default : Empty → ZFSet.{0}) = default :=
        funext fun i ↦ i.elim
      have hxs_eq : hsData.actName π ∘ ![z, u, X.1, R.1] =
          ![a.1, hsData.actName π u, X.1, R.1] := by
        funext i
        fin_cases i
        · exact ha_eq.symm
        · rfl
        · exact hπX
        · exact hπR
      rwa [hv_eq, hxs_eq] at hf'
  obtain ⟨q, hqG, u, huc, w, rfl, hfq⟩ := exists_condG_of_dense hG dcNextF v rfl Q hφ hd
  have hwS : hsData.actName π u ∈ S := actName_mem_hull_of_gOf S hgS (hc u huc).1
  let wS : S := ⟨hsData.actName π u, hwS⟩
  have hwN : hsData.IsName wS.1 := hsData.isName_actName π (hcN u huc)
  have hwHS : hsData.HS wS.1 := hsData.hs_actName π (hcHS u huc)
  have hwZ : val (GzOf S G) (coll S wS).1 ∈ val (GzOf S G) (coll S Zs).1 :=
    (mem_val_coll_zName hG hZ hcN).2 ⟨wS, mem_zOrbit.2 ⟨u, huc, π, hg_sg, rfl⟩, rfl⟩
  let xs : Fin 4 → S := ![a, wS, X, R]
  have hxs : ∀ i : Fin 4, hsData.IsName (xs i).1 ∧ hsData.HS (xs i).1 := fun i ↦ by
    fin_cases i
    · exact ⟨haN, haHS⟩
    · exact ⟨hwN, hwHS⟩
    · exact hX
    · exact hR
  have hreal := (truth_lemma hG dcStepF xs hxs).2 ⟨⟨code q, hqG.1⟩, hqG.2, by
    have hfun : (fun i : Fin 4 ↦ (xs i).1) = ![a.1, wS.1, X.1, R.1] := by
      funext i
      fin_cases i <;> rfl
    rw [hfun]
    exact hfq⟩
  have hreal' : (letI := Cohen.setStr (modelNOf S G); dcStepF.Realize default
      ![(⟨val (GzOf S G) (coll S a).1, val_coll_mem_modelNOf haN haHS⟩ : NOf S G),
        ⟨val (GzOf S G) (coll S wS).1, val_coll_mem_modelNOf hwN hwHS⟩,
        ⟨val (GzOf S G) (coll S X).1, val_coll_mem_modelNOf hX.1 hX.2⟩,
        ⟨val (GzOf S G) (coll S R).1, val_coll_mem_modelNOf hR.1 hR.2⟩]) := by
    have hfun : (fun i : Fin 4 ↦ (⟨val (GzOf S G) (coll S (xs i)).1,
        val_coll_mem_modelNOf (hxs i).1 (hxs i).2⟩ : NOf S G)) =
        ![(⟨val (GzOf S G) (coll S a).1, val_coll_mem_modelNOf haN haHS⟩ : NOf S G),
          ⟨val (GzOf S G) (coll S wS).1, val_coll_mem_modelNOf hwN hwHS⟩,
          ⟨val (GzOf S G) (coll S X).1, val_coll_mem_modelNOf hX.1 hX.2⟩,
          ⟨val (GzOf S G) (coll S R).1, val_coll_mem_modelNOf hR.1 hR.2⟩] := by
      funext i
      fin_cases i <;> rfl
    rw [← hfun]
    exact hreal
  have hstepN := (realize_dcStepF isTransitive_modelNOf _ _ _ _).1 hreal' ⟨hyX, htot⟩
  exact ⟨val (GzOf S G) (coll S wS).1, hwZ, hstepN⟩

/-! ### Packaging for Push H2d -/

/-- **L11 steps 1–3 packaged for Push H2d.** For HS names `X`, `R`, `x0 ∈ S`, there exist
`c, e, Zs ∈ S`, a stage `α > ⊥` of `S`, and a finite support `E` below `α` with stages in `S`
fixing `X` and `R` such that `e = labsetZ E`, `Zs = zName c e` is an HS name fixed by `fix E`,
`x0 ∈ c` (so `x0^G ∈ Zs^G`), every `z ∈ c` is an HS name in `S` with `LowFix α`, and whenever
`R^G` is total on `X^G`, `Zs^G ∩ X^G` is closed under taking an `R^G`-successor. -/
theorem exists_dcClosed {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}}
    [Countable S] {G : Set (Hull.Model S)} (hS : HSHull S) (hG : IsGenericM S G) (X R x0 : S)
    (hX : hsData.IsName X.1 ∧ hsData.HS X.1) (hR : hsData.IsName R.1 ∧ hsData.HS R.1)
    (hx0 : hsData.IsName x0.1 ∧ hsData.HS x0.1) :
    ∃ (c e Zs : S) (α : Stage) (E : Finset Label), StIn S α ∧ ⊥ < α ∧
      (∀ ℓ ∈ E, ℓ.1 < α ∧ StIn S ℓ.1) ∧ e.1 = labsetZ E ∧ Zs.1 = zName c.1 e.1 ∧
      fix (E : Set Label) ≤ hsData.sym X.1 ∧ fix (E : Set Label) ≤ hsData.sym R.1 ∧
      x0.1 ∈ c.1 ∧ (∀ z ∈ c.1, z ∈ S ∧ hsData.IsName z ∧ hsData.HS z ∧ LowFix α z) ∧
      hsData.IsName Zs.1 ∧ hsData.HS Zs.1 ∧ fix (E : Set Label) ≤ hsData.sym Zs.1 ∧
      val (GzOf S G) (coll S x0).1 ∈ val (GzOf S G) (coll S Zs).1 ∧
      ∀ y ∈ val (GzOf S G) (coll S Zs).1, y ∈ val (GzOf S G) (coll S X).1 →
        (∀ x ∈ val (GzOf S G) (coll S X).1, ∃ y' ∈ val (GzOf S G) (coll S X).1,
          ZFSet.pair x y' ∈ val (GzOf S G) (coll S R).1) →
        ∃ y' ∈ val (GzOf S G) (coll S Zs).1,
          y' ∈ val (GzOf S G) (coll S X).1 ∧ ZFSet.pair y y' ∈ val (GzOf S G) (coll S R).1 := by
  classical
  obtain ⟨c, α, hSt, hα0, hLowX, hLowR, hx0c, hc, hstep⟩ := exists_dcNames hS X R x0 hX hR hx0
  obtain ⟨EX, hEXS, hEXα, hEX⟩ := exists_finset_fix_le_sym_of_lowFix X hX.2 hLowX
  obtain ⟨ER, hERS, hERα, hER⟩ := exists_finset_fix_le_sym_of_lowFix R hR.2 hLowR
  let E : Finset Label := EX ∪ ER
  have hE : ∀ ℓ ∈ E, ℓ.1 < α ∧ StIn S ℓ.1 := by
    intro ℓ hℓ
    rcases Finset.mem_union.1 hℓ with h | h
    · exact ⟨hEXα ℓ h, hEXS ℓ h⟩
    · exact ⟨hERα ℓ h, hERS ℓ h⟩
  have hEX' : fix (E : Set Label) ≤ hsData.sym X.1 :=
    (fix_anti (Finset.coe_subset.2 Finset.subset_union_left)).trans hEX
  have hER' : fix (E : Set Label) ≤ hsData.sym R.1 :=
    (fix_anti (Finset.coe_subset.2 Finset.subset_union_right)).trans hER
  let e : S := ⟨labsetZ E, labsetZ_mem_hull hS.omega_mem fun ℓ hℓ ↦ (hE ℓ hℓ).2⟩
  let Zs : S := ⟨zName c.1 e.1, zName_mem_hull S c.2 e.2⟩
  have hcN : ∀ z ∈ c.1, hsData.IsName z := fun z hz ↦ (hc z hz).2.1
  have hcHS : ∀ z ∈ c.1, hsData.HS z := fun z hz ↦ (hc z hz).2.2.1
  have hsgF : hsData.sgOf e.1 ∈ hsData.F := by
    change hsData.sgOf (labsetZ E) ∈ hsData.F
    rw [hsData_sgOf_labsetZ]
    exact fix_mem_hsData_F E
  have hfixZ : fix (E : Set Label) ≤ hsData.sym Zs.1 := by
    rw [← hsData_sgOf_labsetZ E]
    exact le_sym_zName c.1 (labsetZ E)
  refine ⟨c, e, Zs, α, E, hSt, hα0, hE, rfl, rfl, hEX', hER', hx0c, hc,
    isName_zName hcN, hs_zName hcHS hsgF, hfixZ,
    val_coll_mem_val_coll_zName hG rfl hcN hx0c,
    zName_closed hS hG rfl rfl hX hR hEX' hER'
      (fun z hz ↦ ⟨(hc z hz).1, (hc z hz).2.1, (hc z hz).2.2.1⟩) hstep⟩

end OnbCohen.HS
