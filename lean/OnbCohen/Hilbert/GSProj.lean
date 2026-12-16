import OnbCohen.Hilbert.SpanProj
import OnbCohen.Hilbert.Listing

/-!
# Projections onto closed spans of sets of `N` stay in `N` (Stage 4, Push 29, part 2)

For Cohen's `N` with a σ-complete `h` (`IsSigmaHilbN`): for **every** `Y ∈ N` and `v ∈ X`, the
orthogonal projection of `j v` onto the closed span of `j '' (Y ∩ X)` is `j w` for some `w ∈ X`
(`exists_vec_starProj`). This is what A4 (`gs_named`) needs for the Gram–Schmidt residuals of an
arbitrary family (audit O12, A9), proved without any internal H2:

* the Gaussian-rational multiples `GaussSet h Y = {0} ∪ {(p + q i) · y : y ∈ Y ∩ X}` form a set of
  `N` (Separation, `NDef`), with an HS name fixed by some `fix E` (F3, `exists_name_of_ndef`);
* it is `GaussClosed` and has the same span as `Y ∩ X`, so Stage 2's `DefData.starProj_mem_level`
  (`SpanProj.lean`, from `cohenDefData`'s `sep`, `sigma_complete`, `mem_level_of_unique`) puts
  the projection in `S_E ⊆ H^N`.
-/

open FirstOrder FirstOrder.Language ZFSet Submodule

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen CohenAct

/-! ### The atom `z = (p + q i) · y` -/

/-- `y ∈ X ∧ ∃ (m, c) ∈ gq, z = vsmul h c y`, in variables `![h, gq, y, z]`. -/
def gqSmulBF : Lset.BoundedFormula Empty 4 :=
  reindex inXBF ![0, 2] ⊓ ∃' ∃' (reindex pairInBF ![4, 5, 1] ⊓ reindex vsmulEqBF ![0, 5, 2, 3])

/-- `z` is a Gaussian-rational multiple of `y ∈ X`. -/
def GqSmulZ (h y z : ZFSet.{0}) : Prop :=
  y ∈ ipsX h ∧ ∃ p q : ℚ, z = vsmul h (cpxRatCut p q) y

theorem exists_of_pair_mem_gqPar {m c : ZFSet.{0}} (hmc : ZFSet.pair m c ∈ gqPar) :
    ∃ p q : ℚ, m = natZ (Encodable.encode (p, q)) ∧ c = cpxRatCut p q := by
  rw [gqPar, ZFSet.mem_range] at hmc
  obtain ⟨⟨p, q⟩, he⟩ := hmc
  obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 he
  exact ⟨p, q, h1.symm, h2.symm⟩

theorem realize_gqSmulBF {N : ZFSet.{0}} (hN : N.IsTransitive) {h : ZFSet.{0}}
    (hh : IsIPS N h) (xs : Fin 4 → {x // x ∈ N}) (h0 : (xs 0).1 = h) (h1 : (xs 1).1 = gqPar) :
    (letI := setStr N; gqSmulBF.Realize default xs) ↔ GqSmulZ h (xs 2).1 (xs 3).1 := by
  let := setStr N
  simp only [gqSmulBF, BoundedFormula.realize_inf, BoundedFormula.realize_ex, realize_reindex,
    realize_pairInBF hN]
  rw [realize_inXBF hN hh _ (by simpa using h0)]
  simp only [Function.comp_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  refine and_congr_right fun hy ↦ ?_
  constructor
  · rintro ⟨m, c, hmc, hv⟩
    change ZFSet.pair m.1 c.1 ∈ (xs 1).1 at hmc
    rw [h1] at hmc
    obtain ⟨p, q, -, hc⟩ := exists_of_pair_mem_gqPar hmc
    have hcN : c.1 ∈ CN N := by rw [hc]; exact hh.has_gaussRat.mem_CN p q
    have := (realize_vsmulEqBF hN hh
      (Fin.snoc (α := fun _ ↦ {x // x ∈ N}) (Fin.snoc (α := fun _ ↦ {x // x ∈ N}) xs m) c ∘
        ![0, 5, 2, 3]) h0 hcN hy).1 hv
    change (xs 3).1 = vsmul h c.1 (xs 2).1 at this
    exact ⟨p, q, hc ▸ this⟩
  · rintro ⟨p, q, hz⟩
    have hpair : ZFSet.pair (natZ (Encodable.encode (p, q))) (cpxRatCut p q) ∈ gqPar :=
      pair_encode_mem_gqPar.2 rfl
    have hmN := pair_mem_N hN (h1 ▸ (xs 1).2) hpair
    let m : {x // x ∈ N} := ⟨_, hmN.1⟩
    let c : {x // x ∈ N} := ⟨_, hmN.2⟩
    refine ⟨m, c, by change _ ∈ (xs 1).1; rw [h1]; exact hpair, ?_⟩
    rw [realize_vsmulEqBF hN hh
      (Fin.snoc (α := fun _ ↦ {x // x ∈ N}) (Fin.snoc (α := fun _ ↦ {x // x ∈ N}) xs m) c ∘
        ![0, 5, 2, 3]) h0 (hh.has_gaussRat.mem_CN p q) hy]
    exact hz

/-- The atom `GqSmulZ` (parameters `c₀ = h`, `c₁ = gqPar`). -/
theorem NDef.gqSmul {N : ZFSet.{0}} {p k : ℕ} {ps : Fin p → {x // x ∈ N}}
    (hN : N.IsTransitive) {h : ZFSet.{0}} (hh : IsIPS N h) {c₀ c₁ : Fin p}
    (hc₀ : (ps c₀).1 = h) (hc₁ : (ps c₁).1 = gqPar) (a b : Fin p ⊕ Fin k) :
    NDef ps k fun v ↦ GqSmulZ h (slotVal ps v a) (slotVal ps v b) := by
  simpa using NDef.atomOn ps gqSmulBF (fun ys ↦ ys 0 = h ∧ ys 1 = gqPar)
    (fun ys ↦ GqSmulZ h (ys 2) (ys 3))
    (fun ys hy ↦ realize_gqSmulBF hN hh ys hy.1 hy.2) ![.inl c₀, .inl c₁, a, b]
    (fun _ ↦ by simp [hc₀, hc₁])

/-! ### The Gaussian multiples of `Y` -/

/-- `{0} ∪ {(p + q i) · y : y ∈ Y ∩ X, p, q ∈ ℚ}`. -/
noncomputable def GaussSet (h Y : ZFSet.{0}) : ZFSet.{0} :=
  (ipsX h).sep fun z ↦ z = vzero h ∨ ∃ y ∈ Y, GqSmulZ h y z

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

section Names

variable (hS : CohenHull4 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
  (hh : IsIPS (modelNOf S G) h)
include hS hG hh

/-- The parameter list `![h, gqPar, Y]`. -/
private noncomputable def gsPs {Y : ZFSet.{0}} (hY : Y ∈ modelNOf S G) :
    Fin 3 → {x // x ∈ modelNOf S G} :=
  ![⟨h, hh.mem_N⟩, ⟨gqPar, fmlParam_mem_modelNOf hS hG mem_fmlParams_gqPar⟩, ⟨Y, hY⟩]

theorem ndef_gaussMem {Y : ZFSet.{0}} (hY : Y ∈ modelNOf S G) :
    NDef (gsPs hS hG hh hY) 1 fun v ↦ v 0 ∈ ipsX h ∧
      (v 0 = vzero h ∨ ∃ y ∈ modelNOf S G, y ∈ Y ∧ GqSmulZ h y (v 0)) := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  refine ((NDef.inX (ps := gsPs hS hG hh hY) hN hh (k := 1) (c₀ := 0) rfl (.inr 0)).and
    ((NDef.isZero (ps := gsPs hS hG hh hY) hN hh (c₀ := 0) rfl (.inr 0)).or
      ((NDef.mem (gsPs hS hG hh hY) (k := 2) (.inr 0) (.inl 2)).and
        (NDef.gqSmul (ps := gsPs hS hG hh hY) hN hh (c₀ := 0) (c₁ := 1) rfl rfl
          (.inr 0) (.inr 1))).exN)).of_iff fun v _ ↦ ?_
  simp [gsPs]

theorem gaussSet_mem_N {Y : ZFSet.{0}} (hY : Y ∈ modelNOf S G) :
    GaussSet h Y ∈ modelNOf S G := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have := sep_mem_N hG (ndef_gaussMem hS hG hh hY) ![] (fun i ↦ i.elim0)
    (hh.ipsX_mem_N hN)
  convert this using 1
  ext z
  simp only [GaussSet, ZFSet.mem_sep, Matrix.cons_val_zero]
  refine and_congr_right fun hz ↦ ⟨fun h1 ↦ ⟨hz, ?_⟩, fun h1 ↦ ?_⟩
  · rcases h1 with h1 | ⟨y, hyY, hy⟩
    · exact Or.inl h1
    · exact Or.inr ⟨y, hN.mem_trans hyY hY, hyY, hy⟩
  · rcases h1.2 with h1 | ⟨y, -, hyY, hy⟩
    · exact Or.inl h1
    · exact Or.inr ⟨y, hyY, hy⟩

/-- `GaussSet h Y` has an HS name fixed by `fix E` when `Ḣ` and a name of `Y` are. -/
theorem exists_gaussSetName {Y Yd : ZFSet.{0}} (hY : Y ∈ modelNOf S G) (hYd : HSin S Yd)
    (hYdv : valOf S G Yd = Y) {Hd : ZFSet.{0}} (hHd : HSin S Hd)
    (hHdv : val (GzOf S G) (coll S ⟨Hd, hHd.1⟩).1 = h) (H : Subgroup (Equiv.Perm ℕ))
    (hHH : H ≤ cohenData.sym Hd) (hHY : H ≤ cohenData.sym Yd) :
    ∃ K, HSin S K ∧ valOf S G K = GaussSet h Y ∧ H ≤ cohenData.sym K := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hgq := chk_mem_hull S (hS.fmlParams_mem _ mem_fmlParams_gqPar)
  have hR : NDef (gsPs hS hG hh hY) 1 fun v ↦ ∀ u ∈ modelNOf S G, u ∈ v 0 ↔
      (u ∈ ipsX h ∧ (u = vzero h ∨ ∃ y ∈ modelNOf S G, y ∈ Y ∧ GqSmulZ h y u)) :=
    (((NDef.mem (gsPs hS hG hh hY) (k := 2) (.inr 0) (.inr 1)).iff
      ((ndef_gaussMem hS hG hh hY).subst ![.inr 0])).allN).of_iff fun v _ ↦ by simp
  have key : ∀ u, (u ∈ ipsX h ∧ (u = vzero h ∨ ∃ y ∈ modelNOf S G, y ∈ Y ∧ GqSmulZ h y u)) ↔
      u ∈ GaussSet h Y := by
    intro u
    rw [GaussSet, ZFSet.mem_sep]
    refine and_congr_right fun _ ↦ ⟨fun h2 ↦ ?_, fun h2 ↦ ?_⟩
    · rcases h2 with h2 | ⟨y, -, hyY, hy⟩
      · exact Or.inl h2
      · exact Or.inr ⟨y, hyY, hy⟩
    · rcases h2 with h2 | ⟨y, hyY, hy⟩
      · exact Or.inl h2
      · exact Or.inr ⟨y, hN.mem_trans hyY hY, hyY, hy⟩
  refine exists_name_of_ndef hG ![⟨Hd, hHd.1⟩, ⟨_, hgq⟩, ⟨Yd, hYd.1⟩]
    (fun i ↦ by
      fin_cases i
      exacts [hHd.2, ⟨cohenData.isName_check _, cohenData.hs_check _⟩, hYd.2])
    (gsPs hS hG hh hY)
    (fun i ↦ by
      fin_cases i
      · exact hHdv.symm
      · exact (val_coll_chk_fmlParam hS hG mem_fmlParams_gqPar).symm
      · change Y = _; rw [← hYdv, valOf_of_mem hYd.1]; rfl)
    hR (gaussSet_mem_N hS hG hh hY) (fun z hz ↦ ?_) H
    (fun i ↦ by
      fin_cases i
      exacts [hHH, le_sym_check _ _, hHY])
  simp only [Matrix.cons_val_zero, key]
  constructor
  · intro hall
    ext u
    constructor
    · intro hu; exact (hall u (hN.mem_trans hu hz)).1 hu
    · intro hu
      exact (hall u (hN.mem_trans (ZFSet.mem_sep.1 hu).1 (hh.ipsX_mem_N hN))).2 hu
  · rintro rfl u _
    exact Iff.rfl

end Names

/-! ### The image of `GaussSet` in the completion -/

section Image

variable {N h : ZFSet.{0}} (hh : IsIPS N h)

/-- The vectors of `Y ∩ X` in the completion. -/
noncomputable def vecSet (Y : ZFSet.{0}) : Set (HilbCompletion N h hh) := embed hh '' {y : Vec h | y.1 ∈ Y}

theorem embed_gq (p q : ℚ) (y : Vec h) :
    embed hh ⟨vsmul h (cpxRatCut p q) y.1, hh.vsmul_mem (hh.has_gaussRat.mem_CN p q) y.2⟩ =
      ((p : ℂ) + (q : ℂ) * Complex.I) • embed hh y := by
  rw [embed_vsmul hh (hh.has_gaussRat.mem_CN p q), decC_cpxRatCut]

theorem mem_vecSet_gaussSet {Y : ZFSet.{0}} (u : HilbCompletion N h hh) :
    u ∈ vecSet hh (GaussSet h Y) ↔
      u = 0 ∨ ∃ y : Vec h, y.1 ∈ Y ∧ ∃ p q : ℚ, u = ((p : ℂ) + (q : ℂ) * Complex.I) • embed hh y := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [Set.mem_setOf_eq, GaussSet, ZFSet.mem_sep] at hz
    rcases hz.2 with h1 | ⟨y, hyY, hyX, p, q, hzq⟩
    · left
      have : z = ⟨vzero h, hh.vzero_mem⟩ := Subtype.ext h1
      rw [this, embed_vzero]
    · right
      have : z = ⟨_, hh.vsmul_mem (hh.has_gaussRat.mem_CN p q) hyX⟩ := Subtype.ext hzq
      exact ⟨⟨y, hyX⟩, hyY, p, q, by rw [this]; exact embed_gq hh p q ⟨y, hyX⟩⟩
  · rintro (rfl | ⟨y, hyY, p, q, rfl⟩)
    · exact ⟨⟨vzero h, hh.vzero_mem⟩, by simp [GaussSet, hh.vzero_mem], embed_vzero hh⟩
    · refine ⟨⟨_, hh.vsmul_mem (hh.has_gaussRat.mem_CN p q) y.2⟩, ?_, embed_gq hh p q y⟩
      simp only [Set.mem_setOf_eq, GaussSet, ZFSet.mem_sep]
      exact ⟨hh.vsmul_mem (hh.has_gaussRat.mem_CN p q) y.2, Or.inr ⟨y.1, hyY, y.2, p, q, rfl⟩⟩

theorem gaussClosed_gaussSet (Y : ZFSet.{0}) : GaussClosed (vecSet hh (GaussSet h Y)) := by
  refine ⟨(mem_vecSet_gaussSet hh 0).2 (Or.inl rfl), fun u hu p₁ q₁ ↦ ?_⟩
  rw [mem_vecSet_gaussSet] at hu ⊢
  rcases hu with rfl | ⟨y, hyY, p, q, rfl⟩
  · left; simp
  · right
    refine ⟨y, hyY, p₁ * p - q₁ * q, p₁ * q + q₁ * p, ?_⟩
    rw [smul_smul]
    congr 1
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring

theorem span_gaussSet (Y : ZFSet.{0}) :
    span ℂ (vecSet hh (GaussSet h Y)) = span ℂ (vecSet hh Y) := by
  apply le_antisymm
  · refine span_le.2 fun u hu ↦ ?_
    rcases (mem_vecSet_gaussSet hh u).1 hu with rfl | ⟨y, hyY, p, q, rfl⟩
    · exact zero_mem _
    · exact smul_mem _ _ (subset_span ⟨y, hyY, rfl⟩)
  · refine span_le.2 ?_
    rintro _ ⟨y, hyY, rfl⟩
    refine subset_span ((mem_vecSet_gaussSet hh _).2 (Or.inr ⟨y, hyY, 1, 0, ?_⟩))
    simp

end Image

/-! ### The projection lemma -/

/-- **Projections onto closed spans of sets of `N` stay in `N`.** For `Y ∈ N` and `v ∈ X`, the
orthogonal projection of `j v` onto the closed span of `j '' (Y ∩ X)` is some `j w`, `w ∈ X`. -/
theorem exists_vec_starProj (hS : CohenHull4 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}} (hHd : HSin S Hd)
    (hHdv : val (GzOf S G) (coll S ⟨Hd, hHd.1⟩).1 = h) {E₀ : Finset ℕ}
    (hE₀ : fix E₀ ≤ cohenData.sym Hd) (hσ : IsSigmaHilbN (modelNOf S G) h)
    {Y : ZFSet.{0}} (hY : Y ∈ modelNOf S G) (v : Vec h) :
    haveI : (span ℂ (vecSet hh Y)).topologicalClosure.HasOrthogonalProjection := by
      have : CompleteSpace (span ℂ (vecSet hh Y)).topologicalClosure :=
        (Submodule.isClosed_topologicalClosure _).completeSpace_coe
      infer_instance
    ∃ w : Vec h, embed hh w =
      (span ℂ (vecSet hh Y)).topologicalClosure.starProjection (embed hh v) := by
  obtain ⟨Yd, hYd, hYdv, EY, hEY⟩ := exists_spaceName hY
  obtain ⟨vd, hvd, hvdv, Ev, hEv⟩ :=
    exists_spaceName (mem_modelNOf_of_mem_ipsX hh v.2)
  set E := E₀ ∪ EY ∪ Ev with hE
  have hE₀E : E₀ ⊆ E := fun x hx ↦ by simp [hE, hx]
  have hEYE : EY ⊆ E := fun x hx ↦ by simp [hE, hx]
  have hEvE : Ev ⊆ E := fun x hx ↦ by simp [hE, hx]
  obtain ⟨K, hK, hKv, hKfix⟩ := exists_gaussSetName hS hG hh hY hYd
    (by rw [valOf_of_mem hYd.1]; exact hYdv) hHd hHdv (fix E)
    ((fix_anti hE₀E).trans hE₀) ((fix_anti hEYE).trans hEY)
  let D := cohenDefData hS hG hh hHd hHdv hE₀ hσ
  have hsval : (cohenCore hS hG hh hHd hHdv hE₀).sval K = vecSet hh (GaussSet h Y) := by
    change svalS hh K = _
    rw [svalS_of_mem hh hK.1, svalOf, hKv]
    rfl
  have hv : embed hh v ∈ level (GrS S) (HSin S) (vvalS hh) E := by
    refine ⟨vd, hvd, fixed_of_fix_le_sym ((fix_anti hEvE).trans hEv), ?_⟩
    have hval : valOf S G vd = v.1 := by rw [valOf_of_mem hvd.1]; exact hvdv
    rw [vvalS_of_mem hh hvd.1]
    exact (vvalOf_eq_some_iff hh _ _ _).2 ⟨hval ▸ v.2, by congr 1; exact Subtype.ext hval⟩
  have hGC : GaussClosed ((cohenCore hS hG hh hHd hHdv hE₀).sval K) := by
    rw [hsval]; exact gaussClosed_gaussSet hh Y
  have hmem := D.starProj_mem_level hE₀E hK (fixed_of_fix_le_sym hKfix) hGC hv
  have hsp : span ℂ ((cohenCore hS hG hh hHd hHdv hE₀).sval K) = span ℂ (vecSet hh Y) := by
    rw [hsval, span_gaussSet]
  obtain ⟨-, -, -, -, w, -, hw⟩ := exists_vecName_of_mem_level hS hh hmem
  refine ⟨w, hw.trans ?_⟩
  congr 2
  rw [hsp]

end OnbCohen.Hilbert
