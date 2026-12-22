import OnbCohen.Hilbert.GSDecode

/-!
# Reading the Gram–Schmidt formula in Cohen's `N` (Stage 4, Push 29, part 5)

The compound predicates of `GSDefs.lean`, at `N = modelNOf S G` and `P = cohenGP S G h f E₀`:

* `inKZ_iff`: `InKZ` is membership in the closed span of the earlier vectors;
* `levZ_iff`: `LevZ e ↔ e = e_E` for some `E ⊇ E₀`;
* `uniqZ_iff`: `UniqZ e s r ↔ IsUniqueVal f^G e (s, r)`;
* `outAtZ_iff`: `OutAtZ` says `j z` is the normalised nonzero Gram–Schmidt residual of `j x`;
* **`gsOutZ_iff`**: `GsOutZ z ↔ j z ∈ ⋃_{E ⊇ E₀} gsOut (listSet f E) (listRel f E)`.
-/

open FirstOrder FirstOrder.Language ZFSet Submodule

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen CohenAct

/-! ### Normalised residuals, characterised (generic) -/

section Generic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem starProjection_congr {K₁ K₂ : Submodule ℂ H} [K₁.HasOrthogonalProjection]
    [K₂.HasOrthogonalProjection] (h : K₁ = K₂) (v : H) :
    K₁.starProjection v = K₂.starProjection v := by
  subst h; rfl

variable {M : Submodule ℂ H} [M.HasOrthogonalProjection]

omit [CompleteSpace H] in
/-- A unit `z ⊥ M` with `x = w + ⟨z, x⟩ z`, `w ∈ M`, `⟨z, x⟩ > 0` is the normalised residual. -/
theorem resid_of {x z w : H} (hz : ‖z‖ = 1) (hzM : z ∈ Mᗮ) (hre : 0 < (inner ℂ z x).re)
    (him : (inner ℂ z x).im = 0) (hw : w ∈ M) (hx : x = w + inner ℂ z x • z) :
    x - M.starProjection x ≠ 0 ∧
      z = ((‖x - M.starProjection x‖ : ℂ))⁻¹ • (x - M.starProjection x) := by
  set c := inner ℂ z x with hc
  have hcre : c = (c.re : ℂ) := Complex.ext (by simp) (by simp [him])
  have hp : M.starProjection x = w := by
    refine eq_starProjection_of_mem_of_inner_eq_zero hw fun u hu ↦ ?_
    have : x - w = c • z := by rw [hx]; abel_nf
    rw [this, inner_smul_left, (mem_orthogonal' M z).1 hzM u hu, mul_zero]
  have hρ : x - M.starProjection x = c • z := by
    rw [hp]; conv_lhs => rw [hx]
    abel
  have hz0 : z ≠ 0 := by rintro rfl; simp at hz
  have hc0 : c ≠ 0 := by rintro h0; rw [h0] at hre; simp at hre
  have hnorm : ((‖c • z‖ : ℝ) : ℂ) = c := by
    rw [norm_smul, hz, mul_one, hcre, Complex.norm_real, Real.norm_of_nonneg hre.le]
  rw [hρ]
  refine ⟨smul_ne_zero hc0 hz0, ?_⟩
  rw [hnorm, smul_smul, inv_mul_cancel₀ hc0, one_smul]

omit [CompleteSpace H] in
/-- The normalised nonzero residual is a unit `z ⊥ M` with `x = P x + ⟨z, x⟩ z`, `⟨z, x⟩ > 0`. -/
theorem resid_to {x z : H} (h0 : x - M.starProjection x ≠ 0)
    (hz : z = ((‖x - M.starProjection x‖ : ℂ))⁻¹ • (x - M.starProjection x)) :
    ‖z‖ = 1 ∧ z ∈ Mᗮ ∧ 0 < (inner ℂ z x).re ∧ (inner ℂ z x).im = 0 ∧
      x = M.starProjection x + inner ℂ z x • z := by
  set ρ := x - M.starProjection x with hρdef
  have hρM : ρ ∈ Mᗮ := sub_starProjection_mem_orthogonal x
  have hn : ‖ρ‖ ≠ 0 := norm_ne_zero_iff.2 h0
  have hzM : z ∈ Mᗮ := hz ▸ Mᗮ.smul_mem _ hρM
  have hzx : inner ℂ z x = (‖ρ‖ : ℂ) := by
    have hx : x = M.starProjection x + ρ := by rw [hρdef]; abel
    rw [hx, inner_add_right, (mem_orthogonal' M z).1 hzM _ (starProjection_apply_mem M _),
      zero_add, hz, inner_smul_left, inner_self_eq_norm_sq_to_K]
    simp only [map_inv₀, Complex.conj_ofReal]
    have hn' : (‖ρ‖ : ℂ) ≠ 0 := by exact_mod_cast hn
    field_simp
    norm_cast
  refine ⟨?_, hzM, ?_, ?_, ?_⟩
  · rw [hz, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hn]
  · rw [hzx, Complex.ofReal_re]; exact norm_pos_iff.2 h0
  · rw [hzx, Complex.ofReal_im]
  · rw [hzx, hz, smul_smul, mul_inv_cancel₀ (by exact_mod_cast hn), one_smul, hρdef]; abel

end Generic

/-! ### The earlier vectors as a set of `N` -/

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- The earlier vectors `{y ∈ X : y ∈ s, (y, x) ∈ r}`. -/
noncomputable def EarSet (P : GP) (s r x : ZFSet.{0}) : ZFSet.{0} :=
  (ipsX P.h).sep (EarZ P s r x)

theorem earSet_mem_N (hG : IsGenericM S G) {P : GP} (hP : GPIn (modelNOf S G) P)
    (hh : IsIPS (modelNOf S G) P.h) {s r x : ZFSet.{0}} (hs : s ∈ modelNOf S G)
    (hr : r ∈ modelNOf S G) (hx : x ∈ modelNOf S G) : EarSet P s r x ∈ modelNOf S G := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hw : ∀ i, (![s, r, x] : Fin 3 → ZFSet.{0}) i ∈ modelNOf S G := fun i ↦ by
    fin_cases i <;> assumption
  have := sep_mem_N hG ((ndef_ear hP hN hh).subst (k := 4) ![.inr 1, .inr 2, .inr 3, .inr 0])
    ![s, r, x] hw (hh.ipsX_mem_N hN)
  simpa [EarSet, slotVal_inr] using this

section Cohen

variable (hS : CohenHull4 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
  (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}} (hHd : HSin S Hd)
  (hHdv : val (GzOf S G) (coll S ⟨Hd, hHd.1⟩).1 = h) {E₀ : Finset ℕ}
  (hE₀ : fix E₀ ≤ cohenData.sym Hd) (hσ : IsSigmaHilbN (modelNOf S G) h)
  {f : ZFSet.{0}} (hf : HSin S f)

/-- "Orthogonal to every earlier vector", read. -/
theorem forall_earZ_orthH_iff {s r x : ZFSet.{0}} (u : Vec h) :
    (∀ y ∈ modelNOf S G, EarZ (cohenGP S G h f E₀) s r x y → OrthH (cohenGP S G h f E₀) y u.1) ↔
      ∀ t ∈ vecSet hh (EarSet (cohenGP S G h f E₀) s r x), inner ℂ t (embed hh u) = 0 := by
  constructor
  · rintro H _ ⟨y, hy, rfl⟩
    exact (orthH_iff (P := cohenGP S G h f E₀) hh y u).1
      (H y.1 (mem_modelNOf_of_mem_ipsX hh y.2) (ZFSet.mem_sep.1 hy).2)
  · intro H y _ hy
    exact (orthH_iff (P := cohenGP S G h f E₀) hh ⟨y, hy.1⟩ u).2
      (H _ ⟨⟨y, hy.1⟩, ZFSet.mem_sep.2 ⟨hy.1, hy⟩, rfl⟩)

include hS hG hHd hHdv hE₀ hσ hf in
/-- **`InKZ` is membership in the closed span of the earlier vectors.** -/
theorem inKZ_iff {s r : ZFSet.{0}} (hs : s ∈ modelNOf S G) (hr : r ∈ modelNOf S G)
    (x w : Vec h) :
    haveI : ((span ℂ (vecSet hh (EarSet (cohenGP S G h f E₀) s r x.1))).topologicalClosure
        ).HasOrthogonalProjection := by
      have : CompleteSpace
          ((span ℂ (vecSet hh (EarSet (cohenGP S G h f E₀) s r x.1))).topologicalClosure) :=
        (Submodule.isClosed_topologicalClosure _).completeSpace_coe
      infer_instance
    InKZ (modelNOf S G) (cohenGP S G h f E₀) s r x.1 w.1 ↔
      embed hh w ∈
        (span ℂ (vecSet hh (EarSet (cohenGP S G h f E₀) s r x.1))).topologicalClosure := by
  have hP := gpIn_cohenGP hS hG hh hf E₀
  have hY := earSet_mem_N hG hP hh hs hr (mem_modelNOf_of_mem_ipsX hh x.2)
  have key := mem_closure_span_iff (V := Set.range (embed hh))
    (T := vecSet hh (EarSet (cohenGP S G h f E₀) s r x.1))
    (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact ⟨_, embed_vsub hh a b⟩)
    (by
      rintro _ ⟨v, rfl⟩
      obtain ⟨w', hw'⟩ := exists_vec_starProj hS hG hh hHd hHdv hE₀ hσ hY v
      exact ⟨w', hw'⟩) (w := embed hh w) ⟨w, rfl⟩
  rw [← key, InKZ]
  constructor
  · rintro ⟨-, H⟩ _ ⟨u, rfl⟩ hu
    exact (orthH_iff (P := cohenGP S G h f E₀) hh u w).1
      (H u.1 (mem_modelNOf_of_mem_ipsX hh u.2) u.2 ((forall_earZ_orthH_iff hh u).2 hu))
  · intro H
    refine ⟨w.2, fun u _ hu hor ↦ ?_⟩
    exact (orthH_iff (P := cohenGP S G h f E₀) hh ⟨u, hu⟩ w).2 (H _ ⟨⟨u, hu⟩, rfl⟩
      ((forall_earZ_orthH_iff hh ⟨u, hu⟩).1 hor))

include hS hG in
/-- **The levels**: `LevZ e ↔ e = e_E` with `E ⊇ E₀`. -/
theorem levZ_iff {e : ZFSet.{0}} (he : e ∈ modelNOf S G) :
    LevZ (modelNOf S G) (cohenGP S G h f E₀) e ↔ ∃ E : Finset ℕ, E₀ ⊆ E ∧ e = eOf S G E := by
  classical
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have haN : ∀ n, aV S G n ∈ modelNOf S G := fun n ↦ val_aName_mem_modelNOf hS.toCohenHull n
  constructor
  · rintro ⟨hA, he₀, k, -, hkω, t, -, H⟩
    obtain ⟨K, rfl⟩ := mem_omega_iff.1 hkω
    have hAe : ∀ a ∈ e, ∃ n, a = aV S G n := fun a ha ↦
      (mem_val_bigA hG a).1 (hA a (hN.mem_trans ha he) ha)
    have hidx : ∀ n, aV S G n ∈ e → ∃ i : Fin K, ZFSet.pair (natZ i) (aV S G n) ∈ t ∧
        ∀ b ∈ modelNOf S G, ZFSet.pair (natZ i) b ∈ t → b = aV S G n := by
      intro n hn
      obtain ⟨i, -, hik, hit, hu⟩ := H _ (haN n) hn
      obtain ⟨j, hj, rfl⟩ := mem_natZ_iff.1 hik
      exact ⟨⟨j, hj⟩, hit, hu⟩
    choose g hg using hidx
    have hfin : {n | aV S G n ∈ e}.Finite := by
      have : Finite {n | aV S G n ∈ e} := by
        refine Finite.of_injective (fun n : {n | aV S G n ∈ e} ↦ g n.1 n.2) fun n₁ n₂ h12 ↦ ?_
        have := (hg n₂.1 n₂.2).2 (aV S G n₁.1) (haN _) (by
          simp only at h12; rw [← h12]; exact (hg n₁.1 n₁.2).1)
        exact Subtype.ext (aV_injective hS.toCohenHull hG this)
      exact Set.toFinite _
    refine ⟨hfin.toFinset, fun n hn ↦ ?_, ?_⟩
    · rw [Set.Finite.mem_toFinset]
      exact he₀ _ (haN n) (mem_eOf.2 ⟨n, hn, rfl⟩)
    · ext a
      rw [mem_eOf]
      constructor
      · intro ha
        obtain ⟨n, rfl⟩ := hAe a ha
        exact ⟨n, hfin.mem_toFinset.2 ha, rfl⟩
      · rintro ⟨n, hn, rfl⟩
        exact hfin.mem_toFinset.1 hn
  · rintro ⟨E, hE, rfl⟩
    refine ⟨fun a _ ha ↦ ?_, fun a _ ha ↦ ?_, ?_⟩
    · obtain ⟨n, -, rfl⟩ := mem_eOf.1 ha
      exact (mem_val_bigA hG _).2 ⟨n, rfl⟩
    · obtain ⟨n, hn, rfl⟩ := mem_eOf.1 ha
      exact mem_eOf.2 ⟨n, hE hn, rfl⟩
    · let ι : Fin E.card → ℕ := fun i ↦ (E.equivFin.symm i).1
      refine ⟨natZ E.card, natZ_mem_N hG hS.toCohenHull _, mem_omega_iff.2 ⟨_, rfl⟩,
        injV S G _ ι, injV_mem_N hG hS.toCohenHull _ ι, fun a _ ha ↦ ?_⟩
      obtain ⟨n, hn, rfl⟩ := mem_eOf.1 ha
      set i := E.equivFin ⟨n, hn⟩ with hi
      have hιi : ι i = n := by simp [ι, i]
      refine ⟨natZ i, natZ_mem_N hG hS.toCohenHull _, mem_natZ_iff.2 ⟨i, i.2, rfl⟩,
        pair_mem_injV.2 ⟨i, rfl, by rw [hιi]⟩, fun b _ hb ↦ ?_⟩
      obtain ⟨i', hi', rfl⟩ := pair_mem_injV.1 hb
      have : i' = i := Fin.ext (natZ_injective hi'.symm)
      rw [this, hιi]

include hG hf in
/-- **The value test**: `UniqZ e s r ↔ IsUniqueVal f^G e (s, r)`. -/
theorem uniqZ_iff {e s r : ZFSet.{0}} (hs : s ∈ modelNOf S G) (hr : r ∈ modelNOf S G) :
    UniqZ (modelNOf S G) (cohenGP S G h f E₀) e s r ↔
      IsUniqueVal (valOf S G f) e (ZFSet.pair s r) := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hF : valOf S G f ∈ modelNOf S G := valOf_mem_N_of_hsin hf
  constructor
  · rintro ⟨p, -, rfl, h1, h2⟩
    exact ⟨h1, fun q hq ↦ h2 q (pair_mem_N hN hF hq).2 hq⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, pair_mem_N' hG hs hr, rfl, h1, fun q _ hq ↦ h2 q hq⟩

include hS hG hHd hHdv hE₀ hσ hf in
/-- **`OutAtZ` is the normalised nonzero Gram–Schmidt residual**, for any `(X, R)` whose earlier
vectors before `j x` are those of `(s, r)`. -/
theorem outAtZ_iff {s r : ZFSet.{0}} (hs : s ∈ modelNOf S G) (hr : r ∈ modelNOf S G)
    (X : Set (HilbCompletion (modelNOf S G) h hh))
    (R : HilbCompletion (modelNOf S G) h hh → HilbCompletion (modelNOf S G) h hh → Prop)
    (x z : Vec h)
    (hear : earlier X R (embed hh x) = vecSet hh (EarSet (cohenGP S G h f E₀) s r x.1)) :
    OutAtZ (modelNOf S G) (cohenGP S G h f E₀) s r x.1 z.1 ↔
      x.1 ∈ s ∧ gsRes X R (embed hh x) ≠ 0 ∧
        embed hh z = ((‖gsRes X R (embed hh x)‖ : ℂ))⁻¹ • gsRes X R (embed hh x) := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hP := gpIn_cohenGP hS hG hh hf E₀
  have hY := earSet_mem_N hG hP hh hs hr (mem_modelNOf_of_mem_ipsX hh x.2)
  set T := vecSet hh (EarSet (cohenGP S G h f E₀) s r x.1) with hT
  set M := gsSpan X R (embed hh x) with hM
  have hMT : M = (span ℂ T).topologicalClosure := by rw [hM, gsSpan, hear]
  have hproj : ∃ w : Vec h, embed hh w = M.starProjection (embed hh x) := by
    obtain ⟨w, hw⟩ := exists_vec_starProj hS hG hh hHd hHdv hE₀ hσ hY x
    exact ⟨w, hw.trans (starProjection_congr hMT.symm _)⟩
  have hU := unitZ_iff (P := cohenGP S G h f E₀) hN hh (isHF_mem_N hG (isHF_natZ _)) hP.gq z
  have hO : (∀ y ∈ modelNOf S G, EarZ (cohenGP S G h f E₀) s r x.1 y →
      OrthH (cohenGP S G h f E₀) y z.1) ↔ embed hh z ∈ Mᗮ := by
    rw [forall_earZ_orthH_iff hh z]
    constructor
    · intro H
      refine (mem_orthogonal M _).2 fun u hu ↦ ?_
      rw [hMT] at hu
      exact inner_eq_zero_of_mem_closure_span H hu
    · intro H t ht
      exact (mem_orthogonal M _).1 H t (hMT ▸ le_topologicalClosure _ (subset_span ht))
  have hR := realPosZ_iff (P := cohenGP S G h f E₀) hN hh z x
  have hW : (∃ w ∈ modelNOf S G, InKZ (modelNOf S G) (cohenGP S G h f E₀) s r x.1 w ∧
      ∃ y ∈ modelNOf S G, ScaleZ (cohenGP S G h f E₀) z.1 x.1 y ∧
        VaddZ (cohenGP S G h f E₀) w y x.1) ↔
      ∃ w : Vec h, embed hh w ∈ M ∧
        embed hh x = embed hh w + inner ℂ (embed hh z) (embed hh x) • embed hh z := by
    constructor
    · rintro ⟨w, -, hK, y, -, hSc, hVa⟩
      have hwX : w ∈ ipsX h := hK.1
      have hyX : y ∈ ipsX h := hVa.2.1
      refine ⟨⟨w, hwX⟩, ?_, ?_⟩
      · rw [hMT]; exact (inKZ_iff hS hG hh hHd hHdv hE₀ hσ hf hs hr x ⟨w, hwX⟩).1 hK
      · have e1 := (vaddZ_iff (P := cohenGP S G h f E₀) hh ⟨w, hwX⟩ ⟨y, hyX⟩ x).1 hVa
        have e2 := (scaleZ_iff (P := cohenGP S G h f E₀) hh z x ⟨y, hyX⟩).1 hSc
        exact e1.trans (congrArg _ e2)
    · rintro ⟨w, hwM, hx⟩
      let y : Vec h := ⟨vsmul h (vip h z.1 x.1) z.1, hh.vsmul_mem (hh.vip_mem z.2 x.2) z.2⟩
      have hy : ScaleZ (cohenGP S G h f E₀) z.1 x.1 y.1 := ⟨z.2, x.2, rfl⟩
      refine ⟨w.1, mem_modelNOf_of_mem_ipsX hh w.2,
        (inKZ_iff hS hG hh hHd hHdv hE₀ hσ hf hs hr x w).2 (hMT ▸ hwM), y.1,
        mem_modelNOf_of_mem_ipsX hh y.2, hy,
        (vaddZ_iff (P := cohenGP S G h f E₀) hh w y x).2 ?_⟩
      rw [(scaleZ_iff (P := cohenGP S G h f E₀) hh z x y).1 hy]; exact hx
  rw [OutAtZ, hU, hO, hR, hW]
  change _ ↔ x.1 ∈ s ∧ embed hh x - M.starProjection (embed hh x) ≠ 0 ∧
    embed hh z = ((‖embed hh x - M.starProjection (embed hh x)‖ : ℂ))⁻¹ •
      (embed hh x - M.starProjection (embed hh x))
  constructor
  · rintro ⟨hxs, -, h1, h2, ⟨h3, h4⟩, w, hwM, hx⟩
    exact ⟨hxs, resid_of h1 h2 h3 h4 hwM hx⟩
  · rintro ⟨hxs, h0, hz⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := resid_to h0 hz
    obtain ⟨w, hw⟩ := hproj
    exact ⟨hxs, x.2, h1, h2, ⟨h3, h4⟩, w, hw ▸ starProjection_apply_mem M _, hw ▸ h5⟩

/-- The earlier vectors of the D2 reading at a level with value `(s, r)`. -/
theorem earlier_listSet {s r : ZFSet.{0}} {E : Finset ℕ}
    (hu : IsUniqueVal (valOf S G f) (eOf S G E) (ZFSet.pair s r)) (x : Vec h) :
    earlier (listSet hh f E) (listRel hh f E) (embed hh x) =
      vecSet hh (EarSet (cohenGP S G h f E₀) s r x.1) := by
  ext u
  simp only [earlier, Set.mem_ofPred_eq]
  rw [listSet_eq hh hu]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hR⟩
    exact ⟨y, ZFSet.mem_sep.2 ⟨y.2, y.2, hy, (listRel_iff hh hu y x).1 hR⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨-, -, hys, hyr⟩ := ZFSet.mem_sep.1 hy
    exact ⟨⟨y, hys, rfl⟩, (listRel_iff hh hu y x).2 hyr⟩

include hS hG hHd hHdv hE₀ hσ hf in
/-- **The formula `GsOutZ` defines the Gram–Schmidt output** of the family `f`:
`z ∈ B ↔ j z ∈ ⋃_{E ⊇ E₀} gsOut (listSet f E) (listRel f E)`. -/
theorem gsOutZ_iff (z : Vec h) :
    GsOutZ (modelNOf S G) (cohenGP S G h f E₀) z.1 ↔
      embed hh z ∈ ⋃ E, ⋃ (_ : E₀ ⊆ E), gsOut (listSet hh f E) (listRel hh f E) := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hF : valOf S G f ∈ modelNOf S G := valOf_mem_N_of_hsin hf
  constructor
  · rintro ⟨-, e, he, hL, s, hs, r, hr, hU, x, -, hO⟩
    obtain ⟨E, hE, rfl⟩ := (levZ_iff hS hG he).1 hL
    have hu := (uniqZ_iff hG hf hs hr).1 hU
    let xv : Vec h := ⟨x, hO.2.1⟩
    obtain ⟨hxs, h0, hz⟩ := (outAtZ_iff hS hG hh hHd hHdv hE₀ hσ hf hs hr _ _ xv z
      (earlier_listSet hh hu xv)).1 hO
    refine Set.mem_iUnion₂.2 ⟨E, hE, embed hh xv, ?_, h0, hz⟩
    rw [listSet_eq hh hu]
    exact ⟨xv, hxs, rfl⟩
  · intro hmem
    obtain ⟨E, hE, _, ⟨xv, s, r, hu, hxs, rfl⟩, h0, hz⟩ := Set.mem_iUnion₂.1 hmem
    have hsr := mem_of_pair_mem_N hN (pair_mem_N hN hF hu.1).2
    refine ⟨z.2, eOf S G E, eOf_mem_N hG hS.toCohenHull E, (levZ_iff hS hG
      (eOf_mem_N hG hS.toCohenHull E)).2 ⟨E, hE, rfl⟩, s, hsr.1, r, hsr.2,
      (uniqZ_iff hG hf hsr.1 hsr.2).2 hu, xv.1, mem_modelNOf_of_mem_ipsX hh xv.2, ?_⟩
    exact (outAtZ_iff hS hG hh hHd hHdv hE₀ hσ hf hsr.1 hsr.2 _ _ xv z
      (earlier_listSet hh hu xv)).2 ⟨hxs, h0, hz⟩

end Cohen

end OnbCohen.Hilbert
