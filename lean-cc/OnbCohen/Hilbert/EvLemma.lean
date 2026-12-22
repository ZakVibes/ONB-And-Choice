import OnbCohen.Hilbert.EvName
import OnbCohen.Hilbert.LexOrder
import OnbCohen.Hilbert.DefInstance

/-!
# Lemma ev(b) and Lemma ev(c) with `lexEnum` (Stage 4, Push 28a, part 3)

Values of `evDot` in `N` and the uniform level characterization for `cohenCore`
(`onb-cohen.tex` §"Supports and levels", Lemma ev(b–c); `stage4-design.md` §4 and §7 A1/A10/A11):

* **Lemma ev(b)**: `Ev := valOf S G (evDot ρ) ∈ modelNOf S G` is a single-valued function
  (`ev_isPair`, `ev_functional`) satisfying `Ev(tup_ι, val chk τ) = val (ι · τ)` (`ev_apply_pair`,
  `ev_funApp`), using Push 19's distinctness of `aₙ` (`injV_injective`) and injectivity of `coll`
  (respecting audit O14 Trap 2: `val chk τ = (coll S τ).1`).
* **Lemma ev(c)**: for the cutoff `ρ₀ = oneName {Ẋ}` (`Ẋ` an HS hull name of `ipsX h`, e.g. from
  `exists_ipsXName`), any finite `E : Finset ℕ`, and any bijection `ι : Fin k ≃ E`:
  `(cohenCore …).S E = {x | ∃ τ ∈ T_k, vvalS (ι · τ) = some x}` (`level_eq_range_tmplAct`,
  `level_eq_range_tmplAct_hull`), together with the `N`-level `Ev` equivalence
  (`mem_level_iff_exists_ev`) and specializations to the lexicographic enumeration `lexEnum E`
  (`level_eq_range_tmplAct_lexEnum`, `mem_level_iff_exists_ev_lexEnum`).
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen CohenAct

/-! ### Lemma ev(b): `Ev := val evDot` is a function in `N` -/

section EvVal

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- If two tuple values `injV k₁ ι₁` and `injV k₂ ι₂` are equal, they have the same length. -/
theorem injV_eq_length {k₁ k₂ : ℕ} {ι₁ : Fin k₁ → ℕ} {ι₂ : Fin k₂ → ℕ}
    (heq : injV S G k₁ ι₁ = injV S G k₂ ι₂) : k₁ = k₂ := by
  have hle : ∀ {a b : ℕ} {f : Fin a → ℕ} {g : Fin b → ℕ},
      injV S G a f = injV S G b g → a ≤ b := by
    intro a b f g h
    by_contra hlt
    have hba : b < a := Nat.lt_of_not_le hlt
    have hmem : ZFSet.pair (natZ b) (aV S G (f ⟨b, hba⟩)) ∈ injV S G b g := by
      rw [← h]
      exact pair_mem_injV.2 ⟨⟨b, hba⟩, rfl, rfl⟩
    obtain ⟨j, hj, -⟩ := pair_mem_injV.1 hmem
    have : b = j.1 := natZ_injective hj
    omega
  exact le_antisymm (hle heq) (hle heq.symm)

/-- **Distinctness of tuple values** (from Push 19's `val_aName_injective`): `injV k ι` uniquely
determines `ι`. -/
theorem injV_injective (hS : CohenHull S) (hG : IsGenericM S G) {k : ℕ}
    {ι₁ ι₂ : Fin k → ℕ} (heq : injV S G k ι₁ = injV S G k ι₂) : ι₁ = ι₂ := by
  funext i
  have hmem : ZFSet.pair (natZ i.1) (aV S G (ι₁ i)) ∈ injV S G k ι₂ := by
    rw [← heq]
    exact pair_mem_injV.2 ⟨i, rfl, rfl⟩
  obtain ⟨j, hj, ha⟩ := pair_mem_injV.1 hmem
  have hij : i = j := Fin.ext (natZ_injective hj)
  rw [← hij] at ha
  exact val_aName_injective hS hG ha

/-- Exact characterization of the collapsed value of `evPairName`:
`valOf (evPairName ι τ) = ((injV k ι, coll τ), valOf (ι · τ))`. -/
theorem valOf_evPairName (hS : CohenHull3 S) (hG : IsGenericM S G) {k : ℕ}
    (ι : InjIdx k) {ρ : ZFSet.{0}} (τ : S) (hτ : τ.1 ∈ tmplSet k ρ) :
    evPairName ι.1 ι.2 τ.1 ∈ S ∧
      valOf S G (evPairName ι.1 ι.2 τ.1) =
        ZFSet.pair (ZFSet.pair (injV S G k ι.1) (coll S τ).1)
          (valOf S G (tmplAct ι.1 ι.2 τ.1)) := by
  have h1S : tupName ι.1 ∈ S := hS.injName_mem k ι.1
  have h2S : cohenData.chk τ.1 ∈ S := chk_mem_hull S τ.2
  have h3S : tmplAct ι.1 ι.2 τ.1 ∈ S := (tmplAct_mem_hull_iff hS ι.2 hτ).2 τ.2
  have h12S : pairName cohenData (tupName ι.1) (cohenData.chk τ.1) ∈ S :=
    pairName_mem_hull S h1S h2S
  have hpS : evPairName ι.1 ι.2 τ.1 ∈ S := pairName_mem_hull S h12S h3S
  refine ⟨hpS, ?_⟩
  rw [valOf_of_mem hpS]
  change val (GzOf S G) (coll S ⟨pairName cohenData
      (pairName cohenData (tupName ι.1) (cohenData.chk τ.1)) (tmplAct ι.1 ι.2 τ.1),
      pairName_mem_hull S h12S h3S⟩).1 = _
  rw [val_coll_pairName hG ⟨_, h12S⟩ ⟨_, h3S⟩,
    val_coll_pairName hG ⟨_, h1S⟩ ⟨_, h2S⟩,
    val_coll_chkOf hG τ, valOf_of_mem h3S]
  have hfx := fx_injName hS.toCohenHull2 k ι.1
  have hcoll_inj : (coll S ⟨tupName ι.1, h1S⟩).1 = injName k ι.1 := hfx.2
  rw [hcoll_inj, val_injName hG]

/-- **Elements of `Ev := valOf S G (evDot ρ)`** (respecting collapse, Trap 2):
every element is `((injV k ι, coll τ), valOf (ι · τ))` for `k : ℕ`, `ι : InjIdx k`,
`τ : S` with `τ.1 ∈ tmplSet k ρ`. -/
theorem mem_valOf_evDot (hS : CohenHull3 S) (hG : IsGenericM S G) {ρ : ZFSet.{0}} (hρ : ρ ∈ S)
    {z : ZFSet.{0}} :
    z ∈ valOf S G (evDot ρ) ↔
      ∃ (k : ℕ) (ι : InjIdx k) (τ : S), τ.1 ∈ tmplSet k ρ ∧
        z = ZFSet.pair (ZFSet.pair (injV S G k ι.1) (coll S τ).1)
          (valOf S G (tmplAct ι.1 ι.2 τ.1)) := by
  have hevS : evDot ρ ∈ S := evDot_mem_hull S hS.omega_mem hρ
  rw [valOf_of_mem hevS, mem_val_coll S (isName_evDot ρ)]
  constructor
  · rintro ⟨a, p, hap, -, rfl⟩
    obtain ⟨b, hb, hab⟩ := mem_oneName.1 (show ZFSet.pair a.1 p.1 ∈ cohenData.oneName (evSet ρ)
      from hap)
    obtain ⟨hab', -⟩ := ZFSet.pair_inj.1 hab
    obtain ⟨k, ι, τ, hτ, hbeq⟩ := mem_evSet.1 hb
    have haeq : a.1 = evPairName ι.1 ι.2 τ := hab'.trans hbeq
    have hpairS : pairName cohenData (pairName cohenData (tupName ι.1) (cohenData.chk τ))
        (tmplAct ι.1 ι.2 τ) ∈ S := by
      change evPairName ι.1 ι.2 τ ∈ S
      rw [← haeq]
      exact a.2
    obtain ⟨h12S, -⟩ := mem_of_pairName_mem_hull S hpairS
    obtain ⟨-, hchkS⟩ := mem_of_pairName_mem_hull S h12S
    have hτS : τ ∈ S := mem_of_chk_mem_hull S hchkS
    have hval := (valOf_evPairName hS hG ι ⟨τ, hτS⟩ hτ).2
    refine ⟨k, ι, ⟨τ, hτS⟩, hτ, ?_⟩
    rw [← hval, valOf_of_mem (valOf_evPairName hS hG ι ⟨τ, hτS⟩ hτ).1]
    exact congrArg (fun x : S ↦ val (GzOf S G) (coll S x).1) (Subtype.ext haeq)
  · rintro ⟨k, ι, τ, hτ, rfl⟩
    obtain ⟨hpS, hval⟩ := valOf_evPairName hS hG ι τ hτ
    refine ⟨⟨evPairName ι.1 ι.2 τ.1, hpS⟩, ⟨cohenData.one, one_mem_hull S⟩,
      pair_mem_oneName (mem_evSet.2 ⟨k, ι, τ.1, hτ, rfl⟩), Gp_one hG, ?_⟩
    rw [← valOf_of_mem hpS, hval]

/-- Every element of `Ev := valOf S G (evDot ρ)` is a Kuratowski pair. -/
theorem ev_isPair (hS : CohenHull3 S) (hG : IsGenericM S G) {ρ : ZFSet.{0}} (hρ : ρ ∈ S)
    {z : ZFSet.{0}} (hz : z ∈ valOf S G (evDot ρ)) : ∃ u y, z = ZFSet.pair u y := by
  obtain ⟨k, ι, τ, -, rfl⟩ := (mem_valOf_evDot hS hG hρ).1 hz
  exact ⟨_, _, rfl⟩

/-- **Lemma ev(b), functionality**: `Ev := valOf S G (evDot ρ)` is single-valued (a function in
`N`), because `injV` uniquely determines `(k, ι)` (from distinctness of `aₙ`) and `coll` is
injective on `S`. -/
theorem ev_functional (hS : CohenHull3 S) (hG : IsGenericM S G) {ρ : ZFSet.{0}} (hρ : ρ ∈ S)
    {u y₁ y₂ : ZFSet.{0}} (h₁ : ZFSet.pair u y₁ ∈ valOf S G (evDot ρ))
    (h₂ : ZFSet.pair u y₂ ∈ valOf S G (evDot ρ)) : y₁ = y₂ := by
  obtain ⟨k₁, ι₁, τ₁, -, he₁⟩ := (mem_valOf_evDot hS hG hρ).1 h₁
  obtain ⟨k₂, ι₂, τ₂, -, he₂⟩ := (mem_valOf_evDot hS hG hρ).1 h₂
  obtain ⟨hu₁, rfl⟩ := ZFSet.pair_inj.1 he₁
  obtain ⟨hu₂, rfl⟩ := ZFSet.pair_inj.1 he₂
  obtain ⟨hinj, hcoll⟩ := ZFSet.pair_inj.1 (hu₁.symm.trans hu₂)
  have hτeq : τ₁ = τ₂ := Hull.collapse_injective S hcoll
  have hk : k₁ = k₂ := injV_eq_length hinj
  subst hk
  have hιeq : ι₁ = ι₂ := Subtype.ext (injV_injective hS.toCohenHull hG hinj)
  subst hιeq
  subst hτeq
  rfl

/-- **Lemma ev(b), evaluation equation (choice-free pair form)**: for `τ : S` with
`τ.1 ∈ tmplSet k ρ`, `((injV k ι, coll τ), y) ∈ Ev ↔ y = valOf (ι · τ)`. -/
theorem ev_apply_pair (hS : CohenHull3 S) (hG : IsGenericM S G) {ρ : ZFSet.{0}} (hρ : ρ ∈ S)
    {k : ℕ} (ι : InjIdx k) (τ : S) (hτ : τ.1 ∈ tmplSet k ρ) {y : ZFSet.{0}} :
    ZFSet.pair (ZFSet.pair (injV S G k ι.1) (coll S τ).1) y ∈ valOf S G (evDot ρ) ↔
      y = valOf S G (tmplAct ι.1 ι.2 τ.1) := by
  constructor
  · intro h
    exact ev_functional hS hG hρ h
      ((mem_valOf_evDot hS hG hρ).2 ⟨k, ι, τ, hτ, rfl⟩)
  · rintro rfl
    exact (mem_valOf_evDot hS hG hρ).2 ⟨k, ι, τ, hτ, rfl⟩

/-- **Lemma ev(b), `funApp` form**: `Ev(tup_ι, val (chk τ)) = val (ι · τ)`. -/
theorem ev_funApp (hS : CohenHull3 S) (hG : IsGenericM S G) {ρ : ZFSet.{0}} (hρ : ρ ∈ S)
    {k : ℕ} (ι : InjIdx k) (τ : S) (hτ : τ.1 ∈ tmplSet k ρ) :
    funApp (valOf S G (evDot ρ)) (ZFSet.pair (injV S G k ι.1) (coll S τ).1) =
      valOf S G (tmplAct ι.1 ι.2 τ.1) := by
  classical
  have hmem : ZFSet.pair (ZFSet.pair (injV S G k ι.1) (coll S τ).1)
      (valOf S G (tmplAct ι.1 ι.2 τ.1)) ∈ valOf S G (evDot ρ) :=
    (ev_apply_pair hS hG hρ ι τ hτ).2 rfl
  have hex : ∃ y, ZFSet.pair (ZFSet.pair (injV S G k ι.1) (coll S τ).1) y ∈
      valOf S G (evDot ρ) := ⟨_, hmem⟩
  rw [funApp, dite_eq_left_of_eq_true (eq_true hex)]
  exact ev_functional hS hG hρ hex.choose_spec hmem

/-- `Ev := valOf S G (evDot ρ) ∈ modelNOf S G`. -/
theorem valOf_evDot_mem_modelNOf (hS : CohenHull3 S) {ρ : ZFSet.{0}} (hρ : ρ ∈ S) :
    valOf S G (evDot ρ) ∈ modelNOf S G := by
  have hevS := evDot_mem_hull S hS.omega_mem hρ
  rw [valOf_of_mem hevS]
  exact val_coll_mem_modelNOf (isName_evDot ρ) (hs_evDot ρ)

end EvVal

/-! ### Lemma ev(c) and specialization to `lexEnum` -/

section LemmaEvC

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- **Lemma ev(c)**: for the cutoff `ρ₀ = oneName {Ẋ}` (where `Ẋ` is an HS hull name of
`ipsX h`, e.g. from `exists_ipsXName`), any finite `E : Finset ℕ`, and any bijection
`ι : Fin k ≃ E`:
`(cohenCore …).S E = {x | ∃ τ ∈ T_k, vvalS (ι · τ) = some x}`. -/
theorem level_eq_range_tmplAct (hS : CohenHull4 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}} (hHd : HSin S Hd)
    (hHdv : val (GzOf S G) (coll S ⟨Hd, hHd.1⟩).1 = h) {E₀ : Finset ℕ}
    (hE₀ : fix E₀ ≤ cohenData.sym Hd) {Xd : ZFSet.{0}} (hXd : HSin S Xd)
    (hXdv : val (GzOf S G) (coll S ⟨Xd, hXd.1⟩).1 = ipsX h)
    {E : Finset ℕ} {k : ℕ} (ι : Fin k ≃ E) :
    (cohenCore hS hG hh hHd hHdv hE₀).S E =
      {x | ∃ τ ∈ tmplSet k (cohenData.oneName {Xd}),
        vvalS hh (tmplAct (fun i ↦ (ι i).1) (Subtype.val_injective.comp ι.injective) τ) =
          some x} := by
  let ι' : Fin k → ℕ := fun i ↦ (ι i).1
  have hι' : Function.Injective ι' := Subtype.val_injective.comp ι.injective
  let ρ₀ : ZFSet.{0} := cohenData.oneName {Xd}
  have hXd_lt : nrk Xd < nrk ρ₀ :=
    nrk_lt_of_pair_mem (pair_mem_oneName (ZFSet.mem_singleton.2 rfl))
  have himg : Finset.univ.image ι' = E := by
    ext n
    simp only [Finset.mem_image, Finset.mem_univ, true_and, ι']
    constructor
    · rintro ⟨i, rfl⟩; exact (ι i).2
    · intro hn; exact ⟨ι.symm ⟨n, hn⟩, congrArg Subtype.val (ι.apply_symm_apply ⟨n, hn⟩)⟩
  obtain ⟨π, -, hπ⟩ := exists_perm_extend_mem_GrS hS.toCohenHull3 hι'
  ext x
  simp only [SymmetricCore.S, cohenCore, level, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨σ, hσ, hσfix, hσv⟩
    rw [vvalS_of_mem hh hσ.1] at hσv
    obtain ⟨hσX, rfl⟩ := (vvalOf_eq_some_iff hh _ _ _).1 hσv
    have hσ_in_Xd : val (GzOf S G) (coll S ⟨σ, hσ.1⟩).1 ∈
        val (GzOf S G) (coll S ⟨Xd, hXd.1⟩).1 := by
      rw [hXdv, ← valOf_of_mem hσ.1]; exact hσX
    have hσ'S : cohenData.compress σ Xd ∈ S := compress_mem_hull S ⟨σ, hσ.1⟩ ⟨Xd, hXd.1⟩
    obtain ⟨hσ'1, hσ'2, hσ'sub, hsym, hσ'val⟩ :=
      compress_spec hG ⟨σ, hσ.1⟩ ⟨Xd, hXd.1⟩ hσ.2.1 hσ.2.2 hXd.2.1 hXd.2.2 hσ_in_Xd
    have hnrk_le : nrk (cohenData.compress σ Xd) ≤ nrk Xd :=
      nrk_le_iff.2 fun τ p hτp ↦ (mem_resv.1 (ZFSet.pair_mem_prod.1 (hσ'sub hτp)).1).2.2
    have hσ'resv : cohenData.compress σ Xd ∈ cohenData.resv ρ₀ :=
      mem_resv.2 ⟨hσ'1, hσ'2, lt_of_le_of_lt hnrk_le hXd_lt⟩
    have hσ'sym : fix E ≤ cohenData.sym (cohenData.compress σ Xd) :=
      le_trans (fix_le_sym_of_fixed hS hσ.2.2 hσfix) hsym
    let τ : ZFSet.{0} := cohenData.actName π⁻¹ (cohenData.compress σ Xd)
    have hτresv : τ ∈ cohenData.resv ρ₀ := (actName_mem_resv_iff π⁻¹).2 hσ'resv
    have hτfix : fix (Finset.range k) ≤ cohenData.sym τ := by
      intro α hα
      rw [SymForcingData.mem_sym]
      have hconj : π * α * π⁻¹ ∈ fix E := by
        intro n hn
        let i : Fin k := ι.symm ⟨n, hn⟩
        have hπi : π i.1 = n := (hπ i).trans (congrArg Subtype.val (ι.apply_symm_apply ⟨n, hn⟩))
        have hinv : π⁻¹ n = i.1 := by rw [← hπi, perm_inv_apply]
        have hαi : α i.1 = i.1 := hα i.1 (Finset.mem_range.2 i.isLt)
        simp [Perm.mul_apply, hinv, hαi, hπi]
      have h1 : cohenData.actName (π * α * π⁻¹) (cohenData.compress σ Xd) =
          cohenData.compress σ Xd := (cohenData.mem_sym _ _).1 (hσ'sym hconj)
      calc cohenData.actName α τ
          = cohenData.actName (π⁻¹ * (π * α * π⁻¹)) (cohenData.compress σ Xd) := by
            dsimp only [τ]
            rw [← cohenData.mul_actName, ← mul_assoc, inv_mul_cancel_left]
        _ = cohenData.actName π⁻¹ (cohenData.actName (π * α * π⁻¹) (cohenData.compress σ Xd)) :=
            cohenData.mul_actName _ _ _
        _ = τ := by rw [h1]
    have hτ : τ ∈ tmplSet k ρ₀ := by
      rw [mem_tmplSet]
      obtain ⟨h1, h2, h3⟩ := mem_resv.1 hτresv
      exact ⟨h1, h2, h3, hτfix⟩
    have hact : tmplAct ι' hι' τ = cohenData.compress σ Xd := by
      rw [tmplAct_eq_actName hτ hπ]
      dsimp only [τ]
      exact cohenData.actName_inv_actName π _
    refine ⟨τ, hτ, ?_⟩
    rw [hact, vvalS_of_mem hh hσ'S]
    have hv : valOf S G (cohenData.compress σ Xd) = valOf S G σ := by
      rw [valOf_of_mem hσ'S, valOf_of_mem hσ.1, hσ'val]
    exact (vvalOf_eq_some_iff hh _ _ _).2 ⟨hv ▸ hσX, by congr 1; exact Subtype.ext hv⟩
  · rintro ⟨τ, hτ, hv⟩
    have hactS : tmplAct ι' hι' τ ∈ S := by
      unfold vvalS at hv
      split_ifs at hv with hmem
      exact hmem
    have hsym : fix E ≤ cohenData.sym (tmplAct ι' hι' τ) :=
      himg ▸ fix_image_le_sym_tmplAct hι' hτ
    exact ⟨tmplAct ι' hι' τ, ⟨hactS, isName_tmplAct hι' hτ, hs_tmplAct hι' hτ⟩,
      fixed_of_fix_le_sym hsym, hv⟩

/-- **Lemma ev(c), hull-template form**: restricting `τ` to `S` gives the exact same set, since
`vvalS` guards on `S` and `tmplAct ι' hι' τ ∈ S ↔ τ ∈ S`. -/
theorem level_eq_range_tmplAct_hull (hS : CohenHull4 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}} (hHd : HSin S Hd)
    (hHdv : val (GzOf S G) (coll S ⟨Hd, hHd.1⟩).1 = h) {E₀ : Finset ℕ}
    (hE₀ : fix E₀ ≤ cohenData.sym Hd) {Xd : ZFSet.{0}} (hXd : HSin S Xd)
    (hXdv : val (GzOf S G) (coll S ⟨Xd, hXd.1⟩).1 = ipsX h)
    {E : Finset ℕ} {k : ℕ} (ι : Fin k ≃ E) :
    (cohenCore hS hG hh hHd hHdv hE₀).S E =
      {x | ∃ τ : S, τ.1 ∈ tmplSet k (cohenData.oneName {Xd}) ∧
        vvalS hh (tmplAct (fun i ↦ (ι i).1) (Subtype.val_injective.comp ι.injective) τ.1) =
          some x} := by
  rw [level_eq_range_tmplAct hS hG hh hHd hHdv hE₀ hXd hXdv ι]
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨τ, hτ, hv⟩
    have hactS : tmplAct (fun i ↦ (ι i).1) (Subtype.val_injective.comp ι.injective) τ ∈ S := by
      unfold vvalS at hv
      split_ifs at hv with hmem
      exact hmem
    have hτS : τ ∈ S := (tmplAct_mem_hull_iff hS.toCohenHull3 _ hτ).1 hactS
    exact ⟨⟨τ, hτS⟩, hτ, hv⟩
  · rintro ⟨τ, hτ, hv⟩
    exact ⟨τ.1, hτ, hv⟩

/-- **Lemma ev(c), `N`-level `Ev` form** (ready for Push 28b):
`y ∈ ipsX h` represents a vector in `S E` iff `y ∈ ipsX h` and `((injV k ι, u), y) ∈ Ev` for some
collapsed template `u ∈ coll (tmplSet k ρ₀)`. -/
theorem mem_level_iff_exists_ev (hS : CohenHull4 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}} (hHd : HSin S Hd)
    (hHdv : val (GzOf S G) (coll S ⟨Hd, hHd.1⟩).1 = h) {E₀ : Finset ℕ}
    (hE₀ : fix E₀ ≤ cohenData.sym Hd) {Xd : ZFSet.{0}} (hXd : HSin S Xd)
    (hXdv : val (GzOf S G) (coll S ⟨Xd, hXd.1⟩).1 = ipsX h)
    {E : Finset ℕ} {k : ℕ} (ι : Fin k ≃ E) (y : ZFSet.{0}) :
    (∃ hy : y ∈ ipsX h, embed hh ⟨y, hy⟩ ∈ (cohenCore hS hG hh hHd hHdv hE₀).S E) ↔
      y ∈ ipsX h ∧
        ∃ u ∈ (coll S ⟨tmplSet k (cohenData.oneName {Xd}),
            tmplSet_mem_hull S k (oneName_mem_hull S (Hull.singleton_mem S hXd.1))⟩).1,
          ZFSet.pair (ZFSet.pair (injV S G k fun i ↦ (ι i).1) u) y ∈
            valOf S G (evDot (cohenData.oneName {Xd})) := by
  let ρ₀ : ZFSet.{0} := cohenData.oneName {Xd}
  have hρ₀S : ρ₀ ∈ S := oneName_mem_hull S (Hull.singleton_mem S hXd.1)
  let ιIdx : InjIdx k := ⟨fun i ↦ (ι i).1, Subtype.val_injective.comp ι.injective⟩
  rw [level_eq_range_tmplAct_hull hS hG hh hHd hHdv hE₀ hXd hXdv ι]
  constructor
  · rintro ⟨hy, τ, hτ, hv⟩
    have hactS : tmplAct ιIdx.1 ιIdx.2 τ.1 ∈ S :=
      (tmplAct_mem_hull_iff hS.toCohenHull3 ιIdx.2 hτ).2 τ.2
    rw [vvalS_of_mem hh hactS] at hv
    obtain ⟨hvalX, hemb⟩ := (vvalOf_eq_some_iff hh _ _ _).1 hv
    have hyval : valOf S G (tmplAct ιIdx.1 ιIdx.2 τ.1) = y :=
      congrArg Subtype.val (embed_injective hh hemb)
    refine ⟨hy, (coll S τ).1, (mem_coll_tmplSet k hρ₀S).2 ⟨τ, hτ, rfl⟩, ?_⟩
    exact (ev_apply_pair hS.toCohenHull3 hG hρ₀S ιIdx τ hτ).2 hyval.symm
  · rintro ⟨hy, u, hu, hev⟩
    obtain ⟨τ, hτ, rfl⟩ := (mem_coll_tmplSet k hρ₀S).1 hu
    have hyval : y = valOf S G (tmplAct ιIdx.1 ιIdx.2 τ.1) :=
      (ev_apply_pair hS.toCohenHull3 hG hρ₀S ιIdx τ hτ).1 hev
    have hactS : tmplAct ιIdx.1 ιIdx.2 τ.1 ∈ S :=
      (tmplAct_mem_hull_iff hS.toCohenHull3 ιIdx.2 hτ).2 τ.2
    refine ⟨hy, τ, hτ, ?_⟩
    rw [vvalS_of_mem hh hactS]
    exact (vvalOf_eq_some_iff hh _ _ _).2 ⟨hyval ▸ hy, by congr 1; exact Subtype.ext hyval.symm⟩

/-- **Lemma ev(c) for `lexEnum E`**: `S E = {x | ∃ τ ∈ T_{|E|}, vvalS (lexFun E · τ) = some x}`. -/
theorem level_eq_range_tmplAct_lexEnum (hS : CohenHull4 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}} (hHd : HSin S Hd)
    (hHdv : val (GzOf S G) (coll S ⟨Hd, hHd.1⟩).1 = h) {E₀ : Finset ℕ}
    (hE₀ : fix E₀ ≤ cohenData.sym Hd) {Xd : ZFSet.{0}} (hXd : HSin S Xd)
    (hXdv : val (GzOf S G) (coll S ⟨Xd, hXd.1⟩).1 = ipsX h) (E : Finset ℕ) :
    (cohenCore hS hG hh hHd hHdv hE₀).S E =
      {x | ∃ τ ∈ tmplSet E.card (cohenData.oneName {Xd}),
        vvalS hh (tmplAct (lexFun hS.toCohenHull hG E) (lexFun_injective hS.toCohenHull hG E) τ) =
          some x} :=
  level_eq_range_tmplAct hS hG hh hHd hHdv hE₀ hXd hXdv
    (lexEnum (aOf_injective hS.toCohenHull hG) E)

/-- **Lemma ev(c) for `lexEnum E`, `N`-level `Ev` form** (direct interface for Push 28b). -/
theorem mem_level_iff_exists_ev_lexEnum (hS : CohenHull4 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}} (hHd : HSin S Hd)
    (hHdv : val (GzOf S G) (coll S ⟨Hd, hHd.1⟩).1 = h) {E₀ : Finset ℕ}
    (hE₀ : fix E₀ ≤ cohenData.sym Hd) {Xd : ZFSet.{0}} (hXd : HSin S Xd)
    (hXdv : val (GzOf S G) (coll S ⟨Xd, hXd.1⟩).1 = ipsX h) (E : Finset ℕ) (y : ZFSet.{0}) :
    (∃ hy : y ∈ ipsX h, embed hh ⟨y, hy⟩ ∈ (cohenCore hS hG hh hHd hHdv hE₀).S E) ↔
      y ∈ ipsX h ∧
        ∃ u ∈ (coll S ⟨tmplSet E.card (cohenData.oneName {Xd}),
            tmplSet_mem_hull S E.card (oneName_mem_hull S (Hull.singleton_mem S hXd.1))⟩).1,
          ZFSet.pair (ZFSet.pair (injV S G E.card (lexFun hS.toCohenHull hG E)) u) y ∈
            valOf S G (evDot (cohenData.oneName {Xd})) :=
  mem_level_iff_exists_ev hS hG hh hHd hHdv hE₀ hXd hXdv
    (lexEnum (aOf_injective hS.toCohenHull hG) E) y

end LemmaEvC

end OnbCohen.Hilbert
