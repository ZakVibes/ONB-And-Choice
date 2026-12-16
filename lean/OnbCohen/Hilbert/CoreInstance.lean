import OnbCohen.Hilbert.ForcesStmt

/-!
# The `SymmetricCore` of Cohen's basic model (Stage 4, Push 26)

Design `stage4-design.md` §4 (the `SymmetricCore` table), §7 (O12 A3–A6). We instantiate Stage 1's
`SymmetricCore` for
* `D = cohenData`, a hull `S` with `CohenHull4 S`, a generic `G` (`IsGenericM S G`),
  `N = modelNOf S G`;
* a space `h ∈ N` with `IsIPS N h`, an HS name `Ḣ ∈ S` with value `h` and `fix E₀ ≤ sym Ḣ`
  (such `Ḣ`, `E₀` exist for every `h ∈ N`: `exists_spaceName`);
* `a = aOf S G`, `H = HilbCompletion N h hh`, `VN = SN = ZFSet` with the action
  `cohenData.actName` (scoped instance `CohenAct.instMulAction`).

## Main definitions
* `vvalS hh σ`: `vvalOf hh (valOf S G) σ` for `σ ∈ S`, `none` off `S` (guarded **before**
  `vvalOf`, audit O13b: a raw fallback could give `some` when the fallback set lies in `X`).
* `svalS hh σ`: `svalOf hh (valOf S G) σ` for `σ ∈ S`, `∅` off `S`.
* `cohenCore`: the `SymmetricCore` (fully proved; hypotheses = the data listed above).

## Main results
* `cohenCore_exists_level`: every vector of `H^N` lies in some level `S_E` (formerly a field of
  `SymmetricCore`, separated in Push H4a).
* `cohenCore_exists`: for the concrete hull `cohenHull4`, `G = genericG` and every `h ∈ N` with
  `IsIPS N h`, a `SymmetricCore` exists.
* `insertClosed_modelNOf`: `InsertClosed (modelNOf S G)` (Push 25's hypothesis of `realize_trF`).
* `Stmt.holds_congr`: `Holds` only depends on the valuations at the names of the statement.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.Forcing.SymForcingData

variable {𝒢 : Type} [Group 𝒢] {D : SymForcingData 𝒢}
  {S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- **`N` is closed under `insert`** (for any generic `G`): for `x = (coll σ)^G`,
`y = (coll τ)^G` the name `insert (σ, 1) τ ∈ S` is an HS name with value `insert x y`.
This is `InsertClosed (modelNOf S G)` (`Hilbert/FmlParams.lean`), the hypothesis of
`realize_trF`. -/
theorem insert_mem_modelNOf (hG : IsGenericM S G) {x y : ZFSet.{0}} (hx : x ∈ modelNOf S G)
    (hy : y ∈ modelNOf S G) : insert x y ∈ modelNOf S G := by
  obtain ⟨σ, hσ1, hσ2, rfl⟩ := mem_modelNOf.1 hx
  obtain ⟨τ, hτ1, hτ2, rfl⟩ := mem_modelNOf.1 hy
  let ρ : ZFSet.{0} := insert (ZFSet.pair σ.1 D.one) τ.1
  have hρS : ρ ∈ S := Hull.insert_mem S (Hull.pair_mem S σ.2 (one_mem_hull S)) τ.2
  have hmem : ∀ a q, ZFSet.pair a q ∈ ρ ↔ (a = σ.1 ∧ q = D.one) ∨ ZFSet.pair a q ∈ τ.1 := by
    intro a q
    rw [ZFSet.mem_insert_iff, ZFSet.pair_inj]
  have hτ' := (D.isName_iff' τ.1).1 hτ1
  have hρN : D.IsName ρ := by
    rw [isName_iff']
    refine ⟨fun z hz ↦ ?_, fun a q h ↦ ?_⟩
    · rcases ZFSet.mem_insert_iff.1 hz with rfl | hz
      exacts [isPair_pair _ _, hτ'.1 z hz]
    · rcases (hmem a q).1 h with ⟨rfl, rfl⟩ | h
      exacts [⟨D.one_mem, hσ1⟩, hτ'.2 a q h]
  have hρH : D.HS ρ := by
    rw [hs_iff]
    refine ⟨D.mem_of_le _ _ (D.inf_mem _ _ ((D.hs_iff _).1 hσ2).1 ((D.hs_iff _).1 hτ2).1)
      (le_sym_of_pairs _ (fun z hz ↦ ?_) fun π hπ a q h ↦ ?_), fun a q h ↦ ?_⟩
    · rcases ZFSet.mem_insert_iff.1 hz with rfl | hz
      exacts [isPair_pair _ _, hτ'.1 z hz]
    · obtain ⟨hπσ, hπτ⟩ := Subgroup.mem_inf.1 hπ
      rcases (hmem a q).1 h with ⟨rfl, rfl⟩ | h
      · rw [(D.mem_sym π _).1 hπσ, D.act_one_eq]
        exact ZFSet.mem_insert _ _
      · refine ZFSet.mem_insert_of_mem _ ?_
        rw [← (D.mem_sym π _).1 hπτ]
        exact (D.pair_mem_actName π τ.1 _ _).2 ⟨a, q, h, rfl, rfl⟩
    · rcases (hmem a q).1 h with ⟨rfl, -⟩ | h
      exacts [hσ2, ((D.hs_iff _).1 hτ2).2 a q h]
  have hval : val (GzOf S G) (coll S ⟨ρ, hρS⟩).1 =
      insert (val (GzOf S G) (coll S σ).1) (val (GzOf S G) (coll S τ).1) := by
    ext z
    rw [mem_val_coll S hρN, ZFSet.mem_insert_iff]
    constructor
    · rintro ⟨π, s, hπs, hs, rfl⟩
      rcases (hmem π.1 s.1).1 hπs with ⟨h1, -⟩ | h
      · exact Or.inl (by rw [Subtype.ext h1])
      · exact Or.inr ((mem_val_coll S hτ1 _).2 ⟨π, s, h, hs, rfl⟩)
    · rintro (rfl | hz)
      · exact ⟨σ, ⟨D.one, one_mem_hull S⟩, ZFSet.mem_insert _ _, Gp_one hG, rfl⟩
      · obtain ⟨π, s, h, hs, rfl⟩ := (mem_val_coll S hτ1 z).1 hz
        exact ⟨π, s, ZFSet.mem_insert_of_mem _ h, hs, rfl⟩
  rw [← hval]
  exact val_coll_mem_modelNOf hρN hρH

end OnbCohen.Forcing.SymForcingData

namespace OnbCohen

/-- **Truth of a statement only depends on the valuations at its names.** -/
theorem Stmt.holds_congr {VN SN H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : VN → Prop} {Q : SN → Prop} {vv vv' : VN → Option H} {sv sv' : SN → Set H}
    (hv : ∀ x, P x → vv x = vv' x) (hs : ∀ L, Q L → sv L = sv' L) :
    ∀ {φ : Stmt VN SN}, φ.AllHS P Q → (φ.Holds vv sv ↔ φ.Holds vv' sv')
  | .inH x, h => by simp only [Stmt.Holds, hv x h]
  | .orth x L, h => by simp only [Stmt.Holds, hv x h.1, hs L h.2]
  | .reIpGt x y c, h => by simp only [Stmt.Holds, hv x h.1, hv y h.2]
  | .normCombLt l ε, h => by
    simp only [Stmt.Holds]
    have : l.map (fun t ↦ (t.1 : ℂ) • (vv t.2).getD 0) =
        l.map (fun t ↦ (t.1 : ℂ) • (vv' t.2).getD 0) :=
      List.map_congr_left fun t ht ↦ by rw [hv t.2 (h t ht)]
    rw [this]
    exact and_congr_left' (forall₂_congr fun t ht ↦ by rw [hv t.2 (h t ht)])
  | .and φ ψ, h => by
    simp only [Stmt.Holds, Stmt.holds_congr hv hs h.1, Stmt.holds_congr hv hs h.2]

end OnbCohen

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen CohenAct

section Core

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- `InsertClosed N` for Cohen's `N` (any generic `G`). -/
theorem insertClosed_modelNOf (hG : IsGenericM S G) : InsertClosed (modelNOf S G) :=
  fun _ hx _ hy ↦ insert_mem_modelNOf hG hx hy

/-- **Every `h ∈ N` has a name `Ḣ`**: an HS name in `S` with value `h`, fixed by some `fix E₀`. -/
theorem exists_spaceName {h : ZFSet.{0}} (hN : h ∈ modelNOf S G) :
    ∃ (Hd : ZFSet.{0}) (hHd : HSin S Hd), val (GzOf S G) (coll S ⟨Hd, hHd.1⟩).1 = h ∧
      ∃ E₀ : Finset ℕ, fix E₀ ≤ cohenData.sym Hd := by
  obtain ⟨τ, h1, h2, hv⟩ := mem_modelNOf.1 hN
  obtain ⟨E₀, hE₀⟩ := mem_cohenData_F.1 ((cohenData.hs_iff τ.1).1 h2).1
  exact ⟨τ.1, ⟨τ.2, h1, h2⟩, hv, E₀, hE₀⟩

open Classical in
/-- Vector values: `some (j (σ^G))` if `σ ∈ S` and `σ^G ∈ X`, else `none`. -/
noncomputable def vvalS {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) (σ : ZFSet.{0}) :
    Option (HilbCompletion (modelNOf S G) h hh) :=
  if σ ∈ S then vvalOf hh (valOf S G) σ else none

open Classical in
/-- Set values: `j '' (σ^G ∩ X)` if `σ ∈ S`, else `∅`. -/
noncomputable def svalS {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) (σ : ZFSet.{0}) :
    Set (HilbCompletion (modelNOf S G) h hh) :=
  if σ ∈ S then svalOf hh (valOf S G) σ else ∅

theorem vvalS_of_mem {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) {σ : ZFSet.{0}}
    (hσ : σ ∈ S) : vvalS hh σ = vvalOf hh (valOf S G) σ := by simp [vvalS, hσ]

theorem svalS_of_mem {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) {σ : ZFSet.{0}}
    (hσ : σ ∈ S) : svalS hh σ = svalOf hh (valOf S G) σ := by simp [svalS, hσ]

theorem holds_vvalS_iff {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h)
    {φ : Stmt ZFSet.{0} ZFSet.{0}} (hφ : φ.AllHS (HSin S) (HSin S)) :
    φ.Holds (vvalS hh) (svalS hh) ↔ φ.Holds (vvalOf hh (valOf S G)) (svalOf hh (valOf S G)) :=
  Stmt.holds_congr (fun _ hx ↦ vvalS_of_mem hh hx.1) (fun _ hL ↦ svalS_of_mem hh hL.1) hφ

/-- Vectors of `h` are elements of `N`. -/
theorem mem_modelNOf_of_mem_ipsX {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) {y : ZFSet.{0}}
    (hy : y ∈ ipsX h) : y ∈ modelNOf S G := by
  have hpair : ZFSet.pair (ipsX h) (ZFSet.pair (ipsAdd h) (ZFSet.pair (ipsSmul h) (ipsIp h)))
      ∈ modelNOf S G := by
    have := hh.mem_N
    rwa [hh.is_tuple] at this
  exact isTransitive_modelNOf.mem_trans hy (mem_of_pair_mem_N isTransitive_modelNOf hpair).1

/-- **The `SymmetricCore` of Cohen's model** for a space `h ∈ N` with name `Ḣ` (Push 26). -/
noncomputable def cohenCore (hS : CohenHull4 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}} (hHd : HSin S Hd)
    (hHdv : val (GzOf S G) (coll S ⟨Hd, hHd.1⟩).1 = h) {E₀ : Finset ℕ}
    (hE₀ : fix E₀ ≤ cohenData.sym Hd) :
    SymmetricCore (aOf S G) (HilbCompletion (modelNOf S G) h hh) E₀ ZFSet.{0} ZFSet.{0} where
  Gr := GrS S
  swap_mem := swap_mem_GrS hS.toCohenHull3
  vHS := HSin S
  sHS := HSin S
  vHS_smul π hπ x hx :=
    ⟨actName_mem_hull_of_mem_GrS hπ hx.1, cohenData.isName_actName π hx.2.1,
      cohenData.hs_actName π hx.2.2⟩
  sHS_smul π hπ x hx :=
    ⟨actName_mem_hull_of_mem_GrS hπ hx.1, cohenData.isName_actName π hx.2.1,
      cohenData.hs_actName π hx.2.2⟩
  inN := Set.range (embed hh)
  vval := vvalS hh
  vval_mem {x v} hv := by
    unfold vvalS at hv
    split_ifs at hv
    obtain ⟨hx, rfl⟩ := (vvalOf_eq_some_iff hh _ x v).1 hv
    exact ⟨_, rfl⟩
  sval := svalS hh
  sval_subset L := by
    unfold svalS
    split_ifs
    · exact Set.image_subset_range _ _
    · exact Set.empty_subset _
  Forces := ForcesC Hd
  forces_mono := forcesC_mono
  forces_and := forcesC_and
  truth {p φ} hφ hp hf :=
    (holds_vvalS_iff hh hφ).2 ((exists_forcesC_iff_holds hS hG hh hHd hHdv hφ).1 ⟨p, hp, hf⟩)
  exists_forces {φ} hφ hH :=
    (exists_forcesC_iff_holds hS hG hh hHd hHdv hφ).2 ((holds_vvalS_iff hh hφ).1 hH)
  forces_smul {π p φ} _ hπ hφ hf :=
    forcesC_smul ((cohenData.mem_sym π Hd).1 (hE₀ hπ))
      (stmtNames_prop hHd.2.1 (fun z _ ↦ cohenData.isName_check z) (fun _ h ↦ h.2.1)
        (fun _ h ↦ h.2.1) hφ) hf
  forces_restrict {E p φ} hE hφ hfix hf :=
    forcesC_restrict hS.toCohenHull3 hE₀ hE
      (stmtNames_prop hHd.2 (fun z _ ↦ ⟨cohenData.isName_check z, cohenData.hs_check z⟩)
        (fun _ h ↦ h.2) (fun _ h ↦ h.2) hφ) hfix hf
  exists_orbit_name {x} hx D q := by
    have hK : orbitName x q (finsetZ D) ∈ S :=
      orbitName_mem_hull S hx.1 (finsetZ_mem_hull S D) q
    refine ⟨orbitName x q (finsetZ D),
      ⟨hK, isName_orbitName hx.2.1, hs_orbitName_of_eq_fix (cohenSg_finsetZ D) hx.2.2⟩,
      fun π hπ _ ↦ (cohenData.mem_sym π _).1 (fix_le_sym_orbitName (cohenSg_finsetZ D) q hπ),
      ?_⟩
    have horb := mem_val_coll_orbitName hS.toCohenHull3 hG hx.1 hx.2.1 (finsetZ_mem_hull S D)
      (cohenSg_finsetZ D) q
    rw [svalS_of_mem hh hK]
    ext v
    simp only [svalOf, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [valOf_of_mem hK] at hy
      obtain ⟨π, hπD, hπG, hin, hyeq⟩ := (horb y.1).1 hy
      have hπx : π • x ∈ S := actName_mem_hull_of_mem_GrS hπG hx.1
      refine ⟨π, hπD, hπG, hin, ?_⟩
      rw [vvalS_of_mem hh hπx]
      have hv : valOf S G (π • x) = y.1 := by rw [valOf_of_mem hπx]; exact hyeq.symm
      exact (vvalOf_eq_some_iff hh _ _ _).2 ⟨hv ▸ y.2, by congr 1; exact Subtype.ext hv⟩
    · rintro ⟨π, hπD, hπG, hin, hv⟩
      have hπx : π • x ∈ S := actName_mem_hull_of_mem_GrS hπG hx.1
      rw [vvalS_of_mem hh hπx] at hv
      obtain ⟨hx', rfl⟩ := (vvalOf_eq_some_iff hh _ _ _).1 hv
      refine ⟨⟨valOf S G (π • x), hx'⟩, ?_, rfl⟩
      change valOf S G (π • x) ∈ valOf S G (orbitName x q (finsetZ D))
      rw [valOf_of_mem hK, valOf_of_mem hπx]
      exact (horb _).2 ⟨π, hπD, hπG, hin, rfl⟩

/-- Every vector of `H^N` lies in some level `S_E` in Cohen's model (formerly the `exists_level`
field of `SymmetricCore`, kept as a standalone lemma since Push H4a). -/
theorem cohenCore_exists_level (hS : CohenHull4 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}} (hHd : HSin S Hd)
    (hHdv : val (GzOf S G) (coll S ⟨Hd, hHd.1⟩).1 = h) {E₀ : Finset ℕ}
    (hE₀ : fix E₀ ≤ cohenData.sym Hd) :
    ∀ v ∈ (cohenCore hS hG hh hHd hHdv hE₀).inN,
      ∃ E, v ∈ level (cohenCore hS hG hh hHd hHdv hE₀).Gr
        (cohenCore hS hG hh hHd hHdv hE₀).vHS (cohenCore hS hG hh hHd hHdv hE₀).vval E := by
  rintro v ⟨y, rfl⟩
  obtain ⟨τ, h1, h2, hτv⟩ := mem_modelNOf.1 (mem_modelNOf_of_mem_ipsX hh y.2)
  obtain ⟨E, hE⟩ := mem_cohenData_F.1 ((cohenData.hs_iff τ.1).1 h2).1
  refine ⟨E, τ.1, ⟨τ.2, h1, h2⟩, fun π hπ _ ↦ (cohenData.mem_sym π _).1 (hE hπ), ?_⟩
  change vvalS hh τ.1 = some (embed hh y)
  rw [vvalS_of_mem hh τ.2]
  have hv : valOf S G τ.1 = y.1 := by rw [valOf_of_mem τ.2]; exact hτv
  exact (vvalOf_eq_some_iff hh _ _ _).2 ⟨hv ▸ y.2, by congr 1; exact Subtype.ext hv⟩

end Core

/-- **Push 26, packaged for the concrete hull.** For `S = cohenHull4`, `G = genericG S`,
`N = modelNOf S G` and every `h ∈ N` with `IsIPS N h`, there is a name `Ḣ` of `h`, a finite
`E₀` and a `SymmetricCore` with group `GrS S`, `inN = range j` and forcing `ForcesC Ḣ`. -/
theorem cohenCore_exists {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf cohenHull4 (genericG cohenHull4)) h) :
    ∃ (Hd : ZFSet.{0}) (E₀ : Finset ℕ)
      (𝔠 : SymmetricCore (aOf cohenHull4 (genericG cohenHull4))
        (HilbCompletion (modelNOf cohenHull4 (genericG cohenHull4)) h hh) E₀ ZFSet.{0} ZFSet.{0}),
      𝔠.Gr = GrS cohenHull4 ∧ 𝔠.inN = Set.range (embed hh) ∧ 𝔠.Forces = ForcesC Hd := by
  obtain ⟨Hd, hHd, hv, E₀, hE₀⟩ := exists_spaceName hh.mem_N
  exact ⟨Hd, E₀, cohenCore cohenHull4_spec (isGenericM_genericG _) hh hHd hv hE₀,
    rfl, rfl, rfl⟩

end OnbCohen.Hilbert
