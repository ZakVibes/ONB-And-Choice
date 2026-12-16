import OnbCohen.Hilbert.GSRead
import OnbCohen.Hilbert.Normalize

/-!
# A4 `gs_named` for Cohen's `N` (Stage 4, Push 29, part 7)

For every HS hull name `f`, the Gram–Schmidt output `⋃_{E ⊇ E₀} gsOut (listSet f E) (listRel f E)`
is named: it is `j '' B` for `B = {z ∈ X : GsOutZ z}`, which is in `N` by Separation
(`ndef_gsOut`) and has an HS name by (F3) (`exists_name_of_ndef`, with the trivial subgroup:
A4 asks for no symmetry). The decoding `gsOutZ_iff` needs every output vector to be an
`N`-vector: `gsOut_subset_range` (projection `exists_vec_starProj`, normalisation
`DefData.normalize_mem_level`).
-/

open FirstOrder FirstOrder.Language ZFSet Submodule

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen CohenAct

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- The check name of a hereditarily finite set has value that set. -/
theorem val_coll_chk_isHF (hG : IsGenericM S G) {x : ZFSet.{0}} (hx : IsHF x) :
    val (GzOf S G) (coll S ⟨cohenData.chk x, chk_mem_hull S (Hull.mem_of_isHF S hx)⟩).1 = x := by
  rw [val_coll_chkOf hG ⟨x, Hull.mem_of_isHF S hx⟩, Hull.collapseEquiv_apply_val,
    Hull.collapse_isHF S hx]

section Cohen

variable (hS : CohenHull4 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
  (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}} (hHd : HSin S Hd)
  (hHdv : val (GzOf S G) (coll S ⟨Hd, hHd.1⟩).1 = h) {E₀ : Finset ℕ}
  (hE₀ : fix E₀ ≤ cohenData.sym Hd) (hσ : IsSigmaHilbN (modelNOf S G) h)
include hS hG hHd hHdv hE₀

omit hS hG hHd hHdv hE₀ in
/-- Every `N`-vector lies in some level `S_E`, `E ⊇ E₀`. -/
theorem exists_level_of_vec (v : Vec h) :
    ∃ E : Finset ℕ, E₀ ⊆ E ∧ embed hh v ∈ level (GrS S) (HSin S) (vvalS hh) E := by
  obtain ⟨vd, hvd, hvdv, Ev, hEv⟩ := exists_spaceName (mem_modelNOf_of_mem_ipsX hh v.2)
  refine ⟨E₀ ∪ Ev, Finset.subset_union_left, vd, hvd,
    fixed_of_fix_le_sym ((fix_anti Finset.subset_union_right).trans hEv), ?_⟩
  have hval : valOf S G vd = v.1 := by rw [valOf_of_mem hvd.1]; exact hvdv
  rw [vvalS_of_mem hh hvd.1]
  exact (vvalOf_eq_some_iff hh _ _ _).2 ⟨hval ▸ v.2, by congr 1; exact Subtype.ext hval⟩

include hσ in
/-- **The Gram–Schmidt outputs are `N`-vectors.** -/
theorem gsOut_subset_range {f : ZFSet.{0}} (hf : HSin S f) (E : Finset ℕ) :
    gsOut (listSet hh f E) (listRel hh f E) ⊆ Set.range (embed hh) := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hF : valOf S G f ∈ modelNOf S G := valOf_mem_N_of_hsin hf
  rintro _ ⟨_, ⟨xv, s, r, hu, -, rfl⟩, h0, rfl⟩
  have hsr := mem_of_pair_mem_N hN (pair_mem_N hN hF hu.1).2
  have hP := gpIn_cohenGP hS hG hh hf E₀
  have hY := earSet_mem_N hG hP hh hsr.1 hsr.2 (mem_modelNOf_of_mem_ipsX hh xv.2)
  have hear := earlier_listSet (E₀ := E₀) hh hu xv
  obtain ⟨w, hw⟩ := exists_vec_starProj hS hG hh hHd hHdv hE₀ hσ hY xv
  have hpw : (gsSpan (listSet hh f E) (listRel hh f E) (embed hh xv)).starProjection
      (embed hh xv) = embed hh w :=
    (starProjection_congr (by rw [gsSpan, hear]) _).trans hw.symm
  have hρ : gsRes (listSet hh f E) (listRel hh f E) (embed hh xv) =
      embed hh ⟨vsub h xv.1 w.1, hh.vsub_mem xv.2 w.2⟩ := by
    rw [embed_vsub, gsRes, hpw]
  rw [hρ] at h0 ⊢
  obtain ⟨E', hE', hlev⟩ := exists_level_of_vec (E₀ := E₀) hh
    ⟨vsub h xv.1 w.1, hh.vsub_mem xv.2 w.2⟩
  have hn := (cohenDefData hS hG hh hHd hHdv hE₀ hσ).normalize_mem_level hE' hlev h0
  obtain ⟨-, -, -, -, y, -, hy⟩ := exists_vecName_of_mem_level hS hh hn
  exact ⟨y, hy⟩

include hσ in
/-- **A4 `gs_named` for Cohen's `N`**: for every HS hull name `f`, the Gram–Schmidt output of
the family read off `f` (D2 reading), united over the levels `E ⊇ E₀`, is named. -/
theorem cohen_gs_named (f : ZFSet.{0}) (hf : HSin S f) :
    (cohenSystem hS hG hh hHd hHdv hE₀ hσ).Named
      (⋃ E, ⋃ (_ : E₀ ⊆ E), gsOut (listSet hh f E) (listRel hh f E)) := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hP := gpIn_cohenGP hS hG hh hf E₀
  have hhP : IsIPS (modelNOf S G) (cohenGP S G h f E₀).h := hh
  set B := (ipsX h).sep (GsOutZ (modelNOf S G) (cohenGP S G h f E₀)) with hBdef
  have hB : B ∈ modelNOf S G := by
    have := sep_mem_N hG (ndef_gsOut hP hN hhP) ![] (fun i ↦ i.elim0) (hh.ipsX_mem_N hN)
    simpa using this
  have hR : NDef (gpPs hP) 1 fun v ↦ ∀ u ∈ modelNOf S G, u ∈ v 0 ↔
      GsOutZ (modelNOf S G) (cohenGP S G h f E₀) u :=
    (((NDef.mem (gpPs hP) (k := 2) (.inr 0) (.inr 1)).iff
      ((ndef_gsOut hP hN hhP).subst ![.inr 0])).allN).of_iff fun v _ ↦ by simp
  have huniq : ∀ z ∈ modelNOf S G, (∀ u ∈ modelNOf S G, u ∈ (![z] : Fin 1 → ZFSet.{0}) 0 ↔
      GsOutZ (modelNOf S G) (cohenGP S G h f E₀) u) ↔ z = B := by
    intro z hz
    simp only [Matrix.cons_val_zero]
    constructor
    · intro hall
      ext u
      constructor
      · intro hu
        have := (hall u (hN.mem_trans hu hz)).1 hu
        exact ZFSet.mem_sep.2 ⟨this.1, this⟩
      · intro hu
        have := ZFSet.mem_sep.1 hu
        exact (hall u (hN.mem_trans this.1 (hh.ipsX_mem_N hN))).2 this.2
    · rintro rfl u _
      rw [ZFSet.mem_sep]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
  obtain ⟨e₀N, he₀N, he₀v, -⟩ := exists_e₀Name hS.toCohenHull hG E₀
  have hom := chk_mem_hull S (hS.fmlParams_mem _ mem_fmlParams_omega)
  have hgq := chk_mem_hull S (hS.fmlParams_mem _ mem_fmlParams_gqPar)
  have hz0 := chk_mem_hull S (Hull.mem_of_isHF S (isHF_ratZ 0))
  obtain ⟨b, hb, hbv, -⟩ := exists_name_of_ndef hG
    ![⟨Hd, hHd.1⟩, ⟨_, hom⟩, ⟨bigA, hS.bigA_mem⟩, ⟨e₀N, he₀N.1⟩, ⟨f, hf.1⟩, ⟨_, hgq⟩, ⟨_, hz0⟩]
    (fun i ↦ by
      fin_cases i
      exacts [hHd.2, ⟨cohenData.isName_check _, cohenData.hs_check _⟩, ⟨isName_bigA, hs_bigA⟩,
        he₀N.2, hf.2, ⟨cohenData.isName_check _, cohenData.hs_check _⟩,
        ⟨cohenData.isName_check _, cohenData.hs_check _⟩])
    (gpPs hP)
    (fun i ↦ by
      fin_cases i
      · exact hHdv.symm
      · exact (val_coll_chk_fmlParam hS hG mem_fmlParams_omega).symm
      · change val (GzOf S G) bigA = val (GzOf S G) (coll S ⟨bigA, hS.bigA_mem⟩).1
        rw [coll_bigA hS.toCohenHull]
      · exact he₀v.symm.trans (valOf_of_mem he₀N.1)
      · exact valOf_of_mem hf.1
      · exact (val_coll_chk_fmlParam hS hG mem_fmlParams_gqPar).symm
      · exact (val_coll_chk_isHF hG (isHF_ratZ 0)).symm)
    hR hB huniq ⊥ (fun _ ↦ bot_le)
  refine ⟨b, hb, ?_⟩
  change svalS hh b = _
  rw [svalS_of_mem hh hb.1, svalOf, hbv]
  ext u
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (gsOutZ_iff hS hG hh hHd hHdv hE₀ hσ hf y).1 (ZFSet.mem_sep.1 hy).2
  · intro hu
    obtain ⟨E, -, hbE⟩ := Set.mem_iUnion₂.1 hu
    obtain ⟨y, rfl⟩ := gsOut_subset_range hS hG hh hHd hHdv hE₀ hσ hf E hbE
    exact ⟨y, ZFSet.mem_sep.2 ⟨y.2, (gsOutZ_iff hS hG hh hHd hHdv hE₀ hσ hf y).2 hu⟩, rfl⟩

end Cohen

end OnbCohen.Hilbert
