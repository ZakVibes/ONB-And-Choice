import OnbCohen.Hilbert.ListingFam

/-!
# A3 `exists_listing` for Cohen's `N` (Stage 4, Push 28b, main theorem)

`cohen_exists_listing`: with the D2 reading (`listSet`, `listRel` of `ListingRead.lean`), some HS
hull name `f` lists, at every level `E ⊇ E₀`, the piece `Q_E[S_E]` of `cohenSystem`, well-ordered.

Proof (Corollary "Uniform levels"): the family `F = {(e, p_e) : e ⊆ A}` with
`p_e = (Q_e[S_e], <_e)` is in `N` (`exists_isFamZ`) and is the unique `F ∈ N` with `IsFamZ F`,
an `N`-definable property with eight parameters `h, ω, distPar, A, Ev, TF, W, e₀`, all with HS
names fixed by `fix E₀`; (F3) (`exists_name_of_ndef`) names it. At `e_E` the value is read by
the uniqueness test, and the decoding lemmas give `Q_E[S_E]` and the rank order (pulled back from
`WellOrderingRel` along the rank, an injective map). Needs `Dense (aOf S G)` (Lemma Q).
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen CohenAct

/-- A relation that injects into a well-order (preserving and reflecting it) is a well-order. -/
theorem isWellOrder_of_rank {α β : Type*} (X : Set α) (R : α → α → Prop) (r : β → β → Prop)
    [IsWellOrder β r] (f : α → β) (hinj : ∀ x ∈ X, ∀ y ∈ X, f x = f y → x = y)
    (hR : ∀ x ∈ X, ∀ y ∈ X, R x y ↔ r (f x) (f y)) : IsWellOrder X fun x y ↦ R x y :=
  (⟨⟨fun x ↦ f x, fun x y h ↦ Subtype.ext (hinj x x.2 y y.2 h)⟩,
    fun {x y} ↦ (hR x x.2 y y.2).symm⟩ : (fun x y : X ↦ R x y) ↪r r).isWellOrder

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- **A3 `exists_listing` for Cohen's `N`** (with the D2 reading). -/
theorem cohen_exists_listing (hS : CohenHull4 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}} (hHd : HSin S Hd)
    (hHdv : val (GzOf S G) (coll S ⟨Hd, hHd.1⟩).1 = h) {E₀ : Finset ℕ}
    (hE₀ : fix E₀ ≤ cohenData.sym Hd) (hσ : IsSigmaHilbN (modelNOf S G) h)
    (hd : Dense (aOf S G)) :
    ∃ f, HSin S f ∧ ∀ E, E₀ ⊆ E →
      listSet hh f E = (cohenSystem hS hG hh hHd hHdv hE₀ hσ).Q E ''
        (cohenSystem hS hG hh hHd hHdv hE₀ hσ).S E ∧
      IsWellOrder (listSet hh f E) fun x y ↦ listRel hh f E x y := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hXN : ∀ y : Vec h, y.1 ∈ modelNOf S G := fun y ↦ hN.mem_trans y.2 (hh.ipsX_mem_N hN)
  obtain ⟨Xd, hXd, hXdv, -⟩ := exists_ipsXName hG hh hHd hHdv hE₀
  have hρ := rho₀_mem hXd
  have hP := paramsIn_cohenLP hS hG hh hXd E₀
  have hhP : IsIPS (modelNOf S G) (cohenLP S G h Xd E₀).h := hh
  obtain ⟨F, hF, hFam⟩ := exists_isFamZ hG hP hhP
  obtain ⟨e₀N, he₀N, he₀v, he₀fix⟩ := exists_e₀Name hS.toCohenHull hG E₀
  -- the name of the family, by (F3)
  have hTF := hsin_tmplFamName hS.omega_mem hρ
  have hWB := hsin_wBName (S := S) hρ
  have hEv := evDot_mem_hull S hS.omega_mem hρ
  have hom := chk_mem_hull S (hS.fmlParams_mem _ mem_fmlParams_omega)
  have hdP := chk_mem_hull S (hS.fmlParams_mem _ mem_fmlParams_distPar)
  obtain ⟨f, hfHS, hfv, -⟩ := exists_name_of_ndef hG
    ![⟨Hd, hHd.1⟩, ⟨_, hom⟩, ⟨_, hdP⟩, ⟨bigA, hS.bigA_mem⟩, ⟨_, hEv⟩, ⟨_, hTF.1⟩, ⟨_, hWB.1⟩,
      ⟨e₀N, he₀N.1⟩]
    (fun i ↦ by
      fin_cases i
      exacts [hHd.2, ⟨cohenData.isName_check _, cohenData.hs_check _⟩,
        ⟨cohenData.isName_check _, cohenData.hs_check _⟩, ⟨isName_bigA, hs_bigA⟩,
        ⟨isName_evDot _, hs_evDot _⟩, hTF.2, hWB.2, he₀N.2])
    (psOf hP)
    (fun i ↦ by
      fin_cases i
      · exact hHdv.symm
      · exact (val_coll_chk_fmlParam hS hG mem_fmlParams_omega).symm
      · exact (val_coll_chk_fmlParam hS hG mem_fmlParams_distPar).symm
      · change val (GzOf S G) bigA = val (GzOf S G) (coll S ⟨bigA, hS.bigA_mem⟩).1
        rw [coll_bigA hS.toCohenHull]
      · exact valOf_of_mem hEv
      · exact valOf_of_mem hTF.1
      · exact valOf_of_mem hWB.1
      · exact he₀v.symm.trans (valOf_of_mem he₀N.1))
    (ndef_isFam hP hN (insertClosed_modelNOf hG) (empty_mem_N hG) hhP) hF
    (fun z hz ↦ ⟨fun hz' ↦ isFamZ_unique hhP hz hF hz' hFam, by rintro rfl; exact hFam⟩)
    (fix E₀)
    (fun i ↦ by
      fin_cases i
      · exact hE₀
      · exact le_sym_check _ _
      · exact le_sym_check _ _
      · exact sym_bigA ▸ le_top
      · exact (sym_evDot _) ▸ le_top
      · exact (sym_tmplFamName _) ▸ le_top
      · exact (sym_wBName _) ▸ le_top
      · exact he₀fix)
  refine ⟨f, hfHS, fun E hE ↦ ?_⟩
  -- the value at `e_E`
  have he := eOf_mem_N hG hS.toCohenHull E
  obtain ⟨p, hp, hpP⟩ := exists_isPZ hG hP hhP he
  obtain ⟨s, -, r, -, rfl, hs1, hr1⟩ := id hpP
  have hu : IsUniqueVal (valOf S G f) (eOf S G E) (ZFSet.pair s r) := by
    rw [hfv]
    refine ⟨(hFam _ (pair_mem_N' hG he hp)).2 ⟨_, he, fun x _ hx ↦ ?_, _, hp, hpP, rfl⟩,
      fun q hq ↦ ?_⟩
    · obtain ⟨n, -, rfl⟩ := mem_eOf.1 hx
      exact (mem_val_bigA hG _).2 ⟨n, rfl⟩
    · obtain ⟨e', -, -, p', -, hp', heq⟩ := (hFam _ (hN.mem_trans hq hF)).1 hq
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 heq
      exact isPZ_unique hhP hp' hpP
  have hsE : ∀ y : Vec h, y.1 ∈ s ↔ InSetZ hhP (eOf S G E) y.1 := fun y ↦ hs1 y.1 (hXN y)
  have hset := inSetZ_iff hS hG hh hHd hHdv hE₀ hσ hXd hXdv hd hE
  refine ⟨?_, ?_⟩
  · rw [listSet_eq hh hu]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hset y).1 ((hsE y).1 hy)
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨y, hy⟩ := (cohenSystem hS hG hh hHd hHdv hE₀ hσ).S_subset_inN E
        ((cohenSystem hS hG hh hHd hHdv hE₀ hσ).Q_apply_mem_S hE hv)
      refine ⟨y, (hsE y).2 ((hset y).2 ?_), hy⟩
      rw [hy]
      exact ⟨v, hv, rfl⟩
  · -- the rank of a listed vector
    classical
    let rk : HilbCompletion (modelNOf S G) h hh → ZFSet.{0} := fun x ↦
      if hx : ∃ τ, ∃ y : Vec h, embed hh y = x ∧ IsRank hhP (E₀ := E₀) (Xd := Xd) E y.1 τ
      then hx.choose else ∅
    have hrk : ∀ y : Vec h, InSetZ hhP (eOf S G E) y.1 →
        IsRank hhP (E₀ := E₀) (Xd := Xd) E y.1 (rk (embed hh y)) := fun y hy ↦ by
      obtain ⟨τ, hτ⟩ := exists_isRank hS hG hhP hXd E hy
      have hx : ∃ τ, ∃ y' : Vec h, embed hh y' = embed hh y ∧
          IsRank hhP (E₀ := E₀) (Xd := Xd) E y'.1 τ := ⟨τ, y, rfl, hτ⟩
      simp only [rk, dite_eq_left hx]
      obtain ⟨y', hy', hr⟩ := hx.choose_spec
      rwa [embed_injective hh hy'] at hr
    have hmem : ∀ x ∈ listSet hh f E, ∃ y : Vec h, InSetZ hhP (eOf S G E) y.1 ∧ embed hh y = x := by
      intro x hx
      rw [listSet_eq hh hu] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨y, (hsE y).1 hy, rfl⟩
    refine isWellOrder_of_rank _ _ WellOrderingRel rk (fun x hx x' hx' hxx' ↦ ?_)
      fun x hx x' hx' ↦ ?_
    · obtain ⟨y, hy, rfl⟩ := hmem x hx
      obtain ⟨y', hy', rfl⟩ := hmem x' hx'
      have h₂ := hrk y' hy'
      rw [← hxx'] at h₂
      rw [isRank_inj hS hG hh hHd hHdv hE₀ hσ hXd hXdv hd hE (hrk y hy) h₂]
    · obtain ⟨y, hy, rfl⟩ := hmem x hx
      obtain ⟨y', hy', rfl⟩ := hmem x' hx'
      rw [listRel_iff hh hu, hr1 _ (pair_mem_N' hG (hXN y) (hXN y')),
        ← inRelZ_iff hS hG hhP hXd hy hy' (hrk y hy) (hrk y' hy')]
      constructor
      · rintro ⟨a, -, b, -, hab, hrel⟩
        obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 hab
        exact hrel
      · exact fun hrel ↦ ⟨_, hXN y, _, hXN y', rfl, hrel⟩

end OnbCohen.Hilbert
