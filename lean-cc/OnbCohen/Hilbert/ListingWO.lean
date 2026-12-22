import OnbCohen.Hilbert.ListingDecode

/-!
# The well-order of `Q_E[S_E]` in `N` (Stage 4, Push 28b, item 2f)

`RkZ e w u` says `u` is the `W`-least template with `Q_E(Ev(ē, u)) = w`. At `e = e_E` the
templates are `coll τ` for hull templates `τ ∈ T_{|E|}`, and `W` compares them as
`WellOrderingRel` compares the `τ` (`pair_coll_mem_W_iff`, respecting audit O14 Trap 2). So:
* `IsRank E w τ`: `coll τ` is the least template of `w`;
* `exists_isRank` (for `w ∈ Q_E[S_E]`), `isRank_unique`, `isRank_inj` (needs Lemma ev(b)'s
  functionality and `Q_E` single-valued);
* `inRelZ_iff`: `InRelZ e w w' ↔ WellOrderingRel τ τ'` for the ranks `τ, τ'`.
Hence `InRelZ e` is a well-order of `Q_E[S_E]`, pulled back from `WellOrderingRel` (`Listing.lean`).
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen CohenAct

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

variable (hS : CohenHull4 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
  (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}} (hHd : HSin S Hd)
  (hHdv : val (GzOf S G) (coll S ⟨Hd, hHd.1⟩).1 = h) {E₀ : Finset ℕ}
  (hE₀ : fix E₀ ≤ cohenData.sym Hd) (hσ : IsSigmaHilbN (modelNOf S G) h) {Xd : ZFSet.{0}}
  (hXd : HSin S Xd) (hXdv : val (GzOf S G) (coll S ⟨Xd, hXd.1⟩).1 = ipsX h)

/-- The tuple `ē = injV |E| (lexFun E)`. -/
noncomputable abbrev tE (E : Finset ℕ) : ZFSet.{0} :=
  injV S G E.card (lexFun hS.toCohenHull hG E)

include hh in
theorem rkZ_iff (E : Finset ℕ) (w u : ZFSet.{0}) :
    RkZ (P := cohenLP S G h Xd E₀) hh (eOf S G E) w u ↔
      u ∈ tmplE hXd E ∧ GoodZ (P := cohenLP S G h Xd E₀) hh (eOf S G E) (tE hS hG E) w u ∧
        ∀ u' ∈ modelNOf S G, u' ∈ tmplE hXd E →
          GoodZ (P := cohenLP S G h Xd E₀) hh (eOf S G E) (tE hS hG E) w u' →
            ZFSet.pair u' u ∉ (cohenLP S G h Xd E₀).W := by
  constructor
  · rintro ⟨k, -, t, htN, hlex, T, -, hkT, hu, hg, hmin⟩
    obtain ⟨rfl, rfl⟩ := (isLexEnumZ_eOf_iff hS.toCohenHull hG E htN).1 hlex
    obtain rfl := (pair_mem_TF_iff hS hG hXd E).1 hkT
    exact ⟨hu, hg, hmin⟩
  · rintro ⟨hu, hg, hmin⟩
    exact ⟨_, natZ_mem_N hG hS.toCohenHull _, _, injV_mem_N hG hS.toCohenHull _ _,
      (isLexEnumZ_eOf_iff hS.toCohenHull hG E (injV_mem_N hG hS.toCohenHull _ _)).2 ⟨rfl, rfl⟩,
      _, tmplE_mem_N hS hG hh hXd E, (pair_mem_TF_iff hS hG hXd E).2 rfl, hu, hg, hmin⟩

include hG hXd in
/-- `W` compares collapsed templates as `WellOrderingRel` compares the templates. -/
theorem pair_coll_mem_W_iff {k k' : ℕ} {τ τ' : S}
    (hτ : τ.1 ∈ tmplSet k (cohenData.oneName {Xd}))
    (hτ' : τ'.1 ∈ tmplSet k' (cohenData.oneName {Xd})) :
    ZFSet.pair (coll S τ).1 (coll S τ').1 ∈ (cohenLP S G h Xd E₀).W ↔
      WellOrderingRel τ.1 τ'.1 := by
  change _ ∈ valOf S G (wBName _) ↔ _
  rw [pair_mem_valOf_wBName hG (rho₀_mem hXd)]
  constructor
  · rintro ⟨x, y, -, -, hwo, hx, hy⟩
    rwa [← Hull.collapse_injective S hx, ← Hull.collapse_injective S hy]
  · exact fun hwo ↦ ⟨τ, τ', mem_resv_of_mem_tmplSet hτ, mem_resv_of_mem_tmplSet hτ', hwo, rfl, rfl⟩

/-- `τ` is the rank of `w` at level `E`: a hull template of `T_{|E|}` whose collapse is the
`W`-least template of `w`. -/
def IsRank (E : Finset ℕ) (w τ : ZFSet.{0}) : Prop :=
  ∃ hτ : τ ∈ S, τ ∈ tmplSet E.card (cohenData.oneName {Xd}) ∧
    RkZ (P := cohenLP S G h Xd E₀) hh (eOf S G E) w (coll S ⟨τ, hτ⟩).1

include hS hG hXd in
/-- Every `w ∈ Q_E[S_E]` has a rank (`WellOrderingRel` is well-founded). -/
theorem exists_isRank (E : Finset ℕ) {w : ZFSet.{0}}
    (hw : InSetZ (P := cohenLP S G h Xd E₀) hh (eOf S G E) w) :
    ∃ τ, IsRank hh (E₀ := E₀) (Xd := Xd) E w τ := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hTN := tmplE_mem_N hS hG hh hXd E
  obtain ⟨-, v, hvN, ⟨hv, k, -, t, htN, hlex, T, -, hkT, u, -, huT, hev⟩, hQ⟩ := hw
  obtain ⟨rfl, rfl⟩ := (isLexEnumZ_eOf_iff hS.toCohenHull hG E htN).1 hlex
  obtain rfl := (pair_mem_TF_iff hS hG hXd E).1 hkT
  let A : Set ZFSet.{0} := {x | ∃ σ : S, σ.1 = x ∧ σ.1 ∈ tmplSet E.card (cohenData.oneName {Xd}) ∧
    GoodZ (P := cohenLP S G h Xd E₀) hh (eOf S G E) (tE hS hG E) w (coll S σ).1}
  obtain ⟨σ, hσT, rfl⟩ := (mem_coll_tmplSet _ (rho₀_mem hXd)).1 huT
  obtain ⟨_, ⟨σ₀, rfl, hσ₀T, hgood⟩, hmin⟩ :=
    (WellOrderingRel.isWellOrder (α := ZFSet.{0})).wf.has_min A
      ⟨σ.1, σ, rfl, hσT, v, hvN, hv, hev, hQ⟩
  refine ⟨σ₀.1, σ₀.2, hσ₀T, (rkZ_iff hS hG hh hXd E _ _).2
    ⟨(mem_coll_tmplSet _ (rho₀_mem hXd)).2 ⟨σ₀, hσ₀T, rfl⟩, hgood, fun u' _ hu' hg' hW ↦ ?_⟩⟩
  obtain ⟨σ', hσ'T, rfl⟩ := (mem_coll_tmplSet _ (rho₀_mem hXd)).1 hu'
  exact hmin _ ⟨σ', rfl, hσ'T, hg'⟩ ((pair_coll_mem_W_iff hG hXd hσ'T hσ₀T).1 hW)

include hS hG hXd in
/-- The rank is unique. -/
theorem isRank_unique {E : Finset ℕ} {w τ τ' : ZFSet.{0}}
    (h₁ : IsRank hh (E₀ := E₀) (Xd := Xd) E w τ)
    (h₂ : IsRank hh (E₀ := E₀) (Xd := Xd) E w τ') : τ = τ' := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hTN := tmplE_mem_N hS hG hh hXd E
  obtain ⟨hτS, hτT, hr⟩ := h₁
  obtain ⟨hτS', hτT', hr'⟩ := h₂
  obtain ⟨hu, hg, hmin⟩ := (rkZ_iff hS hG hh hXd E _ _).1 hr
  obtain ⟨hu', hg', hmin'⟩ := (rkZ_iff hS hG hh hXd E _ _).1 hr'
  rcases trichotomous_of WellOrderingRel τ τ' with hlt | heq | hlt
  · exact absurd ((pair_coll_mem_W_iff hG hXd (τ := ⟨τ, hτS⟩) (τ' := ⟨τ', hτS'⟩) hτT hτT').2 hlt)
      (hmin' _ (hN.mem_trans hu hTN) hu hg)
  · exact heq
  · exact absurd ((pair_coll_mem_W_iff hG hXd (τ := ⟨τ', hτS'⟩) (τ' := ⟨τ, hτS⟩) hτT' hτT).2 hlt)
      (hmin _ (hN.mem_trans hu' hTN) hu' hg')

include hS hG hHd hHdv hE₀ hσ hXd hXdv in
/-- Different vectors have different ranks. -/
theorem isRank_inj (hd : Dense (aOf S G)) {E : Finset ℕ} (hE : E₀ ⊆ E) {w w' : Vec h}
    {τ : ZFSet.{0}} (h₁ : IsRank hh (E₀ := E₀) (Xd := Xd) E w.1 τ)
    (h₂ : IsRank hh (E₀ := E₀) (Xd := Xd) E w'.1 τ) : w = w' := by
  obtain ⟨hτS, -, hr⟩ := h₁
  obtain ⟨hτS', -, hr'⟩ := h₂
  obtain ⟨-, ⟨x, -, hx, hev, hQ⟩, -⟩ := (rkZ_iff hS hG hh hXd E _ _).1 hr
  obtain ⟨-, ⟨x', -, hx', hev', hQ'⟩, -⟩ := (rkZ_iff hS hG hh hXd E _ _).1 hr'
  obtain rfl := ev_functional hS.toCohenHull3 hG (rho₀_mem hXd) hev hev'
  have e1 := (isQZ_iff hS hG hh hHd hHdv hE₀ hσ hXd hXdv hd hE ⟨x, hx⟩ w).1 hQ
  have e2 := (isQZ_iff hS hG hh hHd hHdv hE₀ hσ hXd hXdv hd hE ⟨x, hx'⟩ w').1 hQ'
  exact embed_injective hh (e1.symm.trans e2)

include hS hG hXd in
/-- **The listing order is the rank order.** -/
theorem inRelZ_iff {E : Finset ℕ} {w w' τ τ' : ZFSet.{0}}
    (hw : InSetZ (P := cohenLP S G h Xd E₀) hh (eOf S G E) w)
    (hw' : InSetZ (P := cohenLP S G h Xd E₀) hh (eOf S G E) w')
    (h₁ : IsRank hh (E₀ := E₀) (Xd := Xd) E w τ) (h₂ : IsRank hh (E₀ := E₀) (Xd := Xd) E w' τ') :
    InRelZ (P := cohenLP S G h Xd E₀) hh (eOf S G E) w w' ↔ WellOrderingRel τ τ' := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hTN := tmplE_mem_N hS hG hh hXd E
  constructor
  · rintro ⟨-, -, u, -, u', -, hr, hr', hW⟩
    obtain ⟨hu, -⟩ := (rkZ_iff hS hG hh hXd E _ _).1 hr
    obtain ⟨hu', -⟩ := (rkZ_iff hS hG hh hXd E _ _).1 hr'
    obtain ⟨σ, hσT, rfl⟩ := (mem_coll_tmplSet _ (rho₀_mem hXd)).1 hu
    obtain ⟨σ', hσ'T, rfl⟩ := (mem_coll_tmplSet _ (rho₀_mem hXd)).1 hu'
    obtain rfl := isRank_unique hS hG hh hXd ⟨σ.2, hσT, hr⟩ h₁
    obtain rfl := isRank_unique hS hG hh hXd ⟨σ'.2, hσ'T, hr'⟩ h₂
    exact (pair_coll_mem_W_iff hG hXd hσT hσ'T).1 hW
  · intro hwo
    obtain ⟨hτS, hτT, hr⟩ := h₁
    obtain ⟨hτS', hτT', hr'⟩ := h₂
    exact ⟨hw, hw', _, hN.mem_trans ((rkZ_iff hS hG hh hXd E _ _).1 hr).1 hTN, _,
      hN.mem_trans ((rkZ_iff hS hG hh hXd E _ _).1 hr').1 hTN, hr, hr',
      (pair_coll_mem_W_iff hG hXd (τ := ⟨τ, hτS⟩) (τ' := ⟨τ', hτS'⟩) hτT hτT').2 hwo⟩

end OnbCohen.Hilbert
