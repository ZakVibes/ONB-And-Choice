import OnbCohen.HS.StageFam
import OnbCohen.HS.UListingDecode

/-!
# The uniform listing in the Holy–Schilhan model (Push H4e, Step 3d)

Stage-uniform analogue of `cohen_exists_listing`: using one fixed, stage-independent parameter
vector `uPs` in `modelNOf S G`, defines `uX`, `uR` (and `uXWhole`, `uRWhole` at a base stage)
and proves:

* `ndef_uListSet`, `ndef_uListRel`: `UListSet` and `UListRel` are `NDef (uPs …)` with the stage
  code `ordZ α` as a free variable.
* `hs_ulisting`: at every hull stage `α ≥ α₀`,
  `(𝔖 α).ListsFamAbove (uX … α) (uR … α)`.
* `ndef_uListSet0`, `ndef_uListRel0`, `hs_ulisting_base`: at the base stage `α₀`, adding the
  bottom level `E = ∅` via `UListSet0`/`UListRel0` (`ltSet α₀ ⊆ levSet α₀ {0}` and
  `levOrd α₀ {0}`) gives `(𝔖 α₀).ListsFam (uXWhole … α₀) (uRWhole … α₀)`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Hilbert

/-- A relation that embeds into a well-order is a well-order. -/
private theorem isWellOrder_of_inj {α β : Type*} (X : Set α) (R : α → α → Prop)
    (r : β → β → Prop) (hwo : IsWellOrder β r) (f : α → β)
    (hinj : ∀ x ∈ X, ∀ y ∈ X, f x = f y → x = y)
    (hR : ∀ x ∈ X, ∀ y ∈ X, R x y ↔ r (f x) (f y)) : IsWellOrder X fun x y ↦ R x y :=
  letI := hwo
  (⟨⟨fun x ↦ f x, fun x y h ↦ Subtype.ext (hinj x x.2 y y.2 h)⟩,
    fun {x y} ↦ (hR x x.2 y y.2).symm⟩ : (fun x y : X ↦ R x y) ↪r r).isWellOrder

/-! ### `NDef` theorems specialized to `uPs` -/

section NDefHS

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

theorem ndef_uListSet (hS : HSHull2 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Xd : S} (hXd1 : hsData.IsName Xd.1)
    (hXd2 : hsData.HS Xd.1) :
    NDef (uPs hS hG hh hXd1 hXd2) 3 fun v ↦
      UListSet (P := hsUP S G h Xd) hh (v 0) (v 1) (v 2) :=
  ndef_uListSet_gen (uParamsIn_hsUP hS hG hh hXd1 hXd2) isTransitive_modelNOf
    (insertClosed_modelNOfH hG)
    (empty_mem_of_omega_mem isTransitive_modelNOf (omega_mem_modelNOf hG hS.omega_mem)) hh

theorem ndef_uListRel (hS : HSHull2 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Xd : S} (hXd1 : hsData.IsName Xd.1)
    (hXd2 : hsData.HS Xd.1) :
    NDef (uPs hS hG hh hXd1 hXd2) 4 fun v ↦
      UListRel (P := hsUP S G h Xd) hh (v 0) (v 1) (v 2) (v 3) :=
  ndef_uListRel_gen (uParamsIn_hsUP hS hG hh hXd1 hXd2) isTransitive_modelNOf
    (insertClosed_modelNOfH hG)
    (empty_mem_of_omega_mem isTransitive_modelNOf (omega_mem_modelNOf hG hS.omega_mem)) hh

theorem ndef_uListSet0 (hS : HSHull2 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Xd : S} (hXd1 : hsData.IsName Xd.1)
    (hXd2 : hsData.HS Xd.1) :
    NDef (uPs hS hG hh hXd1 hXd2) 2 fun v ↦
      UListSet0 (P := hsUP S G h Xd) hh (v 0) (v 1) :=
  ndef_uListSet0_gen (uParamsIn_hsUP hS hG hh hXd1 hXd2) isTransitive_modelNOf
    (insertClosed_modelNOfH hG)
    (empty_mem_of_omega_mem isTransitive_modelNOf (omega_mem_modelNOf hG hS.omega_mem)) hh

theorem ndef_uListRel0 (hS : HSHull2 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Xd : S} (hXd1 : hsData.IsName Xd.1)
    (hXd2 : hsData.HS Xd.1) :
    NDef (uPs hS hG hh hXd1 hXd2) 4 fun v ↦
      UListRel0 (P := hsUP S G h Xd) hh (v 0) (v 1) (v 2) (v 3) :=
  ndef_uListRel0_gen (uParamsIn_hsUP hS hG hh hXd1 hXd2) isTransitive_modelNOf
    (insertClosed_modelNOfH hG)
    (empty_mem_of_omega_mem isTransitive_modelNOf (omega_mem_modelNOf hG hS.omega_mem)) hh

end NDefHS

/-! ### Completion-level families `uX`, `uR` and well-order proofs -/

section UListing

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- The listed set at stage `α` and level `E`, in `HilbCompletion`. -/
def uX {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) (Xd : S) (α : Stage) (E : Finset ℕ) :
    Set (HilbCompletion (modelNOf S G) h hh) :=
  {v | ∃ y : Vec h, v = embed hh y ∧
    UListSet (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E) y.1}

/-- The listed well-order at stage `α` and level `E`, in `HilbCompletion`. -/
def uR {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) (Xd : S) (α : Stage) (E : Finset ℕ)
    (u v : HilbCompletion (modelNOf S G) h hh) : Prop :=
  ∃ y z : Vec h, u = embed hh y ∧ v = embed hh z ∧
    UListRel (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E) y.1 z.1

/-- Bottom-level listed set at stage `α`, in `HilbCompletion`. -/
def uX0 {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) (Xd : S) (α : Stage) :
    Set (HilbCompletion (modelNOf S G) h hh) :=
  {v | ∃ y : Vec h, v = embed hh y ∧ UListSet0 (P := hsUP S G h Xd) hh (ordZ α) y.1}

/-- Bottom-level listed well-order at stage `α` (using `levOrd α {0}`), in `HilbCompletion`. -/
def uR0 {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) (Xd : S) (α : Stage)
    (u v : HilbCompletion (modelNOf S G) h hh) : Prop :=
  ∃ y z : Vec h, u = embed hh y ∧ v = embed hh z ∧
    UListRel0 (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α {0}) y.1 z.1

/-- Whole-stage listed set family at stage `α` (`uX0` at `∅`, `uX` at `E ≠ ∅`). -/
def uXWhole {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) (Xd : S) (α : Stage)
    (E : Finset ℕ) : Set (HilbCompletion (modelNOf S G) h hh) :=
  if E = ∅ then uX0 hh Xd α else uX hh Xd α E

/-- Whole-stage listed order family at stage `α` (`uR0` at `∅`, `uR` at `E ≠ ∅`). -/
def uRWhole {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) (Xd : S) (α : Stage)
    (E : Finset ℕ) (u v : HilbCompletion (modelNOf S G) h hh) : Prop :=
  if E = ∅ then uR0 hh Xd α u v else uR hh Xd α E u v

variable (hS : HSHull2 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
  (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}}
  (hHd : Hd ∈ S ∧ hsData.IsName Hd ∧ hsData.HS Hd) (hHdv : hval S G Hd = h)
  (hσ : IsSigmaHilbN (modelNOf S G) h) {Xd : S}
  (hXd1 : hsData.IsName Xd.1) (hXd2 : hsData.HS Xd.1) (hXdv : hval S G Xd.1 = ipsX h)

section StageWO

variable {α : Stage} (hα : StIn S α)
  (hE₀ : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ ((∅ : Finset ℕ) : Set ℕ))) ≤
    hsData.sym Hd)

include hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv in
/-- Every `x ∈ Q_{α,E}[S_{α,E}]` (`E ≠ ∅`) has a `levOrd`-least preimage in `levSet`. -/
theorem exists_uMinPre {E : Finset ℕ} (hE : E.Nonempty) {x : ZFSet.{0}}
    (hx : UListSet (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E) x) :
    ∃ u : {z : ZFSet.{0} // z ∈ levSet S G Xd α E},
      UMinPre (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E) x u.1 := by
  have hwo := levOrd_isWellOrder hS.toHSHull hG hXd1 hXd2 hα E
  obtain ⟨-, v, -, hvS, hvQ⟩ := hx
  have hvL : v ∈ levSet S G Xd α E :=
    (uInSZ_nonempty_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv hE v).1 hvS
  let A : Set {z : ZFSet.{0} // z ∈ levSet S G Xd α E} :=
    {u | UIsQZ (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E) u.1 x}
  obtain ⟨u₀, hu₀Q, hu₀min⟩ := hwo.wf.has_min A ⟨⟨v, hvL⟩, hvQ⟩
  refine ⟨u₀,
    (uInSZ_nonempty_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv hE u₀.1).2 u₀.2,
    hu₀Q, levOrd S G Xd α E, levOrd_mem_modelNOf hS.toHSHull hG hXd1 hXd2 hα E,
    (pair_mem_levOrdFam_iff hS.toHSHull hG hα E).2 rfl, fun u' _ hu'S hu'Q ↦ ?_⟩
  have hu'L := (uInSZ_nonempty_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv hE u').1 hu'S
  exact hu₀min ⟨u', hu'L⟩ hu'Q

include hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv in
/-- The `levOrd`-least preimage is unique. -/
theorem uMinPre_unique {E : Finset ℕ} (hE : E.Nonempty) {x u u' : ZFSet.{0}}
    (h1 : UMinPre (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E) x u)
    (h2 : UMinPre (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E) x u') : u = u' := by
  have hwo := levOrd_isWellOrder hS.toHSHull hG hXd1 hXd2 hα E
  have hN := isTransitive_modelNOf (S := S) (G := G)
  obtain ⟨huS, huQ, r1, -, hr1, hmin1⟩ := h1
  obtain ⟨hu'S, hu'Q, r2, -, hr2, hmin2⟩ := h2
  obtain rfl := (pair_mem_levOrdFam_iff hS.toHSHull hG hα E).1 hr1
  obtain rfl := (pair_mem_levOrdFam_iff hS.toHSHull hG hα E).1 hr2
  have huL := (uInSZ_nonempty_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv hE u).1 huS
  have hu'L := (uInSZ_nonempty_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv hE u').1 hu'S
  have huN : u ∈ modelNOf S G := hN.mem_trans (hXdv ▸ levSet_subset huL) (hh.ipsX_mem_N hN)
  have hu'N : u' ∈ modelNOf S G :=
    hN.mem_trans (hXdv ▸ levSet_subset hu'L) (hh.ipsX_mem_N hN)
  exact congrArg Subtype.val
    (hwo.trichotomous ⟨u, huL⟩ ⟨u', hu'L⟩ (hmin2 u huN huS huQ) (hmin1 u' hu'N hu'S hu'Q))

include hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv in
/-- Distinct vectors in `Q_{α,E}[S_{α,E}]` have distinct least preimages. -/
theorem uMinPre_inj {E : Finset ℕ} {x y : Vec h} {u : ZFSet.{0}}
    (h1 : UMinPre (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E) x.1 u)
    (h2 : UMinPre (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E) y.1 u) : x = y := by
  have huX : u ∈ ipsX h := h1.1.1
  have e1 := (uIsQZ_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv E ⟨u, huX⟩ x).1 h1.2.1
  have e2 := (uIsQZ_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv E ⟨u, huX⟩ y).1 h2.2.1
  exact embed_injective hh (e1.symm.trans e2)

include hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv in
/-- `UListRel` compares the `levOrd`-least preimages in `levOrd S G Xd α E`. -/
theorem uListRel_iff {E : Finset ℕ} (hE : E.Nonempty) {x y : ZFSet.{0}}
    {u v : {z : ZFSet.{0} // z ∈ levSet S G Xd α E}}
    (hx : UListSet (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E) x)
    (hy : UListSet (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E) y)
    (hu : UMinPre (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E) x u.1)
    (hv : UMinPre (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E) y v.1) :
    UListRel (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E) x y ↔
      ZFSet.pair u.1 v.1 ∈ levOrd S G Xd α E := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  constructor
  · rintro ⟨-, -, r, -, hr, u', -, v', -, hu', hv', huv⟩
    obtain rfl := (pair_mem_levOrdFam_iff hS.toHSHull hG hα E).1 hr
    obtain rfl := uMinPre_unique hS hG hh hHd hHdv hσ hXd1 hXd2 hXdv hα hE₀ hE hu' hu
    obtain rfl := uMinPre_unique hS hG hh hHd hHdv hσ hXd1 hXd2 hXdv hα hE₀ hE hv' hv
    exact huv
  · intro hord
    have huN : u.1 ∈ modelNOf S G := hN.mem_trans (hXdv ▸ levSet_subset u.2) (hh.ipsX_mem_N hN)
    have hvN : v.1 ∈ modelNOf S G := hN.mem_trans (hXdv ▸ levSet_subset v.2) (hh.ipsX_mem_N hN)
    exact ⟨hx, hy, levOrd S G Xd α E, levOrd_mem_modelNOf hS.toHSHull hG hXd1 hXd2 hα E,
      (pair_mem_levOrdFam_iff hS.toHSHull hG hα E).2 rfl, u.1, huN, v.1, hvN, hu, hv, hord⟩

/-- `ltSet α ⊆ levSet α {0}`: every vector with support `< α` has support `{α} × {0}`. -/
theorem ltSet_subset_levSet_singleton (hS' : HSHull S) (hG' : IsGenericM S G)
    (Xd' : S) {α' : Stage} (hα' : StIn S α') :
    ltSet S G Xd' α' ⊆ levSet S G Xd' α' {0} := by
  intro y hy
  have hyH : y ∈ hval S G Xd'.1 := ltSet_subset hy
  have hlow : HasSupp S G (lowLabels α') y :=
    (hasSupp_lowLabels_iff_mem_ltSet hS' hG' hα' hyH).2 hy
  have hsupp : HasSupp S G (({α'} : Set Stage) ×ˢ (({0} : Finset ℕ) : Set ℕ)) y :=
    (hasSupp_low_union_iff hS' hG' hα' (Finset.singleton_nonempty 0)).1
      (hlow.mono Set.subset_union_left)
  exact mem_levSet.2 ⟨hyH, hsupp⟩

include hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv in
/-- Every `x ∈ Q_{α,∅}[S_{α,∅}]` has a `levOrd α {0}`-least preimage in `ltSet α`. -/
theorem exists_uMinPre0 {x : ZFSet.{0}}
    (hx : UListSet0 (P := hsUP S G h Xd) hh (ordZ α) x) :
    ∃ u : {z : ZFSet.{0} // z ∈ levSet S G Xd α {0}},
      UMinPre0 (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α {0}) x u.1 := by
  have hwo := levOrd_isWellOrder hS.toHSHull hG hXd1 hXd2 hα {0}
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have h0 : (∅ : ZFSet.{0}) ∈ modelNOf S G :=
    empty_mem_of_omega_mem hN (omega_mem_modelNOf hG hS.omega_mem)
  obtain ⟨e, heN, hem, -, v, -, hvS, hvQ⟩ := hx
  obtain rfl := (uIsEmptyZ_iff_eq_empty hN heN).1 hem
  have hvlt : v ∈ ltSet S G Xd α :=
    (uInSZ_empty_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv v).1 hvS
  have hvL : v ∈ levSet S G Xd α {0} :=
    ltSet_subset_levSet_singleton hS.toHSHull hG Xd hα hvlt
  let A : Set {z : ZFSet.{0} // z ∈ levSet S G Xd α {0}} :=
    {u | UInSZ (modelNOf S G) (hsUP S G h Xd) (ordZ α) ∅ u.1 ∧
      UIsQZ (P := hsUP S G h Xd) hh (ordZ α) ∅ u.1 x}
  obtain ⟨u₀, ⟨hu₀S, hu₀Q⟩, hu₀min⟩ := hwo.wf.has_min A ⟨⟨v, hvL⟩, hvS, hvQ⟩
  refine ⟨u₀, ∅, h0, (uIsEmptyZ_iff_eq_empty hN h0).2 rfl, hu₀S, hu₀Q,
    levOrd S G Xd α {0}, levOrd_mem_modelNOf hS.toHSHull hG hXd1 hXd2 hα {0},
    (pair_mem_levOrdFam_iff hS.toHSHull hG hα {0}).2 rfl, fun u' _ hu'S hu'Q ↦ ?_⟩
  have hu'lt := (uInSZ_empty_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv u').1 hu'S
  have hu'L := ltSet_subset_levSet_singleton hS.toHSHull hG Xd hα hu'lt
  exact hu₀min ⟨u', hu'L⟩ ⟨hu'S, hu'Q⟩

include hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv in
theorem uMinPre0_unique {x u u' : ZFSet.{0}}
    (h1 : UMinPre0 (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α {0}) x u)
    (h2 : UMinPre0 (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α {0}) x u') : u = u' := by
  have hwo := levOrd_isWellOrder hS.toHSHull hG hXd1 hXd2 hα {0}
  have hN := isTransitive_modelNOf (S := S) (G := G)
  obtain ⟨e1, he1N, hem1, huS, huQ, r1, -, hr1, hmin1⟩ := h1
  obtain ⟨e2, he2N, hem2, hu'S, hu'Q, r2, -, hr2, hmin2⟩ := h2
  obtain rfl := (uIsEmptyZ_iff_eq_empty hN he1N).1 hem1
  obtain rfl := (uIsEmptyZ_iff_eq_empty hN he2N).1 hem2
  obtain rfl := (pair_mem_levOrdFam_iff hS.toHSHull hG hα {0}).1 hr1
  obtain rfl := (pair_mem_levOrdFam_iff hS.toHSHull hG hα {0}).1 hr2
  have hult := (uInSZ_empty_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv u).1 huS
  have hu'lt := (uInSZ_empty_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv u').1 hu'S
  have huL := ltSet_subset_levSet_singleton hS.toHSHull hG Xd hα hult
  have hu'L := ltSet_subset_levSet_singleton hS.toHSHull hG Xd hα hu'lt
  have huN : u ∈ modelNOf S G := hN.mem_trans (hXdv ▸ levSet_subset huL) (hh.ipsX_mem_N hN)
  have hu'N : u' ∈ modelNOf S G :=
    hN.mem_trans (hXdv ▸ levSet_subset hu'L) (hh.ipsX_mem_N hN)
  exact congrArg Subtype.val
    (hwo.trichotomous ⟨u, huL⟩ ⟨u', hu'L⟩ (hmin2 u huN huS huQ) (hmin1 u' hu'N hu'S hu'Q))

include hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv in
theorem uMinPre0_inj {x y : Vec h} {u : ZFSet.{0}}
    (h1 : UMinPre0 (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α {0}) x.1 u)
    (h2 : UMinPre0 (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α {0}) y.1 u) : x = y := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  obtain ⟨e1, he1N, hem1, huS1, hQ1, -⟩ := h1
  obtain ⟨e2, he2N, hem2, -, hQ2, -⟩ := h2
  obtain rfl := (uIsEmptyZ_iff_eq_empty hN he1N).1 hem1
  obtain rfl := (uIsEmptyZ_iff_eq_empty hN he2N).1 hem2
  have huX : u ∈ ipsX h := huS1.1
  rw [← cSetV_empty (S := S) (G := G) (α := α)] at hQ1 hQ2
  have e1 := (uIsQZ_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv ∅ ⟨u, huX⟩ x).1 hQ1
  have e2 := (uIsQZ_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv ∅ ⟨u, huX⟩ y).1 hQ2
  exact embed_injective hh (e1.symm.trans e2)

include hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv in
theorem uListRel0_iff {x y : ZFSet.{0}}
    {u v : {z : ZFSet.{0} // z ∈ levSet S G Xd α {0}}}
    (hx : UListSet0 (P := hsUP S G h Xd) hh (ordZ α) x)
    (hy : UListSet0 (P := hsUP S G h Xd) hh (ordZ α) y)
    (hu : UMinPre0 (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α {0}) x u.1)
    (hv : UMinPre0 (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α {0}) y v.1) :
    UListRel0 (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α {0}) x y ↔
      ZFSet.pair u.1 v.1 ∈ levOrd S G Xd α {0} := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  constructor
  · rintro ⟨-, -, r, -, hr, u', -, v', -, hu', hv', huv⟩
    obtain rfl := (pair_mem_levOrdFam_iff hS.toHSHull hG hα {0}).1 hr
    obtain rfl := uMinPre0_unique hS hG hh hHd hHdv hσ hXd1 hXd2 hXdv hα hE₀ hu' hu
    obtain rfl := uMinPre0_unique hS hG hh hHd hHdv hσ hXd1 hXd2 hXdv hα hE₀ hv' hv
    exact huv
  · intro hord
    have huN : u.1 ∈ modelNOf S G := hN.mem_trans (hXdv ▸ levSet_subset u.2) (hh.ipsX_mem_N hN)
    have hvN : v.1 ∈ modelNOf S G := hN.mem_trans (hXdv ▸ levSet_subset v.2) (hh.ipsX_mem_N hN)
    exact ⟨hx, hy, levOrd S G Xd α {0}, levOrd_mem_modelNOf hS.toHSHull hG hXd1 hXd2 hα {0},
      (pair_mem_levOrdFam_iff hS.toHSHull hG hα {0}).2 rfl, u.1, huN, v.1, hvN, hu, hv, hord⟩

include hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv in
/-- Listing at a single nonempty level `E` of stage `α`. -/
theorem hs_ulisting_level {E : Finset ℕ} (hE : E.Nonempty) :
    uX hh Xd α E =
      (hsSystem hS hG hα hh hHd hHdv (E₀ := ∅) hE₀ hσ).Q E ''
        (hsSystem hS hG hα hh hHd hHdv (E₀ := ∅) hE₀ hσ).S E ∧
    IsWellOrder (uX hh Xd α E) fun x y ↦ uR hh Xd α E x y := by
  let 𝔖 := hsSystem hS hG hα hh hHd hHdv (E₀ := ∅) hE₀ hσ
  have hset := uListSet_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv E
  refine ⟨?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨y, rfl, hy⟩
      exact (hset y).1 hy
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨y, hy⟩ := 𝔖.S_subset_inN E (𝔖.Q_apply_mem_S (Finset.empty_subset E) hv)
      refine ⟨y, hy.symm, (hset y).2 ?_⟩
      rw [hy]
      exact ⟨v, hv, rfl⟩
  · classical
    have hwo := levOrd_isWellOrder hS.toHSHull hG hXd1 hXd2 hα E
    let L := {z : ZFSet.{0} // z ∈ levSet S G Xd α E}
    have hneL : Nonempty L ∨ uX hh Xd α E = ∅ := by
      by_cases hne : (uX hh Xd α E).Nonempty
      · obtain ⟨x, y, -, hy⟩ := hne
        obtain ⟨u, -⟩ := exists_uMinPre hS hG hh hHd hHdv hσ hXd1 hXd2 hXdv hα hE₀ hE hy
        exact Or.inl ⟨u⟩
      · exact Or.inr (Set.not_nonempty_iff_eq_empty.1 hne)
    rcases hneL with ⟨⟨uDef⟩⟩ | hempty
    · let rk : HilbCompletion (modelNOf S G) h hh → L := fun x ↦
        if hx : ∃ u : L, ∃ y : Vec h, embed hh y = x ∧
            UMinPre (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E) y.1 u.1
        then hx.choose else uDef
      have hrk : ∀ y : Vec h, UListSet (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E) y.1 →
          UMinPre (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E) y.1 (rk (embed hh y)).1 := by
        intro y hy
        obtain ⟨u, hu⟩ := exists_uMinPre hS hG hh hHd hHdv hσ hXd1 hXd2 hXdv hα hE₀ hE hy
        have hx : ∃ u : L, ∃ y' : Vec h, embed hh y' = embed hh y ∧
            UMinPre (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α E) y'.1 u.1 :=
          ⟨u, y, rfl, hu⟩
        simp only [rk, dite_eq_left hx]
        obtain ⟨y', hy', hmin⟩ := hx.choose_spec
        rwa [embed_injective hh hy'] at hmin
      refine isWellOrder_of_inj (uX hh Xd α E) (uR hh Xd α E)
        (fun a b : L ↦ ZFSet.pair a.1 b.1 ∈ levOrd S G Xd α E) hwo rk
        (fun x hx x' hx' hxx' ↦ ?_) (fun x hx x' hx' ↦ ?_)
      · obtain ⟨y, rfl, hy⟩ := hx
        obtain ⟨y', rfl, hy'⟩ := hx'
        have h2 := hrk y' hy'
        rw [← hxx'] at h2
        rw [uMinPre_inj hS hG hh hHd hHdv hσ hXd1 hXd2 hXdv hα hE₀ (hrk y hy) h2]
      · obtain ⟨y, rfl, hy⟩ := hx
        obtain ⟨y', rfl, hy'⟩ := hx'
        rw [← uListRel_iff hS hG hh hHd hHdv hσ hXd1 hXd2 hXdv hα hE₀ hE hy hy'
          (hrk y hy) (hrk y' hy')]
        constructor
        · rintro ⟨a, b, ha, hb, hrel⟩
          rw [embed_injective hh ha, embed_injective hh hb]
          exact hrel
        · exact fun hrel ↦ ⟨y, y', rfl, rfl, hrel⟩
    · rw [hempty]
      refine isWellOrder_of_inj ∅ (uR hh Xd α E) ((· < ·) : ℕ → ℕ → Prop) inferInstance
        (fun _ ↦ 0) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)

include hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv in
/-- Listing at the bottom level `E = ∅` of stage `α` (using `levOrd α {0}`). -/
theorem hs_ulisting_empty :
    uX0 hh Xd α =
      (hsSystem hS hG hα hh hHd hHdv (E₀ := ∅) hE₀ hσ).Q ∅ ''
        (hsSystem hS hG hα hh hHd hHdv (E₀ := ∅) hE₀ hσ).S ∅ ∧
    IsWellOrder (uX0 hh Xd α) fun x y ↦ uR0 hh Xd α x y := by
  let 𝔖 := hsSystem hS hG hα hh hHd hHdv (E₀ := ∅) hE₀ hσ
  have hset := uListSet0_iff hS hG hα hh hHd hHdv hE₀ hσ hXd1 hXd2 hXdv
  refine ⟨?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨y, rfl, hy⟩
      exact (hset y).1 hy
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨y, hy⟩ := 𝔖.S_subset_inN ∅ (𝔖.Q_apply_mem_S (Finset.empty_subset ∅) hv)
      refine ⟨y, hy.symm, (hset y).2 ?_⟩
      rw [hy]
      exact ⟨v, hv, rfl⟩
  · classical
    have hwo := levOrd_isWellOrder hS.toHSHull hG hXd1 hXd2 hα {0}
    let L := {z : ZFSet.{0} // z ∈ levSet S G Xd α {0}}
    have hneL : Nonempty L ∨ uX0 hh Xd α = ∅ := by
      by_cases hne : (uX0 hh Xd α).Nonempty
      · obtain ⟨x, y, -, hy⟩ := hne
        obtain ⟨u, -⟩ := exists_uMinPre0 hS hG hh hHd hHdv hσ hXd1 hXd2 hXdv hα hE₀ hy
        exact Or.inl ⟨u⟩
      · exact Or.inr (Set.not_nonempty_iff_eq_empty.1 hne)
    rcases hneL with ⟨⟨uDef⟩⟩ | hempty
    · let rk : HilbCompletion (modelNOf S G) h hh → L := fun x ↦
        if hx : ∃ u : L, ∃ y : Vec h, embed hh y = x ∧
            UMinPre0 (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α {0}) y.1 u.1
        then hx.choose else uDef
      have hrk : ∀ y : Vec h, UListSet0 (P := hsUP S G h Xd) hh (ordZ α) y.1 →
          UMinPre0 (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α {0}) y.1
            (rk (embed hh y)).1 := by
        intro y hy
        obtain ⟨u, hu⟩ := exists_uMinPre0 hS hG hh hHd hHdv hσ hXd1 hXd2 hXdv hα hE₀ hy
        have hx : ∃ u : L, ∃ y' : Vec h, embed hh y' = embed hh y ∧
            UMinPre0 (P := hsUP S G h Xd) hh (ordZ α) (cSetV S G α {0}) y'.1 u.1 :=
          ⟨u, y, rfl, hu⟩
        simp only [rk, dite_eq_left hx]
        obtain ⟨y', hy', hmin⟩ := hx.choose_spec
        rwa [embed_injective hh hy'] at hmin
      refine isWellOrder_of_inj (uX0 hh Xd α) (uR0 hh Xd α)
        (fun a b : L ↦ ZFSet.pair a.1 b.1 ∈ levOrd S G Xd α {0}) hwo rk
        (fun x hx x' hx' hxx' ↦ ?_) (fun x hx x' hx' ↦ ?_)
      · obtain ⟨y, rfl, hy⟩ := hx
        obtain ⟨y', rfl, hy'⟩ := hx'
        have h2 := hrk y' hy'
        rw [← hxx'] at h2
        rw [uMinPre0_inj hS hG hh hHd hHdv hσ hXd1 hXd2 hXdv hα hE₀ (hrk y hy) h2]
      · obtain ⟨y, rfl, hy⟩ := hx
        obtain ⟨y', rfl, hy'⟩ := hx'
        rw [← uListRel0_iff hS hG hh hHd hHdv hσ hXd1 hXd2 hXdv hα hE₀ hy hy'
          (hrk y hy) (hrk y' hy')]
        constructor
        · rintro ⟨a, b, ha, hb, hrel⟩
          rw [embed_injective hh ha, embed_injective hh hb]
          exact hrel
        · exact fun hrel ↦ ⟨y, y', rfl, rfl, hrel⟩
    · rw [hempty]
      refine isWellOrder_of_inj ∅ (uR0 hh Xd α) ((· < ·) : ℕ → ℕ → Prop) inferInstance
        (fun _ ↦ 0) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)

end StageWO

/-! ### Main theorems: `hs_ulisting` and `hs_ulisting_base` -/

include hS hG hh hHd hHdv hσ hXd1 hXd2 hXdv in
/-- **The uniform listing (A3 at every stage `α ≥ α₀`, levels above `∅`).** -/
theorem hs_ulisting {α₀ : Stage} (_hα₀ : StIn S α₀) (hlow : LowFix α₀ Hd)
    {α : Stage} (hα : StIn S α) (hle : α₀ ≤ α) :
    (hsSystem hS hG hα hh hHd hHdv (E₀ := ∅)
        (fix_le_sym_of_lowFix_le hlow hle) hσ).ListsFamAbove
      (uX hh Xd α) (uR hh Xd α) := by
  intro E hE
  have hne : E.Nonempty := Finset.nonempty_iff_ne_empty.2 hE.ne.symm
  exact hs_ulisting_level hS hG hh hHd hHdv hσ hXd1 hXd2 hXdv hα
    (fix_le_sym_of_lowFix_le hlow hle) hne

include hS hG hh hHd hHdv hσ hXd1 hXd2 hXdv in
/-- **Whole-stage listing at the base stage `α₀`** (all levels `E ⊇ ∅`, using
`levOrd α₀ {0}` for the bottom level `E = ∅`). -/
theorem hs_ulisting_base {α₀ : Stage} (hα₀ : StIn S α₀) (hlow : LowFix α₀ Hd) :
    (hsSystem hS hG hα₀ hh hHd hHdv (E₀ := ∅)
        (fix_le_sym_of_lowFix_le hlow le_rfl) hσ).ListsFam
      (uXWhole hh Xd α₀) (uRWhole hh Xd α₀) := by
  intro E _
  rcases E.eq_empty_or_nonempty with rfl | hne
  · have h1 : uXWhole hh Xd α₀ ∅ = uX0 hh Xd α₀ := by simp [uXWhole]
    have h2 : uRWhole hh Xd α₀ ∅ = uR0 hh Xd α₀ := by funext _ _; simp [uRWhole]
    rw [h1, h2]
    exact hs_ulisting_empty hS hG hh hHd hHdv hσ hXd1 hXd2 hXdv hα₀
      (fix_le_sym_of_lowFix_le hlow le_rfl)
  · have h1 : uXWhole hh Xd α₀ E = uX hh Xd α₀ E := by simp [uXWhole, hne.ne_empty]
    have h2 : uRWhole hh Xd α₀ E = uR hh Xd α₀ E := by
      funext _ _; simp [uRWhole, hne.ne_empty]
    rw [h1, h2]
    exact hs_ulisting_level hS hG hh hHd hHdv hσ hXd1 hXd2 hXdv hα₀
      (fix_le_sym_of_lowFix_le hlow le_rfl) hne

end UListing

end OnbCohen.HS
