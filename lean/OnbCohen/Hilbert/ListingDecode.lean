import OnbCohen.Hilbert.ListingLex
import OnbCohen.Hilbert.ListingQ

/-!
# Decoding the listing formulas at `e_E` (Stage 4, Push 28b, item 2e)

The parameters of Cohen's `N` (`cohenLP`): `h`, `A = Ȧ^G`, `Ev = (evDot ρ₀)^G`,
`TF = (tmplFamName ρ₀)^G`, `W = (wBName ρ₀)^G` and `e₀ = e_{E₀}`, with the cutoff
`ρ₀ = oneName {Ẋ}` (`Ẋ` a name of `ipsX h`). At `e = e_E` (`E₀ ⊆ E`, `Dense a`), for vectors
`y, z, v, w` of `h`:
* `inSZ_iff`: `InSZ e y ↔ j y ∈ S_E` (Lemma ev(c), `mem_level_iff_exists_ev_lexEnum`);
* `inLZ_iff`: `InLZ e z ↔ j z ∈ L_E`; `orthZ_iff`: `OrthZ y z ↔ ⟨j y, j z⟩ = 0`;
* `inMZ_iff`: `InMZ e z ↔ Q_E (j z) = j z` (Lemma Q (a));
* `isQZ_iff`: `IsQZ e v w ↔ Q_E (j v) = j w` (`Q_eq_iff_of_inN`);
* `inSetZ_iff`: `InSetZ e w ↔ j w ∈ Q_E[S_E]`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen CohenAct

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

variable (S G) in
/-- **The parameters of the listing formulas for Cohen's `N`.** -/
noncomputable def cohenLP (h Xd : ZFSet.{0}) (E₀ : Finset ℕ) : LP where
  h := h
  A := val (GzOf S G) bigA
  Ev := valOf S G (evDot (cohenData.oneName {Xd}))
  TF := valOf S G (tmplFamName (cohenData.oneName {Xd}))
  W := valOf S G (wBName (cohenData.oneName {Xd}))
  e₀ := eOf S G E₀

omit [Countable S] in
theorem rho₀_mem {Xd : ZFSet.{0}} (hXd : HSin S Xd) : cohenData.oneName {Xd} ∈ S :=
  oneName_mem_hull S (Hull.singleton_mem S hXd.1)

theorem valOf_mem_N_of_hsin {σ : ZFSet.{0}} (hσ : HSin S σ) : valOf S G σ ∈ modelNOf S G := by
  rw [valOf_of_mem hσ.1]
  exact val_coll_mem_modelNOf hσ.2.1 hσ.2.2

theorem paramsIn_cohenLP (hS : CohenHull4 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Xd : ZFSet.{0}} (hXd : HSin S Xd) (E₀ : Finset ℕ) :
    ParamsIn (modelNOf S G) (cohenLP S G h Xd E₀) where
  h := hh.mem_N
  om := omega_mem_modelNOf hG hS.omega_mem
  dP := by
    have := val_coll_mem_modelNOf (S := S) (G := G)
      (τ := ⟨cohenData.chk distPar, chk_mem_hull S (hS.fmlParams_mem _ mem_fmlParams_distPar)⟩)
      (cohenData.isName_check _) (cohenData.hs_check _)
    rwa [val_coll_chk_fmlParam hS hG mem_fmlParams_distPar] at this
  A := val_bigA_mem_modelNOf hS.toCohenHull
  Ev := valOf_evDot_mem_modelNOf hS.toCohenHull3 (rho₀_mem hXd)
  TF := valOf_mem_N_of_hsin (hsin_tmplFamName hS.omega_mem (rho₀_mem hXd))
  W := valOf_mem_N_of_hsin (hsin_wBName (rho₀_mem hXd))
  e₀ := eOf_mem_N hG hS.toCohenHull E₀

/-- Equal coded inner products are equal decoded inner products. -/
theorem IsIPS.vip_eq_iff {N h : ZFSet.{0}} (hh : IsIPS N h) {x y y' : ZFSet.{0}}
    (hx : x ∈ ipsX h) (hy : y ∈ ipsX h) (hy' : y' ∈ ipsX h) :
    vip h x y = vip h x y' ↔ decIp h x y = decIp h x y' :=
  ⟨fun e ↦ by rw [decIp, decIp, e], fun e ↦
    decC_injective (mem_CN.1 (hh.vip_mem hx hy)) (mem_CN.1 (hh.vip_mem hx hy')) e⟩

theorem orthZ_iff {N : ZFSet.{0}} {P : LP} (hh : IsIPS N P.h) (y z : Vec P.h) :
    OrthZ P y.1 z.1 ↔ inner ℂ (embed hh y) (embed hh z) = 0 := by
  rw [inner_embed, OrthZ, hh.vip_eq_iff y.2 z.2 hh.vzero_mem, hh.ip_zero_right y.2]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨y.2, z.2, h⟩⟩

theorem sameIpZ_iff {N : ZFSet.{0}} {P : LP} (hh : IsIPS N P.h) (v w z : Vec P.h) :
    SameIpZ P v.1 w.1 z.1 ↔
      inner ℂ (embed hh z) (embed hh v) = inner ℂ (embed hh z) (embed hh w) := by
  rw [inner_embed, inner_embed, SameIpZ, hh.vip_eq_iff z.2 v.2 w.2]
  exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨z.2, v.2, w.2, h⟩⟩

theorem mem_eOf_sdiff (hS : CohenHull S) (hG : IsGenericM S G) {E : Finset ℕ} {n : ℕ}
    {x : ZFSet.{0}} : x ∈ eOf S G (E \ {n}) ↔ x ∈ eOf S G E ∧ x ≠ aV S G n := by
  simp only [mem_eOf, Finset.mem_sdiff, Finset.mem_singleton]
  constructor
  · rintro ⟨m, ⟨hm, hmn⟩, rfl⟩
    exact ⟨⟨m, hm, rfl⟩, fun h ↦ hmn (aV_injective hS hG h)⟩
  · rintro ⟨⟨m, hm, rfl⟩, hne⟩
    exact ⟨m, ⟨hm, fun h ↦ hne (h ▸ rfl)⟩, rfl⟩

theorem erasedZ_eOf_iff (hS : CohenHull S) (hG : IsGenericM S G) {E : Finset ℕ} {n : ℕ}
    {e' : ZFSet.{0}} (he' : e' ∈ modelNOf S G) :
    ErasedZ (modelNOf S G) (eOf S G E) (aV S G n) e' ↔ e' = eOf S G (E \ {n}) := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  constructor
  · intro h
    ext x
    rw [mem_eOf_sdiff hS hG]
    constructor
    · exact fun hx ↦ (h x (hN.mem_trans hx he')).1 hx
    · intro hx
      exact (h x (hN.mem_trans hx.1 (eOf_mem_N hG hS E))).2 hx
  · rintro rfl x _
    exact mem_eOf_sdiff hS hG

section Decode

variable (hS : CohenHull4 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
  (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}} (hHd : HSin S Hd)
  (hHdv : val (GzOf S G) (coll S ⟨Hd, hHd.1⟩).1 = h) {E₀ : Finset ℕ}
  (hE₀ : fix E₀ ≤ cohenData.sym Hd) (hσ : IsSigmaHilbN (modelNOf S G) h) {Xd : ZFSet.{0}}
  (hXd : HSin S Xd) (hXdv : val (GzOf S G) (coll S ⟨Xd, hXd.1⟩).1 = ipsX h)

/-- The template set `T_{|E|} = coll (tmplSet |E| ρ₀)` in `N`. -/
noncomputable abbrev tmplE (E : Finset ℕ) : ZFSet.{0} :=
  (coll S ⟨tmplSet E.card (cohenData.oneName {Xd}),
    tmplSet_mem_hull S E.card (rho₀_mem hXd)⟩).1

include hS hG hXd in
theorem pair_mem_TF_iff (E : Finset ℕ) {T : ZFSet.{0}} :
    ZFSet.pair (natZ E.card) T ∈ (cohenLP S G h Xd E₀).TF ↔ T = tmplE hXd E := by
  change _ ∈ valOf S G _ ↔ _
  rw [mem_valOf_tmplFamName hG hS.omega_mem (rho₀_mem hXd)]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨hk1, rfl⟩ := ZFSet.pair_inj.1 hk
    obtain rfl := natZ_injective hk1
    rfl
  · rintro rfl
    exact ⟨_, rfl⟩

include hS hG hh hXd in
theorem tmplE_mem_N (E : Finset ℕ) : tmplE hXd E ∈ modelNOf S G :=
  (mem_of_pair_mem_N isTransitive_modelNOf (isTransitive_modelNOf.mem_trans
    ((pair_mem_TF_iff (E₀ := ∅) hS hG hXd E).2 rfl)
    (paramsIn_cohenLP hS hG hh hXd ∅).TF)).2

local notation "𝔖" => cohenSystem hS hG hh hHd hHdv hE₀ hσ

include hXdv in
/-- **`S_E` in `N`.** -/
theorem inSZ_iff (E : Finset ℕ) (y : ZFSet.{0}) :
    InSZ (modelNOf S G) (cohenLP S G h Xd E₀) (eOf S G E) y ↔
      ∃ hy : y ∈ ipsX h, embed hh ⟨y, hy⟩ ∈ (𝔖).S E := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  refine Iff.trans ?_ (mem_level_iff_exists_ev_lexEnum hS hG hh hHd hHdv hE₀ hXd hXdv E y).symm
  constructor
  · rintro ⟨hy, k, -, t, htN, hlex, T, -, hkT, u, -, huT, hev⟩
    obtain ⟨rfl, rfl⟩ := (isLexEnumZ_eOf_iff hS.toCohenHull hG E htN).1 hlex
    obtain rfl := (pair_mem_TF_iff hS hG hXd E).1 hkT
    exact ⟨hy, u, huT, hev⟩
  · rintro ⟨hy, u, hu, hev⟩
    have hTN := tmplE_mem_N hS hG hh hXd E
    exact ⟨hy, _, natZ_mem_N hG hS.toCohenHull _, _, injV_mem_N hG hS.toCohenHull _ _,
      (isLexEnumZ_eOf_iff hS.toCohenHull hG E (injV_mem_N hG hS.toCohenHull _ _)).2 ⟨rfl, rfl⟩,
      _, hTN, (pair_mem_TF_iff hS hG hXd E).2 rfl, u, hN.mem_trans hu hTN, hu, hev⟩

include hXdv in
/-- **`L_E` in `N`.** -/
theorem inLZ_iff (E : Finset ℕ) (z : Vec h) :
    InLZ (P := cohenLP S G h Xd E₀) hh (eOf S G E) z.1 ↔ embed hh z ∈ (𝔖).L E := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  constructor
  · rintro ⟨-, hall⟩
    refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨y, -, hyS, hx, hy', m', hm', hd⟩ :=
      hall (natZ m) (natZ_mem_N hG hS.toCohenHull m) (mem_omega_iff.2 ⟨m, rfl⟩)
    obtain rfl := natZ_injective hm'
    obtain ⟨hy'', hyS'⟩ := (inSZ_iff hS hG hh hHd hHdv hE₀ hσ hXd hXdv E y).1 hyS
    refine ⟨_, hyS', ?_⟩
    rw [dist_eq_norm]
    exact hd.trans hm
  · intro hcl
    refine ⟨z.2, fun n _ hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ := mem_omega_iff.1 hn
    obtain ⟨b, hb, hd⟩ := Metric.mem_closure_iff.1 hcl (1 / ((m : ℝ) + 1)) (by positivity)
    obtain ⟨y, rfl⟩ := (𝔖).S_subset_inN E hb
    refine ⟨y.1, hN.mem_trans y.2 (hh.ipsX_mem_N hN),
      (inSZ_iff hS hG hh hHd hHdv hE₀ hσ hXd hXdv E y.1).2 ⟨y.2, hb⟩, z.2, y.2, m, rfl, ?_⟩
    rwa [dist_eq_norm] at hd

variable (hd : Dense (aOf S G))

include hXdv hd in
/-- **`N_E` in `N`**: `InMZ e_E z ↔ Q_E (j z) = j z` (Lemma Q (a)). -/
theorem inMZ_iff {E : Finset ℕ} (hE : E₀ ⊆ E) (z : Vec h) :
    InMZ (P := cohenLP S G h Xd E₀) hh (eOf S G E) z.1 ↔ (𝔖).Q E (embed hh z) = embed hh z := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hXN : ∀ y : Vec h, y.1 ∈ modelNOf S G := fun y ↦ hN.mem_trans y.2 (hh.ipsX_mem_N hN)
  rw [(𝔖).Q_apply_eq_self_iff hd hE]
  unfold InMZ
  rw [inLZ_iff hS hG hh hHd hHdv hE₀ hσ hXd hXdv]
  refine and_congr Iff.rfl ⟨fun H n hn y hy ↦ ?_, fun H a _ ha ha0 e' he' herase y _ hyS ↦ ?_⟩
  · rw [Finset.mem_sdiff] at hn
    refine (𝔖).orth_L_of_orth_S (fun y' hy' ↦ ?_) y hy
    obtain ⟨y'', rfl⟩ := (𝔖).S_subset_inN _ hy'
    have hn0 : aV S G n ∉ eOf S G E₀ := fun h0 ↦ by
      obtain ⟨m, hm, hmn⟩ := mem_eOf.1 h0
      exact hn.2 (aV_injective hS.toCohenHull hG hmn ▸ hm)
    have := H (aV S G n) (val_aName_mem_modelNOf hS.toCohenHull n) (mem_eOf.2 ⟨n, hn.1, rfl⟩)
      hn0 _ (eOf_mem_N hG hS.toCohenHull _) ((erasedZ_eOf_iff hS.toCohenHull hG
        (eOf_mem_N hG hS.toCohenHull _)).2 rfl) y''.1 (hXN y'')
      ((inSZ_iff hS hG hh hHd hHdv hE₀ hσ hXd hXdv _ _).2 ⟨y''.2, hy'⟩)
    exact (orthZ_iff (P := cohenLP S G h Xd E₀) hh y'' z).1 this
  · obtain ⟨n, hn, rfl⟩ := mem_eOf.1 ha
    obtain rfl := (erasedZ_eOf_iff hS.toCohenHull hG he').1 herase
    obtain ⟨hy, hyS'⟩ := (inSZ_iff hS hG hh hHd hHdv hE₀ hσ hXd hXdv _ _).1 hyS
    refine (orthZ_iff (P := cohenLP S G h Xd E₀) hh ⟨y, hy⟩ z).2 ?_
    exact H n (Finset.mem_sdiff.2 ⟨hn, fun h0 ↦ ha0 (mem_eOf.2 ⟨n, h0, rfl⟩)⟩) _
      ((𝔖).S_subset_L _ hyS')

include hXdv hd in
/-- **`Q_E` in `N`**: `IsQZ e_E v w ↔ Q_E (j v) = j w`. -/
theorem isQZ_iff {E : Finset ℕ} (hE : E₀ ⊆ E) (v w : Vec h) :
    IsQZ (P := cohenLP S G h Xd E₀) hh (eOf S G E) v.1 w.1 ↔
      (𝔖).Q E (embed hh v) = embed hh w := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  rw [Q_eq_iff_of_inN (𝔖) hd hE]
  unfold IsQZ
  rw [inMZ_iff hS hG hh hHd hHdv hE₀ hσ hXd hXdv hd hE]
  refine and_congr Iff.rfl ⟨fun H ↦ ?_, fun H z _ hzM ↦ ?_⟩
  · rintro _ ⟨z, rfl⟩ hz
    exact (sameIpZ_iff (P := cohenLP S G h Xd E₀) hh v w z).1
      (H z.1 (hN.mem_trans z.2 (hh.ipsX_mem_N hN))
        ((inMZ_iff hS hG hh hHd hHdv hE₀ hσ hXd hXdv hd hE z).2 hz))
  · let z' : Vec h := ⟨z, hzM.1.1⟩
    exact (sameIpZ_iff (P := cohenLP S G h Xd E₀) hh v w z').2
      (H _ ⟨z', rfl⟩ ((inMZ_iff hS hG hh hHd hHdv hE₀ hσ hXd hXdv hd hE z').1 hzM))

include hXdv hd in
/-- **`Q_E[S_E]` in `N`.** -/
theorem inSetZ_iff {E : Finset ℕ} (hE : E₀ ⊆ E) (w : Vec h) :
    InSetZ (P := cohenLP S G h Xd E₀) hh (eOf S G E) w.1 ↔
      embed hh w ∈ (𝔖).Q E '' (𝔖).S E := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  constructor
  · rintro ⟨-, v, -, hvS, hQ⟩
    obtain ⟨hv, hvS'⟩ := (inSZ_iff hS hG hh hHd hHdv hE₀ hσ hXd hXdv _ _).1 hvS
    exact ⟨_, hvS', (isQZ_iff hS hG hh hHd hHdv hE₀ hσ hXd hXdv hd hE ⟨v, hv⟩ w).1 hQ⟩
  · rintro ⟨x, hx, hQ⟩
    obtain ⟨v, rfl⟩ := (𝔖).S_subset_inN _ hx
    exact ⟨w.2, v.1, hN.mem_trans v.2 (hh.ipsX_mem_N hN),
      (inSZ_iff hS hG hh hHd hHdv hE₀ hσ hXd hXdv _ _).2 ⟨v.2, hx⟩,
      (isQZ_iff hS hG hh hHd hHdv hE₀ hσ hXd hXdv hd hE v w).2 hQ⟩

end Decode

end OnbCohen.Hilbert
