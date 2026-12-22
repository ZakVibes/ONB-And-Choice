import OnbCohen.HS.EvFamVal
import OnbCohen.HS.Collapse
import OnbCohen.Forcing.Definability

/-!
# L13: the levels are ranges of templates; the well-order parameter (Push H3d1, part 1)

Design `hs-design.md` §4 L13. Port of `Hilbert/EvLemma.lean` (`level_eq_range_tmplAct`) and of
the ground well-order of `Hilbert/Templates.lean` to the flat Holy–Schilhan system. `S` is a
countable hull with `HSHull S`, `G` a generic filter, `Hd ∈ S` an HS name with value `H`, and
`ρ = hsData.oneName {Hd}` is the rank bound of the templates.

## Main results
* **`hasSupp_iff_exists_tmplActH`**: an element `y ∈ H` has support `{α} × ι[k]` iff
  `y = (ι · τ)^G` for a hull template `τ ∈ S ∩ tmplSetH α k ρ`.
* `wBH ρ = woRel (resv ρ)` (the ground well-order of the reservoir), `wBH_mem_hull`;
  `wbVal S G ρ`: the value of its check name, **`mem_wbVal`**, `wbVal_mem_modelNOf`,
  `hasSupp_wbVal` (empty support).
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Forcing.Named

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-! ### Item 1: level = range of templates -/

/-- **The level `{y ∈ H : y has support {α} × ι[k]}` is the range of the templates**: for an HS
name `Hd ∈ S`, a stage `α` in `S`, an injective `ι : Fin k → ℕ` and `y ∈ Hd^G`, `y` has support
`{α} × ι[k]` iff `y = (ι · τ)^G` for a hull template `τ ∈ S ∩ tmplSetH α k (oneName {Hd})`. -/
theorem hasSupp_iff_exists_tmplActH (hS : HSHull S) (hG : IsGenericM S G) {Hd : S}
    (hH1 : hsData.IsName Hd.1) (hH2 : hsData.HS Hd.1) {α : Stage} (hα : StIn S α) {k : ℕ}
    (ι : Cohen.InjIdx k) {y : ZFSet.{0}} (hy : y ∈ hval S G Hd.1) :
    HasSupp S G (({α} : Set Stage) ×ˢ Set.range ι.1) y ↔
      ∃ τ : S, τ.1 ∈ tmplSetH α k (hsData.oneName {Hd.1}) ∧
        y = hval S G (tmplActH α ι.1 ι.2 τ.1) := by
  constructor
  · rintro ⟨σ, hσ1, hσ2, rfl, hσfix⟩
    rw [hval_of_mem Hd.2] at hy
    have hσ'S : hsData.compress σ.1 Hd.1 ∈ S := compress_mem_hull S σ Hd
    obtain ⟨hσ'1, hσ'2, hσ'sub, hsym, hσ'val⟩ := compress_spec hG σ Hd hσ1 hσ2 hH1 hH2 hy
    have hlt : nrk (hsData.compress σ.1 Hd.1) < nrk (hsData.oneName {Hd.1}) :=
      lt_of_le_of_lt
        (nrk_le_iff.2 fun τ p hτp ↦ (mem_resv.1 (ZFSet.pair_mem_prod.1 (hσ'sub hτp)).1).2.2)
        (nrk_lt_of_pair_mem (pair_mem_oneName (ZFSet.mem_singleton.2 rfl)))
    obtain ⟨π, hπ⟩ : ∃ π : HPerm, ∀ i : Fin k, π α i.1 = ι.1 i :=
      ⟨extendH α ι.1 ι.2, extendH_apply ι.2⟩
    have hτfix : fix (({α} : Set Stage) ×ˢ ((Finset.range k : Finset ℕ) : Set ℕ)) ≤
        hsData.sym (hsData.actName π⁻¹ (hsData.compress σ.1 Hd.1)) := by
      intro a ha
      rw [SymForcingData.mem_sym]
      have hconj : π * a * π⁻¹ ∈ fix (({α} : Set Stage) ×ˢ Set.range ι.1) := by
        rw [mem_fix']
        intro β n hn
        obtain ⟨hβ, i, hi⟩ := Set.mem_prod.1 hn
        have hβ' : β = α := hβ
        have hi' : ι.1 i = n := hi
        subst hi'
        rw [hβ']
        have hai : a α i.1 = i.1 := mem_fix'.1 ha α i.1 (mem_tmplLabSet.2 ⟨rfl, i.isLt⟩)
        change π α (a α ((π α)⁻¹ (ι.1 i))) = ι.1 i
        rw [← hπ i, OnbCohen.perm_inv_apply, hai]
      have h1 : hsData.actName (π * a * π⁻¹) (hsData.compress σ.1 Hd.1) =
          hsData.compress σ.1 Hd.1 := (hsData.mem_sym _ _).1 (hsym (hσfix hconj))
      calc hsData.actName a (hsData.actName π⁻¹ (hsData.compress σ.1 Hd.1))
          = hsData.actName (π⁻¹ * (π * a * π⁻¹)) (hsData.compress σ.1 Hd.1) := by
            rw [← hsData.mul_actName, ← mul_assoc, inv_mul_cancel_left]
        _ = hsData.actName π⁻¹
              (hsData.actName (π * a * π⁻¹) (hsData.compress σ.1 Hd.1)) :=
            hsData.mul_actName _ _ _
        _ = hsData.actName π⁻¹ (hsData.compress σ.1 Hd.1) := by rw [h1]
    have hτ : hsData.actName π⁻¹ (hsData.compress σ.1 Hd.1) ∈
        tmplSetH α k (hsData.oneName {Hd.1}) :=
      mem_tmplSetH.2 ⟨hsData.isName_actName _ hσ'1, hsData.hs_actName _ hσ'2,
        by rw [hsData.nrk_actName]; exact hlt, hτfix⟩
    have hact : tmplActH α ι.1 ι.2 (hsData.actName π⁻¹ (hsData.compress σ.1 Hd.1)) =
        hsData.compress σ.1 Hd.1 := by
      rw [tmplActH_eq_actName hτ hπ]
      exact hsData.actName_inv_actName π _
    have hτS : hsData.actName π⁻¹ (hsData.compress σ.1 Hd.1) ∈ S :=
      (tmplActH_mem_hull_iff hS hα ι.2 hτ).1 (by rw [hact]; exact hσ'S)
    refine ⟨⟨_, hτS⟩, hτ, ?_⟩
    rw [hact, hval_of_mem hσ'S]
    exact hσ'val.symm
  · rintro ⟨τ, hτ, rfl⟩
    exact hasSupp_tmplActH hS hα ι τ hτ

/-! ### Item 3: the well-order parameter -/

/-- **The ground well-order of the reservoir** `resv ρ` (HS names of name rank `< nrk ρ`):
`{(x, y) ∈ resv ρ × resv ρ : WellOrderingRel x y}`. -/
noncomputable def wBH (ρ : ZFSet.{0}) : ZFSet.{0} := Hilbert.woRel (hsData.resv ρ)

theorem pair_mem_wBH {ρ x y : ZFSet.{0}} :
    ZFSet.pair x y ∈ wBH ρ ↔ x ∈ hsData.resv ρ ∧ y ∈ hsData.resv ρ ∧ WellOrderingRel x y :=
  Hilbert.pair_mem_woRel

/-- "`x = (a, b)` with `WellOrderingRel a b`". -/
noncomputable def woRelHF : (Lset.sum (Lfrc hsData)).Formula String :=
  exF "a" (exF "b" (pairEqAt "x" "a" "b" ⊓ hsData.woAt "a" "b"))

omit [Countable S] in
/-- `woRel B ∈ S` whenever `B ∈ S` (symbol `wo` + elementarity), for `hsData`. -/
theorem woRel_mem_hullH {B : ZFSet.{0}} (hB : B ∈ S) : Hilbert.woRel B ∈ S := by
  have hBB : ZFSet.prod B B ∈ S := Hull.prod_mem S hB hB
  have h := sep_mem_hull S woRelHF (fun _ ↦ ⟨ZFSet.prod B B, hBB⟩)
    (fun z ↦ ∃ x y, z = ZFSet.pair x y ∧ WellOrderingRel x y) fun z b ↦ by
      simp only [woRelHF, realize_exF, Formula.realize_inf, realize_woAt, realize_pairEqAt,
        Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne]
  simpa [Hilbert.woRel] using h

omit [Countable S] in
theorem wBH_mem_hull {ρ : ZFSet.{0}} (hρ : ρ ∈ S) : wBH ρ ∈ S :=
  woRel_mem_hullH (resv_mem_hull S hρ)

variable (S G) in
/-- **The well-order parameter in `N`**: the value of the check name of `wBH ρ` (the collapsed
ground well-order of the reservoir). -/
noncomputable def wbVal (ρ : ZFSet.{0}) : ZFSet.{0} := hval S G (hsData.chk (wBH ρ))

/-- **The pairs of `wbVal`** (respecting the collapse): `(coll x, coll y)` for
`x, y ∈ S ∩ resv ρ` with `WellOrderingRel x y`. -/
theorem mem_wbVal (hG : IsGenericM S G) {ρ : ZFSet.{0}} (hρ : ρ ∈ S) {u v : ZFSet.{0}} :
    ZFSet.pair u v ∈ wbVal S G ρ ↔
      ∃ x y : S, x.1 ∈ hsData.resv ρ ∧ y.1 ∈ hsData.resv ρ ∧ u = (coll S x).1 ∧
        v = (coll S y).1 ∧ WellOrderingRel x.1 y.1 := by
  have hw : wBH ρ ∈ S := wBH_mem_hull hρ
  rw [wbVal, hval_of_mem (chk_mem_hull S hw), val_coll_chk_of hG ⟨wBH ρ, hw⟩]
  change ZFSet.pair u v ∈ Hull.collapse S ⟨wBH ρ, hw⟩ ↔ _
  rw [Hull.mem_collapse_iff]
  constructor
  · rintro ⟨a, ha, hauv⟩
    obtain ⟨x, hx, y, hy, haxy, hwo⟩ := Hilbert.mem_woRel.1 ha
    obtain ⟨hxS, hyS⟩ := Hull.mem_of_pair_mem S (haxy ▸ a.2)
    have haeq : a = ⟨ZFSet.pair x y, Hull.pair_mem S hxS hyS⟩ := Subtype.ext haxy
    rw [haeq, Hull.collapse_pair S ⟨x, hxS⟩ ⟨y, hyS⟩] at hauv
    obtain ⟨hu, hv⟩ := ZFSet.pair_inj.1 hauv
    exact ⟨⟨x, hxS⟩, ⟨y, hyS⟩, hx, hy, hu.symm, hv.symm, hwo⟩
  · rintro ⟨x, y, hx, hy, rfl, rfl, hwo⟩
    exact ⟨⟨ZFSet.pair x.1 y.1, Hull.pair_mem S x.2 y.2⟩,
      Hilbert.pair_mem_woRel.2 ⟨hx, hy, hwo⟩, Hull.collapse_pair S x y⟩

/-- `wbVal ∈ N`. -/
theorem wbVal_mem_modelNOf {ρ : ZFSet.{0}} (hρ : ρ ∈ S) : wbVal S G ρ ∈ modelNOf S G := by
  rw [wbVal, hval_of_mem (chk_mem_hull S (wBH_mem_hull hρ))]
  exact val_coll_mem_modelNOf (hsData.isName_check _) (hsData.hs_check _)

/-- **`wbVal` has empty support** (a check name is fixed by every group element). -/
theorem hasSupp_wbVal {ρ : ZFSet.{0}} (hρ : ρ ∈ S) : HasSupp S G ∅ (wbVal S G ρ) :=
  ⟨⟨hsData.chk (wBH ρ), chk_mem_hull S (wBH_mem_hull hρ)⟩, hsData.isName_check _,
    hsData.hs_check _, (hval_of_mem _).symm,
    fun π _ ↦ (hsData.mem_sym π _).2 (hsData.actName_check π _)⟩

end OnbCohen.HS
