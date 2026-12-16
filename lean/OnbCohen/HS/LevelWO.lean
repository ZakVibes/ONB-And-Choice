import OnbCohen.HS.Level
import OnbCohen.HS.IncTup

/-!
# L13: the levels `S_{α,c}` and their well-orders, as set predicates (Push H3d1, part 3)

Design `hs-design.md` §4 L13. `S` is a countable hull with `HSHull S`, `G` generic, `Hd ∈ S` an
HS name with value `H`, `ρ = hsData.oneName {Hd}`, `Ev = evVal S G ρ`, `wb = wbVal S G ρ`. For a
stage `α` in `S` and a finite `a ⊆ ℕ`, `c = cSetV S G α a = {g_{α,n} : n ∈ a}`.

## Main definitions and results
* `LevMem Hv Ev lt α c y`: "`y ∈ S_{α,c}`", and `LevLt Ev lt wb α c y y'`: "the `wb`-least
  template of `y` is `wb`-below that of `y'`"; both are pure set predicates in the parameters.
* **`levMem_iff`**: `LevMem … y ↔ y ∈ H ∧ y has support {α} × a`.
* `levLt_iff`: `LevLt` in terms of hull templates and `WellOrderingRel`.
* **`levLt_isWellOrder`**: `LevLt` is a well-order of the level.
-/

open ZFSet

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Forcing.Named

/-- `y ∈ S_{α,c}` : `y ∈ Hv` and `Ev((α, t_c), u) = y` for some `u`. -/
def LevMem (Hv Ev lt α c y : ZFSet.{0}) : Prop :=
  y ∈ Hv ∧ ∃ t u, IsIncTup lt c t ∧ ZFSet.pair (ZFSet.pair (ZFSet.pair α t) u) y ∈ Ev

/-- `y` comes before `y'`: the `wb`-least template of `y` is `wb`-below that of `y'`. -/
def LevLt (Ev lt wb α c y y' : ZFSet.{0}) : Prop :=
  ∃ t u u', IsIncTup lt c t ∧
    ZFSet.pair (ZFSet.pair (ZFSet.pair α t) u) y ∈ Ev ∧
    ZFSet.pair (ZFSet.pair (ZFSet.pair α t) u') y' ∈ Ev ∧
    ZFSet.pair u u' ∈ wb ∧
    (∀ v, ZFSet.pair v u ∈ wb → ZFSet.pair (ZFSet.pair (ZFSet.pair α t) v) y ∉ Ev) ∧
    (∀ v, ZFSet.pair v u' ∈ wb → ZFSet.pair (ZFSet.pair (ZFSet.pair α t) v) y' ∉ Ev)

section Defs

variable (S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}) [Countable S]
  (G : Set (Hull.Model S))

/-- "`τ` is a hull template (at stage `α`, of size `k`, below `ρ`) of `y` at `ι`":
`τ ∈ tmplSetH α k ρ` and `y = (ι · τ)^G`. -/
def TmplOf (ρ : ZFSet.{0}) (α : Stage) {k : ℕ} (ι : Cohen.InjIdx k) (τ : S)
    (y : ZFSet.{0}) : Prop :=
  τ.1 ∈ tmplSetH α k ρ ∧ y = hval S G (tmplActH α ι.1 ι.2 τ.1)

end Defs

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- **Decoding a key of `Ev`** at a tuple of generics: `(((α, tupV α ι), u), y) ∈ Ev` iff
`u = coll τ` for a hull template `τ` of `y` at `ι`. -/
theorem ev_tupV_iff (hS : HSHull S) (hG : IsGenericM S G) {ρ : ZFSet.{0}} (hρ : ρ ∈ S)
    {α : Stage} (hα : StIn S α) {k : ℕ} (ι : Cohen.InjIdx k) {u y : ZFSet.{0}} :
    ZFSet.pair (ZFSet.pair (ZFSet.pair (ordZ α) (tupV S G α ι.1)) u) y ∈ evVal S G ρ ↔
      ∃ τ : S, TmplOf S G ρ α ι τ y ∧ u = (coll S τ).1 := by
  constructor
  · intro h
    obtain ⟨α', -, k', ι', τ, hτ, e⟩ := (mem_evVal hS hG hρ).1 h
    obtain ⟨e1, rfl⟩ := ZFSet.pair_inj.1 e
    obtain ⟨e2, rfl⟩ := ZFSet.pair_inj.1 e1
    obtain ⟨e3, e4⟩ := ZFSet.pair_inj.1 e2
    have hαα : α = α' := ordZ_injective e3
    subst hαα
    have hkk : k = k' := tupV_eq_length e4
    subst hkk
    have hιι : ι = ι' := Subtype.ext (tupV_injective hS hG hα e4)
    subst hιι
    exact ⟨τ, ⟨hτ, rfl⟩, rfl⟩
  · rintro ⟨τ, ⟨hτ, rfl⟩, rfl⟩
    exact (mem_evVal hS hG hρ).2 ⟨α, hα, k, ι, τ, hτ, rfl⟩

omit [Countable S] in
theorem oneName_singleton_mem_hull (Hd : S) : hsData.oneName {Hd.1} ∈ S :=
  oneName_mem_hull S (Hull.singleton_mem S Hd.2)

/-- **The level is the set of elements of `H` with support `{α} × a`.** -/
theorem levMem_iff (hS : HSHull S) (hG : IsGenericM S G) {Hd : S}
    (hH1 : hsData.IsName Hd.1) (hH2 : hsData.HS Hd.1) {α : Stage} (hα : StIn S α)
    (a : Finset ℕ) {y : ZFSet.{0}} :
    LevMem (hval S G Hd.1) (evVal S G (hsData.oneName {Hd.1})) (ltRel S G) (ordZ α)
        (cSetV S G α a) y ↔
      y ∈ hval S G Hd.1 ∧ HasSupp S G (({α} : Set Stage) ×ˢ (a : Set ℕ)) y := by
  have hρ := oneName_singleton_mem_hull Hd
  rw [LevMem]
  refine and_congr_right fun hy ↦ ?_
  rw [← range_incIdx hS hG hα a, hasSupp_iff_exists_tmplActH hS hG hH1 hH2 hα _ hy]
  constructor
  · rintro ⟨t, u, ht, he⟩
    rw [isIncTup_iff hS hG hα a] at ht
    subst ht
    obtain ⟨τ, ⟨hτ, hyτ⟩, -⟩ := (ev_tupV_iff hS hG hρ hα _).1 he
    exact ⟨τ, hτ, hyτ⟩
  · rintro ⟨τ, hτ, hyτ⟩
    exact ⟨_, _, isIncTup_tupV hS hG hα a, (ev_tupV_iff hS hG hρ hα _).2 ⟨τ, ⟨hτ, hyτ⟩, rfl⟩⟩

/-- **`LevLt` in terms of hull templates**: `y` is before `y'` iff the `WellOrderingRel`-least
hull template `τ` of `y` (at the increasing enumeration of `a`) is below that of `y'`. -/
theorem levLt_iff (hS : HSHull S) (hG : IsGenericM S G) {ρ : ZFSet.{0}} (hρ : ρ ∈ S)
    {α : Stage} (hα : StIn S α) (a : Finset ℕ) {y y' : ZFSet.{0}} :
    LevLt (evVal S G ρ) (ltRel S G) (wbVal S G ρ) (ordZ α) (cSetV S G α a) y y' ↔
      ∃ τ τ' : S, TmplOf S G ρ α (incIdx hS hG hα a) τ y ∧
        TmplOf S G ρ α (incIdx hS hG hα a) τ' y' ∧ WellOrderingRel τ.1 τ'.1 ∧
        (∀ x : S, TmplOf S G ρ α (incIdx hS hG hα a) x y → ¬ WellOrderingRel x.1 τ.1) ∧
        (∀ x : S, TmplOf S G ρ α (incIdx hS hG hα a) x y' → ¬ WellOrderingRel x.1 τ'.1) := by
  have hres : ∀ {x : S} {z : ZFSet.{0}}, TmplOf S G ρ α (incIdx hS hG hα a) x z →
      x.1 ∈ hsData.resv ρ := fun h ↦ mem_resv_of_mem_tmplSetH h.1
  constructor
  · rintro ⟨t, u, u', ht, he, he', hw, hmin, hmin'⟩
    rw [isIncTup_iff hS hG hα a] at ht
    subst ht
    obtain ⟨τ, hT, rfl⟩ := (ev_tupV_iff hS hG hρ hα _).1 he
    obtain ⟨τ', hT', rfl⟩ := (ev_tupV_iff hS hG hρ hα _).1 he'
    obtain ⟨x, x', -, -, ex, ex', hwo⟩ := (mem_wbVal hG hρ).1 hw
    have hx : τ = x := Hull.collapse_injective S ex
    have hx' : τ' = x' := Hull.collapse_injective S ex'
    subst hx
    subst hx'
    refine ⟨τ, τ', hT, hT', hwo, fun x hTx hlt ↦ ?_, fun x hTx hlt ↦ ?_⟩
    · exact hmin _ ((mem_wbVal hG hρ).2 ⟨x, τ, hres hTx, hres hT, rfl, rfl, hlt⟩)
        ((ev_tupV_iff hS hG hρ hα _).2 ⟨x, hTx, rfl⟩)
    · exact hmin' _ ((mem_wbVal hG hρ).2 ⟨x, τ', hres hTx, hres hT', rfl, rfl, hlt⟩)
        ((ev_tupV_iff hS hG hρ hα _).2 ⟨x, hTx, rfl⟩)
  · rintro ⟨τ, τ', hT, hT', hwo, hm, hm'⟩
    have hleast : ∀ {σ : S} {z : ZFSet.{0}},
        (∀ x : S, TmplOf S G ρ α (incIdx hS hG hα a) x z → ¬ WellOrderingRel x.1 σ.1) →
        ∀ v, ZFSet.pair v (coll S σ).1 ∈ wbVal S G ρ →
          ZFSet.pair (ZFSet.pair (ZFSet.pair (ordZ α)
            (tupV S G α (incIdx hS hG hα a).1)) v) z ∉ evVal S G ρ := by
      intro σ z hσ v hv hev
      obtain ⟨x, x2, -, -, rfl, e2, hwo2⟩ := (mem_wbVal hG hρ).1 hv
      have hx2 : σ = x2 := Hull.collapse_injective S e2
      subst hx2
      obtain ⟨w, hw, ew⟩ := (ev_tupV_iff hS hG hρ hα _).1 hev
      have hxw : x = w := Hull.collapse_injective S ew
      subst hxw
      exact hσ x hw hwo2
    exact ⟨_, _, _, isIncTup_tupV hS hG hα a,
      (ev_tupV_iff hS hG hρ hα _).2 ⟨τ, hT, rfl⟩, (ev_tupV_iff hS hG hρ hα _).2 ⟨τ', hT', rfl⟩,
      (mem_wbVal hG hρ).2 ⟨τ, τ', hres hT, hres hT', rfl, rfl, hwo⟩, hleast hm, hleast hm'⟩

/-- Every member of the level has a `WellOrderingRel`-least hull template. -/
theorem exists_least_tmplOf (hS : HSHull S) (hG : IsGenericM S G) {Hd : S}
    (hH1 : hsData.IsName Hd.1) (hH2 : hsData.HS Hd.1) {α : Stage} (hα : StIn S α)
    (a : Finset ℕ) {y : ZFSet.{0}}
    (hy : LevMem (hval S G Hd.1) (evVal S G (hsData.oneName {Hd.1})) (ltRel S G) (ordZ α)
      (cSetV S G α a) y) :
    ∃ τ : S, TmplOf S G (hsData.oneName {Hd.1}) α (incIdx hS hG hα a) τ y ∧
      ∀ x : S, TmplOf S G (hsData.oneName {Hd.1}) α (incIdx hS hG hα a) x y →
        ¬ WellOrderingRel x.1 τ.1 := by
  obtain ⟨hyH, hsupp⟩ := (levMem_iff hS hG hH1 hH2 hα a).1 hy
  rw [← range_incIdx hS hG hα a, hasSupp_iff_exists_tmplActH hS hG hH1 hH2 hα _ hyH] at hsupp
  obtain ⟨τ₀, hτ₀, hyτ₀⟩ := hsupp
  have hwf := (WellOrderingRel.isWellOrder (α := ZFSet.{0})).wf
  obtain ⟨m, ⟨τ, hτm, hT⟩, hmin⟩ := hwf.has_min
    {x : ZFSet.{0} | ∃ τ : S, τ.1 = x ∧
      TmplOf S G (hsData.oneName {Hd.1}) α (incIdx hS hG hα a) τ y}
    ⟨τ₀.1, τ₀, rfl, hτ₀, hyτ₀⟩
  subst hτm
  exact ⟨τ, hT, fun x hx ↦ hmin x.1 ⟨x, rfl, hx⟩⟩

/-- **The level `S_{α,c}` is well-ordered by `LevLt`**: `LevLt` is the pull-back of
`WellOrderingRel` along the injection `y ↦` (least hull template of `y`). -/
theorem levLt_isWellOrder (hS : HSHull S) (hG : IsGenericM S G) {Hd : S}
    (hH1 : hsData.IsName Hd.1) (hH2 : hsData.HS Hd.1) {α : Stage} (hα : StIn S α)
    (a : Finset ℕ) :
    IsWellOrder {y : ZFSet.{0} // LevMem (hval S G Hd.1) (evVal S G (hsData.oneName {Hd.1}))
        (ltRel S G) (ordZ α) (cSetV S G α a) y}
      fun y y' ↦ LevLt (evVal S G (hsData.oneName {Hd.1})) (ltRel S G)
        (wbVal S G (hsData.oneName {Hd.1})) (ordZ α) (cSetV S G α a) y.1 y'.1 := by
  have hρ := oneName_singleton_mem_hull Hd
  choose m hmT hmmin using fun y : {y : ZFSet.{0} // LevMem (hval S G Hd.1)
      (evVal S G (hsData.oneName {Hd.1})) (ltRel S G) (ordZ α) (cSetV S G α a) y} ↦
    exists_least_tmplOf hS hG hH1 hH2 hα a y.2
  have huniq : ∀ y (τ : S), TmplOf S G (hsData.oneName {Hd.1}) α (incIdx hS hG hα a) τ y.1 →
      (∀ x : S, TmplOf S G (hsData.oneName {Hd.1}) α (incIdx hS hG hα a) x y.1 →
        ¬ WellOrderingRel x.1 τ.1) → τ = m y := by
    intro y τ hT hmin
    rcases trichotomous_of WellOrderingRel τ.1 (m y).1 with h | h | h
    · exact absurd h (hmmin y τ hT)
    · exact Subtype.ext h
    · exact absurd h (hmin (m y) (hmT y))
  let f : RelEmbedding
      (fun y y' : {y : ZFSet.{0} // LevMem (hval S G Hd.1)
          (evVal S G (hsData.oneName {Hd.1})) (ltRel S G) (ordZ α) (cSetV S G α a) y} ↦
        LevLt (evVal S G (hsData.oneName {Hd.1})) (ltRel S G)
          (wbVal S G (hsData.oneName {Hd.1})) (ordZ α) (cSetV S G α a) y.1 y'.1)
      WellOrderingRel :=
    { toFun := fun y ↦ (m y).1
      inj' := fun y y' h ↦ by
        have hmm : m y = m y' := Subtype.ext h
        have h1 := (hmT y).2
        rw [hmm] at h1
        exact Subtype.ext (h1.trans (hmT y').2.symm)
      map_rel_iff' := by
        intro y y'
        change WellOrderingRel (m y).1 (m y').1 ↔
          LevLt (evVal S G (hsData.oneName {Hd.1})) (ltRel S G)
            (wbVal S G (hsData.oneName {Hd.1})) (ordZ α) (cSetV S G α a) y.1 y'.1
        rw [levLt_iff hS hG hρ hα a]
        constructor
        · intro h
          exact ⟨m y, m y', hmT y, hmT y', h, hmmin y, hmmin y'⟩
        · rintro ⟨τ, τ', hT, hT', hwo, hmn, hmn'⟩
          rw [← huniq y τ hT hmn, ← huniq y' τ' hT' hmn']
          exact hwo }
  exact f.isWellOrder

end OnbCohen.HS
