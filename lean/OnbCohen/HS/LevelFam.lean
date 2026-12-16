import OnbCohen.HS.LevelBF

/-!
# L13: the levels and their well-orders as families (Push H3d2, item B, part 1)

`S` is a countable hull with `HSHull S`, `G` generic, `Hd ∈ S` an HS name with value
`H = hval S G Hd`, `ρ = oneName {Hd}`, `Ev = evVal S G ρ`, `lt = ltRel S G`, `wb = wbVal S G ρ`.

## Main definitions
* `levSet S G Hd α a`: the level `{y ∈ H : y has support {α} × a}`; `levOrd`: its well-order.
* `levIdx S G`: the index set `{(α, c)}`; `levFam`, `levOrdFam`: the two families.
* `IdxK`, `OrdMem`, `IdxP`, `FamP`, `OrdP`: the set predicates (in the parameters `H`, `Ev`, `lt`,
  `wb`) describing the index pairs, the pairs of `levOrd`, and the members of the three sets.

## Main results
* `mem_levIdx`, `mem_levFam`, `mem_levOrdFam`, `levFam_functional`, `levOrdFam_functional`.
* `levOrd_isWellOrder`.
* `idxK_iff`, `idxP_iff`, `famP_iff`, `ordP_iff`: the predicates describe the sets.
-/

open ZFSet

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Forcing.Named

/-! ### Set predicates -/

/-- `(α, c)` is an index: some key of `Ev` is at `(α, t)` with `t` the increasing tuple of `c`. -/
def IdxK (Ev lt α c : ZFSet.{0}) : Prop :=
  ∃ t u y, IsIncTup lt c t ∧ ZFSet.pair (ZFSet.pair (ZFSet.pair α t) u) y ∈ Ev

/-- `q` is a pair `(y, y')` of two members of the level `(α, c)` with `LevLt`. -/
def OrdMem (Hv Ev lt wb α c q : ZFSet.{0}) : Prop :=
  ∃ y y', q = ZFSet.pair y y' ∧ LevMem Hv Ev lt α c y ∧ LevMem Hv Ev lt α c y' ∧
    LevLt Ev lt wb α c y y'

/-- `p` is an index pair `(α, c)`. -/
def IdxP (Ev lt p : ZFSet.{0}) : Prop :=
  ∃ α c, p = ZFSet.pair α c ∧ IdxK Ev lt α c

/-- `z = ((α, c), s)` with `(α, c)` an index and `s` the level. -/
def FamP (Hv Ev lt z : ZFSet.{0}) : Prop :=
  ∃ α c s, z = ZFSet.pair (ZFSet.pair α c) s ∧ IdxK Ev lt α c ∧
    ∀ y, y ∈ s ↔ LevMem Hv Ev lt α c y

/-- `z = ((α, c), s)` with `(α, c)` an index and `s` the order of the level. -/
def OrdP (Hv Ev lt wb z : ZFSet.{0}) : Prop :=
  ∃ α c s, z = ZFSet.pair (ZFSet.pair α c) s ∧ IdxK Ev lt α c ∧
    ∀ q, q ∈ s ↔ OrdMem Hv Ev lt wb α c q

/-! ### The sets -/

section Defs

variable (S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}) [Countable S]
  (G : Set (Hull.Model S)) (Hd : S)

/-- The level `S_{α,c}`, `c = cSetV S G α a`: the elements of `H` with support `{α} × a`. -/
noncomputable def levSet (α : Stage) (a : Finset ℕ) : ZFSet.{0} :=
  (hval S G Hd.1).sep fun y ↦ HasSupp S G (({α} : Set Stage) ×ˢ (a : Set ℕ)) y

/-- The well-order of the level, as a set of pairs. -/
noncomputable def levOrd (α : Stage) (a : Finset ℕ) : ZFSet.{0} :=
  ((levSet S G Hd α a).prod (levSet S G Hd α a)).sep fun p ↦ ∃ y y', p = ZFSet.pair y y' ∧
    LevLt (evVal S G (hsData.oneName {Hd.1})) (ltRel S G) (wbVal S G (hsData.oneName {Hd.1}))
      (ordZ α) (cSetV S G α a) y y'

/-- The index set `{(α, c)}`. -/
noncomputable def levIdx : ZFSet.{0} :=
  ZFSet.range fun x : {α : Stage // StIn S α} × Finset ℕ ↦
    ZFSet.pair (ordZ x.1.1) (cSetV S G x.1.1 x.2)

/-- The family `(α, c) ↦ S_{α,c}`. -/
noncomputable def levFam : ZFSet.{0} :=
  ZFSet.range fun x : {α : Stage // StIn S α} × Finset ℕ ↦
    ZFSet.pair (ZFSet.pair (ordZ x.1.1) (cSetV S G x.1.1 x.2)) (levSet S G Hd x.1.1 x.2)

/-- The family `(α, c) ↦` the well-order of `S_{α,c}`. -/
noncomputable def levOrdFam : ZFSet.{0} :=
  ZFSet.range fun x : {α : Stage // StIn S α} × Finset ℕ ↦
    ZFSet.pair (ZFSet.pair (ordZ x.1.1) (cSetV S G x.1.1 x.2)) (levOrd S G Hd x.1.1 x.2)

end Defs

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)} {Hd : S}

theorem mem_levIdx {p : ZFSet.{0}} : p ∈ levIdx S G ↔
    ∃ α, StIn S α ∧ ∃ a : Finset ℕ, p = ZFSet.pair (ordZ α) (cSetV S G α a) := by
  rw [levIdx, ZFSet.mem_range]
  exact ⟨fun ⟨x, h⟩ ↦ ⟨x.1.1, x.1.2, x.2, h.symm⟩, fun ⟨α, hα, a, h⟩ ↦ ⟨⟨⟨α, hα⟩, a⟩, h.symm⟩⟩

theorem mem_levFam {z : ZFSet.{0}} : z ∈ levFam S G Hd ↔ ∃ α, StIn S α ∧ ∃ a : Finset ℕ,
    z = ZFSet.pair (ZFSet.pair (ordZ α) (cSetV S G α a)) (levSet S G Hd α a) := by
  rw [levFam, ZFSet.mem_range]
  exact ⟨fun ⟨x, h⟩ ↦ ⟨x.1.1, x.1.2, x.2, h.symm⟩, fun ⟨α, hα, a, h⟩ ↦ ⟨⟨⟨α, hα⟩, a⟩, h.symm⟩⟩

theorem mem_levOrdFam {z : ZFSet.{0}} : z ∈ levOrdFam S G Hd ↔ ∃ α, StIn S α ∧ ∃ a : Finset ℕ,
    z = ZFSet.pair (ZFSet.pair (ordZ α) (cSetV S G α a)) (levOrd S G Hd α a) := by
  rw [levOrdFam, ZFSet.mem_range]
  exact ⟨fun ⟨x, h⟩ ↦ ⟨x.1.1, x.1.2, x.2, h.symm⟩, fun ⟨α, hα, a, h⟩ ↦ ⟨⟨⟨α, hα⟩, a⟩, h.symm⟩⟩

theorem levSet_subset {α : Stage} {a : Finset ℕ} {y : ZFSet.{0}} (h : y ∈ levSet S G Hd α a) :
    y ∈ hval S G Hd.1 := (ZFSet.mem_sep.1 h).1

theorem mem_levSet {α : Stage} {a : Finset ℕ} {y : ZFSet.{0}} : y ∈ levSet S G Hd α a ↔
    y ∈ hval S G Hd.1 ∧ HasSupp S G (({α} : Set Stage) ×ˢ (a : Set ℕ)) y := ZFSet.mem_sep

/-- The index pair determines the stage and the finite set (also for `c = ∅`: the pair carries
`ordZ α`). -/
theorem levIdx_inj (hS : HSHull S) (hG : IsGenericM S G) {α β : Stage} (hα : StIn S α)
    {a b : Finset ℕ}
    (h : ZFSet.pair (ordZ α) (cSetV S G α a) = ZFSet.pair (ordZ β) (cSetV S G β b)) :
    α = β ∧ a = b := by
  obtain ⟨e1, e2⟩ := ZFSet.pair_inj.1 h
  obtain rfl := ordZ_injective e1
  exact ⟨rfl, cSetV_injective hS hG hα e2⟩

theorem levFam_functional (hS : HSHull S) (hG : IsGenericM S G) {p s s' : ZFSet.{0}}
    (h : ZFSet.pair p s ∈ levFam S G Hd) (h' : ZFSet.pair p s' ∈ levFam S G Hd) : s = s' := by
  obtain ⟨α, hα, a, e⟩ := mem_levFam.1 h
  obtain ⟨β, hβ, b, e'⟩ := mem_levFam.1 h'
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e
  obtain ⟨e1, rfl⟩ := ZFSet.pair_inj.1 e'
  obtain ⟨rfl, rfl⟩ := levIdx_inj hS hG hα e1
  rfl

theorem levOrdFam_functional (hS : HSHull S) (hG : IsGenericM S G) {p s s' : ZFSet.{0}}
    (h : ZFSet.pair p s ∈ levOrdFam S G Hd) (h' : ZFSet.pair p s' ∈ levOrdFam S G Hd) :
    s = s' := by
  obtain ⟨α, hα, a, e⟩ := mem_levOrdFam.1 h
  obtain ⟨β, hβ, b, e'⟩ := mem_levOrdFam.1 h'
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e
  obtain ⟨e1, rfl⟩ := ZFSet.pair_inj.1 e'
  obtain ⟨rfl, rfl⟩ := levIdx_inj hS hG hα e1
  rfl

/-! ### The predicates describe the sets -/

theorem mem_levSet_iff_levMem (hS : HSHull S) (hG : IsGenericM S G)
    (hH1 : hsData.IsName Hd.1) (hH2 : hsData.HS Hd.1) {α : Stage} (hα : StIn S α)
    (a : Finset ℕ) {y : ZFSet.{0}} :
    y ∈ levSet S G Hd α a ↔ LevMem (hval S G Hd.1) (evVal S G (hsData.oneName {Hd.1}))
      (ltRel S G) (ordZ α) (cSetV S G α a) y := by
  rw [mem_levSet]
  exact (levMem_iff hS hG hH1 hH2 hα a).symm

theorem mem_levOrd_iff_ordMem (hS : HSHull S) (hG : IsGenericM S G)
    (hH1 : hsData.IsName Hd.1) (hH2 : hsData.HS Hd.1) {α : Stage} (hα : StIn S α)
    (a : Finset ℕ) {q : ZFSet.{0}} :
    q ∈ levOrd S G Hd α a ↔ OrdMem (hval S G Hd.1) (evVal S G (hsData.oneName {Hd.1}))
      (ltRel S G) (wbVal S G (hsData.oneName {Hd.1})) (ordZ α) (cSetV S G α a) q := by
  have hm := fun y ↦ mem_levSet_iff_levMem (y := y) hS hG hH1 hH2 hα a
  rw [levOrd, ZFSet.mem_sep, ZFSet.mem_prod]
  constructor
  · rintro ⟨⟨y, hy, y', hy', rfl⟩, y1, y1', e, hlt⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e
    exact ⟨y, y', rfl, (hm y).1 hy, (hm y').1 hy', hlt⟩
  · rintro ⟨y, y', rfl, hy, hy', hlt⟩
    exact ⟨⟨y, (hm y).2 hy, y', (hm y').2 hy', rfl⟩, y, y', rfl, hlt⟩

/-- **The order of the level is a well-order** (`levLt_isWellOrder`, transported). -/
theorem levOrd_isWellOrder (hS : HSHull S) (hG : IsGenericM S G)
    (hH1 : hsData.IsName Hd.1) (hH2 : hsData.HS Hd.1) {α : Stage} (hα : StIn S α)
    (a : Finset ℕ) :
    IsWellOrder {y : ZFSet.{0} // y ∈ levSet S G Hd α a}
      fun y y' ↦ ZFSet.pair y.1 y'.1 ∈ levOrd S G Hd α a := by
  have := levLt_isWellOrder hS hG hH1 hH2 hα a
  have hm := fun y ↦ mem_levSet_iff_levMem (y := y) hS hG hH1 hH2 hα a
  let f : RelEmbedding
      (fun y y' : {y : ZFSet.{0} // y ∈ levSet S G Hd α a} ↦
        ZFSet.pair y.1 y'.1 ∈ levOrd S G Hd α a)
      (fun y y' : {y : ZFSet.{0} // LevMem (hval S G Hd.1)
          (evVal S G (hsData.oneName {Hd.1})) (ltRel S G) (ordZ α) (cSetV S G α a) y} ↦
        LevLt (evVal S G (hsData.oneName {Hd.1})) (ltRel S G)
          (wbVal S G (hsData.oneName {Hd.1})) (ordZ α) (cSetV S G α a) y.1 y'.1) :=
    { toFun := fun y ↦ ⟨y.1, (hm y.1).1 y.2⟩
      inj' := fun y y' h ↦ Subtype.ext (by have h' := congrArg Subtype.val h; exact h')
      map_rel_iff' := by
        intro y y'
        change LevLt _ _ _ _ _ y.1 y'.1 ↔ ZFSet.pair y.1 y'.1 ∈ levOrd S G Hd α a
        rw [mem_levOrd_iff_ordMem hS hG hH1 hH2 hα]
        constructor
        · intro h
          exact ⟨_, _, rfl, (hm _).1 y.2, (hm _).1 y'.2, h⟩
        · rintro ⟨y1, y1', e, -, -, h⟩
          obtain ⟨e1, e2⟩ := ZFSet.pair_inj.1 e
          rw [e1, e2]
          exact h }
  exact f.isWellOrder

omit [Countable S] in
/-- The templates at any stage and size are never empty in the hull: the check name of `∅`. -/
theorem exists_tmplSetH (Hd : S) (α : Stage) (k : ℕ) :
    ∃ τ : S, τ.1 ∈ tmplSetH α k (hsData.oneName {Hd.1}) := by
  refine ⟨⟨hsData.chk ∅, chk_mem_hull S (Hull.empty_mem S)⟩, mem_tmplSetH.2
    ⟨hsData.isName_check _, hsData.hs_check _, ?_,
      fun π _ ↦ (hsData.mem_sym π _).2 (hsData.actName_check π _)⟩⟩
  refine lt_of_le_of_lt (nrk_le_iff.2 fun τ p h ↦ ?_)
    (nrk_lt_of_pair_mem (pair_mem_oneName (ZFSet.mem_singleton.2 rfl)))
  obtain ⟨y, hy, -⟩ := (mem_check _ _ _).1 h
  exact absurd hy (ZFSet.notMem_empty y)

/-- An increasing tuple of `c` that is a tuple of generics determines `c`. -/
theorem cSetV_of_isIncTup_tupV {lt c : ZFSet.{0}} {α : Stage} {k : ℕ} {ι : Fin k → ℕ}
    (h : IsIncTup lt c (tupV S G α ι)) : c = cSetV S G α (Finset.univ.image ι) := by
  obtain ⟨m, -, h1, -, h3, -, -⟩ := h
  ext g
  rw [mem_cSetV]
  constructor
  · intro hg
    obtain ⟨i, -, hi⟩ := h3 g hg
    obtain ⟨j, -, rfl⟩ := pair_mem_tupV.1 hi
    exact ⟨ι j, Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩
  · rintro ⟨n, hn, rfl⟩
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hn
    obtain ⟨i, -, g, hg, e⟩ := h1 _ (mem_tupV.2 ⟨j, rfl⟩)
    rw [(ZFSet.pair_inj.1 e).2]
    exact hg

/-- **The indices are exactly the pairs `(ordZ α, cSetV α a)`**, `α` a stage in `S`. -/
theorem idxK_iff (hS : HSHull S) (hG : IsGenericM S G) (Hd : S) {α' c : ZFSet.{0}} :
    IdxK (evVal S G (hsData.oneName {Hd.1})) (ltRel S G) α' c ↔
      ∃ α, StIn S α ∧ ∃ a : Finset ℕ, α' = ordZ α ∧ c = cSetV S G α a := by
  have hρ := oneName_singleton_mem_hull Hd
  constructor
  · rintro ⟨t, u, y, ht, he⟩
    obtain ⟨α, hα, k, ι, τ, -, e⟩ := (mem_evVal hS hG hρ).1 he
    obtain ⟨e1, -⟩ := ZFSet.pair_inj.1 e
    obtain ⟨e2, -⟩ := ZFSet.pair_inj.1 e1
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e2
    exact ⟨α, hα, _, rfl, cSetV_of_isIncTup_tupV ht⟩
  · rintro ⟨α, hα, a, rfl, rfl⟩
    obtain ⟨τ, hτ⟩ := exists_tmplSetH Hd α a.card
    exact ⟨_, _, _, isIncTup_tupV hS hG hα a,
      (ev_tupV_iff hS hG hρ hα (incIdx hS hG hα a)).2 ⟨τ, ⟨hτ, rfl⟩, rfl⟩⟩

theorem idxP_iff (hS : HSHull S) (hG : IsGenericM S G) (Hd : S) {p : ZFSet.{0}} :
    IdxP (evVal S G (hsData.oneName {Hd.1})) (ltRel S G) p ↔ p ∈ levIdx S G := by
  rw [mem_levIdx]
  constructor
  · rintro ⟨α', c, rfl, hi⟩
    obtain ⟨α, hα, a, rfl, rfl⟩ := (idxK_iff hS hG Hd).1 hi
    exact ⟨α, hα, a, rfl⟩
  · rintro ⟨α, hα, a, rfl⟩
    exact ⟨_, _, rfl, (idxK_iff hS hG Hd).2 ⟨α, hα, a, rfl, rfl⟩⟩

theorem famP_iff (hS : HSHull S) (hG : IsGenericM S G)
    (hH1 : hsData.IsName Hd.1) (hH2 : hsData.HS Hd.1) {z : ZFSet.{0}} :
    FamP (hval S G Hd.1) (evVal S G (hsData.oneName {Hd.1})) (ltRel S G) z ↔
      z ∈ levFam S G Hd := by
  rw [mem_levFam]
  constructor
  · rintro ⟨α', c, s, rfl, hi, H⟩
    obtain ⟨α, hα, a, rfl, rfl⟩ := (idxK_iff hS hG Hd).1 hi
    have hs : s = levSet S G Hd α a := by
      ext y
      rw [H, mem_levSet_iff_levMem hS hG hH1 hH2 hα]
    exact ⟨α, hα, a, by rw [hs]⟩
  · rintro ⟨α, hα, a, rfl⟩
    exact ⟨_, _, _, rfl, (idxK_iff hS hG Hd).2 ⟨α, hα, a, rfl, rfl⟩,
      fun y ↦ mem_levSet_iff_levMem hS hG hH1 hH2 hα a⟩

theorem ordP_iff (hS : HSHull S) (hG : IsGenericM S G)
    (hH1 : hsData.IsName Hd.1) (hH2 : hsData.HS Hd.1) {z : ZFSet.{0}} :
    OrdP (hval S G Hd.1) (evVal S G (hsData.oneName {Hd.1})) (ltRel S G)
        (wbVal S G (hsData.oneName {Hd.1})) z ↔ z ∈ levOrdFam S G Hd := by
  rw [mem_levOrdFam]
  constructor
  · rintro ⟨α', c, s, rfl, hi, H⟩
    obtain ⟨α, hα, a, rfl, rfl⟩ := (idxK_iff hS hG Hd).1 hi
    have hs : s = levOrd S G Hd α a := by
      ext q
      rw [H, mem_levOrd_iff_ordMem hS hG hH1 hH2 hα]
    exact ⟨α, hα, a, by rw [hs]⟩
  · rintro ⟨α, hα, a, rfl⟩
    exact ⟨_, _, _, rfl, (idxK_iff hS hG Hd).2 ⟨α, hα, a, rfl, rfl⟩,
      fun q ↦ mem_levOrd_iff_ordMem hS hG hH1 hH2 hα a⟩

end OnbCohen.HS
