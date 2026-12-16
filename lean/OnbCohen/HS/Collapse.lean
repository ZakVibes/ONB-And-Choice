import OnbCohen.HS.Supports

/-!
# L5 (collapse of supports) and L6 (padding) (Push H1d, checkpoints 2 and 3)

Design `hs-design.md` §4, L5 and L6.

## The name
For a name `x`, a condition `p` and a code `e` of a set of labels,
`collName x p e = {(π u, π r) : π ∈ hsSg e, r ≤ p, ∃ r' ≥ r, (u, r') ∈ x}`
(the memo's `ẏ = ⋃_{π ∈ fix e} π(ẋ↾p)`; pairs are written name first). It is a name
(`isName_collName`), literally fixed by `hsSg e` (`le_sym_collName`), HS when `x` is HS and
`hsSg e` is in the filter (`hs_collName`), and it lies in every hull containing `x`, `code p`
and `e` (`collName_mem_hull`, by definability with the symbols `inSg`, `actR`, `cactR`).

## The value (`val_coll_collName`)
Let `fix e ≤ sym ẋ`, `n ∈ a`, every label of `e` be below stage `β` or in `{β} × a`, and let
`p ∈ G` have `p(β, n, k_ℓ) = ℓ` for every `ℓ ∈ e` below `β`. Then the collapsed
`collName ẋ p E` (with `hsSg E = fix ({β} × a)`) has the same value as the collapsed `ẋ`.
If a pair `(πu, πr)` **of the hull** has `πr ∈ G`, then `πp ∈ G` (its stages are those of `p`,
so its code is in the hull), `p` and `πp` are compatible, hence `π·ℓ = ℓ` for the listed `ℓ`
and `π ∈ fix e ≤ sym ẋ`. So `(πu, πr') ∈ ẋ` with `πr' ≥ πr`. The condition `πr'` need not be in
the hull, but Tarski–Vaught gives some `q` **in the hull** with `(πu, q) ∈ ẋ` and `q ≥ πr`
(`upF`), and `q ∈ G`. No graph of a permutation has to be in the hull.

## Main results
* `HasSupp.collapse_of`: the general form (target `{β} × a` for any finite `a ∋ n` containing
  the stage-`β` rows of `e`).
* `HasSupp.collapse` (**L5**), `HasSupp.collapse_set`.
* `HasSupp.pad` (**L6**), `HasSupp.exists_single_of_le`, `exists_hasSupp_single`.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Forcing.Named OnbCohen.Cohen

/-! ### The name `collName` -/

/-- **The collapsing name** `{(π u, π r) : π ∈ hsSg e, p ⊆ r, ∃ r' ⊆ r, (u, r') ∈ x}`. -/
noncomputable def collName (x : ZFSet.{0}) (p : HCond) (e : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.range fun i : {i : HPerm × HCond × PairIdx x //
      i.1 ∈ hsSg e ∧ p ⊆ i.2.1 ∧ ∃ r' : HCond, i.2.2.1.2.1 = code r' ∧ r' ⊆ i.2.1} ↦
    ZFSet.pair (hsData.actName i.1.1 i.1.2.2.1.1.1) (code (i.1.1 • i.1.2.1))

theorem mem_collName {x e z : ZFSet.{0}} {p : HCond} :
    z ∈ collName x p e ↔ ∃ π ∈ hsSg e, ∃ (u : ZFSet.{0}) (r r' : HCond),
      ZFSet.pair u (code r') ∈ x ∧ p ⊆ r ∧ r' ⊆ r ∧
        z = ZFSet.pair (hsData.actName π u) (code (π • r)) := by
  rw [collName, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨π, r, q⟩, hπ, hpr, r', hr', hsub⟩, rfl⟩
    exact ⟨π, hπ, q.1.1.1, r, r', by rw [← hr']; exact q.2, hpr, hsub, rfl⟩
  · rintro ⟨π, hπ, u, r, r', hx, hpr, hsub, rfl⟩
    exact ⟨⟨⟨π, r, ⟨⟨⟨u, fst_mem_of_pair_mem hx⟩, ⟨code r', snd_mem_of_pair_mem hx⟩⟩, hx⟩⟩,
      hπ, hpr, r', rfl, hsub⟩, rfl⟩

theorem isPair_of_mem_collName {x e z : ZFSet.{0}} {p : HCond} (h : z ∈ collName x p e) :
    IsPair z := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := mem_collName.1 h
  exact isPair_pair _ _

theorem isName_collName {x e : ZFSet.{0}} {p : HCond} (hx : hsData.IsName x) :
    hsData.IsName (collName x p e) := by
  rw [hsData.isName_iff]
  intro z hz
  obtain ⟨π, -, u, r, r', hu, -, -, rfl⟩ := mem_collName.1 hz
  exact ⟨_, _, rfl, code_mem_hsP _,
    hsData.isName_actName π (((hsData.isName_iff' _).1 hx).2 _ _ hu).2⟩

/-- `collName x p e` is literally fixed by `hsSg e`. -/
theorem le_sym_collName (x e : ZFSet.{0}) (p : HCond) :
    hsSg e ≤ hsData.sym (collName x p e) := by
  refine le_sym_of_pairs (hsSg e) (fun _ h ↦ isPair_of_mem_collName h) ?_
  intro ρ hρ τ q h
  obtain ⟨π, hπ, u, r, r', hu, hpr, hsub, he⟩ := mem_collName.1 h
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 he
  rw [← hsData.mul_actName, hsData_act, hact_code, ← mul_smul]
  exact mem_collName.2 ⟨ρ * π, (hsSg e).mul_mem hρ hπ, u, r, r', hu, hpr, hsub, rfl⟩

theorem hs_collName {x e : ZFSet.{0}} {p : HCond} (hx : hsData.HS x)
    (he : hsSg e ∈ hsData.F) : hsData.HS (collName x p e) := by
  rw [hsData.hs_iff]
  refine ⟨hsData.mem_of_le _ _ he (le_sym_collName x e p), fun τ q h ↦ ?_⟩
  obtain ⟨π, -, u, r, r', hu, -, -, he'⟩ := mem_collName.1 h
  rw [(ZFSet.pair_inj.1 he').1]
  exact hsData.hs_actName π (((hsData.hs_iff _).1 hx).2 _ _ hu)

/-! ### Hull membership -/

section Hull

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}}

/-- A finite set of labels with stages in the hull has its code in the hull. -/
theorem labsetZ_mem_hull [Countable S] (hω : ZFSet.omega ∈ S) {E : Finset Label}
    (hE : ∀ ℓ ∈ E, StIn S ℓ.1) : labsetZ E ∈ S := by
  refine finite_mem_hull S ((E.finite_toSet.image labZ).subset fun z hz ↦ ?_) fun z hz ↦ ?_
  · obtain ⟨ℓ, hℓ, rfl⟩ := mem_labsetZ.1 hz
    exact ⟨ℓ, hℓ, rfl⟩
  · obtain ⟨ℓ, hℓ, rfl⟩ := mem_labsetZ.1 hz
    exact (fx_labZ hω (hE ℓ hℓ)).mem

/-- The witness part: `g ∈ sg(e)`, `a = g·u`, `b = g·r`, `r, q ∈ P`, `r ≤ p`, `r ≤ q`,
`(u, q) ∈ x`. -/
noncomputable def collWitnessF : (Lset.sum (Lfrc hsData)).Formula String :=
  hsData.inSgAt "g" "e" ⊓ (hsData.actRAt "g" "u" "a" ⊓ (hsData.cactRAt "g" "r" "b" ⊓
    (PAt hsData "r" ⊓ (PAt hsData "q" ⊓ (leAt hsData "r" "p" ⊓ (leAt hsData "r" "q" ⊓
      pairAt hsData "u" "q" "x"))))))

/-- `∀ z, z ∈ y ↔ ∃ a b, z = (a, b) ∧ ∃ g u r q, collWitnessF`. -/
noncomputable def collNameF : (Lset.sum (Lfrc hsData)).Formula String :=
  allF "z" ((memF "z" "y").iff (exF "a" (exF "b" (Hull.isPairF "z" "a" "b" ⊓
    exF "g" (exF "u" (exF "r" (exF "q" collWitnessF)))))))

theorem realize_collNameF (v : String → ZFSet.{0}) :
    collNameF.Realize v ↔ ∀ z, z ∈ v "y" ↔ ∃ a b, z = ZFSet.pair a b ∧
      ∃ g u r q, hsGOf g ∈ hsSg (v "e") ∧ a = hsData.actName (hsGOf g) u ∧
        b = hact (hsGOf g) r ∧ r ∈ hsP ∧ q ∈ hsP ∧ hsData.le r (v "p") ∧ hsData.le r q ∧
          ZFSet.pair u q ∈ v "x" := by
  simp only [collNameF, collWitnessF, realize_allF, Formula.realize_iff, realize_memF,
    realize_exF, Formula.realize_inf,
    Hull.realize_isPairF (L' := Lfrc hsData) (z := "z") (a := "a") (b := "b") (by decide)
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩,
    realize_inSgAt, realize_actRAt, realize_cactRAt, realize_PAt, realize_leAt, realize_pairAt,
    Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne,
    hsData_gOf, hsData_sgOf, hsData_act, hsData_P]

/-- **`collName x p e ∈ S`** whenever `x`, `code p`, `e ∈ S`. -/
theorem collName_mem_hull (S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0})
    {x e : ZFSet.{0}} (hx : x ∈ S) (he : e ∈ S) {p : HCond} (hp : code p ∈ S) :
    collName x p e ∈ S := by
  let v : String → S := fun s ↦
    if s = "e" then ⟨e, he⟩ else if s = "x" then ⟨x, hx⟩ else ⟨code p, hp⟩
  have key : ∀ c : ZFSet.{0},
      collNameF.Realize (Function.update (Subtype.val ∘ v) "y" c) ↔ c = collName x p e := by
    intro c
    rw [realize_collNameF]
    simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
      Function.update_of_ne, Function.comp_apply, v, ↓reduceIte]
    rw [ZFSet.ext_iff]
    refine forall_congr' fun z ↦ iff_congr Iff.rfl ?_
    rw [mem_collName]
    constructor
    · rintro ⟨a, b, rfl, g, u, r, q, hg, rfl, rfl, hr, hq, hrp, hrq, hu⟩
      obtain ⟨r, rfl⟩ := mem_hsP.1 hr
      obtain ⟨q, rfl⟩ := mem_hsP.1 hq
      exact ⟨hsGOf g, hg, u, r, q, hu, le_code_iff.1 hrp, le_code_iff.1 hrq,
        by rw [hact_code]⟩
    · rintro ⟨π, hπ, u, r, r', hu, hpr, hsub, rfl⟩
      exact ⟨_, _, rfl, hpermGraph π, u, code r, code r',
        by rw [hsGOf_hpermGraph]; exact hπ, by rw [hsGOf_hpermGraph],
        by rw [hsGOf_hpermGraph, hact_code], code_mem_hsP _, code_mem_hsP _,
        le_code_iff.2 hpr, le_code_iff.2 hsub, hu⟩
  obtain ⟨b, hb⟩ := Hull.exists_mem_of_realize S collNameF "y" v ⟨_, (key _).2 rfl⟩
  exact (key _).1 hb ▸ b.2

/-- "`(t, q) ∈ x` and `r ≤ q`" (free variables `"t"`, `"q"`, `"x"`, `"r"`). -/
noncomputable def upF : (Lset.sum (Lfrc hsData)).Formula String :=
  pairAt hsData "t" "q" "x" ⊓ leAt hsData "r" "q"

/-- **A weaker condition of the hull for a hull pair.** If `(τ, q₀) ∈ x` with `s ≤ q₀` and
`τ, x, s ∈ S`, then some `q ∈ S` has `(τ, q) ∈ x` and `s ≤ q`. -/
theorem exists_mem_hull_up {x τ s q₀ : ZFSet.{0}} (hx : x ∈ S) (hτ : τ ∈ S) (hs : s ∈ S)
    (h : ZFSet.pair τ q₀ ∈ x) (hle : hsData.le s q₀) :
    ∃ q : S, ZFSet.pair τ q.1 ∈ x ∧ hsData.le s q.1 := by
  obtain ⟨q, hq⟩ := Hull.exists_mem_of_realize S upF "q"
    (fun a ↦ if a = "t" then ⟨τ, hτ⟩ else if a = "x" then ⟨x, hx⟩ else ⟨s, hs⟩)
    ⟨q₀, by
      simp only [upF, Formula.realize_inf, realize_pairAt, realize_leAt, Function.update_self,
        ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, Function.comp_apply,
        ↓reduceIte]
      exact ⟨h, hle⟩⟩
  simp only [upF, Formula.realize_inf, realize_pairAt, realize_leAt, Function.update_self,
    ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, Function.comp_apply,
    ↓reduceIte] at hq
  exact ⟨q, hq⟩

end Hull

/-! ### The combinatorial core -/

/-- If `p(β, n, k) = ℓ`, `π` fixes row `n` of stage `β`, and `p`, `π • p` are compatible, then
`π` fixes `ℓ`. -/
theorem smul_label_eq_of_compatible {p : HCond} {π : HPerm} {β : Stage} {n k : ℕ} {ℓ : Label}
    (hp : p (β, n, k) = some (Sum.inr ℓ)) (hπ : π β n = n)
    (hc : HCond.Compatible p (π • p)) : π • ℓ = ℓ := by
  have h2 : (π • p) (β, n, k) = some (Sum.inr (π • ℓ)) := by
    have := HCond.smul_apply_self π p β n k
    rw [hπ, hp] at this
    exact this
  exact (Sum.inr.inj (hc _ _ _ hp h2)).symm

section Main

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- **Density for L5**: one condition of the generic lists, in row `n` of stage `β`, every
label of a finite set of labels below `β`. -/
theorem exists_condG_rows (hS : HSHull S) (hG : IsGenericM S G) {β : Stage} (hβ : StIn S β)
    (n : ℕ) (F : Finset Label) (hF : ∀ ℓ ∈ F, ℓ.1 < β) :
    ∃ p ∈ condG S G, ∀ ℓ ∈ F, ∃ k, p (β, n, k) = some (Sum.inr ℓ) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨∅, empty_mem_condG hG, by simp⟩
  | insert ℓ F _ ih =>
    obtain ⟨p, hp, hpF⟩ := ih fun ℓ' h ↦ hF ℓ' (Finset.mem_insert_of_mem h)
    obtain ⟨k, hk⟩ := exists_cOf_eq hS hG hβ n (v := Sum.inr ℓ)
      (hF ℓ (Finset.mem_insert_self _ _))
    obtain ⟨q, hq, hqk⟩ := exists_condG_cOf hG hβ n k
    obtain ⟨r, hr, hpr, hqr⟩ := condG_directed hG hp hq
    refine ⟨r, hr, fun ℓ' hℓ' ↦ ?_⟩
    rcases Finset.mem_insert.1 hℓ' with rfl | h'
    · exact ⟨k, hqr _ _ (hk ▸ hqk)⟩
    · obtain ⟨k', hk'⟩ := hpF ℓ' h'
      exact ⟨k', hpr _ _ hk'⟩

/-- **The value of the collapsed `collName`** (the heart of L5). -/
theorem val_coll_collName (hS : HSHull S) (hG : IsGenericM S G) {σ : S}
    (hσ : hsData.IsName σ.1) {e : Set Label} (hfix : fix e ≤ hsData.sym σ.1) {β : Stage}
    {n : ℕ} {a : Set ℕ} (hn : n ∈ a) (he : ∀ ℓ ∈ e, ℓ.1 < β ∨ (ℓ.1 = β ∧ ℓ.2 ∈ a))
    {p : HCond} (hp : p ∈ condG S G)
    (hpe : ∀ ℓ ∈ e, ℓ.1 < β → ∃ k, p (β, n, k) = some (Sum.inr ℓ))
    {E : ZFSet.{0}} (hE : E ∈ S) (hsg : hsSg E = fix (({β} : Set Stage) ×ˢ a)) :
    val (GzOf S G) (coll S ⟨collName σ.1 p E, collName_mem_hull S σ.2 hE hp.1⟩).1 =
      val (GzOf S G) (coll S σ).1 := by
  ext z
  rw [mem_val_coll S (σ := ⟨collName σ.1 p E, _⟩) (isName_collName hσ), mem_val_coll S hσ]
  constructor
  · rintro ⟨τ, s, hτs, hsG, rfl⟩
    obtain ⟨π, hπ, u, r, r', hx, hpr, hsub, hpair⟩ := mem_collName.1 hτs
    obtain ⟨hτ, hs⟩ := ZFSet.pair_inj.1 hpair
    rw [hsg] at hπ
    have hs' : (⟨code (π • r), hs ▸ s.2⟩ : S) = s := Subtype.ext hs.symm
    have hπr : π • r ∈ condG S G := ⟨hs ▸ s.2, by rw [hs']; exact hsG⟩
    have hπp : π • p ∈ condG S G :=
      condG_down hS.omega_mem hG hπr (HCond.smul_subset_smul hpr)
    have hc := condG_compatible hG hp hπp
    have hπn : π β n = n := mem_fix'.1 hπ β n ⟨rfl, hn⟩
    have hπe : π ∈ fix e := by
      rw [mem_fix]
      intro ℓ hℓ
      rcases he ℓ hℓ with h | ⟨h1, h2⟩
      · obtain ⟨k, hk⟩ := hpe ℓ hℓ h
        exact smul_label_eq_of_compatible hk hπn hc
      · exact hπ ℓ ⟨h1, h2⟩
    have hσfix : hsData.actName π σ.1 = σ.1 := (hsData.mem_sym π _).1 (hfix hπe)
    have hmem : ZFSet.pair τ.1 (code (π • r')) ∈ σ.1 := by
      rw [← hσfix, hsData.pair_mem_actName]
      exact ⟨u, code r', hx, hτ, by rw [hsData_act, hact_code]⟩
    obtain ⟨q, hq1, hq2⟩ := exists_mem_hull_up σ.2 τ.2 s.2 hmem
      (by rw [hs]; exact le_code_iff.2 (HCond.smul_subset_smul hsub))
    have hqP : q.1 ∈ hsData.P := (((hsData.isName_iff' _).1 hσ).2 _ _ hq1).1
    exact ⟨τ, q, hq1, Gp_up hG hsG hqP hq2, rfl⟩
  · rintro ⟨τ, s, hτs, hsG, rfl⟩
    obtain ⟨r', hr'⟩ := mem_hsP.1 (Gp_P hG hsG)
    have hs' : (⟨code r', hr' ▸ s.2⟩ : S) = s := Subtype.ext hr'
    have hr'G : r' ∈ condG S G := ⟨hr' ▸ s.2, by rw [hs']; exact hsG⟩
    obtain ⟨r, hr, hpr, hr'r⟩ := condG_directed hG hp hr'G
    refine ⟨τ, ⟨code r, hr.1⟩, mem_collName.2 ⟨1, one_mem _, τ.1, r, r', hr' ▸ hτs, hpr, hr'r,
      by rw [hsData.one_actName, one_smul]⟩, hr.2, rfl⟩

/-! ### L5 -/

/-- **L5, general form.** If `x` has the finite support `e`, `β` is a stage of the hull, and
every label of `e` is below `β` or in `{β} × a` (`a` finite, nonempty), then `x` has support
`{β} × a`. -/
theorem HasSupp.collapse_of (hS : HSHull S) (hG : IsGenericM S G) {e : Set Label}
    {x : ZFSet.{0}} (h : HasSupp S G e x) (hfin : e.Finite) {β : Stage} (hβ : StIn S β)
    {a : Finset ℕ} (ha : a.Nonempty) (he : ∀ ℓ ∈ e, ℓ.1 < β ∨ (ℓ.1 = β ∧ ℓ.2 ∈ a)) :
    HasSupp S G (({β} : Set Stage) ×ˢ (a : Set ℕ)) x := by
  classical
  obtain ⟨σ, h1, h2, rfl, h4⟩ := h
  obtain ⟨n, hn⟩ := ha
  obtain ⟨p, hp, hpF⟩ := exists_condG_rows hS hG hβ n (hfin.toFinset.filter fun ℓ ↦ ℓ.1 < β)
    (fun ℓ hℓ ↦ (Finset.mem_filter.1 hℓ).2)
  let E' : Finset Label := ({β} : Finset Stage) ×ˢ a
  have hcoe : (E' : Set Label) = ({β} : Set Stage) ×ˢ (a : Set ℕ) := by
    simp only [E', Finset.coe_product, Finset.coe_singleton]
  have hE'S : labsetZ E' ∈ S := labsetZ_mem_hull hS.omega_mem fun ℓ hℓ ↦ by
    rw [Finset.mem_product, Finset.mem_singleton] at hℓ
    rw [hℓ.1]
    exact hβ
  have hsg : hsSg (labsetZ E') = fix (({β} : Set Stage) ×ˢ (a : Set ℕ)) := by
    rw [hsSg_labsetZ, hcoe]
  refine ⟨⟨collName σ.1 p (labsetZ E'), collName_mem_hull S σ.2 hE'S hp.1⟩,
    isName_collName h1, hs_collName h2 ?_, ?_, ?_⟩
  · rw [hsSg_labsetZ]
    exact fix_mem_hsData_F E'
  · exact val_coll_collName hS hG h1 h4 (a := (a : Set ℕ)) hn he hp
      (fun ℓ hℓ hlt ↦ hpF ℓ (Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 hℓ, hlt⟩)) hE'S hsg
  · rw [← hsg]
    exact le_sym_collName _ _ _

/-- **L5 (collapse of supports).** If `x` has the finite support `e`, all stages of `e` are
`≤ β` (a stage of the hull), and the stage-`β` part `a` of `e` is nonempty, then `x` has
support `{β} × a`. -/
theorem HasSupp.collapse (hS : HSHull S) (hG : IsGenericM S G) {e : Set Label}
    {x : ZFSet.{0}} (h : HasSupp S G e x) (hfin : e.Finite) {β : Stage} (hβ : StIn S β)
    (hle : ∀ ℓ ∈ e, ℓ.1 ≤ β) {a : Finset ℕ} (ha : a.Nonempty)
    (hae : ∀ n, n ∈ a ↔ (β, n) ∈ e) :
    HasSupp S G (({β} : Set Stage) ×ˢ (a : Set ℕ)) x := by
  refine h.collapse_of hS hG hfin hβ ha fun ℓ hℓ ↦ ?_
  rcases lt_or_eq_of_le (hle ℓ hℓ) with h' | h'
  · exact Or.inl h'
  · refine Or.inr ⟨h', (hae _).2 ?_⟩
    rw [← h']
    exact hℓ

/-- **L5 with the stage-`β` part as a set.** -/
theorem HasSupp.collapse_set (hS : HSHull S) (hG : IsGenericM S G) {e : Set Label}
    {x : ZFSet.{0}} (h : HasSupp S G e x) (hfin : e.Finite) {β : Stage} (hβ : StIn S β)
    (hle : ∀ ℓ ∈ e, ℓ.1 ≤ β) (hne : ∃ n, (β, n) ∈ e) :
    HasSupp S G (({β} : Set Stage) ×ˢ {n | (β, n) ∈ e}) x := by
  have hf : {n | (β, n) ∈ e}.Finite :=
    hfin.preimage (Prod.mk_right_injective β).injOn
  have := h.collapse hS hG hfin hβ hle (a := hf.toFinset)
    (by obtain ⟨n, hn⟩ := hne; exact ⟨n, hf.mem_toFinset.2 hn⟩)
    (fun n ↦ hf.mem_toFinset)
  rwa [hf.coe_toFinset] at this

/-! ### L6 -/

/-- **L6 (padding).** A finite support below a stage `α` of the hull can be replaced by
`{α} × a` for any finite nonempty `a`. -/
theorem HasSupp.pad (hS : HSHull S) (hG : IsGenericM S G) {e : Set Label} {x : ZFSet.{0}}
    (h : HasSupp S G e x) (hfin : e.Finite) {α : Stage} (hα : StIn S α)
    (hlt : ∀ ℓ ∈ e, ℓ.1 < α) {a : Finset ℕ} (ha : a.Nonempty) :
    HasSupp S G (({α} : Set Stage) ×ˢ (a : Set ℕ)) x :=
  h.collapse_of hS hG hfin hα ha fun ℓ hℓ ↦ Or.inl (hlt ℓ hℓ)

/-- A finite support below a stage `α` of the hull can be replaced by the single label
`(α, 0)`. -/
theorem HasSupp.pad_single (hS : HSHull S) (hG : IsGenericM S G) {e : Set Label}
    {x : ZFSet.{0}} (h : HasSupp S G e x) (hfin : e.Finite) {α : Stage} (hα : StIn S α)
    (hlt : ∀ ℓ ∈ e, ℓ.1 < α) : HasSupp S G {(α, 0)} x := by
  have := h.pad hS hG hfin hα hlt (a := {0}) (Finset.singleton_nonempty 0)
  rwa [Finset.coe_singleton, Set.singleton_prod_singleton] at this

/-- **L6 from a support below `α`** (not assumed finite): the support `lowLabels α` can be
replaced by `{α} × a` for any finite nonempty `a`. -/
theorem HasSupp.pad_of_lowFix (hS : HSHull S) (hG : IsGenericM S G) {x : ZFSet.{0}} {α : Stage}
    (h : HasSupp S G (lowLabels α) x) (hα : StIn S α) {a : Finset ℕ} (ha : a.Nonempty) :
    HasSupp S G (({α} : Set Stage) ×ˢ (a : Set ℕ)) x := by
  obtain ⟨σ, h1, h2, h3, h4⟩ := h
  obtain ⟨E, -, hlt, hE⟩ := exists_finset_fix_le_sym_of_lowFix σ h2 h4
  exact HasSupp.pad (e := (E : Set Label)) hS hG ⟨σ, h1, h2, h3, hE⟩ E.finite_toSet hα
    (fun ℓ hℓ ↦ hlt ℓ (Finset.mem_coe.1 hℓ)) ha

/-- **A finite support `⊆ (α+1) × ω` gives a single-stage support `{α} × a`**, `a` finite and
nonempty. -/
theorem HasSupp.exists_single_of_le (hS : HSHull S) (hG : IsGenericM S G) {e : Set Label}
    {x : ZFSet.{0}} (h : HasSupp S G e x) (hfin : e.Finite) {α : Stage} (hα : StIn S α)
    (hle : ∀ ℓ ∈ e, ℓ.1 ≤ α) :
    ∃ a : Finset ℕ, a.Nonempty ∧ HasSupp S G (({α} : Set Stage) ×ˢ (a : Set ℕ)) x := by
  classical
  refine ⟨insert 0 (hfin.toFinset.image Prod.snd), Finset.insert_nonempty _ _,
    h.collapse_of hS hG hfin hα (Finset.insert_nonempty _ _) fun ℓ hℓ ↦ ?_⟩
  rcases lt_or_eq_of_le (hle ℓ hℓ) with h' | h'
  · exact Or.inl h'
  · exact Or.inr ⟨h', Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 hℓ))⟩

/-- **Every element of `N` has a single-stage support** `{α} × a` with `α` a stage of the hull
and `a` finite and nonempty. -/
theorem exists_hasSupp_single (hS : HSHull S) (hG : IsGenericM S G) {x : ZFSet.{0}}
    (hx : x ∈ modelNOf S G) :
    ∃ (α : Stage) (a : Finset ℕ), StIn S α ∧ a.Nonempty ∧
      HasSupp S G (({α} : Set Stage) ×ˢ (a : Set ℕ)) x := by
  obtain ⟨E, hE, hsupp⟩ := exists_hasSupp_finset hx
  obtain ⟨α, hα, hle⟩ := exists_stage_bound E hE
  obtain ⟨a, ha, h⟩ := hsupp.exists_single_of_le hS hG E.finite_toSet hα hle
  exact ⟨α, a, hα, ha, h⟩

/-- `x ∈ N` iff `x` has a single-stage support at a stage of the hull. -/
theorem mem_modelNOf_iff_single (hS : HSHull S) (hG : IsGenericM S G) {x : ZFSet.{0}} :
    x ∈ modelNOf S G ↔ ∃ (α : Stage) (a : Finset ℕ), StIn S α ∧ a.Nonempty ∧
      HasSupp S G (({α} : Set Stage) ×ˢ (a : Set ℕ)) x :=
  ⟨exists_hasSupp_single hS hG, fun ⟨_, _, _, _, h⟩ ↦ h.mem⟩

end Main

end OnbCohen.HS
