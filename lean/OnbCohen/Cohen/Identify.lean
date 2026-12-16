import OnbCohen.Cohen.Instance
import OnbCohen.Cohen.HF
import OnbCohen.Forcing.ModelZF

/-!
# Identifying the collapsed Cohen data with the concrete one (Push 19, part 3)

Design `stage3-design.md` §12 item 1 (audit O10, Push 19 obligation): for an elementary hull `S`
of the Cohen data (`cohenData`), every condition code is hereditarily finite, hence in `S` and
fixed by the collapse (`coll_code`). So the collapsed conditions and order are the concrete ones
(`PM_iff`, `leM_iff`), and a generic `G` is a set of concrete conditions (`GzOf_subset`,
`mem_GzOf_iff`), whose concrete form `condG S G` is a filter of `Cond Bool` (`condG_down`,
`condG_directed`, `condG_compatible`).

With the countable seed `cohenSeed` (`ω`, `Ȧ`, the `ȧₙ` and the dense sets `sepSet n n'`) the
collapse also fixes `ȧₙ`, `Ȧ` and `sepSet n n'` (`coll_aName`, `coll_bigA`, `coll_sepSet`), and:

* `natZ_mem_val_aName`: `m ∈ aₙ := ȧₙ^G` iff some `p ∈ G` has `p (n, m) = 1`; `aₙ ⊆ ω`;
* `val_aName_injective`: `n ≠ n' → aₙ ≠ aₙ'` (density of `sepSet n n'`);
* `mem_val_bigA`: `A := Ȧ^G = {aₙ : n ∈ ℕ}`; `A ∈ N` and every `aₙ ∈ N`;
* `cohen_summary`: all of this for `S = cohenHull`, `G = genericG S`, together with `N ⊨ ZF`.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.Cohen

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData

/-! ### Codes are hereditarily finite -/

theorem isHF_tri (n m : ℕ) (b : Bool) : IsHF (tri n m b) :=
  isHF_pair (isHF_pair (isHF_natZ n) (isHF_natZ m)) (isHF_natZ _)

theorem isHF_code (p : Cond Bool) : IsHF (code p) := by
  refine isHF_of_finite ?_ fun z hz ↦ ?_
  · refine ((finite_entries p).image fun x ↦ tri x.1 x.2.1 x.2.2).subset ?_
    intro z hz
    obtain ⟨n, m, b, h, rfl⟩ := mem_code.1 hz
    exact ⟨(n, m, b), h, rfl⟩
  · obtain ⟨n, m, b, -, rfl⟩ := mem_code.1 hz
    exact isHF_tri n m b

/-! ### The dense sets separating two rows -/

/-- Conditions deciding some bit differently on rows `n` and `n'`. -/
abbrev SepIdx (n n' : ℕ) : Type :=
  {q : Cond Bool // ∃ m b, q (n, m) = some b ∧ q (n', m) = some (!b)}

/-- The set of codes of conditions deciding some bit differently on rows `n` and `n'`. -/
noncomputable def sepSet (n n' : ℕ) : ZFSet.{0} := ZFSet.range fun q : SepIdx n n' ↦ code q.1

theorem mem_sepSet {n n' : ℕ} {z : ZFSet.{0}} :
    z ∈ sepSet n n' ↔
      ∃ q : Cond Bool, (∃ m b, q (n, m) = some b ∧ q (n', m) = some (!b)) ∧
      z = code q := by
  rw [sepSet, ZFSet.mem_range]
  exact ⟨fun ⟨q, h⟩ ↦ ⟨q.1, q.2, h.symm⟩, fun ⟨q, hq, h⟩ ↦ ⟨⟨q, hq⟩, h.symm⟩⟩

theorem code_mem_sepSet {n n' : ℕ} {q : Cond Bool} :
    code q ∈ sepSet n n' ↔ ∃ m b, q (n, m) = some b ∧ q (n', m) = some (!b) := by
  rw [mem_sepSet]
  exact ⟨fun ⟨q', hq', h⟩ ↦ code_injective h ▸ hq', fun h ↦ ⟨q, h, rfl⟩⟩

/-- `c` extended by `(n, m) ↦ 1` and `(n', m) ↦ 0`. -/
def ext2 (c : Cond Bool) (n n' m : ℕ) : Cond Bool where
  toFun x := if x = (n, m) then some true else if x = (n', m) then some false else c x
  finite_supp := ((c.finite_supp.insert (n, m)).insert (n', m)).subset fun x hx ↦ by
    simp only [Set.mem_insert_iff, Set.mem_ofPred_eq] at hx ⊢
    by_cases h1 : x = (n, m)
    · exact Or.inr (Or.inl h1)
    by_cases h2 : x = (n', m)
    · exact Or.inl h2
    exact Or.inr (Or.inr (by simpa [h1, h2] using hx))

theorem subset_ext2 {c : Cond Bool} {n n' m : ℕ} (h1 : c (n, m) = none) (h2 : c (n', m) = none) :
    c ⊆ ext2 c n n' m := by
  intro x b hb
  change (if x = (n, m) then some true else if x = (n', m) then some false else c x) = some b
  by_cases e1 : x = (n, m)
  · rw [e1, h1] at hb
    exact absurd hb (by simp)
  by_cases e2 : x = (n', m)
  · rw [e2, h2] at hb
    exact absurd hb (by simp)
  simpa only [e1, e2, ↓reduceIte] using hb

theorem ext2_mem_sepSet {c : Cond Bool} {n n' m : ℕ} (hn : n ≠ n') :
    code (ext2 c n n' m) ∈ sepSet n n' := by
  refine code_mem_sepSet.2 ⟨m, true, ?_, ?_⟩
  · change (if (n, m) = (n, m) then some true else _) = _
    simp
  · change (if (n', m) = (n, m) then some true else if (n', m) = (n', m) then some false
      else _) = _
    simp [Ne.symm hn]

/-- For every condition and rows `n`, `n'` some bit position is undecided on both rows. -/
theorem exists_fresh (c : Cond Bool) (n n' : ℕ) :
    ∃ m, c (n, m) = none ∧ c (n', m) = none := by
  have hR : {m | c (n, m) ≠ none ∨ c (n', m) ≠ none}.Finite :=
    (c.finite_supp.image Prod.snd).subset fun m hm ↦ by
      rcases hm with hm | hm
      · exact ⟨(n, m), hm, rfl⟩
      · exact ⟨(n', m), hm, rfl⟩
  obtain ⟨m, hm⟩ := hR.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not] at hm
  exact ⟨m, hm⟩

/-- **Swapping a row with a fresh row gives a compatible condition**: if row `n'` is empty in `q`,
then `q` and `(n n') • q` are compatible (for Push 20's fresh-row argument). -/
theorem compatible_swap_smul {q : Cond Bool} {n n' : ℕ} (h : n' ∉ q.rows) :
    Cond.Compatible q (Equiv.swap n n' • q) := by
  rintro ⟨k, m⟩ b c hb hc
  rw [Cond.smul_apply, Equiv.swap_inv] at hc
  by_cases hk : k = n
  · subst hk
    rw [Equiv.swap_apply_left, Cond.apply_eq_none_of_not_mem_rows h] at hc
    exact absurd hc (by simp)
  by_cases hk' : k = n'
  · subst hk'
    rw [Cond.apply_eq_none_of_not_mem_rows h] at hb
    exact absurd hb (by simp)
  rw [Equiv.swap_apply_of_ne_of_ne hk hk'] at hc
  rw [hb] at hc
  exact Option.some_injective _ hc

/-! ### Elementary hulls of the Cohen data -/

section Hull

variable (S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}) [Countable S]

omit [Countable S] in
/-- Every condition code lies in `S`. -/
theorem code_mem_hull (p : Cond Bool) : code p ∈ S := Hull.mem_of_isHF S (isHF_code p)

/-- **The collapse fixes every condition code.** -/
theorem coll_code (p : Cond Bool) : (coll S ⟨code p, code_mem_hull S p⟩).1 = code p :=
  Hull.collapse_isHF S (isHF_code p)

theorem coll_of_mem_P (x : S) (hx : x.1 ∈ cohenP) : (coll S x).1 = x.1 := by
  obtain ⟨p, hp⟩ := mem_cohenP.1 hx
  obtain ⟨x, hxS⟩ := x
  subst hp
  exact coll_code S p

theorem oneC_val : (oneC S).1 = code emptyC := coll_code S emptyC

/-- A collapsed condition is the collapse of a concrete code. -/
theorem exists_cond_of_PM {w : Hull.Model S} (hw : PM S w) :
    ∃ c : Cond Bool, w = coll S ⟨code c, code_mem_hull S c⟩ := by
  obtain ⟨x, rfl⟩ := exists_coll S w
  obtain ⟨c, hc⟩ := mem_cohenP.1 ((PM_collapse S x).1 hw)
  refine ⟨c, congrArg (coll S) (Subtype.ext hc.symm)⟩

/-- **The collapsed conditions are the concrete codes.** -/
theorem PM_iff (w : Hull.Model S) : PM S w ↔ ∃ p : Cond Bool, w.1 = code p := by
  constructor
  · intro hw
    obtain ⟨c, rfl⟩ := exists_cond_of_PM S hw
    exact ⟨c, coll_code S c⟩
  · rintro ⟨p, hp⟩
    have : w = coll S ⟨code p, code_mem_hull S p⟩ := Subtype.ext (hp.trans (coll_code S p).symm)
    rw [this, PM_collapse]
    exact code_mem_cohenP p

/-- **The collapsed order is the concrete one** (reverse inclusion). -/
theorem leM_iff {w w' : Hull.Model S} (hw : PM S w) (hw' : PM S w') :
    leM S w w' ↔ w'.1 ⊆ w.1 := by
  obtain ⟨c, rfl⟩ := exists_cond_of_PM S hw
  obtain ⟨c', rfl⟩ := exists_cond_of_PM S hw'
  rw [leM_collapse, coll_code, coll_code]
  rfl

/-! ### The generic filter as concrete conditions -/

variable {S} {G : Set (Hull.Model S)}

variable (S G) in
/-- The generic filter as a set of concrete conditions. -/
def condG : Set (Cond Bool) := {p | coll S ⟨code p, code_mem_hull S p⟩ ∈ G}

theorem code_mem_GzOf {p : Cond Bool} : code p ∈ GzOf S G ↔ p ∈ condG S G := by
  have := coll_mem_GzOf S (G := G) (x := ⟨code p, code_mem_hull S p⟩)
  rwa [coll_code] at this

/-- **`G` consists of concrete conditions.** -/
theorem GzOf_subset (hG : IsGenericM S G) : GzOf S G ⊆ cohenP := by
  intro z hz
  rw [GzOf, ZFSet.mem_range] at hz
  obtain ⟨g, rfl⟩ := hz
  obtain ⟨p, hp⟩ := (PM_iff S g.1).1 (hG.subset_PM _ g.2)
  rw [hp]
  exact code_mem_cohenP p

theorem mem_GzOf_iff (hG : IsGenericM S G) {z : ZFSet.{0}} :
    z ∈ GzOf S G ↔ ∃ p ∈ condG S G, z = code p := by
  constructor
  · intro hz
    obtain ⟨p, rfl⟩ := mem_cohenP.1 (GzOf_subset hG hz)
    exact ⟨p, code_mem_GzOf.1 hz, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact code_mem_GzOf.2 hp

theorem emptyC_mem_condG (hG : IsGenericM S G) : emptyC ∈ condG S G := hG.one_mem

theorem one_mem_GzOf (hG : IsGenericM S G) : cohenData.one ∈ GzOf S G :=
  code_mem_GzOf.2 (emptyC_mem_condG hG)

/-- `condG` is closed under restriction. -/
theorem condG_down (hG : IsGenericM S G) {p q : Cond Bool} (hp : p ∈ condG S G) (h : q ⊆ p) :
    q ∈ condG S G :=
  Gp_up hG hp (code_mem_cohenP q) (code_subset_code.2 h)

/-- `condG` is directed. -/
theorem condG_directed (hG : IsGenericM S G) {p q : Cond Bool} (hp : p ∈ condG S G)
    (hq : q ∈ condG S G) : ∃ r ∈ condG S G, p ⊆ r ∧ q ⊆ r := by
  obtain ⟨r, hrG, hrp, hrq⟩ := Gp_directed hG hp hq
  obtain ⟨c, hc⟩ := mem_cohenP.1 (Gp_P hG hrG)
  obtain ⟨r, hrS⟩ := r
  subst hc
  exact ⟨c, hrG, code_subset_code.1 hrp, code_subset_code.1 hrq⟩

/-- Any two conditions of `condG` are compatible. -/
theorem condG_compatible (hG : IsGenericM S G) {p q : Cond Bool} (hp : p ∈ condG S G)
    (hq : q ∈ condG S G) : Cond.Compatible p q := by
  obtain ⟨r, -, hpr, hqr⟩ := condG_directed hG hp hq
  exact Cond.compatible_of_subset hpr hqr

end Hull

/-! ### The Cohen hull: seed and fixed names -/

/-- What a hull needs for the Cohen reals: `ω`, the names `ȧₙ`, `Ȧ` and the dense sets. -/
structure CohenHull (S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}) : Prop where
  omega_mem : ZFSet.omega ∈ S
  aName_mem : ∀ n, aName n ∈ S
  bigA_mem : bigA ∈ S
  sepSet_mem : ∀ n n', sepSet n n' ∈ S

/-- **The seed**: `ω`, `Ȧ`, all `ȧₙ` and all `sepSet n n'` (countable). -/
noncomputable def cohenSeed : Set ZFSet.{0} :=
  insert ZFSet.omega (insert bigA (Set.range aName ∪ Set.range fun x : ℕ × ℕ ↦ sepSet x.1 x.2))

theorem countable_cohenSeed : cohenSeed.Countable :=
  (((Set.countable_range _).union (Set.countable_range _)).insert _).insert _

/-- **The Cohen hull**: a countable elementary hull of the seed. -/
noncomputable def cohenHull : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0} :=
  cohenData.hull cohenSeed countable_cohenSeed

instance : Countable cohenHull := inferInstanceAs (Countable (cohenData.hull _ _))

theorem cohenHull_spec : CohenHull cohenHull := by
  have h := cohenData.subset_hull cohenSeed countable_cohenSeed
  refine ⟨h (by simp [cohenSeed]), fun n ↦ h (by simp [cohenSeed]), h (by simp [cohenSeed]),
    fun n n' ↦ h ?_⟩
  simp only [cohenSeed, Set.mem_insert_iff, Set.mem_union, Set.mem_range]
  exact Or.inr (Or.inr (Or.inr ⟨(n, n'), rfl⟩))

section Fixed

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  (hS : CohenHull S)
include hS

theorem coll_aName (n : ℕ) : (coll S ⟨aName n, hS.aName_mem n⟩).1 = aName n := by
  refine Hull.collapse_eq_self S _ fun y hy ↦ ?_
  obtain ⟨m, p, -, rfl⟩ := mem_aName.1 hy
  have h1 := chk_mem_hull S (Hull.natZ_mem S m)
  refine ⟨Hull.pair_mem S h1 (code_mem_hull S p), ?_⟩
  rw [Hull.collapse_pair S ⟨_, h1⟩ ⟨_, code_mem_hull S p⟩]
  have hc := coll_chk S ⟨natZ m, Hull.natZ_mem S m⟩
  rw [oneC_val S, show (coll S ⟨natZ m, Hull.natZ_mem S m⟩).1 = natZ m from
    Hull.collapse_natZ S m] at hc
  exact congrArg₂ ZFSet.pair hc (coll_code S p)

theorem coll_bigA : (coll S ⟨bigA, hS.bigA_mem⟩).1 = bigA := by
  refine Hull.collapse_eq_self S _ fun y hy ↦ ?_
  obtain ⟨a, ha, rfl⟩ := mem_oneName.1 (show y ∈ cohenData.oneName aSet from hy)
  obtain ⟨n, rfl⟩ := mem_aSet.1 ha
  refine ⟨Hull.pair_mem S (hS.aName_mem n) (code_mem_hull S emptyC), ?_⟩
  exact (Hull.collapse_pair S ⟨_, hS.aName_mem n⟩ ⟨_, code_mem_hull S emptyC⟩).trans
    (congrArg₂ ZFSet.pair (coll_aName hS n) (coll_code S emptyC))

theorem coll_sepSet (n n' : ℕ) : (coll S ⟨sepSet n n', hS.sepSet_mem n n'⟩).1 = sepSet n n' := by
  refine Hull.collapse_eq_self S _ fun y hy ↦ ?_
  obtain ⟨q, -, rfl⟩ := mem_sepSet.1 hy
  exact ⟨code_mem_hull S q, coll_code S q⟩

/-- `sepSet n n'` is dense in `M` (for `n ≠ n'`). -/
theorem denseM_sepSet {n n' : ℕ} (hn : n ≠ n') :
    DenseM S (coll S ⟨sepSet n n', hS.sepSet_mem n n'⟩) := by
  intro w hw
  obtain ⟨c, rfl⟩ := exists_cond_of_PM S hw
  obtain ⟨m, h1, h2⟩ := exists_fresh c n n'
  refine ⟨coll S ⟨code (ext2 c n n' m), code_mem_hull S _⟩, (PM_collapse S _).2
    (code_mem_cohenP _), (leM_collapse S _ _).2 (code_subset_code.2 (subset_ext2 h1 h2)), ?_⟩
  rw [coll_code, coll_sepSet hS]
  exact ext2_mem_sepSet hn

/-! ### Values of the Cohen reals -/

variable {G : Set (Hull.Model S)}

omit hS in
theorem mem_val_aName (hG : IsGenericM S G) (n : ℕ) (z : ZFSet.{0}) :
    z ∈ val (GzOf S G) (aName n) ↔ ∃ m, ∃ p ∈ condG S G, p (n, m) = some true ∧ z = natZ m := by
  rw [mem_val_iff]
  constructor
  · rintro ⟨τ, q, hτ, hq, rfl⟩
    obtain ⟨m, p, hp, rfl, rfl⟩ := pair_mem_aName.1 hτ
    exact ⟨m, p, code_mem_GzOf.1 hq, hp, cohenData.val_chk (one_mem_GzOf hG) _⟩
  · rintro ⟨m, p, hpG, hp, rfl⟩
    exact ⟨_, _, pair_mem_aName.2 ⟨m, p, hp, rfl, rfl⟩, code_mem_GzOf.2 hpG,
      (cohenData.val_chk (one_mem_GzOf hG) _).symm⟩

omit hS in
/-- **`m ∈ aₙ` iff some `p ∈ G` has `p (n, m) = 1`.** -/
theorem natZ_mem_val_aName (hG : IsGenericM S G) (n m : ℕ) :
    natZ m ∈ val (GzOf S G) (aName n) ↔ ∃ p ∈ condG S G, p (n, m) = some true := by
  rw [mem_val_aName hG]
  constructor
  · rintro ⟨m', p, hp, hpm, he⟩
    rw [natZ_injective he]
    exact ⟨p, hp, hpm⟩
  · rintro ⟨p, hp, hpm⟩
    exact ⟨m, p, hp, hpm, rfl⟩

omit hS in
/-- **Each `aₙ` is a subset of `ω`.** -/
theorem val_aName_subset_omega (hG : IsGenericM S G) (n : ℕ) :
    val (GzOf S G) (aName n) ⊆ ZFSet.omega := by
  intro z hz
  obtain ⟨m, -, -, -, rfl⟩ := (mem_val_aName hG n z).1 hz
  exact mem_omega_iff.2 ⟨m, rfl⟩

omit hS in
/-- If `c ∈ G` decides bit `m` of row `k` as `b`, then `m ∈ a_k ↔ b = 1`. -/
theorem natZ_mem_val_aName_iff (hG : IsGenericM S G) {c : Cond Bool} (hc : c ∈ condG S G)
    {k m : ℕ} {b : Bool} (hb : c (k, m) = some b) :
    natZ m ∈ val (GzOf S G) (aName k) ↔ b = true := by
  rw [natZ_mem_val_aName hG]
  constructor
  · rintro ⟨p, hp, hpm⟩
    exact condG_compatible hG hc hp _ _ _ hb hpm
  · rintro rfl
    exact ⟨c, hc, hb⟩

/-- **The Cohen reals are pairwise distinct**: `n ≠ n' → aₙ ≠ aₙ'`. -/
theorem val_aName_injective (hG : IsGenericM S G) :
    Function.Injective fun n ↦ val (GzOf S G) (aName n) := by
  intro n n' heq
  by_contra hn
  obtain ⟨q, hqG, hqx⟩ := hG.meets_dense _ (denseM_sepSet hS hn)
  obtain ⟨c, rfl⟩ := exists_cond_of_PM S (hG.subset_PM _ hqG)
  rw [coll_code, coll_sepSet hS] at hqx
  obtain ⟨m, b, h1, h2⟩ := code_mem_sepSet.1 hqx
  have e1 := natZ_mem_val_aName_iff hG hqG h1
  have e2 := natZ_mem_val_aName_iff hG hqG h2
  simp only at heq
  rw [heq, e2] at e1
  cases b <;> simp at e1

omit hS in
/-- **`A := Ȧ^G = {aₙ : n ∈ ℕ}`.** -/
theorem mem_val_bigA (hG : IsGenericM S G) (z : ZFSet.{0}) :
    z ∈ val (GzOf S G) bigA ↔ ∃ n, z = val (GzOf S G) (aName n) := by
  rw [mem_val_iff]
  constructor
  · rintro ⟨τ, q, hτ, -, rfl⟩
    obtain ⟨a, ha, he⟩ := mem_oneName.1 hτ
    obtain ⟨rfl, -⟩ := ZFSet.pair_inj.1 he
    obtain ⟨n, rfl⟩ := mem_aSet.1 ha
    exact ⟨n, rfl⟩
  · rintro ⟨n, rfl⟩
    exact ⟨aName n, cohenData.one, pair_mem_oneName (aName_mem_aSet n), one_mem_GzOf hG, rfl⟩

/-- **`A ∈ N`.** -/
theorem val_bigA_mem_modelNOf : val (GzOf S G) bigA ∈ modelNOf S G := by
  have := val_coll_mem_modelNOf (S := S) (G := G) (τ := ⟨bigA, hS.bigA_mem⟩) isName_bigA hs_bigA
  rwa [coll_bigA hS] at this

/-- **Each `aₙ ∈ N`.** -/
theorem val_aName_mem_modelNOf (n : ℕ) : val (GzOf S G) (aName n) ∈ modelNOf S G := by
  have := val_coll_mem_modelNOf (S := S) (G := G) (τ := ⟨aName n, hS.aName_mem n⟩)
    (isName_aName n) (hs_aName n)
  rwa [coll_aName hS] at this

end Fixed

/-- **Push 19 summary.** For the Cohen hull `S = cohenHull` and `G = genericG S`: `G` consists of
concrete condition codes, the Cohen reals `aₙ = ȧₙ^G` are pairwise distinct subsets of `ω` lying
in `N`, `A = Ȧ^G = {aₙ : n ∈ ℕ}` lies in `N`, and `N ⊨ ZF`. -/
theorem cohen_summary :
    GzOf cohenHull (genericG cohenHull) ⊆ cohenP ∧
      (∀ n, val (GzOf cohenHull (genericG cohenHull)) (aName n) ⊆ ZFSet.omega) ∧
      Function.Injective (fun n ↦ val (GzOf cohenHull (genericG cohenHull)) (aName n)) ∧
      (∀ z, z ∈ val (GzOf cohenHull (genericG cohenHull)) bigA ↔
        ∃ n, z = val (GzOf cohenHull (genericG cohenHull)) (aName n)) ∧
      (∀ n, val (GzOf cohenHull (genericG cohenHull)) (aName n) ∈
        modelNOf cohenHull (genericG cohenHull)) ∧
      val (GzOf cohenHull (genericG cohenHull)) bigA ∈ modelNOf cohenHull (genericG cohenHull) ∧
      NOf cohenHull (genericG cohenHull) ⊨ ZF Lset := by
  have hG := isGenericM_genericG cohenHull
  exact ⟨GzOf_subset hG, val_aName_subset_omega hG, val_aName_injective cohenHull_spec hG,
    mem_val_bigA hG, val_aName_mem_modelNOf cohenHull_spec, val_bigA_mem_modelNOf cohenHull_spec,
    NOf_ZF hG cohenHull_spec.omega_mem⟩

end OnbCohen.Cohen
