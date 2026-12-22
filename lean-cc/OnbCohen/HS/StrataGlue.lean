import OnbCohen.HS.StrataN

/-!
# Strata glue lemmas (Push H4d, Layer C1; audit H3 D3(iii)–(iv))

Monotonicity, strict-below decompositions, exhaustion, and functionality of the strata
`leSet`/`ltSet` and their families `leFam`/`ltFam` (`HS/Strata.lean`).

## Main results
* `leSet_mono`: `leSet S G Hd β ⊆ leSet S G Hd α` for `β ≤ α`.
* `mem_ltSet_iff_exists_leSet`: for `⊥ < α`, `y ∈ ltSet S G Hd α ↔ ∃ β < α, y ∈ leSet S G Hd β`.
* `mem_ltSet_iff_exists_leSet_ge`: for `α₀ < α`,
  `y ∈ ltSet S G Hd α ↔ ∃ β, α₀ ≤ β ∧ β < α ∧ y ∈ leSet S G Hd β`.
* `exists_mem_leSet`: every `y ∈ hval S G Hd.1` with `y ∈ modelNOf S G` lies in `leSet S G Hd α`
  for some hull stage `α ≥ α₀`.
* `leFam_functional`, `ltFam_functional`: `leFam` and `ltFam` are single-valued.
* Pointwise supports (D3(iii)): `hasSupp_ordZ`, `hasSupp_cSetV`, `hasSupp_levSet`,
  `hasSupp_leSet`, `hasSupp_ltSet`.
* Internal `ω₁` (D3(iv)): `stagesSet S = {ordZ β : StIn S β} = (coll S omega1Z).1`,
  `hasSupp_stagesSet` (support `∅`), and `stagesSet_mem_modelNOf`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Hilbert

section StrataGlue

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)} {Hd : S}

/-- `leSet` is monotone in the stage. -/
theorem leSet_mono (hS : HSHull S) (hG : IsGenericM S G) {β α : Stage} (hβ : StIn S β)
    (hα : StIn S α) (hβα : β ≤ α) : leSet S G Hd β ⊆ leSet S G Hd α := by
  intro y hy
  obtain ⟨hyH, E, hE, hsupp⟩ := (mem_leSet_iff hS hG hβ).1 hy
  exact (mem_leSet_iff hS hG hα).2 ⟨hyH, E, fun ℓ hℓ ↦ (hE ℓ hℓ).trans hβα, hsupp⟩

/-- For `⊥ < α`, `S_{<α}` is the union of `S_{≤β}` over `β < α`. -/
theorem mem_ltSet_iff_exists_leSet (hS : HSHull S) (hG : IsGenericM S G) {α : Stage}
    (hα : StIn S α) (h0 : ⊥ < α) {y : ZFSet.{0}} :
    y ∈ ltSet S G Hd α ↔ ∃ β < α, y ∈ leSet S G Hd β := by
  rw [mem_ltSet_iff hS hG hα]
  constructor
  · rintro (h | ⟨β, hβ, hy⟩)
    · exact ⟨⊥, h0, leSet_eq_iUnion.2 ⟨∅, h⟩⟩
    · exact ⟨β, hβ, hy⟩
  · rintro ⟨β, hβ, hy⟩
    exact Or.inr ⟨β, hβ, hy⟩

/-- The form the chain uses: below `α`, from a base stage `α₀ < α` on. -/
theorem mem_ltSet_iff_exists_leSet_ge (hS : HSHull S) (hG : IsGenericM S G) {α₀ α : Stage}
    (hα : StIn S α) (h0 : α₀ < α) {y : ZFSet.{0}} :
    y ∈ ltSet S G Hd α ↔ ∃ β, α₀ ≤ β ∧ β < α ∧ y ∈ leSet S G Hd β := by
  rw [mem_ltSet_iff_exists_leSet hS hG hα (lt_of_le_of_lt bot_le h0)]
  constructor
  · rintro ⟨β, hβ, hy⟩
    have hmax : max β α₀ < α := max_lt hβ h0
    exact ⟨max β α₀, le_max_right _ _, hmax,
      leSet_mono hS hG (hα.of_lt hS.omega_mem hβ) (hα.of_lt hS.omega_mem hmax)
        (le_max_left _ _) hy⟩
  · rintro ⟨β, -, hβ, hy⟩
    exact ⟨β, hβ, hy⟩

/-- Exhaustion: every element of `H` in `N` is in some `S_{≤α}`, `α` a hull stage `≥ α₀`. -/
theorem exists_mem_leSet (hS : HSHull S) (hG : IsGenericM S G) {α₀ : Stage} (hα₀ : StIn S α₀)
    {y : ZFSet.{0}} (hy : y ∈ hval S G Hd.1) (hyN : y ∈ modelNOf S G) :
    ∃ α, StIn S α ∧ α₀ ≤ α ∧ y ∈ leSet S G Hd α := by
  obtain ⟨β, a, hβ, -, hsupp⟩ := exists_hasSupp_single hS hG hyN
  have hyβ : y ∈ leSet S G Hd β := leSet_eq_iUnion.2 ⟨a, mem_levSet.2 ⟨hy, hsupp⟩⟩
  rcases le_total α₀ β with hle | hle
  · exact ⟨β, hβ, hle, hyβ⟩
  · exact ⟨α₀, hα₀, le_rfl, leSet_mono hS hG hβ hα₀ hle hyβ⟩

/-- `leFam` is functional (single-valued in its second coordinate). -/
theorem leFam_functional {b z z' : ZFSet.{0}} (h : ZFSet.pair b z ∈ leFam S G Hd)
    (h' : ZFSet.pair b z' ∈ leFam S G Hd) : z = z' := by
  obtain ⟨β, -, e⟩ := mem_leFam.1 h
  obtain ⟨β', -, e'⟩ := mem_leFam.1 h'
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e
  obtain ⟨e1, rfl⟩ := ZFSet.pair_inj.1 e'
  obtain rfl := ordZ_injective e1
  rfl

/-- `ltFam` is functional (single-valued in its second coordinate). -/
theorem ltFam_functional {b z z' : ZFSet.{0}} (h : ZFSet.pair b z ∈ ltFam S G Hd)
    (h' : ZFSet.pair b z' ∈ ltFam S G Hd) : z = z' := by
  obtain ⟨α, -, e⟩ := mem_ltFam.1 h
  obtain ⟨α', -, e'⟩ := mem_ltFam.1 h'
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e
  obtain ⟨e1, rfl⟩ := ZFSet.pair_inj.1 e'
  obtain rfl := ordZ_injective e1
  rfl

/-! ### Pointwise supports (audit H3 D3(iii)) -/

/-- `ordZ α` has empty support. -/
theorem hasSupp_ordZ (hS : HSHull S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α) :
    HasSupp S G ∅ (ordZ α) :=
  ⟨⟨hsData.chk (ordZ α), chk_mem_hull S hα⟩, hsData.isName_check _, hsData.hs_check _,
    by rw [val_coll_chkOf hG ⟨_, hα⟩, coll_ordZ hS.omega_mem hα],
    fun π _ ↦ (hsData.mem_sym π _).2 (hsData.actName_check π _)⟩

/-- `cSetV S G α a = {g_{α,n} : n ∈ a}` has support `{α} × a`. -/
theorem hasSupp_cSetV (hS : HSHull S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    (a : Finset ℕ) : HasSupp S G (({α} : Set Stage) ×ˢ (a : Set ℕ)) (cSetV S G α a) := by
  classical
  induction a using Finset.induction_on with
  | empty =>
    rw [cSetV_empty, ← ordZ_bot]
    exact (hasSupp_ordZ hS hG (stIn_bot S)).mono (Set.empty_subset _)
  | insert n a _ ih =>
    have hdef : DefBy (modelNOf S G) ((eqA (0 : Fin 3) 1) ⊔ (memA 0 2))
        fun v ↦ v 0 = v 1 ∨ v 0 ∈ v 2 :=
      (DefBy.eq (0 : Fin 3) 1).or (DefBy.mem 0 2)
    refine hasSupp_of_defBy hG hdef ![gVal S G (α, n), cSetV S G α a] (fun i ↦ ?_)
      (cSetV_mem_modelNOf hS hG hα (insert n a)) fun z ↦ ?_
    · fin_cases i
      · exact (hasSupp_gVal hS hG (ℓ := (α, n)) hα).mono fun ℓ hℓ ↦ by
          obtain rfl : ℓ = (α, n) := hℓ
          exact ⟨rfl, Finset.mem_coe.2 (Finset.mem_insert_self n a)⟩
      · exact ih.mono (Set.prod_mono_right (Finset.coe_subset.2 (Finset.subset_insert n a)))
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, mem_cSetV]
      constructor
      · rintro ⟨m, hm, rfl⟩
        rcases Finset.mem_insert.1 hm with rfl | hm
        · exact Or.inl rfl
        · exact Or.inr ⟨m, hm, rfl⟩
      · rintro (rfl | ⟨m, hm, rfl⟩)
        · exact ⟨n, Finset.mem_insert_self n a, rfl⟩
        · exact ⟨m, Finset.mem_insert_of_mem hm, rfl⟩

/-- The level `levSet S G Hd α a` has support `e ∪ {α} × a`, for any support `e` of `H`. -/
theorem hasSupp_levSet (hS : HSHull S) (hG : IsGenericM S G) (hH1 : hsData.IsName Hd.1)
    (hH2 : hsData.HS Hd.1) {α : Stage} (hα : StIn S α) (a : Finset ℕ) {e : Set Label}
    (he : HasSupp S G e (hval S G Hd.1)) :
    HasSupp S G (e ∪ (({α} : Set Stage) ×ˢ (a : Set ℕ))) (levSet S G Hd α a) := by
  have hN : (modelNOf S G).IsTransitive := isTransitive_modelNOf
  have hω := omega_mem_modelNOf hG hS.omega_mem
  refine hasSupp_of_defBy hG ((defBy_levMemBF hN hω).subst ![1, 2, 3, 4, 5, 0])
    ![hval S G Hd.1, evVal S G (hsData.oneName {Hd.1}), ltRel S G, ordZ α, cSetV S G α a]
    (fun i ↦ ?_) (levSet_mem_modelNOf hS hG hH1 hH2 hα a)
    fun z ↦ mem_levSet_iff_levMem hS hG hH1 hH2 hα a
  fin_cases i
  · exact he.mono Set.subset_union_left
  · exact (hasSupp_evVal hS (oneName_singleton_mem_hull Hd)).mono (Set.empty_subset _)
  · exact (hasSupp_ltRel hS hG).mono (Set.empty_subset _)
  · exact (hasSupp_ordZ hS hG hα).mono (Set.empty_subset _)
  · exact (hasSupp_cSetV hS hG hα a).mono Set.subset_union_right

/-- The stratum `leSet S G Hd β` has the support of `H`. -/
theorem hasSupp_leSet (hS : HSHull S) (hG : IsGenericM S G) (hH1 : hsData.IsName Hd.1)
    (hH2 : hsData.HS Hd.1) {β : Stage} (hβ : StIn S β) {e : Set Label}
    (he : HasSupp S G e (hval S G Hd.1)) : HasSupp S G e (leSet S G Hd β) := by
  have hN : (modelNOf S G).IsTransitive := isTransitive_modelNOf
  refine hasSupp_of_defBy hG ((defBy_leMemBF hN).subst ![1, 2, 0])
    ![levFam S G Hd, ordZ β] (fun i ↦ ?_) (leSet_mem_modelNOf hS hG hH1 hH2 hβ)
    fun z ↦ (leMem_iff hβ).symm
  fin_cases i
  · exact hasSupp_levFam hS hG hH1 hH2 he
  · exact (hasSupp_ordZ hS hG hβ).mono (Set.empty_subset e)

/-- The stratum `ltSet S G Hd α` has the support of `H`. -/
theorem hasSupp_ltSet (hS : HSHull S) (hG : IsGenericM S G) (hH1 : hsData.IsName Hd.1)
    (hH2 : hsData.HS Hd.1) {α : Stage} (hα : StIn S α) {e : Set Label}
    (he : HasSupp S G e (hval S G Hd.1)) : HasSupp S G e (ltSet S G Hd α) := by
  have hN : (modelNOf S G).IsTransitive := isTransitive_modelNOf
  refine hasSupp_of_defBy hG ((defBy_ltMemBF hN).subst ![1, 2, 0])
    ![levFam S G Hd, ordZ α] (fun i ↦ ?_) (ltSet_mem_modelNOf hS hG hH1 hH2 hα)
    fun z ↦ (ltMem_iff hS hG hα).symm
  fin_cases i
  · exact hasSupp_levFam hS hG hH1 hH2 he
  · exact (hasSupp_ordZ hS hG hα).mono (Set.empty_subset e)

/-! ### The internal `ω₁` (audit H3 D3(iv)) -/

/-- The internal `ω₁` of the hull: `{ordZ β : StIn S β}`. -/
noncomputable def stagesSet (S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}) :
    ZFSet.{0} :=
  ZFSet.range fun x : {β : Stage // StIn S β} ↦ ordZ x.1

omit [Countable S] in
theorem mem_stagesSet {z : ZFSet.{0}} :
    z ∈ stagesSet S ↔ ∃ β, StIn S β ∧ z = ordZ β := by
  rw [stagesSet, ZFSet.mem_range]
  exact ⟨fun ⟨x, h⟩ ↦ ⟨x.1, x.2, h.symm⟩, fun ⟨β, hβ, h⟩ ↦ ⟨⟨β, hβ⟩, h.symm⟩⟩

/-- The Mostowski collapse of `omega1Z` in `S` is `stagesSet S`. -/
theorem coll_omega1Z (hS : HSHull S) :
    (coll S ⟨omega1Z, hS.omega1Z_mem⟩).1 = stagesSet S := by
  ext w
  change w ∈ Hull.collapse S ⟨omega1Z, hS.omega1Z_mem⟩ ↔ w ∈ stagesSet S
  rw [Hull.mem_collapse_iff, mem_stagesSet]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨β, hβeq⟩ := mem_omega1Z.1 hy
    have hβ : StIn S β := by
      change ordZ β ∈ S
      rw [← hβeq]
      exact y.2
    refine ⟨β, hβ, ?_⟩
    have hy' : y = ⟨ordZ β, hβ⟩ := Subtype.ext hβeq
    rw [hy']
    exact coll_ordZ hS.omega_mem hβ
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨⟨ordZ β, hβ⟩, ordZ_mem_omega1Z β, coll_ordZ hS.omega_mem hβ⟩

/-- The internal `ω₁` (`stagesSet S`) has empty support. -/
theorem hasSupp_stagesSet (hS : HSHull S) (hG : IsGenericM S G) :
    HasSupp S G ∅ (stagesSet S) :=
  ⟨⟨hsData.chk omega1Z, chk_mem_hull S hS.omega1Z_mem⟩, hsData.isName_check _, hsData.hs_check _,
    by rw [val_coll_chkOf hG ⟨_, hS.omega1Z_mem⟩, coll_omega1Z hS],
    fun π _ ↦ (hsData.mem_sym π _).2 (hsData.actName_check π _)⟩

/-- The internal `ω₁` (`stagesSet S`) is an element of `modelNOf S G`. -/
theorem stagesSet_mem_modelNOf (hS : HSHull S) (hG : IsGenericM S G) :
    stagesSet S ∈ modelNOf S G :=
  (hasSupp_stagesSet hS hG).mem

end StrataGlue

end OnbCohen.HS
