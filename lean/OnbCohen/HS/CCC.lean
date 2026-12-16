import OnbCohen.HS.Hull

/-!
# The countable chain condition for the flat Holy–Schilhan conditions (Push H2a)

Lemma L10 of `hs-design.md` §4, in `V`, and the tools that L11 step 1 will use.

* `exists_uncountable_deltaSystem`: the Δ-system lemma for an uncountable family of finite sets
  (Mathlib has none for infinite families).
* Regularity of `ω₁` for `Stage`: `exists_stage_gt_of_countable`, `exists_stage_gt_seq`;
  `not_countable_stage`, `not_countable_omega1Z`.
* `HCond.countable_of_antichain`: **ccc**. Its set form `countable_of_antichainZ` and the hull
  corollary `antichain_subset_hull`.
* `HCond.exists_maximal_antichain`: a dense set contains a countable predense antichain.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Forcing.Named

/-! ### The Δ-system lemma -/

/-- If every point lies in only countably many members of an uncountable family of finite sets,
there is an uncountable pairwise disjoint subfamily (a maximal one, by Zorn). -/
theorem exists_uncountable_pairwise_disjoint {ι α : Type*} (f : ι → Finset α)
    (s : Set ι) (hs : ¬ s.Countable) (hpt : ∀ a, {i | i ∈ s ∧ a ∈ f i}.Countable) :
    ∃ t : Set ι, t ⊆ s ∧ ¬ t.Countable ∧ t.Pairwise fun i j ↦ Disjoint (f i) (f j) := by
  obtain ⟨t, ht, hmax⟩ := zorn_subset
    {t : Set ι | t ⊆ s ∧ t.Pairwise fun i j ↦ Disjoint (f i) (f j)}
    fun c hc hchain ↦ ⟨⋃₀ c, ⟨Set.sUnion_subset fun t ht ↦ (hc ht).1,
      (Set.pairwise_sUnion hchain.directedOn).2 fun t ht ↦ (hc ht).2⟩,
      fun t ht ↦ Set.subset_sUnion_of_mem ht⟩
  · refine ⟨t, ht.1, fun htc ↦ ?_, ht.2⟩
    have hB : (⋃ i ∈ t, ⋃ a ∈ (f i : Set α), {j | j ∈ s ∧ a ∈ f j}).Countable :=
      htc.biUnion fun i _ ↦ (f i).countable_toSet.biUnion fun a _ ↦ hpt a
    obtain ⟨i, his, hi⟩ :
        ∃ i ∈ s, i ∉ (⋃ i ∈ t, ⋃ a ∈ (f i : Set α), {j | j ∈ s ∧ a ∈ f j}) ∪ t := by
      by_contra hcon
      push Not at hcon
      exact hs ((hB.union htc).mono hcon)
    have hiB : ∀ j ∈ t, Disjoint (f i) (f j) := by
      intro j hj
      rw [Finset.disjoint_left]
      intro a hai haj
      exact hi (Or.inl (Set.mem_biUnion hj (Set.mem_biUnion (Finset.mem_coe.2 haj) ⟨his, hai⟩)))
    have hins : insert i t ∈ {t : Set ι | t ⊆ s ∧ t.Pairwise fun i j ↦ Disjoint (f i) (f j)} :=
      ⟨Set.insert_subset his ht.1, Set.pairwise_insert.2
        ⟨ht.2, fun j hj _ ↦ ⟨hiB j hj, (hiB j hj).symm⟩⟩⟩
    exact hi (Or.inr (hmax hins (Set.subset_insert i t) (Set.mem_insert i t)))

/-- The Δ-system lemma for an uncountable family of finite sets of one size `n`. -/
theorem exists_uncountable_deltaSystem_card {ι α : Type*} [DecidableEq α] (n : ℕ) :
    ∀ (f : ι → Finset α) (s : Set ι), ¬ s.Countable → (∀ i ∈ s, (f i).card = n) →
      ∃ (r : Finset α) (t : Set ι), t ⊆ s ∧ ¬ t.Countable ∧
        ∀ i ∈ t, ∀ j ∈ t, i ≠ j → f i ∩ f j = r := by
  induction n with
  | zero =>
    intro f s hs hc
    exact ⟨∅, s, subset_rfl, hs, fun i hi j _ _ ↦ by
      rw [Finset.card_eq_zero.1 (hc i hi), Finset.empty_inter]⟩
  | succ n ih =>
    intro f s hs hc
    by_cases hA : ∃ a, ¬ {i | i ∈ s ∧ a ∈ f i}.Countable
    · obtain ⟨a, ha⟩ := hA
      obtain ⟨r, t, hts, htc, hr⟩ := ih (fun i ↦ (f i).erase a) _ ha (fun i hi ↦ by
        rw [Finset.card_erase_of_mem hi.2, hc i hi.1]
        rfl)
      refine ⟨insert a r, t, fun i hi ↦ (hts hi).1, htc, fun i hi j hj hij ↦ ?_⟩
      calc f i ∩ f j = insert a ((f i).erase a) ∩ insert a ((f j).erase a) := by
            rw [Finset.insert_erase (hts hi).2, Finset.insert_erase (hts hj).2]
        _ = insert a r := by rw [← Finset.insert_inter_distrib, hr i hi j hj hij]
    · push Not at hA
      obtain ⟨t, hts, htc, hd⟩ := exists_uncountable_pairwise_disjoint f s hs hA
      exact ⟨∅, t, hts, htc, fun i hi j hj hij ↦
        Finset.disjoint_iff_inter_eq_empty.1 (hd hi hj hij)⟩

/-- **The Δ-system lemma.** An uncountable family of finite sets has an uncountable subfamily
whose members pairwise intersect in one fixed finite set `r` (the root). The family is indexed:
`f` need not be injective. -/
theorem exists_uncountable_deltaSystem {ι α : Type*} [DecidableEq α] (f : ι → Finset α)
    (s : Set ι) (hs : ¬ s.Countable) :
    ∃ (r : Finset α) (t : Set ι), t ⊆ s ∧ ¬ t.Countable ∧
      ∀ i ∈ t, ∀ j ∈ t, i ≠ j → f i ∩ f j = r := by
  obtain ⟨n, hn⟩ : ∃ n, ¬ {i | i ∈ s ∧ (f i).card = n}.Countable := by
    by_contra hcon
    push Not at hcon
    have hsub : s ⊆ ⋃ n, {i | i ∈ s ∧ (f i).card = n} :=
      fun i hi ↦ Set.mem_iUnion.2 ⟨(f i).card, hi, rfl⟩
    exact hs ((Set.countable_iUnion hcon).mono hsub)
  obtain ⟨r, t, hts, htc, hr⟩ := exists_uncountable_deltaSystem_card n f _ hn fun i hi ↦ hi.2
  exact ⟨r, t, fun i hi ↦ (hts hi).1, htc, hr⟩

/-! ### `ω₁` is uncountable and regular -/

theorem not_countable_stage : ¬ Countable Stage := by
  rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType, Cardinal.card_ord, not_le]
  exact Cardinal.aleph0_lt_aleph_one

/-- Every stage has countably many predecessors. -/
theorem countable_Iio_stage (β : Stage) : (Set.Iio β).Countable := by
  have hlt : Cardinal.mk (Set.Iio β) < Cardinal.aleph 1 := by
    have h := Cardinal.mk_Iio_lt β (by rw [Cardinal.mk_toType, Ordinal.type_toType]; simp)
    rwa [Cardinal.mk_toType, Cardinal.card_ord] at h
  rw [← Set.countable_coe_iff, ← Cardinal.mk_le_aleph0_iff]
  exact Cardinal.lt_aleph_one_iff.1 hlt

theorem countable_Iic_stage (β : Stage) : (Set.Iic β).Countable := by
  rw [← Set.insert_Iio]
  exact (countable_Iio_stage β).insert β

/-- **Regularity of `ω₁`** (set form): a countable set of stages has a strict upper bound, which
can be taken `> ⊥`. -/
theorem exists_stage_gt_of_countable (s : Set Stage) (hs : s.Countable) :
    ∃ α : Stage, ⊥ < α ∧ ∀ β ∈ s, β < α := by
  have hU : (⋃ β ∈ insert ⊥ s, Set.Iic β).Countable :=
    (hs.insert ⊥).biUnion fun β _ ↦ countable_Iic_stage β
  obtain ⟨α, hα⟩ : ∃ α, α ∉ ⋃ β ∈ insert ⊥ s, Set.Iic β := by
    by_contra hcon
    push Not at hcon
    exact not_countable_stage (Set.countable_univ_iff.1 (hU.mono fun α _ ↦ hcon α))
  have h : ∀ β ∈ insert ⊥ s, β < α := fun β hβ ↦
    not_le.1 fun hle ↦ hα (Set.mem_biUnion hβ hle)
  exact ⟨α, h ⊥ (Set.mem_insert _ _), fun β hβ ↦ h β (Set.mem_insert_of_mem _ hβ)⟩

/-- **Regularity of `ω₁`** (sequence form). -/
theorem exists_stage_gt_seq (f : ℕ → Stage) : ∃ α : Stage, ⊥ < α ∧ ∀ n, f n < α := by
  obtain ⟨α, h0, h⟩ := exists_stage_gt_of_countable _ (Set.countable_range f)
  exact ⟨α, h0, fun n ↦ h _ (Set.mem_range_self n)⟩

/-- `ω₁` is uncountable in `V`. -/
theorem not_countable_omega1Z : ¬ (omega1Z.toSet).Countable := by
  intro h
  have he : omega1Z.toSet = ordZ '' Set.univ := by
    ext z
    change z ∈ omega1Z ↔ _
    rw [mem_omega1Z, Set.image_univ, Set.mem_range]
    exact ⟨fun ⟨β, h⟩ ↦ ⟨β, h.symm⟩, fun ⟨β, h⟩ ↦ ⟨β, h.symm⟩⟩
  rw [he] at h
  exact not_countable_stage (Set.countable_univ_iff.1
    (Set.countable_of_injective_of_countable_image ordZ_injective.injOn h))

/-- `ω₁` is uncountable in `V`, in the enumeration form of `subset_hull_of_countable`. -/
theorem not_enum_omega1Z : ¬ ∃ g : ℕ → ZFSet.{0}, ∀ y ∈ omega1Z, ∃ n, g n = y := by
  rintro ⟨g, hg⟩
  exact not_countable_omega1Z ((Set.countable_range g).mono fun y hy ↦ hg y hy)

/-! ### ccc -/

/-- The legal values at a stage form a countable set. -/
theorem countable_typed (β : Stage) : {v : Val | Val.Typed β v}.Countable := by
  refine ((Set.countable_range (Sum.inl : Bool → Val)).union
    (((countable_Iio_stage β).prod (Set.countable_univ (α := ℕ))).image Sum.inr)).mono ?_
  rintro (b | ℓ) hv
  · exact Or.inl ⟨b, rfl⟩
  · exact Or.inr ⟨ℓ, ⟨hv, Set.mem_univ _⟩, rfl⟩

/-- An uncountable set of conditions has an uncountable subset whose members agree on a given
finite set of positions (there are countably many possible values at each position). -/
theorem HCond.exists_uncountable_agree (r : Finset (Stage × ℕ × ℕ)) :
    ∀ t : Set HCond, ¬ t.Countable →
      ∃ t' ⊆ t, ¬ t'.Countable ∧ ∀ p ∈ t', ∀ q ∈ t', ∀ x ∈ r, p x = q x := by
  classical
  induction r using Finset.induction_on with
  | empty => exact fun t ht ↦ ⟨t, subset_rfl, ht, by simp⟩
  | insert x r _ ih =>
    intro t ht
    obtain ⟨t₁, ht₁, hc₁, hag⟩ := ih t ht
    obtain ⟨o, ho⟩ : ∃ o : Option Val, ¬ {p | p ∈ t₁ ∧ p x = o}.Countable := by
      by_contra hcon
      push Not at hcon
      have hC : (insert none (some '' {v : Val | Val.Typed x.1 v})).Countable :=
        ((countable_typed x.1).image some).insert none
      suffices hsub : t₁ ⊆ ⋃ o ∈ insert none (some '' {v : Val | Val.Typed x.1 v}),
          {p | p ∈ t₁ ∧ p x = o} from hc₁ ((hC.biUnion fun o _ ↦ hcon o).mono hsub)
      intro p hp
      refine Set.mem_biUnion (x := p x) ?_ ⟨hp, rfl⟩
      rcases h : p x with _ | v
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _
          ⟨v, p.typed' (β := x.1) (n := x.2.1) (k := x.2.2) h, rfl⟩
    refine ⟨{p | p ∈ t₁ ∧ p x = o}, fun p hp ↦ ht₁ hp.1, ho, fun p hp q hq y hy ↦ ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · rw [hp.2, hq.2]
    · exact hag p hp.1 q hq.1 y hy

/-- **L10 (ccc).** A set of pairwise incompatible conditions is countable. -/
theorem HCond.countable_of_antichain (A : Set HCond)
    (hA : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ HCond.Compatible p q) : A.Countable := by
  classical
  by_contra hunc
  obtain ⟨r, t, htA, htc, hr⟩ :=
    exists_uncountable_deltaSystem (fun p : HCond ↦ p.finite_supp.toFinset) A hunc
  obtain ⟨t', ht't, hc', hag⟩ := HCond.exists_uncountable_agree r t htc
  obtain ⟨p, hp, q, hq, hpq⟩ : ∃ p ∈ t', ∃ q ∈ t', p ≠ q := by
    by_contra hcon
    push Not at hcon
    exact hc' (Set.Subsingleton.finite fun p hp q hq ↦ hcon p hp q hq).countable
  refine hA p (htA (ht't hp)) q (htA (ht't hq)) hpq fun x v w hv hw ↦ ?_
  have hx : x ∈ r := by
    rw [← hr p (ht't hp) q (ht't hq) hpq, Finset.mem_inter, Set.Finite.mem_toFinset,
      Set.Finite.mem_toFinset]
    exact ⟨by simp [hv], by simp [hw]⟩
  have h := hag p hp q hq x hx
  rw [hv, hw] at h
  exact Option.some.inj h

/-- **ccc, set form.** A set of conditions whose distinct members have no common extension is
countable, in the form `subset_hull_of_countable` wants. -/
theorem countable_of_antichainZ {A : ZFSet.{0}} (hAP : ∀ x ∈ A, x ∈ hsP)
    (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ ∃ r ∈ hsP, hsData.le r x ∧ hsData.le r y) :
    ∃ g : ℕ → ZFSet.{0}, ∀ y ∈ A, ∃ n, g n = y := by
  have hc : {p : HCond | code p ∈ A}.Countable :=
    HCond.countable_of_antichain _ fun p hp q hq hpq hcomp ↦
      hA _ hp _ hq (fun h ↦ hpq (code_injective h))
        ⟨code (p ∪ q), code_mem_hsP _, le_code_iff.2 (HCond.subset_union_left p q),
          le_code_iff.2 (HCond.subset_union_right hcomp)⟩
  obtain ⟨g, hg⟩ := Set.countable_iff_exists_subset_range.1 (hc.image code)
  refine ⟨g, fun y hy ↦ ?_⟩
  obtain ⟨p, rfl⟩ := mem_hsP.1 (hAP y hy)
  exact hg ⟨p, hy, rfl⟩

/-- **An antichain of the hull is a subset of the hull.** -/
theorem antichain_subset_hull {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}}
    (hω : ZFSet.omega ∈ S) {A : ZFSet.{0}} (hAS : A ∈ S) (hAP : ∀ x ∈ A, x ∈ hsP)
    (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ ∃ r ∈ hsP, hsData.le r x ∧ hsData.le r y) :
    ∀ y ∈ A, y ∈ S :=
  subset_hull_of_countable S hω hAS (countable_of_antichainZ hAP hA)

/-! ### Maximal antichains in dense sets -/

/-- **A dense set contains a countable predense antichain** (a maximal antichain inside `D`,
by Zorn; countable by ccc). -/
theorem HCond.exists_maximal_antichain (D : Set HCond) (hD : ∀ p, ∃ q ∈ D, p ⊆ q) :
    ∃ A : Set HCond, A ⊆ D ∧ A.Countable ∧
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ HCond.Compatible p q) ∧
      ∀ p, ∃ a ∈ A, HCond.Compatible p a := by
  obtain ⟨A, hA, hmax⟩ := zorn_subset
    {B : Set HCond | B ⊆ D ∧ B.Pairwise fun p q ↦ ¬ HCond.Compatible p q}
    fun c hc hchain ↦ ⟨⋃₀ c, ⟨Set.sUnion_subset fun t ht ↦ (hc ht).1,
      (Set.pairwise_sUnion hchain.directedOn).2 fun t ht ↦ (hc ht).2⟩,
      fun t ht ↦ Set.subset_sUnion_of_mem ht⟩
  · refine ⟨A, hA.1, HCond.countable_of_antichain A fun p hp q hq hpq ↦ hA.2 hp hq hpq,
      fun p hp q hq hpq ↦ hA.2 hp hq hpq, fun p ↦ ?_⟩
    obtain ⟨q, hqD, hpq⟩ := hD p
    by_contra hcon
    push Not at hcon
    have hq : ∀ a ∈ A, ¬ HCond.Compatible q a := fun a ha h ↦
      hcon a ha (h.mono hpq (HCond.subset_refl a))
    have hins : insert q A ∈
        {B : Set HCond | B ⊆ D ∧ B.Pairwise fun p q ↦ ¬ HCond.Compatible p q} :=
      ⟨Set.insert_subset hqD hA.1, Set.pairwise_insert.2
        ⟨hA.2, fun a ha _ ↦ ⟨hq a ha, fun h ↦ hq a ha h.symm⟩⟩⟩
    exact hq q (hmax hins (Set.subset_insert q A) (Set.mem_insert q A)) (HCond.Compatible.refl q)

end OnbCohen.HS
