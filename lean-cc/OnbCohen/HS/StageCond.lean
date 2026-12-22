import OnbCohen.HS.FreshRows
import OnbCohen.HS.Restrict

/-!
# The stage-`α` slice of the flat HS conditions (Push H4b)

Stage 1's conditions over the value type `ValAt α` (legal values at stage `α`) embed into the
flat Holy–Schilhan conditions as the conditions with support `⊆ {α}`.

## Main definitions
* `ValAt α`: the values allowed at stage `α`.
* `aAt hG hα`: the stage-`α` rows of the generic, as a table `ℕ → ℕ → ValAt α`.
* `embedStage α s : HCond`: the stage-`α` slice `s : Cond (ValAt α)` as an HS condition.
* `sliceAt α q : Cond (ValAt α)`: the stage-`α` part of `q : HCond`.

## Main results
* `single_smul_embedStage`, `restrictAt_union_embedStage`, `restrictLT_succ`: the action,
  restriction and splitting identities.
* `inG_embedStage_iff`: `embedStage α s` is matched by `cOf S G` iff `s` is matched by `aAt`.
* `dense_aAt`: F4 at stage `α`.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData

/-- Values allowed at stage `α`. -/
abbrev ValAt (α : Stage) : Type := {v : Val // Val.Typed α v}

/-! ### Embedding a stage-`α` slice -/

open Classical in
/-- The stage-`α` slice as an HS condition (support `⊆ {α}`). -/
noncomputable def embedStage (α : Stage) (s : Cond (ValAt α)) : HCond where
  toFun x := if x.1 = α then (s (x.2.1, x.2.2)).map Subtype.val else none
  finite_supp := by
    refine (s.finite_supp.image fun y : ℕ × ℕ ↦ ((α, y.1, y.2) : Stage × ℕ × ℕ)).subset ?_
    rintro ⟨β, n, k⟩ hx
    simp only [Set.mem_ofPred_eq] at hx
    by_cases hβ : β = α
    · subst hβ
      refine ⟨(n, k), ?_, rfl⟩
      simpa using hx
    · simp [hβ] at hx
  typed β n k v h := by
    by_cases hβ : β = α
    · subst hβ
      simp only [↓reduceIte] at h
      obtain ⟨w, -, rfl⟩ := Option.map_eq_some_iff.1 h
      exact w.2
    · simp [hβ] at h

section Embed

variable {α : Stage} {s s' : Cond (ValAt α)}

lemma embedStage_apply_self (α : Stage) (s : Cond (ValAt α)) (n k : ℕ) :
    embedStage α s (α, n, k) = (s (n, k)).map Subtype.val :=
  ite_eq_left rfl

lemma embedStage_apply_of_ne {β : Stage} (h : β ≠ α) (s : Cond (ValAt α)) (n k : ℕ) :
    embedStage α s (β, n, k) = none :=
  ite_eq_right h

lemma embedStage_apply_eq_some {β : Stage} {n k : ℕ} {v : Val} :
    embedStage α s (β, n, k) = some v ↔
      β = α ∧ ∃ hv : Val.Typed α v, s (n, k) = some ⟨v, hv⟩ := by
  by_cases hβ : β = α
  · subst hβ
    rw [embedStage_apply_self, Option.map_eq_some_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨rfl, w.2, hw⟩
    · rintro ⟨-, hv, h⟩
      exact ⟨⟨v, hv⟩, h, rfl⟩
  · rw [embedStage_apply_of_ne hβ]
    simp [hβ]

lemma supp_embedStage (α : Stage) (s : Cond (ValAt α)) :
    ∀ β ∈ (embedStage α s).supp, β = α := by
  intro β hβ
  obtain ⟨n, k, h⟩ := HCond.mem_supp.1 hβ
  by_contra hne
  exact h (embedStage_apply_of_ne hne s n k)

lemma embedStage_mono (h : s ⊆ s') : embedStage α s ⊆ embedStage α s' := by
  rintro ⟨β, n, k⟩ v hv
  rw [embedStage_apply_eq_some] at hv ⊢
  obtain ⟨rfl, hv', h1⟩ := hv
  exact ⟨rfl, hv', h _ _ h1⟩

lemma compatible_embedStage {p : HCond} (hp : ∀ β ∈ p.supp, β < α) (s : Cond (ValAt α)) :
    HCond.Compatible p (embedStage α s) := by
  rintro ⟨β, n, k⟩ v w hv hw
  obtain ⟨rfl, -⟩ := embedStage_apply_eq_some.1 hw
  exact absurd (hp _ (HCond.mem_supp_of_apply hv)) (lt_irrefl _)

lemma embedStage_subset_union {p : HCond} (hp : ∀ β ∈ p.supp, β < α) (s : Cond (ValAt α)) :
    embedStage α s ⊆ p ∪ embedStage α s :=
  HCond.subset_union_right (compatible_embedStage hp s)

/-- Monotonicity of `p ∪ embedStage α s` in both arguments. -/
lemma union_embedStage_mono {p p' : HCond} (hp' : ∀ β ∈ p'.supp, β < α) (hpp : p ⊆ p')
    (hs : s ⊆ s') : p ∪ embedStage α s ⊆ p' ∪ embedStage α s' :=
  HCond.union_subset (HCond.subset_trans hpp (HCond.subset_union_left _ _))
    (HCond.subset_trans (embedStage_mono hs) (embedStage_subset_union hp' s'))

/-- `single α π` acts on a stage-`α` slice through Stage 1's row action (values at stage `α`
are labels below `α`, which `single α π` fixes). -/
theorem single_smul_embedStage (π : Perm ℕ) (s : Cond (ValAt α)) :
    single α π • embedStage α s = embedStage α (π • s) := by
  have key : ∀ o : Option (ValAt α),
      (o.map Subtype.val).map (single α π • ·) = o.map Subtype.val := by
    intro o
    cases o with
    | none => rfl
    | some w =>
      exact congrArg some (Val.smul_eq_self w.2 fun γ hγ ↦ single_apply_of_ne hγ.ne π)
  refine HCond.ext' fun ⟨β, n, k⟩ ↦ ?_
  rw [HCond.smul_apply]
  by_cases hβ : β = α
  · subst hβ
    rw [single_apply_self, embedStage_apply_self, embedStage_apply_self, key]
    rfl
  · rw [embedStage_apply_of_ne hβ, embedStage_apply_of_ne hβ]
    rfl

/-- A stage-`α` element fixes every condition below `α`. -/
theorem single_smul_of_supp_lt {p : HCond} (hp : ∀ β ∈ p.supp, β < α) (π : Perm ℕ) :
    single α π • p = p := by
  have h := HCond.smul_restrictLT_of_mem_tailPerm
    (stagePerm_le_tailPerm α (single_mem_stagePerm α π)) p
  rwa [HCond.restrictLT_eq_self hp] at h

theorem single_smul_union_embedStage {p : HCond} (hp : ∀ β ∈ p.supp, β < α) (π : Perm ℕ)
    (s : Cond (ValAt α)) :
    single α π • (p ∪ embedStage α s) = p ∪ embedStage α (π • s) := by
  rw [HCond.smul_union, single_smul_of_supp_lt hp, single_smul_embedStage]

theorem restrictAt_embedStage (s : Cond (ValAt α)) (E : Finset ℕ) :
    (embedStage α s).restrictAt α E = embedStage α (s.restrict E) := by
  refine HCond.ext' fun ⟨β, n, k⟩ ↦ ?_
  rcases lt_trichotomy β α with h | rfl | h
  · rw [HCond.restrictAt_apply_of_lt _ _ h, embedStage_apply_of_ne h.ne,
      embedStage_apply_of_ne h.ne]
  · by_cases hn : n ∈ E
    · rw [HCond.restrictAt_apply_self _ _ hn, embedStage_apply_self, embedStage_apply_self,
        Cond.restrict_apply, ite_eq_left hn]
    · rw [HCond.restrictAt_apply_self_of_not_mem _ _ hn, embedStage_apply_self,
        Cond.restrict_apply, ite_eq_right hn]
      rfl
  · rw [HCond.restrictAt_apply_of_gt _ _ h, embedStage_apply_of_ne h.ne']

theorem restrictAt_of_supp_lt {p : HCond} (hp : ∀ β ∈ p.supp, β < α) (E : Finset ℕ) :
    p.restrictAt α E = p := by
  refine HCond.restrictAt_eq_self (fun β hβ ↦ (hp β hβ).le) fun n hn ↦ ?_
  have : α ∉ p.supp := fun h ↦ lt_irrefl _ (hp α h)
  simp [HCond.rows_eq_empty_of_not_mem_supp this] at hn

/-- `(p ∪ s)↾(α, E) = p ∪ s↾E` for `p` below `α`. -/
theorem restrictAt_union_embedStage {p : HCond} (hp : ∀ β ∈ p.supp, β < α)
    (s : Cond (ValAt α)) (E : Finset ℕ) :
    (p ∪ embedStage α s).restrictAt α E = p ∪ embedStage α (s.restrict E) := by
  rw [HCond.restrictAt_union, restrictAt_of_supp_lt hp, restrictAt_embedStage]

end Embed

/-! ### The stage-`α` part of a condition -/

/-- The stage-`α` part of an HS condition, as a Stage 1 condition over `ValAt α`. -/
noncomputable def sliceAt (α : Stage) (q : HCond) : Cond (ValAt α) where
  toFun x := (q (α, x.1, x.2)).pmap (fun v hv ↦ (⟨v, hv⟩ : ValAt α))
    fun _ hv ↦ q.typed' (Option.mem_def.1 hv)
  finite_supp := by
    refine (q.finite_supp.preimage (f := fun x : ℕ × ℕ ↦ ((α, x.1, x.2) : Stage × ℕ × ℕ))
      fun a _ b _ h ↦ ?_).subset ?_
    · simpa [Prod.ext_iff] using h
    · rintro ⟨n, k⟩ hx
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, ne_eq, Option.pmap_eq_none_iff] at hx ⊢
      exact hx

private lemma map_val_pmap {α : Stage} (o : Option Val) (H : ∀ v ∈ o, Val.Typed α v) :
    (o.pmap (fun v hv ↦ (⟨v, hv⟩ : ValAt α)) H).map Subtype.val = o := by
  cases o <;> rfl

theorem embedStage_sliceAt_apply (α : Stage) (q : HCond) (n k : ℕ) :
    embedStage α (sliceAt α q) (α, n, k) = q (α, n, k) := by
  rw [embedStage_apply_self]
  exact map_val_pmap _ _

/-- `q↾(α+1) = q↾α ∪ (the stage-α part of q)`. -/
theorem restrictLT_succ (α : Stage) (q : HCond) :
    q.restrictLT (Order.succ α) = q.restrictLT α ∪ embedStage α (sliceAt α q) := by
  have : NoMaxOrder Stage := Cardinal.noMaxOrder (Cardinal.aleph0_le_aleph 0)
  refine HCond.ext' fun ⟨β, n, k⟩ ↦ ?_
  rw [HCond.union_apply]
  rcases lt_trichotomy β α with h | rfl | h
  · rw [HCond.restrictLT_apply_of_lt _ (h.trans (Order.lt_succ α)),
      HCond.restrictLT_apply_of_lt _ h, embedStage_apply_of_ne h.ne, Option.or_none]
  · rw [HCond.restrictLT_apply_of_lt _ (Order.lt_succ β),
      HCond.restrictLT_apply_of_not_lt _ (lt_irrefl β), Option.none_or,
      embedStage_sliceAt_apply]
  · rw [HCond.restrictLT_apply_of_not_lt _ (fun h' ↦ absurd (Order.lt_succ_iff.1 h') h.not_ge),
      HCond.restrictLT_apply_of_not_lt _ h.not_gt, embedStage_apply_of_ne h.ne']
    rfl

theorem embedStage_sliceAt_subset (α : Stage) (q : HCond) : embedStage α (sliceAt α q) ⊆ q := by
  refine HCond.subset_trans ?_ (q.restrictLT_subset (Order.succ α))
  rw [restrictLT_succ]
  exact embedStage_subset_union (HCond.supp_restrictLT_lt q α) _

/-! ### The stage-`α` rows of the generic -/

section Generic

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- The stage-`α` rows of the generic. -/
noncomputable def aAt (hG : IsGenericM S G) {α : Stage} (hα : StIn S α) : ℕ → ℕ → ValAt α :=
  fun n k ↦ ⟨cOf S G α n k, cOf_typed hG hα n k⟩

theorem aAt_val (hG : IsGenericM S G) {α : Stage} (hα : StIn S α) (n k : ℕ) :
    (aAt hG hα n k).1 = cOf S G α n k := rfl

/-- A stage-`α` slice is matched by the generic table iff it is matched by its stage-`α` rows. -/
theorem inG_embedStage_iff (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    {s : Cond (ValAt α)} : InG (cOf S G) (embedStage α s) ↔ OnbCohen.InG (aAt hG hα) s := by
  constructor
  · intro h n k b hb
    exact Subtype.ext (h α n k b.1 (embedStage_apply_eq_some.2 ⟨rfl, b.2, hb⟩))
  · intro h β n k v hv
    obtain ⟨rfl, hv', hs⟩ := embedStage_apply_eq_some.1 hv
    exact congrArg Subtype.val (h n k _ hs)

theorem code_embedStage_mem (hω : ZFSet.omega ∈ S) {α : Stage} (hα : StIn S α)
    (s : Cond (ValAt α)) : code (embedStage α s) ∈ S :=
  (code_mem_hull_iff hω).2 fun β hβ ↦ supp_embedStage α s β hβ ▸ hα

theorem code_union_embedStage_mem (hω : ZFSet.omega ∈ S) {α : Stage} (hα : StIn S α)
    {p : HCond} (hp : code p ∈ S) (s : Cond (ValAt α)) : code (p ∪ embedStage α s) ∈ S := by
  classical
  refine (code_mem_hull_iff hω).2 fun β hβ ↦ ?_
  rw [HCond.supp_union, Finset.mem_union] at hβ
  rcases hβ with hβ | hβ
  · exact (code_mem_hull_iff hω).1 hp β hβ
  · exact supp_embedStage α s β hβ ▸ hα

/-- `p ∪ s ∈ G` for `p ∈ G` and a slice `s` matched by the stage-`α` rows. -/
theorem union_embedStage_mem_condG (hω : ZFSet.omega ∈ S) (hG : IsGenericM S G) {α : Stage}
    (hα : StIn S α) {p : HCond} (hp : p ∈ condG S G) {s : Cond (ValAt α)}
    (hs : OnbCohen.InG (aAt hG hα) s) : p ∪ embedStage α s ∈ condG S G :=
  (mem_condG_iff_inG hω hG (code_union_embedStage_mem hω hα hp.1 s)).2
    (((mem_condG_iff_inG hω hG hp.1).1 hp).union ((inG_embedStage_iff hG hα).2 hs))

/-- The stage-`α` part of a condition of the generic is matched by the stage-`α` rows. -/
theorem inG_sliceAt (hω : ZFSet.omega ∈ S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    {q : HCond} (hq : q ∈ condG S G) : OnbCohen.InG (aAt hG hα) (sliceAt α q) :=
  (inG_embedStage_iff hG hα).1
    (((mem_condG_iff_inG hω hG hq.1).1 hq).mono (embedStage_sliceAt_subset α q))

/-- **F4 at stage `α`.** -/
theorem dense_aAt (hS : HSHull S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α) :
    Dense (aAt hG hα) := by
  classical
  intro F k s hs
  let c : Cond (ValAt α) :=
    { toFun := fun x ↦ if h : x.1 < k then s ⟨x.1, h⟩ x.2 else none
      finite_supp := by
        refine (Set.finite_iUnion fun i : Fin k ↦
          (hs i).image fun m ↦ ((i : ℕ), m)).subset ?_
        rintro ⟨i, m⟩ hx
        simp only [Set.mem_ofPred_eq] at hx
        by_cases h : i < k
        · simp only [h, ↓reduceDIte] at hx
          exact Set.mem_iUnion.2 ⟨⟨i, h⟩, m, hx, rfl⟩
        · simp [h] at hx }
  have hc : ∀ (i : Fin k) (m : ℕ), c ((i : ℕ), m) = s i m := fun i m ↦ dite_eq_left i.2
  obtain ⟨f, hinj, hF, hf⟩ := exists_fresh_rows_finset hS hG hα (s := embedStage α c)
    (fun β hβ ↦ (supp_embedStage α c β hβ).le) (Finset.range k) F
  refine ⟨fun i ↦ f i, fun i j hij ↦ Fin.ext (hinj (by simp) (by simp) hij), fun i ↦
    ⟨hF i (Finset.mem_range.2 i.2), fun m b hb ↦ ?_⟩⟩
  refine Subtype.ext (hf i (Finset.mem_range.2 i.2) m b.1 ?_)
  exact embedStage_apply_eq_some.2 ⟨rfl, b.2, (hc i m).trans hb⟩

end Generic

end OnbCohen.HS
