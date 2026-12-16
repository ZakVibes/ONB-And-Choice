import OnbCohen.Theorem

/-!
# Stage 1 for bare families of sets and well-orders (Push H4e, Step 1)

Restates the core orthonormality, orthogonality, and spanning results of `Theorem.lean` and
`TheoremAbove.lean` directly for bare families `(X : Finset ℕ → Set H)` and
`(r : Finset ℕ → H → H → Prop)` without packaging them into an `AssemblyData` instance.

Note that none of the `Above` theorems (`orthonormal_famSetAbove`,
`famSetAbove_subset_closure_span_levels`, `inner_level_famSetAbove`,
`level_subset_closure_span_famAbove`) use the listing at `E₀` itself: they require only
`ListsFamAbove X r` (levels strictly above `E₀`).
-/

namespace OnbCohen.SymmetricSystem

open Equiv Submodule

variable {X_idx : Type*} {a : ℕ → ℕ → X_idx} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {E₀ : Finset ℕ} {VN SN : Type*}
  [MulAction (Perm ℕ) VN] [MulAction (Perm ℕ) SN]

/-- `X`, `r` list the pieces at all levels `E ⊇ E₀`. -/
def ListsFam (𝔖 : SymmetricSystem a H E₀ VN SN) (X : Finset ℕ → Set H)
    (r : Finset ℕ → H → H → Prop) : Prop :=
  ∀ E, E₀ ⊆ E → X E = 𝔖.Q E '' 𝔖.S E ∧ IsWellOrder (X E) fun x y ↦ r E x y

/-- `X`, `r` list the pieces at the levels strictly above `E₀`. -/
def ListsFamAbove (𝔖 : SymmetricSystem a H E₀ VN SN) (X : Finset ℕ → Set H)
    (r : Finset ℕ → H → H → Prop) : Prop :=
  ∀ E, E₀ ⊂ E → X E = 𝔖.Q E '' 𝔖.S E ∧ IsWellOrder (X E) fun x y ↦ r E x y

/-- `⋃_{E ⊇ E₀} gsOut (X E) (r E)`. -/
def famSet (_𝔖 : SymmetricSystem a H E₀ VN SN) (X : Finset ℕ → Set H)
    (r : Finset ℕ → H → H → Prop) : Set H :=
  ⋃ E, ⋃ (_ : E₀ ⊆ E), gsOut (X E) (r E)

/-- `⋃_{E ⊃ E₀} gsOut (X E) (r E)`. -/
def famSetAbove (_𝔖 : SymmetricSystem a H E₀ VN SN) (X : Finset ℕ → Set H)
    (r : Finset ℕ → H → H → Prop) : Set H :=
  ⋃ E, ⋃ (_ : E₀ ⊂ E), gsOut (X E) (r E)

variable {𝔖 : SymmetricSystem a H E₀ VN SN} {X : Finset ℕ → Set H}
  {r : Finset ℕ → H → H → Prop}

lemma mem_famSet {b : H} :
    b ∈ 𝔖.famSet X r ↔ ∃ E, E₀ ⊆ E ∧ b ∈ gsOut (X E) (r E) := by
  simp [famSet]

lemma mem_famSetAbove {b : H} :
    b ∈ 𝔖.famSetAbove X r ↔ ∃ E, E₀ ⊂ E ∧ b ∈ gsOut (X E) (r E) := by
  simp [famSetAbove]

lemma gsOut_subset_famSet {E : Finset ℕ} (hE : E₀ ⊆ E) :
    gsOut (X E) (r E) ⊆ 𝔖.famSet X r :=
  fun _ hb ↦ mem_famSet.2 ⟨E, hE, hb⟩

lemma gsOut_subset_famSetAbove {E : Finset ℕ} (hE : E₀ ⊂ E) :
    gsOut (X E) (r E) ⊆ 𝔖.famSetAbove X r :=
  fun _ hb ↦ mem_famSetAbove.2 ⟨E, hE, hb⟩

lemma ListsFam.toAbove (hf : 𝔖.ListsFam X r) : 𝔖.ListsFamAbove X r :=
  fun E hE ↦ hf E hE.subset

lemma gsOut_subset_NSub (hd : Dense a) {E : Finset ℕ} (hX : X E = 𝔖.Q E '' 𝔖.S E) :
    gsOut (X E) (r E) ⊆ 𝔖.NSub E := by
  refine gsOut_subset_of_subset (𝔖.isClosed_NSub E) ?_
  rw [hX]
  rintro _ ⟨x, -, rfl⟩
  exact 𝔖.Q_apply_mem_NSub hd E x

variable (𝔖 X r)

/-- `famSet` is orthonormal. -/
theorem orthonormal_famSet (hd : Dense a) (hf : 𝔖.ListsFam X r) :
    Orthonormal ℂ (Subtype.val : 𝔖.famSet X r → H) := by
  refine ⟨fun b ↦ ?_, ?_⟩
  · obtain ⟨E, -, hb⟩ := mem_famSet.1 b.2
    exact norm_of_mem_gsOut hb
  rintro ⟨b, hb⟩ ⟨b', hb'⟩ hne
  obtain ⟨E, hE, hbE⟩ := mem_famSet.1 hb
  obtain ⟨E', hE', hbE'⟩ := mem_famSet.1 hb'
  by_cases hEE : E = E'
  · subst hEE
    exact (orthonormal_gsOut (hf E hE).2).2 (i := ⟨b, hbE⟩) (j := ⟨b', hbE'⟩)
      fun h ↦ hne (Subtype.ext (show b = b' from congrArg Subtype.val h))
  · have h1 := (𝔖.mem_NSub).1 (gsOut_subset_NSub hd (hf E hE).1 hbE)
    have h2 := (𝔖.mem_NSub).1 (gsOut_subset_NSub hd (hf E' hE').1 hbE')
    change inner ℂ b b' = 0
    rw [← h1, ← h2]
    exact 𝔖.inner_Q_Q_of_ne hd hE hE' hEE b b'

/-- Closed span of `famSet` equals closed span of the union of all levels. -/
theorem closure_span_famSet (hd : Dense a) (hf : 𝔖.ListsFam X r) :
    (span ℂ (𝔖.famSet X r)).topologicalClosure =
      (span ℂ {h : H | ∃ E, h ∈ level 𝔖.Gr 𝔖.vHS 𝔖.vval E}).topologicalClosure := by
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ (span_le.2 ?_)
      (Submodule.isClosed_topologicalClosure _)
    intro b hb
    obtain ⟨E, hE, hbE⟩ := mem_famSet.1 hb
    refine gsOut_subset_of_subset (Submodule.isClosed_topologicalClosure _) ?_ hbE
    rw [(hf E hE).1]
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.le_topologicalClosure _ (subset_span ⟨E, 𝔖.Q_apply_mem_S hE hx⟩)
  · refine Submodule.topologicalClosure_minimal _ (span_le.2 ?_)
      (Submodule.isClosed_topologicalClosure _)
    rintro h ⟨E, hE⟩
    have hE' : h ∈ 𝔖.S (E ∪ E₀) := 𝔖.S_mono Finset.subset_union_left hE
    have hL : h ∈ 𝔖.L (E ∪ E₀) := 𝔖.S_subset_L _ hE'
    rw [𝔖.eq_sum_Q_apply Finset.subset_union_right hL]
    refine Submodule.sum_mem _ fun E'' hE'' ↦ ?_
    have hsub : E₀ ⊆ E'' := (Finset.mem_filter.1 hE'').2
    have h1 := 𝔖.Q_apply_mem_closure_image hd hsub h
    rw [← (hf E'' hsub).1] at h1
    have h2 : closure (X E'') ⊆ (span ℂ (gsOut (X E'') (r E''))).topologicalClosure := by
      rw [closure_span_gsOut_of_isWellOrder (hf E'' hsub).2, Submodule.topologicalClosure_coe]
      exact closure_mono subset_span
    exact Submodule.topologicalClosure_mono (span_mono (gsOut_subset_famSet hsub)) (h2 h1)

/-- `famSetAbove` is orthonormal (uses only `ListsFamAbove`). -/
theorem orthonormal_famSetAbove (hd : Dense a) (hf : 𝔖.ListsFamAbove X r) :
    Orthonormal ℂ (Subtype.val : 𝔖.famSetAbove X r → H) := by
  refine ⟨fun b ↦ ?_, ?_⟩
  · obtain ⟨E, -, hb⟩ := mem_famSetAbove.1 b.2
    exact norm_of_mem_gsOut hb
  rintro ⟨b, hb⟩ ⟨b', hb'⟩ hne
  obtain ⟨E, hE, hbE⟩ := mem_famSetAbove.1 hb
  obtain ⟨E', hE', hbE'⟩ := mem_famSetAbove.1 hb'
  by_cases hEE : E = E'
  · subst hEE
    exact (orthonormal_gsOut (hf E hE).2).2 (i := ⟨b, hbE⟩) (j := ⟨b', hbE'⟩)
      fun h ↦ hne (Subtype.ext (show b = b' from congrArg Subtype.val h))
  · have h1 := (𝔖.mem_NSub).1 (gsOut_subset_NSub hd (hf E hE).1 hbE)
    have h2 := (𝔖.mem_NSub).1 (gsOut_subset_NSub hd (hf E' hE').1 hbE')
    change inner ℂ b b' = 0
    rw [← h1, ← h2]
    exact 𝔖.inner_Q_Q_of_ne hd hE.subset hE'.subset hEE b b'

/-- `famSetAbove` lies in the closed span of the union of all levels. -/
theorem famSetAbove_subset_closure_span_levels (_hd : Dense a) (hf : 𝔖.ListsFamAbove X r) :
    𝔖.famSetAbove X r ⊆
      (span ℂ {h : H | ∃ E, h ∈ level 𝔖.Gr 𝔖.vHS 𝔖.vval E}).topologicalClosure := by
  intro b hb
  obtain ⟨E, hE, hbE⟩ := mem_famSetAbove.1 hb
  refine gsOut_subset_of_subset (Submodule.isClosed_topologicalClosure _) ?_ hbE
  rw [(hf E hE).1]
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.le_topologicalClosure _ (subset_span ⟨E, 𝔖.Q_apply_mem_S hE.subset hx⟩)

/-- `famSetAbove` is orthogonal to the bottom level `S_{E₀}`. -/
theorem inner_level_famSetAbove (hd : Dense a) (hf : 𝔖.ListsFamAbove X r) {h b : H}
    (hh : h ∈ level 𝔖.Gr 𝔖.vHS 𝔖.vval E₀) (hb : b ∈ 𝔖.famSetAbove X r) :
    inner ℂ h b = 0 := by
  have hL : h ∈ 𝔖.L E₀ := 𝔖.S_subset_L E₀ hh
  have hfilt : E₀.powerset.filter (E₀ ⊆ ·) = {E₀} := by
    ext E''
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ ↦ Finset.Subset.antisymm h1 h2,
      fun h ↦ h ▸ ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩⟩
  have hQh : 𝔖.Q E₀ h = h := by
    have hsum := 𝔖.eq_sum_Q_apply Finset.Subset.rfl hL
    rw [hfilt, Finset.sum_singleton] at hsum
    exact hsum.symm
  obtain ⟨E, hE, hbE⟩ := mem_famSetAbove.1 hb
  have hQb : 𝔖.Q E b = b := (𝔖.mem_NSub).1 (gsOut_subset_NSub hd (hf E hE).1 hbE)
  rw [← hQh, ← hQb]
  exact 𝔖.inner_Q_Q_of_ne hd Finset.Subset.rfl hE.subset hE.ne h b

/-- Every level `S_E` lies in the closed span of `famSetAbove ∪ S_{E₀}`. -/
theorem level_subset_closure_span_famAbove (hd : Dense a) (hf : 𝔖.ListsFamAbove X r)
    (E : Finset ℕ) :
    level 𝔖.Gr 𝔖.vHS 𝔖.vval E ⊆
      (span ℂ (𝔖.famSetAbove X r ∪
        level 𝔖.Gr 𝔖.vHS 𝔖.vval E₀)).topologicalClosure := by
  intro h hE
  have hE' : h ∈ 𝔖.S (E ∪ E₀) := 𝔖.S_mono Finset.subset_union_left hE
  have hL : h ∈ 𝔖.L (E ∪ E₀) := 𝔖.S_subset_L _ hE'
  rw [𝔖.eq_sum_Q_apply Finset.subset_union_right hL]
  refine Submodule.sum_mem _ fun E'' hE'' ↦ ?_
  have hsub : E₀ ⊆ E'' := (Finset.mem_filter.1 hE'').2
  rcases eq_or_ssubset_of_subset hsub with rfl | hss
  · have h1 := 𝔖.Q_apply_mem_closure_image hd Finset.Subset.rfl h
    refine closure_minimal ?_ (Submodule.isClosed_topologicalClosure _) h1
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.le_topologicalClosure _
      (subset_span (Set.mem_union_right _ (𝔖.Q_apply_mem_S Finset.Subset.rfl hx)))
  · have h1 := 𝔖.Q_apply_mem_closure_image hd hsub h
    rw [← (hf E'' hss).1] at h1
    have h2 : closure (X E'') ⊆ (span ℂ (gsOut (X E'') (r E''))).topologicalClosure := by
      rw [closure_span_gsOut_of_isWellOrder (hf E'' hss).2, Submodule.topologicalClosure_coe]
      exact closure_mono subset_span
    exact Submodule.topologicalClosure_mono
      (span_mono ((gsOut_subset_famSetAbove hss).trans Set.subset_union_left)) (h2 h1)

end OnbCohen.SymmetricSystem
