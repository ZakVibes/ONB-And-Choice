import OnbCohen.Theorem

/-!
# Leaving out the bottom piece of Stage 1's basis (Push H4d, Layer B)

For a `SymmetricSystem` with base level `E₀`, Stage 1's basis is `onbSet f = ⋃_{E ⊇ E₀} B_E`.
Leaving out the bottom piece `B_{E₀}` gives `onbSetAbove f = ⋃_{E ⊃ E₀} B_E`, which is an
orthonormal set orthogonal to the bottom level `S_{E₀}` whose union with `S_{E₀}` spans every
level `S_E`.

## Main definitions and results
* `AssemblyData.onbSetAbove`: `⋃_{E ⊃ E₀} piece f E`.
* `AssemblyData.onbSetAbove_subset_onbSet`: `onbSetAbove f ⊆ onbSet f`.
* `AssemblyData.orthonormal_onbSetAbove`: `onbSetAbove f` is orthonormal.
* `AssemblyData.inner_level_onbSetAbove`: `onbSetAbove f ⊥ S_{E₀}`.
* `AssemblyData.level_subset_closure_span_above`: `S_E ⊆ cl span (onbSetAbove f ∪ S_{E₀})`.
* `AssemblyData.onbSet_eq_union`: `onbSet f = onbSetAbove f ∪ piece f E₀`.
-/

namespace OnbCohen

open Equiv Submodule

universe u

namespace AssemblyData

variable {X : Type*} {a : ℕ → ℕ → X} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {E₀ : Finset ℕ} {VN SN : Type*}
  [MulAction (Perm ℕ) VN] [MulAction (Perm ℕ) SN] {𝔖 : SymmetricSystem a H E₀ VN SN}
  (𝔄 : AssemblyData.{u} 𝔖)

/-- `B_{> E₀} = ⋃_{E ⊃ E₀} B_E`: Stage 1's basis with the bottom piece `B_{E₀}` left out. -/
def onbSetAbove (f : 𝔄.FN) : Set H := ⋃ E, ⋃ (_ : E₀ ⊂ E), 𝔄.piece f E

variable {𝔄}

lemma mem_onbSetAbove {f : 𝔄.FN} {b : H} :
    b ∈ 𝔄.onbSetAbove f ↔ ∃ E, E₀ ⊂ E ∧ b ∈ 𝔄.piece f E := by
  simp [onbSetAbove]

lemma piece_subset_onbSetAbove {f : 𝔄.FN} {E : Finset ℕ} (hE : E₀ ⊂ E) :
    𝔄.piece f E ⊆ 𝔄.onbSetAbove f :=
  fun _ hb ↦ mem_onbSetAbove.2 ⟨E, hE, hb⟩

lemma onbSetAbove_subset_onbSet {f : 𝔄.FN} : 𝔄.onbSetAbove f ⊆ 𝔄.onbSet f := by
  intro b hb
  obtain ⟨E, hE, hbE⟩ := mem_onbSetAbove.1 hb
  exact mem_onbSet.2 ⟨E, hE.subset, hbE⟩

/-- `onbSetAbove f` is orthonormal (subset of `onbSet f`). -/
theorem orthonormal_onbSetAbove (hd : Dense a) {f : 𝔄.FN} (hf : 𝔄.Lists f) :
    Orthonormal ℂ (Subtype.val : 𝔄.onbSetAbove f → H) := by
  have h := orthonormal_onbSet hd hf
  exact h.comp (Set.inclusion onbSetAbove_subset_onbSet)
    (Set.inclusion_injective onbSetAbove_subset_onbSet)

/-- `onbSetAbove f` is orthogonal to the bottom level `S_{E₀}`. -/
theorem inner_level_onbSetAbove (hd : Dense a) {f : 𝔄.FN} (hf : 𝔄.Lists f) {h b : H}
    (hh : h ∈ level 𝔖.Gr 𝔖.vHS 𝔖.vval E₀) (hb : b ∈ 𝔄.onbSetAbove f) : inner ℂ h b = 0 := by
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
  obtain ⟨E, hE, hbE⟩ := mem_onbSetAbove.1 hb
  have hQb : 𝔖.Q E b = b := (𝔖.mem_NSub).1 (piece_subset_NSub hd hf hE.subset hbE)
  rw [← hQh, ← hQb]
  exact 𝔖.inner_Q_Q_of_ne hd Finset.Subset.rfl hE.subset hE.ne h b

/-- Every level `S_E` lies in the closed span of `onbSetAbove f ∪ S_{E₀}`. -/
theorem level_subset_closure_span_above (hd : Dense a) {f : 𝔄.FN} (hf : 𝔄.Lists f)
    (E : Finset ℕ) :
    level 𝔖.Gr 𝔖.vHS 𝔖.vval E ⊆
      (span ℂ (𝔄.onbSetAbove f ∪ level 𝔖.Gr 𝔖.vHS 𝔖.vval E₀)).topologicalClosure := by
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
    rw [← (hf E'' hsub).1] at h1
    have h2 : closure (𝔄.fset f E'') ⊆ (span ℂ (𝔄.piece f E'')).topologicalClosure := by
      rw [piece, closure_span_gsOut_of_isWellOrder (hf E'' hsub).2,
        Submodule.topologicalClosure_coe]
      exact closure_mono subset_span
    exact Submodule.topologicalClosure_mono
      (span_mono ((piece_subset_onbSetAbove hss).trans Set.subset_union_left)) (h2 h1)

/-- The whole basis is the part above together with the bottom piece. -/
lemma onbSet_eq_union {f : 𝔄.FN} : 𝔄.onbSet f = 𝔄.onbSetAbove f ∪ 𝔄.piece f E₀ := by
  ext b
  simp only [Set.mem_union, mem_onbSet, mem_onbSetAbove]
  constructor
  · rintro ⟨E, hE, hb⟩
    rcases eq_or_ssubset_of_subset hE with rfl | hss
    · exact Or.inr hb
    · exact Or.inl ⟨E, hss, hb⟩
  · rintro (⟨E, hE, hb⟩ | hb)
    · exact ⟨E, hE.subset, hb⟩
    · exact ⟨E₀, Finset.Subset.rfl, hb⟩

end AssemblyData

end OnbCohen
