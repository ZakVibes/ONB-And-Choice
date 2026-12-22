import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# Hilbert-space chain lemma (Push H4d, Layer A)

Pure Hilbert-space lemma replacing Note Lemma 2.1 without completeness or projections. Given a
linearly ordered family of vector sets `L i` and orthonormal sets `B i` such that `B i` lies in
the closed span of `L i` and is orthogonal to `L j` for `j < i`:

* `orthonormal_iUnion_of_chain`: `⋃ i, B i` is orthonormal.
* `subset_closure_span_iUnion_of_chain`: when the index order is well-founded and each `L i` lies
  in the closed span of `B i ∪ ⋃_{j < i} L j`, every `L i` lies in the closed span of `⋃ j, B j`.
-/

namespace OnbCohen

section Chain

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {ι : Type*} [LinearOrder ι]

private lemma inner_eq_zero_of_mem_closure_span {S : Set H} {x b : H}
    (hx : x ∈ (Submodule.span ℂ S).topologicalClosure)
    (hb : ∀ y ∈ S, inner ℂ y b = 0) : inner ℂ x b = 0 := by
  let K : Submodule ℂ H := LinearMap.ker ((innerSL ℂ b : H →L[ℂ] ℂ) : H →ₗ[ℂ] ℂ)
  have hle : (Submodule.span ℂ S).topologicalClosure ≤ K :=
    Submodule.topologicalClosure_minimal _
      (Submodule.span_le.2 fun y hy ↦ inner_eq_zero_symm.1 (hb y hy))
      (ContinuousLinearMap.isClosed_ker _)
  exact inner_eq_zero_symm.1 (hle hx)

/-- **Orthonormality of a chain union:** if each `B i` is orthonormal, lies in `cl span (L i)`,
and is orthogonal to `L j` for `j < i`, then `⋃ i, B i` is orthonormal. -/
theorem orthonormal_iUnion_of_chain (L B : ι → Set H)
    (hB : ∀ i, Orthonormal ℂ (Subtype.val : B i → H))
    (hBL : ∀ i, B i ⊆ (Submodule.span ℂ (L i)).topologicalClosure)
    (hperp : ∀ i j, j < i → ∀ b ∈ B i, ∀ x ∈ L j, inner ℂ x b = 0) :
    Orthonormal ℂ (Subtype.val : (⋃ i, B i) → H) := by
  refine ⟨fun b ↦ ?_, ?_⟩
  · obtain ⟨i, hb⟩ := Set.mem_iUnion.1 b.2
    exact (hB i).1 ⟨b.1, hb⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩ hne
    obtain ⟨i, hxi⟩ := Set.mem_iUnion.1 hx
    obtain ⟨j, hyj⟩ := Set.mem_iUnion.1 hy
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact inner_eq_zero_of_mem_closure_span (hBL i hxi) (hperp j i hij y hyj)
    · exact (hB i).2 (i := ⟨x, hxi⟩) (j := ⟨y, hyj⟩)
        fun h ↦ hne (Subtype.ext (show x = y from congrArg Subtype.val h))
    · exact inner_eq_zero_symm.1
        (inner_eq_zero_of_mem_closure_span (hBL j hyj) (hperp i j hji x hxi))

/-- **Spanning of a well-founded chain:** if each `L i` lies in the closed span of
`B i ∪ ⋃_{j < i} L j`, then every `L i` lies in the closed span of `⋃ j, B j`. -/
theorem subset_closure_span_iUnion_of_chain [WellFoundedLT ι] (L B : ι → Set H)
    (hstep : ∀ i, L i ⊆ (Submodule.span ℂ (B i ∪ ⋃ j, ⋃ (_ : j < i), L j)).topologicalClosure)
    (i : ι) :
    L i ⊆ (Submodule.span ℂ (⋃ j, B j)).topologicalClosure := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    refine (hstep i).trans ?_
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (Submodule.isClosed_topologicalClosure _)
    rintro x (hx | hx)
    · exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_iUnion.2 ⟨i, hx⟩))
    · simp only [Set.mem_iUnion] at hx
      obtain ⟨j, hji, hxj⟩ := hx
      exact ih j hji hxj

end Chain

end OnbCohen
