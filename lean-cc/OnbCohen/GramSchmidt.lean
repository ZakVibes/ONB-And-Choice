import Mathlib

/-!
# Transfinite Gram–Schmidt, non-recursively (Push 8a)

Pure Hilbert-space mathematics, no forcing assumptions. For a set `X` of vectors of a complete
complex inner product space and a relation `r` (the order on `X`):
* `earlier X r x = {y ∈ X | r y x}`;
* `gsSpan X r x` is the closed span of `earlier X r x`;
* `gsRes X r x = x - P x`, with `P` the orthogonal projection onto `gsSpan X r x`;
* `gsOut X r` is the set of normalised nonzero residuals `‖gsRes x‖⁻¹ • gsRes x`, `x ∈ X`.

This is the definition the paper's (H3) uses, written without recursion: each residual only
refers to the closed span of the *inputs* before it, so the outputs form a set defined in one
step (in `N`: by Replacement). When `r` well-orders `X`:
* (a) `orthonormal_gsOut`: the outputs are orthonormal (needs only `r` transitive and
  trichotomous on `X`);
* (b) `closure_span_gsOut`: they have the same closed span as `X` (needs only well-foundedness
  for `⊇`, nothing for `⊆`);
* (c) `gsOut_subset_closure_span`, `gsOut_subset_of_subset`: the outputs lie in the closed span
  of `X`, hence in any closed subspace containing `X`.
-/

namespace OnbCohen

open Submodule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The inputs before `x`: `{y ∈ X | r y x}`. -/
def earlier (X : Set H) (r : H → H → Prop) (x : H) : Set H := {y | y ∈ X ∧ r y x}

/-- The closed span of the inputs before `x`. -/
noncomputable def gsSpan (X : Set H) (r : H → H → Prop) (x : H) : Submodule ℂ H :=
  (span ℂ (earlier X r x)).topologicalClosure

instance gsSpan.hasOrthogonalProjection (X : Set H) (r : H → H → Prop) (x : H) :
    (gsSpan X r x).HasOrthogonalProjection := by
  have : CompleteSpace (gsSpan X r x) :=
    (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  infer_instance

/-- The Gram–Schmidt residual of `x`: `x` minus its projection onto the closed span of the
earlier inputs. -/
noncomputable def gsRes (X : Set H) (r : H → H → Prop) (x : H) : H :=
  x - (gsSpan X r x).starProjection x

/-- The Gram–Schmidt output: the normalised nonzero residuals of the inputs. -/
def gsOut (X : Set H) (r : H → H → Prop) : Set H :=
  {b | ∃ x ∈ X, gsRes X r x ≠ 0 ∧ b = (‖gsRes X r x‖ : ℂ)⁻¹ • gsRes X r x}

variable {X : Set H} {r : H → H → Prop}

lemma gsRes_mem_orthogonal (x : H) : gsRes X r x ∈ (gsSpan X r x)ᗮ :=
  sub_starProjection_mem_orthogonal x

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] in
lemma earlier_subset (x : H) : earlier X r x ⊆ X := fun _ hy ↦ hy.1

omit [CompleteSpace H] in
lemma gsSpan_le_closure_span (x : H) : gsSpan X r x ≤ (span ℂ X).topologicalClosure :=
  Submodule.topologicalClosure_mono (span_mono (earlier_subset x))

/-- `gsRes x ∈ cl span ({x} ∪ earlier x)`: written as membership in any closed subspace `K`
containing `x` and the earlier inputs. -/
lemma gsRes_mem_of_le {K : Submodule ℂ H} (hK : IsClosed (K : Set H)) {x : H} (hx : x ∈ K)
    (hle : earlier X r x ⊆ K) : gsRes X r x ∈ K := by
  have h1 : gsSpan X r x ≤ K :=
    topologicalClosure_minimal _ (span_le.2 hle) hK
  exact K.sub_mem hx (h1 (starProjection_apply_mem _ x))

/-- **(c)** The outputs lie in the closed span of the inputs. -/
theorem gsOut_subset_closure_span (X : Set H) (r : H → H → Prop) :
    gsOut X r ⊆ (span ℂ X).topologicalClosure := by
  rintro _ ⟨x, hx, -, rfl⟩
  refine Submodule.smul_mem _ _ (gsRes_mem_of_le (isClosed_topologicalClosure _)
    (le_topologicalClosure _ (subset_span hx)) fun y hy ↦ ?_)
  exact le_topologicalClosure _ (subset_span hy.1)

/-- **(c)** If the inputs lie in a closed subspace `K`, so do the outputs. -/
theorem gsOut_subset_of_subset {K : Submodule ℂ H} (hK : IsClosed (K : Set H)) (hX : X ⊆ K) :
    gsOut X r ⊆ K :=
  (gsOut_subset_closure_span X r).trans
    (topologicalClosure_minimal _ (span_le.2 hX) hK)

lemma norm_of_mem_gsOut {b : H} (hb : b ∈ gsOut X r) : ‖b‖ = 1 := by
  obtain ⟨x, -, hne, rfl⟩ := hb
  exact norm_smul_inv_norm hne

/-- For `r x y` (with `r` transitive), the residuals of `x` and `y` are orthogonal. -/
lemma inner_gsRes_gsRes (htr : ∀ x y z, x ∈ X → y ∈ X → z ∈ X → r x y → r y z → r x z)
    {x y : H} (hx : x ∈ X) (hy : y ∈ X) (hxy : r x y) :
    inner ℂ (gsRes X r x) (gsRes X r y) = 0 := by
  have hmem : gsRes X r x ∈ gsSpan X r y := by
    refine gsRes_mem_of_le (isClosed_topologicalClosure _)
      (le_topologicalClosure _ (subset_span ⟨hx, hxy⟩)) fun z hz ↦ ?_
    exact le_topologicalClosure _ (subset_span ⟨hz.1, htr z x y hz.1 hx hy hz.2 hxy⟩)
  exact (mem_orthogonal' _ _).1 (gsRes_mem_orthogonal y) _ hmem |> fun h ↦ by
    rw [inner_eq_zero_symm]; exact h

/-- **(a)** If `r` is transitive and trichotomous on `X`, the Gram–Schmidt outputs are
orthonormal. -/
theorem orthonormal_gsOut_of_trans
    (htr : ∀ x y z, x ∈ X → y ∈ X → z ∈ X → r x y → r y z → r x z)
    (htri : ∀ x y, x ∈ X → y ∈ X → r x y ∨ x = y ∨ r y x) :
    Orthonormal ℂ (Subtype.val : gsOut X r → H) := by
  refine ⟨fun b ↦ norm_of_mem_gsOut b.2, ?_⟩
  rintro ⟨_, x, hx, hxne, rfl⟩ ⟨_, y, hy, hyne, rfl⟩ hne
  simp only
  rw [inner_smul_left, inner_smul_right]
  rcases htri x y hx hy with h | rfl | h
  · rw [inner_gsRes_gsRes htr hx hy h, mul_zero, mul_zero]
  · exact absurd rfl hne
  · rw [← inner_conj_symm, inner_gsRes_gsRes htr hy hx h, map_zero, mul_zero, mul_zero]

/-- **(a)** The Gram–Schmidt outputs of a well-ordered set are orthonormal. -/
theorem orthonormal_gsOut (hr : IsWellOrder X fun x y ↦ r x y) :
    Orthonormal ℂ (Subtype.val : gsOut X r → H) :=
  orthonormal_gsOut_of_trans
    (fun x y z hx hy hz h1 h2 ↦ by
      have := hr; exact _root_.trans_of (fun x y : X ↦ r x y) (a := ⟨x, hx⟩) (b := ⟨y, hy⟩)
        (c := ⟨z, hz⟩) h1 h2)
    (fun x y hx hy ↦ by
      have := hr
      rcases trichotomous_of (fun x y : X ↦ r x y) ⟨x, hx⟩ ⟨y, hy⟩ with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (congrArg Subtype.val h))
      · exact Or.inr (Or.inr h))

/-- If `r` is well-founded on `X`, every input lies in the closed span of the outputs. -/
theorem subset_closure_span_gsOut (hwf : WellFounded fun x y : X ↦ r x y) :
    X ⊆ (span ℂ (gsOut X r)).topologicalClosure := by
  set C := (span ℂ (gsOut X r)).topologicalClosure
  suffices ∀ x : X, (x : H) ∈ C from fun x hx ↦ this ⟨x, hx⟩
  intro x
  induction x using hwf.induction with
  | _ x ih =>
    have hle : gsSpan X r x ≤ C :=
      topologicalClosure_minimal _ (span_le.2 fun y hy ↦ ih ⟨y, hy.1⟩ hy.2)
        (isClosed_topologicalClosure _)
    have hres : gsRes X r x ∈ C := by
      by_cases h0 : gsRes X r x = 0
      · rw [h0]; exact C.zero_mem
      · have hb : (‖gsRes X r x‖ : ℂ)⁻¹ • gsRes X r x ∈ C :=
          le_topologicalClosure _ (subset_span ⟨x, x.2, h0, rfl⟩)
        have hn : (‖gsRes X r x‖ : ℂ) ≠ 0 := by simpa using h0
        simpa [smul_smul, mul_inv_cancel₀ hn] using C.smul_mem (‖gsRes X r x‖ : ℂ) hb
    have : (x : H) = gsRes X r x + (gsSpan X r x).starProjection x := by
      simp [gsRes]
    rw [this]
    exact C.add_mem hres (hle (starProjection_apply_mem _ _))

/-- **(b)** For a well-ordered `X`, the outputs have the same closed span as the inputs. -/
theorem closure_span_gsOut (hwf : WellFounded fun x y : X ↦ r x y) :
    (span ℂ (gsOut X r)).topologicalClosure = (span ℂ X).topologicalClosure :=
  le_antisymm
    (topologicalClosure_minimal _ (span_le.2 (gsOut_subset_closure_span X r))
      (isClosed_topologicalClosure _))
    (topologicalClosure_minimal _ (span_le.2 (subset_closure_span_gsOut hwf))
      (isClosed_topologicalClosure _))

/-- **(b)** for a well-order. -/
theorem closure_span_gsOut_of_isWellOrder (hr : IsWellOrder X fun x y ↦ r x y) :
    (span ℂ (gsOut X r)).topologicalClosure = (span ℂ X).topologicalClosure :=
  closure_span_gsOut hr.wf

end OnbCohen
