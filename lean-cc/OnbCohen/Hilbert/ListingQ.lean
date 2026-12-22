import OnbCohen.Theorem

/-!
# `Q_E` read through `N`-vectors (Stage 4, Push 28b, item 2c)

The listing formula defines `w = Q_E v` inside `N` without the completion: `w ∈ N_E` and
`⟨z, v⟩ = ⟨z, w⟩` for every **`N`-vector** `z ∈ N_E`. This is correct because the `N`-vectors
of `N_E` are dense in `N_E` (Lemma Q (d): `N_E = cl Q_E[S_E]` and `Q_E[S_E] ⊆ S_E ⊆ H^N`).
Needs `Dense a` (Lemma Q needs Corollary CS).
-/

open Equiv

namespace OnbCohen.Hilbert

variable {X : Type*} {a : ℕ → ℕ → X} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {E₀ : Finset ℕ} {VN SN : Type*} [MulAction (Perm ℕ) VN] [MulAction (Perm ℕ) SN]
  (𝔖 : SymmetricSystem a H E₀ VN SN)

/-- **`Q_E` through `N`-vectors**: `Q_E v = w` iff `w ∈ N_E` and `⟨z, v⟩ = ⟨z, w⟩` for all
`N`-vectors `z ∈ N_E`. -/
theorem Q_eq_iff_of_inN (hd : Dense a) {E : Finset ℕ} (hE : E₀ ⊆ E) (v w : H) :
    𝔖.Q E v = w ↔ 𝔖.Q E w = w ∧
      ∀ z ∈ 𝔖.inN, 𝔖.Q E z = z → inner ℂ z v = inner ℂ z w := by
  have hsym := (𝔖.isStarProjection_Q hd E).isSelfAdjoint.isSymmetric
  have hidem : ∀ x, 𝔖.Q E (𝔖.Q E x) = 𝔖.Q E x := fun x ↦ (𝔖.mem_NSub).1 (𝔖.Q_apply_mem_NSub hd E x)
  constructor
  · rintro rfl
    refine ⟨hidem v, fun z _ hz ↦ ?_⟩
    conv_lhs => rw [← hz]
    exact hsym z v
  · rintro ⟨hw, hz⟩
    set d := v - w
    -- `d ⊥ N_E`: first on `Q_E[S_E]`, then on its closure
    have h0 : ∀ z ∈ closure (⇑(𝔖.Q E) '' 𝔖.S E), inner ℂ z d = 0 := by
      refine fun z hz' ↦ closure_minimal (t := {z | inner ℂ z d = 0}) ?_
        (isClosed_eq (continuous_id.inner continuous_const) continuous_const) hz'
      rintro _ ⟨x, hx, rfl⟩
      change inner ℂ _ (v - w) = 0
      rw [inner_sub_right, hz _ (𝔖.S_subset_inN E (𝔖.Q_apply_mem_S hE hx)) (hidem x), sub_self]
    have hQd : inner ℂ (𝔖.Q E d) d = 0 := by
      refine h0 _ ?_
      rw [𝔖.closure_Q_image_S hd hE]
      exact hidem d
    have hQd0 : 𝔖.Q E d = 0 := by
      rw [← inner_self_eq_zero (𝕜 := ℂ)]
      have := hsym (𝔖.Q E d) d
      simp only [ContinuousLinearMap.coe_coe] at this
      rw [← this, hidem, hQd]
    rw [map_sub, hw, sub_eq_zero] at hQd0
    exact hQd0

end OnbCohen.Hilbert
