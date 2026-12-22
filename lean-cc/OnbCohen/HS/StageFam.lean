import OnbCohen.TheoremFam
import OnbCohen.HS.StageChainHS

/-!
# Per-stage bare-family theorems in the Holy–Schilhan model (Push H4e, Step 2)

Specializes `TheoremFam.lean` to `hsSystem` (at `E₀ = ∅`), giving the `AssemblyData`-free
versions of `hs_stage_whole` and `hs_stage_above` (`HS/StageChainHS.lean`):

* `hs_stage_whole_fam`: from `ListsFam X r`, `famSet X r` is orthonormal with closed span
  equal to `cl span (leVec hh Xd α)`.
* `hs_stage_above_fam`: from `ListsFamAbove X r`, `famSetAbove X r` is orthonormal, lies in
  `cl span (leVec hh Xd α)`, is orthogonal to `ltVec hh Xd α`, and together with `ltVec hh Xd α`
  spans `leVec hh Xd α`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Hilbert

section StageFam

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- **Base stage (`α = α₀`), bare-family form:** from `ListsFam X r` at `E₀ = ∅`,
`famSet X r` is orthonormal and has closed span equal to `cl span (leVec hh Xd α)`. -/
theorem hs_stage_whole_fam (hS : HSHull2 S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}}
    (hHd : Hd ∈ S ∧ hsData.IsName Hd ∧ hsData.HS Hd) (hHdv : hval S G Hd = h)
    (hE₀ : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ ((∅ : Finset ℕ) : Set ℕ))) ≤
      hsData.sym Hd)
    (hσ : IsSigmaHilbN (modelNOf S G) h) (Xd : S) (hXd : hval S G Xd.1 = ipsX h)
    (X : Finset ℕ → Set (HilbCompletion (modelNOf S G) h hh))
    (r : Finset ℕ → HilbCompletion (modelNOf S G) h hh →
      HilbCompletion (modelNOf S G) h hh → Prop)
    (hf : (hsSystem hS hG hα hh hHd hHdv (E₀ := ∅) hE₀ hσ).ListsFam X r) :
    Orthonormal ℂ (Subtype.val :
        (hsSystem hS hG hα hh hHd hHdv (E₀ := ∅) hE₀ hσ).famSet X r →
          HilbCompletion (modelNOf S G) h hh) ∧
      (Submodule.span ℂ
        ((hsSystem hS hG hα hh hHd hHdv (E₀ := ∅) hE₀ hσ).famSet X r)).topologicalClosure =
        (Submodule.span ℂ (leVec hh Xd α)).topologicalClosure := by
  have hd : Dense (aAt hG hα) := dense_aAt hS.toHSHull hG hα
  have hlev :
      {v | ∃ E, v ∈ level (hsCore hS hG hα hh hHd hHdv (E₀ := ∅) hE₀).Gr
        (hsCore hS hG hα hh hHd hHdv (E₀ := ∅) hE₀).vHS
        (hsCore hS hG hα hh hHd hHdv (E₀ := ∅) hE₀).vval E} = leVec hh Xd α := by
    ext v
    exact hsCore_exists_level_iff hS hG hα hh hHd hHdv hE₀ Xd hXd v
  refine ⟨SymmetricSystem.orthonormal_famSet _ _ _ hd hf, ?_⟩
  rw [SymmetricSystem.closure_span_famSet _ _ _ hd hf]
  exact congrArg (fun s ↦ (Submodule.span ℂ s).topologicalClosure) hlev

/-- **Later stages (`α > α₀`), bare-family form:** from `ListsFamAbove X r` at `E₀ = ∅`,
`famSetAbove X r` is orthonormal, lies in `cl span (leVec hh Xd α)`, is orthogonal to
`ltVec hh Xd α`, and together with `ltVec hh Xd α` spans `leVec hh Xd α`. -/
theorem hs_stage_above_fam (hS : HSHull2 S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}}
    (hHd : Hd ∈ S ∧ hsData.IsName Hd ∧ hsData.HS Hd) (hHdv : hval S G Hd = h)
    (hE₀ : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ ((∅ : Finset ℕ) : Set ℕ))) ≤
      hsData.sym Hd)
    (hσ : IsSigmaHilbN (modelNOf S G) h) (Xd : S) (hXd : hval S G Xd.1 = ipsX h)
    (X : Finset ℕ → Set (HilbCompletion (modelNOf S G) h hh))
    (r : Finset ℕ → HilbCompletion (modelNOf S G) h hh →
      HilbCompletion (modelNOf S G) h hh → Prop)
    (hf : (hsSystem hS hG hα hh hHd hHdv (E₀ := ∅) hE₀ hσ).ListsFamAbove X r) :
    Orthonormal ℂ (Subtype.val :
        (hsSystem hS hG hα hh hHd hHdv (E₀ := ∅) hE₀ hσ).famSetAbove X r →
          HilbCompletion (modelNOf S G) h hh) ∧
      (hsSystem hS hG hα hh hHd hHdv (E₀ := ∅) hE₀ hσ).famSetAbove X r ⊆
        (Submodule.span ℂ (leVec hh Xd α)).topologicalClosure ∧
      (∀ b ∈ (hsSystem hS hG hα hh hHd hHdv (E₀ := ∅) hE₀ hσ).famSetAbove X r,
        ∀ x ∈ ltVec hh Xd α, inner ℂ x b = 0) ∧
      leVec hh Xd α ⊆ (Submodule.span ℂ
        ((hsSystem hS hG hα hh hHd hHdv (E₀ := ∅) hE₀ hσ).famSetAbove X r ∪
          ltVec hh Xd α)).topologicalClosure := by
  have hd : Dense (aAt hG hα) := dense_aAt hS.toHSHull hG hα
  have hlev :
      {v | ∃ E, v ∈ level (hsSystem hS hG hα hh hHd hHdv (E₀ := ∅) hE₀ hσ).Gr
        (hsSystem hS hG hα hh hHd hHdv (E₀ := ∅) hE₀ hσ).vHS
        (hsSystem hS hG hα hh hHd hHdv (E₀ := ∅) hE₀ hσ).vval E} = leVec hh Xd α := by
    ext v
    exact hsCore_exists_level_iff hS hG hα hh hHd hHdv hE₀ Xd hXd v
  have hbot :
      level (hsCore hS hG hα hh hHd hHdv (E₀ := ∅) hE₀).Gr
        (hsCore hS hG hα hh hHd hHdv (E₀ := ∅) hE₀).vHS
        (hsCore hS hG hα hh hHd hHdv (E₀ := ∅) hE₀).vval ∅ = ltVec hh Xd α := by
    ext v
    exact hsCore_level_empty_iff hS hG hα hh hHd hHdv hE₀ Xd hXd v
  refine ⟨SymmetricSystem.orthonormal_famSetAbove _ _ _ hd hf, ?_, ?_, ?_⟩
  · have hsub := SymmetricSystem.famSetAbove_subset_closure_span_levels _ _ _ hd hf
    rwa [hlev] at hsub
  · intro b hb x hx
    rw [← hbot] at hx
    exact SymmetricSystem.inner_level_famSetAbove _ _ _ hd hf hx hb
  · intro v hv
    obtain ⟨E, hEv⟩ := (hsCore_exists_level_iff hS hG hα hh hHd hHdv hE₀ Xd hXd v).2 hv
    rw [← hbot]
    exact SymmetricSystem.level_subset_closure_span_famAbove _ _ _ hd hf E hEv

end StageFam

end OnbCohen.HS
