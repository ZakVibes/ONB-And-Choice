import OnbCohen.StageChain
import OnbCohen.TheoremAbove
import OnbCohen.HS.StageDef
import OnbCohen.HS.StageGlue
import OnbCohen.HS.StrataGlue

/-!
# The stage chain in the Holy–Schilhan model (Push H4d, Layer C2)

Assembles Layers A, B, and C1 for a Hilbert space `h ∈ N = modelNOf S G`:

* `leVec`, `ltVec`: the strata `S_{≤α}` and `S_{<α}` embedded in `HilbCompletion N h hh`.
* `hs_chain_onb`: chaining orthonormal sets `B α` over all hull stages `α ≥ α₀` yields an
  orthonormal set with dense span in `HilbCompletion N h hh`.
* `hs_stage_whole`, `hs_stage_above`: the per-stage Stage 1 bases `onbSet f` and `onbSetAbove f`
  (at `E₀ = ∅`) stated directly in the form required by `hs_chain_onb`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Hilbert

section ChainHS

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)} {h : ZFSet.{0}}

/-- `S_{≤α}` as vectors of the completion. -/
def leVec (hh : IsIPS (modelNOf S G) h) (Xd : S) (α : Stage) :
    Set (HilbCompletion (modelNOf S G) h hh) :=
  {v | ∃ y : Vec h, v = embed hh y ∧ y.1 ∈ leSet S G Xd α}

/-- `S_{<α}` as vectors of the completion. -/
def ltVec (hh : IsIPS (modelNOf S G) h) (Xd : S) (α : Stage) :
    Set (HilbCompletion (modelNOf S G) h hh) :=
  {v | ∃ y : Vec h, v = embed hh y ∧ y.1 ∈ ltSet S G Xd α}

/-- **The HS stage-chain theorem:** chaining orthonormal sets `B α` across all hull stages
`α ≥ α₀` (using the whole basis at `α₀` and pieces orthogonal to `ltVec α` for `α > α₀`) yields
an orthonormal set with dense span in `HilbCompletion (modelNOf S G) h hh`. -/
theorem hs_chain_onb (hS : HSHull S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) (Xd : S) (hXd : hval S G Xd.1 = ipsX h) {α₀ : Stage}
    (hα₀ : StIn S α₀) (B : Stage → Set (HilbCompletion (modelNOf S G) h hh))
    (hB : ∀ α, StIn S α → α₀ ≤ α →
      Orthonormal ℂ (Subtype.val : B α → HilbCompletion (modelNOf S G) h hh))
    (hsub : ∀ α, StIn S α → α₀ ≤ α →
      B α ⊆ (Submodule.span ℂ (leVec hh Xd α)).topologicalClosure)
    (hbase : leVec hh Xd α₀ ⊆ (Submodule.span ℂ (B α₀)).topologicalClosure)
    (hperp : ∀ α, StIn S α → α₀ < α → ∀ b ∈ B α, ∀ x ∈ ltVec hh Xd α, inner ℂ x b = 0)
    (hstep : ∀ α, StIn S α → α₀ < α →
      leVec hh Xd α ⊆ (Submodule.span ℂ (B α ∪ ltVec hh Xd α)).topologicalClosure) :
    Orthonormal ℂ (Subtype.val :
        (⋃ α, ⋃ (_ : StIn S α ∧ α₀ ≤ α), B α) → HilbCompletion (modelNOf S G) h hh) ∧
      (Submodule.span ℂ (⋃ α, ⋃ (_ : StIn S α ∧ α₀ ≤ α), B α)).topologicalClosure = ⊤ := by
  let ι := {α : Stage // StIn S α ∧ α₀ ≤ α}
  let L' : ι → Set (HilbCompletion (modelNOf S G) h hh) := fun i ↦ leVec hh Xd i.1
  let B' : ι → Set (HilbCompletion (modelNOf S G) h hh) := fun i ↦ B i.1
  have hU : (⋃ α, ⋃ (_ : StIn S α ∧ α₀ ≤ α), B α) = ⋃ i : ι, B' i := by
    ext v
    simp [ι, B']
  rw [hU]
  constructor
  · refine orthonormal_iUnion_of_chain L' B'
      (fun i ↦ hB i.1 i.2.1 i.2.2) (fun i ↦ hsub i.1 i.2.1 i.2.2) ?_
    intro i j hji b hb x hx
    have hlt : α₀ < i.1 := lt_of_le_of_lt j.2.2 hji
    obtain ⟨y, rfl, hy⟩ := hx
    have hylt : y.1 ∈ ltSet S G Xd i.1 :=
      (mem_ltSet_iff_exists_leSet_ge hS hG i.2.1 hlt).2 ⟨j.1, j.2.2, hji, hy⟩
    exact hperp i.1 i.2.1 hlt b hb (embed hh y) ⟨y, rfl, hylt⟩
  · have hchain : ∀ i : ι, L' i ⊆ (Submodule.span ℂ (⋃ j : ι, B' j)).topologicalClosure := by
      refine subset_closure_span_iUnion_of_chain L' B' fun i ↦ ?_
      rcases eq_or_lt_of_le i.2.2 with heq | hlt
      · have hi : i.1 = α₀ := heq.symm
        calc L' i = leVec hh Xd α₀ := by simp [L', hi]
          _ ⊆ (Submodule.span ℂ (B α₀)).topologicalClosure := hbase
          _ ≤ (Submodule.span ℂ (B' i ∪ ⋃ j : ι, ⋃ (_ : j < i), L' j)).topologicalClosure := by
            refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
            intro v hv
            exact Set.mem_union_left _ (by simpa [B', hi] using hv)
      · refine (hstep i.1 i.2.1 hlt).trans
          (Submodule.topologicalClosure_mono (Submodule.span_mono ?_))
        rintro v (hv | hv)
        · exact Set.mem_union_left _ hv
        · refine Set.mem_union_right _ ?_
          obtain ⟨y, rfl, hy⟩ := hv
          obtain ⟨β, hα₀β, hβi, hyβ⟩ :=
            (mem_ltSet_iff_exists_leSet_ge hS hG i.2.1 hlt).1 hy
          have hβS : StIn S β := i.2.1.of_lt hS.omega_mem hβi
          exact Set.mem_iUnion.2 ⟨⟨β, hβS, hα₀β⟩, Set.mem_iUnion.2 ⟨hβi, ⟨y, rfl, hyβ⟩⟩⟩
    have hrange : Set.range (embed hh) ⊆ (Submodule.span ℂ (⋃ j : ι, B' j)).topologicalClosure := by
      rintro _ ⟨y, rfl⟩
      have hpack : ZFSet.pair (ipsX h) (ZFSet.pair (ipsAdd h) (ZFSet.pair (ipsSmul h) (ipsIp h))) ∈
          modelNOf S G := by
        have := hh.mem_N
        rwa [hh.is_tuple, packIPS] at this
      have hXN : ipsX h ∈ modelNOf S G := (mem_of_pair_mem_N isTransitive_modelNOf hpack).1
      have hyN : y.1 ∈ modelNOf S G := isTransitive_modelNOf.mem_trans y.2 hXN
      have hyX : y.1 ∈ hval S G Xd.1 := by rw [hXd]; exact y.2
      obtain ⟨α, hα, hle, hyα⟩ := exists_mem_leSet hS hG hα₀ hyX hyN
      exact hchain ⟨α, hα, hle⟩ ⟨y, rfl, hyα⟩
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ closure (Set.range (embed hh)) := by
      rw [closure_range_embed_eq_univ hh]; trivial
    exact closure_minimal hrange (Submodule.isClosed_topologicalClosure _) hx

/-- **Base stage (`α = α₀`):** the whole stage-`α` basis `onbSet f` (with `E₀ = ∅`) is
orthonormal and has closed span equal to `cl span (leVec hh Xd α)`. -/
theorem hs_stage_whole (hS : HSHull2 S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}}
    (hHd : Hd ∈ S ∧ hsData.IsName Hd ∧ hsData.HS Hd) (hHdv : hval S G Hd = h)
    (hE₀ : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ ((∅ : Finset ℕ) : Set ℕ))) ≤ hsData.sym Hd)
    (hσ : IsSigmaHilbN (modelNOf S G) h) (Xd : S) (hXd : hval S G Xd.1 = ipsX h)
    (𝔄 : AssemblyData (hsSystem hS hG hα hh hHd hHdv (E₀ := ∅) hE₀ hσ))
    {f : 𝔄.FN} (hf : 𝔄.Lists f) :
    Orthonormal ℂ (Subtype.val : 𝔄.onbSet f → HilbCompletion (modelNOf S G) h hh) ∧
      (Submodule.span ℂ (𝔄.onbSet f)).topologicalClosure =
        (Submodule.span ℂ (leVec hh Xd α)).topologicalClosure := by
  have hd : Dense (aAt hG hα) := dense_aAt hS.toHSHull hG hα
  have hlev :
      {v | ∃ E, v ∈ level (hsCore hS hG hα hh hHd hHdv (E₀ := ∅) hE₀).Gr
        (hsCore hS hG hα hh hHd hHdv (E₀ := ∅) hE₀).vHS
        (hsCore hS hG hα hh hHd hHdv (E₀ := ∅) hE₀).vval E} = leVec hh Xd α := by
    ext v
    exact hsCore_exists_level_iff hS hG hα hh hHd hHdv hE₀ Xd hXd v
  refine ⟨AssemblyData.orthonormal_onbSet hd hf, ?_⟩
  rw [AssemblyData.closure_span_onbSet_eq_closure_span_levels hd hf]
  exact congrArg (fun s ↦ (Submodule.span ℂ s).topologicalClosure) hlev

/-- **Later stages (`α > α₀`):** the basis with the bottom piece left out (`onbSetAbove f`, with
`E₀ = ∅`) is orthonormal, lies in `cl span (leVec hh Xd α)`, is orthogonal to `ltVec hh Xd α`,
and together with `ltVec hh Xd α` spans `leVec hh Xd α`. -/
theorem hs_stage_above (hS : HSHull2 S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}}
    (hHd : Hd ∈ S ∧ hsData.IsName Hd ∧ hsData.HS Hd) (hHdv : hval S G Hd = h)
    (hE₀ : fix (lowLabels α ∪ (({α} : Set Stage) ×ˢ ((∅ : Finset ℕ) : Set ℕ))) ≤ hsData.sym Hd)
    (hσ : IsSigmaHilbN (modelNOf S G) h) (Xd : S) (hXd : hval S G Xd.1 = ipsX h)
    (𝔄 : AssemblyData (hsSystem hS hG hα hh hHd hHdv (E₀ := ∅) hE₀ hσ))
    {f : 𝔄.FN} (hf : 𝔄.Lists f) :
    Orthonormal ℂ (Subtype.val : 𝔄.onbSetAbove f → HilbCompletion (modelNOf S G) h hh) ∧
      𝔄.onbSetAbove f ⊆ (Submodule.span ℂ (leVec hh Xd α)).topologicalClosure ∧
      (∀ b ∈ 𝔄.onbSetAbove f, ∀ x ∈ ltVec hh Xd α, inner ℂ x b = 0) ∧
      leVec hh Xd α ⊆ (Submodule.span ℂ (𝔄.onbSetAbove f ∪ ltVec hh Xd α)).topologicalClosure := by
  have hd : Dense (aAt hG hα) := dense_aAt hS.toHSHull hG hα
  have hbot :
      level (hsCore hS hG hα hh hHd hHdv (E₀ := ∅) hE₀).Gr
        (hsCore hS hG hα hh hHd hHdv (E₀ := ∅) hE₀).vHS
        (hsCore hS hG hα hh hHd hHdv (E₀ := ∅) hE₀).vval ∅ = ltVec hh Xd α := by
    ext v
    exact hsCore_level_empty_iff hS hG hα hh hHd hHdv hE₀ Xd hXd v
  have hspan := (hs_stage_whole hS hG hα hh hHd hHdv hE₀ hσ Xd hXd 𝔄 hf).2
  refine ⟨AssemblyData.orthonormal_onbSetAbove hd hf, ?_, ?_, ?_⟩
  · intro b hb
    rw [← hspan]
    exact Submodule.le_topologicalClosure _
      (Submodule.subset_span (AssemblyData.onbSetAbove_subset_onbSet hb))
  · intro b hb x hx
    rw [← hbot] at hx
    exact AssemblyData.inner_level_onbSetAbove hd hf hx hb
  · intro v hv
    obtain ⟨E, hEv⟩ := (hsCore_exists_level_iff hS hG hα hh hHd hHdv hE₀ Xd hXd v).2 hv
    rw [← hbot]
    exact AssemblyData.level_subset_closure_span_above hd hf E hEv

end ChainHS

end OnbCohen.HS
