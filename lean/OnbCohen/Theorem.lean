import OnbCohen.Assembly

/-!
# The Theorem (Stage 1, Push 8b)

`onb-cohen.tex`, "Proof of the Theorem": for each level `E ⊇ E₀`, Gram–Schmidt applied to
`Q_E[S_E]` (well-ordered by the listing of A3) gives `B_E`, and `B = ⋃_E B_E` is an orthonormal
set with dense span, named in `N` (A4).

* `SymmetricSystem.NSub`: `N_E`, the fixed points of `Q_E`, as a closed subspace.
* `AssemblyData.orthonormal_onbSet`: `B` is orthonormal (Lemma Q (c) across levels, Gram–Schmidt
  (a) within a level); does not need `exists_level`.
* `AssemblyData.level_subset_closure_span`: `S_E ⊆ cl span B` for every `E` (Lemma Q (b), (d)),
  without `exists_level`.
* `AssemblyData.closure_span_onbSet_eq_closure_span_levels`: `cl span B = cl span (⋃_E S_E)`,
  without `exists_level` (used by the Holy–Schilhan stages).
* `AssemblyData.inN_subset_closure_span`: `H^N ⊆ cl span B` under the hypothesis `hlev`
  (`∀ h ∈ inN, ∃ E, h ∈ S_E`); no use of A1.
* `AssemblyData.exists_onb_named`: the main theorem; `cl span B = H` uses A1 (the hypothesis
  `hdense : closure 𝔖.inN = Set.univ`) and `hlev`.
* `AssemblyData.exists_onb_named_inN`: the A1-free form `H^N ⊆ cl span B` under `hlev`.
-/

namespace OnbCohen

open Equiv Submodule

universe u

namespace SymmetricSystem

variable {X : Type*} {a : ℕ → ℕ → X} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {E₀ : Finset ℕ} {VN SN : Type*}
  [MulAction (Perm ℕ) VN] [MulAction (Perm ℕ) SN] (𝔖 : SymmetricSystem a H E₀ VN SN)

/-- `N_E = {x | Q_E x = x}` (Lemma Q (a)) as a submodule: the kernel of `Q_E - 1`. -/
noncomputable def NSub (E : Finset ℕ) : Submodule ℂ H :=
  LinearMap.ker ((𝔖.Q E - ContinuousLinearMap.id ℂ H : H →L[ℂ] H) : H →ₗ[ℂ] H)

lemma mem_NSub {E : Finset ℕ} {x : H} : x ∈ 𝔖.NSub E ↔ 𝔖.Q E x = x := by
  simp [NSub, sub_eq_zero]

lemma isClosed_NSub (E : Finset ℕ) : IsClosed (𝔖.NSub E : Set H) :=
  ContinuousLinearMap.isClosed_ker _

/-- `Q_E x ∈ N_E` (`Q_E` is idempotent, Lemma Q (a)). -/
lemma Q_apply_mem_NSub (hd : Dense a) (E : Finset ℕ) (x : H) : 𝔖.Q E x ∈ 𝔖.NSub E := by
  rw [mem_NSub]
  have := congrArg (fun T : H →L[ℂ] H ↦ T x) (𝔖.isStarProjection_Q hd E).isIdempotentElem.eq
  simpa using this

/-- Lemma Q (d) as used in the Theorem: `Q_E x` lies in the closure of `Q_E[S_E]`, for every
`x ∈ H` (since `Q_E x ∈ N_E = cl Q_E[S_E]`). -/
lemma Q_apply_mem_closure_image (hd : Dense a) {E : Finset ℕ} (hE : E₀ ⊆ E) (x : H) :
    𝔖.Q E x ∈ closure (⇑(𝔖.Q E) '' 𝔖.S E) := by
  rw [𝔖.closure_Q_image_S hd hE]
  exact (𝔖.mem_NSub).1 (𝔖.Q_apply_mem_NSub hd E x)

end SymmetricSystem

namespace AssemblyData

variable {X : Type*} {a : ℕ → ℕ → X} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {E₀ : Finset ℕ} {VN SN : Type*}
  [MulAction (Perm ℕ) VN] [MulAction (Perm ℕ) SN] {𝔖 : SymmetricSystem a H E₀ VN SN}
  (𝔄 : AssemblyData.{u} 𝔖)

/-- A family name `f` *lists the pieces* if at each level `E ⊇ E₀` its set is `Q_E[S_E]`,
well-ordered by its relation (the property that `exists_listing` provides, A3). -/
def Lists (f : 𝔄.FN) : Prop :=
  ∀ E, E₀ ⊆ E →
    𝔄.fset f E = 𝔖.Q E '' 𝔖.S E ∧ IsWellOrder (𝔄.fset f E) fun x y ↦ 𝔄.frel f E x y

/-- `B_E`: Gram–Schmidt applied to the level-`E` set of `f`. -/
def piece (f : 𝔄.FN) (E : Finset ℕ) : Set H := gsOut (𝔄.fset f E) (𝔄.frel f E)

/-- `B = ⋃_{E ⊇ E₀} B_E`. -/
def onbSet (f : 𝔄.FN) : Set H := ⋃ E, ⋃ (_ : E₀ ⊆ E), 𝔄.piece f E

variable {𝔄}

lemma mem_onbSet {f : 𝔄.FN} {b : H} : b ∈ 𝔄.onbSet f ↔ ∃ E, E₀ ⊆ E ∧ b ∈ 𝔄.piece f E := by
  simp [onbSet]

lemma piece_subset_onbSet {f : 𝔄.FN} {E : Finset ℕ} (hE : E₀ ⊆ E) :
    𝔄.piece f E ⊆ 𝔄.onbSet f :=
  fun _ hb ↦ mem_onbSet.2 ⟨E, hE, hb⟩

/-- `B_E ⊆ N_E`: the inputs `Q_E[S_E]` lie in the closed subspace `N_E` (Gram–Schmidt (c)). -/
lemma piece_subset_NSub (hd : Dense a) {f : 𝔄.FN} (hf : 𝔄.Lists f) {E : Finset ℕ}
    (hE : E₀ ⊆ E) : 𝔄.piece f E ⊆ 𝔖.NSub E := by
  refine gsOut_subset_of_subset (𝔖.isClosed_NSub E) ?_
  rw [(hf E hE).1]
  rintro _ ⟨x, -, rfl⟩
  exact 𝔖.Q_apply_mem_NSub hd E x

/-- **`B` is orthonormal.** Within a level by Gram–Schmidt (a); across levels `E ≠ E'` because
`B_E ⊆ N_E ⊥ N_{E'} ⊇ B_{E'}` (Lemma Q (c)). -/
theorem orthonormal_onbSet (hd : Dense a) {f : 𝔄.FN} (hf : 𝔄.Lists f) :
    Orthonormal ℂ (Subtype.val : 𝔄.onbSet f → H) := by
  refine ⟨fun b ↦ ?_, ?_⟩
  · obtain ⟨E, -, hb⟩ := mem_onbSet.1 b.2
    exact norm_of_mem_gsOut hb
  rintro ⟨b, hb⟩ ⟨b', hb'⟩ hne
  obtain ⟨E, hE, hbE⟩ := mem_onbSet.1 hb
  obtain ⟨E', hE', hbE'⟩ := mem_onbSet.1 hb'
  by_cases hEE : E = E'
  · subst hEE
    exact (orthonormal_gsOut (hf E hE).2).2 (i := ⟨b, hbE⟩) (j := ⟨b', hbE'⟩)
      fun h ↦ hne (Subtype.ext (show b = b' from congrArg Subtype.val h))
  · have h1 := (𝔖.mem_NSub).1 (piece_subset_NSub hd hf hE hbE)
    have h2 := (𝔖.mem_NSub).1 (piece_subset_NSub hd hf hE' hbE')
    change inner ℂ b b' = 0
    rw [← h1, ← h2]
    exact 𝔖.inner_Q_Q_of_ne hd hE hE' hEE b b'

/-- `Q_E h ∈ cl span B` for every `h` and `E ⊇ E₀`: `Q_E h ∈ cl Q_E[S_E]` (Lemma Q (d)), and
`Q_E[S_E]` has the same closed span as `B_E` (Gram–Schmidt (b)). -/
lemma Q_apply_mem_closure_span (hd : Dense a) {f : 𝔄.FN} (hf : 𝔄.Lists f) {E : Finset ℕ}
    (hE : E₀ ⊆ E) (h : H) :
    𝔖.Q E h ∈ (span ℂ (𝔄.onbSet f)).topologicalClosure := by
  have h1 := 𝔖.Q_apply_mem_closure_image hd hE h
  rw [← (hf E hE).1] at h1
  have h2 : closure (𝔄.fset f E) ⊆ (span ℂ (𝔄.piece f E)).topologicalClosure := by
    rw [piece, closure_span_gsOut_of_isWellOrder (hf E hE).2,
      Submodule.topologicalClosure_coe]
    exact closure_mono subset_span
  exact Submodule.topologicalClosure_mono (span_mono (piece_subset_onbSet hE)) (h2 h1)

/-- **Level totality (without `exists_level`):** `S_E ⊆ cl span B` for every `E`. For `h ∈ S_E`,
`h ∈ S_{E ∪ E₀} ⊆ L_{E ∪ E₀}`, so `h = P_{E ∪ E₀} h = ∑_{E₀ ⊆ E'' ⊆ E ∪ E₀} Q_{E''} h`
(Lemma Q (b)). -/
theorem level_subset_closure_span (hd : Dense a) {f : 𝔄.FN} (hf : 𝔄.Lists f) (E : Finset ℕ) :
    level 𝔖.Gr 𝔖.vHS 𝔖.vval E ⊆ (span ℂ (𝔄.onbSet f)).topologicalClosure := by
  intro h hE
  have hE' : h ∈ 𝔖.S (E ∪ E₀) := 𝔖.S_mono Finset.subset_union_left hE
  have hL : h ∈ 𝔖.L (E ∪ E₀) := 𝔖.S_subset_L _ hE'
  rw [𝔖.eq_sum_Q_apply Finset.subset_union_right hL]
  refine Submodule.sum_mem _ fun E'' hE'' ↦ ?_
  exact Q_apply_mem_closure_span hd hf (Finset.mem_filter.1 hE'').2 h

/-- Without `exists_level`: the closed span of the basis is the closed span of the union of the
levels. -/
theorem closure_span_onbSet_eq_closure_span_levels (hd : Dense a) {f : 𝔄.FN} (hf : 𝔄.Lists f) :
    (span ℂ (𝔄.onbSet f)).topologicalClosure =
      (span ℂ {h : H | ∃ E, h ∈ level 𝔖.Gr 𝔖.vHS 𝔖.vval E}).topologicalClosure := by
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ (span_le.2 ?_)
      (Submodule.isClosed_topologicalClosure _)
    intro b hb
    obtain ⟨E, hE, hbE⟩ := mem_onbSet.1 hb
    refine gsOut_subset_of_subset (Submodule.isClosed_topologicalClosure _) ?_ hbE
    rw [(hf E hE).1]
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.le_topologicalClosure _ (subset_span ⟨E, 𝔖.Q_apply_mem_S hE hx⟩)
  · refine Submodule.topologicalClosure_minimal _ (span_le.2 ?_)
      (Submodule.isClosed_topologicalClosure _)
    rintro h ⟨E, hE⟩
    exact level_subset_closure_span hd hf E hE

/-- **Totality, A1-free form:** `H^N ⊆ cl span B` under `hlev` (`⋃_E S_E = H^N`). -/
theorem inN_subset_closure_span (hd : Dense a) {f : 𝔄.FN} (hf : 𝔄.Lists f)
    (hlev : ∀ h ∈ 𝔖.inN, ∃ E, h ∈ level 𝔖.Gr 𝔖.vHS 𝔖.vval E) :
    𝔖.inN ⊆ (span ℂ (𝔄.onbSet f)).topologicalClosure := by
  intro h hh
  obtain ⟨E, hE⟩ := hlev h hh
  exact level_subset_closure_span hd hf E hE

/-- With A1 (`hdense`) and `hlev`, `B` has dense span in `H`. -/
theorem closure_span_onbSet_eq_top (hd : Dense a) (hdense : closure 𝔖.inN = Set.univ)
    {f : 𝔄.FN} (hf : 𝔄.Lists f)
    (hlev : ∀ h ∈ 𝔖.inN, ∃ E, h ∈ level 𝔖.Gr 𝔖.vHS 𝔖.vval E) :
    (span ℂ (𝔄.onbSet f)).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ closure 𝔖.inN := by rw [hdense]; trivial
  exact closure_minimal (inN_subset_closure_span hd hf hlev)
    (Submodule.isClosed_topologicalClosure _) hx

/-- `B` is named (A4) and so consists of `N`-vectors. -/
lemma named_onbSet {f : 𝔄.FN} (hfHS : 𝔄.fHS f) : 𝔖.Named (𝔄.onbSet f) :=
  𝔄.gs_named f hfHS

/-- **The Theorem (Stage 1).** Under `hlev` (`⋃_E S_E = H^N`) and A1 (`hdense`: `H^N` is dense in
its completion), `H^N` has an orthonormal basis `B ∈ N`: some named set `B ⊆ H^N` is orthonormal
with dense span (`onb-cohen.tex`, "Proof of the Theorem"). -/
theorem exists_onb_named (𝔄 : AssemblyData.{u} 𝔖) (hd : Dense a)
    (hdense : closure 𝔖.inN = Set.univ)
    (hlev : ∀ h ∈ 𝔖.inN, ∃ E, h ∈ level 𝔖.Gr 𝔖.vHS 𝔖.vval E) :
    ∃ B : Set H, B ⊆ 𝔖.inN ∧ Orthonormal ℂ (Subtype.val : B → H) ∧
      (span ℂ B).topologicalClosure = ⊤ ∧ 𝔖.Named B := by
  obtain ⟨f, hfHS, hf⟩ := 𝔄.exists_listing
  exact ⟨𝔄.onbSet f, (named_onbSet hfHS).subset_inN, orthonormal_onbSet hd hf,
    closure_span_onbSet_eq_top hd hdense hf hlev, named_onbSet hfHS⟩

/-- **The Theorem, A1-free form:** under `hlev`, some named `B ⊆ H^N` is orthonormal and its closed
span contains `H^N` (i.e. `B` is an ONB of `H^N` inside `N`). Does not assume A1. -/
theorem exists_onb_named_inN (𝔄 : AssemblyData.{u} 𝔖) (hd : Dense a)
    (hlev : ∀ h ∈ 𝔖.inN, ∃ E, h ∈ level 𝔖.Gr 𝔖.vHS 𝔖.vval E) :
    ∃ B : Set H, B ⊆ 𝔖.inN ∧ Orthonormal ℂ (Subtype.val : B → H) ∧
      𝔖.inN ⊆ (span ℂ B).topologicalClosure ∧ 𝔖.Named B := by
  obtain ⟨f, hfHS, hf⟩ := 𝔄.exists_listing
  exact ⟨𝔄.onbSet f, (named_onbSet hfHS).subset_inN, orthonormal_onbSet hd hf,
    inN_subset_closure_span hd hf hlev, named_onbSet hfHS⟩

end AssemblyData

end OnbCohen
