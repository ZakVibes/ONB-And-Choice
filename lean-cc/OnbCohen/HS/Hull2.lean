import OnbCohen.HS.Identify
import OnbCohen.Hilbert.FmlParams

/-!
# The hull predicate `HSHull2` (Push H4b)

`HSHull2 S` is `HSHull S` together with the Stage-4 parameters: every rational cut `ratCut q`
(so the `StmtParams` of `Hilbert/Translate.lean` are in `S` and fixed by the collapse) and the
five `FmlParams` (design `hs-design.md` §13 D5, §12 C1).

## Main definitions
* `HSHull2 S`, the seed `hsSeed2`, the concrete countable hull `hsHull2` and `hsHull2_spec`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData

/-- The hull predicate from H4 on: `HSHull` + the Stage-4 parameters (design §13 D5, §12 C1). -/
structure HSHull2 (S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}) : Prop
    extends HSHull S where
  ratCut_mem : ∀ q : ℚ, Hilbert.ratCut q ∈ S
  fmlParams_mem : ∀ z ∈ Hilbert.FmlParams, z ∈ S

/-- The countable seed for `hsHull2`. -/
noncomputable def hsSeed2 : Set ZFSet.{0} :=
  hsSeed ∪ (Set.range Hilbert.ratCut ∪ Hilbert.FmlParams)

theorem countable_hsSeed2 : hsSeed2.Countable :=
  countable_hsSeed.union ((Set.countable_range _).union Hilbert.countable_fmlParams)

/-- A concrete countable elementary hull satisfying `HSHull2`. -/
noncomputable def hsHull2 : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0} :=
  hsData.hull hsSeed2 countable_hsSeed2

instance : Countable hsHull2 := inferInstanceAs (Countable (hsData.hull _ _))

theorem hsHull2_spec : HSHull2 hsHull2 := by
  have h2 := hsData.subset_hull hsSeed2 countable_hsSeed2
  have h : ∀ x ∈ hsSeed, x ∈ hsHull2 := fun x hx ↦ h2 (Or.inl hx)
  refine ⟨⟨h _ ?_, h _ ?_, h _ ?_, h _ ?_, h _ ?_, h _ ?_⟩,
    fun q ↦ h2 (Or.inr (Or.inl ⟨q, rfl⟩)), fun z hz ↦ h2 (Or.inr (Or.inr hz))⟩ <;>
  simp [hsSeed]

end OnbCohen.HS
