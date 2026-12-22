import OnbCohen.HS.OrderFam

/-!
# Sets of `N` described by `DefBy` formulas (Push H3d2, generic tools)

For a transitive `N ⊨ ZF`:
* `exists_pair_components`: a set of `N` containing the components of all pairs in `F ∈ N`.
* `exists_powerset_superset`: the power set axiom.
* `mem_of_defBy_bound`: a set described by a `DefBy` formula (parameters in `N`) and bounded by
  a set of `N` is in `N`.
* `hasSupp_of_defBy`: L8 (`HasSupp.of_definable`) for a set described by a `DefBy` formula.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen OnbCohen.Hilbert

private theorem powerSet_mem_ZF : powerSet Lset ∈ ZF Lset :=
  Or.inl (Or.inl (Or.inl (by simp)))

section Generic

variable {N : ZFSet.{0}} (hN : N.IsTransitive)
include hN

/-- Some set of `N` contains both components of every pair in `F`. -/
theorem exists_pair_components (hZF : letI := setStr N; {x // x ∈ N} ⊨ ZF Lset)
    {F : ZFSet.{0}} (hF : F ∈ N) :
    ∃ D ∈ N, ∀ a b, ZFSet.pair a b ∈ F → a ∈ D ∧ b ∈ D := by
  obtain ⟨U, hUN, hU⟩ := exists_sUnion_superset hN hZF hF
  obtain ⟨D, hDN, hD⟩ := exists_sUnion_superset hN hZF hUN
  refine ⟨D, hDN, fun a b h ↦ ?_⟩
  have h2 : ({a, b} : ZFSet.{0}) ∈ U := hU _ h _ (by simp [ZFSet.pair])
  exact ⟨hD _ h2 a (by simp), hD _ h2 b (by simp)⟩

omit hN in
/-- **Power set in a transitive `N ⊨ ZF`**: some `P ∈ N` contains every subset of `A` in `N`. -/
theorem exists_powerset_superset (hZF : letI := setStr N; {x // x ∈ N} ⊨ ZF Lset)
    {A : ZFSet.{0}} (hA : A ∈ N) : ∃ P ∈ N, ∀ s ∈ N, (∀ y ∈ s, y ∈ A) → s ∈ P := by
  let := setStr N
  have : SetStructure Lset {z // z ∈ N} (memN N) := Lset.setStructureOf _
  have : Nonempty {z // z ∈ N} := ⟨⟨A, hA⟩⟩
  have := hZF
  have hpow := (realize_powerSet (L := Lset) (r := memN N)).1
    (Theory.realize_sentence_of_mem (ZF Lset) powerSet_mem_ZF)
  obtain ⟨P, hP⟩ := hpow ⟨A, hA⟩
  exact ⟨P.1, P.2, fun s hs hsub ↦ hP ⟨s, hs⟩ fun w hw ↦ hsub _ hw⟩

/-- A set described by a `DefBy` formula (parameters in `N`) and bounded by a set of `N` is in
`N` (Separation). -/
theorem mem_of_defBy_bound (hZF : letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) {k : ℕ}
    {φ : Lset.BoundedFormula Empty (k + 1)} {R : (Fin (k + 1) → ZFSet.{0}) → Prop}
    (hφ : DefBy N φ R) (w : Fin k → ZFSet.{0}) (hw : ∀ i, w i ∈ N) {A Y : ZFSet.{0}}
    (hA : A ∈ N) (hsub : ∀ z ∈ Y, z ∈ A) (h : ∀ z, z ∈ Y ↔ R (Matrix.vecCons z w)) :
    Y ∈ N := by
  have h1 := sep_mem_of_defBy hN hZF hφ w hw hA
  have h2 : Y = A.sep (fun z ↦ R (Matrix.vecCons z w)) := by
    ext z
    rw [ZFSet.mem_sep, ← h z]
    exact ⟨fun hz ↦ ⟨hsub z hz, hz⟩, And.right⟩
  rw [h2]
  exact h1

end Generic

section GenericSupp

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- **L8 for a set described by a `DefBy` formula**: if `Y ∈ N` is `{z : R (z, w)}` with `R`
defined by a formula and the parameters `w` of support `e`, then `Y` has support `e`. -/
theorem hasSupp_of_defBy (hG : IsGenericM S G) {k : ℕ}
    {φ : Lset.BoundedFormula Empty (k + 1)} {R : (Fin (k + 1) → ZFSet.{0}) → Prop}
    (hφ : DefBy (modelNOf S G) φ R) (w : Fin k → ZFSet.{0}) {e : Set Label}
    (hw : ∀ i, HasSupp S G e (w i)) {Y : ZFSet.{0}} (hY : Y ∈ modelNOf S G)
    (h : ∀ z, z ∈ Y ↔ R (Matrix.vecCons z w)) : HasSupp S G e Y := by
  have hN : (modelNOf S G).IsTransitive := isTransitive_modelNOf
  let ρ : Fin (k + 1) → Fin (k + 2) := Fin.cons 0 fun i ↦ i.succ.succ
  have hψ : DefBy (modelNOf S G)
      (∀' ((memA 0 (Fin.succ 0)).iff (reindex φ (Fin.rev ∘ ρ ∘ Fin.rev))))
      fun v : Fin (k + 1) → ZFSet.{0} ↦ ∀ x ∈ modelNOf S G,
        (x ∈ v 0 ↔ R (Matrix.vecCons x (Matrix.vecTail v))) := by
    refine (((DefBy.mem (k := k + 2) 0 (Fin.succ 0)).iff (hφ.subst ρ)).all).of_iff fun v _ ↦ ?_
    refine forall₂_congr fun x _ ↦ iff_congr Iff.rfl ?_
    have hρ : (fun j ↦ Matrix.vecCons x v (ρ j)) = Matrix.vecCons x (Matrix.vecTail v) := by
      funext j
      refine Fin.cases ?_ (fun i ↦ ?_) j <;> rfl
    rw [hρ]
  let w' : Fin k → NOf S G := fun i ↦ ⟨w (Fin.rev i), (hw _).mem⟩
  refine HasSupp.of_definable hG
    (∀' ((memA 0 (Fin.succ 0)).iff (reindex φ (Fin.rev ∘ ρ ∘ Fin.rev)))) w' (fun i ↦ hw _)
    ⟨Y, hY⟩ fun z ↦ ?_
  have h1 := hψ (Fin.snoc (α := fun _ ↦ NOf S G) w' z)
  rw [DefBy.rev_snoc] at h1
  have hw' : (fun i ↦ (w' (Fin.rev i)).1) = w := by funext i; simp [w']
  rw [hw'] at h1
  refine h1.trans ?_
  change (∀ x ∈ modelNOf S G, (x ∈ z.1 ↔ R (Matrix.vecCons x w))) ↔ z = ⟨Y, hY⟩
  constructor
  · intro H
    apply Subtype.ext
    ext p
    exact ⟨fun hp ↦ (h p).2 ((H p (hN.mem_trans hp z.2)).1 hp),
      fun hp ↦ (H p (hN.mem_trans hp hY)).2 ((h p).1 hp)⟩
  · rintro rfl p -
    exact h p

end GenericSupp

end OnbCohen.HS
