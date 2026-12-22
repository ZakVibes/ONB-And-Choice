import OnbCohen.HS.Order
import OnbCohen.HS.DCSeq
import OnbCohen.HS.Definable

/-!
# L12: the orders of all `C_α` as one element of `N` with empty support (Push H3b, part 2)

Design `hs-design.md` §4, L12. The relation
`ltRel = {(g, h) : ∃ C ∈ famVal, g ∈ C ∧ h ∈ C, LtC g h}` (the union of the orders `<_α` of
`HS/Order.lean`; the sets `C_α` are pairwise disjoint, `CVal_disjoint`) is one set of `N`, and
it has **empty support**: it is the unique set of `N` defined by a formula from the parameters
`famVal` and `ω`, both of empty support (L8, `HasSupp.of_definable`).

## Main definitions
* `InLt F w p`: `p = (g, h)` with `g, h` in a common member of `F` and `LtCw w g h`.
* `inLtBF`, `isLtRelBF`: the explicit formulas of `InLt` (variables `(p, F, w)`) and of
  "`z` is the set of all `p ∈ N` with `InLt F w p`" (variables `(z, F, w)`).
* `ltRel S G`.

## Main results
* `defBy_inLtBF`, `defBy_isLtRelBF` (any transitive `N`).
* `mem_ltRel_iff_inLt`, `mem_ltRel`, `exists_of_mem_ltRel`.
* `exists_sUnion_superset`: the union axiom in a transitive `N ⊨ ZF`.
* `ltRel_mem_modelNOf`: `ltRel ∈ N`.
* `hasSupp_omega`, `hasSupp_ltRel`: `ω` and `ltRel` have empty support.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen OnbCohen.Hilbert

/-! ### Formulas -/

/-- `p` is a pair `(g, h)` of two members of a common `C ∈ F` with `LtCw w g h`. -/
def InLt (F w p : ZFSet.{0}) : Prop :=
  ∃ g h, p = ZFSet.pair g h ∧ (∃ C ∈ F, g ∈ C ∧ h ∈ C) ∧ LtCw w g h

/-- The explicit formula of `InLt`, in the variables `(p, F, w)` (backwards: `p` is variable
`0`). Under the two binders the context is `(h, g, p, F, w)`. -/
def inLtBF : Lset.BoundedFormula Empty 3 :=
  ∃' ∃' (isPairA 2 1 0 ⊓ (exMemBF 3 (memA 2 0 ⊓ memA 1 0) ⊓
    reindex ltCF (Fin.rev ∘ ![4, 1, 0] ∘ Fin.rev)))

/-- The explicit formula of "`z = {p : InLt F w p}`", in the variables `(z, F, w)`. -/
def isLtRelBF : Lset.BoundedFormula Empty 3 :=
  ∀' ((memA 0 1).iff (reindex inLtBF (Fin.rev ∘ ![0, 2, 3] ∘ Fin.rev)))

private theorem union_mem_ZF : union Lset ∈ ZF Lset :=
  Or.inl (Or.inl (Or.inl (by simp)))

section Formula

variable {N : ZFSet.{0}} (hN : N.IsTransitive)
include hN

theorem defBy_inLtBF : DefBy N inLtBF fun v ↦ InLt (v 1) (v 2) (v 0) := by
  have hC := defBy_exMem hN (3 : Fin 5) ((DefBy.mem 2 0).and (DefBy.mem 1 0))
  have h5 := (DefBy.isPair hN (2 : Fin 5) 1 0).and
    (hC.and ((defBy_ltCF hN).subst ![4, 1, 0]))
  refine h5.ex.ex.of_iff fun v hv ↦ ?_
  constructor
  · rintro ⟨g, -, h, -, hp, ⟨C, hCF, hgC, hhC⟩, hlt⟩
    exact ⟨g, h, hp, ⟨C, hCF, hgC, hhC⟩, hlt⟩
  · rintro ⟨g, h, hp, ⟨C, hCF, hgC, hhC⟩, hlt⟩
    have hgh := mem_of_pair_mem_N hN (hp ▸ hv 0)
    exact ⟨g, hgh.1, h, hgh.2, hp, ⟨C, hCF, hgC, hhC⟩, hlt⟩

theorem defBy_isLtRelBF :
    DefBy N isLtRelBF fun v ↦ ∀ p ∈ N, (p ∈ v 0 ↔ InLt (v 1) (v 2) p) :=
  ((DefBy.mem (k := 4) 0 1).iff ((defBy_inLtBF hN).subst ![0, 2, 3])).all

/-- **Union in any transitive `N ⊨ ZF Lset`**: some `U ∈ N` contains every member of every
member of `F`. -/
theorem exists_sUnion_superset (hZF : letI := setStr N; {x // x ∈ N} ⊨ ZF Lset)
    {F : ZFSet.{0}} (hF : F ∈ N) : ∃ U ∈ N, ∀ C ∈ F, ∀ g ∈ C, g ∈ U := by
  let := setStr N
  have : SetStructure Lset {z // z ∈ N} (memN N) := Lset.setStructureOf _
  have : Nonempty {z // z ∈ N} := ⟨⟨F, hF⟩⟩
  have := hZF
  have hunion := (realize_union (L := Lset) (r := memN N)).1
    (Theory.realize_sentence_of_mem (ZF Lset) union_mem_ZF)
  obtain ⟨U, hU⟩ := hunion ⟨F, hF⟩
  exact ⟨U.1, U.2, fun C hC g hg ↦ hU ⟨C, hN.mem_trans hC hF⟩
    ⟨g, hN.mem_trans hg (hN.mem_trans hC hF)⟩ ⟨hg, hC⟩⟩

end Formula

/-! ### The relation in the model -/

section Model

variable (S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}) [Countable S]
  (G : Set (Hull.Model S))

/-- **The orders `<_α` of all `C_α`, as one relation**: the pairs `(g, h)` of two members of a
common `C_α` with `LtC g h`. -/
noncomputable def ltRel : ZFSet.{0} :=
  ((⋃₀ famVal S G : ZFSet.{0}).prod (⋃₀ famVal S G)).sep (InLt (famVal S G) ZFSet.omega)

variable {S G}

theorem mem_ltRel_iff_inLt {p : ZFSet.{0}} :
    p ∈ ltRel S G ↔ InLt (famVal S G) ZFSet.omega p := by
  rw [ltRel, ZFSet.mem_sep]
  refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨g, k, rfl, ⟨C, hC, hg, hk⟩, -⟩ := h
  exact ZFSet.mem_prod.2 ⟨g, ZFSet.mem_sUnion.2 ⟨C, hC, hg⟩, k, ZFSet.mem_sUnion.2 ⟨C, hC, hk⟩,
    rfl⟩

/-- **The pairs of `ltRel`**: `(g, h) ∈ ltRel` iff `g, h` lie in the same `C_α` (`α` a stage in
`S`) and `LtC g h`. -/
theorem mem_ltRel {g h : ZFSet.{0}} :
    ZFSet.pair g h ∈ ltRel S G ↔
      ∃ α, StIn S α ∧ g ∈ CVal S G α ∧ h ∈ CVal S G α ∧ LtC g h := by
  rw [mem_ltRel_iff_inLt]
  constructor
  · rintro ⟨g', h', e, ⟨C, hC, hg, hh⟩, hlt⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e
    obtain ⟨α, hα, rfl⟩ := mem_famVal.1 hC
    exact ⟨α, hα, hg, hh, hlt⟩
  · rintro ⟨α, hα, hg, hh, hlt⟩
    exact ⟨g, h, rfl, ⟨_, mem_famVal.2 ⟨α, hα, rfl⟩, hg, hh⟩, hlt⟩

/-- Every element of `ltRel` is a pair as in `mem_ltRel`. -/
theorem exists_of_mem_ltRel {p : ZFSet.{0}} (hp : p ∈ ltRel S G) :
    ∃ g h, p = ZFSet.pair g h ∧
      ∃ α, StIn S α ∧ g ∈ CVal S G α ∧ h ∈ CVal S G α ∧ LtC g h := by
  obtain ⟨g, h, rfl, -⟩ := mem_ltRel_iff_inLt.1 hp
  exact ⟨g, h, rfl, mem_ltRel.1 hp⟩

/-- **`ltRel ∈ N`** (Union, Product and Separation in `N ⊨ ZF`). -/
theorem ltRel_mem_modelNOf (hS : HSHull S) (hG : IsGenericM S G) :
    ltRel S G ∈ modelNOf S G := by
  have hN : (modelNOf S G).IsTransitive := isTransitive_modelNOf
  have hω := omega_mem_modelNOf hG hS.omega_mem
  have hF := famVal_mem_modelNOf hS hG
  obtain ⟨U, hUN, hU⟩ := exists_sUnion_superset hN (NOf_ZF hG hS.omega_mem) hF
  have hA := prod_mem_of_ZF hN hω (NOf_ZF hG hS.omega_mem) hUN hUN
  have h := sep_mem_of_defBy hN (NOf_ZF hG hS.omega_mem) (defBy_inLtBF hN)
    ![famVal S G, ZFSet.omega] (fun i ↦ by fin_cases i <;> assumption) hA
  have he : ltRel S G = (U.prod U).sep (InLt (famVal S G) ZFSet.omega) := by
    ext p
    rw [mem_ltRel_iff_inLt, ZFSet.mem_sep]
    refine ⟨fun hp ↦ ⟨?_, hp⟩, And.right⟩
    obtain ⟨g, k, rfl, ⟨C, hC, hg, hk⟩, -⟩ := hp
    exact ZFSet.mem_prod.2 ⟨g, hU C hC g hg, k, hU C hC k hk, rfl⟩
  rw [he]
  exact h

/-- `ω` has empty support (its check name is fixed by every permutation). -/
theorem hasSupp_omega (hS : HSHull S) (hG : IsGenericM S G) : HasSupp S G ∅ ZFSet.omega :=
  ⟨⟨hsData.chk ZFSet.omega, chk_mem_hull S hS.omega_mem⟩, hsData.isName_check _,
    hsData.hs_check _, by
      rw [val_coll_chkOf hG ⟨_, hS.omega_mem⟩, Hull.collapseEquiv_apply_val,
        Hull.collapse_omega],
    fun π _ ↦ (hsData.mem_sym π _).2 (hsData.actName_check π _)⟩

/-- **L12: the family of orders has empty support.** `ltRel` is the unique set of `N` defined
by `isLtRelBF` from `famVal` and `ω`, so L8 applies. -/
theorem hasSupp_ltRel (hS : HSHull S) (hG : IsGenericM S G) : HasSupp S G ∅ (ltRel S G) := by
  have hN : (modelNOf S G).IsTransitive := isTransitive_modelNOf
  have hR := ltRel_mem_modelNOf hS hG
  let w : Fin 2 → NOf S G := ![⟨ZFSet.omega, omega_mem_modelNOf hG hS.omega_mem⟩,
    ⟨famVal S G, famVal_mem_modelNOf hS hG⟩]
  refine HasSupp.of_definable hG isLtRelBF w (fun i ↦ ?_) ⟨ltRel S G, hR⟩ fun z ↦ ?_
  · fin_cases i
    · exact hasSupp_omega hS hG
    · exact hasSupp_famVal hS hG
  · have h := defBy_isLtRelBF hN (Fin.snoc (α := fun _ ↦ NOf S G) w z)
    rw [DefBy.rev_snoc] at h
    refine h.trans ?_
    change (∀ p ∈ modelNOf S G, (p ∈ z.1 ↔ InLt (famVal S G) ZFSet.omega p)) ↔
      z = ⟨ltRel S G, hR⟩
    constructor
    · intro H
      apply Subtype.ext
      ext p
      exact ⟨fun hp ↦ mem_ltRel_iff_inLt.2 ((H p (hN.mem_trans hp z.2)).1 hp),
        fun hp ↦ (H p (hN.mem_trans hp hR)).2 (mem_ltRel_iff_inLt.1 hp)⟩
    · rintro rfl p -
      exact mem_ltRel_iff_inLt

end Model

end OnbCohen.HS
