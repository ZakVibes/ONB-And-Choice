import OnbCohen.Forcing.TruthLemma
import OnbCohen.Forcing.NameOps

/-!
# `N` satisfies Extensionality, Foundation, Infinity, Pairing and Union

Push 16 of the Stage 3 design (`stage3-design.md`, §11, audit O9). Fix symmetric forcing data `D`,
a countable elementary `Lset.sum (Lfrc D)`-substructure `S` of V = `ZFSet.{0}` and any
`G ⊆ M` with `IsGenericM S G`. The symmetric extension `N = modelNOf S G` (as the type
`NOf S G`, real membership) satisfies the **deep** (coded) sentences `extensionality`,
`foundation`, `infinity` (if `ω ∈ S`), `pairing` and `union` of `ZF.lean`.

## Strategy (design §11, O9)

Each axiom is turned into plain Lean by its shallow twin `realize_*` of `ZF.lean`, with the
`SetStructure` witness `Lset.setStructureOf _` (`setStructure_NOf`).
* **Extensionality** from transitivity of `N` (`isTransitive_modelNOf`): elements of elements
  of `N` are in `N`. **Foundation** from the well-foundedness of `∈` on `ZFSet`.
* **Infinity**: `ω = (coll ω̌)^G ∈ N` (`val_coll_chkOf`, `Hull.collapse_omega`), and the natural
  numbers in `ω` are in `N` by transitivity.
* **Pairing, Union**: hull names built in `NameOps.lean`. For `x = (coll σ)^G`, `y = (coll τ)^G`
  the name `oneName {σ, τ} = {(σ, 1), (τ, 1)}`; for `x = (coll τ)^G` the name
  `oneName (dom2 τ)`, all second-level names of `τ` with label `1` (its value is a superset of
  `⋃ x`, enough for the weak coded axiom). Both lie in `S` by Tarski–Vaught and are HS names in V
  (`hs_oneName`). Elements of values are read off at hull level with `mem_val_coll`; `D.IsName`
  and `D.HS` are only evaluated at hull elements (O8).

## Main results

`NOf_extensionality`, `NOf_foundation`, `NOf_infinity`, `NOf_pairing`, `NOf_union`, collected in
`NOf_zf1` (any generic `G`) and `zf1_summary` (hull of a countable seed containing `ω`,
`G = genericG`).
-/

open FirstOrder FirstOrder.Language

namespace OnbCohen.Forcing

namespace SymForcingData

open Named

variable {𝒢 : Type} [Group 𝒢] {D : SymForcingData 𝒢}
  {S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-! ### Basic facts about `N` -/

/-- **`N` is transitive** (for any `G`). -/
theorem isTransitive_modelNOf : (modelNOf S G).IsTransitive := by
  intro y hy z hz
  obtain ⟨τ, h1, h2, rfl⟩ := mem_modelNOf.1 hy
  obtain ⟨π, s, hπs, -, rfl⟩ := (mem_val_coll S h1 z).1 hz
  exact val_coll_mem_modelNOf (((D.isName_iff' τ.1).1 h1).2 _ _ hπs).2
    (((D.hs_iff τ.1).1 h2).2 _ _ hπs)

/-- `N` is nonempty (it contains `(coll ∅̌)^G`). -/
instance nonempty_NOf : Nonempty (NOf S G) :=
  ⟨⟨_, val_coll_mem_modelNOf (S := S) (G := G)
    (τ := ⟨D.chk ∅, chk_mem_hull S (Hull.empty_mem S)⟩) (D.isName_check ∅) (D.hs_check ∅)⟩⟩

/-- The `Lset`-structure of `N` interprets `∈` as real membership. -/
instance setStructure_NOf : SetStructure Lset (NOf S G) (fun a b ↦ a.1 ∈ b.1) :=
  Lset.setStructureOf _

/-- The value of a collapsed check name at `G`: `(coll x̌)^G = coll x`. -/
theorem val_coll_chkOf (hG : IsGenericM S G) (x : S) :
    val (GzOf S G) (coll S ⟨D.chk x.1, chk_mem_hull S x.2⟩).1 = (coll S x).1 := by
  rw [coll_chk]
  exact val_check _ _ ((coll_mem_GzOf S).2 (Gp_one hG)) _

/-- **`ω ∈ N`** if `ω ∈ S`. -/
theorem omega_mem_modelNOf (hG : IsGenericM S G) (hω : ZFSet.omega ∈ S) :
    ZFSet.omega ∈ modelNOf S G := by
  have h := val_coll_mem_modelNOf (G := G) (τ := ⟨D.chk ZFSet.omega, chk_mem_hull S hω⟩)
    (D.isName_check _) (D.hs_check _)
  rwa [val_coll_chkOf hG ⟨_, hω⟩, Hull.collapseEquiv_apply_val, Hull.collapse_omega] at h

/-- Every `a ∈ A` (`A ∈ S` a set of names) is in the value of `oneName A`: at hull level,
`(coll a)^G ∈ (coll (oneName A))^G`. -/
theorem val_mem_val_oneName (hG : IsGenericM S G) {A : ZFSet.{0}} (hA : A ∈ S)
    (hAn : ∀ a ∈ A, D.IsName a) {a : S} (ha : a.1 ∈ A) :
    val (GzOf S G) (coll S a).1 ∈
      val (GzOf S G) (coll S ⟨D.oneName A, oneName_mem_hull S hA⟩).1 :=
  val_mem_val_coll S (isName_oneName hAn) (s := ⟨D.one, one_mem_hull S⟩) (pair_mem_oneName ha)
    (Gp_one hG)

/-! ### The axioms -/

/-- **`N ⊨ Extensionality`.** -/
theorem NOf_extensionality : NOf S G ⊨ extensionality Lset := by
  rw [realize_extensionality]
  intro x y h
  refine Subtype.ext (ZFSet.ext fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩)
  · exact (h ⟨w, isTransitive_modelNOf.mem_trans hw x.2⟩).1 hw
  · exact (h ⟨w, isTransitive_modelNOf.mem_trans hw y.2⟩).2 hw

/-- **`N ⊨ Foundation`.** -/
theorem NOf_foundation : NOf S G ⊨ foundation Lset := by
  rw [realize_foundation]
  rintro x ⟨y, hy⟩
  obtain ⟨m, hm, hmin⟩ := (InvImage.wf (fun a : NOf S G ↦ a.1) ZFSet.mem_wf).has_min
    {a | a.1 ∈ x.1} ⟨y, hy⟩
  exact ⟨m, hm, fun ⟨z, hz, hzx⟩ ↦ hmin z hzx hz⟩

/-- **`N ⊨ Infinity`** if `ω ∈ S`. -/
theorem NOf_infinity (hG : IsGenericM S G) (hω : ZFSet.omega ∈ S) :
    NOf S G ⊨ infinity Lset := by
  rw [realize_infinity]
  have hN := omega_mem_modelNOf hG hω
  have hsub : ∀ n, natZ n ∈ modelNOf S G := fun n ↦
    isTransitive_modelNOf.mem_trans (mem_omega_iff.2 ⟨n, rfl⟩) hN
  refine ⟨⟨_, hN⟩, ⟨⟨natZ 0, hsub 0⟩, mem_omega_iff.2 ⟨0, rfl⟩,
    fun z hz ↦ ZFSet.notMem_empty _ hz⟩, ?_⟩
  rintro ⟨y, hyN⟩ hy
  obtain ⟨n, rfl⟩ := mem_omega_iff.1 hy
  refine ⟨⟨natZ (n + 1), hsub (n + 1)⟩, mem_omega_iff.2 ⟨n + 1, rfl⟩, fun z ↦ ?_⟩
  change z.1 ∈ insert (natZ n) (natZ n) ↔ z.1 ∈ natZ n ∨ z = ⟨natZ n, hyN⟩
  rw [ZFSet.mem_insert_iff, Subtype.ext_iff, or_comm]

/-- **`N ⊨ Pairing`**: for `x = (coll σ)^G`, `y = (coll τ)^G` the name `{(σ, 1), (τ, 1)}`. -/
theorem NOf_pairing (hG : IsGenericM S G) : NOf S G ⊨ pairing Lset := by
  rw [realize_pairing]
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨σ, hσ1, hσ2, rfl⟩ := mem_modelNOf.1 hx
  obtain ⟨τ, hτ1, hτ2, rfl⟩ := mem_modelNOf.1 hy
  have hA : ({σ.1, τ.1} : ZFSet.{0}) ∈ S := Hull.pairSet_mem S σ.2 τ.2
  have hAn : ∀ a ∈ ({σ.1, τ.1} : ZFSet.{0}), D.IsName a := fun a ha ↦ by
    rcases ZFSet.mem_pair.1 ha with rfl | rfl
    exacts [hσ1, hτ1]
  refine ⟨⟨_, val_coll_mem_modelNOf (τ := ⟨_, oneName_mem_hull S hA⟩)
    (isName_oneName_pair hσ1 hτ1) (hs_oneName_pair hσ2 hτ2)⟩, ?_, ?_⟩
  · exact val_mem_val_oneName hG hA hAn (ZFSet.mem_pair.2 (Or.inl rfl))
  · exact val_mem_val_oneName hG hA hAn (ZFSet.mem_pair.2 (Or.inr rfl))

/-- **`N ⊨ Union`**: for `x = (coll τ)^G` the name `oneName (dom2 τ)` has a value containing
every element of every element of `x`. -/
theorem NOf_union (hG : IsGenericM S G) : NOf S G ⊨ union Lset := by
  rw [realize_union]
  rintro ⟨x, hx⟩
  obtain ⟨τ, h1, h2, rfl⟩ := mem_modelNOf.1 hx
  have hA : dom2 τ.1 ∈ S := dom2_mem_hull S τ.2
  have hAn : ∀ a ∈ dom2 τ.1, D.IsName a := fun a ha ↦ isName_of_mem_dom2 h1 ha
  have hυ : D.HS (D.oneName (dom2 τ.1)) :=
    hs_oneName (fun a ha ↦ hs_of_mem_dom2 h2 ha) (D.sym τ.1) ((D.hs_iff _).1 h2).1
      fun π hπ a ha ↦ actName_mem_dom2 hπ ha
  refine ⟨⟨_, val_coll_mem_modelNOf (τ := ⟨_, oneName_mem_hull S hA⟩)
    (isName_oneName hAn) hυ⟩, ?_⟩
  rintro ⟨w, hwN⟩ ⟨z, hzN⟩ ⟨hzw, hwx⟩
  obtain ⟨ρ, s, hρs, -, rfl⟩ := (mem_val_coll S h1 w).1 hwx
  have hρ : D.IsName ρ.1 := (((D.isName_iff' τ.1).1 h1).2 _ _ hρs).2
  obtain ⟨π, t, hπt, -, rfl⟩ := (mem_val_coll S hρ z).1 hzw
  exact val_mem_val_oneName hG hA hAn (mem_dom2.2 ⟨ρ.1, s.1, t.1, hρs, hπt⟩)

/-- **Push 16, any generic `G`.** `N` is transitive and satisfies Extensionality, Foundation,
Infinity (if `ω ∈ S`), Pairing and Union. -/
theorem NOf_zf1 (hG : IsGenericM S G) (hω : ZFSet.omega ∈ S) :
    (modelNOf S G).IsTransitive ∧ NOf S G ⊨ extensionality Lset ∧
      NOf S G ⊨ foundation Lset ∧ NOf S G ⊨ infinity Lset ∧ NOf S G ⊨ pairing Lset ∧
      NOf S G ⊨ union Lset :=
  ⟨isTransitive_modelNOf, NOf_extensionality, NOf_foundation, NOf_infinity hG hω,
    NOf_pairing hG, NOf_union hG⟩

variable (D) in
/-- **Push 16 summary.** For a countable seed `s` containing `ω`, with `S = D.hull s hs` and
`G = genericG S`: `N` is transitive and satisfies Extensionality, Foundation, Infinity, Pairing
and Union. -/
theorem zf1_summary (s : Set ZFSet.{0}) (hs : s.Countable) (hω : ZFSet.omega ∈ s) :
    (modelNOf (D.hull s hs) (genericG _)).IsTransitive ∧
      NOf (D.hull s hs) (genericG _) ⊨ extensionality Lset ∧
      NOf (D.hull s hs) (genericG _) ⊨ foundation Lset ∧
      NOf (D.hull s hs) (genericG _) ⊨ infinity Lset ∧
      NOf (D.hull s hs) (genericG _) ⊨ pairing Lset ∧
      NOf (D.hull s hs) (genericG _) ⊨ union Lset :=
  NOf_zf1 (isGenericM_genericG _) (D.subset_hull s hs hω)

end SymForcingData

end OnbCohen.Forcing
