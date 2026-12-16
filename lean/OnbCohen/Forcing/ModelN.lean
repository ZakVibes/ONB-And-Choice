import OnbCohen.Forcing.Generic

/-!
# The symmetric extension `N` of the collapsed model

Push 14b, part 2 (design §2 item 6, §10). With `S`, `M = Hull.collapseSet S` and the generic
filter `G = genericG S` (as the set `Gz S`) of `OnbCohen.Forcing.Generic`,

  `N := {σ^G : σ ∈ M, IsNameM σ ∧ HSM σ}`   (`modelN S`).

**Only the transported symbols `IsNameM`, `HSM` select the names of `M`** (design §10 item 3): a
collapsed element `coll τ` counts iff `τ` is an HS name in V (`IsNameM_collapse`,
`HSM_collapse`); `D.IsName`/`D.HS` are never evaluated at a collapsed set.

## Main results

* `mem_coll_of_isNameM`: the elements of a collapsed name `coll τ` are the pairs
  `(coll a, coll p)` of collapsed elements, `(a, p) ∈ τ` (the components are in `S` by
  `Hull.mem_of_pair_mem`, and the collapse commutes with pairs); `IsNameM_of_pair_mem`,
  `HSM_of_pair_mem`: heredity.
* `isTransitive_modelN`: `N` is transitive.
* `coll_chk`: `coll (x̌) = check (coll 1) (coll x)` for `x ∈ S` (∈-induction in `S`; the elements of
  `x̌` lying in `S` come from elements of `x` lying in `S`, `mem_of_chk_mem_hull`), hence
  `val_coll_chk`: `(coll x̌)^G = coll x`, and `collapseSet_subset_modelN`: `M ⊆ N`.
* `Hull.collapse_natZ`, `Hull.collapse_omega`: the collapse fixes every natural number and, if
  `ω ∈ S`, also `ω`. Hence `omega_subset_modelN` and `omega_mem_modelN`.
* `generic_summary`: everything for the hull of a countable seed containing `ω`.
-/

open FirstOrder FirstOrder.Language

namespace OnbCohen.Forcing

/-! ### Natural numbers and the collapse -/

/-- The von Neumann natural number `n` as a `ZFSet`. -/
def natZ : ℕ → ZFSet.{0}
  | 0 => ∅
  | n + 1 => insert (natZ n) (natZ n)

theorem natZ_eq_mk (n : ℕ) : natZ n = ZFSet.mk (PSet.ofNat n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [natZ, ih]; rfl

/-- The elements of `ω` are the natural numbers. -/
theorem mem_omega_iff {x : ZFSet.{0}} : x ∈ ZFSet.omega ↔ ∃ n, x = natZ n := by
  refine Quotient.inductionOn x fun x ↦ ?_
  simp only [natZ_eq_mk]
  change ZFSet.mk x ∈ ZFSet.mk PSet.omega ↔ ∃ n, ZFSet.mk x = ZFSet.mk (PSet.ofNat n)
  rw [ZFSet.mk_mem_iff, PSet.mem_def]
  constructor
  · rintro ⟨⟨n⟩, h⟩
    exact ⟨n, ZFSet.sound h⟩
  · rintro ⟨n, h⟩
    exact ⟨⟨n⟩, ZFSet.exact h⟩

namespace Hull

variable {L' : FirstOrder.Language.{0, 0}} [L'.Structure ZFSet.{0}]
  (S : (Lset.sum L').ElementarySubstructure ZFSet.{0}) [Small.{0} S]

/-- The collapse commutes with the successor `x ↦ x ∪ {x}`. -/
theorem collapse_succ (x : S) (h : insert x.1 x.1 ∈ S) :
    collapse S ⟨insert x.1 x.1, h⟩ = insert (collapse S x) (collapse S x) := by
  ext w
  rw [mem_collapse_iff, ZFSet.mem_insert_iff, mem_collapse_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases ZFSet.mem_insert_iff.1 hy with h | h
    · exact Or.inl (congrArg _ (Subtype.ext h))
    · exact Or.inr ⟨y, h, rfl⟩
  · rintro (rfl | ⟨y, hy, rfl⟩)
    · exact ⟨x, ZFSet.mem_insert _ _, rfl⟩
    · exact ⟨y, ZFSet.mem_insert_of_mem _ hy, rfl⟩

omit [Small.{0} S] in
/-- Every natural number is in `S`. -/
theorem natZ_mem (n : ℕ) : natZ n ∈ S := by
  induction n with
  | zero => exact empty_mem S
  | succ n ih => exact succ_mem S ih

/-- The collapse fixes every natural number. -/
theorem collapse_natZ (n : ℕ) : collapse S ⟨natZ n, natZ_mem S n⟩ = natZ n := by
  induction n with
  | zero => exact collapse_empty S
  | succ n ih =>
    have h := collapse_succ S ⟨natZ n, natZ_mem S n⟩ (natZ_mem S (n + 1))
    rw [ih] at h
    exact h

/-- If `ω ∈ S`, the collapse fixes `ω`. -/
theorem collapse_omega (hω : ZFSet.omega ∈ S) : collapse S ⟨ZFSet.omega, hω⟩ = ZFSet.omega := by
  ext z
  rw [mem_collapse_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨n, hn⟩ := mem_omega_iff.1 hy
    have : y = ⟨natZ n, natZ_mem S n⟩ := Subtype.ext hn
    rw [this, collapse_natZ]
    exact hn ▸ hy
  · intro hz
    obtain ⟨n, rfl⟩ := mem_omega_iff.1 hz
    exact ⟨⟨natZ n, natZ_mem S n⟩, hz, collapse_natZ S n⟩

end Hull

namespace SymForcingData

variable {𝒢 : Type} [Group 𝒢] {D : SymForcingData 𝒢}
  (S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0}) [Countable S]

/-! ### The model `N` -/

/-- **The symmetric extension** `N = {σ^G : σ ∈ M, IsNameM σ ∧ HSM σ}` (transported symbols). -/
noncomputable def modelN : ZFSet.{0} :=
  ZFSet.range fun σ : {σ : Hull.Model S // IsNameM S σ ∧ HSM S σ} ↦ val (Gz S) σ.1.1

theorem mem_modelN {y : ZFSet.{0}} :
    y ∈ modelN S ↔ ∃ σ : Hull.Model S, IsNameM S σ ∧ HSM S σ ∧ val (Gz S) σ.1 = y := by
  rw [modelN, ZFSet.mem_range]
  exact ⟨fun ⟨σ, h⟩ ↦ ⟨σ.1, σ.2.1, σ.2.2, h⟩, fun ⟨σ, h1, h2, h⟩ ↦ ⟨⟨σ, h1, h2⟩, h⟩⟩

/-! ### Collapsed names -/

/-- **Elements of collapsed names.** If `coll τ` is a name of `M`, each of its elements is a pair
`(coll a, coll p)` with `a, p ∈ S`, `(a, p) ∈ τ`, `a` a name and `p ∈ P` (in V). -/
theorem mem_coll_of_isNameM {τ : S} (hτ : IsNameM S (coll S τ)) {z : ZFSet.{0}}
    (hz : z ∈ (coll S τ).1) :
    ∃ a p : S, ZFSet.pair a.1 p.1 ∈ τ.1 ∧ D.IsName a.1 ∧ p.1 ∈ D.P ∧
      z = ZFSet.pair (coll S a).1 (coll S p).1 := by
  rw [IsNameM_collapse] at hτ
  obtain ⟨y, hyτ, rfl⟩ := (Hull.mem_collapse_iff S τ z).1 hz
  obtain ⟨a, p, hy, hp, ha⟩ := (D.isName_iff τ.1).1 hτ y.1 hyτ
  have hap := Hull.mem_of_pair_mem S (hy ▸ y.2)
  refine ⟨⟨a, hap.1⟩, ⟨p, hap.2⟩, hy ▸ hyτ, ha, hp, ?_⟩
  have : y = ⟨ZFSet.pair a p, Hull.pair_mem S hap.1 hap.2⟩ := Subtype.ext hy
  rw [this]
  exact Hull.collapse_pair S ⟨a, hap.1⟩ ⟨p, hap.2⟩

/-- Heredity of `IsNameM` along the pairs of a name. -/
theorem IsNameM_of_pair_mem {τ a p : S} (hτ : IsNameM S (coll S τ))
    (h : ZFSet.pair a.1 p.1 ∈ τ.1) : IsNameM S (coll S a) := by
  rw [IsNameM_collapse] at hτ ⊢
  exact ((D.isName_iff' τ.1).1 hτ).2 a.1 p.1 h |>.2

/-- Heredity of `HSM` along the pairs of a name. -/
theorem HSM_of_pair_mem {τ a p : S} (hτ : HSM S (coll S τ)) (h : ZFSet.pair a.1 p.1 ∈ τ.1) :
    HSM S (coll S a) := by
  rw [HSM_collapse] at hτ ⊢
  exact ((D.hs_iff τ.1).1 hτ).2 a.1 p.1 h

/-- **`N` is transitive.** -/
theorem isTransitive_modelN : (modelN S).IsTransitive := by
  intro y hy z hz
  obtain ⟨σ, hσn, hσh, rfl⟩ := (mem_modelN S).1 hy
  obtain ⟨τ, rfl⟩ := exists_coll S σ
  obtain ⟨σ', q, hpair, -, rfl⟩ := (mem_val_iff _ _ _).1 hz
  obtain ⟨a, p, hap, ha, -, he⟩ := mem_coll_of_isNameM S hσn hpair
  obtain ⟨rfl, -⟩ := ZFSet.pair_inj.1 he
  exact (mem_modelN S).2 ⟨coll S a, (IsNameM_collapse S a).2 ha, HSM_of_pair_mem S hσh hap, rfl⟩

/-! ### Check names -/

/-- **The collapse of a check name** is the check name (over `coll 1`) of the collapse. -/
theorem coll_chk (x : S) :
    (coll S ⟨D.chk x.1, chk_mem_hull S x.2⟩).1 = check (oneC S).1 (coll S x).1 := by
  induction x using (Hull.mem_wf_on S).induction with
  | h x ih =>
  ext z
  rw [mem_check]
  constructor
  · intro hz
    obtain ⟨y, hy, rfl⟩ := (Hull.mem_collapse_iff S _ z).1 hz
    obtain ⟨w, hw, hyw⟩ := (mem_check _ _ _).1 hy
    have hcw := Hull.mem_of_pair_mem S (hyw ▸ y.2)
    have hwS : w ∈ S := mem_of_chk_mem_hull S hcw.1
    refine ⟨(coll S ⟨w, hwS⟩).1, (Hull.collapse_mem_collapse_iff S ⟨w, hwS⟩ x).2 hw, ?_⟩
    have : y = ⟨ZFSet.pair (D.chk w) D.one, Hull.pair_mem S hcw.1 hcw.2⟩ := Subtype.ext hyw
    rw [this, Hull.collapse_pair S ⟨D.chk w, hcw.1⟩ ⟨D.one, hcw.2⟩, ← ih ⟨w, hwS⟩ hw]
    rfl
  · rintro ⟨y', hy', rfl⟩
    obtain ⟨w, hw, rfl⟩ := (Hull.mem_collapse_iff S x y').1 hy'
    refine (Hull.mem_collapse_iff S _ _).2 ⟨⟨ZFSet.pair (D.chk w.1) D.one,
      Hull.pair_mem S (chk_mem_hull S w.2) (one_mem_hull S)⟩, (mem_check _ _ _).2 ⟨w.1, hw, rfl⟩,
      ?_⟩
    rw [Hull.collapse_pair S ⟨D.chk w.1, chk_mem_hull S w.2⟩ ⟨D.one, one_mem_hull S⟩]
    exact congrArg₂ ZFSet.pair (ih w hw) rfl

/-- The value of a collapsed check name: `(coll x̌)^G = coll x`. -/
theorem val_coll_chk (x : S) :
    val (Gz S) (coll S ⟨D.chk x.1, chk_mem_hull S x.2⟩).1 = (coll S x).1 := by
  rw [coll_chk]
  exact val_check _ _ (oneC_mem_Gz S) _

/-- Every collapsed element of `S` is in `N` (as the value of its check name). -/
theorem coll_mem_modelN (x : S) : (coll S x).1 ∈ modelN S :=
  (mem_modelN S).2 ⟨_, (IsNameM_collapse S _).2 (D.isName_check x.1),
    (HSM_collapse S _).2 (D.hs_check x.1), val_coll_chk S x⟩

/-- **`M ⊆ N`.** -/
theorem collapseSet_subset_modelN : Hull.collapseSet S ⊆ modelN S := by
  intro w hw
  obtain ⟨x, rfl⟩ := (Hull.mem_collapseSet S).1 hw
  exact coll_mem_modelN S x

/-! ### `ω` in `N` -/

/-- **`ω ⊆ N`.** -/
theorem omega_subset_modelN : ZFSet.omega ⊆ modelN S := by
  intro z hz
  obtain ⟨n, rfl⟩ := mem_omega_iff.1 hz
  have h := coll_mem_modelN S ⟨natZ n, Hull.natZ_mem S n⟩
  rwa [Hull.collapseEquiv_apply_val, Hull.collapse_natZ] at h

/-- **`ω ∈ N`** if `ω ∈ S`. -/
theorem omega_mem_modelN (hω : ZFSet.omega ∈ S) : ZFSet.omega ∈ modelN S := by
  have h := coll_mem_modelN S ⟨ZFSet.omega, hω⟩
  rwa [Hull.collapseEquiv_apply_val, Hull.collapse_omega] at h

/-- The check name of `ω` in `M` has value `ω`. -/
theorem val_coll_chk_omega (hω : ZFSet.omega ∈ S) :
    val (Gz S) (coll S ⟨D.chk ZFSet.omega, chk_mem_hull S hω⟩).1 = ZFSet.omega := by
  exact (val_coll_chk S ⟨ZFSet.omega, hω⟩).trans (Hull.collapse_omega S hω)

/-! ### Summary -/

/-- **Push 14b summary.** For a countable seed `s` containing `ω`, with `S = D.hull s hs`: the
collapsed model `M` is a countable transitive set, `G = genericG S` is generic over `M` (with the
dense-below form), and `N = modelN S` is transitive, contains `M`, contains `ω` and every
natural number. -/
theorem generic_summary (s : Set ZFSet.{0}) (hs : s.Countable) (hω : ZFSet.omega ∈ s) :
    (Hull.collapseSet (D.hull s hs)).IsTransitive ∧ Countable (Hull.Model (D.hull s hs)) ∧
      IsGenericM (D.hull s hs) (genericG (D.hull s hs)) ∧
      (modelN (D.hull s hs)).IsTransitive ∧ Hull.collapseSet (D.hull s hs) ⊆ modelN (D.hull s hs) ∧
      ZFSet.omega ∈ modelN (D.hull s hs) ∧ ZFSet.omega ⊆ modelN (D.hull s hs) :=
  ⟨Hull.isTransitive_collapseSet _, inferInstance, isGenericM_genericG _,
    isTransitive_modelN _, collapseSet_subset_modelN _,
    omega_mem_modelN _ (D.subset_hull s hs hω), omega_subset_modelN _⟩

end SymForcingData

end OnbCohen.Forcing
