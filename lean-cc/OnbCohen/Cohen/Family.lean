import OnbCohen.Cohen.DedekindFinite
import OnbCohen.Cohen.CC

/-!
# The family `n ↦ Inj(n, A)` in `N` (Push 20b, part 2)

Design `stage3-design.md` §12 item 2: CC fails in `N` on the family
`F = {(n, Inj(n, A)) : n ∈ ω}`, where `Inj(n, A)` is the set of injections `n → A`.

## Names (for `cohenData`)
* `pairName D σ τ = oneName {oneName {σ, σ}, oneName {σ, τ}}`: `(pairName σ τ)^G = (σ^G, τ^G)`
  (`val_pairName`, any symmetric forcing data, `1 ∈ G`);
* `entryName i k = pairName ǐ ȧ_k`, value `(i, a_k)`;
* `injName n j = oneName {entryName i (j i) : i < n}` for `j : Fin n → ℕ`, value the finite
  function `{(i, a_{j i}) : i < n}`; `fix (range j) ≤ sym`;
* `injSetName n = oneName {injName n j : j injective}`, fixed by every permutation;
* `famName = oneName {pairName ň (injSetName n) : n ∈ ℕ}`, fixed by every permutation.

## Hull
`CohenHull2 S`: `CohenHull S` and the (countably many) names `injName n j`, `injSetName n`,
`famName` lie in `S`; `cohenHull2` is the hull of the bigger seed `cohenSeed2`. The collapse
fixes all these names (`fx_famName`, …: `Hull.collapse_eq_self` from the elements up).

## Values
`mem_val_famName`: `F := famName^G = {(n, Inj_n) : n ∈ ℕ}` with
`mem_val_injSetName`: `Inj_n = {injV n j : j : Fin n → ℕ injective}`,
`injV n j = {(i, a_{j i}) : i < n}`; `val_famName_mem_modelNOf`: `F ∈ N`.
`mem_val_injSetName_iff`: `Inj_n` is exactly the set of injective functions `n → A` (graphs of
Kuratowski pairs) — the true `Inj(n, A)`.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.Cohen

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData

/-! ### General name lemmas (any symmetric forcing data) -/

section General

variable {𝒢 : Type} [Group 𝒢] {D : SymForcingData 𝒢}

/-- The value of `oneName A` when `1 ∈ G`: `{a^G : a ∈ A}`. -/
theorem mem_val_oneName {G A z : ZFSet.{0}} (hone : D.one ∈ G) :
    z ∈ val G (D.oneName A) ↔ ∃ a ∈ A, z = val G a := by
  rw [mem_val_iff]
  constructor
  · rintro ⟨τ, p, hτ, -, rfl⟩
    obtain ⟨a, ha, he⟩ := mem_oneName.1 hτ
    obtain ⟨rfl, -⟩ := ZFSet.pair_inj.1 he
    exact ⟨τ, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, D.one, pair_mem_oneName ha, hone, rfl⟩

theorem val_oneName_pairSet {G σ τ : ZFSet.{0}} (hone : D.one ∈ G) :
    val G (D.oneName {σ, τ}) = {val G σ, val G τ} := by
  ext z
  simp [mem_val_oneName hone]

variable (D) in
/-- The name of the Kuratowski pair: `(pairName σ τ)^G = (σ^G, τ^G)` when `1 ∈ G`. -/
noncomputable def pairName (σ τ : ZFSet.{0}) : ZFSet.{0} :=
  D.oneName {D.oneName {σ, σ}, D.oneName {σ, τ}}

theorem val_pairName {G σ τ : ZFSet.{0}} (hone : D.one ∈ G) :
    val G (pairName D σ τ) = ZFSet.pair (val G σ) (val G τ) := by
  rw [pairName, val_oneName_pairSet hone, val_oneName_pairSet hone, val_oneName_pairSet hone]
  ext z
  simp [ZFSet.pair]

theorem isName_pairName {σ τ : ZFSet.{0}} (hσ : D.IsName σ) (hτ : D.IsName τ) :
    D.IsName (pairName D σ τ) :=
  isName_oneName_pair (isName_oneName_pair hσ hσ) (isName_oneName_pair hσ hτ)

theorem hs_pairName {σ τ : ZFSet.{0}} (hσ : D.HS σ) (hτ : D.HS τ) : D.HS (pairName D σ τ) :=
  hs_oneName_pair (hs_oneName_pair hσ hσ) (hs_oneName_pair hσ hτ)

/-- `π (oneName A) = oneName B` if `B = π A`. -/
theorem actName_oneName_of (π : 𝒢) {A B : ZFSet.{0}}
    (h : ∀ b, b ∈ B ↔ ∃ a ∈ A, b = D.actName π a) : D.actName π (D.oneName A) = D.oneName B := by
  ext x
  rw [mem_actName]
  constructor
  · rintro (⟨τ, p, hτ, rfl⟩ | ⟨hx, hnp⟩)
    · obtain ⟨a, ha, he⟩ := mem_oneName.1 hτ
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 he
      rw [D.act_one_eq]
      exact pair_mem_oneName ((h _).2 ⟨_, ha, rfl⟩)
    · obtain ⟨a, -, rfl⟩ := mem_oneName.1 hx
      exact absurd (isPair_pair _ _) hnp
  · intro hx
    obtain ⟨b, hb, rfl⟩ := mem_oneName.1 hx
    obtain ⟨a, ha, rfl⟩ := (h b).1 hb
    exact Or.inl ⟨a, D.one, pair_mem_oneName ha, by rw [D.act_one_eq]⟩

theorem actName_oneName_pairSet (π : 𝒢) (σ τ : ZFSet.{0}) :
    D.actName π (D.oneName {σ, τ}) = D.oneName {D.actName π σ, D.actName π τ} :=
  actName_oneName_of π fun b ↦ by simp

theorem actName_pairName (π : 𝒢) (σ τ : ZFSet.{0}) :
    D.actName π (pairName D σ τ) = pairName D (D.actName π σ) (D.actName π τ) := by
  rw [pairName, actName_oneName_pairSet, actName_oneName_pairSet, actName_oneName_pairSet]
  rfl

end General

/-! ### The Cohen names of the family -/

/-- `entryName i k = (ǐ, ȧ_k)`. -/
noncomputable def entryName (i k : ℕ) : ZFSet.{0} :=
  pairName cohenData (cohenData.chk (natZ i)) (aName k)

/-- The name of the finite function `{(i, a_{j i}) : i < n}`. -/
noncomputable def injName (n : ℕ) (j : Fin n → ℕ) : ZFSet.{0} :=
  cohenData.oneName (ZFSet.range fun i : Fin n ↦ entryName i (j i))

/-- Injective index sequences `j : Fin n → ℕ`. -/
abbrev InjIdx (n : ℕ) : Type := {j : Fin n → ℕ // Function.Injective j}

/-- The set of the names `injName n j`, `j` injective. -/
noncomputable def injSet (n : ℕ) : ZFSet.{0} := ZFSet.range fun j : InjIdx n ↦ injName n j.1

/-- The name of `Inj(n, A)`. -/
noncomputable def injSetName (n : ℕ) : ZFSet.{0} := cohenData.oneName (injSet n)

/-- The set of the pair names `(ň, Inj_n)`. -/
noncomputable def famSet : ZFSet.{0} :=
  ZFSet.range fun n : ℕ ↦ pairName cohenData (cohenData.chk (natZ n)) (injSetName n)

/-- **The name of the family `F = {(n, Inj(n, A)) : n ∈ ω}`.** -/
noncomputable def famName : ZFSet.{0} := cohenData.oneName famSet

theorem mem_injSet {z : ZFSet.{0}} {n : ℕ} : z ∈ injSet n ↔ ∃ j : InjIdx n, z = injName n j.1 := by
  rw [injSet, ZFSet.mem_range]
  exact ⟨fun ⟨j, h⟩ ↦ ⟨j, h.symm⟩, fun ⟨j, h⟩ ↦ ⟨j, h.symm⟩⟩

theorem mem_famSet {z : ZFSet.{0}} :
    z ∈ famSet ↔ ∃ n, z = pairName cohenData (cohenData.chk (natZ n)) (injSetName n) := by
  rw [famSet, ZFSet.mem_range]
  exact ⟨fun ⟨j, h⟩ ↦ ⟨j, h.symm⟩, fun ⟨j, h⟩ ↦ ⟨j, h.symm⟩⟩

theorem mem_range_entry {n : ℕ} {j : Fin n → ℕ} {z : ZFSet.{0}} :
    z ∈ ZFSet.range (fun i : Fin n ↦ entryName i (j i)) ↔ ∃ i : Fin n, z = entryName i (j i) := by
  rw [ZFSet.mem_range]
  exact ⟨fun ⟨j, h⟩ ↦ ⟨j, h.symm⟩, fun ⟨j, h⟩ ↦ ⟨j, h.symm⟩⟩

/-! #### Names, symmetry, HS -/

theorem isName_entryName (i k : ℕ) : cohenData.IsName (entryName i k) :=
  isName_pairName (cohenData.isName_check _) (isName_aName k)

theorem hs_entryName (i k : ℕ) : cohenData.HS (entryName i k) :=
  hs_pairName (cohenData.hs_check _) (hs_aName k)

theorem actName_entryName (π : Perm ℕ) (i k : ℕ) :
    cohenData.actName π (entryName i k) = entryName i (π k) := by
  rw [entryName, actName_pairName, cohenData.actName_check, actName_aName]
  rfl

theorem actName_injName (π : Perm ℕ) (n : ℕ) (j : Fin n → ℕ) :
    cohenData.actName π (injName n j) = injName n (π ∘ j) :=
  actName_oneName_of π fun b ↦ by
    simp only [mem_range_entry, Function.comp_apply]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, (actName_entryName π i (j i)).symm⟩
    · rintro ⟨a, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, actName_entryName π i (j i)⟩

theorem isName_injName (n : ℕ) (j : Fin n → ℕ) : cohenData.IsName (injName n j) :=
  isName_oneName fun a ha ↦ by
    obtain ⟨i, rfl⟩ := mem_range_entry.1 ha
    exact isName_entryName _ _

/-- `fix (range j)` fixes `injName n j`. -/
theorem actName_injName_of_fix {n : ℕ} {j : Fin n → ℕ} {π : Perm ℕ}
    (hπ : π ∈ fix (Finset.univ.image j)) : cohenData.actName π (injName n j) = injName n j := by
  rw [actName_injName]
  congr 1
  funext i
  exact (mem_fix.1 hπ) _ (Finset.mem_image_of_mem j (Finset.mem_univ i))

theorem hs_injName (n : ℕ) (j : Fin n → ℕ) : cohenData.HS (injName n j) := by
  refine hs_oneName (fun a ha ↦ ?_) (fix (Finset.univ.image j))
    (mem_cohenData_F.2 ⟨_, le_rfl⟩) fun π hπ a ha ↦ ?_
  · obtain ⟨i, rfl⟩ := mem_range_entry.1 ha
    exact hs_entryName _ _
  · obtain ⟨i, rfl⟩ := mem_range_entry.1 ha
    rw [actName_entryName, (mem_fix.1 hπ) _ (Finset.mem_image_of_mem j (Finset.mem_univ i))]
    exact mem_range_entry.2 ⟨i, rfl⟩

theorem actName_mem_injSet (π : Perm ℕ) {n : ℕ} {a : ZFSet.{0}} (ha : a ∈ injSet n) :
    cohenData.actName π a ∈ injSet n := by
  obtain ⟨j, rfl⟩ := mem_injSet.1 ha
  rw [actName_injName]
  exact mem_injSet.2 ⟨⟨π ∘ j.1, π.injective.comp j.2⟩, rfl⟩

theorem actName_injSetName (π : Perm ℕ) (n : ℕ) :
    cohenData.actName π (injSetName n) = injSetName n :=
  actName_oneName_of π fun b ↦ by
    constructor
    · intro hb
      refine ⟨cohenData.actName π⁻¹ b, actName_mem_injSet _ hb, ?_⟩
      rw [actName_inv_actName]
    · rintro ⟨a, ha, rfl⟩
      exact actName_mem_injSet π ha

theorem isName_injSetName (n : ℕ) : cohenData.IsName (injSetName n) :=
  isName_oneName fun a ha ↦ by
    obtain ⟨j, rfl⟩ := mem_injSet.1 ha
    exact isName_injName _ _

theorem hs_injSetName (n : ℕ) : cohenData.HS (injSetName n) :=
  hs_oneName (fun a ha ↦ by
    obtain ⟨j, rfl⟩ := mem_injSet.1 ha
    exact hs_injName _ _) ⊤ cohenData.top_mem fun π _ a ha ↦ actName_mem_injSet π ha

theorem actName_famElem (π : Perm ℕ) (n : ℕ) :
    cohenData.actName π (pairName cohenData (cohenData.chk (natZ n)) (injSetName n)) =
      pairName cohenData (cohenData.chk (natZ n)) (injSetName n) := by
  rw [actName_pairName, cohenData.actName_check, actName_injSetName]

theorem isName_famName : cohenData.IsName famName :=
  isName_oneName fun a ha ↦ by
    obtain ⟨n, rfl⟩ := mem_famSet.1 ha
    exact isName_pairName (cohenData.isName_check _) (isName_injSetName n)

theorem hs_famName : cohenData.HS famName :=
  hs_oneName (fun a ha ↦ by
    obtain ⟨n, rfl⟩ := mem_famSet.1 ha
    exact hs_pairName (cohenData.hs_check _) (hs_injSetName n)) ⊤ cohenData.top_mem
    fun π _ a ha ↦ by
      obtain ⟨n, rfl⟩ := mem_famSet.1 ha
      rw [actName_famElem]
      exact ha

/-! ### The bigger Cohen hull -/

/-- What a hull needs for Push 20b: `CohenHull S` and the names of the family. -/
structure CohenHull2 (S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}) : Prop
    extends CohenHull S where
  injName_mem : ∀ n (j : Fin n → ℕ), injName n j ∈ S
  injSetName_mem : ∀ n, injSetName n ∈ S
  famName_mem : famName ∈ S

/-- **The bigger seed**: `cohenSeed`, all `injName n j`, all `injSetName n` and `famName`. -/
noncomputable def cohenSeed2 : Set ZFSet.{0} :=
  cohenSeed ∪ (Set.range (fun x : (Σ n, Fin n → ℕ) ↦ injName x.1 x.2) ∪ Set.range injSetName ∪
    {famName})

theorem countable_cohenSeed2 : cohenSeed2.Countable :=
  countable_cohenSeed.union
    (((Set.countable_range _).union (Set.countable_range _)).union (Set.countable_singleton _))

/-- **The Cohen hull for Push 20b**: a countable elementary hull of `cohenSeed2`. -/
noncomputable def cohenHull2 : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0} :=
  cohenData.hull cohenSeed2 countable_cohenSeed2

instance : Countable cohenHull2 := inferInstanceAs (Countable (cohenData.hull _ _))

theorem cohenHull2_spec : CohenHull2 cohenHull2 := by
  have h := cohenData.subset_hull cohenSeed2 countable_cohenSeed2
  have h0 : ∀ x ∈ cohenSeed, x ∈ cohenHull2 := fun x hx ↦ h (Or.inl hx)
  refine ⟨⟨h0 _ (by simp [cohenSeed]), fun n ↦ h0 _ (by simp [cohenSeed]),
    h0 _ (by simp [cohenSeed]), fun n n' ↦ h0 _ ?_⟩,
    fun n j ↦ h (Or.inr (Or.inl (Or.inl ⟨⟨n, j⟩, rfl⟩))),
    fun n ↦ h (Or.inr (Or.inl (Or.inr ⟨n, rfl⟩))), h (Or.inr (Or.inr rfl))⟩
  simp only [cohenSeed, Set.mem_insert_iff, Set.mem_union, Set.mem_range]
  exact Or.inr (Or.inr (Or.inr ⟨(n, n'), rfl⟩))

/-! ### The collapse fixes the names of the family -/

section Fixed

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]

variable (S) in
/-- `x ∈ S` and the collapse fixes `x`. -/
def Fx (x : ZFSet.{0}) : Prop := ∃ h : x ∈ S, (coll S ⟨x, h⟩).1 = x

theorem fx_one : Fx S cohenData.one := ⟨one_mem_hull S, coll_code S emptyC⟩

theorem fx_pair {a b : ZFSet.{0}} (ha : Fx S a) (hb : Fx S b) : Fx S (ZFSet.pair a b) := by
  obtain ⟨ha, ea⟩ := ha
  obtain ⟨hb, eb⟩ := hb
  exact ⟨Hull.pair_mem S ha hb, (Hull.collapse_pair S ⟨a, ha⟩ ⟨b, hb⟩).trans
    (congrArg₂ ZFSet.pair ea eb)⟩

theorem fx_of_mem {x : ZFSet.{0}} (hx : x ∈ S) (h : ∀ y ∈ x, Fx S y) : Fx S x :=
  ⟨hx, Hull.collapse_eq_self S ⟨x, hx⟩ h⟩

theorem fx_oneName {A : ZFSet.{0}} (hA : A ∈ S) (h : ∀ a ∈ A, Fx S a) :
    Fx S (cohenData.oneName A) :=
  fx_of_mem (oneName_mem_hull S hA) fun y hy ↦ by
    obtain ⟨a, ha, rfl⟩ := mem_oneName.1 hy
    exact fx_pair (h a ha) fx_one

theorem fx_oneName_of_mem {A : ZFSet.{0}} (hA : cohenData.oneName A ∈ S)
    (h : ∀ a ∈ A, Fx S a) : Fx S (cohenData.oneName A) :=
  fx_of_mem hA fun y hy ↦ by
    obtain ⟨a, ha, rfl⟩ := mem_oneName.1 hy
    exact fx_pair (h a ha) fx_one

theorem fx_pairSet {a b : ZFSet.{0}} (ha : Fx S a) (hb : Fx S b) : Fx S {a, b} :=
  fx_of_mem (Hull.pairSet_mem S ha.1 hb.1) fun y hy ↦ by
    rcases ZFSet.mem_pair.1 hy with rfl | rfl
    exacts [ha, hb]

theorem fx_pairName {σ τ : ZFSet.{0}} (hσ : Fx S σ) (hτ : Fx S τ) :
    Fx S (pairName cohenData σ τ) := by
  have h1 := fx_oneName (fx_pairSet hσ hσ).1 fun a ha ↦ by
    rcases ZFSet.mem_pair.1 ha with rfl | rfl <;> exact hσ
  have h2 := fx_oneName (fx_pairSet hσ hτ).1 fun a ha ↦ by
    rcases ZFSet.mem_pair.1 ha with rfl | rfl
    exacts [hσ, hτ]
  exact fx_oneName (fx_pairSet h1 h2).1 fun a ha ↦ by
    rcases ZFSet.mem_pair.1 ha with rfl | rfl
    exacts [h1, h2]

theorem fx_chk (k : ℕ) : Fx S (cohenData.chk (natZ k)) := ⟨(chkK S k).2, coll_chkK k⟩

variable (hS : CohenHull2 S)
include hS

theorem fx_entryName (i k : ℕ) : Fx S (entryName i k) :=
  fx_pairName (fx_chk i) ⟨hS.aName_mem k, coll_aName hS.toCohenHull k⟩

theorem fx_injName (n : ℕ) (j : Fin n → ℕ) : Fx S (injName n j) :=
  fx_oneName_of_mem (hS.injName_mem n j) fun a ha ↦ by
    obtain ⟨i, rfl⟩ := mem_range_entry.1 ha
    exact fx_entryName hS _ _

theorem fx_injSetName (n : ℕ) : Fx S (injSetName n) :=
  fx_oneName_of_mem (hS.injSetName_mem n) fun a ha ↦ by
    obtain ⟨j, rfl⟩ := mem_injSet.1 ha
    exact fx_injName hS _ _

theorem fx_famName : Fx S famName :=
  fx_oneName_of_mem hS.famName_mem fun a ha ↦ by
    obtain ⟨n, rfl⟩ := mem_famSet.1 ha
    exact fx_pairName (fx_chk n) (fx_injSetName hS n)

end Fixed

/-! ### Values -/

section Values

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- The Cohen real `aₖ = ȧₖ^G`. -/
noncomputable abbrev aV (S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0})
    [Countable S] (G : Set (Hull.Model S)) (k : ℕ) : ZFSet.{0} := val (GzOf S G) (aName k)

/-- The finite function `{(i, a_{j i}) : i < n}`. -/
noncomputable def injV (S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0})
    [Countable S] (G : Set (Hull.Model S)) (n : ℕ) (j : Fin n → ℕ) : ZFSet.{0} :=
  ZFSet.range fun i : Fin n ↦ ZFSet.pair (natZ i) (aV S G (j i))

theorem mem_injV {n : ℕ} {j : Fin n → ℕ} {z : ZFSet.{0}} :
    z ∈ injV S G n j ↔ ∃ i : Fin n, z = ZFSet.pair (natZ i) (aV S G (j i)) := by
  rw [injV, ZFSet.mem_range]
  exact ⟨fun ⟨j, h⟩ ↦ ⟨j, h.symm⟩, fun ⟨j, h⟩ ↦ ⟨j, h.symm⟩⟩

variable (hG : IsGenericM S G)
include hG

theorem val_entryName (i k : ℕ) :
    val (GzOf S G) (entryName i k) = ZFSet.pair (natZ i) (aV S G k) := by
  rw [entryName, val_pairName (one_mem_GzOf hG), cohenData.val_chk (one_mem_GzOf hG)]

theorem val_injName (n : ℕ) (j : Fin n → ℕ) : val (GzOf S G) (injName n j) = injV S G n j := by
  ext z
  rw [injName, mem_val_oneName (one_mem_GzOf hG), mem_injV]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, rfl⟩ := mem_range_entry.1 ha
    exact ⟨i, val_entryName hG _ _⟩
  · rintro ⟨i, rfl⟩
    exact ⟨_, mem_range_entry.2 ⟨i, rfl⟩, (val_entryName hG _ _).symm⟩

/-- **`Inj_n = {injV n j : j injective}`.** -/
theorem mem_val_injSetName (n : ℕ) (z : ZFSet.{0}) :
    z ∈ val (GzOf S G) (injSetName n) ↔ ∃ j : InjIdx n, z = injV S G n j.1 := by
  rw [injSetName, mem_val_oneName (one_mem_GzOf hG)]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨j, rfl⟩ := mem_injSet.1 ha
    exact ⟨j, val_injName hG _ _⟩
  · rintro ⟨j, rfl⟩
    exact ⟨_, mem_injSet.2 ⟨j, rfl⟩, (val_injName hG _ _).symm⟩

/-- **`F = famName^G = {(n, Inj_n) : n ∈ ℕ}`.** -/
theorem mem_val_famName (z : ZFSet.{0}) :
    z ∈ val (GzOf S G) famName ↔
      ∃ n : ℕ, z = ZFSet.pair (natZ n) (val (GzOf S G) (injSetName n)) := by
  rw [famName, mem_val_oneName (one_mem_GzOf hG)]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨n, rfl⟩ := mem_famSet.1 ha
    exact ⟨n, by rw [val_pairName (one_mem_GzOf hG), cohenData.val_chk (one_mem_GzOf hG)]⟩
  · rintro ⟨n, rfl⟩
    exact ⟨_, mem_famSet.2 ⟨n, rfl⟩, by
      rw [val_pairName (one_mem_GzOf hG), cohenData.val_chk (one_mem_GzOf hG)]⟩


omit [Countable S] hG in
/-- The elements of the natural number `n` are the `k < n`. -/
theorem mem_natZ_iff {n : ℕ} {x : ZFSet.{0}} : x ∈ natZ n ↔ ∃ k < n, x = natZ k := by
  induction n with
  | zero => simp [natZ]
  | succ n ih =>
    rw [natZ, ZFSet.mem_insert_iff, ih]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      exacts [⟨n, by omega, rfl⟩, ⟨k, by omega, rfl⟩]
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      exacts [Or.inr ⟨k, hk, rfl⟩, Or.inl rfl]

/-- `f` is an injective function from `D` into `A` (a set of Kuratowski pairs). -/
def IsInjFunInto (D A f : ZFSet.{0}) : Prop :=
  IsFunOn D f ∧ (∀ x y, ZFSet.pair x y ∈ f → y ∈ A) ∧
    ∀ x x' y, ZFSet.pair x y ∈ f → ZFSet.pair x' y ∈ f → x = x'

omit hG in
theorem pair_mem_injV {n : ℕ} {j : Fin n → ℕ} {x y : ZFSet.{0}} :
    ZFSet.pair x y ∈ injV S G n j ↔ ∃ i : Fin n, x = natZ i ∧ y = aV S G (j i) := by
  rw [mem_injV]
  exact exists_congr fun i ↦ ZFSet.pair_inj

/-- **`Inj_n` is the true set of injections `n → A`**: `z ∈ Inj_n` iff `z` is an injective
function from `n` into `A = Ȧ^G`. -/
theorem mem_val_injSetName_iff (hS : CohenHull S) (n : ℕ) (z : ZFSet.{0}) :
    z ∈ val (GzOf S G) (injSetName n) ↔ IsInjFunInto (natZ n) (val (GzOf S G) bigA) z := by
  rw [mem_val_injSetName hG]
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨⟨fun w hw ↦ ?_, fun x hx ↦ ?_⟩, fun x y h ↦ ?_, fun x x' y h h' ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := mem_injV.1 hw
      exact ⟨_, natZ_mem_natZ i.2, _, rfl⟩
    · obtain ⟨k, hk, rfl⟩ := mem_natZ_iff.1 hx
      refine ⟨aV S G (j.1 ⟨k, hk⟩), pair_mem_injV.2 ⟨⟨k, hk⟩, rfl, rfl⟩, fun y' hy' ↦ ?_⟩
      obtain ⟨i, h1, rfl⟩ := pair_mem_injV.1 hy'
      rw [show i = ⟨k, hk⟩ from Fin.ext (natZ_injective h1).symm]
    · obtain ⟨i, -, rfl⟩ := pair_mem_injV.1 h
      exact (mem_val_bigA hG _).2 ⟨_, rfl⟩
    · obtain ⟨i, rfl, rfl⟩ := pair_mem_injV.1 h
      obtain ⟨i', rfl, he⟩ := pair_mem_injV.1 h'
      rw [j.2 (val_aName_injective hS hG he).symm]
  · rintro ⟨⟨hpairs, hfun⟩, hA, hinj⟩
    have hex : ∀ i : Fin n, ∃ k, ZFSet.pair (natZ i) (aV S G k) ∈ z := fun i ↦ by
      obtain ⟨y, hy, -⟩ := hfun _ (natZ_mem_natZ i.2)
      obtain ⟨k, rfl⟩ := (mem_val_bigA hG y).1 (hA _ _ hy)
      exact ⟨k, hy⟩
    choose j hj using hex
    have hjinj : Function.Injective j := fun i i' h ↦ by
      have := hinj _ _ _ (hj i) (h ▸ hj i')
      exact Fin.ext (natZ_injective this)
    refine ⟨⟨j, hjinj⟩, ZFSet.ext fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩⟩
    · obtain ⟨x, hx, y, rfl⟩ := hpairs w hw
      obtain ⟨k, hk, rfl⟩ := mem_natZ_iff.1 hx
      obtain ⟨y0, -, hu⟩ := hfun _ hx
      have e1 := hu _ hw
      have e2 := hu _ (hj ⟨k, hk⟩)
      exact pair_mem_injV.2 ⟨⟨k, hk⟩, rfl, e1.trans e2.symm⟩
    · obtain ⟨i, rfl⟩ := mem_injV.1 hw
      exact hj i

omit hG in
/-- **`F ∈ N`.** -/
theorem val_famName_mem_modelNOf (hS : CohenHull2 S) :
    val (GzOf S G) famName ∈ modelNOf S G := by
  obtain ⟨h, e⟩ := fx_famName hS
  have := val_coll_mem_modelNOf (S := S) (G := G) (τ := ⟨famName, h⟩) isName_famName hs_famName
  rwa [e] at this

end Values

end OnbCohen.Cohen
