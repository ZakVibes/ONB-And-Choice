import OnbCohen.Hilbert.CoreInstance
import OnbCohen.Forcing.Reservoir
import OnbCohen.Assembly

/-!
# Templates and the ground well-order `◁` (Stage 4, Push 28a, part 1)

Hull-level ingredients for `AssemblyData.exists_listing` (A3, `stage4-design.md` §4 and §7
A1/A10/A11; `onb-cohen.tex` §"Supports and levels"):

1. **`pairName` hull and collapse helpers**: `pairName_mem_hull`, `mem_of_pairName_mem_hull`, and
   `val_coll_pairName` (`(coll (pairName σ τ))^G = ((coll σ)^G, (coll τ)^G)`).
2. **Templates** (Item 1): `tmplSet k ρ := cohenData.fixedSet (finsetZ (Finset.range k)) ρ` (names
   in `resv ρ` literally fixed by `fix (Finset.range k)`) and `tmplFam ρ := {(natZ k, tmplSet k ρ) :
   k ∈ ℕ}`. Using `finsetZ (Finset.range k) = natZ k`, both lie in `S` (`tmplSet_mem_hull`,
   `tmplFam_mem_hull`). Every `τ ∈ tmplSet k ρ` is an HS name with `nrk τ < nrk ρ` literally fixed
   by `fix (Finset.range k)`; every hull member `τ ∈ S ∩ tmplSet k ρ` satisfies `HSin S τ`.
3. **Ground well-order `◁`** (Item 3): `woRel B = {(x, y) ∈ B × B : WellOrderingRel x y}` and
   `wB ρ = woRel (cohenData.resv ρ)` lie in `S` (via `wo` + elementarity), with check name
   `wBName ρ = cohenData.chk (wB ρ)` (`HSin S`, `sym = ⊤`). It is a strict well-order on `B`
   (`isWellOrder_wB`), and its collapsed check-name value in `N` is a strict well-order on the
   collapsed reservoir (`isWellOrder_valOf_wBName`, respecting audit O14 Trap 2).
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen Named CohenAct

/-! ### Hull and collapse helpers for `pairName` -/

section PairNameHull

variable {𝒢 : Type} [Group 𝒢] {D : SymForcingData 𝒢}

/-- `oneName {σ, τ}` is the two-element set `{(σ, 1), (τ, 1)}`. -/
theorem oneName_pairSet_eq (σ τ : ZFSet.{0}) :
    D.oneName {σ, τ} = {ZFSet.pair σ D.one, ZFSet.pair τ D.one} := by
  ext z
  rw [mem_oneName]
  simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton]
  constructor
  · rintro ⟨a, rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨σ, Or.inl rfl, rfl⟩
    · exact ⟨τ, Or.inr rfl, rfl⟩

/-- `pairName D σ τ ∈ S` whenever `σ, τ ∈ S`. -/
theorem pairName_mem_hull (S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0})
    {σ τ : ZFSet.{0}} (hσ : σ ∈ S) (hτ : τ ∈ S) : pairName D σ τ ∈ S := by
  have h1 : D.oneName {σ, σ} ∈ S := oneName_mem_hull S (Hull.pairSet_mem S hσ hσ)
  have h2 : D.oneName {σ, τ} ∈ S := oneName_mem_hull S (Hull.pairSet_mem S hσ hτ)
  exact oneName_mem_hull S (Hull.pairSet_mem S h1 h2)

/-- First-component extraction from `pairName D σ τ`: `x = σ` iff `∃ u q, (u, q) ∈ P ∧
(∀ a b, (a, b) ∈ u → a = x) ∧ ∃ b, (x, b) ∈ u`. -/
private def pairNameFstF (D : SymForcingData 𝒢) : (Lset.sum (Lfrc D)).Formula String :=
  exF "u" (exF "q" (Hull.pairInG "u" "q" "P" ⊓
    (allF "a" (allF "b" ((Hull.pairInG "a" "b" "u").imp (eqF "a" "x"))) ⊓
      exF "b" (Hull.pairInG "x" "b" "u"))))

/-- Second-component extraction from `pairName D σ τ` given `s = σ`. -/
private def pairNameSndF (D : SymForcingData 𝒢) : (Lset.sum (Lfrc D)).Formula String :=
  (exF "u" (exF "q" (exF "b" (Hull.pairInG "u" "q" "P" ⊓
      (Hull.pairInG "x" "b" "u" ⊓ ∼(eqF "x" "s")))))) ⊔
    (eqF "x" "s" ⊓ allF "u" (allF "q" (allF "y" (allF "b"
      ((Hull.pairInG "u" "q" "P").imp ((Hull.pairInG "y" "b" "u").imp (eqF "y" "s")))))))

/-- If `pairName D σ τ ∈ S`, then both `σ ∈ S` and `τ ∈ S`. -/
theorem mem_of_pairName_mem_hull (S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0})
    {σ τ : ZFSet.{0}} (hP : pairName D σ τ ∈ S) : σ ∈ S ∧ τ ∈ S := by
  have hp_mem : ∀ u q, ZFSet.pair u q ∈ pairName D σ τ ↔
      (u = D.oneName {σ, σ} ∨ u = D.oneName {σ, τ}) ∧ q = D.one := by
    intro u q
    rw [pairName, mem_oneName]
    simp only [ZFSet.pair_inj, ZFSet.mem_insert_iff, ZFSet.mem_singleton]
    constructor
    · rintro ⟨a, ha, rfl, rfl⟩; exact ⟨ha, rfl⟩
    · rintro ⟨ha, rfl⟩; exact ⟨u, ha, rfl, rfl⟩
  have h1_mem : ∀ a b, ZFSet.pair a b ∈ D.oneName {σ, σ} ↔ a = σ ∧ b = D.one := by
    intro a b
    rw [oneName_pairSet_eq]
    simp [ZFSet.pair_inj]
  have h2_mem : ∀ a b, ZFSet.pair a b ∈ D.oneName {σ, τ} ↔ (a = σ ∨ a = τ) ∧ b = D.one := by
    intro a b
    rw [oneName_pairSet_eq]
    simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton, ZFSet.pair_inj]
    tauto
  have hfst : ∀ x : ZFSet.{0},
      (pairNameFstF D).Realize
        (Function.update (Subtype.val ∘ fun _ : String ↦ (⟨pairName D σ τ, hP⟩ : S)) "x" x) ↔
        x = σ := by
    intro x
    simp only [pairNameFstF, realize_exF, Formula.realize_inf, realize_allF, Formula.realize_imp,
      realize_eqF,
      Hull.realize_pairInG (L' := Lfrc D) (a := "u") (b := "q") (t := "P")
        ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (by decide),
      Hull.realize_pairInG (L' := Lfrc D) (a := "a") (b := "b") (t := "u")
        ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (by decide),
      Hull.realize_pairInG (L' := Lfrc D) (a := "x") (b := "b") (t := "u")
        ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (by decide),
      Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne,
      Function.comp_apply]
    constructor
    · rintro ⟨u, q, huq, hall, b, hxb⟩
      rcases (hp_mem u q).1 huq with ⟨rfl | rfl, -⟩
      · exact ((h1_mem x b).1 hxb).1
      · exact (hall σ D.one ((h2_mem σ D.one).2 ⟨Or.inl rfl, rfl⟩)).symm
    · intro hx
      rw [hx]
      refine ⟨D.oneName {σ, σ}, D.one, (hp_mem _ _).2 ⟨Or.inl rfl, rfl⟩, ?_, D.one,
        (h1_mem σ D.one).2 ⟨rfl, rfl⟩⟩
      intro a b hab
      exact ((h1_mem a b).1 hab).1
  obtain ⟨s, hs⟩ := Hull.exists_mem_of_realize S (pairNameFstF D) "x" _ ⟨σ, (hfst σ).2 rfl⟩
  have hσS : σ ∈ S := ((hfst s.1).1 hs) ▸ s.2
  have hsnd : ∀ x : ZFSet.{0},
      (pairNameSndF D).Realize
        (Function.update (Subtype.val ∘ fun nm : String ↦
          if nm = "P" then (⟨pairName D σ τ, hP⟩ : S) else ⟨σ, hσS⟩) "x" x) ↔
        x = τ := by
    intro x
    simp only [pairNameSndF, Formula.realize_sup, realize_exF, Formula.realize_inf,
      Formula.realize_not, realize_eqF, realize_allF, Formula.realize_imp,
      Hull.realize_pairInG (L' := Lfrc D) (a := "u") (b := "q") (t := "P")
        ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (by decide),
      Hull.realize_pairInG (L' := Lfrc D) (a := "x") (b := "b") (t := "u")
        ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (by decide),
      Hull.realize_pairInG (L' := Lfrc D) (a := "y") (b := "b") (t := "u")
        ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (by decide),
      Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne,
      Function.comp_apply, ↓reduceIte]
    constructor
    · rintro (⟨u, q, b, huq, hxb, hne⟩ | ⟨hx, hall⟩)
      · rcases (hp_mem u q).1 huq with ⟨rfl | rfl, -⟩
        · exact absurd ((h1_mem x b).1 hxb).1 hne
        · rcases ((h2_mem x b).1 hxb).1 with rfl | rfl
          · exact absurd rfl hne
          · rfl
      · rw [hx]
        exact (hall (D.oneName {σ, τ}) D.one τ D.one ((hp_mem _ _).2 ⟨Or.inr rfl, rfl⟩)
          ((h2_mem τ D.one).2 ⟨Or.inr rfl, rfl⟩)).symm
    · intro hx
      rw [hx]
      by_cases hστ : τ = σ
      · refine Or.inr ⟨hστ, fun u q y b huq hyb ↦ ?_⟩
        rcases (hp_mem u q).1 huq with ⟨rfl | rfl, -⟩
        · exact ((h1_mem y b).1 hyb).1
        · rcases ((h2_mem y b).1 hyb).1 with rfl | rfl
          · rfl
          · exact hστ
      · exact Or.inl ⟨D.oneName {σ, τ}, D.one, D.one, (hp_mem _ _).2 ⟨Or.inr rfl, rfl⟩,
          (h2_mem τ D.one).2 ⟨Or.inr rfl, rfl⟩, hστ⟩
  obtain ⟨t, ht⟩ := Hull.exists_mem_of_realize S (pairNameSndF D) "x" _ ⟨τ, (hsnd τ).2 rfl⟩
  exact ⟨hσS, ((hsnd t.1).1 ht) ▸ t.2⟩

/-- The collapsed value of `oneName {σ, τ}` is `{(coll σ)^G, (coll τ)^G}`. -/
theorem val_coll_oneName_pairSet
    {S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0}} [Countable S]
    {G : Set (Hull.Model S)} (hG : IsGenericM S G) (σ τ : S) :
    val (GzOf S G)
      (coll S ⟨D.oneName {σ.1, τ.1}, oneName_mem_hull S (Hull.pairSet_mem S σ.2 τ.2)⟩).1 =
      {val (GzOf S G) (coll S σ).1, val (GzOf S G) (coll S τ).1} := by
  have hone : (oneC S).1 ∈ GzOf S G := (coll_mem_GzOf S).2 (Gp_one hG)
  have h1 : ZFSet.pair σ.1 D.one ∈ S := Hull.pair_mem S σ.2 (one_mem_hull S)
  have h2 : ZFSet.pair τ.1 D.one ∈ S := Hull.pair_mem S τ.2 (one_mem_hull S)
  have hcoll : (coll S ⟨D.oneName {σ.1, τ.1},
      oneName_mem_hull S (Hull.pairSet_mem S σ.2 τ.2)⟩).1 =
      {ZFSet.pair (coll S σ).1 (oneC S).1, ZFSet.pair (coll S τ).1 (oneC S).1} := by
    have heq : (⟨D.oneName {σ.1, τ.1}, oneName_mem_hull S (Hull.pairSet_mem S σ.2 τ.2)⟩ : S) =
        ⟨{ZFSet.pair σ.1 D.one, ZFSet.pair τ.1 D.one}, Hull.pairSet_mem S h1 h2⟩ :=
      Subtype.ext (oneName_pairSet_eq σ.1 τ.1)
    rw [heq]
    change Hull.collapse S _ = _
    rw [Hull.collapse_pairSet S ⟨_, h1⟩ ⟨_, h2⟩,
      Hull.collapse_pair S σ ⟨D.one, one_mem_hull S⟩,
      Hull.collapse_pair S τ ⟨D.one, one_mem_hull S⟩]
    rfl
  rw [hcoll]
  ext z
  rw [mem_val_iff]
  simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton, ZFSet.pair_inj]
  constructor
  · rintro ⟨a, p, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), -, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨(coll S σ).1, (oneC S).1, Or.inl ⟨rfl, rfl⟩, hone, rfl⟩
    · exact ⟨(coll S τ).1, (oneC S).1, Or.inr ⟨rfl, rfl⟩, hone, rfl⟩

/-- **Collapsed value of `pairName`**: `(coll (pairName σ τ))^G = ((coll σ)^G, (coll τ)^G)`. -/
theorem val_coll_pairName
    {S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0}} [Countable S]
    {G : Set (Hull.Model S)} (hG : IsGenericM S G) (σ τ : S) :
    val (GzOf S G) (coll S ⟨pairName D σ.1 τ.1, pairName_mem_hull S σ.2 τ.2⟩).1 =
      ZFSet.pair (val (GzOf S G) (coll S σ).1) (val (GzOf S G) (coll S τ).1) := by
  let a1 : S := ⟨D.oneName {σ.1, σ.1}, oneName_mem_hull S (Hull.pairSet_mem S σ.2 σ.2)⟩
  let a2 : S := ⟨D.oneName {σ.1, τ.1}, oneName_mem_hull S (Hull.pairSet_mem S σ.2 τ.2)⟩
  change val (GzOf S G)
    (coll S ⟨D.oneName {a1.1, a2.1}, oneName_mem_hull S (Hull.pairSet_mem S a1.2 a2.2)⟩).1 = _
  rw [val_coll_oneName_pairSet hG a1 a2, val_coll_oneName_pairSet hG σ σ,
    val_coll_oneName_pairSet hG σ τ]
  ext z
  simp [ZFSet.pair]

end PairNameHull

/-! ### Item 1: Templates `T_k` and the family `T` -/

section Templates

/-- `finsetZ (Finset.range k) = natZ k`: the finite-set code of `{0, …, k - 1}` is the von
Neumann natural `k`. -/
theorem finsetZ_range_eq_natZ (k : ℕ) : finsetZ (Finset.range k) = natZ k := by
  ext z
  rw [mem_finsetZ, mem_natZ_iff]
  simp only [Finset.mem_range]

/-- `cohenSg (natZ k) = fix (Finset.range k)`. -/
theorem cohenSg_natZ (k : ℕ) : cohenSg (natZ k) = fix (Finset.range k) := by
  rw [← finsetZ_range_eq_natZ, cohenSg_finsetZ]

/-- **Templates at size `k`**: `T_k = fixedSet (finsetZ (range k)) ρ`, the set of all HS names
with `nrk < nrk ρ` literally fixed by `fix (range k)`. -/
noncomputable def tmplSet (k : ℕ) (ρ : ZFSet.{0}) : ZFSet.{0} :=
  cohenData.fixedSet (finsetZ (Finset.range k)) ρ

theorem tmplSet_eq (k : ℕ) (ρ : ZFSet.{0}) : tmplSet k ρ = cohenData.fixedSet (natZ k) ρ := by
  rw [tmplSet, finsetZ_range_eq_natZ]

theorem mem_tmplSet {k : ℕ} {ρ τ : ZFSet.{0}} :
    τ ∈ tmplSet k ρ ↔
      cohenData.IsName τ ∧ cohenData.HS τ ∧ nrk τ < nrk ρ ∧
        fix (Finset.range k) ≤ cohenData.sym τ := by
  rw [tmplSet, mem_fixedSet, mem_resv, cohenData_sgOf, cohenSg_finsetZ]
  simp only [IsConcreteLE.le_iff, SymForcingData.mem_sym, and_assoc]

theorem isName_of_mem_tmplSet {k : ℕ} {ρ τ : ZFSet.{0}} (h : τ ∈ tmplSet k ρ) :
    cohenData.IsName τ := (mem_tmplSet.1 h).1

theorem hs_of_mem_tmplSet {k : ℕ} {ρ τ : ZFSet.{0}} (h : τ ∈ tmplSet k ρ) :
    cohenData.HS τ := (mem_tmplSet.1 h).2.1

theorem nrk_lt_of_mem_tmplSet {k : ℕ} {ρ τ : ZFSet.{0}} (h : τ ∈ tmplSet k ρ) :
    nrk τ < nrk ρ := (mem_tmplSet.1 h).2.2.1

theorem fix_le_sym_of_mem_tmplSet {k : ℕ} {ρ τ : ZFSet.{0}} (h : τ ∈ tmplSet k ρ) :
    fix (Finset.range k) ≤ cohenData.sym τ := (mem_tmplSet.1 h).2.2.2

theorem mem_resv_of_mem_tmplSet {k : ℕ} {ρ τ : ZFSet.{0}} (h : τ ∈ tmplSet k ρ) :
    τ ∈ cohenData.resv ρ := (mem_fixedSet.1 h).1

theorem tmplSet_mem_hull (S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0})
    (k : ℕ) {ρ : ZFSet.{0}} (hρ : ρ ∈ S) : tmplSet k ρ ∈ S :=
  fixedSet_mem_hull S (finsetZ_mem_hull S (Finset.range k)) hρ

/-- Every hull member `τ ∈ S ∩ T_k` satisfies `HSin S τ` and `Fixed (GrS S) (range k) τ`.
(Note: `T_k` is a V-level set and may be uncountable, so `τ ∈ T_k` alone does not imply `τ ∈ S`;
the collapsed set `coll T_k` in `N` consists precisely of `coll τ` for `τ ∈ S ∩ T_k`.) -/
theorem hsin_and_fixed_of_mem_tmplSet
    {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} {k : ℕ} {ρ τ : ZFSet.{0}}
    (hτS : τ ∈ S) (hτ : τ ∈ tmplSet k ρ) :
    HSin S τ ∧ Fixed (GrS S) (Finset.range k) τ :=
  ⟨⟨hτS, isName_of_mem_tmplSet hτ, hs_of_mem_tmplSet hτ⟩,
    fun π hπ _ ↦ (cohenData.mem_sym π τ).1 (fix_le_sym_of_mem_tmplSet hτ hπ)⟩

/-- **The template family** `T := {(natZ k, T_k) : k ∈ ℕ}` (a V-set, in `S` when `ω, ρ ∈ S`). -/
noncomputable def tmplFam (ρ : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.range fun k : ℕ ↦ ZFSet.pair (natZ k) (tmplSet k ρ)

theorem mem_tmplFam {ρ z : ZFSet.{0}} :
    z ∈ tmplFam ρ ↔ ∃ k : ℕ, z = ZFSet.pair (natZ k) (tmplSet k ρ) := by
  rw [tmplFam, ZFSet.mem_range]
  exact ⟨fun ⟨k, h⟩ ↦ ⟨k, h.symm⟩, fun ⟨k, h⟩ ↦ ⟨k, h.symm⟩⟩

theorem pair_mem_tmplFam {ρ a b : ZFSet.{0}} :
    ZFSet.pair a b ∈ tmplFam ρ ↔ ∃ k : ℕ, a = natZ k ∧ b = tmplSet k ρ := by
  rw [mem_tmplFam]
  simp only [ZFSet.pair_inj]

/-- `L⁺`-formula uniquely defining `y = tmplFam r` from `w = ω` and `r = ρ`. -/
private noncomputable def tmplFamF : (Lset.sum (Lfrc cohenData)).Formula String :=
  allF "z" ((memF "z" "y").iff
    (exF "k" (memF "k" "w" ⊓ exF "t" (Hull.isPairF "z" "k" "t" ⊓
      allF "x" ((memF "x" "t").iff
        (isNameAt cohenData "x" ⊓ (hsAt cohenData "x" ⊓
          (nrkLtAt cohenData "x" "r" ⊓ stabAt cohenData "k" "x"))))))))

/-- `tmplFam ρ ∈ S` whenever `ω ∈ S` and `ρ ∈ S`. -/
theorem tmplFam_mem_hull (S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0})
    (hω : ZFSet.omega ∈ S) {ρ : ZFSet.{0}} (hρ : ρ ∈ S) : tmplFam ρ ∈ S := by
  let v : String → S := fun s ↦ if s = "w" then ⟨ZFSet.omega, hω⟩ else ⟨ρ, hρ⟩
  have key : ∀ c : ZFSet.{0},
      tmplFamF.Realize (Function.update (Subtype.val ∘ v) "y" c) ↔ c = tmplFam ρ := by
    intro c
    simp only [tmplFamF, realize_allF, Formula.realize_iff, realize_exF, Formula.realize_inf,
      realize_memF, realize_isNameAt, realize_hsAt, realize_nrkLtAt, realize_stabAt,
      Hull.realize_isPairF (L' := Lfrc cohenData) (z := "z") (a := "k") (b := "t") (by decide)
        ⟨by decide, by decide⟩ ⟨by decide, by decide⟩,
      Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne,
      Function.comp_apply, v, ↓reduceIte]
    rw [ZFSet.ext_iff]
    refine forall_congr' fun z ↦ iff_congr Iff.rfl ?_
    rw [mem_tmplFam]
    constructor
    · rintro ⟨k, hk, t, rfl, ht⟩
      obtain ⟨n, rfl⟩ := mem_omega_iff.1 hk
      have hteq : t = tmplSet n ρ := by
        rw [tmplSet_eq]
        ext x
        rw [ht x, mem_fixedSet, mem_resv]
        tauto
      exact ⟨n, hteq ▸ rfl⟩
    · rintro ⟨n, rfl⟩
      refine ⟨natZ n, mem_omega_iff.2 ⟨n, rfl⟩, tmplSet n ρ, rfl, fun x ↦ ?_⟩
      rw [tmplSet_eq, mem_fixedSet, mem_resv]
      tauto
  obtain ⟨b, hb⟩ := Hull.exists_mem_of_realize S tmplFamF "y" v ⟨_, (key _).2 rfl⟩
  exact (key _).1 hb ▸ b.2

/-- The check name of the template family `T`. -/
noncomputable def tmplFamName (ρ : ZFSet.{0}) : ZFSet.{0} := cohenData.chk (tmplFam ρ)

theorem hsin_tmplFamName
    {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}}
    (hω : ZFSet.omega ∈ S) {ρ : ZFSet.{0}} (hρ : ρ ∈ S) : HSin S (tmplFamName ρ) :=
  ⟨chk_mem_hull S (tmplFam_mem_hull S hω hρ), cohenData.isName_check _, cohenData.hs_check _⟩

theorem sym_tmplFamName (ρ : ZFSet.{0}) : cohenData.sym (tmplFamName ρ) = ⊤ :=
  top_unique fun π _ ↦ (cohenData.mem_sym π _).2 (cohenData.actName_check π _)

/-- In `N`, the value of `tmplFamName ρ` is the function on `ω` mapping `natZ k` to the
collapsed template set `coll (tmplSet k ρ)`. -/
theorem mem_valOf_tmplFamName
    {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
    {G : Set (Hull.Model S)} (hG : IsGenericM S G) (hω : ZFSet.omega ∈ S) {ρ : ZFSet.{0}}
    (hρ : ρ ∈ S) {z : ZFSet.{0}} :
    z ∈ valOf S G (tmplFamName ρ) ↔
      ∃ k : ℕ, z = ZFSet.pair (natZ k) (coll S ⟨tmplSet k ρ, tmplSet_mem_hull S k hρ⟩).1 := by
  have hT := tmplFam_mem_hull S hω hρ
  rw [tmplFamName, valOf_of_mem (chk_mem_hull S hT), val_coll_chkOf hG ⟨tmplFam ρ, hT⟩]
  change z ∈ Hull.collapse S ⟨tmplFam ρ, hT⟩ ↔ _
  rw [Hull.mem_collapse_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨k, hka⟩ := mem_tmplFam.1 ha
    refine ⟨k, ?_⟩
    have haeq : a = ⟨ZFSet.pair (natZ k) (tmplSet k ρ),
        Hull.pair_mem S (Hull.natZ_mem S k) (tmplSet_mem_hull S k hρ)⟩ := Subtype.ext hka
    rw [haeq,
      Hull.collapse_pair S ⟨natZ k, Hull.natZ_mem S k⟩ ⟨tmplSet k ρ, tmplSet_mem_hull S k hρ⟩,
      Hull.collapse_natZ S k]
    rfl
  · rintro ⟨k, rfl⟩
    refine ⟨⟨ZFSet.pair (natZ k) (tmplSet k ρ),
        Hull.pair_mem S (Hull.natZ_mem S k) (tmplSet_mem_hull S k hρ)⟩,
      mem_tmplFam.2 ⟨k, rfl⟩, ?_⟩
    rw [Hull.collapse_pair S ⟨natZ k, Hull.natZ_mem S k⟩ ⟨tmplSet k ρ, tmplSet_mem_hull S k hρ⟩,
      Hull.collapse_natZ S k]
    rfl

/-- Elements of the collapsed template set `coll (tmplSet k ρ)` are precisely `coll τ` for
hull templates `τ : S` with `τ.1 ∈ tmplSet k ρ`. -/
theorem mem_coll_tmplSet
    {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
    (k : ℕ) {ρ : ZFSet.{0}} (hρ : ρ ∈ S) {u : ZFSet.{0}} :
    u ∈ (coll S ⟨tmplSet k ρ, tmplSet_mem_hull S k hρ⟩).1 ↔
      ∃ τ : S, τ.1 ∈ tmplSet k ρ ∧ (coll S τ).1 = u :=
  Hull.mem_collapse_iff S ⟨tmplSet k ρ, tmplSet_mem_hull S k hρ⟩ u

end Templates

/-! ### Item 3: The ground well-order `◁` (`wB`) -/

section GroundWellOrder

/-- The restriction of `WellOrderingRel` to a set `B`, as a `ZFSet` of Kuratowski pairs:
`{(x, y) ∈ B × B : WellOrderingRel x y}`. -/
noncomputable def woRel (B : ZFSet.{0}) : ZFSet.{0} :=
  (ZFSet.prod B B).sep fun z ↦ ∃ x y, z = ZFSet.pair x y ∧ WellOrderingRel x y

theorem mem_woRel {B z : ZFSet.{0}} :
    z ∈ woRel B ↔ ∃ x ∈ B, ∃ y ∈ B, z = ZFSet.pair x y ∧ WellOrderingRel x y := by
  rw [woRel, ZFSet.mem_sep]
  constructor
  · rintro ⟨hprod, x, y, rfl, hwo⟩
    obtain ⟨hx, hy⟩ := ZFSet.pair_mem_prod.1 hprod
    exact ⟨x, hx, y, hy, rfl, hwo⟩
  · rintro ⟨x, hx, y, hy, rfl, hwo⟩
    exact ⟨ZFSet.pair_mem_prod.2 ⟨hx, hy⟩, x, y, rfl, hwo⟩

theorem pair_mem_woRel {B x y : ZFSet.{0}} :
    ZFSet.pair x y ∈ woRel B ↔ x ∈ B ∧ y ∈ B ∧ WellOrderingRel x y := by
  rw [mem_woRel]
  constructor
  · rintro ⟨x', hx', y', hy', he, hwo⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 he
    exact ⟨hx', hy', hwo⟩
  · rintro ⟨hx, hy, hwo⟩
    exact ⟨x, hx, y, hy, rfl, hwo⟩

private noncomputable def woRelF : (Lset.sum (Lfrc cohenData)).Formula String :=
  exF "a" (exF "b" (Hull.isPairF "x" "a" "b" ⊓ cohenData.woAt "a" "b"))

/-- `woRel B ∈ S` whenever `B ∈ S` (symbol `wo` + elementarity). -/
theorem woRel_mem_hull (S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0})
    {B : ZFSet.{0}} (hB : B ∈ S) : woRel B ∈ S := by
  have hBB : ZFSet.prod B B ∈ S := Hull.prod_mem S hB hB
  have h := sep_mem_hull S woRelF (fun _ ↦ ⟨ZFSet.prod B B, hBB⟩)
    (fun z ↦ ∃ x y, z = ZFSet.pair x y ∧ WellOrderingRel x y) fun z b ↦ by
      simp only [woRelF, realize_exF, Formula.realize_inf, realize_woAt,
        Hull.realize_isPairF (L' := Lfrc cohenData) (z := "x") (a := "a") (b := "b") (by decide)
          ⟨by decide, by decide⟩ ⟨by decide, by decide⟩,
        Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne]
  simpa [woRel] using h

/-- `woRel B` is a strict well-order on `B` (in V). -/
theorem isWellOrder_woRel (B : ZFSet.{0}) :
    IsWellOrder {x : ZFSet.{0} // x ∈ B} fun x y ↦ ZFSet.pair x.1 y.1 ∈ woRel B := by
  have heq : (fun x y : {x : ZFSet.{0} // x ∈ B} ↦ ZFSet.pair x.1 y.1 ∈ woRel B) =
      fun x y ↦ WellOrderingRel x.1 y.1 := by
    funext x y
    exact propext (by simp [pair_mem_woRel, x.2, y.2])
  rw [heq]
  exact isWellOrder_wellOrderingRel_subtype {x : ZFSet.{0} | x ∈ B}

/-- **The ground well-order `◁` on the reservoir `B = resv ρ`**:
`wB ρ = {(x, y) ∈ resv ρ × resv ρ : WellOrderingRel x y}`. -/
noncomputable def wB (ρ : ZFSet.{0}) : ZFSet.{0} := woRel (cohenData.resv ρ)

/-- The check name of `wB ρ`, fixed by every permutation (`sym = ⊤`). -/
noncomputable def wBName (ρ : ZFSet.{0}) : ZFSet.{0} := cohenData.chk (wB ρ)

theorem wB_mem_hull (S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0})
    {ρ : ZFSet.{0}} (hρ : ρ ∈ S) : wB ρ ∈ S :=
  woRel_mem_hull S (resv_mem_hull S hρ)

theorem hsin_wBName {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}}
    {ρ : ZFSet.{0}} (hρ : ρ ∈ S) : HSin S (wBName ρ) :=
  ⟨chk_mem_hull S (wB_mem_hull S hρ), cohenData.isName_check _, cohenData.hs_check _⟩

theorem sym_wBName (ρ : ZFSet.{0}) : cohenData.sym (wBName ρ) = ⊤ :=
  top_unique fun π _ ↦ (cohenData.mem_sym π _).2 (cohenData.actName_check π _)

/-- `wB ρ` is a strict well-order on `B = resv ρ` (in V). -/
theorem isWellOrder_wB (ρ : ZFSet.{0}) :
    IsWellOrder {x : ZFSet.{0} // x ∈ cohenData.resv ρ} fun x y ↦ ZFSet.pair x.1 y.1 ∈ wB ρ :=
  isWellOrder_woRel (cohenData.resv ρ)

/-- Exact characterization of the collapsed well-order `valOf S G (wBName ρ)` in `N` (Trap 2):
pairs `(coll x, coll y)` with `x, y ∈ S ∩ resv ρ` and `WellOrderingRel x y`. -/
theorem pair_mem_valOf_wBName
    {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
    {G : Set (Hull.Model S)} (hG : IsGenericM S G) {ρ : ZFSet.{0}} (hρ : ρ ∈ S)
    {u v : ZFSet.{0}} :
    ZFSet.pair u v ∈ valOf S G (wBName ρ) ↔
      ∃ x y : S, x.1 ∈ cohenData.resv ρ ∧ y.1 ∈ cohenData.resv ρ ∧
        WellOrderingRel x.1 y.1 ∧ (coll S x).1 = u ∧ (coll S y).1 = v := by
  have hw := wB_mem_hull S hρ
  rw [wBName, valOf_of_mem (chk_mem_hull S hw), val_coll_chkOf hG ⟨wB ρ, hw⟩]
  change ZFSet.pair u v ∈ Hull.collapse S ⟨wB ρ, hw⟩ ↔ _
  rw [Hull.mem_collapse_iff]
  constructor
  · rintro ⟨a, ha, hauv⟩
    obtain ⟨x, hx, y, hy, haxy, hwo⟩ := mem_woRel.1 ha
    obtain ⟨hxS, hyS⟩ := Hull.mem_of_pair_mem S (haxy ▸ a.2)
    have haeq : a = ⟨ZFSet.pair x y, Hull.pair_mem S hxS hyS⟩ := Subtype.ext haxy
    rw [haeq, Hull.collapse_pair S ⟨x, hxS⟩ ⟨y, hyS⟩] at hauv
    obtain ⟨hu, hv⟩ := ZFSet.pair_inj.1 hauv
    exact ⟨⟨x, hxS⟩, ⟨y, hyS⟩, hx, hy, hwo, hu, hv⟩
  · rintro ⟨x, y, hx, hy, hwo, rfl, rfl⟩
    refine ⟨⟨ZFSet.pair x.1 y.1, Hull.pair_mem S x.2 y.2⟩,
      pair_mem_woRel.2 ⟨hx, hy, hwo⟩, ?_⟩
    exact Hull.collapse_pair S x y

/-- **In `N` (respecting collapse, Trap 2)**, `valOf S G (wBName ρ)` is a strict well-order on
the collapsed reservoir `valOf S G (cohenData.chk (cohenData.resv ρ))`. -/
theorem isWellOrder_valOf_wBName
    {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
    {G : Set (Hull.Model S)} (hG : IsGenericM S G) {ρ : ZFSet.{0}} (hρ : ρ ∈ S) :
    IsWellOrder {u : ZFSet.{0} // u ∈ valOf S G (cohenData.chk (cohenData.resv ρ))}
      fun u v ↦ ZFSet.pair u.1 v.1 ∈ valOf S G (wBName ρ) := by
  have hB := resv_mem_hull S hρ
  have hvalB : valOf S G (cohenData.chk (cohenData.resv ρ)) =
      (coll S ⟨cohenData.resv ρ, hB⟩).1 := by
    rw [valOf_of_mem (chk_mem_hull S hB), val_coll_chkOf hG ⟨cohenData.resv ρ, hB⟩]
  have hpre : ∀ u : {u : ZFSet.{0} // u ∈ valOf S G (cohenData.chk (cohenData.resv ρ))},
      ∃ x : S, x.1 ∈ cohenData.resv ρ ∧ (coll S x).1 = u.1 := fun u ↦ by
    have hu : u.1 ∈ (coll S ⟨cohenData.resv ρ, hB⟩).1 := hvalB ▸ u.2
    exact (Hull.mem_collapse_iff S ⟨cohenData.resv ρ, hB⟩ u.1).1 hu
  choose pre hpre_mem hpre_eq using hpre
  have hinj : Function.Injective (fun u ↦ (pre u).1) := fun u v huv ↦ by
    apply Subtype.ext
    rw [← hpre_eq u, ← hpre_eq v]
    exact congrArg (fun x : S ↦ (coll S x).1) (Subtype.ext huv)
  let f : RelEmbedding
      (fun u v : {u : ZFSet.{0} // u ∈ valOf S G (cohenData.chk (cohenData.resv ρ))} ↦
        ZFSet.pair u.1 v.1 ∈ valOf S G (wBName ρ))
      WellOrderingRel :=
    { toFun := fun u ↦ (pre u).1
      inj' := hinj
      map_rel_iff' := by
        intro u v
        change WellOrderingRel (pre u).1 (pre v).1 ↔ ZFSet.pair u.1 v.1 ∈ valOf S G (wBName ρ)
        rw [pair_mem_valOf_wBName hG hρ]
        constructor
        · intro hwo
          exact ⟨pre u, pre v, hpre_mem u, hpre_mem v, hwo, hpre_eq u, hpre_eq v⟩
        · rintro ⟨x, y, _, _, hwo, hx, hy⟩
          have hxu : x = pre u := Hull.collapse_injective S (hx.trans (hpre_eq u).symm)
          have hyv : y = pre v := Hull.collapse_injective S (hy.trans (hpre_eq v).symm)
          rwa [← hxu, ← hyv] }
  exact f.isWellOrder

end GroundWellOrder

end OnbCohen.Hilbert
