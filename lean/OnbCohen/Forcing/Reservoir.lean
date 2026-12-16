import OnbCohen.Forcing.ModelSep

/-!
# The reservoir of names below a name rank, and literally fixed names

Push 18, part A (audit O10, `stage3-design.md` §12 item 3). Setting: symmetric forcing data `D`,
an elementary `Lset.sum (Lfrc D)`-substructure `S` of V = `ZFSet.{0}`.

## The reservoir

`resv D ρ` is the set of all HS names `σ` with `nrk σ < nrk ρ` (the intrinsic name rank of
`NameRank.lean`, which ignores conditions). It is a set because the von Neumann rank of a name is
at most `rank P + 3 · nrk σ` (`rank_le_of_isName`), so the reservoir is a separation from a von
Neumann level. It is **invariant under every `π`** (`actName_mem_resv_iff`), since `IsName`,
`HS` and `nrk` are, and it lies in `S` for `ρ ∈ S` (`resv_mem_hull`, Tarski–Vaught with the
symbols `isName`, `hs`, `nrkLt`).

## Literally fixed names

For a set `e` coding the subgroup `D.sgOf e`, `fixedSet e ρ` is the set of names in `resv ρ`
fixed by every `π ∈ D.sgOf e`, and `fixedName e ρ = oneName (fixedSet e ρ)`. It lies in `S` for
`e, ρ ∈ S` (symbol `stab`), is a name, **literally fixed by every `π ∈ D.sgOf e`**
(`le_sym_fixedName`), HS when `D.sgOf e ∈ D.F`, and its value at a generic `G` is
`{(coll σ)^G : σ ∈ S ∩ fixedSet e ρ}` (`mem_val_fixedName`).
-/

open FirstOrder FirstOrder.Language

namespace OnbCohen.Forcing

namespace SymForcingData

open Named

variable {𝒢 : Type} [Group 𝒢] {D : SymForcingData 𝒢}

/-! ### Invariance of `IsName` and `HS` -/

theorem isName_actName_iff (π : 𝒢) {σ : ZFSet.{0}} : D.IsName (D.actName π σ) ↔ D.IsName σ :=
  ⟨fun h ↦ by simpa using D.isName_actName π⁻¹ h, D.isName_actName π⟩

theorem hs_actName_iff (π : 𝒢) {σ : ZFSet.{0}} : D.HS (D.actName π σ) ↔ D.HS σ :=
  ⟨fun h ↦ by simpa using D.hs_actName π⁻¹ h, D.hs_actName π⟩

/-! ### A rank bound for names -/

theorem rank_pair_le (a b : ZFSet.{0}) :
    ZFSet.rank (ZFSet.pair a b) ≤ max (ZFSet.rank a) (ZFSet.rank b) + 2 := by
  have h1 (x : Ordinal.{0}) : x + 1 + 1 = x + 2 := by rw [add_assoc, one_add_one_eq_two]
  rw [ZFSet.pair, ZFSet.rank_pair, ZFSet.rank_singleton, ZFSet.rank_pair]
  simp only [Order.succ_eq_add_one, max_add_add_right, h1]
  rw [max_eq_right (le_max_left _ _)]

/-- **Rank bound**: the von Neumann rank of a name is at most `rank P + 3 · nrk σ`. -/
theorem rank_le_of_isName {σ : ZFSet.{0}} (hσ : D.IsName σ) :
    ZFSet.rank σ ≤ ZFSet.rank D.P + 3 * nrk σ := by
  revert hσ
  induction σ using transGen_induction
  rename_i σ ih
  intro hσ
  rw [ZFSet.rank_le_iff]
  intro x hx
  obtain ⟨τ, p, rfl, hp, hτ⟩ := (D.isName_iff σ).1 hσ x hx
  have h1 := ih τ (transGen_of_pair_mem hx) hτ
  have h2 : ZFSet.rank p < ZFSet.rank D.P := ZFSet.rank_lt_of_mem hp
  have h3 : Order.succ (nrk τ) ≤ nrk σ := Order.succ_le_of_lt (nrk_lt_of_pair_mem hx)
  calc ZFSet.rank (ZFSet.pair τ p) ≤ max (ZFSet.rank τ) (ZFSet.rank p) + 2 := rank_pair_le _ _
    _ ≤ ZFSet.rank D.P + 3 * nrk τ + 2 :=
        by gcongr; exact max_le h1 (h2.le.trans le_self_add)
    _ < ZFSet.rank D.P + 3 * nrk τ + 3 := by gcongr; norm_num
    _ = ZFSet.rank D.P + 3 * Order.succ (nrk τ) := by rw [Ordinal.mul_succ, add_assoc]
    _ ≤ ZFSet.rank D.P + 3 * nrk σ := by gcongr

/-! ### The reservoir -/

variable (D) in
/-- **The reservoir** `resv ρ = {σ : σ an HS name, nrk σ < nrk ρ}` (a set: `mem_resv`). -/
noncomputable def resv (ρ : ZFSet.{0}) : ZFSet.{0} :=
  (ZFSet.vonNeumann (ZFSet.rank D.P + 3 * nrk ρ)).sep fun σ ↦
    D.IsName σ ∧ D.HS σ ∧ nrk σ < nrk ρ

theorem mem_resv {ρ σ : ZFSet.{0}} :
    σ ∈ D.resv ρ ↔ D.IsName σ ∧ D.HS σ ∧ nrk σ < nrk ρ := by
  rw [resv, ZFSet.mem_sep, ZFSet.mem_vonNeumann]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨(rank_le_of_isName h.1).trans_lt ?_, h⟩⟩
  gcongr
  exact h.2.2

/-- **The reservoir is invariant**: `π • σ ∈ resv ρ ↔ σ ∈ resv ρ`, for every `π`. -/
theorem actName_mem_resv_iff (π : 𝒢) {ρ σ : ZFSet.{0}} :
    D.actName π σ ∈ D.resv ρ ↔ σ ∈ D.resv ρ := by
  rw [mem_resv, mem_resv, isName_actName_iff, hs_actName_iff, nrk_actName]

/-- An element of a pair of an HS name is in the reservoir of that name. -/
theorem mem_resv_of_pair_mem {ρ a s : ZFSet.{0}} (hρ : D.IsName ρ) (hρ' : D.HS ρ)
    (h : ZFSet.pair a s ∈ ρ) : a ∈ D.resv ρ :=
  mem_resv.2 ⟨(((D.isName_iff' ρ).1 hρ).2 a s h).2, ((D.hs_iff ρ).1 hρ').2 a s h,
    nrk_lt_of_pair_mem h⟩

/-! ### Formulas for the new symbols -/

variable (D) in
/-- `nrk x < nrk y` (the symbol `nrkLt`). -/
def nrkLtAt (x y : String) : (Lset.sum (Lfrc D)).Formula String :=
  Relations.formula₂ (Sum.inr D.rNrkLt) (Term.var x) (Term.var y)

variable (D) in
/-- Every `π ∈ D.sgOf e` fixes `x` (the symbol `stab`). -/
def stabAt (e x : String) : (Lset.sum (Lfrc D)).Formula String :=
  Relations.formula₂ (Sum.inr D.rStab) (Term.var e) (Term.var x)

@[simp]
theorem realize_nrkLtAt (x y : String) (v : String → ZFSet.{0}) :
    (nrkLtAt D x y).Realize v ↔ nrk (v x) < nrk (v y) := by
  simp [nrkLtAt, Formula.Realize, Relations.formula₂, Relations.formula,
    Relations.boundedFormula, BoundedFormula.Realize]

@[simp]
theorem realize_stabAt (e x : String) (v : String → ZFSet.{0}) :
    (stabAt D e x).Realize v ↔ ∀ π ∈ D.sgOf (v e), D.actName π (v x) = v x := by
  simp [stabAt, Formula.Realize, Relations.formula₂, Relations.formula,
    Relations.boundedFormula, BoundedFormula.Realize]

/-! ### Hull membership -/

section HullMem

variable (S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0})

variable (D) in
/-- `∀ x, x ∈ y ↔ IsName x ∧ HS x ∧ nrk x < nrk t`, i.e. `y = resv t`. -/
def resvF : (Lset.sum (Lfrc D)).Formula String :=
  allF "x" ((memF "x" "y").iff (isNameAt D "x" ⊓ (hsAt D "x" ⊓ nrkLtAt D "x" "t")))

/-- **The reservoir of a hull element lies in the hull.** -/
theorem resv_mem_hull {ρ : ZFSet.{0}} (hρ : ρ ∈ S) : D.resv ρ ∈ S := by
  have key : ∀ c : ZFSet.{0},
      (resvF D).Realize
        (Function.update (Subtype.val ∘ fun _ : String ↦ (⟨ρ, hρ⟩ : S)) "y" c) ↔
        c = D.resv ρ := fun c ↦ by
    simp only [resvF, realize_allF, Formula.realize_iff, Formula.realize_inf, realize_memF,
      realize_isNameAt, realize_hsAt, realize_nrkLtAt, Function.update_self, ne_eq,
      String.reduceEq, not_false_eq_true, Function.update_of_ne, Function.comp_apply]
    rw [ZFSet.ext_iff]
    simp only [mem_resv]
  obtain ⟨b, hb⟩ := Hull.exists_mem_of_realize S (resvF D) "y" _ ⟨_, (key _).2 rfl⟩
  exact (key _).1 hb ▸ b.2

end HullMem

/-! ### Names literally fixed by a coded subgroup -/

variable (D) in
/-- The names in `resv ρ` fixed by every `π ∈ D.sgOf e`. -/
noncomputable def fixedSet (e ρ : ZFSet.{0}) : ZFSet.{0} :=
  (D.resv ρ).sep fun σ ↦ ∀ π ∈ D.sgOf e, D.actName π σ = σ

theorem mem_fixedSet {e ρ σ : ZFSet.{0}} :
    σ ∈ D.fixedSet e ρ ↔ σ ∈ D.resv ρ ∧ ∀ π ∈ D.sgOf e, D.actName π σ = σ := by
  rw [fixedSet, ZFSet.mem_sep]

/-- `fixedSet e ρ ∈ S` for `e, ρ ∈ S` (symbol `stab`). -/
theorem fixedSet_mem_hull (S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0})
    {e ρ : ZFSet.{0}} (he : e ∈ S) (hρ : ρ ∈ S) : D.fixedSet e ρ ∈ S := by
  have h := sep_mem_hull S (stabAt D "e" "x")
    (Function.update (fun _ ↦ ⟨e, he⟩) "A" ⟨_, resv_mem_hull S hρ⟩)
    (fun σ ↦ ∀ π ∈ D.sgOf e, D.actName π σ = σ) fun a b ↦ by
      simp [Function.update_of_ne]
  simpa [fixedSet] using h

variable (D) in
/-- **The fixed-names name** `oneName (fixedSet e ρ)`. -/
noncomputable def fixedName (e ρ : ZFSet.{0}) : ZFSet.{0} := D.oneName (D.fixedSet e ρ)

theorem isName_fixedName (e ρ : ZFSet.{0}) : D.IsName (D.fixedName e ρ) :=
  isName_oneName fun _ h ↦ (mem_resv.1 (mem_fixedSet.1 h).1).1

/-- **`fixedName e ρ` is literally fixed by every `π ∈ D.sgOf e`.** -/
theorem le_sym_fixedName (e ρ : ZFSet.{0}) : D.sgOf e ≤ D.sym (D.fixedName e ρ) :=
  le_sym_oneName _ fun π hπ _ ha ↦ by
    rwa [(mem_fixedSet.1 ha).2 π hπ]

theorem hs_fixedName {e : ZFSet.{0}} (he : D.sgOf e ∈ D.F) (ρ : ZFSet.{0}) :
    D.HS (D.fixedName e ρ) :=
  hs_oneName (fun _ h ↦ (mem_resv.1 (mem_fixedSet.1 h).1).2.1) _ he fun π hπ _ ha ↦ by
    rwa [(mem_fixedSet.1 ha).2 π hπ]

theorem fixedName_mem_hull (S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0})
    {e ρ : ZFSet.{0}} (he : e ∈ S) (hρ : ρ ∈ S) : D.fixedName e ρ ∈ S :=
  oneName_mem_hull S (fixedSet_mem_hull S he hρ)

/-- **The value of the fixed-names name**: the values of the names in `S ∩ fixedSet e ρ`. -/
theorem mem_val_fixedName {S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0}}
    [Countable S] {G : Set (Hull.Model S)} (hG : IsGenericM S G) {e ρ : ZFSet.{0}}
    (he : e ∈ S) (hρ : ρ ∈ S) (z : ZFSet.{0}) :
    z ∈ val (GzOf S G) (coll S ⟨D.fixedName e ρ, fixedName_mem_hull S he hρ⟩).1 ↔
      ∃ σ : S, σ.1 ∈ D.fixedSet e ρ ∧ z = val (GzOf S G) (coll S σ).1 := by
  rw [mem_val_coll S (isName_fixedName e ρ)]
  constructor
  · rintro ⟨σ, s, hσs, -, rfl⟩
    obtain ⟨a, ha, he'⟩ := mem_oneName.1 hσs
    obtain ⟨rfl, -⟩ := ZFSet.pair_inj.1 he'
    exact ⟨σ, ha, rfl⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨σ, ⟨D.one, one_mem_hull S⟩, pair_mem_oneName hσ, Gp_one hG, rfl⟩

end SymForcingData

end OnbCohen.Forcing
