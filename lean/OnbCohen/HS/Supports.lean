import OnbCohen.HS.NotAC

/-!
# Supports of the elements of `N` (Push H1d, checkpoint 1)

Design `hs-design.md` §1 ("x has support e") and §4, L6 part 1.

## Main definitions
* `HasSupp S G e x`: `x ∈ N` has support `e : Set Label`: some HS name `σ ∈ S` with
  `(coll σ)^G = x` is fixed by `fix e`.

## Main results
* `HasSupp.mem`, `HasSupp.mono` (**L6, part 1**: supports can be enlarged).
* `exists_finset_fix_le_sym`: an HS name of the hull is fixed by `fix E` for a **finite** set
  `E` of labels **whose stages are all in `S`**. The V-statement "some `x` is enumerated by a
  functional set `f` on the natural number `m` and has `stab x σ`" is reflected into `S` by
  Tarski–Vaught (`finSuppF`, built from `ctblF` and the symbol `stab`), first `x`, then `f`;
  the number `m` is a parameter (every natural number is in `S`). Then `x ⊆ S` (`app_mem_hull`)
  and `x` is finite, so `E = {ℓ | labZ ℓ ∈ x}` is finite with stages in `S`, and
  `hsSg x = fix E`.
* `exists_hasSupp_finset`: every `x ∈ N` has such a finite support.
* `hasSupp_gVal`, `hasSupp_AVal`, `hasSupp_CVal`, `hasSupp_famVal`.
* `HasSupp.exists_lowFix`, `exists_stage_bound`: relation to `LowFix`, and a stage of `S` above
  a finite set of labels with stages in `S`.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Forcing.Named OnbCohen.Cohen

/-! ### Finite supports in the hull -/

section FiniteSupport

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}}

/-- "`x` codes a subgroup fixing `s`, and `x` is enumerated by a functional set of pairs on
`w`" (free variables `"x"`, `"s"`, `"w"`). -/
noncomputable def finSuppF : (Lset.sum (Lfrc hsData)).Formula String :=
  stabAt hsData "x" "s" ⊓ exF "f" (ctblF hsData)

theorem realize_finSuppF (v : String → ZFSet.{0}) :
    finSuppF.Realize v ↔ (∀ π ∈ hsData.sgOf (v "x"), hsData.actName π (v "s") = v "s") ∧
      ∃ f : ZFSet.{0}, (∀ y ∈ v "x", ∃ n ∈ v "w", ZFSet.pair n y ∈ f) ∧
        ∀ n y z, ZFSet.pair n y ∈ f → ZFSet.pair n z ∈ f → y = z := by
  simp only [finSuppF, Formula.realize_inf, realize_exF, realize_stabAt, realize_ctblF,
    Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne]

/-- A set enumerated by a functional set of pairs on a natural number is finite. -/
theorem finite_of_enum {x f : ZFSet.{0}} {m : ℕ}
    (h1 : ∀ y ∈ x, ∃ n ∈ natZ m, ZFSet.pair n y ∈ f)
    (h2 : ∀ n y z, ZFSet.pair n y ∈ f → ZFSet.pair n z ∈ f → y = z) : x.toSet.Finite := by
  classical
  let g : ℕ → ZFSet.{0} := fun j ↦
    if h : ∃ y, ZFSet.pair (natZ j) y ∈ f then h.choose else ∅
  refine ((Finset.range m).finite_toSet.image g).subset fun y hy ↦ ?_
  obtain ⟨n, hn, hny⟩ := h1 y hy
  obtain ⟨j, hj, rfl⟩ := mem_natZ_iff.1 hn
  refine ⟨j, by simpa using hj, ?_⟩
  have h : ∃ y, ZFSet.pair (natZ j) y ∈ f := ⟨y, hny⟩
  simp only [g, h, ↓reduceDIte]
  exact h2 _ _ _ h.choose_spec hny

/-- **An HS name of the hull has a finite support whose stages are all in the hull.** -/
theorem exists_finset_fix_le_sym (σ : S) (hσ : hsData.HS σ.1) :
    ∃ E : Finset Label, (∀ ℓ ∈ E, StIn S ℓ.1) ∧ fix (E : Set Label) ≤ hsData.sym σ.1 := by
  classical
  obtain ⟨E₀, hE₀⟩ := mem_hsData_F.1 ((hsData.hs_iff _).1 hσ).1
  let m := Fintype.card E₀
  let vx : String → S := fun s ↦ if s = "s" then σ else ⟨natZ m, Hull.natZ_mem S m⟩
  obtain ⟨x, hx⟩ := Hull.exists_mem_of_realize S finSuppF "x" vx
    ⟨labsetZ E₀, by
      rw [realize_finSuppF]
      simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
        Function.update_of_ne, Function.comp_apply, ↓reduceIte, vx]
      refine ⟨fun π hπ ↦ ?_, ?_⟩
      · rw [hsData_sgOf_labsetZ] at hπ
        exact (hsData.mem_sym π _).1 (hE₀ hπ)
      · let en := Fintype.equivFin E₀
        refine ⟨ZFSet.range fun i : Fin m ↦ ZFSet.pair (natZ i) (labZ (en.symm i).1),
          fun y hy ↦ ?_, ?_⟩
        · obtain ⟨ℓ, hℓ, rfl⟩ := mem_labsetZ.1 hy
          refine ⟨natZ (en ⟨ℓ, hℓ⟩), mem_natZ_iff.2 ⟨_, (en ⟨ℓ, hℓ⟩).2, rfl⟩, ?_⟩
          rw [ZFSet.mem_range]
          exact ⟨en ⟨ℓ, hℓ⟩, by rw [Equiv.symm_apply_apply]⟩
        · intro n y z hy hz
          rw [ZFSet.mem_range] at hy hz
          obtain ⟨i, hi⟩ := hy
          obtain ⟨j, hj⟩ := hz
          rw [ZFSet.pair_inj] at hi hj
          have hij : i = j := Fin.ext (natZ_injective (hi.1.trans hj.1.symm))
          rw [← hi.2, ← hj.2, hij]⟩
  rw [realize_finSuppF] at hx
  simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
    Function.update_of_ne, Function.comp_apply, ↓reduceIte, vx] at hx
  obtain ⟨hstab, hex⟩ := hx
  obtain ⟨f, hf⟩ := Hull.exists_mem_of_realize S (ctblF hsData) "f"
    (fun s ↦ if s = "x" then x else ⟨natZ m, Hull.natZ_mem S m⟩)
    (by
      obtain ⟨f, hf⟩ := hex
      refine ⟨f, ?_⟩
      rw [realize_ctblF]
      simpa only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
        Function.update_of_ne, Function.comp_apply, ↓reduceIte] using hf)
  rw [realize_ctblF] at hf
  simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
    Function.update_of_ne, Function.comp_apply, ↓reduceIte] at hf
  have hxS : ∀ y ∈ x.1, y ∈ S := by
    intro y hy
    obtain ⟨n, hn, hny⟩ := hf.1 y hy
    obtain ⟨j, -, rfl⟩ := mem_natZ_iff.1 hn
    exact app_mem_hull S f.2 (Hull.natZ_mem S j) hny fun b' hb' ↦ hf.2 _ _ _ hb' hny
  have hfin : {ℓ : Label | labZ ℓ ∈ x.1}.Finite :=
    (finite_of_enum hf.1 hf.2).preimage labZ_injective.injOn
  refine ⟨hfin.toFinset, fun ℓ hℓ ↦ ?_, fun π hπ ↦ (hsData.mem_sym π _).2 (hstab π ?_)⟩
  · exact stIn_of_labZ_mem (hxS _ (hfin.mem_toFinset.1 hℓ))
  · rw [hsData_sgOf, hsSg_eq_fix (E := (hfin.toFinset : Set Label)) fun ℓ ↦ by simp]
    exact hπ

/-- A stage of the hull above finitely many labels with stages in the hull. -/
theorem exists_stage_bound (E : Finset Label)
    (hE : ∀ ℓ ∈ E, StIn S ℓ.1) : ∃ α, StIn S α ∧ ∀ ℓ ∈ E, ℓ.1 ≤ α := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨⊥, stIn_bot S, by simp⟩
  | insert ℓ E _ ih =>
    obtain ⟨α, hα, hle⟩ := ih fun ℓ' h ↦ hE ℓ' (Finset.mem_insert_of_mem h)
    rcases le_total ℓ.1 α with h | h
    · refine ⟨α, hα, fun ℓ' hℓ' ↦ ?_⟩
      rcases Finset.mem_insert.1 hℓ' with rfl | h'
      · exact h
      · exact hle _ h'
    · refine ⟨ℓ.1, hE ℓ (Finset.mem_insert_self _ _), fun ℓ' hℓ' ↦ ?_⟩
      rcases Finset.mem_insert.1 hℓ' with rfl | h'
      · exact le_rfl
      · exact (hle _ h').trans h

/-- **Finite supports below a stage.** An HS name of the hull with a support below `α` has a
finite support below `α` whose stages are all in the hull. -/
theorem exists_finset_fix_le_sym_of_lowFix (σ : S) (hσ : hsData.HS σ.1) {α : Stage}
    (h : LowFix α σ.1) :
    ∃ E : Finset Label, (∀ ℓ ∈ E, StIn S ℓ.1) ∧ (∀ ℓ ∈ E, ℓ.1 < α) ∧
      fix (E : Set Label) ≤ hsData.sym σ.1 := by
  classical
  obtain ⟨E₀, hE₀S, hE₀⟩ := exists_finset_fix_le_sym σ hσ
  refine ⟨E₀.filter fun ℓ ↦ ℓ.1 < α, fun ℓ hℓ ↦ hE₀S ℓ (Finset.mem_filter.1 hℓ).1,
    fun ℓ hℓ ↦ (Finset.mem_filter.1 hℓ).2, fun π hπ ↦ ?_⟩
  have heq : π = (fun β ↦ if β < α then π β else 1) * fun β ↦ if β < α then 1 else π β := by
    funext β
    change π β = (if β < α then π β else 1) * (if β < α then 1 else π β)
    by_cases hβ : β < α <;> simp [hβ]
  have h1 : (fun β ↦ if β < α then π β else 1 : HPerm) ∈ fix (E₀ : Set Label) := by
    rw [mem_fix']
    intro β n hβn
    by_cases hβ : β < α
    · simp only [hβ, ↓reduceIte]
      exact mem_fix'.1 hπ β n
        (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_coe.1 hβn, hβ⟩))
    · simp only [hβ, ↓reduceIte]
      rfl
  have h2 : (fun β ↦ if β < α then 1 else π β : HPerm) ∈ fix (lowLabels α) := by
    rw [mem_fix']
    intro β n hβn
    simp only [show β < α from hβn, ↓reduceIte]
    rfl
  rw [heq]
  exact mul_mem (hE₀ h1) (h h2)

end FiniteSupport

/-! ### The support predicate -/

section HasSupp

variable (S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}) [Countable S]
  (G : Set (Hull.Model S))

/-- **`x` has support `e`**: some HS name `σ` of the hull with `(coll σ)^G = x` is fixed by
`fix e`. -/
def HasSupp (e : Set Label) (x : ZFSet.{0}) : Prop :=
  ∃ σ : S, hsData.IsName σ.1 ∧ hsData.HS σ.1 ∧ val (GzOf S G) (coll S σ).1 = x ∧
    fix e ≤ hsData.sym σ.1

variable {S G}

theorem HasSupp.mem {e : Set Label} {x : ZFSet.{0}} (h : HasSupp S G e x) :
    x ∈ modelNOf S G := by
  obtain ⟨σ, h1, h2, rfl, -⟩ := h
  exact val_coll_mem_modelNOf h1 h2

/-- **L6, part 1: supports can be enlarged.** -/
theorem HasSupp.mono {e e' : Set Label} {x : ZFSet.{0}} (h : HasSupp S G e x) (hee' : e ⊆ e') :
    HasSupp S G e' x := by
  obtain ⟨σ, h1, h2, h3, h4⟩ := h
  exact ⟨σ, h1, h2, h3, (fix_anti hee').trans h4⟩

/-- A support below `α` gives a name with `LowFix α`. -/
theorem HasSupp.exists_lowFix {e : Set Label} {x : ZFSet.{0}} (h : HasSupp S G e x)
    {α : Stage} (he : ∀ ℓ ∈ e, ℓ.1 < α) :
    ∃ σ : S, hsData.IsName σ.1 ∧ hsData.HS σ.1 ∧ val (GzOf S G) (coll S σ).1 = x ∧
      LowFix α σ.1 := by
  obtain ⟨σ, h1, h2, h3, h4⟩ := h
  exact ⟨σ, h1, h2, h3, lowFix_of_fix_le he h4⟩

/-- A name with `LowFix α` gives the (infinite) support `lowLabels α`. -/
theorem hasSupp_lowLabels {σ : S} (h1 : hsData.IsName σ.1) (h2 : hsData.HS σ.1) {α : Stage}
    (h : LowFix α σ.1) : HasSupp S G (lowLabels α) (val (GzOf S G) (coll S σ).1) :=
  ⟨σ, h1, h2, rfl, h⟩

/-- **Every element of `N` has a finite support whose stages are all in the hull.** -/
theorem exists_hasSupp_finset {x : ZFSet.{0}} (hx : x ∈ modelNOf S G) :
    ∃ E : Finset Label, (∀ ℓ ∈ E, StIn S ℓ.1) ∧ HasSupp S G (E : Set Label) x := by
  obtain ⟨σ, h1, h2, h3⟩ := mem_modelNOf.1 hx
  obtain ⟨E, hE, hfix⟩ := exists_finset_fix_le_sym σ h2
  exact ⟨E, hE, σ, h1, h2, h3, hfix⟩

/-- `x ∈ N` iff `x` has some support. -/
theorem mem_modelNOf_iff_hasSupp {x : ZFSet.{0}} :
    x ∈ modelNOf S G ↔ ∃ e : Set Label, HasSupp S G e x :=
  ⟨fun h ↦ let ⟨E, _, hE⟩ := exists_hasSupp_finset h; ⟨E, hE⟩, fun ⟨_, h⟩ ↦ h.mem⟩

variable (hS : HSHull S) (hG : IsGenericM S G)
include hS hG

/-- `g_ℓ` has support `{ℓ}`. -/
theorem hasSupp_gVal {ℓ : Label} (h : StIn S ℓ.1) : HasSupp S G {ℓ} (gVal S G ℓ) :=
  ⟨⟨gName ℓ, gName_mem_hull hS h⟩, isName_gName ℓ, hs_gName ℓ, val_coll_gName hS hG ℓ h,
    fix_le_sym_gName ℓ⟩

/-- `A_δ` has empty support. -/
theorem hasSupp_AVal {δ : Stage} (h : StIn S δ) : HasSupp S G ∅ (AVal S G δ) :=
  ⟨⟨bigA δ, (bigA_mem_hull_iff hS).2 h⟩, isName_bigA δ, hs_bigA δ, val_coll_bigA hS hG h,
    by rw [sym_bigA]; exact le_top⟩

/-- `C_β` has empty support. -/
theorem hasSupp_CVal {β : Stage} (h : StIn S β) : HasSupp S G ∅ (CVal S G β) :=
  ⟨⟨bigC β, (bigC_mem_hull_iff hS).2 h⟩, isName_bigC β, hs_bigC β, val_coll_bigC hS hG h,
    by rw [sym_bigC]; exact le_top⟩

/-- The family `{C_β}` has empty support. -/
theorem hasSupp_famVal : HasSupp S G ∅ (famVal S G) :=
  ⟨⟨famC, hS.famC_mem⟩, isName_famC, hs_famC, val_coll_famC hS hG,
    by rw [sym_famC]; exact le_top⟩

end HasSupp

end OnbCohen.HS
