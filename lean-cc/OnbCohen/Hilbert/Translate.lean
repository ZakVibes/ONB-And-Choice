import OnbCohen.Interface
import OnbCohen.Hilbert.StmtFormulas
import OnbCohen.Hilbert.Completion
import OnbCohen.Hilbert.Sanity

/-!
# Translation of Stage 1's `Stmt` into `Lset`-formulas and decoding lemma (Stage 4, Push 24)

Design `stage4-design.md` §4 (rows `Forces`, `truth`, `exists_forces`), §5 (Push 24), §7 A7,
and audit O13 §8 (B3). Everything here is about an **arbitrary transitive** `N : ZFSet.{0}` with
real membership (`setStr N`), no forcing.

## Translation shape
For `φ : Stmt VN SN`:
* `Slot VN SN`: `.space`, `.param z`, `.vec x`, `.set L`.
* `trParams φ : List ZFSet.{0}`: V-set parameter codes (`ratZ c`, `cpxRatCut q 0`,
  `ratCut (ε ^ 2)`).
* `trNames φ : List (VN ⊕ SN)`: every name occurrence in `φ`.
* `trArgs φ : List (Slot VN SN)`: slot `0` is `.space` (`h`), followed by `(trParams φ).map .param`,
  then `(trNames φ).map (Sum.elim .vec .set)`.
* `tr φ : Lset.BoundedFormula Empty (trArgs φ).length`: the deep `Lset`-formula translating `φ`,
  directly usable with `truth_lemma` (`xs : Fin n → S`) in Push 26.

## Main results
* **Decoding lemma** (`realize_tr`, `realize_tr_evalArgs`):
  `(tr φ).Realize default xs ↔ φ.Holds (vvalOf hh valV) (svalOf hh valS)`.
* **Action compatibility** (`trArgs_smul`, `trArgs_length_smul`, `tr_smul_cast`): for Push 26 F1.
* **Seed obligation** (`StmtParams`, `StmtParamsIn`, `countable_stmtParams`,
  `trParams_subset_stmtParams`, `ratZ_mem_hull`, `stmtParams_subset_hull`, `collapse_stmtParams`,
  `stmtParamsIn_of_hasGaussRat`).
* **Sanity checks** (`sanity_stmt_pos_realize`, `sanity_stmt_neg_not_realize`) on the 1-dim space.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen

/-! ### Translation `Stmt.tr` and argument slots `Stmt.trArgs` -/

/-- Argument slot for the `Lset`-translation of a `Stmt VN SN`:
slot `0` is `.space` (`h`), then V-set parameters `.param z`, then names `.vec x` / `.set L`. -/
inductive Slot (VN SN : Type*) where
  | space
  | param (z : ZFSet.{0})
  | vec (x : VN)
  | set (L : SN)

namespace Slot

/-- Evaluate a slot to a `ZFSet` given the space `h` and raw name valuations `valV`, `valS`. -/
def eval {VN SN : Type*} (h : ZFSet.{0}) (valV : VN → ZFSet.{0}) (valS : SN → ZFSet.{0}) :
    Slot VN SN → ZFSet.{0}
  | .space => h
  | .param z => z
  | .vec x => valV x
  | .set L => valS L

/-- Permutation action on slots: `space` and V-set `param`s are fixed; names are moved. -/
def smul {VN SN : Type*} [MulAction (Perm ℕ) VN] [MulAction (Perm ℕ) SN] (π : Perm ℕ) :
    Slot VN SN → Slot VN SN
  | .space => .space
  | .param z => .param z
  | .vec x => .vec (π • x)
  | .set L => .set (π • L)

end Slot

/-- V-set parameter codes occurring in the translation of `φ : Stmt VN SN`. -/
noncomputable def trParams {VN SN : Type*} : Stmt VN SN → List ZFSet.{0}
  | .inH _ => []
  | .orth _ _ => [cpxRatCut 0 0]
  | .reIpGt _ _ c => [ratZ c]
  | .normCombLt l ε =>
      if 0 < ε then ratCut (ε ^ 2) :: l.map (fun t ↦ cpxRatCut t.1 0) else []
  | .and φ ψ => trParams φ ++ trParams ψ

/-- Name occurrences (`VN ⊕ SN`) in `φ : Stmt VN SN`. -/
def trNames {VN SN : Type*} : Stmt VN SN → List (VN ⊕ SN)
  | .inH x => [Sum.inl x]
  | .orth x L => [Sum.inl x, Sum.inr L]
  | .reIpGt x y _ => [Sum.inl x, Sum.inl y]
  | .normCombLt l _ => l.map (fun t ↦ Sum.inl t.2)
  | .and φ ψ => trNames φ ++ trNames ψ

/-- Ordered list of argument slots for `tr φ`:
slot `0` is `.space`, then parameter slots (`trParams φ`), then name slots (`trNames φ`). -/
noncomputable def trArgs {VN SN : Type*} (φ : Stmt VN SN) : List (Slot VN SN) :=
  Slot.space :: ((trParams φ).map Slot.param ++ (trNames φ).map (Sum.elim Slot.vec Slot.set))

theorem trArgs_length {VN SN : Type*} (φ : Stmt VN SN) :
    (trArgs φ).length = 1 + (trParams φ).length + (trNames φ).length := by
  simp only [trArgs, List.length_cons, List.length_append, List.length_map]
  omega

theorem trArgs_length_normCombLt_pos {VN SN : Type*} (l : List (ℚ × VN)) {ε : ℚ} (hε : 0 < ε) :
    (trArgs (.normCombLt l ε : Stmt VN SN)).length = 2 * l.length + 2 := by
  simp [trArgs, trParams, trNames, hε]
  omega

/-- Reindexing map from `trArgs φ` into `trArgs (.and φ ψ)`. -/
noncomputable def andLeft {VN SN : Type*} (φ ψ : Stmt VN SN) :
    Fin (trArgs φ).length → Fin (trArgs (.and φ ψ)).length := fun i ↦
  ⟨if i.1 = 0 then 0
   else if i.1 ≤ (trParams φ).length then i.1
   else i.1 + (trParams ψ).length, by
    have hi : i.1 < 1 + (trParams φ).length + (trNames φ).length := (trArgs_length φ) ▸ i.2
    rw [trArgs_length (.and φ ψ)]
    simp only [trParams, trNames, List.length_append]
    split_ifs <;> omega⟩

/-- Reindexing map from `trArgs ψ` into `trArgs (.and φ ψ)`. -/
noncomputable def andRight {VN SN : Type*} (φ ψ : Stmt VN SN) :
    Fin (trArgs ψ).length → Fin (trArgs (.and φ ψ)).length := fun i ↦
  ⟨if i.1 = 0 then 0
   else if i.1 ≤ (trParams ψ).length then i.1 + (trParams φ).length
   else i.1 + (trParams φ).length + (trNames φ).length, by
    have hi : i.1 < 1 + (trParams ψ).length + (trNames ψ).length := (trArgs_length ψ) ▸ i.2
    rw [trArgs_length (.and φ ψ)]
    simp only [trParams, trNames, List.length_append]
    split_ifs <;> omega⟩

/-- **Translation of `Stmt VN SN` into deep `Lset`-formulas**, with variables indexed by
`Fin (trArgs φ).length` (directly compatible with `truth_lemma`). -/
noncomputable def tr {VN SN : Type*} :
    (φ : Stmt VN SN) → Lset.BoundedFormula Empty (trArgs φ).length
  | .inH _ => inXBF
  | .orth _ _ => orthBF
  | .reIpGt _ _ _ => reIpGtBF
  | .normCombLt l ε =>
      if hε : 0 < ε then
        reindex (normCombLtPosBF l.length) (Fin.cast (trArgs_length_normCombLt_pos l hε).symm)
      else ⊥
  | .and φ ψ => reindex (tr φ) (andLeft φ ψ) ⊓ reindex (tr ψ) (andRight φ ψ)

/-! ### Slot-indexing lemmas for `trArgs`, `andLeft`, and `andRight` -/

private lemma trArgs_getElem_eq {VN SN : Type*} (φ : Stmt VN SN) (m : ℕ)
    (hm : m < (trArgs φ).length) :
    (trArgs φ)[m] =
      if h0 : m = 0 then Slot.space
      else if hp : m ≤ (trParams φ).length then
        Slot.param ((trParams φ)[m - 1]'(by omega))
      else
        Sum.elim Slot.vec Slot.set
          ((trNames φ)[m - 1 - (trParams φ).length]'(by
            have := (trArgs_length φ) ▸ hm; omega)) := by
  by_cases h0 : m = 0
  · subst h0; rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0
    simp only [trArgs, List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.succ_sub_one]
    by_cases hp : k + 1 ≤ (trParams φ).length
    · simp only [hp, ↓reduceDIte]
      rw [List.getElem_append_left (by simp; omega), List.getElem_map]
    · simp only [hp, ↓reduceDIte]
      rw [List.getElem_append_right (by simp; omega), List.getElem_map]
      simp only [List.length_map]

theorem trArgs_get_andLeft {VN SN : Type*} (φ ψ : Stmt VN SN) (i : Fin (trArgs φ).length) :
    (trArgs (.and φ ψ)).get (andLeft φ ψ i) = (trArgs φ).get i := by
  simp only [List.get_eq_getElem]
  rw [trArgs_getElem_eq (.and φ ψ), trArgs_getElem_eq φ]
  have hi : i.1 < 1 + (trParams φ).length + (trNames φ).length := (trArgs_length φ) ▸ i.2
  by_cases h0 : i.1 = 0
  · simp [andLeft, h0]
  · by_cases hp : i.1 ≤ (trParams φ).length
    · have hp' : i.1 ≤ (trParams (.and φ ψ)).length := by
        simp only [trParams, List.length_append]; omega
      simp only [andLeft, h0, hp, hp', ↓reduceIte, ↓reduceDIte]
      congr 1
      simp only [trParams]
      exact List.getElem_append_left (by omega)
    · have hne : ¬ (i.1 + (trParams ψ).length = 0) := by omega
      have hnp : ¬ (i.1 + (trParams ψ).length ≤ (trParams (.and φ ψ)).length) := by
        simp only [trParams, List.length_append]; omega
      simp only [andLeft, h0, hp, hne, hnp, ↓reduceIte, ↓reduceDIte]
      congr 1
      simp only [trParams, trNames, List.length_append]
      rw [List.getElem_append_left (by omega)]
      congr 1; omega

theorem trArgs_get_andRight {VN SN : Type*} (φ ψ : Stmt VN SN) (i : Fin (trArgs ψ).length) :
    (trArgs (.and φ ψ)).get (andRight φ ψ i) = (trArgs ψ).get i := by
  simp only [List.get_eq_getElem]
  rw [trArgs_getElem_eq (.and φ ψ), trArgs_getElem_eq ψ]
  have hi : i.1 < 1 + (trParams ψ).length + (trNames ψ).length := (trArgs_length ψ) ▸ i.2
  by_cases h0 : i.1 = 0
  · simp [andRight, h0]
  · by_cases hp : i.1 ≤ (trParams ψ).length
    · have hne : ¬ (i.1 + (trParams φ).length = 0) := by omega
      have hp' : i.1 + (trParams φ).length ≤ (trParams (.and φ ψ)).length := by
        simp only [trParams, List.length_append]; omega
      simp only [andRight, h0, hp, hne, hp', ↓reduceIte, ↓reduceDIte]
      congr 1
      simp only [trParams]
      rw [List.getElem_append_right (by omega)]
      congr 1; omega
    · have hne : ¬ (i.1 + (trParams φ).length + (trNames φ).length = 0) := by omega
      have hnp :
          ¬ (i.1 + (trParams φ).length + (trNames φ).length ≤ (trParams (.and φ ψ)).length) := by
        simp only [trParams, List.length_append]; omega
      simp only [andRight, h0, hp, hne, hnp, ↓reduceIte, ↓reduceDIte]
      congr 1
      simp only [trParams, trNames, List.length_append]
      rw [List.getElem_append_right (by omega)]
      congr 1; omega

/-! ### Permutation action compatibility (for Push 26's F1 `forces_smul`) -/

section ActionCompat

variable {VN SN : Type*} [MulAction (Perm ℕ) VN] [MulAction (Perm ℕ) SN]

theorem trParams_smul (π : Perm ℕ) (φ : Stmt VN SN) : trParams (π • φ) = trParams φ := by
  induction φ with
  | inH _ => rfl
  | orth _ _ => rfl
  | reIpGt _ _ _ => rfl
  | normCombLt l ε => simp only [Stmt.smul_normCombLt, trParams, List.map_map]; rfl
  | and φ ψ ihφ ihψ => simp only [Stmt.smul_and, trParams, ihφ, ihψ]

theorem trNames_smul (π : Perm ℕ) (φ : Stmt VN SN) :
    trNames (π • φ) = (trNames φ).map (Sum.map (π • ·) (π • ·)) := by
  induction φ with
  | inH _ => rfl
  | orth _ _ => rfl
  | reIpGt _ _ _ => rfl
  | normCombLt l ε => simp only [Stmt.smul_normCombLt, trNames, List.map_map]; rfl
  | and φ ψ ihφ ihψ => simp only [Stmt.smul_and, trNames, ihφ, ihψ, List.map_append]

theorem trArgs_smul (π : Perm ℕ) (φ : Stmt VN SN) :
    trArgs (π • φ) = (trArgs φ).map (Slot.smul π) := by
  simp only [trArgs, trParams_smul, trNames_smul, List.map_cons, List.map_append, List.map_map]
  refine congrArg (Slot.space :: ·) (congrArg₂ (· ++ ·) ?_ ?_)
  · exact List.map_congr_left fun _ _ ↦ rfl
  · exact List.map_congr_left fun s _ ↦ by cases s <;> rfl

theorem trArgs_length_smul (π : Perm ℕ) (φ : Stmt VN SN) :
    (trArgs (π • φ)).length = (trArgs φ).length := by
  rw [trArgs_smul, List.length_map]

private lemma cast_reindex {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (f₁ : Lset.BoundedFormula Empty m₁) (f₂ : Lset.BoundedFormula Empty m₂)
    (hf : hm ▸ f₁ = f₂) (ρ₁ : Fin m₁ → Fin n₁) (ρ₂ : Fin m₂ → Fin n₂)
    (hρ : ∀ i, Fin.cast hn (ρ₁ i) = ρ₂ (Fin.cast hm i)) :
    hn ▸ reindex f₁ ρ₁ = reindex f₂ ρ₂ := by
  subst hm hn hf
  have : ρ₁ = ρ₂ := funext hρ
  rw [this]

private lemma cast_bot {n₁ n₂ : ℕ} (hn : n₁ = n₂) :
    hn ▸ (⊥ : Lset.BoundedFormula Empty n₁) = (⊥ : Lset.BoundedFormula Empty n₂) := by
  subst hn; rfl

private lemma cast_inf {n₁ n₂ : ℕ} (hn : n₁ = n₂) (a b : Lset.BoundedFormula Empty n₁) :
    hn ▸ (a ⊓ b) = (hn ▸ a) ⊓ (hn ▸ b) := by
  subst hn; rfl

private lemma normCombLtPosBF_cast {k₁ k₂ : ℕ} (hk : k₁ = k₂) :
    (congrArg (fun k ↦ 2 * k + 2) hk) ▸ normCombLtPosBF k₁ = normCombLtPosBF k₂ := by
  subst hk; rfl

/-- `tr (π • φ)` is literally the same formula as `tr φ`
(transported along `trArgs_length_smul`). -/
theorem tr_smul_cast (π : Perm ℕ) (φ : Stmt VN SN) :
    (trArgs_length_smul π φ) ▸ tr (π • φ) = tr φ := by
  induction φ with
  | inH _ => rfl
  | orth _ _ => rfl
  | reIpGt _ _ _ => rfl
  | normCombLt l ε =>
    by_cases hε : 0 < ε
    · simp only [Stmt.smul_normCombLt, tr, hε, ↓reduceDIte]
      have hk : (l.map fun t ↦ (t.1, π • t.2)).length = l.length := List.length_map _
      exact cast_reindex (congrArg (fun k ↦ 2 * k + 2) hk)
        (trArgs_length_smul π (.normCombLt l ε))
        _ _ (normCombLtPosBF_cast hk) _ _ fun i ↦ by ext; rfl
    · simp only [Stmt.smul_normCombLt, tr, hε, ↓reduceDIte]
      exact cast_bot (trArgs_length_smul π (.normCombLt l ε))
  | and φ ψ ihφ ihψ =>
    change (trArgs_length_smul π (.and φ ψ)) ▸
      (reindex (tr (π • φ)) (andLeft (π • φ) (π • ψ)) ⊓
       reindex (tr (π • ψ)) (andRight (π • φ) (π • ψ))) =
      reindex (tr φ) (andLeft φ ψ) ⊓ reindex (tr ψ) (andRight φ ψ)
    rw [cast_inf]
    congr 1
    · exact cast_reindex (trArgs_length_smul π φ) (trArgs_length_smul π (.and φ ψ))
        _ _ ihφ _ _ fun i ↦ by
          ext; simp only [Fin.val_cast, andLeft, trParams_smul]; rfl
    · exact cast_reindex (trArgs_length_smul π ψ) (trArgs_length_smul π (.and φ ψ))
        _ _ ihψ _ _ fun i ↦ by
          ext; simp only [Fin.val_cast, andRight, trParams_smul, trNames_smul, List.length_map]; rfl

end ActionCompat

/-! ### Seed obligation: `StmtParams` and `StmtParamsIn` -/

/-- Countable set of V-sets that can appear as parameter slots in `Stmt.tr φ`:
rational codes `ratZ q`, rational Dedekind cuts `ratCut q`, and Gaussian-rational codes
`cpxRatCut a b`. -/
noncomputable def StmtParams : Set ZFSet.{0} :=
  Set.range ratZ ∪ Set.range ratCut ∪ Set.range (fun p : ℚ × ℚ ↦ cpxRatCut p.1 p.2)

/-- `N` contains every V-set parameter code needed by `Stmt.tr`. -/
def StmtParamsIn (N : ZFSet.{0}) : Prop :=
  ∀ z ∈ StmtParams, z ∈ N

theorem countable_stmtParams : StmtParams.Countable :=
  ((Set.countable_range ratZ).union (Set.countable_range ratCut)).union
    (Set.countable_range fun p : ℚ × ℚ ↦ cpxRatCut p.1 p.2)

theorem trParams_subset_stmtParams {VN SN : Type*} (φ : Stmt VN SN) :
    ∀ z ∈ trParams φ, z ∈ StmtParams := by
  induction φ with
  | inH _ => intro _ h; exact nomatch h
  | orth _ _ =>
    intro z hz
    simp only [trParams, List.mem_singleton] at hz
    subst hz; exact Or.inr ⟨(0, 0), rfl⟩
  | reIpGt _ _ c =>
    intro z hz
    simp only [trParams, List.mem_singleton] at hz
    subst hz; exact Or.inl (Or.inl ⟨c, rfl⟩)
  | normCombLt l ε =>
    intro z hz
    by_cases hε : 0 < ε
    · simp only [trParams, hε, ↓reduceIte, List.mem_cons, List.mem_map] at hz
      rcases hz with rfl | ⟨t, _, rfl⟩
      · exact Or.inl (Or.inr ⟨ε ^ 2, rfl⟩)
      · exact Or.inr ⟨(t.1, 0), rfl⟩
    · simp only [trParams, hε, ↓reduceIte, List.not_mem_nil] at hz
  | and φ ψ ihφ ihψ =>
    intro z hz
    rcases List.mem_append.1 hz with h | h
    · exact ihφ z h
    · exact ihψ z h

/-- **HF parameters need no seed** (Push 19's `Hull.mem_of_isHF`): every rational code `ratZ q`
automatically lies in every elementary substructure `S ≼ V` and is fixed by its collapse. -/
theorem ratZ_mem_hull {L' : FirstOrder.Language.{0, 0}} [L'.Structure ZFSet.{0}]
    (S : (Lset.sum L').ElementarySubstructure ZFSet.{0}) (q : ℚ) : ratZ q ∈ S :=
  Hull.mem_of_isHF S (isHF_ratZ q)

theorem collapse_ratZ {L' : FirstOrder.Language.{0, 0}} [L'.Structure ZFSet.{0}]
    (S : (Lset.sum L').ElementarySubstructure ZFSet.{0}) [Small.{0} S] (q : ℚ) :
    Hull.collapse S ⟨ratZ q, ratZ_mem_hull S q⟩ = ratZ q :=
  Hull.collapse_isHF S (isHF_ratZ q)

/-- **Seed obligation for Push 26:** putting the countable set `Set.range ratCut` into the hull `S`
already puts all of `StmtParams` into `S` (`ratZ` is HF; `cpxRatCut` is a pair of `ratCut`s). -/
theorem stmtParams_subset_hull {L' : FirstOrder.Language.{0, 0}} [L'.Structure ZFSet.{0}]
    (S : (Lset.sum L').ElementarySubstructure ZFSet.{0})
    (hCut : ∀ q : ℚ, ratCut q ∈ S) : ∀ z ∈ StmtParams, z ∈ S := by
  rintro z ((⟨q, rfl⟩ | ⟨q, rfl⟩) | ⟨⟨a, b⟩, rfl⟩)
  · exact ratZ_mem_hull S q
  · exact hCut q
  · exact Hull.pair_mem S (hCut a) (hCut b)

/-- Under `∀ q, ratCut q ∈ S`, the Mostowski collapse fixes every element of `StmtParams`. -/
theorem collapse_stmtParams {L' : FirstOrder.Language.{0, 0}} [L'.Structure ZFSet.{0}]
    (S : (Lset.sum L').ElementarySubstructure ZFSet.{0}) [Small.{0} S]
    (hCut : ∀ q : ℚ, ratCut q ∈ S) :
    ∀ (z : ZFSet.{0}) (hz : z ∈ StmtParams),
      Hull.collapse S ⟨z, stmtParams_subset_hull S hCut z hz⟩ = z := by
  have hcoll_cut : ∀ q : ℚ, Hull.collapse S ⟨ratCut q, hCut q⟩ = ratCut q := fun q ↦
    Hull.collapse_eq_self S ⟨ratCut q, hCut q⟩ fun y hy ↦ by
      unfold ratCut at hy
      rw [ZFSet.mem_sep] at hy
      obtain ⟨_, t, _, rfl⟩ := hy
      exact ⟨ratZ_mem_hull S t, collapse_ratZ S t⟩
  rintro z ((⟨q, rfl⟩ | ⟨q, rfl⟩) | ⟨⟨a, b⟩, rfl⟩)
  · exact collapse_ratZ S q
  · exact hcoll_cut q
  · change Hull.collapse S ⟨ZFSet.pair (ratCut a) (ratCut b), _⟩ =
      ZFSet.pair (ratCut a) (ratCut b)
    rw [Hull.collapse_pair S ⟨ratCut a, hCut a⟩ ⟨ratCut b, hCut b⟩, hcoll_cut a, hcoll_cut b]

/-- For any transitive `N`, `HasGaussRat N` already implies `StmtParamsIn N`. -/
theorem stmtParamsIn_of_hasGaussRat {N : ZFSet.{0}} (hN : N.IsTransitive) (hG : HasGaussRat N) :
    StmtParamsIn N := by
  rintro z ((⟨q, rfl⟩ | ⟨q, rfl⟩) | ⟨⟨a, b⟩, rfl⟩)
  · have hcutN : ratCut (q + 1) ∈ N := (mem_of_pair_mem_N hN (hG (q + 1) 0).1).1
    have hmem : ratZ q ∈ ratCut (q + 1) := by
      rw [ratCut_eq_realCut, ratZ_mem_realCut]
      exact_mod_cast lt_add_one q
    exact hN.mem_trans hmem hcutN
  · exact (mem_of_pair_mem_N hN (hG q 0).1).1
  · exact (hG a b).1

/-! ### Induced valuations `vvalOf`, `svalOf` and the decoding lemma -/

/-- Vector valuation into `HilbCompletion N h hh` induced by `valV`:
`some (embed hh ⟨valV x, hx⟩)` if `valV x ∈ ipsX h`, else `none`. -/
noncomputable def vvalOf {N h : ZFSet.{0}} (hh : IsIPS N h) {VN : Type*}
    (valV : VN → ZFSet.{0}) (x : VN) : Option (HilbCompletion N h hh) :=
  open Classical in
  if hx : valV x ∈ ipsX h then some (embed hh ⟨valV x, hx⟩) else none

/-- Set valuation into `HilbCompletion N h hh` induced by `valS`:
`embed hh '' {y : Vec h | y.1 ∈ valS L}`. -/
noncomputable def svalOf {N h : ZFSet.{0}} (hh : IsIPS N h) {SN : Type*}
    (valS : SN → ZFSet.{0}) (L : SN) : Set (HilbCompletion N h hh) :=
  embed hh '' {y : Vec h | y.1 ∈ valS L}

theorem vvalOf_eq_some_iff {N h : ZFSet.{0}} (hh : IsIPS N h) {VN : Type*}
    (valV : VN → ZFSet.{0}) (x : VN) (v : HilbCompletion N h hh) :
    vvalOf hh valV x = some v ↔ ∃ hx : valV x ∈ ipsX h, embed hh ⟨valV x, hx⟩ = v := by
  classical
  by_cases hx : valV x ∈ ipsX h <;> simp [vvalOf, hx]

/-- Construct the slot assignment into `{x // x ∈ N}` from `IsIPS N h`, `StmtParamsIn N`, and
name valuations taking values in `N`. -/
noncomputable def evalArgs {N h : ZFSet.{0}} (hh : IsIPS N h) (hP : StmtParamsIn N)
    {VN SN : Type*} (valV : VN → ZFSet.{0}) (hV : ∀ x, valV x ∈ N)
    (valS : SN → ZFSet.{0}) (hS : ∀ L, valS L ∈ N) (φ : Stmt VN SN) :
    Fin (trArgs φ).length → {x // x ∈ N} := fun i ↦
  match hslot : (trArgs φ).get i with
  | .space => ⟨h, hh.mem_N⟩
  | .param z => ⟨z, hP z (by
      have hmem : Slot.param z ∈ trArgs φ := hslot ▸ List.get_mem _ _
      simp only [trArgs, List.mem_cons, List.mem_append, List.mem_map,
        reduceCtorEq, false_or] at hmem
      rcases hmem with ⟨z', hz', hEq⟩ | ⟨s, _, hEq⟩
      · cases hEq; exact trParams_subset_stmtParams φ z hz'
      · cases s <;> cases hEq)⟩
  | .vec x => ⟨valV x, hV x⟩
  | .set L => ⟨valS L, hS L⟩

theorem evalArgs_val {N h : ZFSet.{0}} (hh : IsIPS N h) (hP : StmtParamsIn N)
    {VN SN : Type*} (valV : VN → ZFSet.{0}) (hV : ∀ x, valV x ∈ N)
    (valS : SN → ZFSet.{0}) (hS : ∀ L, valS L ∈ N) (φ : Stmt VN SN)
    (i : Fin (trArgs φ).length) :
    (evalArgs hh hP valV hV valS hS φ i).1 = ((trArgs φ).get i).eval h valV valS := by
  unfold evalArgs
  split <;> rename_i heq <;> (conv_rhs => rw [heq]) <;> rfl

/-- **Main decoding lemma (Stage 4, Push 24).**
For any transitive `N`, `hh : IsIPS N h`, and slot assignment `xs : Fin (trArgs φ).length → N`
matching `Slot.eval h valV valS`:
`tr φ` holds in `setStr N` at `xs` iff `φ.Holds (vvalOf hh valV) (svalOf hh valS)` in
`HilbCompletion N h hh`. -/
theorem realize_tr {N h : ZFSet.{0}} (hN : N.IsTransitive) (hh : IsIPS N h)
    {VN SN : Type*} (valV : VN → ZFSet.{0}) (valS : SN → ZFSet.{0})
    (φ : Stmt VN SN) (xs : Fin (trArgs φ).length → {x // x ∈ N})
    (hxs : ∀ i, (xs i).1 = ((trArgs φ).get i).eval h valV valS) :
    (letI := setStr N; (tr φ).Realize default xs) ↔
      φ.Holds (vvalOf hh valV) (svalOf hh valS) := by
  induction φ with
  | inH x =>
    let := setStr N
    let xs' : Fin 2 → {u // u ∈ N} := xs
    have h0 : (xs' 0).1 = h := hxs (0 : Fin 2)
    have h1 : (xs' 1).1 = valV x := hxs (1 : Fin 2)
    change inXBF.Realize default xs' ↔ _
    rw [realize_inXBF hN hh xs' h0, h1, Stmt.Holds]
    constructor
    · intro hx; exact ⟨embed hh ⟨valV x, hx⟩, (vvalOf_eq_some_iff hh valV x _).2 ⟨hx, rfl⟩⟩
    · rintro ⟨v, hv⟩; exact ((vvalOf_eq_some_iff hh valV x v).1 hv).1
  | orth x L =>
    let := setStr N
    let xs' : Fin 4 → {u // u ∈ N} := xs
    have h0 : (xs' 0).1 = h := hxs (0 : Fin 4)
    have h1 : (xs' 1).1 = cpxRatCut 0 0 := hxs (1 : Fin 4)
    have h2 : (xs' 2).1 = valV x := hxs (2 : Fin 4)
    have h3 : (xs' 3).1 = valS L := hxs (3 : Fin 4)
    change orthBF.Realize default xs' ↔ _
    rw [realize_orthBF hN hh xs' h0 h1, h2, h3, Stmt.Holds]
    constructor
    · rintro ⟨hx, horth⟩
      refine ⟨embed hh ⟨valV x, hx⟩, (vvalOf_eq_some_iff hh valV x _).2 ⟨hx, rfl⟩, ?_⟩
      rintro _ ⟨y, hyL, rfl⟩
      rw [inner_embed]
      exact horth y.1 y.2 hyL
    · rintro ⟨v, hv, horth⟩
      obtain ⟨hx, rfl⟩ := (vvalOf_eq_some_iff hh valV x v).1 hv
      refine ⟨hx, fun y hyX hyL ↦ ?_⟩
      simpa [inner_embed] using horth (embed hh ⟨y, hyX⟩) ⟨⟨y, hyX⟩, hyL, rfl⟩
  | reIpGt x y c =>
    let := setStr N
    let xs' : Fin 4 → {u // u ∈ N} := xs
    have h0 : (xs' 0).1 = h := hxs (0 : Fin 4)
    have h1 : (xs' 1).1 = ratZ c := hxs (1 : Fin 4)
    have h2 : (xs' 2).1 = valV x := hxs (2 : Fin 4)
    have h3 : (xs' 3).1 = valV y := hxs (3 : Fin 4)
    change reIpGtBF.Realize default xs' ↔ _
    rw [realize_reIpGtBF hN hh c xs' h0 h1, h2, h3, Stmt.Holds]
    constructor
    · rintro ⟨hx, hy, hlt⟩
      refine ⟨embed hh ⟨valV x, hx⟩, embed hh ⟨valV y, hy⟩,
        (vvalOf_eq_some_iff hh valV x _).2 ⟨hx, rfl⟩,
        (vvalOf_eq_some_iff hh valV y _).2 ⟨hy, rfl⟩, ?_⟩
      simpa [inner_embed] using hlt
    · rintro ⟨vx, vy, hvx, hvy, hlt⟩
      obtain ⟨hx, rfl⟩ := (vvalOf_eq_some_iff hh valV x vx).1 hvx
      obtain ⟨hy, rfl⟩ := (vvalOf_eq_some_iff hh valV y vy).1 hvy
      exact ⟨hx, hy, by simpa [inner_embed] using hlt⟩
  | normCombLt l ε =>
    let := setStr N
    by_cases hε : 0 < ε
    · simp only [tr, hε, ↓reduceDIte, realize_reindex, Stmt.Holds]
      set k := l.length
      set ys : Fin (2 * k + 2) → {u // u ∈ N} :=
        xs ∘ Fin.cast (trArgs_length_normCombLt_pos l hε).symm
      have hlen_arg : (trArgs (.normCombLt l ε : Stmt VN SN)).length = 2 * k + 2 :=
        trArgs_length_normCombLt_pos l hε
      have hy0 : (ys ⟨0, by omega⟩).1 = h := by
        have hget := hxs (Fin.cast (trArgs_length_normCombLt_pos l hε).symm ⟨0, by omega⟩)
        change (ys ⟨0, by omega⟩).1 =
          Slot.eval h valV valS ((trArgs (.normCombLt l ε : Stmt VN SN))[0]'(by omega)) at hget
        rw [trArgs_getElem_eq] at hget
        exact hget
      have hy1 : (ys ⟨1, by omega⟩).1 = ratCut (ε ^ 2) := by
        have hget := hxs (Fin.cast (trArgs_length_normCombLt_pos l hε).symm ⟨1, by omega⟩)
        change (ys ⟨1, by omega⟩).1 =
          Slot.eval h valV valS ((trArgs (.normCombLt l ε : Stmt VN SN))[1]'(by omega)) at hget
        rw [trArgs_getElem_eq] at hget
        have hlen : 1 ≤ (trParams (.normCombLt l ε : Stmt VN SN)).length := by
          simp [trParams, hε]
        simpa [trParams, hε, hlen, Slot.eval] using hget
      have hyc : ∀ i : Fin k, (ys ⟨2 + i.1, by omega⟩).1 = cpxRatCut (l.get i).1 0 := fun i ↦ by
        have hget := hxs (Fin.cast (trArgs_length_normCombLt_pos l hε).symm ⟨2 + i.1, by omega⟩)
        change (ys ⟨2 + i.1, by omega⟩).1 =
          Slot.eval h valV valS ((trArgs (.normCombLt l ε : Stmt VN SN))[2 + i.1]'(by omega))
          at hget
        rw [trArgs_getElem_eq] at hget
        have hne : ¬ (2 + i.1 = 0) := by omega
        have hle : 2 + i.1 ≤ (trParams (.normCombLt l ε : Stmt VN SN)).length := by
          simp [trParams, hε]; omega
        simp only [hne, hle, ↓reduceDIte, Slot.eval] at hget
        have hsub : 2 + i.1 - 1 = i.1 + 1 := by omega
        simpa [trParams, hε, hsub, k] using hget
      have hyx : ∀ i : Fin k, (ys ⟨2 + k + i.1, by omega⟩).1 = valV (l.get i).2 := fun i ↦ by
        have hget := hxs (Fin.cast (trArgs_length_normCombLt_pos l hε).symm
          ⟨2 + k + i.1, by omega⟩)
        change (ys ⟨2 + k + i.1, by omega⟩).1 =
          Slot.eval h valV valS ((trArgs (.normCombLt l ε : Stmt VN SN))[2 + k + i.1]'(by omega))
          at hget
        rw [trArgs_getElem_eq] at hget
        have hne : ¬ (2 + k + i.1 = 0) := by omega
        have hlt : ¬ (2 + k + i.1 ≤ (trParams (.normCombLt l ε : Stmt VN SN)).length) := by
          simp [trParams, hε, k]; omega
        simp only [hne, hlt, ↓reduceDIte] at hget
        have hsub : 2 + k + i.1 - 1 - (trParams (.normCombLt l ε : Stmt VN SN)).length = i.1 := by
          simp [trParams, hε, k]; omega
        simpa [trNames, hsub, Slot.eval, k] using hget
      rw [realize_normCombLtPosBF hN hh k (ε ^ 2) ys hy0 hy1
        (fun i ↦ by rw [hyc i]; exact hh.has_gaussRat.mem_CN _ _)]
      have hall_iff :
          (∀ i : Fin k, (ys ⟨2 + k + i.1, by omega⟩).1 ∈ ipsX h) ↔
          (∀ t ∈ l, ∃ v, vvalOf hh valV t.2 = some v) := by
        simp only [hyx]
        constructor
        · intro hall t ht
          obtain ⟨i, rfl⟩ := List.mem_iff_get.1 ht
          exact ⟨embed hh ⟨valV (l.get i).2, hall i⟩,
            (vvalOf_eq_some_iff hh valV _ _).2 ⟨hall i, rfl⟩⟩
        · intro hall i
          obtain ⟨v, hv⟩ := hall (l.get i) (List.get_mem l i)
          exact ((vvalOf_eq_some_iff hh valV _ v).1 hv).1
      rw [hall_iff]
      refine and_congr_right fun hall ↦ ?_
      have hx_all : ∀ i : Fin k, (ys ⟨2 + k + i.1, by omega⟩).1 ∈ ipsX h := hall_iff.2 hall
      have hx_all' : ∀ i : Fin k, valV (l.get i).2 ∈ ipsX h := fun i ↦ hyx i ▸ hx_all i
      let lZ : List (ZFSet.{0} × ZFSet.{0}) :=
        List.ofFn fun i : Fin k ↦ ((ys ⟨2 + i.1, by omega⟩).1, (ys ⟨2 + k + i.1, by omega⟩).1)
      have hlZ : ∀ p ∈ lZ, p.1 ∈ CN N ∧ p.2 ∈ ipsX h := fun p hp ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
        exact ⟨by rw [hyc i]; exact hh.has_gaussRat.mem_CN _ _, hx_all i⟩
      have hcomb :
          embed hh ⟨linCombN h lZ, linCombN_mem hh lZ hlZ⟩ =
            (l.map fun t ↦ (t.1 : ℂ) • (vvalOf hh valV t.2).getD 0).sum := by
        rw [embed_linCombN hh lZ hlZ]
        congr 1
        refine List.ext_getElem (by simp [lZ, k]) fun n hn1 hn2 ↦ ?_
        have hn : n < k := by simpa [k] using hn2
        have hv : vvalOf hh valV (l.get ⟨n, hn⟩).2 =
            some (embed hh ⟨valV (l.get ⟨n, hn⟩).2, hx_all' ⟨n, hn⟩⟩) :=
          (vvalOf_eq_some_iff hh valV _ _).2 ⟨hx_all' ⟨n, hn⟩, rfl⟩
        simp only [List.getElem_map, List.getElem_attach, lZ, List.getElem_ofFn,
          hyc ⟨n, hn⟩, decC_cpxRatCut, Rat.cast_zero, zero_mul, add_zero]
        have hget : l[n] = l.get ⟨n, hn⟩ := rfl
        rw [hget, hv, Option.getD_some]
        congr 2; exact Subtype.ext (hyx ⟨n, hn⟩)
      have hsq : dec (fstZ (vip h (linCombN h lZ) (linCombN h lZ))) =
          ‖(l.map fun t ↦ (t.1 : ℂ) • (vvalOf hh valV t.2).getD 0).sum‖ ^ 2 := by
        rw [← hcomb, norm_embed_sq hh]; rfl
      have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
      have hnonneg : 0 ≤ ‖(l.map fun t ↦ (t.1 : ℂ) • (vvalOf hh valV t.2).getD 0).sum‖ :=
        norm_nonneg _
      change dec (fstZ (vip h (linCombN h lZ) (linCombN h lZ))) < ((ε ^ 2 : ℚ) : ℝ) ↔ _
      rw [hsq, Rat.cast_pow]
      constructor <;> intro hlt <;> nlinarith
    · simp only [tr, hε, ↓reduceDIte, BoundedFormula.realize_bot, Stmt.Holds, false_iff, not_and]
      intro _ hlt
      have hεle : (ε : ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hε
      linarith [norm_nonneg (l.map fun t ↦ (t.1 : ℂ) • (vvalOf hh valV t.2).getD 0).sum]
  | and φ ψ ihφ ihψ =>
    let := setStr N
    simp only [tr, BoundedFormula.realize_inf, realize_reindex, Stmt.Holds]
    rw [ihφ (xs ∘ andLeft φ ψ) (fun i ↦ by rw [Function.comp_apply, hxs, trArgs_get_andLeft]),
      ihψ (xs ∘ andRight φ ψ) (fun i ↦ by rw [Function.comp_apply, hxs, trArgs_get_andRight])]

/-- Bundled decoding lemma using `evalArgs` and `StmtParamsIn N`. -/
theorem realize_tr_evalArgs {N h : ZFSet.{0}} (hN : N.IsTransitive) (hh : IsIPS N h)
    (hP : StmtParamsIn N) {VN SN : Type*}
    (valV : VN → ZFSet.{0}) (hV : ∀ x, valV x ∈ N)
    (valS : SN → ZFSet.{0}) (hS : ∀ L, valS L ∈ N) (φ : Stmt VN SN) :
    (letI := setStr N; (tr φ).Realize default (evalArgs hh hP valV hV valS hS φ)) ↔
      φ.Holds (vvalOf hh valV) (svalOf hh valS) :=
  realize_tr hN hh valV valS φ _ (evalArgs_val hh hP valV hV valS hS φ)

/-! ### Sanity checks on the 1-dimensional space (`exists_nontrivial_sigmaHilbN`) -/

/-- **Sanity check (true statement):** on the 1-dimensional space from
`exists_nontrivial_sigmaHilbN`, `reIpGt () () (1 / 2) ∧ normCombLt [(1, ()), (-1, ())] (1 / 2)`
(at a unit basis vector `b ∈ B`) is realized by `tr φ` in `setStr N`. -/
theorem sanity_stmt_pos_realize :
    ∃ (N h b : ZFSet.{0}) (hh : IsIPS N h) (hP : StmtParamsIn N) (hbN : b ∈ N),
      let φ : Stmt Unit Unit :=
        .and (.reIpGt () () (1 / 2)) (.normCombLt [(1, ()), (-1, ())] (1 / 2))
      letI := setStr N
      (tr φ).Realize default (evalArgs hh hP (fun _ ↦ b) (fun _ ↦ hbN)
        (fun _ ↦ b) (fun _ ↦ hbN) φ) := by
  obtain ⟨N, h, B, hN, hH, hONB, b, hbB⟩ := exists_nontrivial_sigmaHilbN
  have hh : IsIPS N h := hH.isIPS
  have hP : StmtParamsIn N := stmtParamsIn_of_hasGaussRat hN hh.has_gaussRat
  have hbX : b ∈ ipsX h := hONB.subset_X hbB
  have hbN : b ∈ N := hh.mem_N_of_mem_ipsX hN hbX
  refine ⟨N, h, b, hh, hP, hbN, ?_⟩
  dsimp only
  let φ : Stmt Unit Unit :=
    .and (.reIpGt () () (1 / 2)) (.normCombLt [(1, ()), (-1, ())] (1 / 2))
  rw [realize_tr_evalArgs hN hh hP (fun _ ↦ b) (fun _ ↦ hbN) (fun _ ↦ b) (fun _ ↦ hbN) φ]
  have hv : vvalOf hh (fun _ : Unit ↦ b) () = some (embed hh ⟨b, hbX⟩) :=
    (vvalOf_eq_some_iff hh (fun _ : Unit ↦ b) () _).2 ⟨hbX, rfl⟩
  have hbb : decIp h b b = 1 := by simpa using hONB.orthonormal b hbB b hbB
  refine ⟨⟨embed hh ⟨b, hbX⟩, embed hh ⟨b, hbX⟩, hv, hv, ?_⟩,
    ⟨fun t _ ↦ ⟨embed hh ⟨b, hbX⟩, hv⟩, ?_⟩⟩
  · rw [inner_embed, hbb]; norm_num
  · simp [hv]

/-- **Sanity check (false statement):** on the same 1-dimensional space,
`normCombLt [(1, ())] (1 / 2)` (at `b` with `‖b‖ = 1`) is **not** realized by `tr φ`. -/
theorem sanity_stmt_neg_not_realize :
    ∃ (N h b : ZFSet.{0}) (hh : IsIPS N h) (hP : StmtParamsIn N) (hbN : b ∈ N),
      let φ : Stmt Unit Unit := .normCombLt [(1, ())] (1 / 2)
      letI := setStr N
      ¬ (tr φ).Realize default (evalArgs hh hP (fun _ ↦ b) (fun _ ↦ hbN)
        (fun _ ↦ b) (fun _ ↦ hbN) φ) := by
  obtain ⟨N, h, B, hN, hH, hONB, b, hbB⟩ := exists_nontrivial_sigmaHilbN
  have hh : IsIPS N h := hH.isIPS
  have hP : StmtParamsIn N := stmtParamsIn_of_hasGaussRat hN hh.has_gaussRat
  have hbX : b ∈ ipsX h := hONB.subset_X hbB
  have hbN : b ∈ N := hh.mem_N_of_mem_ipsX hN hbX
  refine ⟨N, h, b, hh, hP, hbN, ?_⟩
  dsimp only
  let φ : Stmt Unit Unit := .normCombLt [(1, ())] (1 / 2)
  rw [realize_tr_evalArgs hN hh hP (fun _ ↦ b) (fun _ ↦ hbN) (fun _ ↦ b) (fun _ ↦ hbN) φ]
  have hv : vvalOf hh (fun _ : Unit ↦ b) () = some (embed hh ⟨b, hbX⟩) :=
    (vvalOf_eq_some_iff hh (fun _ : Unit ↦ b) () _).2 ⟨hbX, rfl⟩
  have hnorm1 : ‖embed hh ⟨b, hbX⟩‖ = 1 := by
    have hsq : ‖embed hh ⟨b, hbX⟩‖ ^ 2 = 1 := by
      rw [norm_embed_sq hh ⟨b, hbX⟩]
      have := hONB.orthonormal b hbB b hbB
      simp only [↓reduceIte] at this; simp [this]
    nlinarith [norm_nonneg (embed hh ⟨b, hbX⟩)]
  rintro ⟨_, hlt⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Rat.cast_one, one_smul, hv, Option.getD_some, hnorm1] at hlt
  norm_num at hlt

end OnbCohen.Hilbert
