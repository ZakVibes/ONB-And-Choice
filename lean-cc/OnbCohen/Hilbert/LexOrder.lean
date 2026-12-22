import OnbCohen.Cohen.Group

/-!
# Lexicographic order on the Cohen rows (Stage 4, Push 28a, Item 4)

The canonical linear order on `ℕ` induced by the generic rows `a : ℕ → ℕ → Bool`
(`onb-cohen.tex`, end of §2; `stage4-design.md` §4 and §7 A10/A11):
* `aOf_injective`: the rows of `aOf S G` are pairwise distinct (from Push 19's
  `val_aName_injective`), also supplying `AssemblyData.rows_injective` for Push 29.
* `lexLt a n m`: `min (aₙ Δ aₘ) ∈ aₘ`, equivalently `∃ k, (∀ j < k, a n j = a m j) ∧
  a n k = false ∧ a m k = true` (`lexLt_iff_find`). For injective `a`, `lexLt a` is a strict total
  order on `ℕ` (`isStrictTotalOrder_lexLt`).
* `lexLt_aOf_iff_val_aName`: `ZFSet`-level characterization on `aₙ = val (GzOf S G) (aName n) ⊆ ω`,
  matching the `Lset` formula Push 28b will write for `<_lex` inside `N`.
* `lexEnum ha E : Fin E.card ≃ E`: the unique strictly `lexLt a`-increasing enumeration of a
  finite set `E : Finset ℕ` (`lexEnum_strictMono`, `lexEnum_unique`), plus `lexFun` for `aOf S G`.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen

section LexOrder

/-- **Rows of `aOf S G` are pairwise distinct** (from Push 19's `val_aName_injective`). -/
theorem aOf_injective
    {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
    {G : Set (Hull.Model S)} (hS : CohenHull S) (hG : IsGenericM S G) :
    Function.Injective (aOf S G) := by
  intro n n' h
  apply val_aName_injective hS hG
  ext z
  constructor
  · intro hz
    obtain ⟨m, rfl⟩ := mem_omega_iff.1 (val_aName_subset_omega hG n hz)
    have h1 := (aOf_eq_true_iff_mem_val_aName hG n m).2 hz
    rw [h] at h1
    exact (aOf_eq_true_iff_mem_val_aName hG n' m).1 h1
  · intro hz
    obtain ⟨m, rfl⟩ := mem_omega_iff.1 (val_aName_subset_omega hG n' hz)
    have h1 := (aOf_eq_true_iff_mem_val_aName hG n' m).2 hz
    rw [← h] at h1
    exact (aOf_eq_true_iff_mem_val_aName hG n m).1 h1

/-- **Lexicographic strict order on rows**: `lexLt a n m` holds iff at the least bit `k` where
rows `a n` and `a m` differ, `a n k = false` and `a m k = true` (i.e. `min (aₙ Δ aₘ) ∈ aₘ`). -/
def lexLt (a : ℕ → ℕ → Bool) (n m : ℕ) : Prop :=
  ∃ k : ℕ, (∀ j < k, a n j = a m j) ∧ a n k = false ∧ a m k = true

/-- Connection with `Nat.find` on the symmetric difference `{k | a n k ≠ a m k}`: for distinct
rows, `lexLt a n m ↔ a m (min (aₙ Δ aₘ)) = true`. -/
theorem lexLt_iff_find {a : ℕ → ℕ → Bool} {n m : ℕ} (hne : a n ≠ a m) :
    lexLt a n m ↔
      a m (Nat.find (show ∃ k, a n k ≠ a m k by
        by_contra h; push Not at h; exact hne (funext h))) = true := by
  classical
  have hex : ∃ k, a n k ≠ a m k := by
    by_contra h; push Not at h; exact hne (funext h)
  set k₀ := Nat.find hex
  have hk₀_spec : a n k₀ ≠ a m k₀ := Nat.find_spec hex
  have hk₀_min : ∀ j < k₀, a n j = a m j := fun j hj ↦ of_not_not (Nat.find_min hex hj)
  constructor
  · rintro ⟨k, hlt, hn0, hm1⟩
    have hkk₀ : k = k₀ := by
      rcases lt_trichotomy k k₀ with h | h | h
      · exact absurd (hk₀_min k h) (by rw [hn0, hm1]; decide)
      · exact h
      · exact absurd (hlt k₀ h) hk₀_spec
    exact hkk₀ ▸ hm1
  · intro hm1
    have hn0 : a n k₀ = false := by
      cases h : a n k₀
      · rfl
      · exact absurd (h.trans hm1.symm) hk₀_spec
    exact ⟨k₀, hk₀_min, hn0, hm1⟩

/-- `ZFSet`-level characterization of `lexLt (aOf S G)` on `aV S G n = aₙ ⊆ ω` (for Push 28b's
internal formula for `<_lex`). -/
theorem lexLt_aOf_iff_val_aName
    {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
    {G : Set (Hull.Model S)} (hG : IsGenericM S G) (n m : ℕ) :
    lexLt (aOf S G) n m ↔
      ∃ k : ℕ, (∀ j < k, natZ j ∈ aV S G n ↔ natZ j ∈ aV S G m) ∧
        natZ k ∉ aV S G n ∧ natZ k ∈ aV S G m := by
  have hbool : ∀ b₁ b₂ : Bool, (b₁ = b₂) ↔ (b₁ = true ↔ b₂ = true) := by
    intro b₁ b₂; cases b₁ <;> cases b₂ <;> simp
  refine exists_congr fun k ↦ ?_
  have h1 : (∀ j < k, aOf S G n j = aOf S G m j) ↔
      (∀ j < k, natZ j ∈ aV S G n ↔ natZ j ∈ aV S G m) :=
    forall₂_congr fun j _ ↦ by
      rw [hbool, aOf_eq_true_iff_mem_val_aName hG, aOf_eq_true_iff_mem_val_aName hG]
  have h2 : aOf S G n k = false ↔ natZ k ∉ aV S G n := by
    rw [← aOf_eq_true_iff_mem_val_aName hG, Bool.not_eq_true]
  have h3 : aOf S G m k = true ↔ natZ k ∈ aV S G m :=
    aOf_eq_true_iff_mem_val_aName hG m k
  exact and_congr h1 (and_congr h2 h3)

theorem lexLt_irrefl (a : ℕ → ℕ → Bool) (n : ℕ) : ¬ lexLt a n n := by
  rintro ⟨k, -, h0, h1⟩
  rw [h0] at h1
  exact Bool.false_ne_true h1

theorem lexLt_trans {a : ℕ → ℕ → Bool} {n₁ n₂ n₃ : ℕ}
    (h₁ : lexLt a n₁ n₂) (h₂ : lexLt a n₂ n₃) : lexLt a n₁ n₃ := by
  obtain ⟨k₁, heq₁, ha₁, hb₁⟩ := h₁
  obtain ⟨k₂, heq₂, ha₂, hb₂⟩ := h₂
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hlt
  · refine ⟨k₁, fun j hj ↦ (heq₁ j hj).trans (heq₂ j (hj.trans hlt)), ha₁, ?_⟩
    rw [← heq₂ k₁ hlt, hb₁]
  · rw [hb₁] at ha₂
    exact absurd ha₂ (by decide)
  · refine ⟨k₂, fun j hj ↦ (heq₁ j (hj.trans hlt)).trans (heq₂ j hj), ?_, hb₂⟩
    rw [heq₁ k₂ hlt, ha₂]

theorem lexLt_asymm {a : ℕ → ℕ → Bool} {n m : ℕ} (h : lexLt a n m) : ¬ lexLt a m n :=
  fun h' ↦ lexLt_irrefl a n (lexLt_trans h h')

theorem lexLt_trichotomous {a : ℕ → ℕ → Bool} (ha : Function.Injective a) (n m : ℕ) :
    lexLt a n m ∨ n = m ∨ lexLt a m n := by
  classical
  by_cases hnm : n = m
  · exact Or.inr (Or.inl hnm)
  · have hne : a n ≠ a m := fun h ↦ hnm (ha h)
    have hex : ∃ k, a n k ≠ a m k := by
      by_contra h; push Not at h; exact hne (funext h)
    let k := Nat.find hex
    have hmin : ∀ j < k, a n j = a m j := fun j hj ↦ of_not_not (Nat.find_min hex hj)
    have hspec : a n k ≠ a m k := Nat.find_spec hex
    cases hn : a n k <;> cases hm : a m k
    · exact absurd (hn.trans hm.symm) hspec
    · exact Or.inl ⟨k, hmin, hn, hm⟩
    · exact Or.inr (Or.inr ⟨k, fun j hj ↦ (hmin j hj).symm, hm, hn⟩)
    · exact absurd (hn.trans hm.symm) hspec

/-- For injective `a`, `lexLt a` is a strict total order on `ℕ`. -/
theorem isStrictTotalOrder_lexLt {a : ℕ → ℕ → Bool} (ha : Function.Injective a) :
    IsStrictTotalOrder ℕ (lexLt a) where
  irrefl := lexLt_irrefl a
  trans _ _ _ := lexLt_trans
  trichotomous n m h1 h2 := by
    rcases lexLt_trichotomous ha n m with h | h | h
    · exact absurd h h1
    · exact h
    · exact absurd h h2

/-- Weak lexicographic relation `lexLe a n m := lexLt a n m ∨ n = m` (used to sort `Finset ℕ`). -/
def lexLe (a : ℕ → ℕ → Bool) (n m : ℕ) : Prop := lexLt a n m ∨ n = m

theorem total_lexLe {a : ℕ → ℕ → Bool} (ha : Function.Injective a) :
    Std.Total (lexLe a) :=
  ⟨fun n m ↦ by
    rcases lexLt_trichotomous ha n m with h | rfl | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl h)⟩

theorem antisymm_lexLe {a : ℕ → ℕ → Bool} : Std.Antisymm (lexLe a) :=
  ⟨fun n m h1 h2 ↦ by
    rcases h1 with h1 | rfl
    · rcases h2 with h2 | rfl
      · exact absurd h2 (lexLt_asymm h1)
      · rfl
    · rfl⟩

theorem isTrans_lexLe {a : ℕ → ℕ → Bool} : IsTrans ℕ (lexLe a) :=
  ⟨fun _ _ _ h1 h2 ↦ by
    rcases h1 with h1 | rfl
    · rcases h2 with h2 | rfl
      · exact Or.inl (lexLt_trans h1 h2)
      · exact Or.inl h1
    · exact h2⟩

/-- The sorted list of elements of `E : Finset ℕ` in `lexLt a`-increasing order. -/
noncomputable def lexList {a : ℕ → ℕ → Bool} (ha : Function.Injective a) (E : Finset ℕ) : List ℕ :=
  letI : DecidableRel (lexLe a) := Classical.decRel _
  letI : Std.Total (lexLe a) := total_lexLe ha
  letI : Std.Antisymm (lexLe a) := antisymm_lexLe
  letI : IsTrans ℕ (lexLe a) := isTrans_lexLe
  E.sort (lexLe a)

theorem lexList_length {a : ℕ → ℕ → Bool} (ha : Function.Injective a) (E : Finset ℕ) :
    (lexList ha E).length = E.card := by
  classical
  let _ : Std.Total (lexLe a) := total_lexLe ha
  let _ : Std.Antisymm (lexLe a) := antisymm_lexLe
  let _ : IsTrans ℕ (lexLe a) := isTrans_lexLe
  exact Finset.length_sort (lexLe a)

theorem mem_lexList {a : ℕ → ℕ → Bool} (ha : Function.Injective a) (E : Finset ℕ) {n : ℕ} :
    n ∈ lexList ha E ↔ n ∈ E := by
  classical
  let _ : Std.Total (lexLe a) := total_lexLe ha
  let _ : Std.Antisymm (lexLe a) := antisymm_lexLe
  let _ : IsTrans ℕ (lexLe a) := isTrans_lexLe
  exact Finset.mem_sort (lexLe a)

theorem lexList_nodup {a : ℕ → ℕ → Bool} (ha : Function.Injective a) (E : Finset ℕ) :
    (lexList ha E).Nodup := by
  classical
  let _ : Std.Total (lexLe a) := total_lexLe ha
  let _ : Std.Antisymm (lexLe a) := antisymm_lexLe
  let _ : IsTrans ℕ (lexLe a) := isTrans_lexLe
  exact Finset.sort_nodup E (lexLe a)

theorem lexList_pairwise {a : ℕ → ℕ → Bool} (ha : Function.Injective a) (E : Finset ℕ) :
    (lexList ha E).Pairwise (lexLt a) := by
  classical
  let _ : Std.Total (lexLe a) := total_lexLe ha
  let _ : Std.Antisymm (lexLe a) := antisymm_lexLe
  let _ : IsTrans ℕ (lexLe a) := isTrans_lexLe
  have hp : (lexList ha E).Pairwise (lexLe a) := Finset.pairwise_sort E (lexLe a)
  have hnd : (lexList ha E).Nodup := Finset.sort_nodup E (lexLe a)
  rw [List.pairwise_iff_getElem] at hp ⊢
  intro i j hi hj hij
  rcases hp i j hi hj hij with hlt | heq
  · exact hlt
  · exact absurd ((List.Nodup.getElem_inj_iff hnd).1 heq) (Nat.ne_of_lt hij)

/-- **Lexicographic increasing enumeration** `lexEnum ha E : Fin E.card ≃ E`. -/
noncomputable def lexEnum {a : ℕ → ℕ → Bool} (ha : Function.Injective a) (E : Finset ℕ) :
    Fin E.card ≃ E :=
  Equiv.ofBijective
    (fun i : Fin E.card ↦
      ⟨(lexList ha E)[i.1]'(by rw [lexList_length ha E]; exact i.isLt),
        (mem_lexList ha E).1 (List.getElem_mem _)⟩)
    (by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨fun i j hij ↦ ?_, by simp⟩
      have hval : (lexList ha E)[i.1]'(by rw [lexList_length ha E]; exact i.isLt) =
          (lexList ha E)[j.1]'(by rw [lexList_length ha E]; exact j.isLt) :=
        congrArg Subtype.val hij
      exact Fin.ext ((List.Nodup.getElem_inj_iff (lexList_nodup ha E)).1 hval))

/-- `lexEnum ha E` is strictly increasing for `lexLt a`. -/
theorem lexEnum_strictMono {a : ℕ → ℕ → Bool} (ha : Function.Injective a) (E : Finset ℕ)
    {i j : Fin E.card} (hij : i < j) :
    lexLt a (lexEnum ha E i).1 (lexEnum ha E j).1 := by
  have hp := (List.pairwise_iff_getElem).1 (lexList_pairwise ha E)
  exact hp i.1 j.1 (by rw [lexList_length ha E]; exact i.isLt)
    (by rw [lexList_length ha E]; exact j.isLt) hij

/-- Uniqueness of the strictly `lexLt a`-increasing bijection `Fin E.card ≃ E`. -/
theorem lexEnum_unique {a : ℕ → ℕ → Bool} (ha : Function.Injective a) (E : Finset ℕ)
    (f : Fin E.card ≃ E) (hf : ∀ i j : Fin E.card, i < j → lexLt a (f i).1 (f j).1) :
    f = lexEnum ha E := by
  have key : ∀ m (hm : m < E.card), (f ⟨m, hm⟩).1 = (lexEnum ha E ⟨m, hm⟩).1 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      let i : Fin E.card := ⟨m, hm⟩
      rcases lexLt_trichotomous ha (f i).1 (lexEnum ha E i).1 with hlt | heq | hgt
      · let j : Fin E.card := (lexEnum ha E).symm (f i)
        have hj : (lexEnum ha E j).1 = (f i).1 :=
          congrArg Subtype.val ((lexEnum ha E).apply_symm_apply _)
        have hji : j < i := by
          rcases lt_trichotomy j i with h | h | h
          · exact h
          · rw [h] at hj; rw [hj] at hlt; exact absurd hlt (lexLt_irrefl a _)
          · exact absurd (hj ▸ lexEnum_strictMono ha E h) (lexLt_asymm hlt)
        have hfj : (f j).1 = (lexEnum ha E j).1 := ih j.1 hji j.isLt
        have hlt' : lexLt a (f j).1 (f i).1 := hf j i hji
        rw [hfj, hj] at hlt'
        exact absurd hlt' (lexLt_irrefl a _)
      · exact heq
      · let j : Fin E.card := f.symm (lexEnum ha E i)
        have hj : (f j).1 = (lexEnum ha E i).1 := congrArg Subtype.val (f.apply_symm_apply _)
        have hji : j < i := by
          rcases lt_trichotomy j i with h | h | h
          · exact h
          · rw [h] at hj; rw [hj] at hgt; exact absurd hgt (lexLt_irrefl a _)
          · exact absurd (hj ▸ hf i j h) (lexLt_asymm hgt)
        have hfj : (f j).1 = (lexEnum ha E j).1 := ih j.1 hji j.isLt
        have hlt' : lexLt a (lexEnum ha E j).1 (lexEnum ha E i).1 := lexEnum_strictMono ha E hji
        rw [← hfj, hj] at hlt'
        exact absurd hlt' (lexLt_irrefl a _)
  ext i
  exact key i.1 i.isLt

/-- The underlying injection `Fin E.card → ℕ` of `lexEnum` for `aOf S G`. -/
noncomputable def lexFun
    {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
    {G : Set (Hull.Model S)} (hS : CohenHull S) (hG : IsGenericM S G) (E : Finset ℕ) :
    Fin E.card → ℕ :=
  fun i ↦ (lexEnum (aOf_injective hS hG) E i).1

theorem lexFun_injective
    {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
    {G : Set (Hull.Model S)} (hS : CohenHull S) (hG : IsGenericM S G) (E : Finset ℕ) :
    Function.Injective (lexFun hS hG E) :=
  Subtype.val_injective.comp (lexEnum (aOf_injective hS hG) E).injective

theorem lexFun_mem
    {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
    {G : Set (Hull.Model S)} (hS : CohenHull S) (hG : IsGenericM S G) (E : Finset ℕ)
    (i : Fin E.card) : lexFun hS hG E i ∈ E :=
  (lexEnum (aOf_injective hS hG) E i).2

theorem lexFun_strictMono
    {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
    {G : Set (Hull.Model S)} (hS : CohenHull S) (hG : IsGenericM S G) (E : Finset ℕ)
    {i j : Fin E.card} (hij : i < j) :
    lexLt (aOf S G) (lexFun hS hG E i) (lexFun hS hG E j) :=
  lexEnum_strictMono (aOf_injective hS hG) E hij

end LexOrder

end OnbCohen.Hilbert
