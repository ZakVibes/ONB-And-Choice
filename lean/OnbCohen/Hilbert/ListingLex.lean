import OnbCohen.Hilbert.ListingRead
import OnbCohen.Hilbert.ListingNDef
import OnbCohen.Hilbert.EvLemma

/-!
# Decoding the lexicographic enumeration in `N` (Stage 4, Push 28b, item 2d)

At the index `e_E = {aₙ : n ∈ E}` the `N`-formula `IsLexEnumZ` has exactly one solution `(k, t)`:
`k = |E|` and `t = injV |E| (lexFun E)`, the tuple of Lemma ev(c) (`isLexEnumZ_eOf_iff`).
Also: the membership facts `natZ_mem_N`, `eOf_mem_N`, `range_fin_mem_N`, `injV_mem_N`, and
`lexLtZ_aV_iff` (the `N`-formula for `<_lex` on the rows).
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

theorem natZ_mem_natZ_iff {i j : ℕ} : natZ i ∈ natZ j ↔ i < j := by
  rw [mem_natZ_iff]
  exact ⟨fun ⟨k, hk, he⟩ ↦ natZ_injective he ▸ hk, fun h ↦ ⟨i, h, rfl⟩⟩

section Members

variable (hG : IsGenericM S G)
include hG

theorem natZ_mem_N (hS : CohenHull S) (k : ℕ) : natZ k ∈ modelNOf S G :=
  isTransitive_modelNOf.mem_trans (mem_omega_iff.2 ⟨k, rfl⟩) (omega_mem_modelNOf hG hS.omega_mem)

/-- A finite range of elements of `N` is in `N`. -/
theorem range_fin_mem_N {k : ℕ} (f : Fin k → ZFSet.{0}) (hf : ∀ i, f i ∈ modelNOf S G) :
    ZFSet.range f ∈ modelNOf S G := by
  induction k with
  | zero =>
    have : ZFSet.range f = ∅ := by
      ext x; simp only [ZFSet.mem_range, ZFSet.notMem_empty, iff_false]; exact fun ⟨i, _⟩ ↦ i.elim0
    rw [this]; exact empty_mem_N hG
  | succ k ih =>
    have : ZFSet.range f = insert (f 0) (ZFSet.range fun i : Fin k ↦ f i.succ) := by
      ext x; simp [ZFSet.mem_range, Fin.exists_fin_succ, eq_comm]
    rw [this]
    exact insertClosed_modelNOf hG _ (hf 0) _ (ih _ fun i ↦ hf _)

theorem eOf_mem_N (hS : CohenHull S) (E : Finset ℕ) : eOf S G E ∈ modelNOf S G := by
  classical
  refine Finset.induction_on E ?_ ?_
  · have : eOf S G ∅ = ∅ := by
      ext x; simp [mem_eOf]
    rw [this]; exact empty_mem_N hG
  · intro n E _ ih
    have : eOf S G (insert n E) = insert (aV S G n) (eOf S G E) := by
      ext x; simp [mem_eOf, eq_comm]
    rw [this]
    exact insertClosed_modelNOf hG _ (val_aName_mem_modelNOf hS n) _ ih

theorem injV_mem_N (hS : CohenHull S) (k : ℕ) (ι : Fin k → ℕ) : injV S G k ι ∈ modelNOf S G :=
  range_fin_mem_N hG _ fun i ↦ pair_mem_N' hG (natZ_mem_N hG hS i) (val_aName_mem_modelNOf hS _)

/-- The `N`-formula for `<_lex` on rows is `lexLt (aOf S G)`. -/
theorem lexLtZ_aV_iff (hS : CohenHull S) (n m : ℕ) :
    LexLtZ (modelNOf S G) (aV S G n) (aV S G m) ↔ lexLt (aOf S G) n m := by
  rw [lexLt_aOf_iff_val_aName hG]
  constructor
  · rintro ⟨k, -, hk, hj, h1, h2⟩
    obtain ⟨k', rfl⟩ := mem_omega_iff.1 hk
    exact ⟨k', fun j hj' ↦ hj _ (natZ_mem_N hG hS j) (mem_natZ_iff.2 ⟨j, hj', rfl⟩), h1, h2⟩
  · rintro ⟨k, hj, h1, h2⟩
    refine ⟨natZ k, natZ_mem_N hG hS k, mem_omega_iff.2 ⟨k, rfl⟩, fun j _ hjk ↦ ?_, h1, h2⟩
    obtain ⟨j', hj', rfl⟩ := mem_natZ_iff.1 hjk
    exact hj j' hj'

end Members

/-! ### The lexicographic enumeration of `e_E` -/

section Lex

variable (hS : CohenHull S) (hG : IsGenericM S G)
include hS hG

theorem aV_injective : Function.Injective (aV S G) := fun _ _ h ↦ val_aName_injective hS hG h

/-- **The enumeration of `e_E` in `N`**: `t : k → e_E` is the increasing enumeration iff
`k = |E|` and `t = injV |E| (lexFun E)`. -/
theorem isLexEnumZ_eOf_iff (E : Finset ℕ) {k t : ZFSet.{0}} (ht : t ∈ modelNOf S G) :
    IsLexEnumZ (modelNOf S G) (eOf S G E) k t ↔
      k = natZ E.card ∧ t = injV S G E.card (lexFun hS hG E) := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have haN := val_aName_mem_modelNOf (G := G) hS
  constructor
  · rintro ⟨hk, h2, h3, h4, h5, h6⟩
    obtain ⟨m, rfl⟩ := mem_omega_iff.1 hk
    -- the values `g i`
    have hg : ∀ i : Fin m, ∃ n ∈ E, ZFSet.pair (natZ i) (aV S G n) ∈ t := by
      intro i
      obtain ⟨a, -, ha⟩ := h3 _ (natZ_mem_N hG hS i) (natZ_mem_natZ_iff.2 i.2)
      obtain ⟨i', -, -, a', -, ha', he⟩ := h2 _ (hN.mem_trans ha ht) ha
      obtain ⟨-, rfl⟩ := ZFSet.pair_inj.1 he
      obtain ⟨n, hn, rfl⟩ := mem_eOf.1 ha'
      exact ⟨n, hn, ha⟩
    choose g hgE hgt using hg
    have hmono : ∀ i j : Fin m, i < j → lexLt (aOf S G) (g i) (g j) := fun i j hij ↦
      (lexLtZ_aV_iff hG hS _ _).1 (h6 _ (natZ_mem_N hG hS i) _ (natZ_mem_N hG hS j) _ (haN _) _
        (haN _) (hgt i) (hgt j) (natZ_mem_natZ_iff.2 hij))
    have hinj : Function.Injective g := by
      intro i j hij
      rcases lt_trichotomy i j with h | h | h
      · exact absurd (hij ▸ hmono i j h) (lexLt_irrefl _ _)
      · exact h
      · exact absurd (hij ▸ hmono j i h) (lexLt_irrefl _ _)
    have hval : ∀ (i : Fin m) a, a ∈ modelNOf S G → ZFSet.pair (natZ i) a ∈ t →
        a = aV S G (g i) := fun i a ha hat ↦
      h5 _ (natZ_mem_N hG hS i) _ ha _ (haN _) hat (hgt i)
    have hsurj : ∀ n ∈ E, ∃ i, g i = n := by
      intro n hn
      obtain ⟨i', -, hi'⟩ := h4 _ (haN n) (mem_eOf.2 ⟨n, hn, rfl⟩)
      obtain ⟨i'', -, hi'', a', -, -, he⟩ := h2 _ (hN.mem_trans hi' ht) hi'
      obtain ⟨rfl, -⟩ := ZFSet.pair_inj.1 he
      obtain ⟨i, hi, rfl⟩ := mem_natZ_iff.1 hi''
      exact ⟨⟨i, hi⟩, aV_injective hS hG (hval ⟨i, hi⟩ _ (haN n) hi').symm⟩
    let g' : Fin m → E := fun i ↦ ⟨g i, hgE i⟩
    have hbij : Function.Bijective g' := ⟨fun i j h ↦ hinj (congrArg Subtype.val h),
      fun n ↦ (hsurj n.1 n.2).imp fun _ h ↦ Subtype.ext h⟩
    have hm : m = E.card := by
      simpa using Fintype.card_of_bijective hbij
    subst hm
    have hlex := lexEnum_unique (aOf_injective hS hG) E (Equiv.ofBijective g' hbij) hmono
    have hgl : ∀ i, g i = lexFun hS hG E i := fun i ↦ by
      rw [lexFun, ← hlex]; rfl
    refine ⟨rfl, ?_⟩
    ext z
    constructor
    · intro hz
      obtain ⟨i, -, hi, a, ha, -, rfl⟩ := h2 z (hN.mem_trans hz ht) hz
      obtain ⟨i, hi', rfl⟩ := mem_natZ_iff.1 hi
      rw [hval ⟨i, hi'⟩ a ha hz, hgl]
      exact pair_mem_injV.2 ⟨⟨i, hi'⟩, rfl, rfl⟩
    · intro hz
      obtain ⟨i, rfl⟩ := mem_injV.1 hz
      rw [← hgl]
      exact hgt i
  · rintro ⟨rfl, rfl⟩
    refine ⟨mem_omega_iff.2 ⟨_, rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro z _ hz
      obtain ⟨i, rfl⟩ := mem_injV.1 hz
      exact ⟨_, natZ_mem_N hG hS i, natZ_mem_natZ_iff.2 i.2, _, haN _,
        mem_eOf.2 ⟨_, lexFun_mem hS hG E i, rfl⟩, rfl⟩
    · intro i _ hi
      obtain ⟨i, hi', rfl⟩ := mem_natZ_iff.1 hi
      exact ⟨_, haN _, pair_mem_injV.2 ⟨⟨i, hi'⟩, rfl, rfl⟩⟩
    · intro a _ ha
      obtain ⟨n, hn, rfl⟩ := mem_eOf.1 ha
      let i := (lexEnum (aOf_injective hS hG) E).symm ⟨n, hn⟩
      refine ⟨natZ i, natZ_mem_N hG hS i, pair_mem_injV.2 ⟨i, rfl, ?_⟩⟩
      change aV S G n = aV S G (lexEnum (aOf_injective hS hG) E i).1
      rw [Equiv.apply_symm_apply]
    · intro i _ a _ b _ ha hb
      obtain ⟨i₁, rfl, rfl⟩ := pair_mem_injV.1 ha
      obtain ⟨i₂, h12, rfl⟩ := pair_mem_injV.1 hb
      rw [Fin.ext (natZ_injective h12)]
    · intro i _ j _ a _ b _ ha hb hij
      obtain ⟨i₁, rfl, rfl⟩ := pair_mem_injV.1 ha
      obtain ⟨j₁, rfl, rfl⟩ := pair_mem_injV.1 hb
      exact (lexLtZ_aV_iff hG hS _ _).2
        (lexFun_strictMono hS hG E (Fin.lt_def.2 (natZ_mem_natZ_iff.1 hij)))

end Lex

end OnbCohen.Hilbert
