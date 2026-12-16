import OnbCohen.HS.Distinct
import OnbCohen.Hilbert.M3.DefByAtoms
import OnbCohen.Hilbert.M3.NatArith

/-!
# L12: one invariant linear order on every `C_α` (Push H3b, part 1)

Design `hs-design.md` §4, L12, in the form advised by Push H3a: **one formula for all stages**,
no case `α = 0`. The members of `C_α` are functions on `ω` (sets of pairs `(natZ k, value)`).
For a set `g` put `EqAt g j k` ("`g j = g k`"), and order `g` before `h` when, at the
lexicographically first pair `(j, k) ∈ ω × ω` where `EqAt g` and `EqAt h` disagree, `EqAt h`
holds. The lexicographic order on `ω × ω` is written with `∈`.

## Main definitions
* `EqAt g j k`, `LtCw w g h` (the order with `ω` replaced by a parameter `w`), `LtC g h`
  (`LtCw ZFSet.omega`, `ltCw_omega`).
* `LtP E F`: the same order for two relations on `ℕ` (`ltC_iff_ltP`).
* `memA`, `eqA`, `pairInA`, `isPairA`, `eqAtBF`, `exMemBF`, `allMemBF`: formula builders written
  in the backwards variable order of `DefBy` (variable `0` is the newest bound variable).
* `ltCF : Lset.BoundedFormula Empty 3`: the explicit formula of `LtCw`.

## Main results
* `LtC.irrefl`, `LtC.trans`, `LtC.asymm`, `ltC_or_ltC_of_ne_at` (arbitrary sets).
* `eqAt_gVal`, `exists_eqAt_sep`: **separation.** Two different rows of a stage in `S` have
  different `EqAt` (two uses of `exists_cOf_two`).
* `ltC_total_CVal`: **`LtC` is total on each `C_α`.**
* `defBy_eqAtBF`, `defBy_exMem`, `defBy_allMem`, `defBy_ltCF`: for every transitive `N`, the
  formula `ltCF` defines `LtCw` in `(N, ∈)`, in the variable order `(w, g, h)`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen OnbCohen.Hilbert

/-! ### The order -/

/-- "`g j = g k`" for a set of pairs `g`. -/
def EqAt (g j k : ZFSet.{0}) : Prop := ∃ y, ZFSet.pair j y ∈ g ∧ ZFSet.pair k y ∈ g

/-- The order `LtC` with `ω` replaced by a parameter `w`. -/
def LtCw (w g h : ZFSet.{0}) : Prop :=
  ∃ j ∈ w, ∃ k ∈ w, ¬ EqAt g j k ∧ EqAt h j k ∧
    ∀ j' ∈ w, ∀ k' ∈ w, (j' ∈ j ∨ (j' = j ∧ k' ∈ k)) → (EqAt g j' k' ↔ EqAt h j' k')

/-- **The order of L12**: at the first pair `(j, k)` of `ω × ω` (lexicographically, by `∈`)
where `EqAt g` and `EqAt h` disagree, `EqAt h` holds. -/
def LtC (g h : ZFSet.{0}) : Prop :=
  ∃ j ∈ ZFSet.omega, ∃ k ∈ ZFSet.omega, ¬ EqAt g j k ∧ EqAt h j k ∧
    ∀ j' ∈ ZFSet.omega, ∀ k' ∈ ZFSet.omega, (j' ∈ j ∨ (j' = j ∧ k' ∈ k)) →
      (EqAt g j' k' ↔ EqAt h j' k')

theorem ltCw_omega {g h : ZFSet.{0}} : LtCw ZFSet.omega g h ↔ LtC g h := Iff.rfl

/-- The order of first lexicographic disagreement, for two relations on `ℕ`. -/
def LtP (E F : ℕ → ℕ → Prop) : Prop :=
  ∃ a b, ¬ E a b ∧ F a b ∧ ∀ a' b', (a' < a ∨ (a' = a ∧ b' < b)) → (E a' b' ↔ F a' b')

theorem LtP.irrefl {E : ℕ → ℕ → Prop} : ¬ LtP E E := fun ⟨_, _, h1, h2, _⟩ ↦ h1 h2

theorem LtP.trans {E F H : ℕ → ℕ → Prop} (h1 : LtP E F) (h2 : LtP F H) : LtP E H := by
  obtain ⟨a, b, hE, hF, hEF⟩ := h1
  obtain ⟨c, d, hF', hH, hFH⟩ := h2
  have tri : (a < c ∨ (a = c ∧ b < d)) ∨ (a = c ∧ b = d) ∨ (c < a ∨ (c = a ∧ d < b)) := by
    omega
  rcases tri with hlt | ⟨rfl, rfl⟩ | hgt
  · exact ⟨a, b, hE, (hFH a b hlt).1 hF, fun a' b' h ↦
      (hEF a' b' h).trans (hFH a' b' (by omega))⟩
  · exact absurd hF hF'
  · exact ⟨c, d, fun h ↦ hF' ((hEF c d hgt).1 h), hH, fun a' b' h ↦
      (hEF a' b' (by omega)).trans (hFH a' b' h)⟩

/-- Two relations on `ℕ` that differ somewhere are comparable. -/
theorem LtP.total {E F : ℕ → ℕ → Prop} (h : ∃ a b, ¬ (E a b ↔ F a b)) : LtP E F ∨ LtP F E := by
  obtain ⟨a₀, b₀, h₀⟩ := h
  obtain ⟨⟨a, b⟩, hm, hmin⟩ :=
    (WellFounded.prod_lex (wellFounded_lt (α := ℕ)) (wellFounded_lt (α := ℕ))).has_min
      {p : ℕ × ℕ | ¬ (E p.1 p.2 ↔ F p.1 p.2)} ⟨(a₀, b₀), h₀⟩
  have hlow : ∀ a' b', (a' < a ∨ (a' = a ∧ b' < b)) → (E a' b' ↔ F a' b') := by
    intro a' b' hlt
    by_contra hne
    refine hmin (a', b') hne ?_
    rcases hlt with hlt | ⟨rfl, hlt⟩
    · exact Prod.Lex.left _ _ hlt
    · exact Prod.Lex.right _ hlt
  by_cases hE : E a b
  · exact Or.inr ⟨a, b, fun hF ↦ hm ⟨fun _ ↦ hF, fun _ ↦ hE⟩, hE,
      fun a' b' h ↦ (hlow a' b' h).symm⟩
  · exact Or.inl ⟨a, b, hE, by_contra fun hF ↦ hm ⟨fun h ↦ absurd h hE, fun h ↦ absurd h hF⟩,
      hlow⟩

/-- `LtC` is `LtP` of the two `EqAt` relations read on `ℕ`. -/
theorem ltC_iff_ltP {g h : ZFSet.{0}} :
    LtC g h ↔ LtP (fun a b ↦ EqAt g (natZ a) (natZ b)) (fun a b ↦ EqAt h (natZ a) (natZ b)) := by
  constructor
  · rintro ⟨j, hj, k, hk, h1, h2, h3⟩
    obtain ⟨a, rfl⟩ := mem_omega_iff.1 hj
    obtain ⟨b, rfl⟩ := mem_omega_iff.1 hk
    refine ⟨a, b, h1, h2, fun a' b' hlt ↦ h3 _ (natZ_mem_omega a') _ (natZ_mem_omega b') ?_⟩
    rcases hlt with hlt | ⟨rfl, hlt⟩
    · exact Or.inl (natZ_mem_natZ_iff.2 hlt)
    · exact Or.inr ⟨rfl, natZ_mem_natZ_iff.2 hlt⟩
  · rintro ⟨a, b, h1, h2, h3⟩
    refine ⟨natZ a, natZ_mem_omega a, natZ b, natZ_mem_omega b, h1, h2,
      fun j' hj' k' hk' hlt ↦ ?_⟩
    obtain ⟨a', rfl⟩ := mem_omega_iff.1 hj'
    obtain ⟨b', rfl⟩ := mem_omega_iff.1 hk'
    refine h3 a' b' ?_
    rcases hlt with hlt | ⟨he, hlt⟩
    · exact Or.inl (natZ_mem_natZ_iff.1 hlt)
    · exact Or.inr ⟨natZ_injective he, natZ_mem_natZ_iff.1 hlt⟩

theorem LtC.irrefl {g : ZFSet.{0}} : ¬ LtC g g := fun h ↦ LtP.irrefl (ltC_iff_ltP.1 h)

theorem LtC.trans {g h k : ZFSet.{0}} (h1 : LtC g h) (h2 : LtC h k) : LtC g k :=
  ltC_iff_ltP.2 ((ltC_iff_ltP.1 h1).trans (ltC_iff_ltP.1 h2))

theorem LtC.asymm {g h : ZFSet.{0}} (h1 : LtC g h) : ¬ LtC h g :=
  fun h2 ↦ LtC.irrefl (h1.trans h2)

/-- Two sets whose `EqAt` relations differ somewhere on `ω × ω` are `LtC`-comparable. -/
theorem ltC_or_ltC_of_ne_at {g h : ZFSet.{0}} :
    (∃ j ∈ ZFSet.omega, ∃ k ∈ ZFSet.omega, ¬ (EqAt g j k ↔ EqAt h j k)) →
      LtC g h ∨ LtC h g := by
  rintro ⟨j, hj, k, hk, hne⟩
  obtain ⟨a, rfl⟩ := mem_omega_iff.1 hj
  obtain ⟨b, rfl⟩ := mem_omega_iff.1 hk
  exact (LtP.total ⟨a, b, hne⟩).imp ltC_iff_ltP.2 ltC_iff_ltP.2

/-! ### Separation and totality on `C_α` -/

section Sep

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)} (hS : HSHull S) (hG : IsGenericM S G)
include hS hG

/-- `g_{β,n} j = g_{β,n} k` iff the generic values at `j` and `k` have the same value. -/
theorem eqAt_gVal {β : Stage} (hβ : StIn S β) (n j k : ℕ) :
    EqAt (gVal S G (β, n)) (natZ j) (natZ k) ↔
      vVal S G (cOf S G β n j) = vVal S G (cOf S G β n k) := by
  constructor
  · rintro ⟨y, h1, h2⟩
    obtain ⟨j', e1⟩ := (mem_gVal hS hG hβ).1 h1
    obtain ⟨k', e2⟩ := (mem_gVal hS hG hβ).1 h2
    obtain ⟨a1, b1⟩ := ZFSet.pair_inj.1 e1
    obtain ⟨a2, b2⟩ := ZFSet.pair_inj.1 e2
    obtain rfl := natZ_injective a1
    obtain rfl := natZ_injective a2
    rw [← b1, ← b2]
  · intro h
    exact ⟨_, (mem_gVal hS hG hβ).2 ⟨j, rfl⟩, (mem_gVal hS hG hβ).2 ⟨k, by rw [h]⟩⟩

/-- **Separation.** For a stage `α` in `S` and rows `n ≠ m`, some pair `(j, k)` has
`g_{α,n} j = g_{α,n} k` and `g_{α,m} j ≠ g_{α,m} k`. -/
theorem exists_eqAt_sep {α : Stage} (hα : StIn S α) {n m : ℕ} (hnm : n ≠ m) :
    ∃ j k : ℕ, EqAt (gVal S G (α, n)) (natZ j) (natZ k) ∧
      ¬ EqAt (gVal S G (α, m)) (natZ j) (natZ k) := by
  obtain ⟨v₀, v₁, h0, h1, hne⟩ : ∃ v₀ v₁ : Val, Val.Typed α v₀ ∧ Val.Typed α v₁ ∧
      vVal S G v₀ ≠ vVal S G v₁ := by
    by_cases hpos : α = ⊥
    · subst hpos
      refine ⟨Sum.inl false, Sum.inl true, rfl, rfl, ?_⟩
      rw [vVal_inl hS hG, vVal_inl hS hG]
      exact fun h ↦ absurd (boolZ_inj.1 h) (by decide)
    · refine ⟨Sum.inr (⊥, 0), Sum.inr (⊥, 1), bot_lt_iff_ne_bot.2 hpos,
        bot_lt_iff_ne_bot.2 hpos, ?_⟩
      rw [vVal_inr, vVal_inr]
      exact gVal_bot_ne hS hG (by decide)
  obtain ⟨j, hj1, hj2⟩ := exists_cOf_two hS hG hα hnm h0 h0
  obtain ⟨k, hk1, hk2⟩ := exists_cOf_two hS hG hα hnm h0 h1
  refine ⟨j, k, (eqAt_gVal hS hG hα n j k).2 (by rw [hj1, hk1]), fun h ↦ hne ?_⟩
  have h' := (eqAt_gVal hS hG hα m j k).1 h
  rwa [hj2, hk2] at h'

/-- **L12: `LtC` is total on each `C_α`** (`α` a stage in `S`). With `LtC.irrefl` and
`LtC.trans`, `LtC` is a strict linear order on `C_α`. -/
theorem ltC_total_CVal {α : Stage} (hα : StIn S α) {g h : ZFSet.{0}} (hg : g ∈ CVal S G α)
    (hh : h ∈ CVal S G α) (hne : g ≠ h) : LtC g h ∨ LtC h g := by
  obtain ⟨n, rfl⟩ := (mem_CVal hS hG).1 hg
  obtain ⟨m, rfl⟩ := (mem_CVal hS hG).1 hh
  have hnm : n ≠ m := fun e ↦ hne (by rw [e])
  obtain ⟨j, k, h1, h2⟩ := exists_eqAt_sep hS hG hα hnm
  exact ltC_or_ltC_of_ne_at
    ⟨natZ j, natZ_mem_omega j, natZ k, natZ_mem_omega k, fun h ↦ h2 (h.1 h1)⟩

end Sep

/-! ### The explicit formula

Builders in the **backwards** variable order of `DefBy`: variable `0` is the newest bound
variable (`Matrix.vecCons`). -/

section Formula

variable {N : ZFSet.{0}} {n : ℕ}

/-- `v a ∈ v b`. -/
def memA (a b : Fin n) : Lset.BoundedFormula Empty n :=
  Term.mem (bv Lset (Fin.rev a)) (bv Lset (Fin.rev b))

/-- `v a = v b`. -/
def eqA (a b : Fin n) : Lset.BoundedFormula Empty n :=
  Term.bdEqual (bv Lset (Fin.rev a)) (bv Lset (Fin.rev b))

/-- `(v a, v b) ∈ v c`. -/
def pairInA (a b c : Fin n) : Lset.BoundedFormula Empty n :=
  reindex pairInBF (Fin.rev ∘ ![a, b, c])

/-- `v a = (v b, v c)`. -/
def isPairA (a b c : Fin n) : Lset.BoundedFormula Empty n :=
  reindex isPairBF (Fin.rev ∘ ![a, b, c])

/-- `EqAt (v g) (v j) (v k)`: `∃ y, (v j, y) ∈ v g ∧ (v k, y) ∈ v g`. -/
def eqAtBF (g j k : Fin n) : Lset.BoundedFormula Empty n :=
  ∃' (pairInA j.succ 0 g.succ ⊓ pairInA k.succ 0 g.succ)

/-- `∃ x ∈ v w, φ`. -/
def exMemBF (w : Fin n) (φ : Lset.BoundedFormula Empty (n + 1)) : Lset.BoundedFormula Empty n :=
  ∃' (memA 0 w.succ ⊓ φ)

/-- `∀ x ∈ v w, φ`. -/
def allMemBF (w : Fin n) (φ : Lset.BoundedFormula Empty (n + 1)) : Lset.BoundedFormula Empty n :=
  ∀' ((memA 0 w.succ).imp φ)

theorem defBy_eqAtBF (hN : N.IsTransitive) (g j k : Fin n) :
    DefBy N (eqAtBF g j k) fun v ↦ EqAt (v g) (v j) (v k) := by
  refine (((DefBy.pairIn hN j.succ 0 g.succ).and (DefBy.pairIn hN k.succ 0 g.succ)).ex).of_iff
    fun v hv ↦ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
  exact ⟨fun ⟨y, _, h1, h2⟩ ↦ ⟨y, h1, h2⟩,
    fun ⟨y, h1, h2⟩ ↦ ⟨y, (mem_of_pair_mem_N hN (hN.mem_trans h1 (hv g))).2, h1, h2⟩⟩

/-- Bounded `∃`: the witness is in `N` because `N` is transitive. -/
theorem defBy_exMem (hN : N.IsTransitive) (w : Fin n) {φ : Lset.BoundedFormula Empty (n + 1)}
    {R : (Fin (n + 1) → ZFSet.{0}) → Prop} (h : DefBy N φ R) :
    DefBy N (exMemBF w φ) fun v ↦ ∃ x ∈ v w, R (Matrix.vecCons x v) := by
  refine (((DefBy.mem 0 w.succ).and h).ex).of_iff fun v hv ↦ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
  exact ⟨fun ⟨x, _, hx, hR⟩ ↦ ⟨x, hx, hR⟩,
    fun ⟨x, hx, hR⟩ ↦ ⟨x, hN.mem_trans hx (hv w), hx, hR⟩⟩

/-- Bounded `∀`. -/
theorem defBy_allMem (hN : N.IsTransitive) (w : Fin n) {φ : Lset.BoundedFormula Empty (n + 1)}
    {R : (Fin (n + 1) → ZFSet.{0}) → Prop} (h : DefBy N φ R) :
    DefBy N (allMemBF w φ) fun v ↦ ∀ x ∈ v w, R (Matrix.vecCons x v) := by
  refine (((DefBy.mem 0 w.succ).imp h).all).of_iff fun v hv ↦ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_succ]
  exact ⟨fun H x hx ↦ H x (hN.mem_trans hx (hv w)) hx, fun H x _ hx ↦ H x hx⟩

/-- **The explicit formula of `LtCw`**, in the variables `(w, g, h)` (backwards: `w` is
variable `0`). Under the binders the context is `(k', j', k, j, w, g, h)`. -/
def ltCF : Lset.BoundedFormula Empty 3 :=
  exMemBF 0 (exMemBF 1 (∼(eqAtBF 3 1 0) ⊓ (eqAtBF 4 1 0 ⊓ allMemBF 2 (allMemBF 3
    ((memA 1 3 ⊔ (eqA 1 3 ⊓ memA 0 2)).imp ((eqAtBF 5 1 0).iff (eqAtBF 6 1 0)))))))

/-- **`ltCF` defines `LtCw` in every transitive `N`**, variable order `(w, g, h)`. -/
theorem defBy_ltCF (hN : N.IsTransitive) :
    DefBy N ltCF fun v ↦ LtCw (v 0) (v 1) (v 2) := by
  have h7 : DefBy N ((memA 1 3 ⊔ (eqA 1 3 ⊓ memA 0 2)).imp ((eqAtBF 5 1 0).iff (eqAtBF 6 1 0)))
      fun u : Fin 7 → ZFSet.{0} ↦ (u 1 ∈ u 3 ∨ (u 1 = u 3 ∧ u 0 ∈ u 2)) →
        (EqAt (u 5) (u 1) (u 0) ↔ EqAt (u 6) (u 1) (u 0)) :=
    ((DefBy.mem 1 3).or ((DefBy.eq 1 3).and (DefBy.mem 0 2))).imp
      ((defBy_eqAtBF hN 5 1 0).iff (defBy_eqAtBF hN 6 1 0))
  have h5 := defBy_allMem hN (2 : Fin 5) (defBy_allMem hN (3 : Fin 6) h7)
  have h3 := defBy_exMem hN (0 : Fin 3) (defBy_exMem hN (1 : Fin 4)
    (((defBy_eqAtBF hN (3 : Fin 5) 1 0).not).and ((defBy_eqAtBF hN (4 : Fin 5) 1 0).and h5)))
  exact h3

end Formula

end OnbCohen.HS
