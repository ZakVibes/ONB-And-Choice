import OnbCohen.Hilbert.M3.Cpx

/-!
# Gaussian rational codes and order on the real coordinate

The named Gaussian constants are available directly as code equalities. Their decoded versions
match the scalar predicates used by `IsIPS`.
-/

open FirstOrder Language
open OnbCohen.Forcing OnbCohen.Cohen

namespace OnbCohen.Hilbert

variable {N : ZFSet.{0}}

/-- In variables `(w, c)`, the code `c` is a pair of rational cuts whose two rational
parameters satisfy the respective unary formulas. -/
@[irreducible]
def gaussPairBF (A B : Lset.BoundedFormula Empty 1) : Lset.BoundedFormula Empty 2 :=
  ∃' (∃' (∃' (∃' (reindex isPairBF (Fin.rev ∘ ![5, 1, 0]) ⊓
    reindex isCutOfRatBF (Fin.rev ∘ ![4, 1, 3] ∘ Fin.rev) ⊓
    reindex isCutOfRatBF (Fin.rev ∘ ![4, 0, 2] ∘ Fin.rev) ⊓
    reindex A (Fin.rev ∘ ![3] ∘ Fin.rev) ⊓ reindex B (Fin.rev ∘ ![2] ∘ Fin.rev)))))

/-- Meaning of `gaussPairBF` when the unary formulas test the indicated rational parameters. -/
theorem defByOn_gaussPairBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N)
    {A B : Lset.BoundedFormula Empty 1} {P Q : ℚ → Prop} {PA QB : (Fin 1 → ZFSet.{0}) → Prop}
    (hA : DefBy N A PA) (hB : DefBy N B QB)
    (hp : ∀ a : ℚ, PA ![ratZ a] ↔ P a) (hq : ∀ b : ℚ, QB ![ratZ b] ↔ Q b) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega) (gaussPairBF A B) fun v ↦
      ∃ a b : ℚ, v 1 = cpxRatCut a b ∧ P a ∧ Q b := by
  rw [gaussPairBF]
  have hpairs := (DefBy.isPair hN (5 : Fin 6) 1 0).defByOn (fun v ↦ v 4 = ZFSet.omega)
  have hfirst := (defByOn_isCutOfRatBF hN hω hI).substW (![4, 1, 3] : Fin 3 → Fin 6)
  have hsecond := (defByOn_isCutOfRatBF hN hω hI).substW (![4, 0, 2] : Fin 3 → Fin 6)
  have htestsA := (hA.subst (![3] : Fin 1 → Fin 6)).defByOn (fun v ↦ v 4 = ZFSet.omega)
  have htestsB := (hB.subst (![2] : Fin 1 → Fin 6)).defByOn (fun v ↦ v 4 = ZFSet.omega)
  have h := (((hpairs.and hfirst).and hsecond).and htestsA).and htestsB
  refine ((((h.ex_tail (C := fun v ↦ v 3 = ZFSet.omega)).ex_tail
    (C := fun v ↦ v 2 = ZFSet.omega)).ex_tail (C := fun v ↦ v 1 = ZFSet.omega)).ex_tail
    (C := fun v ↦ v 0 = ZFSet.omega)).of_iff fun v hv _ ↦ ?_
  have hrat := ratZ_mem_of_insertClosed hI (empty_mem_of_omega_mem hN hω)
  have singleton {k : ℕ} (ys : Fin k → ZFSet.{0}) (i : Fin k) :
      (fun j : Fin 1 ↦ ys (![i] j)) = ![ys i] := by
    funext j
    fin_cases j
    rfl
  constructor
  · rintro ⟨a, _, b, _, x, _, y, _, ⟨⟨⟨⟨hpair, ⟨a', ha, hx⟩⟩, ⟨b', hb, hy⟩⟩, hpa⟩, hqb⟩⟩
    subst_vars
    exact ⟨a', b', hpair, (hp a').1 (by simpa only [singleton] using! hpa),
      (hq b').1 (by simpa only [singleton] using! hqb)⟩
  · rintro ⟨a, b, hc, ha, hb⟩
    have hpair : cpxRatCut a b ∈ N := hc ▸ hv 1
    obtain ⟨hx, hy⟩ := mem_of_pair_mem_N hN (a := ratCut a) (b := ratCut b) hpair
    refine ⟨_, hrat a, _, hrat b, _, hx, _, hy,
      ⟨⟨⟨⟨hc, ⟨a, rfl, rfl⟩⟩, ⟨b, rfl, rfl⟩⟩, ?_⟩, ?_⟩⟩
    · simpa only [singleton] using! (hp a).2 ha
    · simpa only [singleton] using! (hq b).2 hb

/-- In variables `(w, c)`, the code `c` is the Gaussian constant `a + b i`.
M3 uses the natural pairs `(0, 0)` and `(1, 0)`. -/
@[irreducible]
def isGaussBF (a b : ℕ) : Lset.BoundedFormula Empty 2 :=
  gaussPairBF (isRatConstBF a) (isRatConstBF b)

/-- Meaning of `isGaussBF` as a code equality, with `w = ω`. -/
theorem defByOn_isGaussBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N)
    (a b : ℕ) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega) (isGaussBF a b) fun v ↦
      v 1 = cpxRatCut (a : ℚ) (b : ℚ) := by
  rw [isGaussBF]
  have ha := defBy_isRatConstBF hN hω hI a
  have hb := defBy_isRatConstBF hN hω hI b
  have h := defByOn_gaussPairBF hN hω hI ha hb
    (fun r ↦ show ratZ r = ratZ (a : ℚ) ↔ r = (a : ℚ) from ratZ_injective.eq_iff)
    (fun r ↦ show ratZ r = ratZ (b : ℚ) ↔ r = (b : ℚ) from ratZ_injective.eq_iff)
  exact h.of_iff fun _ _ _ ↦ ⟨fun ⟨_, _, h, rfl, rfl⟩ ↦ h, fun h ↦ ⟨_, _, h, rfl, rfl⟩⟩

/-- Meaning of `isGaussBF` after decoding a complex code. -/
theorem defByOn_isGaussBF_dec (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N)
    (a b : ℕ) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsCpx N (v 1)) (isGaussBF a b) fun v ↦
      decC (v 1) = ((a : ℚ) : ℂ) + ((b : ℚ) : ℂ) * Complex.I :=
  ((defByOn_isGaussBF hN hω hI a b).mono fun _ _ h ↦ h.1).of_iff fun _ _ h ↦
    ⟨fun heq ↦ heq.symm ▸ decC_cpxRatCut _ _, eq_cpxRatCut_of_isCpx h.2⟩

/-- In variables `(w, c)`, the complex code `c` has two rational coordinates. -/
@[irreducible]
def isGaussRatBF : Lset.BoundedFormula Empty 2 := gaussPairBF ⊤ ⊤

/-- Meaning of `isGaussRatBF` for complex codes in `N`. -/
theorem defByOn_isGaussRatBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsCpx N (v 1)) isGaussRatBF fun v ↦
      ∃ a b : ℚ, decC (v 1) = (a : ℂ) + (b : ℂ) * Complex.I := by
  rw [isGaussRatBF]
  have h := defByOn_gaussPairBF hN hω hI (P := fun _ ↦ True) (Q := fun _ ↦ True)
    DefBy.top DefBy.top (fun _ ↦ Iff.rfl) (fun _ ↦ Iff.rfl)
  refine (h.mono fun _ _ h ↦ h.1).of_iff fun v _ hv ↦ ?_
  exact ⟨fun ⟨a, b, heq, _, _⟩ ↦ ⟨a, b, heq.symm ▸ decC_cpxRatCut _ _⟩,
    fun ⟨a, b, heq⟩ ↦ ⟨a, b, eq_cpxRatCut_of_isCpx hv.2 heq, trivial, trivial⟩⟩

/-- In variables `(w, c)`, the real coordinate of the complex code `c` is nonnegative. -/
@[irreducible]
def reNonnegBF : Lset.BoundedFormula Empty 2 :=
  cpxCoordsBF 1 (reindex nonnegBF (Fin.rev ∘ ![2, 1] ∘ Fin.rev))

/-- Meaning of `reNonnegBF` for complex codes in `N`. -/
theorem defByOn_reNonnegBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsCpx N (v 1)) reNonnegBF fun v ↦
      0 ≤ (decC (v 1)).re := by
  rw [reNonnegBF]
  exact defByOn_cpxCoordsBF hN 1 (fun _ h ↦ h.2)
    (((defByOn_nonnegBF hN hω hI).subst (![2, 1] : Fin 2 → Fin 4)).mono
      fun _ _ h ↦ ⟨h.1.1, h.2.1⟩)

/-- In variables `(w, c, ε)`, some rational outside the real cut of `c` is strictly
below `ε * ε`, with `ε` a rational code. -/
@[irreducible]
def reLtSqBF : Lset.BoundedFormula Empty 3 :=
  cpxCoordsBF 1 (∃' (∼(memBF 0 2) ⊓
    reindex ratLtMulBF (Fin.rev ∘ ![3, 5, 5, 0] ∘ Fin.rev)))

/-- Meaning of `reLtSqBF` for complex codes in `N`. It also certifies the rational code. -/
theorem defByOn_reLtSqBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsCpx N (v 1)) reLtSqBF fun v ↦
      ∃ ε : ℚ, v 2 = ratZ ε ∧ (decC (v 1)).re < (ε : ℝ)^2 := by
  rw [reLtSqBF]
  have hmul := (defByOn_ratLtMulBF hN hω hI).substW (![3, 5, 5, 0] : Fin 4 → Fin 6)
  have hex := (((DefBy.mem 0 2).not.defByOn _).and hmul).ex_tail
    (C := fun v ↦ v 2 = ZFSet.omega)
  have hc := defByOn_cpxCoordsBF hN 1
    (C := fun v : Fin 3 → ZFSet.{0} ↦ v 0 = ZFSet.omega ∧ IsCpx N (v 1)) (fun _ h ↦ h.2)
    (hex.mono fun _ _ h ↦ h.1.1)
  refine hc.of_iff fun v _ hv ↦ ?_
  have hr := hv.2.coords.1
  have hrat := ratZ_mem_of_insertClosed hI (empty_mem_of_omega_mem hN hω)
  constructor
  · rintro ⟨_, _, hout, a, b, q, ha, hb, rfl, hq⟩
    have hab : b = a := ratZ_injective (hb.symm.trans ha)
    subst b
    refine ⟨a, ha, lt_of_le_of_lt ((dec_le_iff hr q).2 hout) ?_⟩
    rw [pow_two]
    exact_mod_cast hq
  · rintro ⟨a, ha, hlt⟩
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hlt
    rw [pow_two] at hq₂
    exact ⟨_, hrat q, (dec_le_iff hr q).1 hq₁.le, a, a, q, ha, ha, rfl, by exact_mod_cast hq₂⟩

end OnbCohen.Hilbert
