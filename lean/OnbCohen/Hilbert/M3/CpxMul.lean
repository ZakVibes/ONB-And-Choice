import OnbCohen.Hilbert.M3.Cpx

/-!
# Complex multiplication inside the M3 sentence

Each output coordinate is specified by a sum of rational lower bounds for two products.
The products themselves are only tested by their lower bounds, so no intermediate cuts
need to exist in the model.
-/

open FirstOrder Language
open OnbCohen.Forcing OnbCohen.Cohen

namespace OnbCohen.Hilbert

variable {N : ZFSet.{0}}

/-- In variables `(w, r₁, r₂, s₁, s₂, t)`, a rational belongs to `t` exactly when
it is strictly below a sum of rational witnesses for `P(r₁,r₂)` and `Q(s₁,s₂)`.
The comparisons take their arguments in order `(w, q, r, s)`. -/
@[irreducible]
def cutSumBelowBF (P Q : Lset.BoundedFormula Empty 4) : Lset.BoundedFormula Empty 6 :=
  ∀' ((memBF 0 6).iff (∃' (∃'
    (reindex P (Fin.rev ∘ ![3, 1, 4, 5] ∘ Fin.rev) ⊓
      reindex Q (Fin.rev ∘ ![3, 0, 6, 7] ∘ Fin.rev) ⊓
      reindex ratLtSumBF (Fin.rev ∘ ![3, 1, 0, 2] ∘ Fin.rev)))))

/-- Meaning of `cutSumBelowBF` when each comparison defines rational lower bounds
of a function of two cut values. -/
theorem defByOn_cutSumBelowBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) {P Q : Lset.BoundedFormula Empty 4} {f g : ℝ → ℝ → ℝ}
    (hP : DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsCut N (v 2) ∧ IsCut N (v 3)) P fun v ↦
      ∃ q : ℚ, v 1 = ratZ q ∧ (q : ℝ) < f (dec (v 2)) (dec (v 3)))
    (hQ : DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsCut N (v 2) ∧ IsCut N (v 3)) Q fun v ↦
      ∃ q : ℚ, v 1 = ratZ q ∧ (q : ℝ) < g (dec (v 2)) (dec (v 3))) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ ∀ i : Fin 5, IsCut N (v i.succ))
      (cutSumBelowBF P Q) fun v ↦
        dec (v 5) = f (dec (v 1)) (dec (v 2)) + g (dec (v 3)) (dec (v 4)) := by
  rw [cutSumBelowBF]
  let G (v : Fin 6 → ZFSet.{0}) := v 0 = ZFSet.omega ∧ ∀ i : Fin 5, IsCut N (v i.succ)
  have hp := (hP.subst (![3, 1, 4, 5] : Fin 4 → Fin 9)).mono
    (C' := G ∘ Matrix.vecTail ∘ Matrix.vecTail ∘ Matrix.vecTail)
    fun _ _ h ↦ ⟨h.1, h.2 0, h.2 1⟩
  have hq := (hQ.subst (![3, 0, 6, 7] : Fin 4 → Fin 9)).mono
    (C' := G ∘ Matrix.vecTail ∘ Matrix.vecTail ∘ Matrix.vecTail)
    fun _ _ h ↦ ⟨h.1, h.2 2, h.2 3⟩
  have hsum := ((defByOn_ratLtSumBF hN hω hI).substW (![3, 1, 0, 2] : Fin 4 → Fin 9)).mono
    (C' := G ∘ Matrix.vecTail ∘ Matrix.vecTail ∘ Matrix.vecTail) fun _ _ h ↦ h.1
  have hex := (((hp.and hq).and hsum).ex_tail (C := G ∘ Matrix.vecTail ∘ Matrix.vecTail)).ex_tail
    (C := G ∘ Matrix.vecTail)
  have hall := (((DefBy.mem 0 6).defByOn _).iff hex).all_tail (C := G)
  have hrat := ratZ_mem_of_insertClosed hI (empty_mem_of_omega_mem hN hω)
  refine hall.of_iff fun v _ hv ↦ ?_
  apply Iff.trans _ (cut_eq_iff_forall_mem (hv.2 4) hrat)
  refine forall_congr' fun q ↦ forall_congr' fun _ ↦ iff_congr Iff.rfl ?_
  constructor
  · rintro ⟨x, _, y, _, ⟨⟨a, ha, hla⟩, ⟨b, hb, hlb⟩⟩, a', b', t, ha', hb', rfl, ht⟩
    have ea := ratZ_injective (ha'.symm.trans ha)
    have eb := ratZ_injective (hb'.symm.trans hb)
    exact ⟨t, rfl, (rat_lt_add_iff t _ _).2 ⟨a, b, hla, hlb, ea ▸ eb ▸ ht⟩⟩
  · rintro ⟨t, rfl, ht⟩
    obtain ⟨a, b, ha, hb, hab⟩ := (rat_lt_add_iff t _ _).1 ht
    exact ⟨ratZ a, hrat a, ratZ b, hrat b, ⟨⟨a, rfl, ha⟩, ⟨b, rfl, hb⟩⟩,
      a, b, t, rfl, rfl, rfl, hab⟩

/-- In variables `(w, c₁, c₂, c₃)`, the real cut of `c₃` is specified by
`x₁*x₂ + (-(y₁*y₂))` and the imaginary cut by `x₁*y₂ + y₁*x₂`. -/
@[irreducible]
def cpxMulBF : Lset.BoundedFormula Empty 4 :=
  cpxBinaryBF
    (reindex (cutSumBelowBF ltProdBF ltNegProdBF) (Fin.rev ∘ ![6, 5, 3, 4, 2, 1] ∘ Fin.rev) ⊓
      reindex (cutSumBelowBF ltProdBF ltProdBF) (Fin.rev ∘ ![6, 5, 2, 4, 3, 0] ∘ Fin.rev))

/-- Meaning of `cpxMulBF` for complex codes in `N`. -/
theorem defByOn_cpxMulBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsCpx N (v 1) ∧ IsCpx N (v 2) ∧ IsCpx N (v 3))
      cpxMulBF fun v ↦ decC (v 3) = decC (v 1) * decC (v 2) := by
  rw [cpxMulBF]
  have hp := defByOn_ltProdBF hN hω hI
  have hn := defByOn_ltNegProdBF hN hω hI
  have hreal := ((defByOn_cutSumBelowBF hN hω hI (f := (· * ·)) (g := fun x y ↦ -(x * y))
    hp hn).subst (![6, 5, 3, 4, 2, 1] : Fin 6 → Fin 10)).mono
    (C' := fun u ↦ u 6 = ZFSet.omega ∧ ∀ i : Fin 6, IsCut N (u (i.castAdd 4)))
    fun _ _ h ↦ ⟨h.1, fun i ↦ by
      fin_cases i
      exacts [h.2 5, h.2 3, h.2 4, h.2 2, h.2 1]⟩
  have himag := ((defByOn_cutSumBelowBF hN hω hI (f := (· * ·)) (g := (· * ·))
    hp hp).subst (![6, 5, 2, 4, 3, 0] : Fin 6 → Fin 10)).mono
    (C' := fun u ↦ u 6 = ZFSet.omega ∧ ∀ i : Fin 6, IsCut N (u (i.castAdd 4)))
    fun _ _ h ↦ ⟨h.1, fun i ↦ by
      fin_cases i
      exacts [h.2 5, h.2 2, h.2 4, h.2 3, h.2 0]⟩
  refine (defByOn_cpxBinaryBF hN (hreal.and himag)).of_iff fun _ _ _ ↦ ?_
  rw [Complex.ext_iff, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]
  rfl

end OnbCohen.Hilbert
