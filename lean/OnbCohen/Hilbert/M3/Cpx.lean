import OnbCohen.Hilbert.M3.Cuts

/-!
# Complex codes inside the M3 sentence

A complex code is a Kuratowski pair of Dedekind cuts. The coordinate binder lets a formula
use both cuts when the original variable is guarded by `IsCpx`.
-/

open FirstOrder Language
open OnbCohen.Forcing OnbCohen.Cohen

namespace OnbCohen.Hilbert

variable {N : ZFSet.{0}}

/-- In variables `(w, c)`, the code `c` is a pair of Dedekind cuts. -/
@[irreducible]
def isCpxBF : Lset.BoundedFormula Empty 2 :=
  ∃' (∃' (reindex isPairBF (Fin.rev ∘ ![3, 1, 0]) ⊓
    reindex isCutBF (Fin.rev ∘ ![2, 1] ∘ Fin.rev) ⊓
    reindex isCutBF (Fin.rev ∘ ![2, 0] ∘ Fin.rev)))

/-- Meaning of `isCpxBF` with `w = ω`. -/
theorem defByOn_isCpxBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega) isCpxBF fun v ↦ IsCpx N (v 1) := by
  rw [isCpxBF]
  have hx := (defByOn_isCutBF hN hω hI).substW (![2, 1] : Fin 2 → Fin 4)
  have hy := (defByOn_isCutBF hN hω hI).substW (![2, 0] : Fin 2 → Fin 4)
  have pair := (DefBy.isPair hN (3 : Fin 4) 1 0).defByOn (fun v ↦ v 2 = ZFSet.omega)
  have hEx := (((pair.and hx).and hy).ex_tail (C := fun v ↦ v 1 = ZFSet.omega)).ex_tail
    (C := fun v ↦ v 0 = ZFSet.omega)
  refine hEx.of_iff fun v hv _ ↦ ?_
  constructor
  · rintro ⟨x, _, y, _, ⟨heq, hx⟩, hy⟩
    exact ⟨hv 1, x, y, hx, hy, heq⟩
  · rintro ⟨_, x, y, hx, hy, heq⟩
    exact ⟨x, hx.1, y, hy.1, ⟨heq, hx⟩, hy⟩

/-- Bind the two coordinates of the complex variable at index `c`. The body reads the
imaginary coordinate first, then the real coordinate, then the original variables. -/
@[irreducible]
def cpxCoordsBF {k : ℕ} (c : Fin k) (φ : Lset.BoundedFormula Empty (k + 1 + 1)) :
    Lset.BoundedFormula Empty k :=
  ∃' (∃' (reindex isPairBF (Fin.rev ∘ ![c.succ.succ, 1, 0]) ⊓ φ))

theorem IsCpx.coords {c : ZFSet.{0}} (hc : IsCpx N c) :
    IsCut N (fstZ c) ∧ IsCut N (sndZ c) ∧ c = ZFSet.pair (fstZ c) (sndZ c) := by
  obtain ⟨_, x, y, hx, hy, rfl⟩ := hc
  simpa only [fstZ_pair, sndZ_pair] using
    (show IsCut N x ∧ IsCut N y ∧ ZFSet.pair x y = ZFSet.pair x y from ⟨hx, hy, rfl⟩)

/-- Meaning of `cpxCoordsBF` under a guard that supplies a complex code at `c`. -/
theorem defByOn_cpxCoordsBF {k : ℕ} {C : (Fin k → ZFSet.{0}) → Prop}
    {φ : Lset.BoundedFormula Empty (k + 1 + 1)} {R : (Fin (k + 1 + 1) → ZFSet.{0}) → Prop}
    (hN : N.IsTransitive) (c : Fin k) (hc : ∀ v, C v → IsCpx N (v c))
    (hφ : DefByOn N
      (fun u ↦ C (Matrix.vecTail (Matrix.vecTail u)) ∧ IsCut N (u 1) ∧ IsCut N (u 0)) φ R) :
    DefByOn N C (cpxCoordsBF c φ) fun v ↦
      R (Matrix.vecCons (sndZ (v c)) (Matrix.vecCons (fstZ (v c)) v)) := by
  rw [cpxCoordsBF]
  have hp := (DefBy.isPair (N := N) hN c.succ.succ 1 0).defByOn
    (fun u ↦ C (Matrix.vecTail (Matrix.vecTail u)))
  have hbody := hp.and_of (hφ.mono fun u _ ⟨hu, hp⟩ ↦ by
    have h := (hc _ hu).coords
    change IsCut N (fstZ (u c.succ.succ)) ∧ IsCut N (sndZ (u c.succ.succ)) ∧ _ at h
    rw [hp, fstZ_pair, sndZ_pair] at h
    exact ⟨hu, h.1, h.2.1⟩)
  refine ((hbody.ex_tail (C := C ∘ Matrix.vecTail)).ex_tail (C := C)).of_iff fun v _ hv ↦ ?_
  obtain ⟨hx, hy, heq⟩ := (hc v hv).coords
  change (∃ x ∈ N, ∃ y ∈ N, v c = ZFSet.pair x y ∧
    R (Matrix.vecCons y (Matrix.vecCons x v))) ↔ _
  constructor
  · rintro ⟨x, _, y, _, hxy, hR⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 (hxy.symm.trans heq)
    exact hR
  · exact fun hR ↦ ⟨_, hx.1, _, hy.1, heq, hR⟩

/-- Bind the coordinates of the three complex codes in `(w, c₁, c₂, c₃)`.
The body sees `(y₃, x₃, y₂, x₂, y₁, x₁, w, c₁, c₂, c₃)`. -/
@[irreducible]
def cpxBinaryBF (φ : Lset.BoundedFormula Empty 10) : Lset.BoundedFormula Empty 4 :=
  cpxCoordsBF 1 (cpxCoordsBF 4 (cpxCoordsBF 7 φ))

/-- Meaning of `cpxBinaryBF` under a complex-code guard on the three codes. -/
theorem defByOn_cpxBinaryBF {φ : Lset.BoundedFormula Empty 10}
    {R : (Fin 10 → ZFSet.{0}) → Prop} (hN : N.IsTransitive)
    (hφ : DefByOn N (fun u ↦ u 6 = ZFSet.omega ∧ ∀ i : Fin 6, IsCut N (u (i.castAdd 4))) φ R) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsCpx N (v 1) ∧ IsCpx N (v 2) ∧ IsCpx N (v 3))
      (cpxBinaryBF φ) fun v ↦ R
        (Matrix.vecCons (sndZ (v 3)) (Matrix.vecCons (fstZ (v 3))
          (Matrix.vecCons (sndZ (v 2)) (Matrix.vecCons (fstZ (v 2))
            (Matrix.vecCons (sndZ (v 1)) (Matrix.vecCons (fstZ (v 1)) v)))))) := by
  rw [cpxBinaryBF]
  refine defByOn_cpxCoordsBF hN 1 (fun _ h ↦ h.2.1)
    (defByOn_cpxCoordsBF hN 4 (fun _ h ↦ h.1.2.2.1)
      (defByOn_cpxCoordsBF hN 7 (fun _ h ↦ h.1.1.2.2.2) (hφ.mono fun _ _ h ↦ ?_)))
  refine ⟨h.1.1.1.1, fun i ↦ ?_⟩
  fin_cases i
  · exact h.2.2
  · exact h.2.1
  · exact h.1.2.2
  · exact h.1.2.1
  · exact h.1.1.2.2
  · exact h.1.1.2.1

/-- In variables `(w, c₁, c₂, c₃)`, both coordinates of `c₃` are the sums of the
corresponding coordinates of `c₁` and `c₂`. -/
@[irreducible]
def cpxAddBF : Lset.BoundedFormula Empty 4 :=
  cpxBinaryBF (reindex cutAddBF (Fin.rev ∘ ![6, 5, 3, 1] ∘ Fin.rev) ⊓
    reindex cutAddBF (Fin.rev ∘ ![6, 4, 2, 0] ∘ Fin.rev))

/-- Meaning of `cpxAddBF` for complex codes in `N`. -/
theorem defByOn_cpxAddBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsCpx N (v 1) ∧ IsCpx N (v 2) ∧ IsCpx N (v 3))
      cpxAddBF fun v ↦ decC (v 3) = decC (v 1) + decC (v 2) := by
  rw [cpxAddBF]
  have hr := ((defByOn_cutAddBF hN hω hI).subst (![6, 5, 3, 1] : Fin 4 → Fin 10)).mono
    (C' := fun u ↦ u 6 = ZFSet.omega ∧ ∀ i : Fin 6, IsCut N (u (i.castAdd 4)))
    fun _ _ h ↦ ⟨h.1, h.2 5, h.2 3, h.2 1⟩
  have hi := ((defByOn_cutAddBF hN hω hI).subst (![6, 4, 2, 0] : Fin 4 → Fin 10)).mono
    (C' := fun u ↦ u 6 = ZFSet.omega ∧ ∀ i : Fin 6, IsCut N (u (i.castAdd 4)))
    fun _ _ h ↦ ⟨h.1, h.2 4, h.2 2, h.2 0⟩
  refine (defByOn_cpxBinaryBF hN (hr.and hi)).of_iff fun _ _ _ ↦ ?_
  rw [Complex.ext_iff, Complex.add_re, Complex.add_im]
  exact Iff.rfl

/-- In variables `(w, c, c')`, the real cuts are equal and the imaginary cuts
are negatives of each other. -/
@[irreducible]
def cpxConjBF : Lset.BoundedFormula Empty 3 :=
  cpxCoordsBF 1 (cpxCoordsBF 4
    ((Term.bdEqual (bv Lset (Fin.rev 3)) (bv Lset (Fin.rev 1))) ⊓
      reindex cutNegBF (Fin.rev ∘ ![4, 2, 0] ∘ Fin.rev)))

/-- Meaning of `cpxConjBF` for complex codes in `N`. -/
theorem defByOn_cpxConjBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsCpx N (v 1) ∧ IsCpx N (v 2))
      cpxConjBF fun v ↦ starRingEnd ℂ (decC (v 1)) = decC (v 2) := by
  rw [cpxConjBF]
  have h := defByOn_cpxCoordsBF hN 1
    (C := fun v : Fin 3 → ZFSet.{0} ↦
      v 0 = ZFSet.omega ∧ IsCpx N (v 1) ∧ IsCpx N (v 2)) (fun _ h ↦ h.2.1)
    (defByOn_cpxCoordsBF hN 4 (fun _ h ↦ h.1.2.2)
      (((DefBy.eq 3 1).defByOn _).and
        (((defByOn_cutNegBF hN hω hI).subst (![4, 2, 0] : Fin 3 → Fin 7)).mono
          fun _ _ h ↦ ⟨h.1.1.1, h.1.2.2, h.2.2⟩)))
  refine h.of_iff fun v _ hv ↦ ?_
  change (fstZ (v 1) = fstZ (v 2) ∧ dec (sndZ (v 2)) = -dec (sndZ (v 1))) ↔ _
  rw [Complex.ext_iff]
  change _ ↔ dec (fstZ (v 1)) = dec (fstZ (v 2)) ∧
    -dec (sndZ (v 1)) = dec (sndZ (v 2))
  exact and_congr (⟨congrArg dec, dec_injective hv.2.1.coords.1 hv.2.2.coords.1⟩)
    ⟨Eq.symm, Eq.symm⟩

end OnbCohen.Hilbert
