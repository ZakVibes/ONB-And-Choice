import OnbCohen.Hilbert.M3.IpsDistance

/-!
# Positive radii and closed subsets of a coded inner product space

A subset is closed if it contains each point of the carrier that is approximated by its
elements within every positive rational radius. All quantifiers in the formula range over
the model. Transitivity and finite-set closure supply the witnesses in the reverse direction.
-/

open FirstOrder Language ZFSet OnbCohen.Forcing OnbCohen.Cohen

namespace OnbCohen.Hilbert

variable {N : ZFSet.{0}} {k : ℕ}

/-- A positive rational code in slots `(w, ε)`. -/
@[irreducible]
def positiveRatBF : Lset.BoundedFormula Empty 2 :=
  isRatBF ⊓ ∃' (atSlots (isRatConstBF 0) ![0] ⊓ atSlots ratLtBF ![1, 0, 2])

theorem defByOn_positiveRatBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega) positiveRatBF fun v ↦
      ∃ ε : ℚ, v 1 = ratZ ε ∧ 0 < ε := by
  rw [positiveRatBF]
  have hzero := ((defBy_isRatConstBF hN hω hI 0).subst (![0] : Fin 1 → Fin 3)).defByOn
    (fun v ↦ v 1 = ZFSet.omega)
  have hlt := (defByOn_ratLtBF hN hω hI).substW (![1, 0, 2] : Fin 3 → Fin 3)
  have hr := (defByOn_isRatBF hN hω hI).and
    ((hzero.and hlt).ex_tail (C := fun v ↦ v 0 = ZFSet.omega))
  refine hr.of_iff ?_
  intro v _ _
  constructor
  · rintro ⟨_, z, _, hz, a, b, ha, hb, hlt⟩
    have ha0 : a = 0 := ratZ_injective (ha.symm.trans (by simpa using hz))
    exact ⟨b, hb, ha0 ▸ hlt⟩
  · rintro ⟨b, hb, hlt⟩
    have hm := ratZ_mem_of_insertClosed hI (empty_mem_of_omega_mem hN hω) 0
    exact ⟨⟨b, hb⟩, ratZ 0, hm, by simp, 0, b, rfl, hb, hlt⟩

/-- Universal quantification over positive rational codes. -/
abbrev allPositiveRatBF (w : Fin k) (φ : Lset.BoundedFormula Empty (k + 1)) :
    Lset.BoundedFormula Empty k :=
  ∀' ((atSlots positiveRatBF ![w.succ, 0]).imp φ)

theorem defByOn_allPositiveRatBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) (w : Fin k) {C : (Fin k → ZFSet.{0}) → Prop}
    {φ : Lset.BoundedFormula Empty (k + 1)} {R : (Fin (k + 1) → ZFSet.{0}) → Prop}
    (hw : ∀ v, C v → v w = ZFSet.omega)
    (hφ : DefByOn N
      (fun u ↦ C (Matrix.vecTail u) ∧ ∃ ε : ℚ, u 0 = ratZ ε ∧ 0 < ε) φ R) :
    DefByOn N C (allPositiveRatBF w φ) fun v ↦
      ∀ ε : ℚ, 0 < ε → R (Matrix.vecCons (ratZ ε) v) := by
  have hpos := (defByOn_positiveRatBF hN hω hI).substW ![w.succ, 0]
  refine (DefByOn.all_of (hpos.mono (fun u _ hu ↦ hw (Matrix.vecTail u) hu)) hφ).of_iff ?_
  intro v _ _
  refine ⟨fun h ε hε ↦ h (ratZ ε) ?_ ⟨ε, rfl, hε⟩, ?_⟩
  · exact ratZ_mem_of_insertClosed hI (empty_mem_of_omega_mem hN hω) ε
  · rintro h _ _ ⟨ε, rfl, hε⟩
    exact h ε hε

/-- Universal quantification over a coded space's carrier. -/
abbrev allSpaceBF (h : Fin k) (φ : Lset.BoundedFormula Empty (k + 1)) :
    Lset.BoundedFormula Empty k :=
  ∀' ((spaceMemAt h.succ 0).imp φ)

/-- Existential quantification over a coded space's carrier. -/
abbrev exSpaceBF (h : Fin k) (φ : Lset.BoundedFormula Empty (k + 1)) :
    Lset.BoundedFormula Empty k :=
  ∃' (spaceMemAt h.succ 0 ⊓ φ)

namespace DefByOn

variable {C : (Fin k → ZFSet.{0}) → Prop}
  {φ : Lset.BoundedFormula Empty (k + 1)} {R : (Fin (k + 1) → ZFSet.{0}) → Prop}

theorem allSpace (hN : N.IsTransitive) (h : Fin k)
    (hh : ∀ v, C v → IsIPS N (v h))
    (hφ : DefByOn N (fun u ↦ C (Matrix.vecTail u) ∧ u 0 ∈ ipsX (u h.succ)) φ R) :
    DefByOn N C (allSpaceBF h φ) fun v ↦ ∀ x ∈ ipsX (v h), R (Matrix.vecCons x v) := by
  refine (DefByOn.all_of ((defByOn_spaceMemAt hN h.succ 0).mono
    (fun u _ hu ↦ hh (Matrix.vecTail u) hu)) hφ).of_iff ?_
  intro v _ hv
  exact ⟨fun hR x hx ↦ hR x ((hh v hv).mem_N_of_mem_ipsX hN hx) hx, fun hR x _ hx ↦ hR x hx⟩

theorem exSpace (hN : N.IsTransitive) (h : Fin k)
    (hh : ∀ v, C v → IsIPS N (v h))
    (hφ : DefByOn N (fun u ↦ C (Matrix.vecTail u) ∧ u 0 ∈ ipsX (u h.succ)) φ R) :
    DefByOn N C (exSpaceBF h φ) fun v ↦ ∃ x ∈ ipsX (v h), R (Matrix.vecCons x v) := by
  refine (DefByOn.ex_of ((defByOn_spaceMemAt hN h.succ 0).mono
    (fun u _ hu ↦ hh (Matrix.vecTail u) hu)) hφ).of_iff ?_
  intro v _ hv
  exact ⟨fun ⟨x, _, hx, hR⟩ ↦ ⟨x, hx, hR⟩,
    fun ⟨x, hx, hR⟩ ↦ ⟨x, (hh v hv).mem_N_of_mem_ipsX hN hx, hx, hR⟩⟩

end DefByOn

/-- Closure in a coded carrier as used in `IsSigmaHilbN.complete`. -/
def ClosedInIPS (h D : ZFSet.{0}) : Prop :=
  ∀ x ∈ ipsX h, (∀ ε : ℚ, 0 < ε → ∃ y ∈ D, distSq h x y < (ε : ℝ)^2) → x ∈ D

/-- In slots `(w, h, D)`, each point approximated by `D` belongs to `D`. -/
@[irreducible]
def closedBF : Lset.BoundedFormula Empty 3 :=
  allSpaceBF 1 ((allPositiveRatBF 1 (exInBF 4 (atSlots M3.distLtBF ![3, 4, 2, 0, 1]))).imp
    (memAt 0 3))

/-- When the radius code is already fixed, its rational value is unique. -/
theorem distLt_ratZ_iff (h x y : ZFSet.{0}) (ε : ℚ) :
    (∃ q : ℚ, ratZ ε = ratZ q ∧ distSq h x y < (q : ℝ)^2) ↔
      distSq h x y < (ε : ℝ)^2 := by
  refine ⟨?_, fun hlt ↦ ⟨ε, rfl, hlt⟩⟩
  rintro ⟨q, heq, hlt⟩
  rwa [ratZ_injective heq]

theorem defByOn_closedBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsIPS N (v 1) ∧ v 2 ⊆ ipsX (v 1))
      closedBF fun v ↦ ClosedInIPS (v 1) (v 2) := by
  rw [closedBF]
  let C (v : Fin 3 → ZFSet.{0}) := v 0 = ZFSet.omega ∧ IsIPS N (v 1) ∧ v 2 ⊆ ipsX (v 1)
  have hd := (M3.defByOn_distLtBF hN hω hI).subst (![3, 4, 2, 0, 1] : Fin 5 → Fin 6)
  have h := DefByOn.allSpace (C := C) hN 1 (fun _ hv ↦ hv.2.1)
    (DefByOn.imp
      (defByOn_allPositiveRatBF hN hω hI 1 (fun _ hv ↦ hv.1.1)
        (DefByOn.exIn hN 4 (hd.mono
          (fun _ _ hv ↦ ⟨hv.1.1.1.1, hv.1.1.1.2.1, hv.1.1.2, hv.1.1.1.2.2 hv.2⟩))))
      ((DefBy.mem 0 3).defByOn _))
  refine h.of_iff ?_
  intro v _ _
  change (∀ x ∈ ipsX (v 1), (∀ ε : ℚ, 0 < ε → ∃ y ∈ v 2,
    ∃ q : ℚ, ratZ ε = ratZ q ∧ distSq (v 1) x y < (q : ℝ)^2) → x ∈ v 2) ↔ _
  simp only [distLt_ratZ_iff, ClosedInIPS]

end OnbCohen.Hilbert
