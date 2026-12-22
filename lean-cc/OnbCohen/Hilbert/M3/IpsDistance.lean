import OnbCohen.Hilbert.M3.Ips

/-!
# Squared distances in the M3 language

Under the inner product space guard, the equation `y + s = x` picks out the difference.
The distance comparison uses the real part of the inner product of that difference with itself.
-/

open FirstOrder Language ZFSet OnbCohen.Forcing OnbCohen.Cohen

namespace OnbCohen.Hilbert

variable {N : ZFSet.{0}} {k : ℕ}

/-- Membership in the carrier of a space code. -/
abbrev spaceMemAt (h x : Fin k) : Lset.BoundedFormula Empty k :=
  reindex inXBF (Fin.rev ∘ ![h, x])

theorem defByOn_spaceMemAt (hN : N.IsTransitive) (h x : Fin k) :
    DefByOn N (fun v ↦ IsIPS N (v h)) (spaceMemAt h x) fun v ↦ v x ∈ ipsX (v h) :=
  DefByOn.atomOn inXBF (fun a ↦ IsIPS N (a 0)) (fun a ↦ a 1 ∈ ipsX (a 0))
    (fun xs hh ↦ realize_inXBF hN hh xs rfl) ![h, x]

/-- Equality to the sum of two vectors of a coded space. -/
abbrev addEqAt (h x y z : Fin k) : Lset.BoundedFormula Empty k :=
  reindex vaddEqBF (Fin.rev ∘ ![h, x, y, z])

theorem defByOn_addEqAt (hN : N.IsTransitive) (h x y z : Fin k) :
    DefByOn N (fun v ↦ IsIPS N (v h) ∧ v x ∈ ipsX (v h) ∧ v y ∈ ipsX (v h))
      (addEqAt h x y z) fun v ↦ v z = vadd (v h) (v x) (v y) :=
  DefByOn.atomOn vaddEqBF
    (fun a ↦ IsIPS N (a 0) ∧ a 1 ∈ ipsX (a 0) ∧ a 2 ∈ ipsX (a 0))
    (fun a ↦ a 3 = vadd (a 0) (a 1) (a 2))
    (fun xs hh ↦ realize_vaddEqBF hN hh.1 xs rfl hh.2.1 hh.2.2) ![h, x, y, z]

/-- Equality to the inner product code of two vectors of a coded space. -/
abbrev ipEqAt (h x y i : Fin k) : Lset.BoundedFormula Empty k :=
  reindex vipEqBF (Fin.rev ∘ ![h, x, y, i])

theorem defByOn_ipEqAt (hN : N.IsTransitive) (h x y i : Fin k) :
    DefByOn N (fun v ↦ IsIPS N (v h) ∧ v x ∈ ipsX (v h) ∧ v y ∈ ipsX (v h))
      (ipEqAt h x y i) fun v ↦ v i = vip (v h) (v x) (v y) :=
  DefByOn.atomOn vipEqBF
    (fun a ↦ IsIPS N (a 0) ∧ a 1 ∈ ipsX (a 0) ∧ a 2 ∈ ipsX (a 0))
    (fun a ↦ a 3 = vip (a 0) (a 1) (a 2))
    (fun xs hh ↦ realize_vipEqBF hN hh.1 xs rfl hh.2.1 hh.2.2) ![h, x, y, i]

namespace M3

/-- In slots `(w, h, x, y, ε)`, the squared distance from `x` to `y` is less than `ε²`. -/
@[irreducible]
def distLtBF : Lset.BoundedFormula Empty 5 :=
  ∃' (spaceMemAt 2 0 ⊓ (addEqAt 2 4 0 3 ⊓
    ∃' (ipEqAt 3 1 1 0 ⊓ atSlots reLtSqBF ![2, 0, 6])))

private theorem vadd_vsub_eq {h x y : ZFSet.{0}} (hh : IsIPS N h)
    (hx : x ∈ ipsX h) (hy : y ∈ ipsX h) : vadd h y (vsub h x y) = x := by
  let m := vsmul h (cpxRatCut (-1) 0) y
  have hm : m ∈ ipsX h := hh.vsmul_mem (hh.has_gaussRat.mem_CN (-1) 0) hy
  change vadd h y (vadd h x m) = x
  calc
    vadd h y (vadd h x m) = vadd h (vadd h y x) m := (hh.add_assoc y hy x hx m hm).symm
    _ = vadd h (vadd h x y) m := by rw [hh.add_comm y hy x hx]
    _ = vadd h x (vadd h y m) := hh.add_assoc x hx y hy m hm
    _ = vadd h x (vzero h) := by rw [show vadd h y m = vzero h from hh.vsub_self hy]
    _ = x := hh.vadd_vzero_right hx

private abbrev DistGuard (N : ZFSet.{0}) (v : Fin 5 → ZFSet.{0}) : Prop :=
  v 0 = ZFSet.omega ∧ IsIPS N (v 1) ∧ v 2 ∈ ipsX (v 1) ∧ v 3 ∈ ipsX (v 1)

/-- The rational radius code and strict squared-distance bound defined by `distLtBF`. -/
theorem defByOn_distLtBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) :
    DefByOn N
      (fun v ↦ v 0 = ZFSet.omega ∧ IsIPS N (v 1) ∧ v 2 ∈ ipsX (v 1) ∧ v 3 ∈ ipsX (v 1))
      distLtBF fun v ↦
        ∃ ε : ℚ, v 4 = ratZ ε ∧ distSq (v 1) (v 2) (v 3) < (ε : ℝ)^2 := by
  rw [distLtBF]
  have hd := DefByOn.ex_of (C := DistGuard N)
    ((defByOn_spaceMemAt hN 2 0).mono fun _ _ h ↦ h.2.1)
    (((defByOn_addEqAt hN 2 4 0 3).mono fun _ _ h ↦ ⟨h.1.2.1, h.1.2.2.2, h.2⟩).and
      (DefByOn.ex_of ((defByOn_ipEqAt hN 3 1 1 0).mono
          fun _ _ h ↦ ⟨h.1.2.1, h.2, h.2⟩)
        (((defByOn_reLtSqBF hN hω hI).subst (![2, 0, 6] : Fin 3 → Fin 7)).mono
          (fun u _ h ↦ by
            refine ⟨h.1.1.1, ?_⟩
            change IsCpx N (u 0)
            rw [h.2]
            exact mem_CN.1 (h.1.1.2.1.vip_mem h.1.2 h.1.2)))))
  refine hd.of_iff ?_
  intro v _ hC
  rcases hC with ⟨_, hh, hx, hy⟩
  have hadd := vadd_vsub_eq hh hx hy
  have hsX := hh.vsub_mem hx hy
  constructor
  · rintro ⟨s, _, hs, he, i, _, hi, ε, hε, hlt⟩
    change i = vip (v 1) s s at hi
    subst i
    have hs' : s = vsub (v 1) (v 2) (v 3) :=
      hh.vadd_left_cancel hy hs hsX (he.symm.trans hadd.symm)
    change (decC (vip (v 1) s s)).re < (ε : ℝ)^2 at hlt
    rw [hs'] at hlt
    exact ⟨ε, hε, hlt⟩
  · rintro ⟨ε, hε, hlt⟩
    exact ⟨_, hh.mem_N_of_mem_ipsX hN hsX, hsX, hadd.symm, _,
      hh.vip_mem_N hsX hsX, rfl, ε, hε, hlt⟩

end M3

end OnbCohen.Hilbert
