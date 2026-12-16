import OnbCohen.Hilbert.M3.IpsGraphs

/-!
# Inner product space laws in the M3 language

The laws use raw graph membership under the guard that the three operation graphs have
the required domains and ranges. Zero is expressed by the left identity law.
-/

open FirstOrder Language ZFSet OnbCohen.Forcing

namespace OnbCohen.Hilbert

variable {N : ZFSet.{0}} {k : ℕ}

private abbrev IpsGuard (N : ZFSet.{0}) (v : Fin 5 → ZFSet.{0}) : Prop :=
  v 0 = ZFSet.omega ∧ IpsGraphs N v

/-- Recognize a code in `CN N` at the indicated slots. -/
theorem defByOn_cpxAt (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) (w c : Fin k) :
    DefByOn N (fun v ↦ v w = ZFSet.omega) (atSlots isCpxBF ![w, c]) fun v ↦ v c ∈ CN N :=
  ((defByOn_isCpxBF hN hω hI).substW ![w, c]).of_iff fun _ _ _ ↦ mem_CN.symm

/-- Bounded universal quantification over the model's complex codes. -/
abbrev allCpxBF (w : Fin k) (φ : Lset.BoundedFormula Empty (k + 1)) :
    Lset.BoundedFormula Empty k :=
  ∀' ((atSlots isCpxBF ![w.succ, 0]).imp φ)

/-- A universal complex-code quantifier ranges over exactly `CN N`. -/
theorem defByOn_allCpxBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) (w : Fin k) {C : (Fin k → ZFSet.{0}) → Prop}
    {φ : Lset.BoundedFormula Empty (k + 1)} {R : (Fin (k + 1) → ZFSet.{0}) → Prop}
    (hw : ∀ v, C v → v w = ZFSet.omega)
    (hφ : DefByOn N (fun u ↦ C (Matrix.vecTail u) ∧ u 0 ∈ CN N) φ R) :
    DefByOn N C (allCpxBF w φ) fun v ↦ ∀ c ∈ CN N, R (Matrix.vecCons c v) := by
  refine (DefByOn.all_of ((defByOn_cpxAt hN hω hI w.succ 0).mono
    (fun u _ hu ↦ hw (Matrix.vecTail u) hu)) hφ).of_iff ?_
  intro _ _ _
  exact ⟨fun h c hc ↦ h c (mem_CN.1 hc).1 hc, fun h c _ hc ↦ h c hc⟩

/-- The candidate `z` is in `X` and acts as a left additive identity, in slots `(X, A, z)`. -/
@[irreducible]
def zeroOKBF : Lset.BoundedFormula Empty 3 :=
  memAt 2 0 ⊓ allInBF 0 (binaryValueBF 3 0 2 (eqAt 0 1))

/-- The meaning of the zero clause requires only the addition graph. -/
theorem defByOn_zeroOKBF (hN : N.IsTransitive) :
    DefByOn N (fun v ↦ BinaryGraphOn (v 0) (v 0) (v 0) (v 1)) zeroOKBF fun v ↦
      v 2 ∈ v 0 ∧ ∀ x ∈ v 0, funApp (v 1) (ZFSet.pair (v 2) x) = x := by
  rw [zeroOKBF]
  exact (((DefBy.mem (2 : Fin 3) 0).defByOn
    (fun v ↦ BinaryGraphOn (v 0) (v 0) (v 0) (v 1))).and_of
    (DefByOn.allIn hN 0
      (defByOn_binaryValueIn hN 3 0 2 (fun v ↦ v 1) (fun v ↦ v 1) (fun v ↦ v 1)
        (fun _ h ↦ h.1.1) (fun _ h ↦ h.1.2)
        (fun _ h ↦ by simpa only [Fin.succ_zero_eq_one] using h.2)
        ((DefBy.eq 0 1).defByOn _))))

/-- The packed space named by a law's slots. -/
abbrev ipsAt (v : Fin 5 → ZFSet.{0}) : ZFSet.{0} :=
  packIPS (v 1) (v 2) (v 3) (v 4)

/-- Laws after decoding the graphs, retaining the formula's quantification over zeros. -/
structure IpsLaws (N : ZFSet.{0}) (v : Fin 5 → ZFSet.{0}) : Prop where
  exists_zero : ∃ z, IsZeroVec (ipsAt v) z
  add_comm : ∀ x ∈ ipsX (ipsAt v), ∀ y ∈ ipsX (ipsAt v),
    vadd (ipsAt v) x y = vadd (ipsAt v) y x
  add_assoc : ∀ x ∈ ipsX (ipsAt v), ∀ y ∈ ipsX (ipsAt v), ∀ z ∈ ipsX (ipsAt v),
    vadd (ipsAt v) (vadd (ipsAt v) x y) z = vadd (ipsAt v) x (vadd (ipsAt v) y z)
  exists_neg : ∀ x ∈ ipsX (ipsAt v), ∃ y ∈ ipsX (ipsAt v),
    ∀ z, IsZeroVec (ipsAt v) z → vadd (ipsAt v) x y = z
  one_smul : ∀ c ∈ CN N, decC c = 1 → ∀ x ∈ ipsX (ipsAt v), vsmul (ipsAt v) c x = x
  mul_smul : ∀ c₁ ∈ CN N, ∀ c₂ ∈ CN N, ∀ c₃ ∈ CN N,
    decC c₃ = decC c₁ * decC c₂ → ∀ x ∈ ipsX (ipsAt v),
    vsmul (ipsAt v) c₃ x = vsmul (ipsAt v) c₁ (vsmul (ipsAt v) c₂ x)
  add_smul : ∀ c₁ ∈ CN N, ∀ c₂ ∈ CN N, ∀ c₃ ∈ CN N,
    decC c₃ = decC c₁ + decC c₂ → ∀ x ∈ ipsX (ipsAt v),
    vsmul (ipsAt v) c₃ x = vadd (ipsAt v) (vsmul (ipsAt v) c₁ x) (vsmul (ipsAt v) c₂ x)
  smul_add : ∀ c ∈ CN N, ∀ x ∈ ipsX (ipsAt v), ∀ y ∈ ipsX (ipsAt v),
    vsmul (ipsAt v) c (vadd (ipsAt v) x y) =
      vadd (ipsAt v) (vsmul (ipsAt v) c x) (vsmul (ipsAt v) c y)
  ip_conj_symm : ∀ x ∈ ipsX (ipsAt v), ∀ y ∈ ipsX (ipsAt v),
    starRingEnd ℂ (decIp (ipsAt v) x y) = decIp (ipsAt v) y x
  ip_add_right : ∀ x ∈ ipsX (ipsAt v), ∀ y ∈ ipsX (ipsAt v), ∀ z ∈ ipsX (ipsAt v),
    decIp (ipsAt v) x (vadd (ipsAt v) y z) = decIp (ipsAt v) x y + decIp (ipsAt v) x z
  ip_smul_right : ∀ c ∈ CN N, ∀ x ∈ ipsX (ipsAt v), ∀ y ∈ ipsX (ipsAt v),
    decIp (ipsAt v) x (vsmul (ipsAt v) c y) = decC c * decIp (ipsAt v) x y
  ip_self_nonneg : ∀ x ∈ ipsX (ipsAt v), 0 ≤ (decIp (ipsAt v) x x).re
  ip_self_eq_zero : ∀ x ∈ ipsX (ipsAt v), decIp (ipsAt v) x x = 0 →
    ∀ z, IsZeroVec (ipsAt v) z → x = z

/-- There is a left additive identity. -/
@[irreducible]
def existsZeroBF : Lset.BoundedFormula Empty 5 :=
  ∃' (atSlots zeroOKBF ![2, 3, 0])

theorem defByOn_existsZeroBF (hN : N.IsTransitive) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IpsGraphs N v) existsZeroBF fun v ↦
      ∃ z, IsZeroVec (ipsAt v) z := by
  rw [existsZeroBF]
  simp only [IsZeroVec, vadd, ipsX_packIPS, ipsAdd_packIPS]
  exact
    (DefByOn.ex_tail (C := IpsGuard N)
      (((defByOn_zeroOKBF hN).subst (![2, 3, 0] : Fin 3 → Fin 6)).mono
        (fun _ _ h ↦ h.2.add))).of_iff (fun v hv _ ↦
        ⟨fun ⟨z, _, hz⟩ ↦ ⟨z, hz⟩, fun ⟨z, hz⟩ ↦ ⟨z, hN.mem_trans hz.1 (hv 1), hz⟩⟩)

/-- Vector addition is commutative. -/
@[irreducible]
def addCommBF : Lset.BoundedFormula Empty 5 :=
  allInBF 1 <|
    allInBF 2 <|
      binaryValueBF 1 0 4 <|
        binaryValueBF 1 2 5 <|
          eqAt 1 0

theorem defByOn_addCommBF (hN : N.IsTransitive) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IpsGraphs N v) addCommBF fun v ↦
      ∀ x ∈ ipsX (ipsAt v), ∀ y ∈ ipsX (ipsAt v),
        vadd (ipsAt v) x y = vadd (ipsAt v) y x := by
  rw [addCommBF]
  simp only [vadd, ipsX_packIPS, ipsAdd_packIPS]
  exact
    DefByOn.allIn (C := IpsGuard N) hN 1
      (DefByOn.allIn hN 2
        (defByOn_binaryValueIn hN 1 0 4
          (fun v ↦ v 3) (fun v ↦ v 3) (fun v ↦ v 3)
          (fun _ h ↦ h.1.1.2.add) (fun _ h ↦ h.1.2) (fun _ h ↦ h.2)
          (defByOn_binaryValueIn hN 1 2 5
            (fun v ↦ v 4) (fun v ↦ v 4) (fun v ↦ v 4)
            (fun _ h ↦ h.1.1.1.2.add) (fun _ h ↦ h.1.2) (fun _ h ↦ h.1.1.2)
            ((DefBy.eq 1 0).defByOn _))))

/-- Vector addition is associative. -/
@[irreducible]
def addAssocBF : Lset.BoundedFormula Empty 5 :=
  allInBF 1 <|
    allInBF 2 <|
      allInBF 3 <|
        binaryValueBF 2 1 5 <|
          binaryValueBF 0 1 6 <|
            binaryValueBF 3 2 7 <|
              binaryValueBF 5 0 8 <|
                eqAt 2 0

theorem defByOn_addAssocBF (hN : N.IsTransitive) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IpsGraphs N v) addAssocBF fun v ↦
      ∀ x ∈ ipsX (ipsAt v), ∀ y ∈ ipsX (ipsAt v), ∀ z ∈ ipsX (ipsAt v),
        vadd (ipsAt v) (vadd (ipsAt v) x y) z = vadd (ipsAt v) x (vadd (ipsAt v) y z) := by
  rw [addAssocBF]
  simp only [vadd, ipsX_packIPS, ipsAdd_packIPS]
  exact
    DefByOn.allIn (C := IpsGuard N) hN 1
      (DefByOn.allIn hN 2
        (DefByOn.allIn hN 3
          (defByOn_binaryValueIn hN 2 1 5
            (fun v ↦ v 4) (fun v ↦ v 4) (fun v ↦ v 4)
            (fun _ h ↦ h.1.1.1.2.add) (fun _ h ↦ h.1.1.2) (fun _ h ↦ h.1.2)
            (defByOn_binaryValueIn hN 0 1 6
              (fun v ↦ v 5) (fun v ↦ v 5) (fun v ↦ v 5)
              (fun _ h ↦ h.1.1.1.1.2.add) (fun _ h ↦ h.2) (fun _ h ↦ h.1.2)
              (defByOn_binaryValueIn hN 3 2 7
                (fun v ↦ v 6) (fun v ↦ v 6) (fun v ↦ v 6)
                (fun _ h ↦ h.1.1.1.1.1.2.add) (fun _ h ↦ h.1.1.1.2) (fun _ h ↦ h.1.1.2)
                (defByOn_binaryValueIn hN 5 0 8
                  (fun v ↦ v 7) (fun v ↦ v 7) (fun v ↦ v 7)
                  (fun _ h ↦ h.1.1.1.1.1.1.2.add) (fun _ h ↦ h.1.1.1.1.1.2) (fun _ h ↦ h.2)
                  ((DefBy.eq 2 0).defByOn _)))))))

/-- Every vector has an additive inverse for every left identity. -/
@[irreducible]
def existsNegBF : Lset.BoundedFormula Empty 5 :=
  allInBF 1 <|
    exInBF 2 <|
      ∀' ((atSlots zeroOKBF ![4, 5, 0]).imp
        (binaryValueBF 2 1 5 <|
          eqAt 0 1))

theorem defByOn_existsNegBF (hN : N.IsTransitive) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IpsGraphs N v) existsNegBF fun v ↦
      ∀ x ∈ ipsX (ipsAt v), ∃ y ∈ ipsX (ipsAt v),
        ∀ z, IsZeroVec (ipsAt v) z → vadd (ipsAt v) x y = z := by
  rw [existsNegBF]
  simp only [IsZeroVec, vadd, ipsX_packIPS, ipsAdd_packIPS]
  exact
    DefByOn.allIn (C := IpsGuard N) hN 1
      (DefByOn.exIn hN 2
        ((DefByOn.all_of
          (((defByOn_zeroOKBF hN).subst (![4, 5, 0] : Fin 3 → Fin 8)).mono
            (fun _ _ h ↦ h.1.1.2.add))
          (defByOn_binaryValueIn hN 2 1 5
            (fun v ↦ v 4) (fun v ↦ v 4) (fun v ↦ v 4)
            (fun _ h ↦ h.1.1.1.2.add) (fun _ h ↦ h.1.1.2) (fun _ h ↦ h.1.2)
            ((DefBy.eq 0 1).defByOn _))).of_iff (fun v hv _ ↦
            ⟨fun h z hz ↦ h z (hN.mem_trans hz.1 (hv 3)) hz, fun h z _ hz ↦ h z hz⟩)))

/-- The complex code for one acts as the identity. -/
@[irreducible]
def oneSmulBF : Lset.BoundedFormula Empty 5 :=
  ∀' ((atSlots isCpxBF ![1, 0] ⊓ atSlots (isGaussBF 1 0) ![1, 0]).imp
    (allInBF 2 <|
      binaryValueBF 1 0 5 <|
        eqAt 0 1))

theorem defByOn_oneSmulBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IpsGraphs N v) oneSmulBF fun v ↦
      ∀ c ∈ CN N, decC c = 1 → ∀ x ∈ ipsX (ipsAt v), vsmul (ipsAt v) c x = x := by
  rw [oneSmulBF]
  simp only [vsmul, ipsX_packIPS, ipsSmul_packIPS]
  exact
    (DefByOn.all_of (C := IpsGuard N)
      (((defByOn_cpxAt hN hω hI 1 0).mono (fun _ _ h ↦ h.1)).and_of
        ((((defByOn_isGaussBF_dec hN hω hI 1 0).subst (![1, 0] : Fin 2 → Fin 6)).mono
          (fun _ _ h ↦ ⟨h.1.1, mem_CN.1 h.2⟩)).of_iff
            (R' := fun v ↦ decC (v 0) = 1) (fun _ _ _ ↦ by norm_num)))
      (DefByOn.allIn hN 2
        (defByOn_binaryValueIn hN 1 0 5
          (fun _ ↦ CN N) (fun v ↦ v 3) (fun v ↦ v 3)
          (fun _ h ↦ h.1.1.2.smul) (fun _ h ↦ h.1.2.1) (fun _ h ↦ h.2)
          ((DefBy.eq 0 1).defByOn _)))).of_iff (fun _ _ _ ↦
        ⟨fun h c hc h1 ↦ h c (mem_CN.1 hc).1 ⟨hc, h1⟩, fun h c _ hc ↦ h c hc.1 hc.2⟩)

/-- Scalar multiplication respects a product represented by a complex code. -/
@[irreducible]
def mulSmulBF : Lset.BoundedFormula Empty 5 :=
  allCpxBF 0 <|
    allCpxBF 1 <|
      allCpxBF 2 <|
        (atSlots cpxMulBF ![3, 2, 1, 0]).imp
          (allInBF 4 <|
            binaryValueBF 1 0 7 <|
              binaryValueBF 3 1 8 <|
                binaryValueBF 5 0 9 <|
                  eqAt 2 0)

theorem defByOn_mulSmulBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IpsGraphs N v) mulSmulBF fun v ↦
      ∀ c₁ ∈ CN N, ∀ c₂ ∈ CN N, ∀ c₃ ∈ CN N, decC c₃ = decC c₁ * decC c₂ →
        ∀ x ∈ ipsX (ipsAt v), vsmul (ipsAt v) c₃ x = vsmul (ipsAt v) c₁ (vsmul (ipsAt v) c₂ x) := by
  rw [mulSmulBF]
  simp only [vsmul, ipsX_packIPS, ipsSmul_packIPS]
  exact
    defByOn_allCpxBF hN hω hI 0 (C := IpsGuard N)
      (fun _ h ↦ h.1)
      (defByOn_allCpxBF hN hω hI 1
        (fun _ h ↦ h.1.1)
        (defByOn_allCpxBF hN hω hI 2
          (fun _ h ↦ h.1.1.1)
          (DefByOn.imp_of
            (((defByOn_cpxMulBF hN hω hI).subst (![3, 2, 1, 0] : Fin 4 → Fin 8)).mono
              (fun _ _ h ↦ ⟨h.1.1.1.1, mem_CN.1 h.1.1.2, mem_CN.1 h.1.2, mem_CN.1 h.2⟩))
            (DefByOn.allIn hN 4
              (defByOn_binaryValueIn hN 1 0 7
                (fun _ ↦ CN N) (fun v ↦ v 5) (fun v ↦ v 5)
                (fun _ h ↦ h.1.1.1.1.1.2.smul) (fun _ h ↦ h.1.1.2) (fun _ h ↦ h.2)
                (defByOn_binaryValueIn hN 3 1 8
                  (fun _ ↦ CN N) (fun v ↦ v 6) (fun v ↦ v 6)
                  (fun _ h ↦ h.1.1.1.1.1.1.2.smul) (fun _ h ↦ h.1.1.1.1.2) (fun _ h ↦ h.1.2)
                  (defByOn_binaryValueIn hN 5 0 9
                    (fun _ ↦ CN N) (fun v ↦ v 7) (fun v ↦ v 7)
                    (fun _ h ↦ h.1.1.1.1.1.1.1.2.smul) (fun _ h ↦ h.1.1.1.1.1.1.2) (fun _ h ↦ h.2)
                    ((DefBy.eq 2 0).defByOn _))))))))

/-- Scalar multiplication distributes over a sum represented by a complex code. -/
@[irreducible]
def addSmulBF : Lset.BoundedFormula Empty 5 :=
  allCpxBF 0 <|
    allCpxBF 1 <|
      allCpxBF 2 <|
        (atSlots cpxAddBF ![3, 2, 1, 0]).imp
          (allInBF 4 <|
            binaryValueBF 1 0 7 <|
              binaryValueBF 4 1 8 <|
                binaryValueBF 4 2 9 <|
                  binaryValueBF 1 0 9 <|
                    eqAt 3 0)

theorem defByOn_addSmulBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IpsGraphs N v) addSmulBF fun v ↦
      ∀ c₁ ∈ CN N, ∀ c₂ ∈ CN N, ∀ c₃ ∈ CN N, decC c₃ = decC c₁ + decC c₂ →
        ∀ x ∈ ipsX (ipsAt v),
          vsmul (ipsAt v) c₃ x = vadd (ipsAt v) (vsmul (ipsAt v) c₁ x) (vsmul (ipsAt v) c₂ x) := by
  rw [addSmulBF]
  simp only [vadd, vsmul, ipsX_packIPS, ipsAdd_packIPS, ipsSmul_packIPS]
  exact
    defByOn_allCpxBF hN hω hI 0 (C := IpsGuard N)
      (fun _ h ↦ h.1)
      (defByOn_allCpxBF hN hω hI 1
        (fun _ h ↦ h.1.1)
        (defByOn_allCpxBF hN hω hI 2
          (fun _ h ↦ h.1.1.1)
          (DefByOn.imp_of
            (((defByOn_cpxAddBF hN hω hI).subst (![3, 2, 1, 0] : Fin 4 → Fin 8)).mono
              (fun _ _ h ↦ ⟨h.1.1.1.1, mem_CN.1 h.1.1.2, mem_CN.1 h.1.2, mem_CN.1 h.2⟩))
            (DefByOn.allIn hN 4
              (defByOn_binaryValueIn hN 1 0 7
                (fun _ ↦ CN N) (fun v ↦ v 5) (fun v ↦ v 5)
                (fun _ h ↦ h.1.1.1.1.1.2.smul) (fun _ h ↦ h.1.1.2) (fun _ h ↦ h.2)
                (defByOn_binaryValueIn hN 4 1 8
                  (fun _ ↦ CN N) (fun v ↦ v 6) (fun v ↦ v 6)
                  (fun _ h ↦ h.1.1.1.1.1.1.2.smul) (fun _ h ↦ h.1.1.1.1.1.2) (fun _ h ↦ h.1.2)
                  (defByOn_binaryValueIn hN 4 2 9
                    (fun _ ↦ CN N) (fun v ↦ v 7) (fun v ↦ v 7)
                    (fun _ h ↦ h.1.1.1.1.1.1.1.2.smul) (fun _ h ↦ h.1.1.1.1.1.2) (fun _ h ↦ h.1.1.2)
                    (defByOn_binaryValueIn hN 1 0 9
                      (fun v ↦ v 8) (fun v ↦ v 8) (fun v ↦ v 8)
                      (fun _ h ↦ h.1.1.1.1.1.1.1.1.2.add) (fun _ h ↦ h.1.2) (fun _ h ↦ h.2)
                      ((DefBy.eq 3 0).defByOn _)))))))))

/-- Scalar multiplication distributes over vector addition. -/
@[irreducible]
def smulAddBF : Lset.BoundedFormula Empty 5 :=
  allCpxBF 0 <|
    allInBF 2 <|
      allInBF 3 <|
        binaryValueBF 1 0 5 <|
          binaryValueBF 3 0 7 <|
            binaryValueBF 4 3 8 <|
              binaryValueBF 5 3 9 <|
                binaryValueBF 1 0 9 <|
                  eqAt 3 0

theorem defByOn_smulAddBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IpsGraphs N v) smulAddBF fun v ↦
      ∀ c ∈ CN N, ∀ x ∈ ipsX (ipsAt v), ∀ y ∈ ipsX (ipsAt v),
        vsmul (ipsAt v) c (vadd (ipsAt v) x y) =
          vadd (ipsAt v) (vsmul (ipsAt v) c x) (vsmul (ipsAt v) c y) := by
  rw [smulAddBF]
  simp only [vadd, vsmul, ipsX_packIPS, ipsAdd_packIPS, ipsSmul_packIPS]
  exact
    defByOn_allCpxBF hN hω hI 0 (C := IpsGuard N)
      (fun _ h ↦ h.1)
      (DefByOn.allIn hN 2
        (DefByOn.allIn hN 3
          (defByOn_binaryValueIn hN 1 0 5
            (fun v ↦ v 4) (fun v ↦ v 4) (fun v ↦ v 4)
            (fun _ h ↦ h.1.1.1.2.add) (fun _ h ↦ h.1.2) (fun _ h ↦ h.2)
            (defByOn_binaryValueIn hN 3 0 7
              (fun _ ↦ CN N) (fun v ↦ v 5) (fun v ↦ v 5)
              (fun _ h ↦ h.1.1.1.1.2.smul) (fun _ h ↦ h.1.1.1.2) (fun _ h ↦ h.2)
              (defByOn_binaryValueIn hN 4 3 8
                (fun _ ↦ CN N) (fun v ↦ v 6) (fun v ↦ v 6)
                (fun _ h ↦ h.1.1.1.1.1.2.smul) (fun _ h ↦ h.1.1.1.1.2) (fun _ h ↦ h.1.1.1.2)
                (defByOn_binaryValueIn hN 5 3 9
                  (fun _ ↦ CN N) (fun v ↦ v 7) (fun v ↦ v 7)
                  (fun _ h ↦ h.1.1.1.1.1.1.2.smul) (fun _ h ↦ h.1.1.1.1.1.2) (fun _ h ↦ h.1.1.1.2)
                  (defByOn_binaryValueIn hN 1 0 9
                    (fun v ↦ v 8) (fun v ↦ v 8) (fun v ↦ v 8)
                    (fun _ h ↦ h.1.1.1.1.1.1.1.2.add) (fun _ h ↦ h.1.2) (fun _ h ↦ h.2)
                    ((DefBy.eq 3 0).defByOn _))))))))

/-- Swapping the inner product arguments conjugates its value. -/
@[irreducible]
def ipConjSymmBF : Lset.BoundedFormula Empty 5 :=
  allInBF 1 <|
    allInBF 2 <|
      binaryValueBF 1 0 6 <|
        binaryValueBF 1 2 7 <|
          atSlots cpxConjBF ![4, 1, 0]

theorem defByOn_ipConjSymmBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IpsGraphs N v) ipConjSymmBF fun v ↦
      ∀ x ∈ ipsX (ipsAt v), ∀ y ∈ ipsX (ipsAt v),
        starRingEnd ℂ (decIp (ipsAt v) x y) = decIp (ipsAt v) y x := by
  rw [ipConjSymmBF]
  simp only [decIp, vip, ipsX_packIPS, ipsIp_packIPS]
  exact
    DefByOn.allIn (C := IpsGuard N) hN 1
      (DefByOn.allIn hN 2
        (defByOn_binaryValueIn hN 1 0 6
          (fun v ↦ v 3) (fun v ↦ v 3) (fun _ ↦ CN N)
          (fun _ h ↦ h.1.1.2.ip) (fun _ h ↦ h.1.2) (fun _ h ↦ h.2)
          (defByOn_binaryValueIn hN 1 2 7
            (fun v ↦ v 4) (fun v ↦ v 4) (fun _ ↦ CN N)
            (fun _ h ↦ h.1.1.1.2.ip) (fun _ h ↦ h.1.2) (fun _ h ↦ h.1.1.2)
            (((defByOn_cpxConjBF hN hω hI).subst (![4, 1, 0] : Fin 3 → Fin 9)).mono
              (fun _ _ h ↦ ⟨h.1.1.1.1.1, mem_CN.1 h.1.2, mem_CN.1 h.2⟩)))))

/-- The inner product is additive in its second argument. -/
@[irreducible]
def ipAddRightBF : Lset.BoundedFormula Empty 5 :=
  allInBF 1 <|
    allInBF 2 <|
      allInBF 3 <|
        binaryValueBF 1 0 5 <|
          binaryValueBF 3 0 8 <|
            binaryValueBF 4 3 9 <|
              binaryValueBF 5 3 10 <|
                atSlots cpxAddBF ![7, 1, 0, 2]

theorem defByOn_ipAddRightBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IpsGraphs N v) ipAddRightBF fun v ↦
      ∀ x ∈ ipsX (ipsAt v), ∀ y ∈ ipsX (ipsAt v), ∀ z ∈ ipsX (ipsAt v),
        decIp (ipsAt v) x (vadd (ipsAt v) y z) = decIp (ipsAt v) x y + decIp (ipsAt v) x z := by
  rw [ipAddRightBF]
  simp only [decIp, vip, vadd, ipsX_packIPS, ipsIp_packIPS,
    ipsAdd_packIPS]
  exact
    DefByOn.allIn (C := IpsGuard N) hN 1
      (DefByOn.allIn hN 2
        (DefByOn.allIn hN 3
          (defByOn_binaryValueIn hN 1 0 5
            (fun v ↦ v 4) (fun v ↦ v 4) (fun v ↦ v 4)
            (fun _ h ↦ h.1.1.1.2.add) (fun _ h ↦ h.1.2) (fun _ h ↦ h.2)
            (defByOn_binaryValueIn hN 3 0 8
              (fun v ↦ v 5) (fun v ↦ v 5) (fun _ ↦ CN N)
              (fun _ h ↦ h.1.1.1.1.2.ip) (fun _ h ↦ h.1.1.1.2) (fun _ h ↦ h.2)
              (defByOn_binaryValueIn hN 4 3 9
                (fun v ↦ v 6) (fun v ↦ v 6) (fun _ ↦ CN N)
                (fun _ h ↦ h.1.1.1.1.1.2.ip) (fun _ h ↦ h.1.1.1.1.2) (fun _ h ↦ h.1.1.1.2)
                (defByOn_binaryValueIn hN 5 3 10
                  (fun v ↦ v 7) (fun v ↦ v 7) (fun _ ↦ CN N)
                  (fun _ h ↦ h.1.1.1.1.1.1.2.ip) (fun _ h ↦ h.1.1.1.1.1.2) (fun _ h ↦ h.1.1.1.2)
                  (((defByOn_cpxAddBF hN hω hI).subst (![7, 1, 0, 2] : Fin 4 → Fin 12)).mono
                    (fun _ _ h ↦
                      ⟨h.1.1.1.1.1.1.1.1, mem_CN.1 h.1.2, mem_CN.1 h.2, mem_CN.1 h.1.1.2⟩))))))))

/-- The inner product is homogeneous in its second argument. -/
@[irreducible]
def ipSmulRightBF : Lset.BoundedFormula Empty 5 :=
  allCpxBF 0 <|
    allInBF 2 <|
      allInBF 3 <|
        binaryValueBF 2 0 6 <|
          binaryValueBF 2 0 8 <|
            binaryValueBF 3 2 9 <|
              atSlots cpxMulBF ![6, 5, 0, 1]

theorem defByOn_ipSmulRightBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IpsGraphs N v) ipSmulRightBF fun v ↦
      ∀ c ∈ CN N, ∀ x ∈ ipsX (ipsAt v), ∀ y ∈ ipsX (ipsAt v),
        decIp (ipsAt v) x (vsmul (ipsAt v) c y) = decC c * decIp (ipsAt v) x y := by
  rw [ipSmulRightBF]
  simp only [decIp, vip, vsmul, ipsX_packIPS, ipsIp_packIPS,
    ipsSmul_packIPS]
  exact
    defByOn_allCpxBF hN hω hI 0 (C := IpsGuard N)
      (fun _ h ↦ h.1)
      (DefByOn.allIn hN 2
        (DefByOn.allIn hN 3
          (defByOn_binaryValueIn hN 2 0 6
            (fun _ ↦ CN N) (fun v ↦ v 4) (fun v ↦ v 4)
            (fun _ h ↦ h.1.1.1.2.smul) (fun _ h ↦ h.1.1.2) (fun _ h ↦ h.2)
            (defByOn_binaryValueIn hN 2 0 8
              (fun v ↦ v 5) (fun v ↦ v 5) (fun _ ↦ CN N)
              (fun _ h ↦ h.1.1.1.1.2.ip) (fun _ h ↦ h.1.1.2) (fun _ h ↦ h.2)
              (defByOn_binaryValueIn hN 3 2 9
                (fun v ↦ v 6) (fun v ↦ v 6) (fun _ ↦ CN N)
                (fun _ h ↦ h.1.1.1.1.1.2.ip) (fun _ h ↦ h.1.1.1.2) (fun _ h ↦ h.1.1.2)
                (((defByOn_cpxMulBF hN hω hI).subst (![6, 5, 0, 1] : Fin 4 → Fin 11)).mono
                  (fun _ _ h ↦
                    ⟨h.1.1.1.1.1.1.1, mem_CN.1 h.1.1.1.1.1.2, mem_CN.1 h.2, mem_CN.1 h.1.2⟩)))))))

/-- The real part of the diagonal inner product is nonnegative. -/
@[irreducible]
def ipSelfNonnegBF : Lset.BoundedFormula Empty 5 :=
  allInBF 1 <|
    binaryValueBF 0 0 5 <|
      atSlots reNonnegBF ![2, 0]

theorem defByOn_ipSelfNonnegBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IpsGraphs N v) ipSelfNonnegBF fun v ↦
      ∀ x ∈ ipsX (ipsAt v), 0 ≤ (decIp (ipsAt v) x x).re := by
  rw [ipSelfNonnegBF]
  simp only [decIp, vip, ipsX_packIPS, ipsIp_packIPS]
  exact
    DefByOn.allIn (C := IpsGuard N) hN 1
      (defByOn_binaryValueIn hN 0 0 5
        (fun v ↦ v 2) (fun v ↦ v 2) (fun _ ↦ CN N)
        (fun _ h ↦ h.1.2.ip) (fun _ h ↦ h.2) (fun _ h ↦ h.2)
        (((defByOn_reNonnegBF hN hω hI).subst (![2, 0] : Fin 2 → Fin 7)).mono
          (fun _ _ h ↦ ⟨h.1.1.1, mem_CN.1 h.2⟩)))

/-- A vanishing diagonal inner product forces equality with every zero. -/
@[irreducible]
def ipSelfEqZeroBF : Lset.BoundedFormula Empty 5 :=
  allInBF 1 <|
    binaryValueBF 0 0 5 <|
      (atSlots (isGaussBF 0 0) ![2, 0]).imp
        (∀' ((atSlots zeroOKBF ![4, 5, 0]).imp
          (eqAt 2 0)))

theorem defByOn_ipSelfEqZeroBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IpsGraphs N v) ipSelfEqZeroBF fun v ↦
      ∀ x ∈ ipsX (ipsAt v), decIp (ipsAt v) x x = 0 →
        ∀ z, IsZeroVec (ipsAt v) z → x = z := by
  rw [ipSelfEqZeroBF]
  simp only [decIp, vip, IsZeroVec, vadd, ipsX_packIPS, ipsAdd_packIPS, ipsIp_packIPS]
  exact
    DefByOn.allIn (C := IpsGuard N) hN 1
      (defByOn_binaryValueIn hN 0 0 5
        (fun v ↦ v 2) (fun v ↦ v 2) (fun _ ↦ CN N)
        (fun _ h ↦ h.1.2.ip) (fun _ h ↦ h.2) (fun _ h ↦ h.2)
        (DefByOn.imp_of
          ((((defByOn_isGaussBF_dec hN hω hI 0 0).subst (![2, 0] : Fin 2 → Fin 7)).mono
            (fun _ _ h ↦ ⟨h.1.1.1, mem_CN.1 h.2⟩)).of_iff
              (R' := fun v ↦ decC (v 0) = 0) (fun _ _ _ ↦ by norm_num))
          ((DefByOn.all_of
            (((defByOn_zeroOKBF hN).subst (![4, 5, 0] : Fin 3 → Fin 8)).mono
              (fun _ _ h ↦ h.1.1.1.2.add))
            ((DefBy.eq 2 0).defByOn _)).of_iff (fun v hv _ ↦
              ⟨fun h z hz ↦ h z (hN.mem_trans hz.1 (hv 3)) hz, fun h z _ hz ↦ h z hz⟩))))

/-- The vector-space and inner-product laws, after establishing the graph conditions. -/
@[irreducible]
def ipsLawsBF : Lset.BoundedFormula Empty 5 :=
  existsZeroBF ⊓ (addCommBF ⊓ (addAssocBF ⊓ (existsNegBF ⊓ (oneSmulBF ⊓
    (mulSmulBF ⊓ (addSmulBF ⊓ (smulAddBF ⊓ (ipConjSymmBF ⊓ (ipAddRightBF ⊓
      (ipSmulRightBF ⊓ (ipSelfNonnegBF ⊓ ipSelfEqZeroBF)))))))))))

theorem defByOn_ipsLawsBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IpsGraphs N v) ipsLawsBF fun v ↦ IpsLaws N v := by
  rw [ipsLawsBF]
  have law1 := defByOn_existsZeroBF hN
  have law2 := defByOn_addCommBF hN
  have law3 := defByOn_addAssocBF hN
  have law4 := defByOn_existsNegBF hN
  have law5 := defByOn_oneSmulBF hN hω hI
  have law6 := defByOn_mulSmulBF hN hω hI
  have law7 := defByOn_addSmulBF hN hω hI
  have law8 := defByOn_smulAddBF hN hω hI
  have law9 := defByOn_ipConjSymmBF hN hω hI
  have law10 := defByOn_ipAddRightBF hN hω hI
  have law11 := defByOn_ipSmulRightBF hN hω hI
  have law12 := defByOn_ipSelfNonnegBF hN hω hI
  have law13 := defByOn_ipSelfEqZeroBF hN hω hI
  have laws := law1.and (law2.and (law3.and (law4.and (
    law5.and (law6.and (law7.and (law8.and (
    law9.and (law10.and (law11.and (law12.and law13)))))))))))
  refine laws.of_iff ?_
  intro v _ _
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  · intro h
    exact ⟨h.exists_zero, h.add_comm, h.add_assoc, h.exists_neg, h.one_smul, h.mul_smul,
      h.add_smul, h.smul_add, h.ip_conj_symm, h.ip_add_right, h.ip_smul_right,
      h.ip_self_nonneg, h.ip_self_eq_zero⟩

end OnbCohen.Hilbert
