import OnbCohen.Hilbert.CpxArith

/-!
# Operation graphs and `cpxIPS N ∈ N` in Cohen's `N` (Stage 4, Push 30b, part 3)

Using the cut-arithmetic predicates and `cpxClosed_modelNOf` from `CpxArith.lean`, we show that
the three operation graphs `cpxAdd N`, `cpxSmul N`, `cpxIp N` (`Sanity.lean`) are defined by
`N`-bounded formulas (`NDef` over `psArith`) on `prod (prod (CN N) (CN N)) (CN N) ∈ N`, hence
belong to `N` by Separation (`sep_mem_N`). Packing the tuple with `CN N ∈ N` yields
`cpxIPS (modelNOf S G) ∈ modelNOf S G` for every `CohenHull6 S` and generic `G`.

## Main results
* `cpxAdd_mem_modelNOf`, `cpxSmul_mem_modelNOf`, `cpxIp_mem_modelNOf`.
* **`cpxIPS_mem_modelNOf`**: `cpxIPS (modelNOf S G) ∈ modelNOf S G`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen

/-! ### Complex-operation relations (bounded by `N`) -/

/-- `r = realCut (dec a * dec b - dec c * dec d)` using intermediate cuts in `N`. -/
def RealMulSub (N rA rN rM a b c d r : ZFSet.{0}) : Prop :=
  ∃ p₁ ∈ N, ∃ p₂ ∈ N, ∃ np₂ ∈ N,
    IsRealMul N rM a b p₁ ∧ IsRealMul N rM c d p₂ ∧
    IsRealNeg N rN p₂ np₂ ∧ IsRealAdd N rA p₁ np₂ r

/-- `r = realCut (dec a * dec b + dec c * dec d)` using intermediate cuts in `N`. -/
def RealMulAdd (N rA rM a b c d r : ZFSet.{0}) : Prop :=
  ∃ q₁ ∈ N, ∃ q₂ ∈ N,
    IsRealMul N rM a b q₁ ∧ IsRealMul N rM c d q₂ ∧ IsRealAdd N rA q₁ q₂ r

/-- `z = cpxCut (decC x + decC y)` bounded by `N`. -/
def CpxAddRel (N rA x y z : ZFSet.{0}) : Prop :=
  ∃ x₁ ∈ N, ∃ x₂ ∈ N, ∃ y₁ ∈ N, ∃ y₂ ∈ N, ∃ z₁ ∈ N, ∃ z₂ ∈ N,
    x = ZFSet.pair x₁ x₂ ∧ y = ZFSet.pair y₁ y₂ ∧ z = ZFSet.pair z₁ z₂ ∧
    IsRealAdd N rA x₁ y₁ z₁ ∧ IsRealAdd N rA x₂ y₂ z₂

/-- `z = cpxCut (decC x * decC y)` bounded by `N`. -/
def CpxMulRel (N rA rN rM x y z : ZFSet.{0}) : Prop :=
  ∃ x₁ ∈ N, ∃ x₂ ∈ N, ∃ y₁ ∈ N, ∃ y₂ ∈ N, ∃ z₁ ∈ N, ∃ z₂ ∈ N,
    x = ZFSet.pair x₁ x₂ ∧ y = ZFSet.pair y₁ y₂ ∧ z = ZFSet.pair z₁ z₂ ∧
    RealMulSub N rA rN rM x₁ y₁ x₂ y₂ z₁ ∧ RealMulAdd N rA rM x₁ y₂ x₂ y₁ z₂

/-- `y = cpxCut (conj (decC x))` bounded by `N`. -/
def CpxConjRel (N rN x y : ZFSet.{0}) : Prop :=
  ∃ x₁ ∈ N, ∃ x₂ ∈ N, ∃ nx₂ ∈ N,
    x = ZFSet.pair x₁ x₂ ∧ y = ZFSet.pair x₁ nx₂ ∧ IsRealNeg N rN x₂ nx₂

/-- `z = cpxCut (conj (decC x) * decC y)` bounded by `N`. -/
def CpxIpRel (N rA rN rM x y z : ZFSet.{0}) : Prop :=
  ∃ x' ∈ N, CpxConjRel N rN x x' ∧ CpxMulRel N rA rN rM x' y z

/-! ### `NDef` combinators and graph membership in Cohen's `N` -/

section Cohen

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)} (hS : CohenHull6 S) (hG : IsGenericM S G)
include hS hG

theorem ndef_isRealAdd :
    NDef (psArith hS hG) 3 fun v ↦ IsRealAdd (modelNOf S G) ratAddPar (v 0) (v 1) (v 2) := by
  let ps := psArith hS hG
  refine (((NDef.mem ps (k := 4) (.inr 0) (.inr 3)).iff
    ((ndef_realAddCut hS hG).subst ![.inr 0, .inr 1, .inr 2])).allN).of_iff fun v _ ↦ by
      simp [IsRealAdd, ps]

theorem ndef_isRealNeg :
    NDef (psArith hS hG) 2 fun v ↦ IsRealNeg (modelNOf S G) ratNegPar (v 0) (v 1) := by
  let ps := psArith hS hG
  refine (((NDef.mem ps (k := 3) (.inr 0) (.inr 2)).iff
    ((ndef_realNegCut hS hG).subst ![.inr 0, .inr 1])).allN).of_iff fun v _ ↦ by
      simp [IsRealNeg, ps]

theorem ndef_isRealMul :
    NDef (psArith hS hG) 3 fun v ↦ IsRealMul (modelNOf S G) ratMulPar (v 0) (v 1) (v 2) := by
  let ps := psArith hS hG
  refine (((NDef.mem ps (k := 4) (.inr 0) (.inr 3)).iff
    ((ndef_realMulCut hS hG).subst ![.inr 0, .inr 1, .inr 2])).allN).of_iff fun v _ ↦ by
      simp [IsRealMul, ps]

theorem ndef_realMulSub :
    NDef (psArith hS hG) 5 fun v ↦
      RealMulSub (modelNOf S G) ratAddPar ratNegPar ratMulPar (v 0) (v 1) (v 2) (v 3) (v 4) := by
  refine ((((ndef_isRealMul hS hG).subst ![.inr 3, .inr 4, .inr 2]).and
    (((ndef_isRealMul hS hG).subst ![.inr 5, .inr 6, .inr 1]).and
    (((ndef_isRealNeg hS hG).subst ![.inr 1, .inr 0]).and
      ((ndef_isRealAdd hS hG).subst ![.inr 2, .inr 0, .inr 7])))).exN.exN.exN).of_iff
    fun v _ ↦ by
      simp [RealMulSub]

theorem ndef_realMulAdd :
    NDef (psArith hS hG) 5 fun v ↦
      RealMulAdd (modelNOf S G) ratAddPar ratMulPar (v 0) (v 1) (v 2) (v 3) (v 4) := by
  refine ((((ndef_isRealMul hS hG).subst ![.inr 2, .inr 3, .inr 1]).and
    (((ndef_isRealMul hS hG).subst ![.inr 4, .inr 5, .inr 0]).and
      ((ndef_isRealAdd hS hG).subst ![.inr 1, .inr 0, .inr 6]))).exN.exN).of_iff
    fun v _ ↦ by
      simp [RealMulAdd]

theorem ndef_cpxAddRel :
    NDef (psArith hS hG) 3 fun v ↦ CpxAddRel (modelNOf S G) ratAddPar (v 0) (v 1) (v 2) := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  let ps := psArith hS hG
  refine (((NDef.isPair ps (k := 9) hN (.inr 6) (.inr 5) (.inr 4)).and
    ((NDef.isPair ps (k := 9) hN (.inr 7) (.inr 3) (.inr 2)).and
    ((NDef.isPair ps (k := 9) hN (.inr 8) (.inr 1) (.inr 0)).and
    (((ndef_isRealAdd hS hG).subst ![.inr 5, .inr 3, .inr 1]).and
      ((ndef_isRealAdd hS hG).subst ![.inr 4, .inr 2, .inr 0]))))).exN.exN.exN.exN.exN.exN)
    |>.of_iff fun v _ ↦ by
      simp [CpxAddRel, ps]

theorem ndef_cpxMulRel :
    NDef (psArith hS hG) 3 fun v ↦
      CpxMulRel (modelNOf S G) ratAddPar ratNegPar ratMulPar (v 0) (v 1) (v 2) := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  let ps := psArith hS hG
  refine (((NDef.isPair ps (k := 9) hN (.inr 6) (.inr 5) (.inr 4)).and
    ((NDef.isPair ps (k := 9) hN (.inr 7) (.inr 3) (.inr 2)).and
    ((NDef.isPair ps (k := 9) hN (.inr 8) (.inr 1) (.inr 0)).and
    (((ndef_realMulSub hS hG).subst ![.inr 5, .inr 3, .inr 4, .inr 2, .inr 1]).and
      ((ndef_realMulAdd hS hG).subst
        ![.inr 5, .inr 2, .inr 4, .inr 3, .inr 0]))))).exN.exN.exN.exN.exN.exN).of_iff
    fun v _ ↦ by
      simp [CpxMulRel, ps]

theorem ndef_cpxConjRel :
    NDef (psArith hS hG) 2 fun v ↦ CpxConjRel (modelNOf S G) ratNegPar (v 0) (v 1) := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  let ps := psArith hS hG
  refine (((NDef.isPair ps (k := 5) hN (.inr 3) (.inr 2) (.inr 1)).and
    ((NDef.isPair ps (k := 5) hN (.inr 4) (.inr 2) (.inr 0)).and
      ((ndef_isRealNeg hS hG).subst ![.inr 1, .inr 0]))).exN.exN.exN).of_iff fun v _ ↦ by
      simp [CpxConjRel, ps]

theorem ndef_cpxIpRel :
    NDef (psArith hS hG) 3 fun v ↦
      CpxIpRel (modelNOf S G) ratAddPar ratNegPar ratMulPar (v 0) (v 1) (v 2) := by
  refine ((((ndef_cpxConjRel hS hG).subst ![.inr 1, .inr 0]).and
    ((ndef_cpxMulRel hS hG).subst ![.inr 0, .inr 2, .inr 3])).exN).of_iff fun v _ ↦ by
      simp [CpxIpRel]

theorem cpxAddRel_iff {x y z : ZFSet.{0}} (hx : x ∈ CN (modelNOf S G))
    (hy : y ∈ CN (modelNOf S G)) (hz : z ∈ CN (modelNOf S G)) :
    CpxAddRel (modelNOf S G) ratAddPar x y z ↔ z = cpxCut (decC x + decC y) := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hQZ := QZ_mem_modelNOf hS.toCohenHull5 hG
  obtain ⟨_, x₁, x₂, hx₁, hx₂, rfl⟩ := mem_CN.1 hx
  obtain ⟨_, y₁, y₂, hy₁, hy₂, rfl⟩ := mem_CN.1 hy
  obtain ⟨_, z₁, z₂, hz₁, hz₂, rfl⟩ := mem_CN.1 hz
  constructor
  · rintro ⟨a₁, -, a₂, -, b₁, -, b₂, -, c₁, -, c₂, -, ex, ey, ez, h1, h2⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 ex
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 ey
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 ez
    rw [(isRealAdd_iff hN hQZ hx₁ hy₁ hz₁.1).1 h1, (isRealAdd_iff hN hQZ hx₂ hy₂ hz₂.1).1 h2]
    simp [cpxCut]
  · intro heq
    simp only [cpxCut, decC_pair, Complex.add_re, Complex.add_im] at heq
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 heq
    exact ⟨x₁, hx₁.1, x₂, hx₂.1, y₁, hy₁.1, y₂, hy₂.1, _, hz₁.1, _, hz₂.1, rfl, rfl, rfl,
      (isRealAdd_iff hN hQZ hx₁ hy₁ hz₁.1).2 rfl, (isRealAdd_iff hN hQZ hx₂ hy₂ hz₂.1).2 rfl⟩

theorem cpxMulRel_iff {x y z : ZFSet.{0}} (hx : x ∈ CN (modelNOf S G))
    (hy : y ∈ CN (modelNOf S G)) (hz : z ∈ CN (modelNOf S G)) :
    CpxMulRel (modelNOf S G) ratAddPar ratNegPar ratMulPar x y z ↔
      z = cpxCut (decC x * decC y) := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hQZ := QZ_mem_modelNOf hS.toCohenHull5 hG
  obtain ⟨_, x₁, x₂, hx₁, hx₂, rfl⟩ := mem_CN.1 hx
  obtain ⟨_, y₁, y₂, hy₁, hy₂, rfl⟩ := mem_CN.1 hy
  obtain ⟨_, z₁, z₂, hz₁, hz₂, rfl⟩ := mem_CN.1 hz
  constructor
  · rintro ⟨a₁, -, a₂, -, b₁, -, b₂, -, c₁, -, c₂, -, ex, ey, ez, hre, him⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 ex
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 ey
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 ez
    obtain ⟨p₁, hp₁, p₂, hp₂, np₂, hnp₂, hmp1, hmp2, hneg, hadd1⟩ := hre
    obtain rfl := (isRealMul_iff hN hQZ hx₁ hy₁ hp₁).1 hmp1
    obtain rfl := (isRealMul_iff hN hQZ hx₂ hy₂ hp₂).1 hmp2
    obtain rfl := (isRealNeg_iff hN hQZ (isCut_realCut hp₂) hnp₂).1 hneg
    have hz1 := (isRealAdd_iff hN hQZ (isCut_realCut hp₁) (isCut_realCut hnp₂) hz₁.1).1 hadd1
    obtain ⟨q₁, hq₁, q₂, hq₂, hmq1, hmq2, hadd2⟩ := him
    obtain rfl := (isRealMul_iff hN hQZ hx₁ hy₂ hq₁).1 hmq1
    obtain rfl := (isRealMul_iff hN hQZ hx₂ hy₁ hq₂).1 hmq2
    have hz2 := (isRealAdd_iff hN hQZ (isCut_realCut hq₁) (isCut_realCut hq₂) hz₂.1).1 hadd2
    simp only [dec_realCut, ← sub_eq_add_neg] at hz1 hz2
    rw [hz1, hz2]
    simp [cpxCut]
  · intro heq
    simp only [cpxCut, decC_pair, Complex.mul_re, Complex.mul_im] at heq
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 heq
    have hp1 := realCut_mul_mem hS hG hx₁ hy₁
    have hp2 := realCut_mul_mem hS hG hx₂ hy₂
    have hnp2 := realCut_neg_mem hS hG (isCut_realCut hp2)
    have hq1 := realCut_mul_mem hS hG hx₁ hy₂
    have hq2 := realCut_mul_mem hS hG hx₂ hy₁
    refine ⟨x₁, hx₁.1, x₂, hx₂.1, y₁, hy₁.1, y₂, hy₂.1, _, hz₁.1, _, hz₂.1, rfl, rfl, rfl,
      ⟨_, hp1, _, hp2, _, hnp2, (isRealMul_iff hN hQZ hx₁ hy₁ hp1).2 rfl,
        (isRealMul_iff hN hQZ hx₂ hy₂ hp2).2 rfl,
        (isRealNeg_iff hN hQZ (isCut_realCut hp2) hnp2).2 rfl,
        (isRealAdd_iff hN hQZ (isCut_realCut hp1) (isCut_realCut hnp2) hz₁.1).2 (by
          simp [sub_eq_add_neg])⟩,
      ⟨_, hq1, _, hq2, (isRealMul_iff hN hQZ hx₁ hy₂ hq1).2 rfl,
        (isRealMul_iff hN hQZ hx₂ hy₁ hq2).2 rfl,
        (isRealAdd_iff hN hQZ (isCut_realCut hq1) (isCut_realCut hq2) hz₂.1).2 (by simp)⟩⟩

theorem cpxIpRel_iff {x y z : ZFSet.{0}} (hx : x ∈ CN (modelNOf S G))
    (hy : y ∈ CN (modelNOf S G)) (hz : z ∈ CN (modelNOf S G)) :
    CpxIpRel (modelNOf S G) ratAddPar ratNegPar ratMulPar x y z ↔
      z = cpxCut (starRingEnd ℂ (decC x) * decC y) := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hQZ := QZ_mem_modelNOf hS.toCohenHull5 hG
  have hC := cpxClosed_modelNOf hS hG
  obtain ⟨_, x₁, x₂, hx₁, hx₂, rfl⟩ := mem_CN.1 hx
  constructor
  · rintro ⟨x', hx'N, ⟨a₁, -, a₂, -, nx₂, hnx₂, ex, ex', hneg⟩, hmul⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 ex
    obtain rfl := (isRealNeg_iff hN hQZ hx₂ hnx₂).1 hneg
    subst ex'
    have hx'CN : ZFSet.pair x₁ (realCut (-dec x₂)) ∈ CN (modelNOf S G) :=
      mem_CN.2 ⟨hx'N, x₁, realCut (-dec x₂), hx₁, isCut_realCut hnx₂, rfl⟩
    rw [(cpxMulRel_iff hS hG hx'CN hy hz).1 hmul]
    congr 2
    apply Complex.ext <;> simp
  · intro heq
    have hx'N : cpxCut (starRingEnd ℂ (decC (ZFSet.pair x₁ x₂))) ∈ modelNOf S G :=
      hC.conj_mem hx
    have hx'CN : cpxCut (starRingEnd ℂ (decC (ZFSet.pair x₁ x₂))) ∈ CN (modelNOf S G) :=
      hC.memCN hN hx'N
    have hx'eq : cpxCut (starRingEnd ℂ (decC (ZFSet.pair x₁ x₂))) =
        ZFSet.pair x₁ (realCut (-dec x₂)) := by
      simp only [cpxCut, decC_pair, Complex.conj_re, Complex.conj_im]
      rw [← eq_realCut_of_isCut hx₁]
    refine ⟨_, hx'N, ⟨x₁, hx₁.1, x₂, hx₂.1, realCut (-dec x₂), realCut_neg_mem hS hG hx₂, rfl,
      hx'eq, (isRealNeg_iff hN hQZ hx₂ (realCut_neg_mem hS hG hx₂)).2 rfl⟩,
      (cpxMulRel_iff hS hG hx'CN hy hz).2 ?_⟩
    simpa using heq

private theorem graph_mem_modelNOf {f : ℂ → ℂ → ℂ} {R : (Fin 3 → ZFSet.{0}) → Prop}
    (hR : NDef (psArith hS hG) 3 R)
    (hiff : ∀ {x y z}, x ∈ CN (modelNOf S G) → y ∈ CN (modelNOf S G) → z ∈ CN (modelNOf S G) →
      (R ![x, y, z] ↔ z = cpxCut (f (decC x) (decC y)))) :
    (ZFSet.prod (ZFSet.prod (CN (modelNOf S G)) (CN (modelNOf S G))) (CN (modelNOf S G))).sep
      (fun w ↦ ∃ x y, w = ZFSet.pair (ZFSet.pair x y) (cpxCut (f (decC x) (decC y)))) ∈
      modelNOf S G := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  let ps := psArith hS hG
  have hCN := CN_mem_modelNOf hS.toCohenHull5 hG
  have hDom := prod_mem_N hG (prod_mem_N hG hCN hCN) hCN
  have hRel : NDef ps 1 fun v ↦
      ∃ x ∈ modelNOf S G, ∃ y ∈ modelNOf S G, ∃ z ∈ modelNOf S G,
        ∃ p ∈ modelNOf S G, p = ZFSet.pair x y ∧ v 0 = ZFSet.pair p z ∧ R ![x, y, z] := by
    refine (((NDef.isPair ps (k := 5) hN (.inr 0) (.inr 3) (.inr 2)).and
      ((NDef.isPair ps (k := 5) hN (.inr 4) (.inr 0) (.inr 1)).and
        (hR.subst ![.inr 3, .inr 2, .inr 1]))).exN.exN.exN.exN).of_iff fun v _ ↦ ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
      slotVal_inr]
    refine exists_congr fun x ↦ and_congr Iff.rfl (exists_congr fun y ↦ and_congr Iff.rfl
      (exists_congr fun z ↦ and_congr Iff.rfl (exists_congr fun p ↦ and_congr Iff.rfl
        (and_congr Iff.rfl (and_congr Iff.rfl (iff_of_eq ?_))))))
    congr 1; funext i; fin_cases i <;> rfl
  have hsep := sep_mem_N hG hRel Fin.elim0 (fun i ↦ i.elim0) hDom
  convert hsep using 1
  ext w
  rw [ZFSet.mem_sep, ZFSet.mem_sep]
  refine and_congr_right fun hw ↦ ?_
  obtain ⟨p, hp, z, hz, rfl⟩ := ZFSet.mem_prod.1 hw
  obtain ⟨x, hx, y, hy, rfl⟩ := ZFSet.mem_prod.1 hp
  change (∃ x' y', ZFSet.pair (ZFSet.pair x y) z =
      ZFSet.pair (ZFSet.pair x' y') (cpxCut (f (decC x') (decC y')))) ↔
    ∃ x' ∈ modelNOf S G, ∃ y' ∈ modelNOf S G, ∃ z' ∈ modelNOf S G, ∃ q ∈ modelNOf S G,
      q = ZFSet.pair x' y' ∧ ZFSet.pair (ZFSet.pair x y) z = ZFSet.pair q z' ∧ R ![x', y', z']
  constructor
  · rintro ⟨x', y', heq⟩
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 heq
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 h1
    exact ⟨x, (mem_CN.1 hx).1, y, (mem_CN.1 hy).1, z, (mem_CN.1 hz).1,
      ZFSet.pair x y, pair_mem_N' hG (mem_CN.1 hx).1 (mem_CN.1 hy).1, rfl, rfl,
      (hiff hx hy hz).2 h2⟩
  · rintro ⟨x', -, y', -, z', -, q, -, rfl, heq, hR'⟩
    obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 heq
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 h1
    subst h2
    exact ⟨x, y, by rw [(hiff hx hy hz).1 hR']⟩

theorem cpxAdd_mem_modelNOf : cpxAdd (modelNOf S G) ∈ modelNOf S G := by
  unfold cpxAdd
  exact graph_mem_modelNOf hS hG (f := fun a b ↦ a + b) (ndef_cpxAddRel hS hG)
    fun hx hy hz ↦ cpxAddRel_iff hS hG hx hy hz

theorem cpxSmul_mem_modelNOf : cpxSmul (modelNOf S G) ∈ modelNOf S G := by
  unfold cpxSmul
  exact graph_mem_modelNOf hS hG (f := fun a b ↦ a * b) (ndef_cpxMulRel hS hG)
    fun hx hy hz ↦ cpxMulRel_iff hS hG hx hy hz

theorem cpxIp_mem_modelNOf : cpxIp (modelNOf S G) ∈ modelNOf S G := by
  unfold cpxIp
  exact graph_mem_modelNOf hS hG (f := fun a b ↦ starRingEnd ℂ a * b) (ndef_cpxIpRel hS hG)
    fun hx hy hz ↦ cpxIpRel_iff hS hG hx hy hz

/-- **`cpxIPS N ∈ N`** for Cohen's `N` (any `CohenHull6` hull, any generic `G`). -/
theorem cpxIPS_mem_modelNOf : cpxIPS (modelNOf S G) ∈ modelNOf S G :=
  pair_mem_N' hG (CN_mem_modelNOf hS.toCohenHull5 hG)
    (pair_mem_N' hG (cpxAdd_mem_modelNOf hS hG)
      (pair_mem_N' hG (cpxSmul_mem_modelNOf hS hG) (cpxIp_mem_modelNOf hS hG)))

end Cohen

end OnbCohen.Hilbert
