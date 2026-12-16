import OnbCohen.Hilbert.M3.NatArith

/-!
# Dependent-choice sequence inside a transitive model of `ZF` (Push H2e, item 1)

Isolates L11 step 5 from forcing. For an arbitrary transitive set `N` with `ω ∈ N` and
`N ⊨ ZF Lset`, given `X, R, F ∈ N`, a set `Z`, and `x₀ ∈ X ∩ Z` such that:
* `Z ∩ X` is closed under taking an `R`-successor, and
* `F` is a functional set of pairs `(natZ n, y)` (`y ∈ Z`) surjective onto `Z`,

there is a function `f ∈ N` with domain `ω`, `f(∅) = x₀`, and `f(n), f(n+1) ∈ X`,
`(f(n), f(n+1)) ∈ R` for every `n ∈ ω`.

## Construction of `f ∈ N` (three Separations via `DefBy`)
1. `T ⊆ ω × ω`: the graph of the next-code function `g : ℕ → ℕ` sending `m` to the least `n'`
   whose `F`-value `v ∈ X` satisfies `(u, v) ∈ R` (for `(natZ m, u) ∈ F`), or `0` if none.
2. `h ⊆ ω × ω`: the graph of `j ↦ g^[j] i₀` (where `i₀` is the least code of `x₀` in `F`),
   defined via `IterGraph` and decoded by `iterGraph_iff`.
3. `f ⊆ ω × X`: the composition `{(j, y) ∈ ω × X : ∃ c, (j, c) ∈ h ∧ (c, y) ∈ F}`.

## Main results
* `sep_mem_of_defBy`, `insertClosed_of_ZF_set`, `prod_mem_of_ZF`: ZF closure helpers for any
  transitive `N ⊨ ZF Lset`.
* `exists_dcSeq_of_enum`: the general transitive-model recursion lemma.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Cohen OnbCohen.Hilbert

/-! ### Closure of an arbitrary transitive `N ⊨ ZF Lset` -/

private theorem pairing_mem_ZF : pairing Lset ∈ ZF Lset :=
  Or.inl (Or.inl (Or.inl (by simp)))

private theorem union_mem_ZF : union Lset ∈ ZF Lset :=
  Or.inl (Or.inl (Or.inl (by simp)))

private theorem powerSet_mem_ZF : powerSet Lset ∈ ZF Lset :=
  Or.inl (Or.inl (Or.inl (by simp)))

section ZFHelpers

variable {N : ZFSet.{0}} (hN : N.IsTransitive)
include hN

/-- **Separation in any transitive `N ⊨ ZF Lset`** for a relation defined by a `DefBy` formula. -/
theorem sep_mem_of_defBy (hZF : letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) {k : ℕ}
    {φ : Lset.BoundedFormula Empty (k + 1)} {R : (Fin (k + 1) → ZFSet.{0}) → Prop}
    (hφ : DefBy N φ R) (w : Fin k → ZFSet.{0}) (hw : ∀ i, w i ∈ N) {A : ZFSet.{0}} (hA : A ∈ N) :
    A.sep (fun z ↦ R (Matrix.vecCons z w)) ∈ N := by
  let := setStr N
  have : SetStructure Lset {x // x ∈ N} (memN N) := Lset.setStructureOf _
  have := hZF
  have hsep := (realize_separation (L := Lset) (r := memN N) k φ).1
    (Theory.realize_sentence_of_mem (ZF Lset) (separation_mem_ZF Lset k φ))
  let w' : Fin k → {x // x ∈ N} := fun j ↦ ⟨w (Fin.rev j), hw _⟩
  obtain ⟨y, hy⟩ := hsep w' ⟨A, hA⟩
  have hkey : ∀ z : {x // x ∈ N}, z.1 ∈ y.1 ↔ z.1 ∈ A ∧ R (Matrix.vecCons z.1 w) := by
    intro z
    have h1 := hy z
    have h2 := hφ (Fin.snoc (α := fun _ ↦ {x // x ∈ N}) w' z)
    rw [DefBy.rev_snoc] at h2
    have hw' : (fun i ↦ (w' (Fin.rev i)).1) = w := by funext i; simp [w']
    rw [hw'] at h2
    exact h1.trans (and_congr Iff.rfl h2)
  have heq : A.sep (fun z ↦ R (Matrix.vecCons z w)) = y.1 := by
    ext z
    rw [ZFSet.mem_sep]
    exact ⟨fun ⟨hzA, hR⟩ ↦ (hkey ⟨z, hN.mem_trans hzA hA⟩).2 ⟨hzA, hR⟩,
      fun hzy ↦ (hkey ⟨z, hN.mem_trans hzy y.2⟩).1 hzy⟩
  exact heq ▸ y.2

/-- Every transitive `N ⊨ ZF Lset` is closed under `insert`. -/
theorem insertClosed_of_ZF_set (hZF : letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) :
    InsertClosed N := by
  intro x hx y hy
  let := setStr N
  have : SetStructure Lset {z // z ∈ N} (memN N) := Lset.setStructureOf _
  have : Nonempty {z // z ∈ N} := ⟨⟨x, hx⟩⟩
  have := hZF
  have hpair := (realize_pairing (L := Lset) (r := memN N)).1
    (Theory.realize_sentence_of_mem (ZF Lset) pairing_mem_ZF)
  have hunion := (realize_union (L := Lset) (r := memN N)).1
    (Theory.realize_sentence_of_mem (ZF Lset) union_mem_ZF)
  obtain ⟨p, hxp, -⟩ := hpair ⟨x, hx⟩ ⟨x, hx⟩
  have hsN : ({x} : ZFSet.{0}) ∈ N := by
    have h := sep_mem_of_defBy hN hZF (DefBy.eq (N := N) (k := 2) 0 1) ![x]
      (fun i ↦ by fin_cases i; exact hx) p.2
    convert h using 1
    ext z
    simp only [ZFSet.mem_singleton, ZFSet.mem_sep, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun hzx ↦ ⟨hzx ▸ hxp, hzx⟩, fun h ↦ h.2⟩
  obtain ⟨q, hxq, hyq⟩ := hpair ⟨{x}, hsN⟩ ⟨y, hy⟩
  obtain ⟨U, hU⟩ := hunion q
  have hxU : x ∈ U.1 := hU ⟨{x}, hsN⟩ ⟨x, hx⟩ ⟨ZFSet.mem_singleton.2 rfl, hxq⟩
  have hyU : ∀ z ∈ y, z ∈ U.1 := fun z hz ↦ hU ⟨y, hy⟩ ⟨z, hN.mem_trans hz hy⟩ ⟨hz, hyq⟩
  have h := sep_mem_of_defBy hN hZF ((DefBy.eq (N := N) (k := 3) 0 1).or (DefBy.mem 0 2))
    ![x, y] (fun i ↦ by fin_cases i <;> assumption) U.2
  convert h using 1
  ext z
  simp only [ZFSet.mem_insert_iff, ZFSet.mem_sep, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  exact ⟨fun hz ↦ ⟨hz.elim (fun h ↦ h ▸ hxU) (hyU z), hz⟩, fun h ↦ h.2⟩

/-- Formula `∃ a ∈ A, ∃ b ∈ B, z = (a, b)` in variables `(z, A, B)`. -/
private def inProdBF : Lset.BoundedFormula Empty 3 :=
  ∃' (∃' (memBF 1 3 ⊓ (memBF 0 4 ⊓ reindex isPairBF (Fin.rev ∘ ![2, 1, 0]))))

private theorem defBy_inProdBF :
    DefBy N inProdBF fun v ↦
      ∃ a ∈ N, ∃ b ∈ N, a ∈ v 1 ∧ b ∈ v 2 ∧ v 0 = ZFSet.pair a b :=
  (((DefBy.mem 1 3).and ((DefBy.mem 0 4).and (DefBy.isPair hN 2 1 0))).ex.ex).of_iff
    fun v _ ↦ by simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- **Cartesian products in any transitive `N ∋ ω` with `N ⊨ ZF Lset`.** -/
theorem prod_mem_of_ZF (hω : ZFSet.omega ∈ N)
    (hZF : letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) {A B : ZFSet.{0}} (hA : A ∈ N)
    (hB : B ∈ N) : ZFSet.prod A B ∈ N := by
  have hI := insertClosed_of_ZF_set hN hZF
  have h0 := empty_mem_of_omega_mem hN hω
  let := setStr N
  have : SetStructure Lset {z // z ∈ N} (memN N) := Lset.setStructureOf _
  have : Nonempty {z // z ∈ N} := ⟨⟨_, hω⟩⟩
  have := hZF
  have hpair := (realize_pairing (L := Lset) (r := memN N)).1
    (Theory.realize_sentence_of_mem (ZF Lset) pairing_mem_ZF)
  have hunion := (realize_union (L := Lset) (r := memN N)).1
    (Theory.realize_sentence_of_mem (ZF Lset) union_mem_ZF)
  have hpow := (realize_powerSet (L := Lset) (r := memN N)).1
    (Theory.realize_sentence_of_mem (ZF Lset) powerSet_mem_ZF)
  obtain ⟨q, hAq, hBq⟩ := hpair ⟨A, hA⟩ ⟨B, hB⟩
  obtain ⟨U, hU⟩ := hunion q
  obtain ⟨P1, hP1⟩ := hpow U
  obtain ⟨P2, hP2⟩ := hpow P1
  have hAU : ∀ a ∈ A, a ∈ U.1 := fun a ha ↦ hU ⟨A, hA⟩ ⟨a, hN.mem_trans ha hA⟩ ⟨ha, hAq⟩
  have hBU : ∀ b ∈ B, b ∈ U.1 := fun b hb ↦ hU ⟨B, hB⟩ ⟨b, hN.mem_trans hb hB⟩ ⟨hb, hBq⟩
  have hsubP1 : ∀ z ∈ N, z ⊆ U.1 → z ∈ P1.1 := fun z hz hsub ↦
    hP1 ⟨z, hz⟩ fun w hw ↦ hsub hw
  have hsubP2 : ∀ z ∈ N, z ⊆ P1.1 → z ∈ P2.1 := fun z hz hsub ↦
    hP2 ⟨z, hz⟩ fun w hw ↦ hsub hw
  have hpairP2 : ∀ a ∈ A, ∀ b ∈ B, ZFSet.pair a b ∈ P2.1 := by
    intro a ha b hb
    have haN := hN.mem_trans ha hA
    have hbN := hN.mem_trans hb hB
    have h1N : ({a} : ZFSet.{0}) ∈ N := hI a haN ∅ h0
    have h2N : ({a, b} : ZFSet.{0}) ∈ N := hI a haN {b} (hI b hbN ∅ h0)
    have h1P : ({a} : ZFSet.{0}) ∈ P1.1 := hsubP1 _ h1N fun z hz ↦ by
      rw [ZFSet.mem_singleton] at hz; exact hz ▸ hAU a ha
    have h2P : ({a, b} : ZFSet.{0}) ∈ P1.1 := hsubP1 _ h2N fun z hz ↦ by
      rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hz
      rcases hz with hz | hz
      · exact hz ▸ hAU a ha
      · exact hz ▸ hBU b hb
    refine hsubP2 _ (hI.pair_mem h0 haN hbN) fun z hz ↦ ?_
    rw [ZFSet.pair, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact h1P
    · exact h2P
  have hsep := sep_mem_of_defBy hN hZF (defBy_inProdBF hN) ![A, B]
    (fun i ↦ by fin_cases i <;> assumption) P2.2
  convert hsep using 1
  ext z
  rw [ZFSet.mem_prod, ZFSet.mem_sep]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨hpairP2 a ha b hb, a, hN.mem_trans ha hA, b, hN.mem_trans hb hB, ha, hb, rfl⟩
  · rintro ⟨-, a, -, b, -, ha, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

end ZFHelpers

/-! ### The three explicit `DefBy` formulas for `T`, `h`, and `f` -/

section Formulas

/-- `Good N F X R c c'`: `c'` codes an `R`-successor in `X` of the `F`-value at `c`. -/
private def Good (N F X R c c' : ZFSet.{0}) : Prop :=
  ∃ u ∈ N, ∃ v ∈ N, ZFSet.pair c u ∈ F ∧ ZFSet.pair c' v ∈ F ∧ v ∈ X ∧ ZFSet.pair u v ∈ R

/-- Formula for `Good`, variables `(c, c', F, X, R)`. -/
private def goodBF : Lset.BoundedFormula Empty 5 :=
  ∃' (∃' (reindex pairInBF (Fin.rev ∘ ![2, 1, 4]) ⊓
    (reindex pairInBF (Fin.rev ∘ ![3, 0, 4]) ⊓
      (memBF 0 5 ⊓ reindex pairInBF (Fin.rev ∘ ![1, 0, 6])))))

private theorem defBy_goodBF {N : ZFSet.{0}} (hN : N.IsTransitive) :
    DefBy N goodBF fun v ↦ Good N (v 2) (v 3) (v 4) (v 0) (v 1) :=
  (((DefBy.pairIn hN 2 1 4).and ((DefBy.pairIn hN 3 0 4).and
    ((DefBy.mem 0 5).and (DefBy.pairIn hN 1 0 6)))).ex.ex).of_iff fun v _ ↦ by
    simp [Good, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- `StepCond N w F X R c c'`: `c'` is the `∈`-least `Good`-successor of `c`, or there is no
`Good`-successor of `c` in `w` and `c' = ∅`. -/
private def StepCond (N w F X R c c' : ZFSet.{0}) : Prop :=
  (Good N F X R c c' ∧ ∀ d ∈ N, d ∈ c' → ¬ Good N F X R c d) ∨
    ((¬ ∃ d ∈ N, d ∈ w ∧ Good N F X R c d) ∧ c' = ∅)

/-- Formula for `StepCond`, variables `(c, c', w, F, X, R)`. -/
private def stepCondBF : Lset.BoundedFormula Empty 6 :=
  (reindex goodBF (Fin.rev ∘ ![0, 1, 3, 4, 5] ∘ Fin.rev) ⊓
      ∀' ((memBF 0 2).imp (∼(reindex goodBF (Fin.rev ∘ ![1, 0, 4, 5, 6] ∘ Fin.rev))))) ⊔
    ((∼(∃' (memBF 0 3 ⊓ reindex goodBF (Fin.rev ∘ ![1, 0, 4, 5, 6] ∘ Fin.rev)))) ⊓
      reindex isEmptyBF (Fin.rev ∘ ![1]))

private theorem defBy_stepCondBF {N : ZFSet.{0}} (hN : N.IsTransitive) :
    DefBy N stepCondBF fun v ↦ StepCond N (v 2) (v 3) (v 4) (v 5) (v 0) (v 1) := by
  have hg1 := (defBy_goodBF hN).subst (k := 6) ![0, 1, 3, 4, 5]
  have hg2 := (defBy_goodBF hN).subst (k := 7) ![1, 0, 4, 5, 6]
  have h1 := hg1.and ((DefBy.mem (N := N) (k := 7) 0 2).imp hg2.not).all
  have h2 := ((DefBy.mem (N := N) (k := 7) 0 3).and hg2).ex.not.and (DefBy.isEmpty hN 1)
  exact (h1.or h2).of_iff fun v _ ↦ by
    simp [StepCond, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- Formula for the step graph `T`: `∃ c c', p = (c, c') ∧ StepCond c c'`, variables
`(p, w, F, X, R)`. -/
private def stepGraphBF : Lset.BoundedFormula Empty 5 :=
  ∃' (∃' (reindex isPairBF (Fin.rev ∘ ![2, 1, 0]) ⊓
    reindex stepCondBF (Fin.rev ∘ ![1, 0, 3, 4, 5, 6] ∘ Fin.rev)))

private theorem defBy_stepGraphBF {N : ZFSet.{0}} (hN : N.IsTransitive) :
    DefBy N stepGraphBF fun v ↦
      ∃ c ∈ N, ∃ c' ∈ N, v 0 = ZFSet.pair c c' ∧
        StepCond N (v 1) (v 2) (v 3) (v 4) c c' := by
  have h := ((DefBy.isPair hN (k := 7) 2 1 0).and
    ((defBy_stepCondBF hN).subst ![1, 0, 3, 4, 5, 6])).ex.ex
  exact h.of_iff fun v _ ↦ by
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- Formula for `IterGraph N b c (fun f ↦ ∃ z ∈ N, z = ∅ ∧ (z, c0) ∈ f) (fun y y' ↦ (y, y') ∈ T)`
in variables `(b, c, c0, T)`. -/
private def iterRelBF : Lset.BoundedFormula Empty 4 :=
  ∃' (
    (∃' (reindex isSuccBF (Fin.rev ∘ ![0, 2]) ⊓ reindex funOnBF (Fin.rev ∘ ![1, 0]))) ⊓
    ((∃' (reindex isEmptyBF (Fin.rev ∘ ![0]) ⊓ reindex pairInBF (Fin.rev ∘ ![0, 4, 1]))) ⊓
    ((∀' ((memBF 0 2).imp (∀' ((reindex isSuccBF (Fin.rev ∘ ![0, 1])).imp
      (∀' ((reindex pairInBF (Fin.rev ∘ ![2, 0, 3])).imp
        (∀' ((reindex pairInBF (Fin.rev ∘ ![2, 0, 4])).imp
          (reindex pairInBF (Fin.rev ∘ ![1, 0, 8])))))))))) ⊓
    reindex pairInBF (Fin.rev ∘ ![1, 2, 0]))))

private theorem defBy_iterRelBF {N : ZFSet.{0}} (hN : N.IsTransitive) :
    DefBy N iterRelBF fun v ↦
      IterGraph N (v 0) (v 1) (fun f ↦ ∃ z ∈ N, z = ∅ ∧ ZFSet.pair z (v 2) ∈ f)
        (fun y y' ↦ ZFSet.pair y y' ∈ v 3) := by
  have h1 := ((DefBy.isSucc hN (k := 6) 0 2).and (DefBy.funOn hN 1 0)).ex
  have h2 := ((DefBy.isEmpty hN (k := 6) 0).and (DefBy.pairIn hN 0 4 1)).ex
  have h3 := ((DefBy.mem (N := N) (k := 6) 0 2).imp
    ((DefBy.isSucc hN (k := 7) 0 1).imp
      ((DefBy.pairIn hN (k := 8) 2 0 3).imp
        ((DefBy.pairIn hN (k := 9) 2 0 4).imp (DefBy.pairIn hN 1 0 8)).all).all).all).all
  have h4 := DefBy.pairIn hN (k := 5) 1 2 0
  exact (h1.and (h2.and (h3.and h4))).ex.of_iff fun v _ ↦ by
    simp [IterGraph, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- Formula for the iteration graph `h`: `∃ b c, p = (b, c) ∧ iterRelBF b c c0 T`,
variables `(p, c0, T)`. -/
private def iterGraphBF : Lset.BoundedFormula Empty 3 :=
  ∃' (∃' (reindex isPairBF (Fin.rev ∘ ![2, 1, 0]) ⊓
    reindex iterRelBF (Fin.rev ∘ ![1, 0, 3, 4] ∘ Fin.rev)))

private theorem defBy_iterGraphBF {N : ZFSet.{0}} (hN : N.IsTransitive) :
    DefBy N iterGraphBF fun v ↦
      ∃ b ∈ N, ∃ c ∈ N, v 0 = ZFSet.pair b c ∧
        IterGraph N b c (fun f ↦ ∃ z ∈ N, z = ∅ ∧ ZFSet.pair z (v 1) ∈ f)
          (fun y y' ↦ ZFSet.pair y y' ∈ v 2) := by
  have h := ((DefBy.isPair hN (k := 5) 2 1 0).and
    ((defBy_iterRelBF hN).subst ![1, 0, 3, 4])).ex.ex
  exact h.of_iff fun v _ ↦ by
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- Formula for the composition graph `f`: `∃ j y, p = (j, y) ∧ ∃ c, (j, c) ∈ h ∧ (c, y) ∈ F`,
variables `(p, h, F)`. -/
private def compGraphBF : Lset.BoundedFormula Empty 3 :=
  ∃' (∃' (reindex isPairBF (Fin.rev ∘ ![2, 1, 0]) ⊓
    ∃' (reindex pairInBF (Fin.rev ∘ ![2, 0, 4]) ⊓ reindex pairInBF (Fin.rev ∘ ![0, 1, 5]))))

private theorem defBy_compGraphBF {N : ZFSet.{0}} (hN : N.IsTransitive) :
    DefBy N compGraphBF fun v ↦
      ∃ j ∈ N, ∃ y ∈ N, v 0 = ZFSet.pair j y ∧
        ∃ c ∈ N, ZFSet.pair j c ∈ v 1 ∧ ZFSet.pair c y ∈ v 2 := by
  have h := ((DefBy.isPair hN (k := 5) 2 1 0).and
    (((DefBy.pairIn hN (k := 6) 2 0 4).and (DefBy.pairIn hN 0 1 5)).ex)).ex.ex
  exact h.of_iff fun v _ ↦ by
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

end Formulas

/-! ### The recursion lemma for an arbitrary transitive model of `ZF` -/

/-- **L11 step 5 (isolated from forcing).** Inside any transitive `N ∋ ω` with `N ⊨ ZF Lset`,
if `X, R, F ∈ N`, `x₀ ∈ X ∩ Z`, `Z ∩ X` is closed under taking an `R`-successor, and `F` is a
functional set of pairs `(natZ n, y)` (`y ∈ Z`) surjective onto `Z`, then there is a function
`f ∈ N` with domain `ω`, `f(∅) = x₀`, and `f(n), f(n+1) ∈ X`, `(f(n), f(n+1)) ∈ R` for all
`n ∈ ω`. -/
theorem exists_dcSeq_of_enum {N X R Z F x₀ : ZFSet.{0}} (hN : N.IsTransitive)
    (hω : ZFSet.omega ∈ N) (hZF : letI := setStr N; {x // x ∈ N} ⊨ ZF Lset)
    (hX : X ∈ N) (hR : R ∈ N) (hF : F ∈ N) (hx₀X : x₀ ∈ X) (hx₀Z : x₀ ∈ Z)
    (hZclosed : ∀ y ∈ Z, y ∈ X → ∃ y' ∈ Z, y' ∈ X ∧ ZFSet.pair y y' ∈ R)
    (hFshape : ∀ p ∈ F, ∃ n : ℕ, ∃ y ∈ Z, p = ZFSet.pair (natZ n) y)
    (hFfunc : ∀ n y y', ZFSet.pair n y ∈ F → ZFSet.pair n y' ∈ F → y = y')
    (hFonto : ∀ y ∈ Z, ∃ n : ℕ, ZFSet.pair (natZ n) y ∈ F) :
    ∃ f ∈ N, IsFunOn ZFSet.omega f ∧ ZFSet.pair ∅ x₀ ∈ f ∧
      ∀ n ∈ ZFSet.omega, ∀ a b, ZFSet.pair n a ∈ f → ZFSet.pair (insert n n) b ∈ f →
        a ∈ X ∧ b ∈ X ∧ ZFSet.pair a b ∈ R := by
  classical
  have hI : InsertClosed N := insertClosed_of_ZF_set hN hZF
  have h0 : (∅ : ZFSet.{0}) ∈ N := empty_mem_of_omega_mem hN hω
  have hnat : ∀ n : ℕ, natZ n ∈ N := fun n ↦ hN.mem_trans (natZ_mem_omega n) hω
  have hωω : ZFSet.prod ZFSet.omega ZFSet.omega ∈ N := prod_mem_of_ZF hN hω hZF hω hω
  have hωX : ZFSet.prod ZFSet.omega X ∈ N := prod_mem_of_ZF hN hω hZF hω hX
  -- Metatheory start code `i₀` and total step function `g : ℕ → ℕ`.
  let i₀ : ℕ := Nat.find (hFonto x₀ hx₀Z)
  have hi₀F : ZFSet.pair (natZ i₀) x₀ ∈ F := Nat.find_spec (hFonto x₀ hx₀Z)
  let HasNext : ℕ → ℕ → Prop := fun m n' ↦
    ∃ u v, ZFSet.pair (natZ m) u ∈ F ∧ ZFSet.pair (natZ n') v ∈ F ∧ v ∈ X ∧ ZFSet.pair u v ∈ R
  let g : ℕ → ℕ := fun m ↦ if h : ∃ n', HasNext m n' then Nat.find h else 0
  have hGood_iff : ∀ m n' : ℕ, Good N F X R (natZ m) (natZ n') ↔ HasNext m n' := by
    intro m n'
    constructor
    · rintro ⟨u, -, v, -, hu, hv, hvX, huv⟩
      exact ⟨u, v, hu, hv, hvX, huv⟩
    · rintro ⟨u, v, hu, hv, hvX, huv⟩
      exact ⟨u, (pair_mem_N hN hF hu).2, v, (pair_mem_N hN hF hv).2, hu, hv, hvX, huv⟩
  have hStepCond_iff : ∀ m n' : ℕ,
      StepCond N ZFSet.omega F X R (natZ m) (natZ n') ↔ n' = g m := by
    intro m n'
    by_cases hex : ∃ k, HasNext m k
    · have hexN : ∃ d ∈ N, d ∈ ZFSet.omega ∧ Good N F X R (natZ m) d := by
        obtain ⟨k, hk⟩ := hex
        exact ⟨natZ k, hnat k, natZ_mem_omega k, (hGood_iff m k).2 hk⟩
      simp only [StepCond, hexN, not_true_eq_false, false_and, or_false, g, dite_eq_left, hex]
      rw [hGood_iff]
      constructor
      · rintro ⟨hn', hmin⟩
        have hle : Nat.find hex ≤ n' := Nat.find_min' hex hn'
        refine le_antisymm ?_ hle
        by_contra hlt
        push Not at hlt
        exact hmin (natZ (Nat.find hex)) (hnat _) (natZ_mem_natZ_iff.2 hlt)
          ((hGood_iff m _).2 (Nat.find_spec hex))
      · rintro rfl
        refine ⟨Nat.find_spec hex, fun d _ hd hgd ↦ ?_⟩
        obtain ⟨k, hk, rfl⟩ := mem_natZ_iff'.1 hd
        exact Nat.find_min hex hk ((hGood_iff m k).1 hgd)
    · have hno : ¬ ∃ d ∈ N, d ∈ ZFSet.omega ∧ Good N F X R (natZ m) d := by
        rintro ⟨d, -, hdω, hgd⟩
        obtain ⟨k, rfl⟩ := mem_omega_iff.1 hdω
        exact hex ⟨k, (hGood_iff m k).1 hgd⟩
      have hng : ¬ Good N F X R (natZ m) (natZ n') := fun h ↦ hex ⟨n', (hGood_iff m n').1 h⟩
      simp only [StepCond, hng, false_and, hno, not_false_eq_true, true_and, false_or,
        g, dite_eq_right, hex]
      exact ⟨fun h ↦ natZ_injective h, fun h ↦ by rw [h]; rfl⟩
  -- Step 1: `T ∈ N` is the graph of `g` on `ω × ω`.
  let T : ZFSet.{0} := (ZFSet.prod ZFSet.omega ZFSet.omega).sep fun p ↦
    ∃ c ∈ N, ∃ c' ∈ N, p = ZFSet.pair c c' ∧ StepCond N ZFSet.omega F X R c c'
  have hTN : T ∈ N := by
    simpa only [T, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
      sep_mem_of_defBy hN hZF (defBy_stepGraphBF hN) ![ZFSet.omega, F, X, R]
        (fun i ↦ by fin_cases i <;> assumption) hωω
  have hT_iff : ∀ m : ℕ, ∀ y' : ZFSet.{0}, ZFSet.pair (natZ m) y' ∈ T ↔ y' = natZ (g m) := by
    intro m y'
    simp only [T, ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨⟨-, hy'ω⟩, c, -, c', -, heq, hsc⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 heq
      obtain ⟨n', rfl⟩ := mem_omega_iff.1 hy'ω
      rw [(hStepCond_iff m n').1 hsc]
    · rintro rfl
      exact ⟨⟨natZ_mem_omega m, natZ_mem_omega _⟩, natZ m, hnat m, natZ (g m), hnat _, rfl,
        (hStepCond_iff m (g m)).2 rfl⟩
  -- Step 2: `h ∈ N` is the graph of `j ↦ g^[j] i₀` on `ω × ω`.
  let h : ZFSet.{0} := (ZFSet.prod ZFSet.omega ZFSet.omega).sep fun p ↦
    ∃ b ∈ N, ∃ c ∈ N, p = ZFSet.pair b c ∧
      IterGraph N b c (fun t ↦ ∃ z ∈ N, z = ∅ ∧ ZFSet.pair z (natZ i₀) ∈ t)
        (fun y y' ↦ ZFSet.pair y y' ∈ T)
  have hhN : h ∈ N := by
    simpa only [h, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
      sep_mem_of_defBy hN hZF (defBy_iterGraphBF hN) ![natZ i₀, T]
        (fun i ↦ by fin_cases i <;> [exact hnat i₀; exact hTN]) hωω
  have hh_iff : ∀ j : ℕ, ∀ c : ZFSet.{0},
      ZFSet.pair (natZ j) c ∈ h ↔ c = natZ (g^[j] i₀) := by
    intro j c
    have hit := iterGraph_iff hN hI h0
      (Base := fun t ↦ ∃ z ∈ N, z = ∅ ∧ ZFSet.pair z (natZ i₀) ∈ t)
      (S := fun y y' ↦ ZFSet.pair y y' ∈ T) (i₀ := i₀) (g := g)
      (fun t _ ↦ exists_empty_pair_iff h0 (natZ i₀) t) (fun m y' _ ↦ hT_iff m y') j c
    simp only [h, ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨-, b, -, c', -, heq, hgr⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 heq
      exact hit.1 hgr
    · rintro rfl
      exact ⟨⟨natZ_mem_omega j, natZ_mem_omega _⟩, natZ j, hnat j, natZ (g^[j] i₀), hnat _,
        rfl, hit.2 rfl⟩
  -- Induction: every code `g^[j] i₀` maps under `F` into `Z ∩ X`.
  have hcode : ∀ j : ℕ, ∃ y ∈ Z, y ∈ X ∧ ZFSet.pair (natZ (g^[j] i₀)) y ∈ F := by
    intro j
    induction j with
    | zero => exact ⟨x₀, hx₀Z, hx₀X, hi₀F⟩
    | succ j ih =>
      obtain ⟨u, huZ, huX, huF⟩ := ih
      obtain ⟨v, hvZ, hvX, huvR⟩ := hZclosed u huZ huX
      obtain ⟨n', hvF⟩ := hFonto v hvZ
      have hex : ∃ k, HasNext (g^[j] i₀) k := ⟨n', u, v, huF, hvF, hvX, huvR⟩
      have hspec : HasNext (g^[j] i₀) (g^[j + 1] i₀) := by
        rw [Function.iterate_succ_apply']
        simpa only [g, dite_eq_left, hex] using Nat.find_spec hex
      obtain ⟨u', v', -, hv'F, hv'X, -⟩ := hspec
      obtain ⟨_, y, hyZ, heq⟩ := hFshape _ hv'F
      obtain ⟨-, hv'eq⟩ := ZFSet.pair_inj.1 heq
      exact ⟨v', hv'eq ▸ hyZ, hv'X, hv'F⟩
  -- Step 3: `f ∈ N` is the composition `{(j, y) ∈ ω × X : ∃ c ∈ N, (j, c) ∈ h ∧ (c, y) ∈ F}`.
  let f : ZFSet.{0} := (ZFSet.prod ZFSet.omega X).sep fun p ↦
    ∃ j ∈ N, ∃ y ∈ N, p = ZFSet.pair j y ∧ ∃ c ∈ N, ZFSet.pair j c ∈ h ∧ ZFSet.pair c y ∈ F
  have hfN : f ∈ N := by
    simpa only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
      sep_mem_of_defBy hN hZF (defBy_compGraphBF hN) ![h, F]
        (fun i ↦ by fin_cases i <;> [exact hhN; exact hF]) hωX
  have hf_iff : ∀ j : ℕ, ∀ y : ZFSet.{0},
      ZFSet.pair (natZ j) y ∈ f ↔ y ∈ X ∧ ZFSet.pair (natZ (g^[j] i₀)) y ∈ F := by
    intro j y
    simp only [f, ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨⟨-, hyX⟩, j', -, y', -, heq, c, -, hhc, hcF⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 heq
      rw [(hh_iff j c).1 hhc] at hcF
      exact ⟨hyX, hcF⟩
    · rintro ⟨hyX, hyF⟩
      exact ⟨⟨natZ_mem_omega j, hyX⟩, natZ j, hnat j, y, hN.mem_trans hyX hX, rfl,
        natZ (g^[j] i₀), hnat _, (hh_iff j _).2 rfl, hyF⟩
  refine ⟨f, hfN, ?_, ?_, ?_⟩
  · -- `IsFunOn ZFSet.omega f`
    refine ⟨fun z hz ↦ ?_, fun n hn ↦ ?_⟩
    · obtain ⟨j, hj, y, -, rfl⟩ := ZFSet.mem_prod.1 (ZFSet.mem_sep.1 hz).1
      exact ⟨j, hj, y, rfl⟩
    · obtain ⟨j, rfl⟩ := mem_omega_iff.1 hn
      obtain ⟨y, -, hyX, hyF⟩ := hcode j
      refine ⟨y, (hf_iff j y).2 ⟨hyX, hyF⟩, fun y' hy' ↦ ?_⟩
      exact hFfunc _ y' y ((hf_iff j y').1 hy').2 hyF
  · -- `ZFSet.pair ∅ x₀ ∈ f`
    exact (hf_iff 0 x₀).2 ⟨hx₀X, hi₀F⟩
  · -- Step clause of `DCin`
    intro n hn a b ha hb
    obtain ⟨j, rfl⟩ := mem_omega_iff.1 hn
    obtain ⟨haX, haF⟩ := (hf_iff j a).1 ha
    obtain ⟨hbX, hbF⟩ := (hf_iff (j + 1) b).1 hb
    obtain ⟨_, a', ha'Z, heq⟩ := hFshape _ haF
    obtain ⟨-, haeq⟩ := ZFSet.pair_inj.1 heq
    obtain ⟨v, hvZ, hvX, havR⟩ := hZclosed a (haeq ▸ ha'Z) haX
    obtain ⟨n', hvF⟩ := hFonto v hvZ
    have hex : ∃ k, HasNext (g^[j] i₀) k := ⟨n', a, v, haF, hvF, hvX, havR⟩
    have hspec : HasNext (g^[j] i₀) (g^[j + 1] i₀) := by
      rw [Function.iterate_succ_apply']
      simpa only [g, dite_eq_left, hex] using Nat.find_spec hex
    obtain ⟨u, v', huF, hv'F, -, huv'R⟩ := hspec
    rw [hFfunc _ u a huF haF, hFfunc _ v' b hv'F hbF] at huv'R
    exact ⟨haX, hbX, huv'R⟩

end OnbCohen.HS
