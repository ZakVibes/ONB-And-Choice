import OnbCohen.Hilbert.M3.Sigma
import OnbCohen.Hilbert.M3.Finite

/-!
# Finite linear-combination lists in the M3 language (Push 36, part 1)

Design `m3-design.md` §5 and audit O16 E5. A finite `ℚ(i)`-linear combination `linCombN h l`
of elements of `B ⊆ ipsX h` is encoded internally by a length `k ∈ ω`, its successor `k' = k ∪ {k}`,
a function `f` on `k` of `(c, b)` pairs with `c` a Gaussian-rational code and `b ∈ B`, and a
function `s` on `k'` recording the suffix sums `s(j) = linCombN h (l.drop j)` from `s(k) = 0`
down to `s(∅) = linCombN h l`.

## Main definitions
* `smulEqAt`, `zeroAt`: guarded atomic wrappers for `vsmulEqBF` and `isZeroVecBF`.
* `gaussRatTermBF`, `listEntriesBF`, `suffixInSpaceBF`, `suffixBaseBF`, `suffixStepBF`,
  `suffixHeadDistBF`, `approxSpanBF`: irreducible builders encoding finite-list approximation.

## Main results
* `defByOn_approxSpanBF`: under `w = ω`, `IsIPS N h`, `B ⊆ ipsX h`, `x ∈ ipsX h`, `approxSpanBF`
  means `∃ q : ℚ, ε = ratZ q ∧ ∃ l, … ∧ distSq h x (linCombN h l) < q²`.
-/

open FirstOrder Language ZFSet OnbCohen.Forcing OnbCohen.Cohen

namespace OnbCohen.Hilbert

variable {N : ZFSet.{0}} {k : ℕ}

/-! ### Guarded atomic helpers -/

/-- Equality to the scalar product `vsmul h c x` in slots `(h, c, x, z)`. -/
abbrev smulEqAt (h c x z : Fin k) : Lset.BoundedFormula Empty k :=
  reindex vsmulEqBF (Fin.rev ∘ ![h, c, x, z])

theorem defByOn_smulEqAt (hN : N.IsTransitive) (h c x z : Fin k) :
    DefByOn N (fun v ↦ IsIPS N (v h) ∧ v c ∈ CN N ∧ v x ∈ ipsX (v h))
      (smulEqAt h c x z) fun v ↦ v z = vsmul (v h) (v c) (v x) :=
  DefByOn.atomOn vsmulEqBF
    (fun a ↦ IsIPS N (a 0) ∧ a 1 ∈ CN N ∧ a 2 ∈ ipsX (a 0))
    (fun a ↦ a 3 = vsmul (a 0) (a 1) (a 2))
    (fun xs hh ↦ realize_vsmulEqBF hN hh.1 xs rfl hh.2.1 hh.2.2) ![h, c, x, z]

/-- Equality to the zero vector `vzero h` in slots `(h, z)`. -/
abbrev zeroAt (h z : Fin k) : Lset.BoundedFormula Empty k :=
  reindex isZeroVecBF (Fin.rev ∘ ![h, z])

theorem defByOn_zeroAt (hN : N.IsTransitive) (h z : Fin k) :
    DefByOn N (fun v ↦ IsIPS N (v h)) (zeroAt h z) fun v ↦ v z = vzero (v h) :=
  DefByOn.atomOn isZeroVecBF (fun a ↦ IsIPS N (a 0)) (fun a ↦ a 1 = vzero (a 0))
    (fun xs hh ↦ realize_isZeroVecBF hN hh xs rfl) ![h, z]

/-! ### Term and entry clauses -/

/-- A complex code in `N` that decodes to a Gaussian rational. -/
def IsGaussRatCode (N c : ZFSet.{0}) : Prop :=
  IsCpx N c ∧ ∃ a b : ℚ, decC c = (a : ℂ) + (b : ℂ) * Complex.I

/-- Every entry `f(i)` (`i ∈ k`) is a pair `(c, b)` with `c` a Gaussian-rational code and
`b ∈ B`. -/
def ListEntries (N B k f : ZFSet.{0}) : Prop :=
  ∀ i ∈ k, ∃ c b, funApp f i = ZFSet.pair c b ∧ IsGaussRatCode N c ∧ b ∈ B

/-- In slots `(w, B, p)`, `p = (c, b)` with `c` a Gaussian-rational complex code and `b ∈ B`. -/
@[irreducible]
def gaussRatTermBF : Lset.BoundedFormula Empty 3 :=
  ∃' (∃' (reindex isPairBF (Fin.rev ∘ ![4, 1, 0]) ⊓
    (atSlots isCpxBF ![2, 1] ⊓ (atSlots isGaussRatBF ![2, 1] ⊓ memAt 0 3))))

theorem defByOn_gaussRatTermBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega) gaussRatTermBF fun v ↦
      ∃ c b, v 2 = ZFSet.pair c b ∧ IsGaussRatCode N c ∧ b ∈ v 1 := by
  rw [gaussRatTermBF]
  have hp := (DefBy.isPair (N := N) hN (4 : Fin 5) 1 0).defByOn (fun u ↦ u 2 = ZFSet.omega)
  have hc := (defByOn_isCpxBF hN hω hI).substW (![2, 1] : Fin 2 → Fin 5)
  have hg := (defByOn_isGaussRatBF hN hω hI).subst (![2, 1] : Fin 2 → Fin 5)
  have hb := (DefBy.mem (N := N) (0 : Fin 5) 3).defByOn
    (fun u ↦ u 2 = ZFSet.omega ∧ IsCpx N (u 1))
  have hbody := hp.and (hc.and_of ((hg.mono fun _ _ h ↦ h).and hb))
  have hex := (hbody.ex_tail (C := fun u ↦ u 1 = ZFSet.omega)).ex_tail
    (C := fun u ↦ u 0 = ZFSet.omega)
  refine hex.of_iff fun v hv _ ↦ ?_
  constructor
  · rintro ⟨c, _, b, _, hpair, hcpx, hgr, hb⟩
    exact ⟨c, b, hpair, ⟨hcpx, hgr⟩, hb⟩
  · rintro ⟨c, b, hpair, ⟨hcpx, hgr⟩, hb⟩
    obtain ⟨hcN, hbN⟩ := mem_of_pair_mem_N hN (hpair ▸ hv 2)
    exact ⟨c, hcN, b, hbN, hpair, hcpx, hgr, hb⟩

/-- In slots `(w, B, k, f)`, every value `f(i)` (`i ∈ k`) is a valid `(c, b)` term. -/
@[irreducible]
def listEntriesBF : Lset.BoundedFormula Empty 4 :=
  allInBF 2 (atValueBF 0 4 (atSlots gaussRatTermBF ![2, 3, 0]))

theorem defByOn_listEntriesBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsFunOn (v 2) (v 3))
      listEntriesBF fun v ↦ ListEntries N (v 1) (v 2) (v 3) := by
  rw [listEntriesBF]
  let G (v : Fin 4 → ZFSet.{0}) := v 0 = ZFSet.omega ∧ IsFunOn (v 2) (v 3)
  have ht := (defByOn_gaussRatTermBF hN hω hI).substW (![2, 3, 0] : Fin 3 → Fin 6)
  exact DefByOn.allIn (C := G) hN 2
    (defByOn_atValue_tail hN 0 3 4
      (G := fun u : Fin 5 → ZFSet.{0} ↦ G (Matrix.vecTail u) ∧ u 0 ∈ u 3)
      (fun _ h ↦ ⟨h.1.2, h.2⟩) (ht.mono fun _ _ h ↦ h.1.1))

/-! ### Suffix-sum clauses -/

/-- In slots `(h, k', s)`, every value `s(j)` (`j ∈ k'`) lies in the carrier `ipsX h`. -/
@[irreducible]
def suffixInSpaceBF : Lset.BoundedFormula Empty 3 :=
  allInBF 1 (atValueBF 0 3 (spaceMemAt 2 0))

theorem defByOn_suffixInSpaceBF (hN : N.IsTransitive) :
    DefByOn N (fun v ↦ IsIPS N (v 0) ∧ IsFunOn (v 1) (v 2))
      suffixInSpaceBF fun v ↦ ∀ j ∈ v 1, funApp (v 2) j ∈ ipsX (v 0) := by
  rw [suffixInSpaceBF]
  let G (v : Fin 3 → ZFSet.{0}) := IsIPS N (v 0) ∧ IsFunOn (v 1) (v 2)
  exact DefByOn.allIn (C := G) hN 1
    (defByOn_atValue_tail hN 0 2 3
      (G := fun u : Fin 4 → ZFSet.{0} ↦ G (Matrix.vecTail u) ∧ u 0 ∈ u 2)
      (fun _ h ↦ ⟨h.1.2, h.2⟩) ((defByOn_spaceMemAt hN 2 0).mono fun _ _ h ↦ h.1.1))

/-- In slots `(h, k, k', s)`, the final suffix sum `s(k)` is the zero vector `vzero h`. -/
@[irreducible]
def suffixBaseBF : Lset.BoundedFormula Empty 4 :=
  atValueBF 1 3 (zeroAt 1 0)

theorem defByOn_suffixBaseBF (hN : N.IsTransitive) :
    DefByOn N (fun v ↦ IsIPS N (v 0) ∧ IsFunOn (v 2) (v 3) ∧ v 1 ∈ v 2)
      suffixBaseBF fun v ↦ funApp (v 3) (v 1) = vzero (v 0) := by
  rw [suffixBaseBF]
  exact defByOn_atValue_tail hN 1 2 3 (fun _ h ↦ ⟨h.2.1, h.2.2⟩)
    ((defByOn_zeroAt hN 1 0).mono fun _ _ h ↦ h.1)

private abbrev StepGuard (N : ZFSet.{0}) (v : Fin 6 → ZFSet.{0}) : Prop :=
  IsIPS N (v 0) ∧ v 1 ⊆ ipsX (v 0) ∧ v 2 ⊆ v 3 ∧ IsFunOn (v 2) (v 4) ∧
    IsFunOn (v 3) (v 5) ∧ ListEntries N (v 1) (v 2) (v 4) ∧
    ∀ j ∈ v 3, funApp (v 5) j ∈ ipsX (v 0)

/-- In slots `(h, B, k, k', f, s)`, each step `i ∈ k`, `i' = succ i ∈ k'` satisfies
`s(i) = vadd h (vsmul h c b) (s(i'))` where `f(i) = (c, b)`. -/
@[irreducible]
def suffixStepBF : Lset.BoundedFormula Empty 6 :=
  allInBF 2 (allInBF 4 ((reindex isSuccBF (Fin.rev ∘ ![0, 1])).imp
    (atValueBF 1 6 (atValueBF 1 8 (atValueBF 3 9
      (∃' (∃' (reindex isPairBF (Fin.rev ∘ ![4, 1, 0]) ⊓
        ∃' (smulEqAt 8 2 1 0 ⊓ addEqAt 8 0 4 3)))))))))

theorem defByOn_suffixStepBF (hN : N.IsTransitive) :
    DefByOn N (StepGuard N) suffixStepBF fun v ↦
      ∀ i ∈ v 2, ∀ i' ∈ v 3, i' = insert i i →
        funApp (v 5) i =
          vadd (v 0) (vsmul (v 0) (fstZ (funApp (v 4) i)) (sndZ (funApp (v 4) i)))
            (funApp (v 5) i') := by
  rw [suffixStepBF]
  let G1 (u : Fin 7 → ZFSet.{0}) := StepGuard N (Matrix.vecTail u) ∧ u 0 ∈ u 3
  let G2 (u : Fin 8 → ZFSet.{0}) := G1 (Matrix.vecTail u) ∧ u 0 ∈ u 5
  let G3 (u : Fin 9 → ZFSet.{0}) :=
    G2 (Matrix.vecTail u) ∧ u 0 = funApp (u 7) (u 2)
  let G4 (u : Fin 10 → ZFSet.{0}) :=
    G3 (Matrix.vecTail u) ∧ u 0 = funApp (u 9) (u 2)
  let G5 (u : Fin 11 → ZFSet.{0}) :=
    G4 (Matrix.vecTail u) ∧ u 0 = funApp (u 10) (u 4)
  let G6 (u : Fin 13 → ZFSet.{0}) :=
    G5 (Matrix.vecTail (Matrix.vecTail u)) ∧ u 4 = ZFSet.pair (u 1) (u 0)
  have hsmul : DefByOn N (fun u : Fin 14 → ZFSet.{0} ↦ G6 (Matrix.vecTail u))
      (smulEqAt 8 2 1 0)
      (fun u ↦ u 0 = vsmul (u 8) (u 2) (u 1)) := by
    refine (defByOn_smulEqAt hN 8 2 1 0).mono fun u _ hu ↦ ?_
    obtain ⟨⟨⟨⟨⟨⟨hG, hi⟩, _⟩, hp⟩, _⟩, _⟩, hpair⟩ := hu
    obtain ⟨c, b, hcb, hc, hb⟩ := hG.2.2.2.2.2.1 _ hi
    have hpeq : ZFSet.pair (u 2) (u 1) = ZFSet.pair c b := hpair.symm.trans (hp.trans hcb)
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 hpeq
    exact ⟨hG.1, mem_CN.2 hc.1, hG.2.1 hb⟩
  have hadd : DefByOn N
      (fun u : Fin 14 → ZFSet.{0} ↦
        G6 (Matrix.vecTail u) ∧ u 0 = vsmul (u 8) (u 2) (u 1))
      (addEqAt 8 0 4 3)
      (fun u ↦ u 3 = vadd (u 8) (u 0) (u 4)) := by
    refine (defByOn_addEqAt hN 8 0 4 3).mono fun u _ hu ↦ ?_
    obtain ⟨⟨⟨⟨⟨⟨⟨hG, hi⟩, hi'⟩, hp⟩, hs'⟩, _⟩, hpair⟩, hm⟩ := hu
    obtain ⟨c, b, hcb, hc, hb⟩ := hG.2.2.2.2.2.1 _ hi
    have hpeq : ZFSet.pair (u 2) (u 1) = ZFSet.pair c b := hpair.symm.trans (hp.trans hcb)
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 hpeq
    have hs'eq : u 4 = funApp (u 13) (u 6) := hs'
    refine ⟨hG.1, ?_, ?_⟩
    · rw [hm]; exact hG.1.vsmul_mem (mem_CN.2 hc.1) (hG.2.1 hb)
    · rw [hs'eq]; exact hG.2.2.2.2.2.2 _ hi'
  have hexM := DefByOn.ex_of (C := G6) hsmul hadd
  have hpair := (DefBy.isPair (N := N) hN (4 : Fin 13) 1 0).defByOn
    (fun u ↦ G5 (Matrix.vecTail (Matrix.vecTail u)))
  have hexCB := ((hpair.and_of hexM).ex_tail
    (C := fun u ↦ G5 (Matrix.vecTail u))).ex_tail (C := G5)
  have hsi := defByOn_atValueBF hN 3 7 9
    (G := G4) (D := G5)
    (fun _ h ↦ ⟨h.1.1.1.1.2.2.2.2.1, h.1.1.1.1.2.2.1 h.1.1.1.2⟩)
    (fun _ h ↦ ⟨h, rfl⟩) hexCB
  have hs' := defByOn_atValueBF hN 1 6 8
    (G := G3) (D := G4)
    (fun _ h ↦ ⟨h.1.1.1.2.2.2.2.1, h.1.2⟩)
    (fun _ h ↦ ⟨h, rfl⟩) hsi
  have hp := defByOn_atValueBF hN 1 4 6
    (G := G2) (D := G3)
    (fun _ h ↦ ⟨h.1.1.2.2.2.1, h.1.2⟩)
    (fun _ h ↦ ⟨h, rfl⟩) hs'
  have hall := DefByOn.allIn (C := StepGuard N) hN 2
    (DefByOn.allIn (C := G1) hN 4
      (DefByOn.imp ((DefBy.isSucc hN 0 1).defByOn G2) hp))
  refine hall.of_iff fun v hv hG ↦ ?_
  refine forall₂_congr fun i hi ↦ forall₂_congr fun i' hi' ↦ imp_congr_right fun _ ↦ ?_
  obtain ⟨c, b, hcb, hc, hb⟩ := hG.2.2.2.2.2.1 i hi
  have hfp : funApp (v 4) i ∈ N :=
    (mem_of_pair_mem_N hN (hN.mem_trans (pair_funApp_mem hG.2.2.2.1 hi) (hv 4))).2
  obtain ⟨hcN, hbN⟩ := mem_of_pair_mem_N hN (hcb ▸ hfp)
  have hmX : vsmul (v 0) c b ∈ ipsX (v 0) :=
    hG.1.vsmul_mem (mem_CN.2 hc.1) (hG.2.1 hb)
  have hfst : fstZ (funApp (v 4) i) = c := by rw [hcb, fstZ_pair]
  have hsnd : sndZ (funApp (v 4) i) = b := by rw [hcb, sndZ_pair]
  rw [hfst, hsnd]
  constructor
  · rintro ⟨c', _, b', _, hpair', m, _, hm, hadd'⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 (hpair'.symm.trans hcb)
    rw [hm] at hadd'
    exact hadd'
  · intro heq
    exact ⟨c, hcN, b, hbN, hcb, vsmul (v 0) c b,
      hG.1.mem_N_of_mem_ipsX hN hmX, rfl, heq⟩

/-- In slots `(w, h, k', s, x, ε)`, the initial suffix sum `s(∅)` approximates `x` within `ε`. -/
@[irreducible]
def suffixHeadDistBF : Lset.BoundedFormula Empty 6 :=
  exInBF 2 (reindex isEmptyBF (Fin.rev ∘ ![0]) ⊓
    atValueBF 0 4 (atSlots M3.distLtBF ![2, 3, 6, 0, 7]))

theorem defByOn_suffixHeadDistBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsIPS N (v 1) ∧ IsFunOn (v 2) (v 3) ∧
        (∀ j ∈ v 2, funApp (v 3) j ∈ ipsX (v 1)) ∧ v 4 ∈ ipsX (v 1) ∧ (∅ : ZFSet.{0}) ∈ v 2)
      suffixHeadDistBF fun v ↦
        ∃ q : ℚ, v 5 = ratZ q ∧ distSq (v 1) (v 4) (funApp (v 3) ∅) < (q : ℝ) ^ 2 := by
  rw [suffixHeadDistBF]
  let G (v : Fin 6 → ZFSet.{0}) :=
    v 0 = ZFSet.omega ∧ IsIPS N (v 1) ∧ IsFunOn (v 2) (v 3) ∧
      (∀ j ∈ v 2, funApp (v 3) j ∈ ipsX (v 1)) ∧ v 4 ∈ ipsX (v 1) ∧ (∅ : ZFSet.{0}) ∈ v 2
  have hd := (M3.defByOn_distLtBF hN hω hI).subst (![2, 3, 6, 0, 7] : Fin 5 → Fin 8)
  have hval := defByOn_atValueBF hN 0 3 4
    (G := fun u ↦ G (Matrix.vecTail u) ∧ u 0 ∈ u 3)
    (D := fun u ↦ u 2 = ZFSet.omega ∧ IsIPS N (u 3) ∧ u 6 ∈ ipsX (u 3) ∧ u 0 ∈ ipsX (u 3))
    (fun _ h ↦ ⟨h.1.2.2.1, h.2⟩)
    (fun _ h ↦ ⟨h.1.1, h.1.2.1, h.1.2.2.2.2.1, h.1.2.2.2.1 _ h.2⟩) hd
  have hex := DefByOn.exIn (C := G) hN 2
    (((DefBy.isEmpty hN 0).defByOn _).and hval)
  refine hex.of_iff fun v _ hG ↦ ?_
  constructor
  · rintro ⟨z, _, rfl, hlt⟩
    exact hlt
  · intro hlt
    exact ⟨∅, hG.2.2.2.2.2, rfl, hlt⟩

/-! ### Finite-list approximation and bridge to `linCombN` -/

/-- In slots `(w, h, B, x, ε)`, there exists an internal finite `ℚ(i)`-linear combination of
elements of `B` within squared distance `ε²` of `x`. -/
@[irreducible]
def approxSpanBF : Lset.BoundedFormula Empty 5 :=
  exInBF 0 (∃' (reindex isSuccBF (Fin.rev ∘ ![0, 1]) ⊓
    ∃' (reindex funOnBF (Fin.rev ∘ ![0, 2]) ⊓
      ∃' (reindex funOnBF (Fin.rev ∘ ![0, 2]) ⊓
        (atSlots listEntriesBF ![4, 6, 3, 1] ⊓
          (atSlots suffixInSpaceBF ![5, 2, 0] ⊓
            (atSlots suffixBaseBF ![5, 3, 2, 0] ⊓
              (atSlots suffixStepBF ![5, 6, 3, 2, 1, 0] ⊓
                atSlots suffixHeadDistBF ![4, 5, 2, 0, 7, 8]))))))))

private theorem funApp_finGraph {n : ℕ} (a : Fin n → ZFSet.{0}) (i : Fin n) :
    funApp (finGraph n a) (natZ i) = a i :=
  funApp_eq_of_mem (isFunOn_finGraph a) (mem_natZ_iff'.2 ⟨i, i.2, rfl⟩)
    ((pair_mem_finGraph_iff a i (a i)).2 rfl)

private theorem suffix_eq_linCombN {h f s : ZFSet.{0}} {n : ℕ}
    (hbase : funApp s (natZ n) = vzero h)
    (hstep : ∀ i : ℕ, i < n →
      funApp s (natZ i) =
        vadd h (vsmul h (fstZ (funApp f (natZ i))) (sndZ (funApp f (natZ i))))
          (funApp s (natZ (i + 1)))) :
    let l : List (ZFSet.{0} × ZFSet.{0}) :=
      List.ofFn fun i : Fin n ↦ (fstZ (funApp f (natZ i)), sndZ (funApp f (natZ i)))
    ∀ d ≤ n, funApp s (natZ (n - d)) = linCombN h (l.drop (n - d)) := by
  intro l d
  induction d with
  | zero =>
    intro _
    simp only [Nat.sub_zero, hbase]
    rw [List.drop_eq_nil_of_le (by simp [l]), linCombN]
  | succ d ih =>
    intro hd
    have hlt : n - (d + 1) < n := by omega
    have hsucc : n - (d + 1) + 1 = n - d := by omega
    have hlen : n - (d + 1) < l.length := by simpa [l] using hlt
    rw [hstep (n - (d + 1)) hlt, hsucc, ih (by omega),
      List.drop_eq_getElem_cons hlen]
    simp [l, linCombN, hsucc]

private theorem approxSpan_iff_list (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) {h B x ε : ZFSet.{0}}
    (hh : IsIPS N h) (hB : B ⊆ ipsX h) :
    (∃ n : ℕ, ∃ k' ∈ N, k' = insert (natZ n) (natZ n) ∧
      ∃ f ∈ N, IsFunOn (natZ n) f ∧
      ∃ s ∈ N, IsFunOn k' s ∧
        ListEntries N B (natZ n) f ∧
        (∀ j ∈ k', funApp s j ∈ ipsX h) ∧
        funApp s (natZ n) = vzero h ∧
        (∀ i ∈ natZ n, ∀ i' ∈ k', i' = insert i i →
          funApp s i =
            vadd h (vsmul h (fstZ (funApp f i)) (sndZ (funApp f i))) (funApp s i')) ∧
        ∃ q : ℚ, ε = ratZ q ∧ distSq h x (funApp s ∅) < (q : ℝ) ^ 2) ↔
    ∃ q : ℚ, ε = ratZ q ∧
      ∃ l : List (ZFSet.{0} × ZFSet.{0}),
        (∀ p ∈ l, p.1 ∈ CN N ∧
          (∃ a b : ℚ, decC p.1 = (a : ℂ) + (b : ℂ) * Complex.I) ∧ p.2 ∈ B) ∧
        distSq h x (linCombN h l) < (q : ℝ) ^ 2 := by
  have h0 : (∅ : ZFSet.{0}) ∈ N := empty_mem_of_omega_mem hN hω
  constructor
  · rintro ⟨n, _, _, rfl, f, _, _, s, _, _, hent, _, hbase, hstep, q, hq, hdist⟩
    let l : List (ZFSet.{0} × ZFSet.{0}) :=
      List.ofFn fun i : Fin n ↦ (fstZ (funApp f (natZ i)), sndZ (funApp f (natZ i)))
    refine ⟨q, hq, l, ?_, ?_⟩
    · intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
      obtain ⟨c, b, hcb, ⟨hcpx, hgr⟩, hb⟩ := hent (natZ i) (mem_natZ_iff'.2 ⟨i, i.2, rfl⟩)
      simp only [hcb, fstZ_pair, sndZ_pair]
      exact ⟨mem_CN.2 hcpx, hgr, hb⟩
    · have hstep' : ∀ i : ℕ, i < n →
          funApp s (natZ i) =
            vadd h (vsmul h (fstZ (funApp f (natZ i))) (sndZ (funApp f (natZ i))))
              (funApp s (natZ (i + 1))) := fun i hi ↦
        hstep (natZ i) (mem_natZ_iff'.2 ⟨i, hi, rfl⟩) (natZ (i + 1))
          (by rw [← natZ_succ]; exact mem_natZ_iff'.2 ⟨i + 1, Nat.succ_lt_succ hi, rfl⟩)
          (natZ_succ i)
      have h0eq := suffix_eq_linCombN hbase hstep' n (le_refl n)
      simp only [Nat.sub_self, List.drop_zero, natZ] at h0eq
      rwa [← h0eq]
  · rintro ⟨q, hq, l, hl, hdist⟩
    let n := l.length
    let af : Fin n → ZFSet.{0} := fun i ↦ ZFSet.pair l[i].1 l[i].2
    let as : Fin (n + 1) → ZFSet.{0} := fun j ↦ linCombN h (l.drop j)
    have hafN : ∀ i : Fin n, af i ∈ N := fun i ↦ by
      have hp := hl l[i] (List.getElem_mem i.2)
      exact hI.pair_mem h0 (mem_CN.1 hp.1).1 (hh.mem_N_of_mem_ipsX hN (hB hp.2.2))
    have hasX : ∀ j : Fin (n + 1), as j ∈ ipsX h := fun j ↦
      linCombN_mem hh (l.drop j) fun p hp ↦
        have hpm := hl p (List.mem_of_mem_drop hp)
        ⟨hpm.1, hB hpm.2.2⟩
    have hasN : ∀ j : Fin (n + 1), as j ∈ N := fun j ↦
      hh.mem_N_of_mem_ipsX hN (hasX j)
    obtain ⟨hfN, hfFun⟩ := finGraph_mem hI h0 af hafN
    obtain ⟨hsN, hsFun⟩ := finGraph_mem hI h0 as hasN
    refine ⟨n, natZ (n + 1), natZ_mem_of_insertClosed hI h0 (n + 1), natZ_succ n,
      finGraph n af, hfN, hfFun, finGraph (n + 1) as, hsN, hsFun,
      ?_, ?_, ?_, ?_, q, hq, ?_⟩
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := mem_natZ_iff'.1 hi
      have hp := hl l[j] (List.getElem_mem hj)
      refine ⟨l[j].1, l[j].2, funApp_finGraph af ⟨j, hj⟩, ⟨mem_CN.1 hp.1, hp.2.1⟩, hp.2.2⟩
    · intro j hj
      obtain ⟨m, hm, rfl⟩ := mem_natZ_iff'.1 hj
      rw [funApp_finGraph as ⟨m, hm⟩]
      exact hasX ⟨m, hm⟩
    · rw [funApp_finGraph as ⟨n, Nat.lt_succ_self n⟩]
      simp [as, n, linCombN]
    · intro i hi i' _ hi'
      obtain ⟨j, hj, rfl⟩ := mem_natZ_iff'.1 hi
      rw [hi', ← natZ_succ]
      rw [funApp_finGraph af ⟨j, hj⟩, fstZ_pair, sndZ_pair,
        funApp_finGraph as ⟨j, Nat.lt_succ_of_lt hj⟩,
        funApp_finGraph as ⟨j + 1, Nat.succ_lt_succ hj⟩]
      simp only [as]
      rw [List.drop_eq_getElem_cons hj, linCombN]
      rfl
    · change distSq h x (funApp (finGraph (n + 1) as) (natZ 0)) < (q : ℝ) ^ 2
      rw [funApp_finGraph as ⟨0, Nat.zero_lt_succ n⟩]
      simpa [as] using hdist

private abbrev ApproxGuard (N : ZFSet.{0}) (v : Fin 5 → ZFSet.{0}) : Prop :=
  v 0 = ZFSet.omega ∧ IsIPS N (v 1) ∧ v 2 ⊆ ipsX (v 1) ∧ v 3 ∈ ipsX (v 1)

theorem defByOn_approxSpanBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsIPS N (v 1) ∧ v 2 ⊆ ipsX (v 1) ∧
        v 3 ∈ ipsX (v 1))
      approxSpanBF fun v ↦
        ∃ q : ℚ, v 4 = ratZ q ∧
          ∃ l : List (ZFSet.{0} × ZFSet.{0}),
            (∀ p ∈ l, p.1 ∈ CN N ∧
              (∃ a b : ℚ, decC p.1 = (a : ℂ) + (b : ℂ) * Complex.I) ∧ p.2 ∈ v 2) ∧
            distSq (v 1) (v 3) (linCombN (v 1) l) < (q : ℝ) ^ 2 := by
  rw [approxSpanBF]
  have h1 := (defByOn_listEntriesBF hN hω hI).subst (![4, 6, 3, 1] : Fin 4 → Fin 9)
  have h2 := (defByOn_suffixInSpaceBF hN).subst (![5, 2, 0] : Fin 3 → Fin 9)
  have h3 := (defByOn_suffixBaseBF hN).subst (![5, 3, 2, 0] : Fin 4 → Fin 9)
  have h4 := (defByOn_suffixStepBF hN).subst (![5, 6, 3, 2, 1, 0] : Fin 6 → Fin 9)
  have h5 := (defByOn_suffixHeadDistBF hN hω hI).subst (![4, 5, 2, 0, 7, 8] : Fin 6 → Fin 9)
  let G1 (u : Fin 6 → ZFSet.{0}) := ApproxGuard N (Matrix.vecTail u) ∧ u 0 ∈ u 1
  let G2 (u : Fin 7 → ZFSet.{0}) := G1 (Matrix.vecTail u) ∧ u 0 = insert (u 1) (u 1)
  let G3 (u : Fin 8 → ZFSet.{0}) := G2 (Matrix.vecTail u) ∧ IsFunOn (u 2) (u 0)
  let G4 (u : Fin 9 → ZFSet.{0}) := G3 (Matrix.vecTail u) ∧ IsFunOn (u 2) (u 0)
  have hmemKK' : ∀ u, G4 u → u 3 ∈ u 2 := fun u h ↦ by
    have hk' : u 2 = insert (u 3) (u 3) := h.1.1.2
    rw [hk']; exact ZFSet.mem_insert_iff.2 (Or.inl rfl)
  have hsubKK' : ∀ u, G4 u → u 3 ⊆ u 2 := fun u h z hz ↦ by
    have hk' : u 2 = insert (u 3) (u 3) := h.1.1.2
    rw [hk']; exact ZFSet.mem_insert_iff.2 (Or.inr hz)
  have h0inK' : ∀ u, G4 u → (∅ : ZFSet.{0}) ∈ u 2 := fun u h ↦ by
    have hk : u 3 ∈ u 4 := h.1.1.1.2
    have hw : u 4 = ZFSet.omega := h.1.1.1.1.1
    have hk' : u 2 = insert (u 3) (u 3) := h.1.1.2
    rw [hw] at hk
    obtain ⟨n, hn⟩ := mem_omega_iff.1 hk
    rw [hk', hn, ← natZ_succ]
    exact mem_natZ_iff'.2 ⟨0, Nat.zero_lt_succ n, rfl⟩
  have hbody := (h1.mono (C' := G4) fun _ _ h ↦ ⟨h.1.1.1.1.1, h.1.2⟩).and_of
    ((h2.mono fun _ _ h ↦ ⟨h.1.1.1.1.1.2.1, h.1.2⟩).and_of
      ((h3.mono fun _ _ h ↦ ⟨h.1.1.1.1.1.1.2.1, h.1.1.2, hmemKK' _ h.1.1⟩).and
        ((h4.mono fun _ _ h ↦ ⟨h.1.1.1.1.1.1.2.1, h.1.1.1.1.1.1.2.2.1,
            hsubKK' _ h.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩).and
          (h5.mono fun _ _ h ↦ ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2.1, h.1.1.2,
            h.2, h.1.1.1.1.1.1.2.2.2, h0inK' _ h.1.1⟩))))
  have hexS := DefByOn.ex_of ((DefBy.funOn hN (0 : Fin 9) 2).defByOn _) hbody
  have hexF := DefByOn.ex_of ((DefBy.funOn hN (0 : Fin 8) 2).defByOn _) hexS
  have hexK' := DefByOn.ex_of ((DefBy.isSucc hN (0 : Fin 7) 1).defByOn _) hexF
  have hexK := DefByOn.exNat (C := ApproxGuard N) hN 0 (fun _ h ↦ h.1) hexK'
  refine hexK.of_iff fun v _ hG ↦ ?_
  have hbr := approxSpan_iff_list hN hω hI (x := v 3) (ε := v 4) hG.2.1 hG.2.2.1
  refine Iff.trans ?_ hbr
  constructor
  · rintro ⟨n, k', hk'N, hk', f, hfN, hff, s, hsN, hsf, hent, hsX, hbase, hstep, hdist⟩
    exact ⟨n, k', hk'N, hk', f, hfN, hff, s, hsN, hsf, hent, hsX, hbase, hstep, hdist⟩
  · rintro ⟨n, k', hk'N, hk', f, hfN, hff, s, hsN, hsf, hent, hsX, hbase, hstep, hdist⟩
    exact ⟨n, k', hk'N, hk', f, hfN, hff, s, hsN, hsf, hent, hsX, hbase, hstep, hdist⟩

end OnbCohen.Hilbert
