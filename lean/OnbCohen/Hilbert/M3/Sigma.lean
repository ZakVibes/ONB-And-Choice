import OnbCohen.Hilbert.M3.IpsClosed

/-!
# The M3 σ-completeness clause

Sequence indices range over the model's `ω`, and the graph `C` ranges over the model.
The function condition lets each occurrence of `(n, D) ∈ C` select exactly one value.
-/

open FirstOrder Language ZFSet OnbCohen.Forcing OnbCohen.Cohen

namespace OnbCohen.Hilbert

variable {N : ZFSet.{0}} {k : ℕ}

namespace DefByOn

variable {C : (Fin k → ZFSet.{0}) → Prop}
  {φ : Lset.BoundedFormula Empty (k + 1)} {R : (Fin (k + 1) → ZFSet.{0}) → Prop}

/-- Natural indices of a universal quantifier over the set at slot `w`. -/
theorem allNat (hN : N.IsTransitive) (w : Fin k) (hw : ∀ v, C v → v w = ZFSet.omega)
    (hφ : DefByOn N (fun u ↦ C (Matrix.vecTail u) ∧ u 0 ∈ u w.succ) φ R) :
    DefByOn N C (allInBF w φ) fun v ↦ ∀ n : ℕ, R (Matrix.vecCons (natZ n) v) := by
  refine (DefByOn.allIn hN w hφ).of_iff ?_
  intro v _ hv
  rw [hw v hv]
  refine ⟨fun h n ↦ h _ (natZ_mem_omega n), ?_⟩
  intro h x hx
  obtain ⟨n, rfl⟩ := mem_omega_iff.1 hx
  exact h n

/-- Natural indices of an existential quantifier over the set at slot `w`. -/
theorem exNat (hN : N.IsTransitive) (w : Fin k) (hw : ∀ v, C v → v w = ZFSet.omega)
    (hφ : DefByOn N (fun u ↦ C (Matrix.vecTail u) ∧ u 0 ∈ u w.succ) φ R) :
    DefByOn N C (exInBF w φ) fun v ↦ ∃ n : ℕ, R (Matrix.vecCons (natZ n) v) := by
  refine (DefByOn.exIn hN w hφ).of_iff ?_
  intro v _ hv
  rw [hw v hv]
  refine ⟨?_, fun ⟨n, hn⟩ ↦ ⟨_, natZ_mem_omega n, hn⟩⟩
  rintro ⟨x, hx, h⟩
  obtain ⟨n, rfl⟩ := mem_omega_iff.1 hx
  exact ⟨n, h⟩

end DefByOn

/-- Subset of another set in the context. -/
abbrev subsetAt (D E : Fin k) : Lset.BoundedFormula Empty k :=
  allInBF D (memAt 0 E.succ)

theorem defByOn_subsetAt (hN : N.IsTransitive) (D E : Fin k)
    (G : (Fin k → ZFSet.{0}) → Prop) :
    DefByOn N G (subsetAt D E) fun v ↦ v D ⊆ v E :=
  DefByOn.allIn hN D ((DefBy.mem 0 E.succ).defByOn _)

/-- Subset of the carrier of a coded space. -/
abbrev spaceSubsetAt (h D : Fin k) : Lset.BoundedFormula Empty k :=
  allInBF D (spaceMemAt h.succ 0)

theorem defByOn_spaceSubsetAt (hN : N.IsTransitive) (h D : Fin k) :
    DefByOn N (fun v ↦ IsIPS N (v h)) (spaceSubsetAt h D) fun v ↦ v D ⊆ ipsX (v h) :=
  DefByOn.allIn hN D ((defByOn_spaceMemAt hN h.succ 0).mono fun _ _ hv ↦ hv.1)

/-- Nonemptiness of the set at slot `D`. -/
abbrev nonemptyAt (D : Fin k) : Lset.BoundedFormula Empty k := exInBF D ⊤

theorem defByOn_nonemptyAt (hN : N.IsTransitive) (D : Fin k)
    (G : (Fin k → ZFSet.{0}) → Prop) :
    DefByOn N G (nonemptyAt D) fun v ↦ ∃ x, x ∈ v D :=
  (DefByOn.exIn (C := G) hN D DefByOn.top).of_iff fun _ _ _ ↦
    ⟨fun ⟨x, hx, _⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx, trivial⟩⟩

/-- Bind `D` by applying the body to every `D` with `(n,D) ∈ C`. -/
@[irreducible]
def atValueBF (n C : Fin k) (φ : Lset.BoundedFormula Empty (k + 1)) :
    Lset.BoundedFormula Empty k :=
  ∀' ((reindex pairInBF (Fin.rev ∘ ![n.succ, 0, C.succ])).imp φ)

/-- The value of a total function at a domain member is its sole graph witness. -/
theorem defByOn_atValueBF (hN : N.IsTransitive) (n w C : Fin k)
    {G : (Fin k → ZFSet.{0}) → Prop} {D R : (Fin (k + 1) → ZFSet.{0}) → Prop}
    {φ : Lset.BoundedFormula Empty (k + 1)}
    (hf : ∀ v, G v → IsFunOn (v w) (v C) ∧ v n ∈ v w)
    (hD : ∀ v, G v → D (Matrix.vecCons (funApp (v C) (v n)) v))
    (hφ : DefByOn N D φ R) :
    DefByOn N G (atValueBF n C φ) fun v ↦ R (Matrix.vecCons (funApp (v C) (v n)) v) := by
  rw [atValueBF]
  have hh := hφ.mono (C' := fun u ↦ G (Matrix.vecTail u) ∧
      ZFSet.pair (u n.succ) (u 0) ∈ u C.succ) (by
    intro u _ hu
    obtain ⟨hfun, hn⟩ := hf (Matrix.vecTail u) hu.1
    have he := funApp_eq_of_mem hfun hn hu.2
    have hd := hD (Matrix.vecTail u) hu.1
    rw [he] at hd
    change D (Matrix.vecCons (Matrix.vecHead u) (Matrix.vecTail u)) at hd
    simpa only [Matrix.cons_head_tail] using hd)
  refine (DefByOn.all_of ((DefBy.pairIn hN n.succ 0 C.succ).defByOn _) hh).of_iff ?_
  intro v hv hg
  obtain ⟨hfun, hn⟩ := hf v hg
  have hp := pair_funApp_mem hfun hn
  refine ⟨fun h ↦ h _ (mem_of_pair_mem_N hN (hN.mem_trans hp (hv C))).2 hp, ?_⟩
  intro h a _ ha
  have he : funApp (v C) (v n) = a := funApp_eq_of_mem hfun hn ha
  rwa [← he]

/-- Special case of `defByOn_atValueBF` that keeps the outer guard on the tail. -/
theorem defByOn_atValue_tail (hN : N.IsTransitive) (n w C : Fin k)
    {G : (Fin k → ZFSet.{0}) → Prop} {R : (Fin (k + 1) → ZFSet.{0}) → Prop}
    {φ : Lset.BoundedFormula Empty (k + 1)}
    (hf : ∀ v, G v → IsFunOn (v w) (v C) ∧ v n ∈ v w)
    (hφ : DefByOn N (fun u ↦ G (Matrix.vecTail u)) φ R) :
    DefByOn N G (atValueBF n C φ) fun v ↦ R (Matrix.vecCons (funApp (v C) (v n)) v) :=
  defByOn_atValueBF hN n w C hf (fun _ h ↦ h) hφ

/-- Special case of `defByOn_atValueBF` that also records a subset bound on the value. -/
theorem defByOn_atValue_subset (hN : N.IsTransitive) (n w C : Fin k)
    {G : (Fin k → ZFSet.{0}) → Prop} (S : (Fin k → ZFSet.{0}) → ZFSet.{0})
    {R : (Fin (k + 1) → ZFSet.{0}) → Prop} {φ : Lset.BoundedFormula Empty (k + 1)}
    (hf : ∀ v, G v → IsFunOn (v w) (v C) ∧ v n ∈ v w)
    (hsub : ∀ v, G v → funApp (v C) (v n) ⊆ S v)
    (hφ : DefByOn N (fun u ↦ G (Matrix.vecTail u) ∧ u 0 ⊆ S (Matrix.vecTail u)) φ R) :
    DefByOn N G (atValueBF n C φ) fun v ↦ R (Matrix.vecCons (funApp (v C) (v n)) v) :=
  defByOn_atValueBF hN n w C hf (fun v hv ↦ ⟨hv, hsub v hv⟩) hφ

/-- All values of the sequence are nonempty closed subsets of the carrier. -/
def SequenceSets (h C : ZFSet.{0}) : Prop :=
  ∀ n : ℕ, let D := funApp C (natZ n)
    D ⊆ ipsX h ∧ (∃ x, x ∈ D) ∧ ClosedInIPS h D

private abbrev SequenceGuard (N : ZFSet.{0}) (v : Fin 3 → ZFSet.{0}) : Prop :=
  v 0 = ZFSet.omega ∧ IsIPS N (v 1) ∧ IsFunOn (v 0) (v 2)

/-- The values of `C` are nonempty closed subsets, in slots `(w, h, C)`. -/
@[irreducible]
def sequenceSetsBF : Lset.BoundedFormula Empty 3 :=
  allInBF 0 (atValueBF 0 3
    (spaceSubsetAt 3 0 ⊓ (nonemptyAt 0 ⊓ atSlots closedBF ![2, 3, 0])))

theorem defByOn_sequenceSetsBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsIPS N (v 1) ∧ IsFunOn (v 0) (v 2))
      sequenceSetsBF fun v ↦ SequenceSets (v 1) (v 2) := by
  rw [sequenceSetsBF]
  have hclosed := (defByOn_closedBF hN hω hI).subst (![2, 3, 0] : Fin 3 → Fin 5)
  exact DefByOn.allNat (C := SequenceGuard N) hN 0 (fun _ h ↦ h.1)
    (defByOn_atValue_tail hN 0 1 3 (fun _ h ↦ ⟨h.1.2.2, h.2⟩)
      (((defByOn_spaceSubsetAt hN 3 0).mono (fun _ _ h ↦ h.1.2.1)).and_of
        ((defByOn_nonemptyAt hN 0 _).and
          (hclosed.mono fun _ _ h ↦ ⟨h.1.1.1, h.1.1.2.1, h.2⟩))))

/-- Consecutive values of the sequence decrease under inclusion, in slots `(w, h, C)`. -/
@[irreducible]
def sequenceDecreasingBF : Lset.BoundedFormula Empty 3 :=
  allInBF 0 (allInBF 1 ((reindex isSuccBF (Fin.rev ∘ ![0, 1])).imp
    (atValueBF 0 4 (atValueBF 2 5 (subsetAt 1 0)))))

theorem defByOn_sequenceDecreasingBF (hN : N.IsTransitive) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsIPS N (v 1) ∧ IsFunOn (v 0) (v 2))
      sequenceDecreasingBF fun v ↦
        ∀ n : ℕ, funApp (v 2) (natZ (n + 1)) ⊆ funApp (v 2) (natZ n) := by
  rw [sequenceDecreasingBF]
  have h := DefByOn.allNat (C := SequenceGuard N) hN 0 (fun _ h ↦ h.1)
    (DefByOn.allNat hN 1 (fun _ h ↦ h.1.1)
      (DefByOn.imp ((DefBy.isSucc hN 0 1).defByOn _)
        (defByOn_atValue_tail hN 0 2 4 (fun _ h ↦ ⟨h.1.1.2.2, h.2⟩)
          (defByOn_atValue_tail hN 2 3 5 (fun _ h ↦ ⟨h.1.1.2.2, h.1.2⟩)
            (defByOn_subsetAt hN 1 0 _)))))
  refine h.of_iff ?_
  intro v _ _
  change (∀ n m : ℕ, natZ m = insert (natZ n) (natZ n) →
    funApp (v 2) (natZ m) ⊆ funApp (v 2) (natZ n)) ↔ _
  simp only [← natZ_succ, natZ_injective.eq_iff]
  exact ⟨fun h n ↦ h n _ rfl, fun h n m hm ↦ hm.symm ▸ h n⟩

/-- Some value of the sequence has squared diameter bounded by every given positive radius
squared, in slots `(w, h, C)`. -/
@[irreducible]
def sequenceShrinkingBF : Lset.BoundedFormula Empty 3 :=
  allPositiveRatBF 0 (exInBF 1 (atValueBF 0 4
    (allInBF 0 (allInBF 1 (atSlots M3.distLtBF ![5, 6, 1, 0, 4])))))

private theorem sequenceSets_subset {h C w n : ZFSet.{0}} (hs : SequenceSets h C)
    (hw : w = ZFSet.omega) (hn : n ∈ w) : funApp C n ⊆ ipsX h := by
  rw [hw] at hn
  obtain ⟨i, rfl⟩ := mem_omega_iff.1 hn
  exact (hs i).1

theorem defByOn_sequenceShrinkingBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) :
    DefByOn N (fun v ↦ (v 0 = ZFSet.omega ∧ IsIPS N (v 1) ∧ IsFunOn (v 0) (v 2)) ∧
      SequenceSets (v 1) (v 2)) sequenceShrinkingBF fun v ↦
        ∀ ε : ℚ, 0 < ε → ∃ n : ℕ,
          ∀ x ∈ funApp (v 2) (natZ n), ∀ y ∈ funApp (v 2) (natZ n),
            distSq (v 1) x y < (ε : ℝ)^2 := by
  rw [sequenceShrinkingBF]
  let G (v : Fin 3 → ZFSet.{0}) := SequenceGuard N v ∧ SequenceSets (v 1) (v 2)
  have hd := (M3.defByOn_distLtBF hN hω hI).subst (![5, 6, 1, 0, 4] : Fin 5 → Fin 8)
  have hh := defByOn_allPositiveRatBF hN hω hI 0 (C := G) (fun _ h ↦ h.1.1)
    (DefByOn.exNat hN 1 (fun _ h ↦ h.1.1.1)
      (defByOn_atValue_subset hN 0 2 4 (fun v ↦ ipsX (v 3))
        (fun _ h ↦ ⟨h.1.1.1.2.2, h.2⟩)
        (fun _ h ↦ sequenceSets_subset h.1.1.2 h.1.1.1.1 h.2)
        (DefByOn.allIn hN 0
          (DefByOn.allIn hN 1 (hd.mono fun _ _ h ↦
            ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2.1, h.1.1.2 h.1.2, h.1.1.2 h.2⟩)))))
  refine hh.of_iff ?_
  intro v _ _
  change (∀ ε : ℚ, 0 < ε → ∃ n : ℕ,
    ∀ x ∈ funApp (v 2) (natZ n), ∀ y ∈ funApp (v 2) (natZ n),
      ∃ q : ℚ, ratZ ε = ratZ q ∧ distSq (v 1) x y < (q : ℝ)^2) ↔ _
  simp only [distLt_ratZ_iff]

/-- A point of the carrier lies in every value of the sequence, in slots `(w, h, C)`. -/
@[irreducible]
def sequenceCommonBF : Lset.BoundedFormula Empty 3 :=
  exSpaceBF 1 (allInBF 1 (atValueBF 0 4 (memAt 2 0)))

theorem defByOn_sequenceCommonBF (hN : N.IsTransitive) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsIPS N (v 1) ∧ IsFunOn (v 0) (v 2))
      sequenceCommonBF fun v ↦
        ∃ z ∈ ipsX (v 1), ∀ n : ℕ, z ∈ funApp (v 2) (natZ n) := by
  rw [sequenceCommonBF]
  exact DefByOn.exSpace (C := SequenceGuard N) hN 1 (fun _ h ↦ h.2.1)
    (DefByOn.allNat hN 1 (fun _ h ↦ h.1.1)
      (defByOn_atValue_tail hN 0 2 4 (fun _ h ↦ ⟨h.1.1.2.2, h.2⟩)
        ((DefBy.mem 2 0).defByOn _)))

/-- The decreasing closed-set formulation of σ-completeness, in slots `(w, h)`. -/
@[irreducible]
def sigmaCompleteBF : Lset.BoundedFormula Empty 2 :=
  ∀' ((reindex funOnBF (Fin.rev ∘ ![0, 1]) ⊓
    (atSlots sequenceSetsBF ![1, 2, 0] ⊓
      (atSlots sequenceDecreasingBF ![1, 2, 0] ⊓ atSlots sequenceShrinkingBF ![1, 2, 0]))).imp
    (atSlots sequenceCommonBF ![1, 2, 0]))

/-- The internal quantification over sequences is exactly over the `C ∈ N` of the shallow
completeness predicate. -/
theorem defByOn_sigmaCompleteBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsIPS N (v 1))
      sigmaCompleteBF fun v ↦ IsSigmaHilbN N (v 1) := by
  rw [sigmaCompleteBF]
  let G (v : Fin 2 → ZFSet.{0}) := v 0 = ZFSet.omega ∧ IsIPS N (v 1)
  have hfun := (DefBy.funOn hN (0 : Fin 3) 1).defByOn (G ∘ Matrix.vecTail)
  have hsets := (defByOn_sequenceSetsBF hN hω hI).subst (![1, 2, 0] : Fin 3 → Fin 3)
  have hdec := (defByOn_sequenceDecreasingBF hN).subst (![1, 2, 0] : Fin 3 → Fin 3)
  have hsmall := (defByOn_sequenceShrinkingBF hN hω hI).subst (![1, 2, 0] : Fin 3 → Fin 3)
  have hcommon := (defByOn_sequenceCommonBF hN).subst (![1, 2, 0] : Fin 3 → Fin 3)
  have ha := hfun.and_of
    ((hsets.mono (fun _ _ h ↦ ⟨h.1.1, h.1.2, h.2⟩)).and_of
      ((hdec.mono (fun _ _ h ↦ ⟨h.1.1.1, h.1.1.2, h.1.2⟩)).and
        (hsmall.mono fun _ _ h ↦ ⟨⟨h.1.1.1, h.1.1.2, h.1.2⟩, h.2⟩)))
  have hh := (ha.imp_of (hcommon.mono fun _ _ h ↦ ⟨h.1.1, h.1.2, h.2.1⟩)).all_tail
    (C := G)
  refine hh.of_iff ?_
  rintro v _ ⟨hw, hIPS⟩
  change (∀ C ∈ N, IsFunOn (v 0) C ∧ (SequenceSets (v 1) C ∧
    ((∀ n : ℕ, funApp C (natZ (n + 1)) ⊆ funApp C (natZ n)) ∧
    (∀ ε : ℚ, 0 < ε → ∃ n : ℕ, ∀ x ∈ funApp C (natZ n), ∀ y ∈ funApp C (natZ n),
      distSq (v 1) x y < (ε : ℝ)^2))) →
    ∃ z ∈ ipsX (v 1), ∀ n : ℕ, z ∈ funApp C (natZ n)) ↔ _
  rw [hw]
  constructor
  · intro hc
    refine ⟨hIPS, ?_⟩
    intro C hC hf hs hn hclosed hd hsmall
    exact hc C hC ⟨hf, fun n ↦ ⟨hs n, hn n, hclosed n⟩, hd, hsmall⟩
  · intro hh C hC h
    obtain ⟨hf, hs, hd, hsmall⟩ := h
    exact hh.complete C hC hf (fun n ↦ (hs n).1) (fun n ↦ (hs n).2.1)
      (fun n ↦ (hs n).2.2) hd hsmall

/-- The whole σ-complete inner product space hypothesis, in slots `(w, h)`. -/
@[irreducible]
def ipsSigmaBF : Lset.BoundedFormula Empty 2 := isIPSBF ⊓ sigmaCompleteBF

theorem defByOn_ipsSigmaBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) (hG : HasGaussRat N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega) ipsSigmaBF fun v ↦ IsSigmaHilbN N (v 1) := by
  rw [ipsSigmaBF]
  exact ((defByOn_isIPSBF hN hω hI hG).and_of (defByOn_sigmaCompleteBF hN hω hI)).of_iff
    fun _ _ _ ↦ ⟨And.right, fun h ↦ ⟨h.isIPS, h⟩⟩

end OnbCohen.Hilbert
