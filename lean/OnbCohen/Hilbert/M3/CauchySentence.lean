import OnbCohen.Hilbert.M3.M3ZF

/-!
# The sentence `ONB_C`: Cauchy-complete spaces (Push H5a)

Pietsch's question is about Hilbert spaces in the usual sense: every Cauchy sequence converges.
This file adds that notion relativised to a transitive set `N` (`IsCauchyHilbN`), its explicit
`Lset`-formula (`cauchyCompleteBF`, `ipsCauchyBF`), the closed sentence `ONB_C` and its
realization theorems, by the same pattern as `Sigma.lean` and `Sentence.lean`.

## Main definitions
* `IsCauchyHilbN N h`: `h` is a Cauchy-complete complex inner product space in `N`.
* `cauchyCompleteBF`, `ipsCauchyBF`: the formulas, in slots `(w, h)`.
* `ONB_C`: the closed `Lset`-sentence.

## Main results
* `defByOn_cauchyCompleteBF`, `defByOn_ipsCauchyBF`.
* `realize_ONB_C`, `realize_ONB_C_of_ZF`: `N ⊨ ONB_C ↔ ∀ h ∈ N, IsCauchyHilbN N h →
  ∃ B ∈ N, IsONBN N h B`.
-/

open FirstOrder Language ZFSet OnbCohen.Forcing OnbCohen.Cohen

namespace OnbCohen.Hilbert

variable {N : ZFSet.{0}} {k : ℕ}

/-- **`h` is a Cauchy-complete complex inner product space in `N`** (a Hilbert space in the usual
sense, relativised to `N`): `IsIPS N h`, and every sequence `f ∈ N` of points of `X` that is Cauchy
converges to a point of `X`. Distances are decoded squared norms against rational `ε`. -/
structure IsCauchyHilbN (N h : ZFSet.{0}) : Prop where
  isIPS : IsIPS N h
  complete : ∀ f ∈ N, IsFunOn ZFSet.omega f →
    (∀ n : ℕ, funApp f (natZ n) ∈ ipsX h) →
    (∀ ε : ℚ, 0 < ε → ∃ n : ℕ, ∀ m k : ℕ, n ≤ m → n ≤ k →
      distSq h (funApp f (natZ m)) (funApp f (natZ k)) < (ε : ℝ) ^ 2) →
    ∃ z ∈ ipsX h, ∀ ε : ℚ, 0 < ε → ∃ n : ℕ, ∀ m : ℕ, n ≤ m →
      distSq h (funApp f (natZ m)) z < (ε : ℝ) ^ 2

/-- The order of von Neumann naturals: `n ∈ m ∨ n = m`. -/
theorem natZ_mem_or_eq_iff {n m : ℕ} : (natZ n ∈ natZ m ∨ natZ n = natZ m) ↔ n ≤ m := by
  constructor
  · rintro (h | h)
    · obtain ⟨j, hj, he⟩ := mem_natZ_iff'.1 h
      rw [natZ_injective he]
      exact hj.le
    · exact (natZ_injective h).le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl (natZ_mem_natZ h)
    · exact Or.inr (h ▸ rfl)

/-- `v a ∈ v b ∨ v a = v b` (the order `≤` on von Neumann naturals). -/
abbrev leAt (a b : Fin k) : Lset.BoundedFormula Empty k := memAt a b ⊔ eqAt a b

theorem defByOn_leAt (a b : Fin k) (G : (Fin k → ZFSet.{0}) → Prop) :
    DefByOn N G (leAt a b) fun v ↦ v a ∈ v b ∨ v a = v b :=
  ((DefBy.mem a b).or (DefBy.eq a b)).defByOn _

/-- Special case of `defByOn_atValueBF` that also records membership of the value. -/
theorem defByOn_atValue_mem (hN : N.IsTransitive) (n w C : Fin k)
    {G : (Fin k → ZFSet.{0}) → Prop} (S : (Fin k → ZFSet.{0}) → ZFSet.{0})
    {R : (Fin (k + 1) → ZFSet.{0}) → Prop} {φ : Lset.BoundedFormula Empty (k + 1)}
    (hf : ∀ v, G v → IsFunOn (v w) (v C) ∧ v n ∈ v w)
    (hmem : ∀ v, G v → funApp (v C) (v n) ∈ S v)
    (hφ : DefByOn N (fun u ↦ G (Matrix.vecTail u) ∧ u 0 ∈ S (Matrix.vecTail u)) φ R) :
    DefByOn N G (atValueBF n C φ) fun v ↦ R (Matrix.vecCons (funApp (v C) (v n)) v) :=
  defByOn_atValueBF hN n w C hf (fun v hv ↦ ⟨hv, hmem v hv⟩) hφ

private abbrev SeqGuard (N : ZFSet.{0}) (v : Fin 3 → ZFSet.{0}) : Prop :=
  v 0 = ZFSet.omega ∧ IsIPS N (v 1) ∧ IsFunOn (v 0) (v 2)

private abbrev SeqInSpace (v : Fin 3 → ZFSet.{0}) : Prop :=
  ∀ n : ℕ, funApp (v 2) (natZ n) ∈ ipsX (v 1)

private theorem seqInSpace_mem {h f w n : ZFSet.{0}}
    (hs : ∀ i : ℕ, funApp f (natZ i) ∈ ipsX h)
    (hw : w = ZFSet.omega) (hn : n ∈ w) : funApp f n ∈ ipsX h := by
  rw [hw] at hn
  obtain ⟨i, rfl⟩ := mem_omega_iff.1 hn
  exact hs i

/-- All values of the sequence `f` are points of the carrier, in slots `(w, h, f)`. -/
@[irreducible]
def seqInSpaceBF : Lset.BoundedFormula Empty 3 :=
  allInBF 0 (atValueBF 0 3 (spaceMemAt 3 0))

theorem defByOn_seqInSpaceBF (hN : N.IsTransitive) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsIPS N (v 1) ∧ IsFunOn (v 0) (v 2))
      seqInSpaceBF fun v ↦ ∀ n : ℕ, funApp (v 2) (natZ n) ∈ ipsX (v 1) := by
  rw [seqInSpaceBF]
  exact DefByOn.allNat (C := SeqGuard N) hN 0 (fun _ h ↦ h.1)
    (defByOn_atValue_tail hN 0 1 3 (fun _ h ↦ ⟨h.1.2.2, h.2⟩)
      ((defByOn_spaceMemAt hN 3 0).mono (fun _ _ h ↦ h.1.2.1)))

/-- The sequence `f` is Cauchy, in slots `(w, h, f)`. -/
@[irreducible]
def seqCauchyBF : Lset.BoundedFormula Empty 3 :=
  allPositiveRatBF 0 (exInBF 1 (allInBF 2 (allInBF 3
    ((leAt 2 1).imp ((leAt 2 0).imp
      (atValueBF 1 6 (atValueBF 1 7 (atSlots M3.distLtBF ![6, 7, 1, 0, 5]))))))))

theorem defByOn_seqCauchyBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) :
    DefByOn N (fun v ↦ (v 0 = ZFSet.omega ∧ IsIPS N (v 1) ∧ IsFunOn (v 0) (v 2)) ∧
      ∀ n : ℕ, funApp (v 2) (natZ n) ∈ ipsX (v 1)) seqCauchyBF fun v ↦
        ∀ ε : ℚ, 0 < ε → ∃ n : ℕ, ∀ m k : ℕ, n ≤ m → n ≤ k →
          distSq (v 1) (funApp (v 2) (natZ m)) (funApp (v 2) (natZ k)) < (ε : ℝ) ^ 2 := by
  rw [seqCauchyBF]
  let G (v : Fin 3 → ZFSet.{0}) := SeqGuard N v ∧ SeqInSpace v
  have hd := (M3.defByOn_distLtBF hN hω hI).subst (![6, 7, 1, 0, 5] : Fin 5 → Fin 9)
  have hh := defByOn_allPositiveRatBF hN hω hI 0 (C := G) (fun _ h ↦ h.1.1)
    (DefByOn.exNat hN 1 (fun _ h ↦ h.1.1.1)
      (DefByOn.allNat hN 2 (fun _ h ↦ h.1.1.1.1)
        (DefByOn.allNat hN 3 (fun _ h ↦ h.1.1.1.1.1)
          (DefByOn.imp (defByOn_leAt 2 1 _)
            (DefByOn.imp (defByOn_leAt 2 0 _)
              (defByOn_atValue_mem hN 1 4 6 (fun v ↦ ipsX (v 5))
                (fun _ h ↦ ⟨h.1.1.1.1.1.2.2, h.1.2⟩)
                (fun _ h ↦ seqInSpace_mem h.1.1.1.1.2 h.1.1.1.1.1.1 h.1.2)
                (defByOn_atValue_mem hN 1 5 7 (fun v ↦ ipsX (v 6))
                  (fun _ h ↦ ⟨h.1.1.1.1.1.1.2.2, h.1.2⟩)
                  (fun _ h ↦ seqInSpace_mem h.1.1.1.1.1.2 h.1.1.1.1.1.1.1 h.1.2)
                  (hd.mono fun _ _ h ↦
                    ⟨h.1.1.1.1.1.1.1.1, h.1.1.1.1.1.1.1.2.1, h.1.2, h.2⟩))))))))
  refine hh.of_iff ?_
  intro v _ _
  change (∀ ε : ℚ, 0 < ε → ∃ n : ℕ, ∀ m k : ℕ,
    (natZ n ∈ natZ m ∨ natZ n = natZ m) → (natZ n ∈ natZ k ∨ natZ n = natZ k) →
      ∃ q : ℚ, ratZ ε = ratZ q ∧
        distSq (v 1) (funApp (v 2) (natZ m)) (funApp (v 2) (natZ k)) < (q : ℝ) ^ 2) ↔ _
  simp only [distLt_ratZ_iff, natZ_mem_or_eq_iff]

/-- The sequence `f` converges to a point of the carrier, in slots `(w, h, f)`. -/
@[irreducible]
def seqConvergesBF : Lset.BoundedFormula Empty 3 :=
  exSpaceBF 1 (allPositiveRatBF 1 (exInBF 2 (allInBF 3
    ((leAt 1 0).imp (atValueBF 0 6 (atSlots M3.distLtBF ![5, 6, 0, 4, 3]))))))

theorem defByOn_seqConvergesBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) :
    DefByOn N (fun v ↦ (v 0 = ZFSet.omega ∧ IsIPS N (v 1) ∧ IsFunOn (v 0) (v 2)) ∧
      ∀ n : ℕ, funApp (v 2) (natZ n) ∈ ipsX (v 1)) seqConvergesBF fun v ↦
        ∃ z ∈ ipsX (v 1), ∀ ε : ℚ, 0 < ε → ∃ n : ℕ, ∀ m : ℕ, n ≤ m →
          distSq (v 1) (funApp (v 2) (natZ m)) z < (ε : ℝ) ^ 2 := by
  rw [seqConvergesBF]
  let G (v : Fin 3 → ZFSet.{0}) := SeqGuard N v ∧ SeqInSpace v
  have hd := (M3.defByOn_distLtBF hN hω hI).subst (![5, 6, 0, 4, 3] : Fin 5 → Fin 8)
  have hh := DefByOn.exSpace (C := G) hN 1 (fun _ h ↦ h.1.2.1)
    (defByOn_allPositiveRatBF hN hω hI 1 (fun _ h ↦ h.1.1.1)
      (DefByOn.exNat hN 2 (fun _ h ↦ h.1.1.1.1)
        (DefByOn.allNat hN 3 (fun _ h ↦ h.1.1.1.1.1)
          (DefByOn.imp (defByOn_leAt 1 0 _)
            (defByOn_atValue_mem hN 0 4 6 (fun v ↦ ipsX (v 5))
              (fun _ h ↦ ⟨h.1.1.1.1.1.2.2, h.2⟩)
              (fun _ h ↦ seqInSpace_mem h.1.1.1.1.2 h.1.1.1.1.1.1 h.2)
              (hd.mono fun _ _ h ↦
                ⟨h.1.1.1.1.1.1.1, h.1.1.1.1.1.1.2.1, h.2, h.1.1.1.1.2⟩))))))
  refine hh.of_iff ?_
  intro v _ _
  change (∃ z ∈ ipsX (v 1), ∀ ε : ℚ, 0 < ε → ∃ n : ℕ, ∀ m : ℕ,
    (natZ n ∈ natZ m ∨ natZ n = natZ m) →
      ∃ q : ℚ, ratZ ε = ratZ q ∧
        distSq (v 1) (funApp (v 2) (natZ m)) z < (q : ℝ) ^ 2) ↔ _
  simp only [distLt_ratZ_iff, natZ_mem_or_eq_iff]

/-- Cauchy completeness, in slots `(w, h)`. -/
@[irreducible]
def cauchyCompleteBF : Lset.BoundedFormula Empty 2 :=
  ∀' ((reindex funOnBF (Fin.rev ∘ ![0, 1]) ⊓
    (atSlots seqInSpaceBF ![1, 2, 0] ⊓ atSlots seqCauchyBF ![1, 2, 0])).imp
    (atSlots seqConvergesBF ![1, 2, 0]))

/-- The internal quantification over sequences is exactly over the `f ∈ N` of the shallow
Cauchy-completeness predicate. -/
theorem defByOn_cauchyCompleteBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsIPS N (v 1))
      cauchyCompleteBF fun v ↦ IsCauchyHilbN N (v 1) := by
  rw [cauchyCompleteBF]
  let G (v : Fin 2 → ZFSet.{0}) := v 0 = ZFSet.omega ∧ IsIPS N (v 1)
  have hfun := (DefBy.funOn hN (0 : Fin 3) 1).defByOn (G ∘ Matrix.vecTail)
  have hin := (defByOn_seqInSpaceBF hN).subst (![1, 2, 0] : Fin 3 → Fin 3)
  have hcau := (defByOn_seqCauchyBF hN hω hI).subst (![1, 2, 0] : Fin 3 → Fin 3)
  have hconv := (defByOn_seqConvergesBF hN hω hI).subst (![1, 2, 0] : Fin 3 → Fin 3)
  have ha := hfun.and_of
    ((hin.mono (fun _ _ h ↦ ⟨h.1.1, h.1.2, h.2⟩)).and_of
      (hcau.mono fun _ _ h ↦ ⟨⟨h.1.1.1, h.1.1.2, h.1.2⟩, h.2⟩))
  have hh := (ha.imp_of (hconv.mono fun _ _ h ↦ ⟨⟨h.1.1, h.1.2, h.2.1⟩, h.2.2.1⟩)).all_tail
    (C := G)
  refine hh.of_iff ?_
  rintro v _ ⟨hw, hIPS⟩
  change (∀ f ∈ N, IsFunOn (v 0) f ∧ ((∀ n : ℕ, funApp f (natZ n) ∈ ipsX (v 1)) ∧
    (∀ ε : ℚ, 0 < ε → ∃ n : ℕ, ∀ m k : ℕ, n ≤ m → n ≤ k →
      distSq (v 1) (funApp f (natZ m)) (funApp f (natZ k)) < (ε : ℝ) ^ 2)) →
    ∃ z ∈ ipsX (v 1), ∀ ε : ℚ, 0 < ε → ∃ n : ℕ, ∀ m : ℕ, n ≤ m →
      distSq (v 1) (funApp f (natZ m)) z < (ε : ℝ) ^ 2) ↔ _
  rw [hw]
  constructor
  · intro hc
    exact ⟨hIPS, fun f hf hfun hin hcau ↦ hc f hf ⟨hfun, hin, hcau⟩⟩
  · intro hh f hf h
    exact hh.complete f hf h.1 h.2.1 h.2.2

/-- The whole Cauchy-complete inner product space hypothesis, in slots `(w, h)`. -/
@[irreducible]
def ipsCauchyBF : Lset.BoundedFormula Empty 2 := isIPSBF ⊓ cauchyCompleteBF

theorem defByOn_ipsCauchyBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) (hG : HasGaussRat N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega) ipsCauchyBF fun v ↦ IsCauchyHilbN N (v 1) := by
  rw [ipsCauchyBF]
  exact ((defByOn_isIPSBF hN hω hI hG).and_of (defByOn_cauchyCompleteBF hN hω hI)).of_iff
    fun _ _ _ ↦ ⟨And.right, fun h ↦ ⟨h.isIPS, h⟩⟩

/-- **The closed `Lset`-sentence `ONB_C`** (pure `∈`, no parameters): every Cauchy-complete complex
inner product space has an orthonormal basis. Same shape as `ONBσ` with `ipsCauchyBF`. -/
@[irreducible]
def ONB_C : Lset.Sentence :=
  ∀' ((reindex isOmegaBF (Fin.rev ∘ ![0])).imp
    (∀' ((atSlots ipsCauchyBF ![1, 0]).imp (∃' (atSlots onbBF ![2, 1, 0])))))

/-- **Realization theorem for `ONB_C`**: in any transitive, insert-closed set `N` containing `ω`
and all Gaussian rational codes, `N ⊨ ONB_C` says exactly that every Cauchy-complete inner
product space of `N` has an orthonormal basis in `N`. -/
theorem realize_ONB_C (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N)
    (hG : HasGaussRat N) :
    (letI := setStr N; {x // x ∈ N} ⊨ ONB_C) ↔
      ∀ h ∈ N, IsCauchyHilbN N h → ∃ B ∈ N, IsONBN N h B := by
  rw [ONB_C]
  have hs := (defByOn_ipsCauchyBF hN hω hI hG).substW (![1, 0] : Fin 2 → Fin 2)
  have ho := (defByOn_onbBF hN hω hI).subst (![2, 1, 0] : Fin 3 → Fin 3)
  have ho' := ho.mono
    (C' := fun u : Fin 3 → ZFSet.{0} ↦
      ((True ∧ u 2 = ZFSet.omega) ∧ IsCauchyHilbN N (u 1)))
    fun _ _ h ↦ ⟨h.1.2, h.2.isIPS⟩
  have h := DefByOn.all_of (C := fun _ : Fin 0 → ZFSet.{0} ↦ True)
    ((DefBy.isOmega hN hω 0).defByOn _)
    (DefByOn.all_of (hs.mono fun _ _ h ↦ h.2)
      (ho'.ex_tail (C := fun v ↦ (True ∧ v 1 = ZFSet.omega) ∧ IsCauchyHilbN N (v 0))))
  refine (h default trivial).trans ?_
  exact ⟨fun H h hhN hh ↦ H ZFSet.omega hω rfl h hhN hh,
    fun H _ _ _ h hhN hh ↦ H h hhN hh⟩

/-- **Full realization theorem for `ONB_C` over transitive ZF models**: for every transitive set
`N ∋ ω` with `N ⊨ ZF Lset`, `N ⊨ ONB_C` is equivalent to
`∀ h ∈ N, IsCauchyHilbN N h → ∃ B ∈ N, IsONBN N h B`. -/
theorem realize_ONB_C_of_ZF {N : ZFSet.{0}} (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hZF : letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) :
    (letI := setStr N; {x // x ∈ N} ⊨ ONB_C) ↔
      ∀ h ∈ N, IsCauchyHilbN N h → ∃ B ∈ N, IsONBN N h B :=
  realize_ONB_C hN hω (insertClosed_of_ZF hN hZF) (hasGaussRat_of_ZF hN hω hZF)

end OnbCohen.Hilbert
