import OnbCohen.Hilbert.FmlBuilders

/-!
# The `memHullQ` formula: averages along a chain of partial sums (Stage 4, Push 25)

`Fml.memHullQ` says `x ∈ hullQ S` (finite rational convex combinations of elements of `S`).
Clearing denominators, this is the same as: `x` is the **average** `(1/(n+1)) (y₀ + … + yₙ)` of
`n + 1` elements of `S` (repetitions allowed). In `N` we say this with a finite set `g` of pairs
`(natZ k, v)` ("chain"), backward closed:

* `ChainOK h L g`: every `(k, v) ∈ g` has `v ∈ X`; `k = 0 → v = 0`; and `k = j + 1 → ∃ (j, u) ∈ g,
  ∃ y ∈ L ∩ X, v = u + y`.
* `memHullBF`: `∃ n ∈ ω, ∃ c, (n, c) ∈ invPar ∧ ∃ g, ChainOK h L g ∧ ∃ w, (n + 1, w) ∈ g ∧
  w ∈ X ∧ x = c · w`.

This file defines the formulas and proves their realization in `setStr N` (`realize_chainBF`,
`realize_memHullBF`) at the level of `ZFSet`s; `HullQ.lean` decodes `ChainOK` into the completion.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen

/-- `Fin.snoc` on assignments into `N` (fixes the motive, so terms elaborate quickly). -/
abbrev sn {N : ZFSet.{0}} {n : ℕ} (xs : Fin n → {x // x ∈ N}) (y : {x // x ∈ N}) :
    Fin (n + 1) → {x // x ∈ N} :=
  Fin.snoc (α := fun _ ↦ {x // x ∈ N}) xs y

/-! ### Formulas -/

/-- In variables `![h, ω, L, g, k, v, j]`:
`∃ u, (j, u) ∈ g ∧ u ∈ X ∧ ∃ y, y ∈ L ∧ y ∈ X ∧ v = vadd h u y`. -/
def chainStepBF : Lset.BoundedFormula Empty 7 :=
  ∃' (reindex pairInBF ![6, 7, 3] ⊓ reindex inXBF ![0, 7] ⊓
    ∃' (Term.mem (bv Lset 8) (bv Lset 2) ⊓ reindex inXBF ![0, 8] ⊓
      reindex vaddEqBF ![0, 7, 8, 5]))

/-- In variables `![h, ω, L, g, k, v]`: `v ∈ X ∧ (k = ∅ → v = 0) ∧
∀ j ∈ ω, k = j ∪ {j} → chainStep`. -/
def chainEltBF : Lset.BoundedFormula Empty 6 :=
  reindex inXBF ![0, 5] ⊓ (reindex isEmptyBF ![4] ⟹ reindex isZeroVecBF ![0, 5]) ⊓
    ∀' (Term.mem (bv Lset 6) (bv Lset 1) ⟹ (reindex isSuccBF ![4, 6] ⟹ chainStepBF))

/-- `ChainOK h L g` in variables `![h, ω, L, g]`: `∀ k ∈ ω, ∀ v, (k, v) ∈ g → chainElt`. -/
def chainBF : Lset.BoundedFormula Empty 4 :=
  ∀' (Term.mem (bv Lset 4) (bv Lset 1) ⟹ ∀' (reindex pairInBF ![4, 5, 3] ⟹ chainEltBF))

/-- `x ∈ hullQ (L ∩ X)` in variables `![h, ω, iP, x, L]` (with `iP = invPar`). -/
def memHullBF : Lset.BoundedFormula Empty 5 :=
  ∃' (Term.mem (bv Lset 5) (bv Lset 1) ⊓
    ∃' (reindex pairInBF ![5, 6, 2] ⊓
      ∃' (reindex chainBF ![0, 1, 4, 7] ⊓
        ∃' (reindex isSuccBF ![8, 5] ⊓
          ∃' (reindex pairInBF ![8, 9, 7] ⊓ reindex inXBF ![0, 9] ⊓
            reindex vsmulEqBF ![0, 6, 9, 3])))))

/-- The backward-closed chain of partial sums, at the level of `ZFSet`s. -/
def ChainOK (h L g : ZFSet.{0}) : Prop :=
  ∀ (k : ℕ) (v : ZFSet.{0}), ZFSet.pair (natZ k) v ∈ g →
    v ∈ ipsX h ∧ (k = 0 → v = vzero h) ∧
      ∀ j : ℕ, k = j + 1 → ∃ u, ZFSet.pair (natZ j) u ∈ g ∧ u ∈ ipsX h ∧
        ∃ y ∈ L, y ∈ ipsX h ∧ v = vadd h u y

/-! ### Realization -/

section Realize

variable {N h : ZFSet.{0}} (hN : N.IsTransitive) (hh : IsIPS N h)
include hN hh

theorem realize_chainStepBF (xs : Fin 7 → {x // x ∈ N}) (h0 : (xs 0).1 = h) :
    (letI := setStr N; chainStepBF.Realize default xs) ↔
      ∃ u, ZFSet.pair (xs 6).1 u ∈ (xs 3).1 ∧ u ∈ ipsX h ∧
        ∃ y ∈ (xs 2).1, y ∈ ipsX h ∧ (xs 5).1 = vadd h u y := by
  let := setStr N
  have : SetStructure Lset {x // x ∈ N} (memN N) := Lset.setStructureOf _
  simp only [chainStepBF, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex,
    Forcing.Term.realize_mem, bv, Term.realize_var, Sum.elim_inr, memN]
  constructor
  · rintro ⟨u, ⟨hp, hu⟩, y, ⟨hy, hyX⟩, hadd⟩
    have hp' := (realize_pairInBF hN (sn xs u ∘ ![6, 7, 3])).1 hp
    have hu' := (realize_inXBF hN hh (sn xs u ∘ ![0, 7]) h0).1 hu
    have hyX' := (realize_inXBF hN hh (sn (sn xs u) y ∘ ![0, 8]) h0).1 hyX
    have hadd' := (realize_vaddEqBF hN hh (sn (sn xs u) y ∘ ![0, 7, 8, 5]) h0 hu' hyX').1 hadd
    exact ⟨u.1, hp', hu', y.1, hy, hyX', hadd'⟩
  · rintro ⟨u, hp, hu, y, hy, hyX, hadd⟩
    have huN : u ∈ N := (pair_mem_N hN (xs 3).2 hp).2
    have hyN : y ∈ N := hN.mem_trans hy (xs 2).2
    let uN : {x // x ∈ N} := ⟨u, huN⟩
    let yN : {x // x ∈ N} := ⟨y, hyN⟩
    refine ⟨uN, ⟨(realize_pairInBF hN (sn xs uN ∘ ![6, 7, 3])).2 hp,
      (realize_inXBF hN hh (sn xs uN ∘ ![0, 7]) h0).2 hu⟩, yN, ⟨hy,
      (realize_inXBF hN hh (sn (sn xs uN) yN ∘ ![0, 8]) h0).2 hyX⟩,
      (realize_vaddEqBF hN hh (sn (sn xs uN) yN ∘ ![0, 7, 8, 5]) h0 hu hyX).2 hadd⟩

theorem realize_chainEltBF (xs : Fin 6 → {x // x ∈ N}) (h0 : (xs 0).1 = h) :
    (letI := setStr N; chainEltBF.Realize default xs) ↔
      (xs 5).1 ∈ ipsX h ∧ ((xs 4).1 = ∅ → (xs 5).1 = vzero h) ∧
        ∀ j : {x // x ∈ N}, j.1 ∈ (xs 1).1 → (xs 4).1 = insert j.1 j.1 →
          ∃ u, ZFSet.pair j.1 u ∈ (xs 3).1 ∧ u ∈ ipsX h ∧
            ∃ y ∈ (xs 2).1, y ∈ ipsX h ∧ (xs 5).1 = vadd h u y := by
  let := setStr N
  have : SetStructure Lset {x // x ∈ N} (memN N) := Lset.setStructureOf _
  simp only [chainEltBF, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, realize_reindex, Forcing.Term.realize_mem, bv, Term.realize_var,
    Sum.elim_inr, memN]
  rw [realize_inXBF hN hh (xs ∘ ![0, 5]) h0, realize_isEmptyBF hN (xs ∘ ![4]),
    realize_isZeroVecBF hN hh (xs ∘ ![0, 5]) h0, and_assoc]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun j ↦ ?_))
  rw [realize_isSuccBF hN (sn xs j ∘ ![4, 6]), realize_chainStepBF hN hh (sn xs j) h0]
  exact Iff.rfl

theorem realize_chainBF (xs : Fin 4 → {x // x ∈ N}) (h0 : (xs 0).1 = h)
    (h1 : (xs 1).1 = ZFSet.omega) :
    (letI := setStr N; chainBF.Realize default xs) ↔ ChainOK h (xs 2).1 (xs 3).1 := by
  let := setStr N
  have : SetStructure Lset {x // x ∈ N} (memN N) := Lset.setStructureOf _
  simp only [chainBF, BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_reindex,
    Forcing.Term.realize_mem, bv, Term.realize_var, Sum.elim_inr, memN]
  have key : ∀ (k v : {x // x ∈ N}), chainEltBF.Realize default (sn (sn xs k) v) ↔
      (v.1 ∈ ipsX h ∧ (k.1 = ∅ → v.1 = vzero h) ∧
        ∀ j : {x // x ∈ N}, j.1 ∈ ZFSet.omega → k.1 = insert j.1 j.1 →
          ∃ u, ZFSet.pair j.1 u ∈ (xs 3).1 ∧ u ∈ ipsX h ∧
            ∃ y ∈ (xs 2).1, y ∈ ipsX h ∧ v.1 = vadd h u y) := fun k v ↦ by
    rw [realize_chainEltBF hN hh (sn (sn xs k) v) h0]
    rw [← h1]; exact Iff.rfl
  change (∀ k : {x // x ∈ N}, k.1 ∈ (xs 1).1 → ∀ v : {x // x ∈ N},
      pairInBF.Realize default (sn (sn xs k) v ∘ ![4, 5, 3]) →
        chainEltBF.Realize default (sn (sn xs k) v)) ↔ _
  simp only [key, realize_pairInBF hN, h1]
  change (∀ k : {x // x ∈ N}, k.1 ∈ ZFSet.omega → ∀ v : {x // x ∈ N},
      ZFSet.pair k.1 v.1 ∈ (xs 3).1 → _) ↔ _
  constructor
  · intro H k₀ v hv
    have hvN : v ∈ N := (pair_mem_N hN (xs 3).2 hv).2
    have hkN : natZ k₀ ∈ N := (pair_mem_N hN (xs 3).2 hv).1
    obtain ⟨hvX, hz, hs⟩ := H ⟨natZ k₀, hkN⟩ (mem_omega_iff.2 ⟨k₀, rfl⟩) ⟨v, hvN⟩ hv
    refine ⟨hvX, fun hk ↦ hz (by subst hk; rfl), fun j₀ hj ↦ ?_⟩
    have hjN : natZ j₀ ∈ N := hN.mem_trans (by subst hj; exact natZ_mem_natZ (by omega)) hkN
    exact hs ⟨natZ j₀, hjN⟩ (mem_omega_iff.2 ⟨j₀, rfl⟩) (by subst hj; rfl)
  · intro H k hk v hv
    obtain ⟨k₀, hk₀⟩ := mem_omega_iff.1 hk
    rw [hk₀] at hv
    obtain ⟨hvX, hz, hs⟩ := H k₀ v.1 hv
    refine ⟨hvX, fun he ↦ hz ?_, fun j hj hkj ↦ ?_⟩
    · rw [hk₀] at he
      exact natZ_injective (he.trans rfl)
    · obtain ⟨j₀, hj₀⟩ := mem_omega_iff.1 hj
      have : k₀ = j₀ + 1 := natZ_injective (by rw [← hk₀, hkj, hj₀]; rfl)
      rw [hj₀]
      exact hs j₀ this

/-- `memHullBF` at the level of `ZFSet`s. -/
theorem realize_memHullBF (xs : Fin 5 → {x // x ∈ N}) (h0 : (xs 0).1 = h)
    (h1 : (xs 1).1 = ZFSet.omega) (h2 : (xs 2).1 = invPar) :
    (letI := setStr N; memHullBF.Realize default xs) ↔
      ∃ n : ℕ, ∃ g ∈ N, ChainOK h (xs 4).1 g ∧ ∃ w, ZFSet.pair (natZ (n + 1)) w ∈ g ∧
        w ∈ ipsX h ∧ (xs 3).1 = vsmul h (cpxRatCut (invQ n) 0) w := by
  let := setStr N
  have : SetStructure Lset {x // x ∈ N} (memN N) := Lset.setStructureOf _
  simp only [memHullBF, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex,
    Forcing.Term.realize_mem, bv, Term.realize_var, Sum.elim_inr, memN]
  have hcN : ∀ n : ℕ, cpxRatCut (invQ n) 0 ∈ CN N := fun n ↦ hh.has_gaussRat.mem_CN _ _
  constructor
  · rintro ⟨nN, hn, c, hc, g, hg, n', hn', w, ⟨hw, hwX⟩, hx⟩
    change nN.1 ∈ (xs 1).1 at hn
    rw [h1] at hn
    obtain ⟨n₀, hn₀⟩ := mem_omega_iff.1 hn
    have hc' := (realize_pairInBF hN (sn (sn xs nN) c ∘ ![5, 6, 2])).1 hc
    change ZFSet.pair nN.1 c.1 ∈ (xs 2).1 at hc'
    rw [hn₀, h2, pair_mem_invPar] at hc'
    have hg' := (realize_chainBF hN hh (sn (sn (sn xs nN) c) g ∘ ![0, 1, 4, 7]) h0 h1).1 hg
    have hn'' := (realize_isSuccBF hN (sn (sn (sn (sn xs nN) c) g) n' ∘ ![8, 5])).1 hn'
    change n'.1 = insert nN.1 nN.1 at hn''
    have hw' := (realize_pairInBF hN (sn (sn (sn (sn (sn xs nN) c) g) n') w ∘ ![8, 9, 7])).1 hw
    change ZFSet.pair n'.1 w.1 ∈ g.1 at hw'
    have hwX' := (realize_inXBF hN hh (sn (sn (sn (sn (sn xs nN) c) g) n') w ∘ ![0, 9]) h0).1 hwX
    have hx' := (realize_vsmulEqBF hN hh (sn (sn (sn (sn (sn xs nN) c) g) n') w ∘ ![0, 6, 9, 3])
      h0 (by change c.1 ∈ CN N; rw [hc']; exact hcN n₀) hwX').1 hx
    change (xs 3).1 = vsmul h c.1 w.1 at hx'
    rw [hn'', hn₀] at hw'
    exact ⟨n₀, g.1, g.2, hg', w.1, hw', hwX', hc' ▸ hx'⟩
  · rintro ⟨n₀, g, hgN, hg, w, hw, hwX, hx⟩
    have hwN : w ∈ N := (pair_mem_N hN hgN hw).2
    have hn1N : natZ (n₀ + 1) ∈ N := (pair_mem_N hN hgN hw).1
    have hnN : natZ n₀ ∈ N := hN.mem_trans (natZ_mem_natZ (by omega)) hn1N
    have hpair : ZFSet.pair (natZ n₀) (cpxRatCut (invQ n₀) 0) ∈ invPar := pair_mem_invPar.2 rfl
    have hcN' : cpxRatCut (invQ n₀) 0 ∈ N := (pair_mem_N hN (h2 ▸ (xs 2).2) hpair).2
    let nN : {x // x ∈ N} := ⟨natZ n₀, hnN⟩
    let c : {x // x ∈ N} := ⟨_, hcN'⟩
    let gN : {x // x ∈ N} := ⟨g, hgN⟩
    let n' : {x // x ∈ N} := ⟨natZ (n₀ + 1), hn1N⟩
    let wN : {x // x ∈ N} := ⟨w, hwN⟩
    refine ⟨nN, by change natZ n₀ ∈ (xs 1).1; rw [h1]; exact mem_omega_iff.2 ⟨n₀, rfl⟩, c,
      (realize_pairInBF hN (sn (sn xs nN) c ∘ ![5, 6, 2])).2
        (by change ZFSet.pair (natZ n₀) _ ∈ (xs 2).1; rw [h2]; exact hpair), gN,
      (realize_chainBF hN hh (sn (sn (sn xs nN) c) gN ∘ ![0, 1, 4, 7]) h0 h1).2 hg, n',
      (realize_isSuccBF hN (sn (sn (sn (sn xs nN) c) gN) n' ∘ ![8, 5])).2 rfl, wN,
      ⟨(realize_pairInBF hN (sn (sn (sn (sn (sn xs nN) c) gN) n') wN ∘ ![8, 9, 7])).2 hw,
        (realize_inXBF hN hh (sn (sn (sn (sn (sn xs nN) c) gN) n') wN ∘ ![0, 9]) h0).2 hwX⟩,
      (realize_vsmulEqBF hN hh (sn (sn (sn (sn (sn xs nN) c) gN) n') wN ∘ ![0, 6, 9, 3])
        h0 (hcN n₀) hwX).2 hx⟩

end Realize

end OnbCohen.Hilbert
