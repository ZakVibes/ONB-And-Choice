import OnbCohen.Hilbert.M3.CutArith
import OnbCohen.Hilbert.M3.RatRel

/-!
# Dedekind cuts inside the M3 sentence

The cut formulas use the rational codes of `Codes.lean`. All comparisons use the internal
rational relations, and none of the arithmetic formulas requires a new cut to belong to the model.
-/

open FirstOrder Language
open OnbCohen.Forcing OnbCohen.Cohen

namespace OnbCohen.Hilbert

variable {N : ZFSet.{0}}

/-- In variables `(w, r)`, every member of `r` is rational, some rational is inside and some
outside, `r` is downward closed, and every member has a larger member. -/
@[irreducible]
def isCutBF : Lset.BoundedFormula Empty 2 :=
  (∀' ((memBF 0 2).imp (reindex isRatBF (Fin.rev ∘ ![1, 0] ∘ Fin.rev)))) ⊓
  (∃' (reindex isRatBF (Fin.rev ∘ ![1, 0] ∘ Fin.rev) ⊓ memBF 0 2)) ⊓
  (∃' (reindex isRatBF (Fin.rev ∘ ![1, 0] ∘ Fin.rev) ⊓ ∼(memBF 0 2))) ⊓
  (∀' (∀' ((reindex ratLtBF (Fin.rev ∘ ![2, 0, 1] ∘ Fin.rev) ⊓ memBF 1 3).imp
    (memBF 0 3)))) ⊓
  (∀' ((memBF 0 2).imp (∃'
    (reindex ratLtBF (Fin.rev ∘ ![2, 1, 0] ∘ Fin.rev) ⊓ memBF 0 3))))

/-- Meaning of `isCutBF` with `w = ω`. -/
theorem defByOn_isCutBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega) isCutBF fun v ↦ IsCut N (v 1) := by
  rw [isCutBF]
  have hrat := (defByOn_isRatBF hN hω hI).substW (![1, 0] : Fin 2 → Fin 3)
  have hmem := (DefBy.mem (N := N) (0 : Fin 3) 2).defByOn (fun v ↦ v 1 = ZFSet.omega)
  have subset := (hmem.imp hrat).all_tail (C := fun v ↦ v 0 = ZFSet.omega)
  have inside := (hrat.and hmem).ex_tail (C := fun v ↦ v 0 = ZFSet.omega)
  have outside := (hrat.and hmem.not).ex_tail (C := fun v ↦ v 0 = ZFSet.omega)
  have hlt := (defByOn_ratLtBF hN hω hI).substW (![2, 0, 1] : Fin 3 → Fin 4)
  have hdown := ((hlt.and ((DefBy.mem 1 3).defByOn _)).imp ((DefBy.mem 0 3).defByOn _))
  have down := (hdown.all_tail (C := fun v ↦ v 1 = ZFSet.omega)).all_tail
    (C := fun v ↦ v 0 = ZFSet.omega)
  have hgrow := (defByOn_ratLtBF hN hω hI).substW (![2, 1, 0] : Fin 3 → Fin 4)
  have grow := (hmem.imp ((hgrow.and ((DefBy.mem 0 3).defByOn _)).ex_tail
    (C := fun v ↦ v 1 = ZFSet.omega))).all_tail (C := fun v ↦ v 0 = ZFSet.omega)
  have hq := ratZ_mem_of_insertClosed hI (empty_mem_of_omega_mem hN hω)
  refine ((((subset.and inside).and outside).and down).and grow).of_iff fun v hv _ ↦ ?_
  constructor
  · rintro ⟨⟨⟨⟨hs, ⟨_, _, ⟨a, rfl⟩, ha⟩⟩, ⟨_, _, ⟨b, rfl⟩, hb⟩⟩, hd⟩, hg⟩
    refine ⟨hv 1, ?_, ⟨a, ha⟩, ⟨b, hb⟩, ?_, ?_⟩
    · exact fun x hx ↦ mem_QZ.2 (hs x (hN.mem_trans hx (hv 1)) hx)
    · intro p q hpq hmemq
      rcases hpq.lt_or_eq with h | rfl
      · exact hd _ (hq q) _ (hq p) ⟨⟨p, q, rfl, rfl, h⟩, hmemq⟩
      · exact hmemq
    · intro q hmemq
      obtain ⟨_, _, ⟨a, b, ha, rfl, hab⟩, hb⟩ := hg _ (hq q) hmemq
      exact ⟨b, ratZ_injective ha ▸ hab, hb⟩
  · rintro ⟨_, hs, ⟨a, ha⟩, ⟨b, hb⟩, hd, hg⟩
    refine ⟨⟨⟨⟨fun x _ hx ↦ mem_QZ.1 (hs hx), ⟨_, hq a, ⟨a, rfl⟩, ha⟩⟩,
      ⟨_, hq b, ⟨b, rfl⟩, hb⟩⟩, ?_⟩, ?_⟩
    · rintro y _ x _ ⟨⟨p, q, rfl, rfl, hpq⟩, hy⟩
      exact hd p q hpq.le hy
    · intro x _ hx
      obtain ⟨q, rfl⟩ := mem_QZ.1 (hs hx)
      obtain ⟨b, hqb, hb⟩ := hg q hx
      exact ⟨_, hq b, ⟨q, b, rfl, rfl, hqb⟩, hb⟩

/-- Equality of reals from agreement of their strict rational lower bounds. -/
theorem eq_of_forall_rat_lt_iff {x y : ℝ} (h : ∀ q : ℚ, (q : ℝ) < x ↔ (q : ℝ) < y) :
    x = y := by
  apply le_antisymm
  · by_contra! hy
    obtain ⟨q, hqy, hqx⟩ := exists_rat_btwn hy
    exact (not_lt_of_gt hqy) ((h q).1 hqx)
  · by_contra! hx
    obtain ⟨q, hqx, hqy⟩ := exists_rat_btwn hx
    exact (not_lt_of_gt hqx) ((h q).2 hqy)

/-- A cut has value `x` exactly when its members in `N` are the rational codes below `x`. -/
theorem cut_eq_iff_forall_mem {r : ZFSet.{0}} {x : ℝ}
    (hr : IsCut N r) (hrat : ∀ q : ℚ, ratZ q ∈ N) :
    (∀ z ∈ N, z ∈ r ↔ ∃ q : ℚ, z = ratZ q ∧ (q : ℝ) < x) ↔ dec r = x := by
  constructor
  · intro h
    apply eq_of_forall_rat_lt_iff
    intro q
    rw [← ratZ_mem_iff_lt_dec hr]
    exact (h _ (hrat q)).trans
      ⟨fun ⟨t, ht, hlt⟩ ↦ ratZ_injective ht ▸ hlt, fun hlt ↦ ⟨q, rfl, hlt⟩⟩
  · intro heq z _
    constructor
    · intro hz
      obtain ⟨q, rfl⟩ := mem_QZ.1 (hr.2.1 hz)
      exact ⟨q, rfl, heq ▸ (ratZ_mem_iff_lt_dec hr q).1 hz⟩
    · rintro ⟨q, rfl, hq⟩
      exact (ratZ_mem_iff_lt_dec hr q).2 (heq.symm ▸ hq)

/-- In variables `(w, r₁, r₂, r₃)`, the members of `r₃` are exactly the rationals
strictly below a sum of members of `r₁` and `r₂`. -/
@[irreducible]
def cutAddBF : Lset.BoundedFormula Empty 4 :=
  ∀' ((memBF 0 4).iff (∃' (∃' (memBF 1 4 ⊓ memBF 0 5 ⊓
    reindex ratLtSumBF (Fin.rev ∘ ![3, 1, 0, 2] ∘ Fin.rev)))))

/-- Meaning of `cutAddBF` for cuts in `N`. -/
theorem defByOn_cutAddBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsCut N (v 1) ∧ IsCut N (v 2) ∧ IsCut N (v 3))
      cutAddBF fun v ↦ dec (v 3) = dec (v 1) + dec (v 2) := by
  rw [cutAddBF]
  have hsum := (defByOn_ratLtSumBF hN hω hI).substW (![3, 1, 0, 2] : Fin 4 → Fin 7)
  have hbody := (((DefBy.mem 1 4).and (DefBy.mem 0 5)).defByOn _).and hsum
  have hEx := (hbody.ex_tail (C := fun v ↦ v 2 = ZFSet.omega)).ex_tail
    (C := fun v ↦ v 1 = ZFSet.omega)
  have hAll := (((DefBy.mem 0 4).defByOn _).iff hEx).all_tail
    (C := fun v ↦ v 0 = ZFSet.omega)
  refine (hAll.mono fun _ _ h ↦ h.1).of_iff fun v _ h ↦ ?_
  have hrat := ratZ_mem_of_insertClosed hI (empty_mem_of_omega_mem hN hω)
  apply Iff.trans _ (cut_eq_iff_forall_mem h.2.2.2 hrat)
  refine forall_congr' fun q ↦ forall_congr' fun hq ↦ iff_congr Iff.rfl ?_
  exact (exists_congr fun a ↦ and_congr_right fun _ ↦ exists_congr fun b ↦
    and_congr_right fun _ ↦ and_assoc).trans
    (cutAddRel_iff hrat (fun _ _ _ _ _ _ ↦ Iff.rfl) h.2.1 h.2.2.1 hq)

/-- In variables `(w, r, s)`, the members of `s` are exactly the rationals
strictly below the negative of some rational outside `r`. -/
@[irreducible]
def cutNegBF : Lset.BoundedFormula Empty 3 :=
  ∀' ((memBF 0 3).iff (∃' (∼(memBF 0 3) ⊓
    reindex ratLtNegBF (Fin.rev ∘ ![2, 0, 1] ∘ Fin.rev))))

/-- Meaning of `cutNegBF` for cuts in `N`. -/
theorem defByOn_cutNegBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsCut N (v 1) ∧ IsCut N (v 2))
      cutNegBF fun v ↦ dec (v 2) = -dec (v 1) := by
  rw [cutNegBF]
  have hneg := (defByOn_ratLtNegBF hN hω hI).substW (![2, 0, 1] : Fin 3 → Fin 5)
  have hEx := (((DefBy.mem 0 3).not.defByOn _).and hneg).ex_tail
    (C := fun v ↦ v 1 = ZFSet.omega)
  have hAll := (((DefBy.mem 0 3).defByOn _).iff hEx).all_tail
    (C := fun v ↦ v 0 = ZFSet.omega)
  refine (hAll.mono fun _ _ h ↦ h.1).of_iff fun v _ h ↦ ?_
  have hrat := ratZ_mem_of_insertClosed hI (empty_mem_of_omega_mem hN hω)
  apply Iff.trans _ (cut_eq_iff_forall_mem h.2.2 hrat)
  exact forall_congr' fun q ↦ forall_congr' fun hq ↦ iff_congr Iff.rfl
    (cutNegRel_iff hrat (fun _ _ _ _ ↦ Iff.rfl) h.2.1 hq)

/-- In variables `(w, r)`, every rational strictly below zero belongs to `r`. -/
@[irreducible]
def nonnegBF : Lset.BoundedFormula Empty 2 :=
  ∀' (∀' ((reindex (isRatConstBF 0) (Fin.rev ∘ ![0] ∘ Fin.rev) ⊓
    reindex ratLtBF (Fin.rev ∘ ![2, 1, 0] ∘ Fin.rev)).imp (memBF 1 3)))

/-- Meaning of `nonnegBF` for cuts in `N`. -/
theorem defByOn_nonnegBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsCut N (v 1))
      nonnegBF fun v ↦ 0 ≤ dec (v 1) := by
  rw [nonnegBF]
  have hzero := ((defBy_isRatConstBF hN hω hI 0).subst (![0] : Fin 1 → Fin 4)).defByOn
    (fun v ↦ v 2 = ZFSet.omega)
  have hlt := (defByOn_ratLtBF hN hω hI).substW (![2, 1, 0] : Fin 3 → Fin 4)
  have hAll := (((hzero.and hlt).imp ((DefBy.mem 1 3).defByOn _)).all_tail
    (C := fun v ↦ v 1 = ZFSet.omega)).all_tail (C := fun v ↦ v 0 = ZFSet.omega)
  have hrat := ratZ_mem_of_insertClosed hI (empty_mem_of_omega_mem hN hω)
  refine (hAll.mono fun _ _ h ↦ h.1).of_iff fun v _ h ↦ ?_
  constructor
  · intro hall
    by_contra! hneg
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn hneg
    have hmem := hall _ (hrat q) _ (hrat 0) ⟨by simp, q, 0, rfl, rfl, by exact_mod_cast hq₂⟩
    exact (not_lt_of_gt hq₁) ((ratZ_mem_iff_lt_dec h.2 q).1 hmem)
  · rintro hnonneg q _ z _ ⟨hz, a, b, rfl, hb, hab⟩
    have hb0 : b = 0 := ratZ_injective (hb.symm.trans (by simpa using hz))
    subst b
    exact (ratZ_mem_iff_lt_dec h.2 a).2 (lt_of_lt_of_le (by exact_mod_cast hab) hnonneg)

/-- In variables `(w, q, r, t)`, find rational intervals bracketing the two cuts and
test the supplied strict rational comparison at all four corners. -/
@[irreducible]
def ltCornerBF (lt : Lset.BoundedFormula Empty 4) : Lset.BoundedFormula Empty 4 :=
  ∃' (∃' (∃' (∃'
    (memBF 3 6 ⊓ ∼(memBF 2 6) ⊓ memBF 1 7 ⊓ ∼(memBF 0 7) ⊓
      reindex lt (Fin.rev ∘ ![4, 3, 1, 5] ∘ Fin.rev) ⊓
      reindex lt (Fin.rev ∘ ![4, 3, 0, 5] ∘ Fin.rev) ⊓
      reindex lt (Fin.rev ∘ ![4, 2, 1, 5] ∘ Fin.rev) ⊓
      reindex lt (Fin.rev ∘ ![4, 2, 0, 5] ∘ Fin.rev)))))

/-- Meaning of `ltCornerBF` when its comparison is against a scaled rational product. -/
theorem defByOn_ltCornerBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N)
    {lt : Lset.BoundedFormula Empty 4} {s : ℚ}
    (hlt : DefByOn N (fun v ↦ v 0 = ZFSet.omega) lt fun v ↦
      ∃ a b q : ℚ, v 1 = ratZ a ∧ v 2 = ratZ b ∧ v 3 = ratZ q ∧ q < s * (a * b)) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsCut N (v 2) ∧ IsCut N (v 3))
      (ltCornerBF lt) fun v ↦
        ∃ q : ℚ, v 1 = ratZ q ∧ (q : ℝ) < (s : ℝ) * (dec (v 2) * dec (v 3)) := by
  rw [ltCornerBF]
  have h₁ := hlt.substW (![4, 3, 1, 5] : Fin 4 → Fin 8)
  have h₂ := hlt.substW (![4, 3, 0, 5] : Fin 4 → Fin 8)
  have h₃ := hlt.substW (![4, 2, 1, 5] : Fin 4 → Fin 8)
  have h₄ := hlt.substW (![4, 2, 0, 5] : Fin 4 → Fin 8)
  have hBounds := ((((DefBy.mem (N := N) 3 6).and (DefBy.mem 2 6).not).and
    (DefBy.mem 1 7)).and (DefBy.mem 0 7).not).defByOn (fun v : Fin 8 → ZFSet.{0} ↦
      v 4 = ZFSet.omega)
  have hBody := (((hBounds.and h₁).and h₂).and h₃).and h₄
  have hEx := (((hBody.ex_tail (C := fun v ↦ v 3 = ZFSet.omega)).ex_tail
    (C := fun v ↦ v 2 = ZFSet.omega)).ex_tail
    (C := fun v ↦ v 1 = ZFSet.omega)).ex_tail (C := fun v ↦ v 0 = ZFSet.omega)
  have hrat := ratZ_mem_of_insertClosed hI (empty_mem_of_omega_mem hN hω)
  refine (hEx.mono fun _ _ h ↦ h.1).of_iff fun v hv h ↦ ?_
  simpa only [and_assoc] using!
    (cutScaledMulRel_iff hrat (s := s) (fun _ _ _ _ _ _ ↦ Iff.rfl) h.2.1 h.2.2 (hv 1))

/-- In variables `(w, q, r, t)`, the rational `q` lies strictly below the product
of the cut values, witnessed by four corner products. -/
@[irreducible]
def ltProdBF : Lset.BoundedFormula Empty 4 := ltCornerBF ratLtMulBF

/-- Meaning of `ltProdBF` for cuts in `N`. -/
theorem defByOn_ltProdBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsCut N (v 2) ∧ IsCut N (v 3))
      ltProdBF fun v ↦ ∃ q : ℚ, v 1 = ratZ q ∧ (q : ℝ) < dec (v 2) * dec (v 3) := by
  rw [ltProdBF]
  have hlt := (defByOn_ratLtMulBF hN hω hI).of_iff
    (R' := fun v ↦ ∃ a b q : ℚ, v 1 = ratZ a ∧ v 2 = ratZ b ∧ v 3 = ratZ q ∧
      q < 1 * (a * b)) fun _ _ _ ↦ by simp only [one_mul]
  have h := defByOn_ltCornerBF hN hω hI (s := 1) hlt
  exact h.of_iff fun _ _ _ ↦ by simp only [Rat.cast_one, one_mul]

/-- In variables `(w, q, r, t)`, the rational `q` lies strictly below the negative of the
product of the cut values, witnessed by four negated corner products. -/
@[irreducible]
def ltNegProdBF : Lset.BoundedFormula Empty 4 := ltCornerBF ratLtNegMulBF

/-- Meaning of `ltNegProdBF` for cuts in `N`. -/
theorem defByOn_ltNegProdBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsCut N (v 2) ∧ IsCut N (v 3))
      ltNegProdBF fun v ↦ ∃ q : ℚ, v 1 = ratZ q ∧ (q : ℝ) < -(dec (v 2) * dec (v 3)) := by
  rw [ltNegProdBF]
  have h := defByOn_ltCornerBF hN hω hI (s := -1)
    ((defByOn_ratLtNegMulBF hN hω hI).of_iff fun _ _ _ ↦ by simp only [neg_one_mul])
  exact h.of_iff fun _ _ _ ↦ by simp only [Rat.cast_neg, Rat.cast_one, neg_one_mul]

end OnbCohen.Hilbert
