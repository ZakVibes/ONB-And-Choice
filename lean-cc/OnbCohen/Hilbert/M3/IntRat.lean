import OnbCohen.Hilbert.M3.NatPoly

/-!
# Integer and rational codes, defined without parameters (M3, Push 33b, part 1)

Design `m3-design.md` §3b with audit O16's amendments E2, E3, E5 (§10). Over a bound variable
`w` (under the guard `w = ω`), the formulas of this file define exactly the hereditarily finite
codes of `Hilbert/Codes.lean`:
* `intZ (Int.ofNat n) = (natZ 0, natZ n)`, `intZ (Int.negSucc n) = (natZ 1, natZ n)`;
* `ratZ q = (intZ q.num, natZ q.den)` (reduced, `den > 0`, so `0 ↦ (intZ 0, natZ 1)`).

An integer is handled through a **representative** `(p, m)` of naturals, read as `p − m`
(`intRepBF`); a rational code `x = (z, d)` through `(p, m, d)` (`ratRepBF`). `isRatBF` adds
`d ≠ ∅` and coprimality of `|p − m|` and `d`; its meaning is **exactly the range of `ratZ`**
(`defByOn_isRatBF`), which is what `IsCut N r` (`r ⊆ QZ = range ratZ`) needs.

Every builder has a raw meaning (any transitive `N`, a `DefBy` lemma composed from the calculus,
no `simp` through a formula) and a meaning under (T) = `N.IsTransitive`, `ω ∈ N`,
`InsertClosed N` and the guard `w = ω` (a `DefByOn` lemma).

## Main definitions (variables listed as `R`'s variables `0, 1, …`)
* `intRepBF` `(w, z, p, m)`: `z` codes the integer `p − m`.
* `ratRepBF` `(w, x, p, m, d)`: `x = (z, d)` with `z` coding `p − m` and `d ∈ w`.
* `coprimeBF` `(w, p, m, d)`: the only common divisor in `w` of `|p − m|` and `d` is `1`.
* `isRatBF` `(w, x)`: `x` is a rational code.
* `isRatConstBF c` `(x)`: `x = ratZ c` for a natural constant `c` (used for `0` and `1`).

## Main results
* `defByOn_intRepBF`, `exists_intRep`; `defByOn_ratRepBF`; `coprime_iff_forall`;
  `defByOn_isRatBF` (`↔ ∃ q : ℚ, x = ratZ q`); `defBy_isRatConstBF`.
* `ratZ_ratRep_iff`: a representative of `ratZ q` is exactly a triple with `p − m = q.num`,
  `d = q.den` (`RatRep`); `RatRep.eq_div`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen

variable {N : ZFSet.{0}}

/-! ### Integer representatives -/

/-- **Integer representative**, variables `(w, z, p, m)`: "`z` codes the integer `p − m`":
`∃ s ∃ n (z = (s, n) ∧ ((s = ∅ ∧ natAdd(w, n, m, p)) ∨
(s = natZ 1 ∧ ∃ t (natAdd(w, p, n, t) ∧ m = t ∪ {t}))))`, i.e. `z = (0, n)` with `p = n + m`, or
`z = (1, n)` with `m = p + n + 1` (exactly `intZ`'s two cases). -/
def intRepBF : Lset.BoundedFormula Empty 4 :=
  ∃' ∃' (reindex isPairBF (Fin.rev ∘ ![3, 1, 0]) ⊓
    ((reindex isEmptyBF (Fin.rev ∘ ![1]) ⊓ reindex natAddBF (Fin.rev ∘ ![2, 0, 5, 4] ∘ Fin.rev)) ⊔
      (reindex (isNatBF 1) (Fin.rev ∘ ![1]) ⊓
        ∃' (reindex natAddBF (Fin.rev ∘ ![3, 5, 1, 0] ∘ Fin.rev) ⊓
          reindex isSuccBF (Fin.rev ∘ ![6, 0])))))

/-- Raw meaning of `intRepBF` (any transitive `N`). -/
def IntRepRaw (N w z p m : ZFSet.{0}) : Prop :=
  ∃ s ∈ N, ∃ n ∈ N, z = ZFSet.pair s n ∧ ((s = ∅ ∧ NatAddRaw N w n m p) ∨
    (s = natZ 1 ∧ ∃ t ∈ N, NatAddRaw N w p n t ∧ m = insert t t))

theorem defBy_intRepBF (hN : N.IsTransitive) :
    DefBy N intRepBF fun v ↦ IntRepRaw N (v 0) (v 1) (v 2) (v 3) :=
  ((DefBy.isPair hN 3 1 0).and (((DefBy.isEmpty hN 1).and
    ((defBy_natAddBF hN).subst ![2, 0, 5, 4])).or ((DefBy.isNat hN 1 1).and
      (((defBy_natAddBF hN).subst ![3, 5, 1, 0]).and (DefBy.isSucc hN 6 0)).ex))).ex.ex.of_iff
    fun v _ ↦ by
      simp only [IntRepRaw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- `intZ` of a non-negative difference `i − j`. -/
theorem intZ_sub_of_le {i j : ℕ} (h : j ≤ i) :
    intZ ((i : ℤ) - j) = ZFSet.pair (natZ 0) (natZ (i - j)) := by
  rw [show (i : ℤ) - j = ((i - j : ℕ) : ℤ) by omega]
  rfl

/-- `intZ` of a negative difference `i − (i + n + 1) = Int.negSucc n`. -/
theorem intZ_sub_negSucc (i n : ℕ) :
    intZ ((i : ℤ) - (i + n + 1 : ℕ)) = ZFSet.pair (natZ 1) (natZ n) := by
  rw [show (i : ℤ) - (i + n + 1 : ℕ) = Int.negSucc n by rw [Int.negSucc_eq]; push_cast; ring]
  rfl

section Omega

variable (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N)
include hN hω hI

/-- **Integer representatives on `ω`**: `z` codes `p − m` for naturals `p, m`. -/
theorem intRepRaw_omega_iff {z p m : ZFSet.{0}} :
    IntRepRaw N ZFSet.omega z p m ↔
      ∃ i j : ℕ, p = natZ i ∧ m = natZ j ∧ z = intZ ((i : ℤ) - j) := by
  have hnat := natZ_mem_of_insertClosed hI (empty_mem_of_omega_mem hN hω)
  constructor
  · rintro ⟨s, -, n, -, rfl, ⟨rfl, h⟩ | ⟨rfl, t, -, h, rfl⟩⟩
    · obtain ⟨a, b, l, rfl, rfl, rfl, rfl⟩ := (natAddRaw_omega_iff hN hω hI).1 h
      refine ⟨a + b, b, rfl, rfl, ?_⟩
      rw [intZ_sub_of_le (by omega), Nat.add_sub_cancel]
      rfl
    · obtain ⟨a, b, l, rfl, rfl, rfl, rfl⟩ := (natAddRaw_omega_iff hN hω hI).1 h
      exact ⟨a, a + b + 1, rfl, rfl, (intZ_sub_negSucc a b).symm⟩
  · rintro ⟨i, j, rfl, rfl, rfl⟩
    rcases Nat.lt_or_ge i j with hij | hji
    swap
    · rw [intZ_sub_of_le hji]
      exact ⟨_, hnat 0, _, hnat _, rfl, Or.inl ⟨rfl,
        (natAddRaw_omega_iff hN hω hI).2 ⟨_, _, _, rfl, rfl, rfl, by omega⟩⟩⟩
    · obtain ⟨n, rfl⟩ : ∃ n, j = i + n + 1 := ⟨j - i - 1, by omega⟩
      rw [intZ_sub_negSucc]
      exact ⟨_, hnat 1, _, hnat n, rfl, Or.inr ⟨rfl, natZ (i + n), hnat _,
        (natAddRaw_omega_iff hN hω hI).2 ⟨_, _, _, rfl, rfl, rfl, rfl⟩, rfl⟩⟩

end Omega

/-- **Meaning of `intRepBF`** under (T) and the guard `w = ω`: `z = intZ (i − j)` for the
naturals `p = natZ i`, `m = natZ j`. -/
theorem defByOn_intRepBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega) intRepBF fun v ↦
      ∃ i j : ℕ, v 2 = natZ i ∧ v 3 = natZ j ∧ v 1 = intZ ((i : ℤ) - j) :=
  ((defBy_intRepBF hN).defByOn _).of_iff fun v _ hC ↦ by
    rw [hC]; exact intRepRaw_omega_iff hN hω hI

/-- Every integer code has a representative: `z = z.toNat − (−z).toNat`. -/
theorem exists_intRep (z : ℤ) : ∃ i j : ℕ, z = (i : ℤ) - j :=
  ⟨z.toNat, (-z).toNat, by omega⟩

/-! ### Representatives of rational codes -/

/-- **Rational representative**, variables `(w, x, p, m, d)`: "`x = (z, d)` with `z` coding
`p − m` and `d ∈ w`": `d ∈ w ∧ ∃ z (x = (z, d) ∧ intRep(w, z, p, m))`. -/
def ratRepBF : Lset.BoundedFormula Empty 5 :=
  memBF 4 0 ⊓ ∃' (reindex isPairBF (Fin.rev ∘ ![2, 0, 5]) ⊓
    reindex intRepBF (Fin.rev ∘ ![1, 0, 3, 4] ∘ Fin.rev))

/-- Raw meaning of `ratRepBF` (any transitive `N`). -/
def RatRepRaw (N w x p m d : ZFSet.{0}) : Prop :=
  d ∈ w ∧ ∃ z ∈ N, x = ZFSet.pair z d ∧ IntRepRaw N w z p m

theorem defBy_ratRepBF (hN : N.IsTransitive) :
    DefBy N ratRepBF fun v ↦ RatRepRaw N (v 0) (v 1) (v 2) (v 3) (v 4) :=
  ((DefBy.mem 4 0).and ((DefBy.isPair hN 2 0 5).and
    ((defBy_intRepBF hN).subst ![1, 0, 3, 4])).ex).of_iff fun v _ ↦ by
      simp only [RatRepRaw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- `(i, j, e)` represents the rational `q` exactly as its code does: `i − j = q.num` and
`e = q.den`. -/
def RatRep (q : ℚ) (i j e : ℕ) : Prop :=
  (i : ℤ) - j = q.num ∧ e = q.den

theorem ratZ_eq_pair_iff {q : ℚ} {i j e : ℕ} :
    ratZ q = ZFSet.pair (intZ ((i : ℤ) - j)) (natZ e) ↔ RatRep q i j e := by
  rw [ratZ, ZFSet.pair_inj, intZ_injective.eq_iff, natZ_injective.eq_iff]
  exact ⟨fun h ↦ ⟨h.1.symm, h.2.symm⟩, fun h ↦ ⟨h.1.symm, h.2.symm⟩⟩

/-- A representative gives the value: `q = (i − j) / e`. -/
theorem RatRep.eq_div {q : ℚ} {i j e : ℕ} (h : RatRep q i j e) : q = ((i : ℚ) - j) / e := by
  nth_rewrite 1 [← Rat.num_div_den q]
  rw [← h.1, h.2]
  push_cast
  rfl

theorem RatRep.den_pos {q : ℚ} {i j e : ℕ} (h : RatRep q i j e) : (0 : ℚ) < e := by
  rw [h.2]; exact_mod_cast q.den_pos

theorem exists_ratRep (q : ℚ) : ∃ i j e : ℕ, RatRep q i j e := by
  obtain ⟨i, j, h⟩ := exists_intRep q.num
  exact ⟨i, j, q.den, h.symm, rfl⟩

/-- **Rational representatives on `ω`**. -/
theorem ratRepRaw_omega_iff (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N)
    {x p m d : ZFSet.{0}} :
    RatRepRaw N ZFSet.omega x p m d ↔ ∃ i j e : ℕ, p = natZ i ∧ m = natZ j ∧ d = natZ e ∧
      x = ZFSet.pair (intZ ((i : ℤ) - j)) (natZ e) := by
  constructor
  · rintro ⟨hd, z, -, rfl, hz⟩
    obtain ⟨e, rfl⟩ := mem_omega_iff.1 hd
    obtain ⟨i, j, rfl, rfl, rfl⟩ := (intRepRaw_omega_iff hN hω hI).1 hz
    exact ⟨i, j, e, rfl, rfl, rfl, rfl⟩
  · rintro ⟨i, j, e, rfl, rfl, rfl, rfl⟩
    exact ⟨natZ_mem_omega e, _, intZ_mem_of_insertClosed hI (empty_mem_of_omega_mem hN hω) _,
      rfl, (intRepRaw_omega_iff hN hω hI).2 ⟨i, j, rfl, rfl, rfl⟩⟩

/-- **Representatives of a rational code** on `ω`: exactly the `RatRep` triples. -/
theorem ratRepRaw_ratZ_iff (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N)
    {q : ℚ} {p m d : ZFSet.{0}} :
    RatRepRaw N ZFSet.omega (ratZ q) p m d ↔
      ∃ i j e : ℕ, p = natZ i ∧ m = natZ j ∧ d = natZ e ∧ RatRep q i j e := by
  simp only [ratRepRaw_omega_iff hN hω hI, ratZ_eq_pair_iff]

/-- **Meaning of `ratRepBF`** under (T) and the guard `w = ω`. -/
theorem defByOn_ratRepBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega) ratRepBF fun v ↦
      ∃ i j e : ℕ, v 2 = natZ i ∧ v 3 = natZ j ∧ v 4 = natZ e ∧
        v 1 = ZFSet.pair (intZ ((i : ℤ) - j)) (natZ e) :=
  ((defBy_ratRepBF hN).defByOn _).of_iff fun v _ hC ↦ by
    rw [hC]; exact ratRepRaw_omega_iff hN hω hI

/-! ### Coprimality -/

/-- **Coprimality**, variables `(w, p, m, d)`: "the only common divisor of `|p − m|` and `d` is
`1`": `∀ k ∀ a ∀ b ∀ t ((natMul(w, k, a, t) ∧ (natAdd(w, m, t, p) ∨ natAdd(w, p, t, m)) ∧
natMul(w, k, b, d)) → k = natZ 1)`, i.e. whenever `|p − m| = k·a` and `d = k·b`, then `k = 1`. -/
def coprimeBF : Lset.BoundedFormula Empty 4 :=
  ∀' ∀' ∀' ∀' ((reindex natMulBF (Fin.rev ∘ ![4, 3, 2, 0] ∘ Fin.rev) ⊓
    ((reindex natAddBF (Fin.rev ∘ ![4, 6, 0, 5] ∘ Fin.rev) ⊔
      reindex natAddBF (Fin.rev ∘ ![4, 5, 0, 6] ∘ Fin.rev)) ⊓
      reindex natMulBF (Fin.rev ∘ ![4, 3, 1, 7] ∘ Fin.rev))).imp
    (reindex (isNatBF 1) (Fin.rev ∘ ![3])))

/-- Raw meaning of `coprimeBF` (any transitive `N`). -/
def CoprimeRaw (N w p m d : ZFSet.{0}) : Prop :=
  ∀ k ∈ N, ∀ a ∈ N, ∀ b ∈ N, ∀ t ∈ N, NatMulRaw N w k a t ∧
    (NatAddRaw N w m t p ∨ NatAddRaw N w p t m) ∧ NatMulRaw N w k b d → k = natZ 1

theorem defBy_coprimeBF (hN : N.IsTransitive) :
    DefBy N coprimeBF fun v ↦ CoprimeRaw N (v 0) (v 1) (v 2) (v 3) :=
  ((((defBy_natMulBF hN).subst ![4, 3, 2, 0]).and ((((defBy_natAddBF hN).subst ![4, 6, 0, 5]).or
    ((defBy_natAddBF hN).subst ![4, 5, 0, 6])).and ((defBy_natMulBF hN).subst ![4, 3, 1, 7]))).imp
    (DefBy.isNat hN 1 3)).all.all.all.all.of_iff fun v _ ↦ by
      simp only [CoprimeRaw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- Coprimality of `|i − j|` and `e` through cofactors, the form `coprimeBF` states. -/
theorem coprime_iff_forall (i j e : ℕ) :
    Nat.Coprime ((i : ℤ) - j).natAbs e ↔
      ∀ k a b : ℕ, (i = j + k * a ∨ j = i + k * a) → e = k * b → k = 1 := by
  set n := ((i : ℤ) - j).natAbs with hn
  constructor
  · intro hc k a b h1 h2
    have hkn : k ∣ n := ⟨a, by omega⟩
    exact Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hkn ⟨b, h2⟩)
  · intro H
    have h1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left n e)
    have h2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right n e)
    exact H (Nat.gcd n e) (n / Nat.gcd n e) (e / Nat.gcd n e) (by omega) h2.symm

/-- **Coprimality on `ω`**, at natural values. -/
theorem coprimeRaw_omega_iff (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N)
    (i j e : ℕ) :
    CoprimeRaw N ZFSet.omega (natZ i) (natZ j) (natZ e) ↔
      Nat.Coprime ((i : ℤ) - j).natAbs e := by
  have hnat := natZ_mem_of_insertClosed hI (empty_mem_of_omega_mem hN hω)
  have hadd := @natAddRaw_omega_iff N hN hω hI
  have hmul := @natMulRaw_omega_iff N hN hω hI
  rw [coprime_iff_forall]
  constructor
  · intro H k a b h1 h2
    refine natZ_injective (H _ (hnat k) _ (hnat a) _ (hnat b) _ (hnat (k * a))
      ⟨hmul.2 ⟨_, _, _, rfl, rfl, rfl, rfl⟩, ?_, hmul.2 ⟨_, _, _, rfl, rfl, rfl, h2⟩⟩)
    rcases h1 with h1 | h1
    · exact Or.inl (hadd.2 ⟨_, _, _, rfl, rfl, rfl, h1⟩)
    · exact Or.inr (hadd.2 ⟨_, _, _, rfl, rfl, rfl, h1⟩)
  · rintro H k - a - b - t - ⟨hka, h1, hkb⟩
    obtain ⟨k', a', l, rfl, rfl, rfl, rfl⟩ := hmul.1 hka
    obtain ⟨k'', b', e', hk, rfl, he, rfl⟩ := hmul.1 hkb
    rw [← natZ_injective hk] at he
    rw [H k' a' b' ?_ (natZ_injective he)]
    rcases h1 with h1 | h1
    · obtain ⟨j', t', i', hj, ht, hi, rfl⟩ := hadd.1 h1
      rw [natZ_injective hj, natZ_injective hi, ← natZ_injective ht]
      exact Or.inl (Nat.add_comm _ _ ▸ rfl)
    · obtain ⟨i', t', j', hi, ht, hj, rfl⟩ := hadd.1 h1
      rw [natZ_injective hj, natZ_injective hi, ← natZ_injective ht]
      exact Or.inr rfl

/-! ### Rational codes -/

/-- **Rational code**, variables `(w, x)`: "`x` is a rational code (a reduced fraction)":
`∃ p ∃ m ∃ d (ratRep(w, x, p, m, d) ∧ d ≠ ∅ ∧ coprime(w, p, m, d))`, i.e. `x = (z, d)` with `z`
coding `p − m`, `d` a nonzero natural, and `|p − m|`, `d` coprime. -/
def isRatBF : Lset.BoundedFormula Empty 2 :=
  ∃' ∃' ∃' (reindex ratRepBF (Fin.rev ∘ ![3, 4, 2, 1, 0] ∘ Fin.rev) ⊓
    (∼(reindex isEmptyBF (Fin.rev ∘ ![0])) ⊓ reindex coprimeBF (Fin.rev ∘ ![3, 2, 1, 0] ∘ Fin.rev)))

/-- Raw meaning of `isRatBF` (any transitive `N`). -/
def IsRatRaw (N w x : ZFSet.{0}) : Prop :=
  ∃ p ∈ N, ∃ m ∈ N, ∃ d ∈ N, RatRepRaw N w x p m d ∧ ¬ d = ∅ ∧ CoprimeRaw N w p m d

theorem defBy_isRatBF (hN : N.IsTransitive) :
    DefBy N isRatBF fun v ↦ IsRatRaw N (v 0) (v 1) :=
  (((defBy_ratRepBF hN).subst ![3, 4, 2, 1, 0]).and ((DefBy.isEmpty hN 0).not.and
    ((defBy_coprimeBF hN).subst ![3, 2, 1, 0]))).ex.ex.ex.of_iff fun v _ ↦ by
      simp only [IsRatRaw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

theorem natZ_eq_empty_iff {e : ℕ} : natZ e = ∅ ↔ e = 0 :=
  natZ_injective.eq_iff (b := 0)

/-- **Rational codes on `ω` are exactly the range of `ratZ`.** -/
theorem isRatRaw_omega_iff (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N)
    {x : ZFSet.{0}} : IsRatRaw N ZFSet.omega x ↔ ∃ q : ℚ, x = ratZ q := by
  have hnat := natZ_mem_of_insertClosed hI (empty_mem_of_omega_mem hN hω)
  constructor
  · rintro ⟨p, -, m, -, d, -, hr, hd, hc⟩
    obtain ⟨i, j, e, rfl, rfl, rfl, rfl⟩ := (ratRepRaw_omega_iff hN hω hI).1 hr
    rw [natZ_eq_empty_iff] at hd
    exact ⟨⟨(i : ℤ) - j, e, hd, (coprimeRaw_omega_iff hN hω hI i j e).1 hc⟩, rfl⟩
  · rintro ⟨q, rfl⟩
    obtain ⟨i, j, e, hq⟩ := exists_ratRep q
    refine ⟨_, hnat i, _, hnat j, _, hnat e, (ratRepRaw_ratZ_iff hN hω hI).2
      ⟨i, j, e, rfl, rfl, rfl, hq⟩, ?_, ?_⟩
    · rw [natZ_eq_empty_iff, hq.2]; exact q.den_nz
    · rw [coprimeRaw_omega_iff hN hω hI, hq.1, hq.2]; exact q.reduced

/-- **Meaning of `isRatBF`** under (T) and the guard `w = ω`: `x` is in the range of `ratZ`. -/
theorem defByOn_isRatBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega) isRatBF fun v ↦ ∃ q : ℚ, v 1 = ratZ q :=
  ((defBy_isRatBF hN).defByOn _).of_iff fun v _ hC ↦ by
    rw [hC]; exact isRatRaw_omega_iff hN hω hI

/-! ### Constants -/

/-- **Natural rational constant** `c`, variables `(x)`: `∃ z ∃ d ∃ s ∃ n (x = (z, d) ∧
d = natZ 1 ∧ z = (s, n) ∧ s = natZ 0 ∧ n = natZ c)`, i.e. `x = ratZ c` (used for `c = 0, 1`;
`ratZ 0 = ((0, 0), 1)`, `ratZ 1 = ((0, 1), 1)`). -/
def isRatConstBF (c : ℕ) : Lset.BoundedFormula Empty 1 :=
  ∃' ∃' ∃' ∃' (reindex isPairBF (Fin.rev ∘ ![4, 3, 2]) ⊓ (reindex (isNatBF 1) (Fin.rev ∘ ![2]) ⊓
    (reindex isPairBF (Fin.rev ∘ ![3, 1, 0]) ⊓ (reindex (isNatBF 0) (Fin.rev ∘ ![1]) ⊓
      reindex (isNatBF c) (Fin.rev ∘ ![0])))))

theorem ratZ_natCast (c : ℕ) :
    ratZ (c : ℚ) = ZFSet.pair (ZFSet.pair (natZ 0) (natZ c)) (natZ 1) := by
  rw [ratZ, Rat.num_natCast, Rat.den_natCast]
  rfl

/-- **Meaning of `isRatConstBF c`** (for transitive `N` with `ω ∈ N`, `InsertClosed N`; no
guard): `x = ratZ c`. -/
theorem defBy_isRatConstBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N)
    (c : ℕ) : DefBy N (isRatConstBF c) fun v ↦ v 0 = ratZ (c : ℚ) := by
  have hnat := natZ_mem_of_insertClosed hI (empty_mem_of_omega_mem hN hω)
  refine ((DefBy.isPair hN 4 3 2).and ((DefBy.isNat hN 1 2).and ((DefBy.isPair hN 3 1 0).and
    ((DefBy.isNat hN 0 1).and (DefBy.isNat hN c 0))))).ex.ex.ex.ex.of_iff fun v _ ↦ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ratZ_natCast]
  constructor
  · rintro ⟨z, -, d, -, s, -, n, -, h, rfl, rfl, rfl, rfl⟩
    exact h
  · intro h
    exact ⟨_, intZ_mem_of_insertClosed hI (empty_mem_of_omega_mem hN hω) (c : ℤ), _, hnat 1, _,
      hnat 0, _, hnat c, h, rfl, rfl, rfl, rfl⟩

attribute [irreducible] isRatBF

end OnbCohen.Hilbert
