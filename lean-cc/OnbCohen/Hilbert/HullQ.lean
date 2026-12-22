import OnbCohen.Definable
import OnbCohen.Hilbert.HullFormulas

/-!
# Decoding `memHullQ`: chains of partial sums ↔ rational convex hulls (Stage 4, Push 25)

For `IsIPS N h`, a set `L` and `x ∈ X`:

`(∃ n, ∃ g ∈ N, ChainOK h L g ∧ ∃ w, (n + 1, w) ∈ g ∧ w ∈ X ∧ x = (1/(n+1)) · w)`
`↔ j x ∈ hullQ (j '' (L ∩ X))` (`memHull_iff`).

* `→`: a backward-closed chain gives `w = y₀ + … + yₙ` with `yᵢ ∈ L ∩ X`
  (`ChainOK.decode`), so `j x` is the average, weights `1/(n+1)`.
* `←`: clear denominators (`exists_common_den`), repeat each `yᵢ` `mᵢ` times, and put the
  partial sums into the finite set `chainSet` (`∈ N` by `InsertClosed N`, `chainSet_mem`).
  **This is the one place where the decoding needs a closure property of `N`.**
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen

variable {N h : ZFSet.{0}}

/-! ### Decoding a chain -/

theorem ChainOK.decode (hh : IsIPS N h) {L g : ZFSet.{0}} (hc : ChainOK h L g) :
    ∀ (k : ℕ) (v : ZFSet.{0}), ZFSet.pair (natZ k) v ∈ g →
      ∃ hvX : v ∈ ipsX h, ∃ ys : ℕ → Vec h, (∀ i < k, (ys i).1 ∈ L) ∧
        embed hh ⟨v, hvX⟩ = ∑ i ∈ Finset.range k, embed hh (ys i) := by
  intro k
  induction k with
  | zero =>
    intro v hv
    obtain ⟨hvX, hz, -⟩ := hc 0 v hv
    obtain rfl := hz rfl
    exact ⟨hvX, fun _ ↦ ⟨_, hvX⟩, fun i hi ↦ absurd hi (Nat.not_lt_zero i),
      by simpa using embed_vzero hh⟩
  | succ k ih =>
    intro v hv
    obtain ⟨hvX, -, hs⟩ := hc (k + 1) v hv
    obtain ⟨u, hu, huX, y, hyL, hyX, rfl⟩ := hs k rfl
    obtain ⟨_, ys, hys, hsum⟩ := ih u hu
    classical
    refine ⟨hvX, fun i ↦ if i < k then ys i else ⟨y, hyX⟩, fun i hi ↦ ?_, ?_⟩
    · by_cases hik : i < k
      · simpa [hik] using hys i hik
      · simpa [hik] using hyL
    · rw [Finset.sum_range_succ]
      simp only [lt_irrefl, ite_false]
      rw [Finset.sum_congr rfl (g := fun i ↦ embed hh (ys i))
        fun i hi ↦ by simp [Finset.mem_range.1 hi], ← hsum]
      exact embed_vadd hh ⟨u, huX⟩ ⟨y, hyX⟩

/-! ### Building a chain -/

/-- Partial sums `0, z₀, z₀ + z₁, …` computed with `N`'s addition. -/
noncomputable def partSum (zs : ℕ → Vec h) : ℕ → ZFSet.{0}
  | 0 => vzero h
  | k + 1 => vadd h (partSum zs k) (zs k).1

theorem partSum_mem (hh : IsIPS N h) (zs : ℕ → Vec h) : ∀ k, partSum zs k ∈ ipsX h
  | 0 => hh.vzero_mem
  | k + 1 => hh.vadd_mem (partSum_mem hh zs k) (zs k).2

theorem embed_partSum (hh : IsIPS N h) (zs : ℕ → Vec h) : ∀ k,
    embed hh ⟨partSum zs k, partSum_mem hh zs k⟩ = ∑ i ∈ Finset.range k, embed hh (zs i)
  | 0 => by simpa [partSum] using embed_vzero hh
  | k + 1 => by
    rw [Finset.sum_range_succ, ← embed_partSum hh zs k]
    exact embed_vadd hh ⟨partSum zs k, partSum_mem hh zs k⟩ (zs k)

/-- The finite chain `{(natZ k, partSum zs k) : k ≤ D}`. -/
noncomputable def chainSet (zs : ℕ → Vec h) : ℕ → ZFSet.{0}
  | 0 => {ZFSet.pair (natZ 0) (partSum zs 0)}
  | D + 1 => insert (ZFSet.pair (natZ (D + 1)) (partSum zs (D + 1))) (chainSet zs D)

theorem mem_chainSet (zs : ℕ → Vec h) {z : ZFSet.{0}} : ∀ D,
    z ∈ chainSet zs D ↔ ∃ k ≤ D, z = ZFSet.pair (natZ k) (partSum zs k)
  | 0 => by simp [chainSet]
  | D + 1 => by
    rw [chainSet, ZFSet.mem_insert_iff, mem_chainSet zs D]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨D + 1, le_refl _, rfl⟩
      · exact ⟨k, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.lt_or_ge k (D + 1) with hlt | hge
      · exact Or.inr ⟨k, by omega, rfl⟩
      · obtain rfl : k = D + 1 := by omega
        exact Or.inl rfl

theorem natZ_mem_of_insertClosed (hI : InsertClosed N) (h0 : (∅ : ZFSet.{0}) ∈ N) :
    ∀ k, natZ k ∈ N
  | 0 => h0
  | k + 1 => hI _ (natZ_mem_of_insertClosed hI h0 k) _ (natZ_mem_of_insertClosed hI h0 k)

theorem chainSet_mem (hh : IsIPS N h) (hN : N.IsTransitive) (hI : InsertClosed N)
    (h0 : (∅ : ZFSet.{0}) ∈ N) (zs : ℕ → Vec h) : ∀ D, chainSet zs D ∈ N := by
  have hp : ∀ k, ZFSet.pair (natZ k) (partSum zs k) ∈ N := fun k ↦
    hI.pair_mem h0 (natZ_mem_of_insertClosed hI h0 k)
      (hh.mem_N_of_mem_ipsX hN (partSum_mem hh zs k))
  intro D
  induction D with
  | zero =>
    change insert _ ∅ ∈ N
    exact hI _ (hp 0) _ h0
  | succ D ih => exact hI _ (hp (D + 1)) _ ih

theorem chainOK_chainSet (hh : IsIPS N h) {L : ZFSet.{0}} (zs : ℕ → Vec h) (D : ℕ)
    (hzs : ∀ i < D, (zs i).1 ∈ L) : ChainOK h L (chainSet zs D) := by
  intro k v hv
  obtain ⟨k', hk', heq⟩ := (mem_chainSet zs D).1 hv
  obtain ⟨h1, rfl⟩ := ZFSet.pair_inj.1 heq
  obtain rfl := natZ_injective h1
  refine ⟨partSum_mem hh zs k, fun hk ↦ by subst hk; rfl, fun j hj ↦ ?_⟩
  subst hj
  exact ⟨partSum zs j, (mem_chainSet zs D).2 ⟨j, by omega, rfl⟩, partSum_mem hh zs j,
    (zs j).1, hzs j (by omega), (zs j).2, rfl⟩

/-! ### Clearing denominators -/

theorem exists_common_den {n : ℕ} (w : Fin n → ℚ) (hw : ∀ i, 0 ≤ w i) :
    ∃ D : ℕ, 0 < D ∧ ∃ m : Fin n → ℕ, ∀ i, (m i : ℚ) = w i * D := by
  refine ⟨∏ i, (w i).den, Finset.prod_pos fun i _ ↦ (w i).den_pos, ?_⟩
  have hdvd : ∀ i, (w i).den ∣ ∏ j, (w j).den := fun i ↦
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose e he using hdvd
  refine ⟨fun i ↦ (w i).num.toNat * e i, fun i ↦ ?_⟩
  have hnum : (((w i).num.toNat : ℤ) : ℚ) = ((w i).num : ℚ) := by
    rw [Int.toNat_of_nonneg (Rat.num_nonneg.2 (hw i))]
  rw [he i]
  push_cast
  rw [← Int.cast_natCast, hnum, ← mul_assoc, Rat.mul_den_eq_num]

theorem sum_range_getD {M : Type*} [AddCommMonoid M] {α : Type*} (f : α → M) (d : α) :
    ∀ l : List α, ∑ k ∈ Finset.range l.length, f (l.getD k d) = (l.map f).sum
  | [] => by simp
  | a :: t => by
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons,
      ← sum_range_getD f d t]
    simp [add_comm]

/-! ### The main equivalence -/

/-- **Decoding `memHullQ`.** -/
theorem memHull_iff (hh : IsIPS N h) (hN : N.IsTransitive) (hI : InsertClosed N)
    (h0 : (∅ : ZFSet.{0}) ∈ N)
    {x L : ZFSet.{0}} (hxX : x ∈ ipsX h) :
    (∃ n : ℕ, ∃ g ∈ N, ChainOK h L g ∧ ∃ w, ZFSet.pair (natZ (n + 1)) w ∈ g ∧
        w ∈ ipsX h ∧ x = vsmul h (cpxRatCut (invQ n) 0) w) ↔
      embed hh ⟨x, hxX⟩ ∈ hullQ (embed hh '' {y : Vec h | y.1 ∈ L}) := by
  have hc : ∀ n : ℕ, cpxRatCut (invQ n) 0 ∈ CN N := fun n ↦ hh.has_gaussRat.mem_CN _ _
  have hsm : ∀ (n : ℕ) (w : Vec h), embed hh ⟨vsmul h (cpxRatCut (invQ n) 0) w.1,
      hh.vsmul_mem (hc n) w.2⟩ = ((invQ n : ℚ) : ℂ) • embed hh w := fun n w ↦ by
    rw [embed_vsmul hh (hc n) w, decC_cpxRatCut]; simp
  constructor
  · rintro ⟨n, g, -, hg, w, hw, hwX, rfl⟩
    obtain ⟨_, ys, hys, hsum⟩ := hg.decode hh (n + 1) w hw
    refine ⟨n + 1, fun _ ↦ invQ n, fun i ↦ embed hh (ys i), fun _ ↦ le_of_lt (invQ_pos n),
      ?_, fun i ↦ ⟨ys i, hys i i.2, rfl⟩, ?_⟩
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, invQ]
      push_cast
      field_simp
    · rw [hsm n ⟨w, hwX⟩, hsum, ← Finset.smul_sum,
        Fin.sum_univ_eq_sum_range (fun i ↦ embed hh (ys i)) (n + 1)]
  · rintro ⟨n, w, y, hw0, hw1, hyS, hx⟩
    choose yh hyh using hyS
    obtain ⟨D, hD, m, hm⟩ := exists_common_den w hw0
    let d : Vec h := ⟨vzero h, hh.vzero_mem⟩
    let l : List (Vec h) := (List.ofFn fun i ↦ List.replicate (m i) (yh i)).flatten
    have hlen : l.length = D := by
      have h1 : l.length = ∑ i, m i := by
        simp [l, List.length_flatten, List.map_ofFn, List.sum_ofFn]
      have h2 : ((∑ i, m i : ℕ) : ℚ) = D := by
        push_cast; simp only [hm, ← Finset.sum_mul, hw1, one_mul]
      rw [h1]; exact_mod_cast h2
    let zs : ℕ → Vec h := fun k ↦ l.getD k d
    have hzs : ∀ i < D, (zs i).1 ∈ L := by
      intro i hi
      have hmem : zs i ∈ l := by
        simp only [zs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ hi),
          Option.getD_some]
        exact List.getElem_mem _
      obtain ⟨l', hl', hzl⟩ := List.mem_flatten.1 hmem
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hl'
      rw [List.eq_of_mem_replicate hzl]
      exact (hyh j).1
    obtain ⟨n₀, rfl⟩ : ∃ n₀, D = n₀ + 1 := ⟨D - 1, by omega⟩
    have hsumz : ∑ k ∈ Finset.range (n₀ + 1), embed hh (zs k) =
        ∑ i, (m i : ℂ) • embed hh (yh i) := by
      rw [← hlen, sum_range_getD (embed hh) d l]
      simp only [l, List.map_flatten, List.sum_flatten, List.map_ofFn, Function.comp_def,
        List.map_replicate, List.sum_replicate, List.sum_ofFn, Nat.cast_smul_eq_nsmul]
    refine ⟨n₀, chainSet zs (n₀ + 1), chainSet_mem hh hN hI h0 zs _,
      chainOK_chainSet hh zs _ hzs, partSum zs (n₀ + 1),
      (mem_chainSet zs _).2 ⟨n₀ + 1, le_refl _, rfl⟩, partSum_mem hh zs _, ?_⟩
    have heq : embed hh ⟨x, hxX⟩ = embed hh ⟨vsmul h (cpxRatCut (invQ n₀) 0)
        (partSum zs (n₀ + 1)), hh.vsmul_mem (hc n₀) (partSum_mem hh zs _)⟩ := by
      rw [hsm n₀ ⟨_, partSum_mem hh zs _⟩, embed_partSum hh zs, hsumz, hx, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← (hyh i).2, smul_smul]
      congr 1
      have hmi := hm i
      have hD' : ((n₀ + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      have : w i = (m i : ℚ) * invQ n₀ := by
        rw [hmi, invQ]; push_cast; field_simp
      rw [this]; push_cast; ring
    exact congrArg Subtype.val ((embed_injective hh) heq)

end OnbCohen.Hilbert
