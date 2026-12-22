import OnbCohen.Hilbert.Codes

/-!
# Arithmetic on rational lower bounds (Stage 4, Push 34)

The cut arithmetic from Push 30b works with any relation that reads as the corresponding
rational inequality. The proofs need neither the seeded arithmetic relations nor a set of
all rationals in the model. For multiplication, the same argument treats both signs: a
scaled product is linear in each coordinate separately, and continuity supplies a small
rectangle whose corners all satisfy the strict inequality.
-/

namespace OnbCohen.Hilbert

/-- A rational is below a sum iff it is below a sum of rational lower bounds. -/
theorem rat_lt_add_iff (q : ℚ) (x y : ℝ) :
    (q : ℝ) < x + y ↔ ∃ a b : ℚ, (a : ℝ) < x ∧ (b : ℝ) < y ∧ q < a + b := by
  constructor
  · intro h
    obtain ⟨a, hqa, hax⟩ := exists_rat_btwn (show (q : ℝ) - y < x by linarith)
    obtain ⟨b, hqb, hby⟩ := exists_rat_btwn (show (q : ℝ) - a < y by linarith)
    have hsum : (q : ℝ) < (a : ℝ) + (b : ℝ) := by linarith
    exact ⟨a, b, hax, hby, by exact_mod_cast hsum⟩
  · rintro ⟨a, b, ha, hb, hq⟩
    have hsum : (q : ℝ) < (a : ℝ) + (b : ℝ) := by exact_mod_cast hq
    linarith

/-- A rational is below a negative iff it is below the negative of some rational upper bound. -/
theorem rat_lt_neg_iff (q : ℚ) (x : ℝ) :
    (q : ℝ) < -x ↔ ∃ b : ℚ, x ≤ (b : ℝ) ∧ q < -b := by
  constructor
  · intro h
    obtain ⟨b, hxb, hbq⟩ := exists_rat_btwn (show x < -(q : ℝ) by linarith)
    have hneg : (q : ℝ) < -(b : ℝ) := by linarith
    exact ⟨b, hxb.le, by exact_mod_cast hneg⟩
  · rintro ⟨b, hb, hq⟩
    have hneg : (q : ℝ) < -(b : ℝ) := by exact_mod_cast hq
    linarith

private theorem lt_mul_of_endpoints {q k a x b : ℝ} (ha : a ≤ x) (hb : x ≤ b)
    (h₁ : q < k * a) (h₂ : q < k * b) : q < k * x := by
  rcases le_total 0 k with hk | hk
  · exact h₁.trans_le (mul_le_mul_of_nonneg_left ha hk)
  · exact h₂.trans_le (mul_le_mul_of_nonpos_left hb hk)

/-- Four rational corners suffice for a lower bound of a scaled product, including both signs. -/
theorem rat_lt_scaled_mul_iff (q s : ℚ) (x y : ℝ) :
    (q : ℝ) < (s : ℝ) * (x * y) ↔
      ∃ a₁ a₂ b₁ b₂ : ℚ, (a₁ : ℝ) < x ∧ x ≤ (a₂ : ℝ) ∧
        (b₁ : ℝ) < y ∧ y ≤ (b₂ : ℝ) ∧ q < s * (a₁ * b₁) ∧ q < s * (a₁ * b₂) ∧
        q < s * (a₂ * b₁) ∧ q < s * (a₂ * b₂) := by
  constructor
  · intro h
    let f : ℝ × ℝ → ℝ := fun z ↦ (s : ℝ) * (z.1 * z.2)
    have hf : Continuous f := continuous_const.mul (continuous_fst.mul continuous_snd)
    have hfxy : ContinuousAt f (x, y) := hf.continuousAt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.1 hfxy
      (f (x, y) - (q : ℝ)) (sub_pos.2 h)
    have hcorner (a b : ℚ) (ha : |(a : ℝ) - x| < δ) (hb : |(b : ℝ) - y| < δ) :
        q < s * (a * b) := by
      have hd : dist ((a : ℝ), (b : ℝ)) (x, y) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨by simpa only [Real.dist_eq] using ha, by simpa only [Real.dist_eq] using hb⟩
      have hab : |f ((a : ℝ), (b : ℝ)) - f (x, y)| < f (x, y) - (q : ℝ) := by
        simpa only [Real.dist_eq] using hball hd
      have hlt : (q : ℝ) < f ((a : ℝ), (b : ℝ)) := by linarith [(abs_lt.1 hab).1]
      change (q : ℝ) < (s : ℝ) * ((a : ℝ) * (b : ℝ)) at hlt
      exact_mod_cast hlt
    obtain ⟨a₁, ha₁, ha₁x⟩ := exists_rat_btwn (show x - δ < x by linarith)
    obtain ⟨a₂, hxa₂, ha₂⟩ := exists_rat_btwn (show x < x + δ by linarith)
    obtain ⟨b₁, hb₁, hb₁y⟩ := exists_rat_btwn (show y - δ < y by linarith)
    obtain ⟨b₂, hyb₂, hb₂⟩ := exists_rat_btwn (show y < y + δ by linarith)
    have ha₁d : |(a₁ : ℝ) - x| < δ := abs_lt.2 ⟨by linarith, by linarith⟩
    have ha₂d : |(a₂ : ℝ) - x| < δ := abs_lt.2 ⟨by linarith, by linarith⟩
    have hb₁d : |(b₁ : ℝ) - y| < δ := abs_lt.2 ⟨by linarith, by linarith⟩
    have hb₂d : |(b₂ : ℝ) - y| < δ := abs_lt.2 ⟨by linarith, by linarith⟩
    exact ⟨a₁, a₂, b₁, b₂, ha₁x, hxa₂.le, hb₁y, hyb₂.le,
      hcorner a₁ b₁ ha₁d hb₁d, hcorner a₁ b₂ ha₁d hb₂d,
      hcorner a₂ b₁ ha₂d hb₁d, hcorner a₂ b₂ ha₂d hb₂d⟩
  · rintro ⟨a₁, a₂, b₁, b₂, ha₁, ha₂, hb₁, hb₂, h11, h12, h21, h22⟩
    have cast_lt (a b : ℚ) (h : q < s * (a * b)) :
        (q : ℝ) < ((s : ℝ) * (a : ℝ)) * (b : ℝ) := by
      rw [mul_assoc]
      exact_mod_cast h
    have h₁ := lt_mul_of_endpoints hb₁.le hb₂ (cast_lt a₁ b₁ h11) (cast_lt a₁ b₂ h12)
    have h₂ := lt_mul_of_endpoints hb₁.le hb₂ (cast_lt a₂ b₁ h21) (cast_lt a₂ b₂ h22)
    rw [mul_assoc, mul_comm (a₁ : ℝ) y, ← mul_assoc] at h₁
    rw [mul_assoc, mul_comm (a₂ : ℝ) y, ← mul_assoc] at h₂
    simpa only [mul_assoc, mul_comm y x] using lt_mul_of_endpoints ha₁.le ha₂ h₁ h₂

section Codes

variable {N u v q : ZFSet.{0}}
variable (hrat : ∀ t : ℚ, ratZ t ∈ N)
include hrat

/-- Abstract coded addition below a rational bound. -/
theorem cutAddRel_iff {R : ZFSet.{0} → ZFSet.{0} → ZFSet.{0} → Prop}
    (hR : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N,
      R a b c ↔ ∃ a' b' c' : ℚ, a = ratZ a' ∧ b = ratZ b' ∧ c = ratZ c' ∧ c' < a' + b')
    (hu : IsCut N u) (hv : IsCut N v) (hq : q ∈ N) :
    (∃ a ∈ N, ∃ b ∈ N, a ∈ u ∧ b ∈ v ∧ R a b q) ↔
      ∃ t : ℚ, q = ratZ t ∧ (t : ℝ) < dec u + dec v := by
  constructor
  · rintro ⟨a, ha, b, hb, hau, hbv, hab⟩
    obtain ⟨a', b', t, rfl, rfl, rfl, ht⟩ := (hR a ha b hb q hq).1 hab
    exact ⟨t, rfl, (rat_lt_add_iff t _ _).2 ⟨a', b',
      (ratZ_mem_iff_lt_dec hu a').1 hau, (ratZ_mem_iff_lt_dec hv b').1 hbv, ht⟩⟩
  · rintro ⟨t, rfl, ht⟩
    obtain ⟨a, b, ha, hb, hab⟩ := (rat_lt_add_iff t _ _).1 ht
    exact ⟨ratZ a, hrat a, ratZ b, hrat b,
      (ratZ_mem_iff_lt_dec hu a).2 ha, (ratZ_mem_iff_lt_dec hv b).2 hb,
      (hR _ (hrat a) _ (hrat b) _ hq).2 ⟨a, b, t, rfl, rfl, rfl, hab⟩⟩

/-- Abstract coded negation below a rational bound. -/
theorem cutNegRel_iff {R : ZFSet.{0} → ZFSet.{0} → Prop}
    (hR : ∀ b ∈ N, ∀ c ∈ N, R b c ↔ ∃ b' c' : ℚ, b = ratZ b' ∧ c = ratZ c' ∧ c' < -b')
    (hv : IsCut N v) (hq : q ∈ N) :
    (∃ b ∈ N, b ∉ v ∧ R b q) ↔ ∃ t : ℚ, q = ratZ t ∧ (t : ℝ) < -dec v := by
  constructor
  · rintro ⟨b, hb, hbv, hrel⟩
    obtain ⟨b', t, rfl, rfl, ht⟩ := (hR b hb q hq).1 hrel
    exact ⟨t, rfl, (rat_lt_neg_iff t _).2 ⟨b', (dec_le_iff hv b').2 hbv, ht⟩⟩
  · rintro ⟨t, rfl, ht⟩
    obtain ⟨b, hb, hlt⟩ := (rat_lt_neg_iff t _).1 ht
    exact ⟨ratZ b, hrat b, (dec_le_iff hv b).1 hb, (hR _ (hrat b) _ hq).2 ⟨b, t, rfl, rfl, hlt⟩⟩

/-- Abstract four-corner test for a scaled product, normally scaled by one or negative one. -/
theorem cutScaledMulRel_iff {s : ℚ} {R : ZFSet.{0} → ZFSet.{0} → ZFSet.{0} → Prop}
    (hR : ∀ a ∈ N, ∀ b ∈ N, ∀ c ∈ N,
      R a b c ↔ ∃ a' b' c' : ℚ, a = ratZ a' ∧ b = ratZ b' ∧ c = ratZ c' ∧
        c' < s * (a' * b'))
    (hu : IsCut N u) (hv : IsCut N v) (hq : q ∈ N) :
    (∃ a₁ ∈ N, ∃ a₂ ∈ N, ∃ b₁ ∈ N, ∃ b₂ ∈ N,
      a₁ ∈ u ∧ a₂ ∉ u ∧ b₁ ∈ v ∧ b₂ ∉ v ∧
        R a₁ b₁ q ∧ R a₁ b₂ q ∧ R a₂ b₁ q ∧ R a₂ b₂ q) ↔
      ∃ t : ℚ, q = ratZ t ∧ (t : ℝ) < (s : ℝ) * (dec u * dec v) := by
  have corner (a b t : ℚ) (hqt : q = ratZ t) :
      R (ratZ a) (ratZ b) q ↔ t < s * (a * b) := by
    rw [hR _ (hrat a) _ (hrat b) _ hq]
    constructor
    · rintro ⟨a', b', t', ea, eb, et, h⟩
      rwa [← ratZ_injective ea, ← ratZ_injective eb, ← ratZ_injective (hqt.symm.trans et)] at h
    · intro h
      exact ⟨a, b, t, rfl, rfl, hqt, h⟩
  constructor
  · rintro ⟨a₁, ha₁, a₂, ha₂, b₁, hb₁, b₂, hb₂, hau, ha'u, hbv, hb'v, h11, h12, h21, h22⟩
    obtain ⟨a, b, t, rfl, rfl, ht, hab⟩ := (hR _ ha₁ _ hb₁ _ hq).1 h11
    obtain ⟨a', b', _, rfl, rfl, _, _⟩ := (hR _ ha₂ _ hb₂ _ hq).1 h22
    exact ⟨t, ht, (rat_lt_scaled_mul_iff t s _ _).2 ⟨a, a', b, b',
      (ratZ_mem_iff_lt_dec hu a).1 hau, (dec_le_iff hu a').2 ha'u,
      (ratZ_mem_iff_lt_dec hv b).1 hbv, (dec_le_iff hv b').2 hb'v,
      hab, (corner a b' t ht).1 h12, (corner a' b t ht).1 h21, (corner a' b' t ht).1 h22⟩⟩
  · rintro ⟨t, ht, h⟩
    obtain ⟨a, a', b, b', ha, ha', hb, hb', h11, h12, h21, h22⟩ :=
      (rat_lt_scaled_mul_iff t s _ _).1 h
    exact ⟨ratZ a, hrat a, ratZ a', hrat a', ratZ b, hrat b, ratZ b', hrat b',
      (ratZ_mem_iff_lt_dec hu a).2 ha, (dec_le_iff hu a').1 ha',
      (ratZ_mem_iff_lt_dec hv b).2 hb, (dec_le_iff hv b').1 hb',
      (corner a b t ht).2 h11, (corner a b' t ht).2 h12,
      (corner a' b t ht).2 h21, (corner a' b' t ht).2 h22⟩

end Codes

end OnbCohen.Hilbert
