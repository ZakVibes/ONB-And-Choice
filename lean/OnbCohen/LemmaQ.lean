import OnbCohen.LemmaO

/-!
# Lemma Q (Stage 1, Push 7)

Lemma 5.2 (Lemma Q) of the note `onb-cohen.tex`, in two layers.

**Abstract layer** (`LemmaQ`, no forcing). `P : Finset ℕ → A` in a ring with
`hmul : P E * P F = P (E ∩ F)` for **all** `E, F` (commuting idempotents closed under meets).
* `R P E D = ∑_{T ⊆ D} (-1)^|T| P (E \ T)`, and `Q P E₀ E = R P E (E \ E₀)`, which is the paper's
  `Q_E = ∑_{E₀ ⊆ E'' ⊆ E} (-1)^{|E \ E''|} P_{E''}` (`Q_eq_sum_interval`).
* (a) product form one factor at a time (`R_insert_mul`, `Q_eq_mul_one_sub`), `Q_E` a star
  projection (`isStarProjection_Q`, needs every `P E` a star projection), `P_E Q_E = Q_E P_E = Q_E`,
  `P_{E∖{n}} Q_E = 0` for `n ∈ E \ E₀`; on a Hilbert space, the fixed points of `Q_E` are exactly
  `ran P_E ∩ ⋂_{n ∈ E \ E₀} ker P_{E∖{n}}` (`Q_apply_eq_self_iff`).
* (b) `P_E = ∑_{E₀ ⊆ E'' ⊆ E} Q_{E''}` (`P_eq_sum_Q`, `P_eq_sum_Q_interval`; purely combinatorial,
  no hypothesis on `P` at all).
* (c) `Q_E Q_{E'} = 0` for `E ≠ E'` both `⊇ E₀` (`Q_mul_Q_of_ne`), hence `⟪Q_E x, Q_{E'} y⟫ = 0`.
* (d) if `S` is dense in `ran P_E` then `cl Q_E[S] = ran Q_E` (`closure_Q_image`).

**Instance** (`SymmetricSystem`). `𝔖.P E` is `(𝔖.Lsub E _).starProjection` for `E₀ ⊆ E` and `0`
otherwise; with it Corollary CS (`corollaryCS_left`, needs `Dense a`) gives `hmul` for all `E, F`.
`𝔖.Q E` is `LemmaQ.Q 𝔖.P E₀ E`. The statements (a)–(d) and the dense-span step
`h = ∑_{E''} Q_{E''} h` (`eq_sum_Q_apply`) are restated in terms of `L_E`, `S_E`; also
`Q_apply_mem_S`: `Q_E` maps `S_E` into `S_E` (via `exists_proj`).
-/

namespace OnbCohen

namespace LemmaQ

open Finset

section Algebra

variable {A : Type*} [Ring A] (P : Finset ℕ → A)

/-- `R P E D = ∑_{T ⊆ D} (-1)^|T| P (E \ T)`. -/
def R (E D : Finset ℕ) : A := ∑ T ∈ D.powerset, ((-1 : ℤ) ^ T.card) • P (E \ T)

@[simp] lemma R_empty (E : Finset ℕ) : R P E ∅ = P E := by simp [R]

lemma R_insert {E D : Finset ℕ} {m : ℕ} (hm : m ∉ D) :
    R P E (insert m D) = R P E D - R P (E \ {m}) D := by
  rw [R, sum_powerset_insert hm, R, R, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun T hT ↦ ?_
  have hmT : m ∉ T := fun h ↦ hm (mem_powerset.1 hT h)
  rw [card_insert_of_notMem hmT, pow_succ, mul_neg_one, neg_smul]
  congr 3
  ext x
  simp only [mem_sdiff, mem_insert, mem_singleton]
  tauto

/-- The Boolean-lattice sum: `∑_{S ⊆ D} R (E \ S) (D \ S) = P E` (Möbius inversion). -/
lemma sum_R_sdiff (E D : Finset ℕ) : ∑ S ∈ D.powerset, R P (E \ S) (D \ S) = P E := by
  induction D using Finset.induction_on generalizing E with
  | empty => simp
  | insert m D hm ih =>
    rw [sum_powerset_insert hm]
    have h1 : ∀ S ∈ D.powerset, R P (E \ S) (insert m D \ S) =
        R P (E \ S) (D \ S) - R P ((E \ S) \ {m}) (D \ S) := by
      intro S hS
      have hmS : m ∉ S := fun h ↦ hm (mem_powerset.1 hS h)
      rw [insert_sdiff_of_notMem _ hmS, R_insert P (fun h ↦ hm (mem_sdiff.1 h).1)]
    have h2 : ∀ S ∈ D.powerset, R P (E \ insert m S) (insert m D \ insert m S) =
        R P ((E \ S) \ {m}) (D \ S) := by
      intro S hS
      have hmS : m ∉ S := fun h ↦ hm (mem_powerset.1 hS h)
      congr 1
      · ext x; simp only [mem_sdiff, mem_insert, mem_singleton]; tauto
      · ext x; simp only [mem_sdiff, mem_insert]; constructor
        · rintro ⟨h | h, h'⟩ <;> [exact absurd (Or.inl h) h'; exact ⟨h, fun h'' ↦ h' (Or.inr h'')⟩]
        · rintro ⟨h, h'⟩; exact ⟨Or.inr h, by rintro (rfl | h'') <;> [exact hm h; exact h' h'']⟩
    rw [sum_congr rfl h1, sum_congr rfl h2, sum_sub_distrib, sub_add_cancel, ih]

section Mul

variable {P} (hmul : ∀ E F, P E * P F = P (E ∩ F))
include hmul

lemma R_mul_P (E D F : Finset ℕ) : R P E D * P F = R P (E ∩ F) D := by
  simp only [R, sum_mul, smul_mul_assoc, hmul]
  refine sum_congr rfl fun T _ ↦ ?_
  congr 2
  ext x; simp only [mem_sdiff, mem_inter]; tauto

lemma P_mul_R (E D F : Finset ℕ) : P F * R P E D = R P (F ∩ E) D := by
  simp only [R, mul_sum, mul_smul_comm, hmul]
  refine sum_congr rfl fun T _ ↦ ?_
  congr 2
  ext x; simp only [mem_sdiff, mem_inter]; tauto

/-- The product form of (a), one factor at a time. -/
lemma R_insert_mul {E D : Finset ℕ} {m : ℕ} (hm : m ∉ D) :
    R P E (insert m D) = R P E D * (1 - P (E \ {m})) := by
  rw [R_insert P hm, mul_sub, mul_one, R_mul_P hmul, inter_eq_right.2 sdiff_subset]

omit hmul in
/-- `R P E D` is zero when `D` contains a point outside `E`. -/
lemma R_eq_zero {E D : Finset ℕ} {n : ℕ} (hnD : n ∈ D) (hnE : n ∉ E) : R P E D = 0 := by
  rw [← insert_erase hnD, R_insert P (notMem_erase n D), sdiff_singleton_eq_erase,
    erase_eq_of_notMem hnE, sub_self]

/-- `P (E \ {n}) * R P E D = 0` for `n ∈ D`. -/
lemma P_erase_mul_R {E D : Finset ℕ} {n : ℕ} (hnD : n ∈ D) : P (E \ {n}) * R P E D = 0 := by
  rw [P_mul_R hmul]
  exact R_eq_zero (P := P) hnD (by simp)

lemma P_mul_R_self (E D : Finset ℕ) : P E * R P E D = R P E D := by
  rw [P_mul_R hmul, inter_self]

lemma R_mul_P_self (E D : Finset ℕ) : R P E D * P E = R P E D := by
  rw [R_mul_P hmul, inter_self]

end Mul

section Star

variable [StarRing A] {P} (hmul : ∀ E F, P E * P F = P (E ∩ F))
  (hP : ∀ E, IsStarProjection (P E))
include hmul hP

lemma isStarProjection_R (E D : Finset ℕ) : IsStarProjection (R P E D) := by
  induction D using Finset.induction_on generalizing E with
  | empty => simpa using hP E
  | insert m D hm ih =>
    rw [R_insert_mul hmul hm]
    refine (ih E).mul (hP _).one_sub (Commute.sub_right (Commute.one_right _) ?_)
    change R P E D * P (E \ {m}) = P (E \ {m}) * R P E D
    rw [R_mul_P hmul, P_mul_R hmul, inter_comm]

end Star


/-- Reindexing the interval `[E₀, E]` by complements: `E'' = E \ S` with `S ⊆ E \ E₀`. -/
lemma sum_interval_eq {M : Type*} [AddCommMonoid M] {E₀ E : Finset ℕ} (hE : E₀ ⊆ E)
    (f : Finset ℕ → M) :
    ∑ S ∈ (E \ E₀).powerset, f (E \ S) = ∑ E'' ∈ E.powerset.filter (E₀ ⊆ ·), f E'' := by
  refine sum_nbij' (E \ ·) (E \ ·) (fun S hS ↦ ?_) (fun E'' hE'' ↦ ?_) (fun S hS ↦ ?_)
    (fun E'' hE'' ↦ ?_) (fun _ _ ↦ rfl) <;>
    simp only [mem_filter, mem_powerset] at *
  · exact ⟨sdiff_subset, fun x hx ↦ mem_sdiff.2 ⟨hE hx, fun h ↦ (mem_sdiff.1 (hS h)).2 hx⟩⟩
  · exact sdiff_subset_sdiff subset_rfl hE''.2
  · exact Finset.sdiff_sdiff_eq_self (hS.trans sdiff_subset)
  · exact Finset.sdiff_sdiff_eq_self hE''.1

section Q

variable (E₀ : Finset ℕ)

/-- `Q_E = ∑_{E₀ ⊆ E'' ⊆ E} (-1)^{|E \ E''|} P_{E''}`, written with `E'' = E \ T`, `T ⊆ E \ E₀`. -/
def Q (E : Finset ℕ) : A := R P E (E \ E₀)

lemma Q_def (E : Finset ℕ) :
    Q P E₀ E = ∑ T ∈ (E \ E₀).powerset, ((-1 : ℤ) ^ T.card) • P (E \ T) := rfl

/-- **Lemma Q (b)** (Möbius inversion): `P_E = ∑_{E₀ ⊆ E'' ⊆ E} Q_{E''}`, with `E'' = E \ S`. -/
theorem P_eq_sum_Q (E : Finset ℕ) :
    P E = ∑ S ∈ (E \ E₀).powerset, Q P E₀ (E \ S) := by
  rw [← sum_R_sdiff P E (E \ E₀)]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [Q, sdiff_right_comm]

/-- The definition of `Q_E` in the paper's form, summing over `E₀ ⊆ E'' ⊆ E`. -/
lemma Q_eq_sum_interval {E : Finset ℕ} (hE : E₀ ⊆ E) :
    Q P E₀ E = ∑ E'' ∈ E.powerset.filter (E₀ ⊆ ·), ((-1 : ℤ) ^ (E \ E'').card) • P E'' := by
  rw [Q_def, ← sum_interval_eq hE]
  refine sum_congr rfl fun T hT ↦ ?_
  rw [Finset.sdiff_sdiff_eq_self ((mem_powerset.1 hT).trans sdiff_subset)]

/-- **Lemma Q (b)** in the paper's form: `P_E = ∑_{E₀ ⊆ E'' ⊆ E} Q_{E''}`. -/
theorem P_eq_sum_Q_interval {E : Finset ℕ} (hE : E₀ ⊆ E) :
    P E = ∑ E'' ∈ E.powerset.filter (E₀ ⊆ ·), Q P E₀ E'' := by
  rw [P_eq_sum_Q P E₀ E, sum_interval_eq hE]

variable {P} (hmul : ∀ E F, P E * P F = P (E ∩ F))
include hmul

lemma P_mul_Q (E : Finset ℕ) : P E * Q P E₀ E = Q P E₀ E := P_mul_R_self hmul E _

lemma Q_mul_P (E : Finset ℕ) : Q P E₀ E * P E = Q P E₀ E := R_mul_P_self hmul E _

/-- **Lemma Q (a)**, orthogonality part: `P_{E \ {n}} Q_E = 0` for `n ∈ E \ E₀`. -/
lemma P_erase_mul_Q {E : Finset ℕ} {n : ℕ} (hn : n ∈ E \ E₀) : P (E \ {n}) * Q P E₀ E = 0 :=
  P_erase_mul_R hmul hn

/-- **Lemma Q (a)**, product form, one factor at a time: for `n ∈ E \ E₀`,
`Q_E = R_E^{(E \ E₀) \ {n}} (1 - P_{E \ {n}})`. -/
lemma Q_eq_mul_one_sub {E : Finset ℕ} {n : ℕ} (hn : n ∈ E \ E₀) :
    Q P E₀ E = R P E ((E \ E₀).erase n) * (1 - P (E \ {n})) := by
  rw [Q, ← R_insert_mul hmul (notMem_erase n _), insert_erase hn]

/-- **Lemma Q (c)**, algebraic form: `Q_E Q_{E'} = 0` for `E ≠ E'`, both containing `E₀`. -/
theorem Q_mul_Q_of_ne {E E' : Finset ℕ} (hE : E₀ ⊆ E) (hE' : E₀ ⊆ E') (hne : E ≠ E') :
    Q P E₀ E * Q P E₀ E' = 0 := by
  by_cases h : E ⊆ E'
  · obtain ⟨n, hnE', hnE⟩ := exists_of_ssubset (lt_of_le_of_ne h hne)
    rw [← Q_mul_P E₀ hmul E, mul_assoc, Q, Q, P_mul_R hmul,
      R_eq_zero (P := P) (mem_sdiff.2 ⟨hnE', fun h ↦ hnE (hE h)⟩) (fun h ↦ hnE (mem_inter.1 h).1),
      mul_zero]
  · obtain ⟨n, hnE, hnE'⟩ := not_subset.1 h
    rw [← P_mul_Q E₀ hmul E', ← mul_assoc, Q, Q, R_mul_P hmul,
      R_eq_zero (P := P) (mem_sdiff.2 ⟨hnE, fun h ↦ hnE' (hE' h)⟩) (fun h ↦ hnE' (mem_inter.1 h).2),
      zero_mul]

/-- **Lemma Q (a)**: `Q_E` is a star projection (self-adjoint idempotent). -/
theorem isStarProjection_Q [StarRing A] (hP : ∀ E, IsStarProjection (P E)) (E : Finset ℕ) :
    IsStarProjection (Q P E₀ E) :=
  isStarProjection_R hmul hP E _

end Q

end Algebra

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P : Finset ℕ → (H →L[ℂ] H)} (E₀ : Finset ℕ) (hmul : ∀ E F, P E * P F = P (E ∩ F))
include hmul

omit [CompleteSpace H] in
lemma R_apply_eq {E D : Finset ℕ} {x : H} (hx : ∀ n ∈ D, P (E \ {n}) x = 0) :
    R P E D x = P E x := by
  induction D using Finset.induction_on generalizing E with
  | empty => simp
  | insert m D hm ih =>
    rw [R_insert_mul hmul hm, _root_.mul_apply_eq_comp, _root_.sub_apply,
      _root_.one_apply_eq_self, hx m (mem_insert_self m D), sub_zero,
      ih fun n hn ↦ hx n (mem_insert_of_mem hn)]

omit [CompleteSpace H] in
/-- **Lemma Q (a)**, range: `Q_E x = x` iff `x ∈ ran P_E` and `x ∈ ker P_{E \ {n}}` for every
`n ∈ E \ E₀` (that is, `x ∈ N_E`). -/
theorem Q_apply_eq_self_iff {E : Finset ℕ} {x : H} :
    Q P E₀ E x = x ↔ P E x = x ∧ ∀ n ∈ E \ E₀, P (E \ {n}) x = 0 := by
  refine ⟨fun h ↦ ⟨?_, fun n hn ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ (R_apply_eq hmul h2).trans h1⟩
  · rw [← h, ← _root_.mul_apply_eq_comp, P_mul_Q E₀ hmul]
  · rw [← h, ← _root_.mul_apply_eq_comp, P_erase_mul_Q E₀ hmul hn,
      _root_.zero_apply]

variable (hP : ∀ E, IsStarProjection (P E))
include hP

/-- **Lemma Q (c)**: `N_E ⊥ N_{E'}` for `E ≠ E'`, as `⟪Q_E x, Q_{E'} y⟫ = 0`. -/
theorem inner_Q_Q_of_ne {E E' : Finset ℕ} (hE : E₀ ⊆ E) (hE' : E₀ ⊆ E') (hne : E ≠ E')
    (x y : H) : inner ℂ (Q P E₀ E x) (Q P E₀ E' y) = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
    (isStarProjection_Q E₀ hmul hP E).isSelfAdjoint.star_eq, ← _root_.mul_apply_eq_comp,
    Q_mul_Q_of_ne E₀ hmul hE hE' hne, _root_.zero_apply, inner_zero_right]

/-- **Lemma Q (d)**: if `S` is dense in the range of `P_E`, then `Q_E [S]` is dense in the range
of `Q_E` (which is `N_E` by `Q_apply_eq_self_iff`). -/
theorem closure_Q_image {E : Finset ℕ} {S : Set H} (hS : ∀ x, P E x = x → x ∈ closure S) :
    closure (⇑(Q P E₀ E) '' S) = {x | Q P E₀ E x = x} := by
  have hidem := (isStarProjection_Q E₀ hmul hP E).isIdempotentElem
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (isClosed_eq (Q P E₀ E).continuous continuous_id)
    rintro _ ⟨s, -, rfl⟩
    change (Q P E₀ E * Q P E₀ E) s = _
    rw [hidem.eq]
  · intro x hx
    have h1 : P E (Q P E₀ E x) = Q P E₀ E x := by
      rw [← _root_.mul_apply_eq_comp, P_mul_Q E₀ hmul]
    have h2 := image_closure_subset_closure_image (Q P E₀ E).continuous
      (Set.mem_image_of_mem _ (hS _ h1))
    rwa [← _root_.mul_apply_eq_comp, hidem.eq, show Q P E₀ E x = x from hx] at h2

end Hilbert

end LemmaQ

namespace SymmetricSystem

open Equiv Finset

variable {X : Type*} {a : ℕ → ℕ → X} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {E₀ : Finset ℕ} {VN SN : Type*}
  [MulAction (Perm ℕ) VN] [MulAction (Perm ℕ) SN] (𝔖 : SymmetricSystem a H E₀ VN SN)

/-- `P_E`, the orthogonal projection onto `L_E` for `E ⊇ E₀`, and `0` otherwise. -/
noncomputable def P (E : Finset ℕ) : H →L[ℂ] H :=
  if h : E₀ ⊆ E then (𝔖.Lsub E h).starProjection else 0

lemma P_of_subset {E : Finset ℕ} (h : E₀ ⊆ E) : 𝔖.P E = (𝔖.Lsub E h).starProjection :=
  dite_eq_left h

lemma P_of_not_subset {E : Finset ℕ} (h : ¬E₀ ⊆ E) : 𝔖.P E = 0 := dite_eq_right h

lemma isStarProjection_P (E : Finset ℕ) : IsStarProjection (𝔖.P E) := by
  by_cases h : E₀ ⊆ E
  · rw [𝔖.P_of_subset h]; exact isStarProjection_starProjection
  · rw [𝔖.P_of_not_subset h]; exact .zero _

/-- Corollary CS for all `E, F`: `P_E P_F = P_{E ∩ F}` (both sides vanish unless `E₀ ⊆ E ∩ F`). -/
lemma P_mul_P (hd : Dense a) (E F : Finset ℕ) : 𝔖.P E * 𝔖.P F = 𝔖.P (E ∩ F) := by
  by_cases hE : E₀ ⊆ E
  · by_cases hF : E₀ ⊆ F
    · rw [𝔖.P_of_subset hE, 𝔖.P_of_subset hF, 𝔖.P_of_subset (subset_inter hE hF)]
      exact 𝔖.corollaryCS_left hd hE hF (subset_inter hE hF) rfl
    · rw [𝔖.P_of_not_subset hF, 𝔖.P_of_not_subset fun h ↦ hF (h.trans inter_subset_right),
        mul_zero]
  · rw [𝔖.P_of_not_subset hE, 𝔖.P_of_not_subset fun h ↦ hE (h.trans inter_subset_left), zero_mul]

lemma P_apply_eq_self_iff {E : Finset ℕ} (hE : E₀ ⊆ E) {x : H} : 𝔖.P E x = x ↔ x ∈ 𝔖.L E := by
  rw [𝔖.P_of_subset hE, Submodule.starProjection_eq_self_iff, ← SetLike.mem_coe, coe_Lsub]

lemma P_apply_eq_zero_iff {E : Finset ℕ} (hE : E₀ ⊆ E) {x : H} :
    𝔖.P E x = 0 ↔ ∀ y ∈ 𝔖.L E, inner ℂ y x = 0 := by
  rw [𝔖.P_of_subset hE, Submodule.starProjection_apply_eq_zero_iff, Submodule.mem_orthogonal]
  rfl

/-- `Q_E = ∑_{E₀ ⊆ E'' ⊆ E} (-1)^{|E \ E''|} P_{E''}` (see `LemmaQ.Q_eq_sum_interval`). -/
noncomputable def Q (E : Finset ℕ) : H →L[ℂ] H := LemmaQ.Q 𝔖.P E₀ E

lemma Q_eq_sum_interval {E : Finset ℕ} (hE : E₀ ⊆ E) :
    𝔖.Q E = ∑ E'' ∈ E.powerset.filter (E₀ ⊆ ·), ((-1 : ℤ) ^ (E \ E'').card) • 𝔖.P E'' :=
  LemmaQ.Q_eq_sum_interval 𝔖.P E₀ hE

/-- **Lemma Q (a)**: `Q_E` is an orthogonal projection (self-adjoint idempotent). -/
theorem isStarProjection_Q (hd : Dense a) (E : Finset ℕ) : IsStarProjection (𝔖.Q E) :=
  LemmaQ.isStarProjection_Q E₀ (𝔖.P_mul_P hd) 𝔖.isStarProjection_P E

/-- **Lemma Q (a)**, its range: `Q_E x = x` iff `x ∈ N_E = L_E ∩ ⋂_{n ∈ E \ E₀} L_{E∖{n}}^⊥`. -/
theorem Q_apply_eq_self_iff (hd : Dense a) {E : Finset ℕ} (hE : E₀ ⊆ E) {x : H} :
    𝔖.Q E x = x ↔
      x ∈ 𝔖.L E ∧ ∀ n ∈ E \ E₀, ∀ y ∈ 𝔖.L (E \ {n}), inner ℂ y x = 0 := by
  rw [Q, LemmaQ.Q_apply_eq_self_iff E₀ (𝔖.P_mul_P hd), 𝔖.P_apply_eq_self_iff hE]
  refine and_congr Iff.rfl (forall₂_congr fun n hn ↦ 𝔖.P_apply_eq_zero_iff ?_)
  intro i hi
  exact mem_sdiff.2 ⟨hE hi, fun h ↦ (mem_sdiff.1 hn).2 (by rwa [mem_singleton.1 h] at hi)⟩

/-- **Lemma Q (a)**: `Q_E x ∈ N_E`. -/
theorem Q_apply_mem_N (hd : Dense a) {E : Finset ℕ} (hE : E₀ ⊆ E) (x : H) :
    𝔖.Q E x ∈ 𝔖.L E ∧ ∀ n ∈ E \ E₀, ∀ y ∈ 𝔖.L (E \ {n}), inner ℂ y (𝔖.Q E x) = 0 := by
  rw [← 𝔖.Q_apply_eq_self_iff hd hE, ← _root_.mul_apply_eq_comp,
    (𝔖.isStarProjection_Q hd E).isIdempotentElem.eq]

/-- **Lemma Q (b)**: `P_E = ∑_{E₀ ⊆ E'' ⊆ E} Q_{E''}`. -/
theorem P_eq_sum_Q {E : Finset ℕ} (hE : E₀ ⊆ E) :
    𝔖.P E = ∑ E'' ∈ E.powerset.filter (E₀ ⊆ ·), 𝔖.Q E'' :=
  LemmaQ.P_eq_sum_Q_interval 𝔖.P E₀ hE

/-- **Lemma Q (c)**: `N_E ⊥ N_{E'}` for `E ≠ E'`. -/
theorem inner_Q_Q_of_ne (hd : Dense a) {E E' : Finset ℕ} (hE : E₀ ⊆ E) (hE' : E₀ ⊆ E')
    (hne : E ≠ E') (x y : H) : inner ℂ (𝔖.Q E x) (𝔖.Q E' y) = 0 :=
  LemmaQ.inner_Q_Q_of_ne E₀ (𝔖.P_mul_P hd) 𝔖.isStarProjection_P hE hE' hne x y

/-- **Lemma Q (d)**: `N_E = cl Q_E[S_E]`, with `N_E` the range (fixed points) of `Q_E`. -/
theorem closure_Q_image_S (hd : Dense a) {E : Finset ℕ} (hE : E₀ ⊆ E) :
    closure (⇑(𝔖.Q E) '' 𝔖.S E) = {x | 𝔖.Q E x = x} :=
  LemmaQ.closure_Q_image E₀ (𝔖.P_mul_P hd) 𝔖.isStarProjection_P
    fun _ hx ↦ (𝔖.P_apply_eq_self_iff hE).1 hx

/-- The dense-span step of the Theorem: `h = ∑_{E₀ ⊆ E'' ⊆ E} Q_{E''} h` for `h ∈ L_E`
(in particular for `h ∈ S_E`). -/
theorem eq_sum_Q_apply {E : Finset ℕ} (hE : E₀ ⊆ E) {h : H} (hh : h ∈ 𝔖.L E) :
    h = ∑ E'' ∈ E.powerset.filter (E₀ ⊆ ·), 𝔖.Q E'' h := by
  rw [← _root_.sum_apply, ← 𝔖.P_eq_sum_Q hE, (𝔖.P_apply_eq_self_iff hE).2 hh]

/-- For `E₀ ⊆ D ⊆ E`, `P_D` maps `S_E` into `S_E` (interface field `exists_proj`, (H2) + (F3)). -/
lemma P_apply_mem_S {D E : Finset ℕ} (hD : E₀ ⊆ D) (hDE : D ⊆ E) {v : H} (hv : v ∈ 𝔖.S E) :
    𝔖.P D v ∈ 𝔖.S E := by
  obtain ⟨w, hwS, hwL, hperp⟩ := 𝔖.exists_proj hD hDE v hv
  rwa [𝔖.P_of_subset hD, Submodule.eq_starProjection_of_mem_of_inner_eq_zero hwL
    fun y hy ↦ inner_eq_zero_symm.1 (hperp y hy)]

/-- `Q_E` maps `S_E` into `S_E` (so the vectors `Q_E h`, `h ∈ S_E`, are `N`-vectors). -/
theorem Q_apply_mem_S {E : Finset ℕ} (hE : E₀ ⊆ E) {h : H} (hh : h ∈ 𝔖.S E) :
    𝔖.Q E h ∈ 𝔖.S E := by
  rw [𝔖.Q_eq_sum_interval hE, _root_.sum_apply]
  refine Finset.sum_induction _ (· ∈ 𝔖.S E) (fun _ _ ↦ 𝔖.add_mem_level hE)
    (𝔖.zero_mem_level hE) fun E'' hE'' ↦ ?_
  rw [mem_filter, mem_powerset] at hE''
  have := 𝔖.ratSmul_mem_level hE ((-1 : ℤ) ^ (E \ E'').card : ℤ)
    (𝔖.P_apply_mem_S hE''.2 hE''.1 hh)
  simpa only [_root_.smul_apply, Rat.cast_intCast, Int.cast_smul_eq_zsmul] using this

end SymmetricSystem

end OnbCohen
