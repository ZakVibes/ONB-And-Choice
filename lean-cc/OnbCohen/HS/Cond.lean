import Mathlib
import OnbCohen.Conditions

/-!
# The flat Holy–Schilhan conditions (Push H1a)

The combinatorial layer of the flat system of `hs-design.md` §1, and Lemma L1 of §4.

* `Stage` has order type `ω`; `Label = Stage × ℕ` ("row `n` of stage `β`"), `Val = Bool ⊕ Label`.
* `HCond`: finitely supported `Stage × ℕ × ℕ → Option Val`, typed by stage: at stage `⊥` the
  values are bits, at a stage `β ≠ ⊥` they are labels of stages `< β` (`Val.Typed`).
* `HPerm = Stage → Perm ℕ` acts on labels, values and conditions (relabelling rows *and* values).
* `fix e`, `stagePerm α` (Π_α), `stagePermFix α D` (Π_{α,D}), `tailPerm α`.
* restrictions `restrictLT p α` (= p↾α) and `restrictAt p α E` (= p↾(α,E)), both instances of
  `HCond.filter`.
* the generic side `InG a p` and "points of G".

Same representation pattern as `OnbCohen/Conditions.lean`.
-/

namespace OnbCohen.HS

open Equiv

/-- The stages: the ordinal `ω`, as a type in `Type`. The first project uses `ω₁` here. -/
abbrev Stage : Type := (Cardinal.aleph.{0} 0).ord.ToType

instance : Nonempty Stage :=
  Ordinal.nonempty_toType_iff.2 (by simpa using (Ordinal.omega_pos 0).ne')

/-- There are countably many stages. -/
instance : Countable Stage := by
  rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType, Cardinal.card_ord, Cardinal.aleph_zero]

noncomputable instance : OrderBot Stage := WellFoundedLT.toOrderBot _

/-- A label `(β, n)`: row `n` of stage `β`. -/
abbrev Label : Type := Stage × ℕ

/-- Values: bits (used at stage `⊥`) or labels (used at later stages). -/
abbrev Val : Type := Bool ⊕ Label

/-- The group `𝒢 = ∏_{β<ω} Sym(ω)`. -/
abbrev HPerm : Type := Stage → Perm ℕ

/-- `v` is a legal value at stage `β`: a bit if `β = ⊥`, a label of an earlier stage otherwise
(`γ < β` already forces `β ≠ ⊥`). -/
def Val.Typed (β : Stage) : Val → Prop
  | Sum.inl _ => β = ⊥
  | Sum.inr ℓ => ℓ.1 < β

@[simp] lemma Val.typed_inl {β : Stage} {b : Bool} : Val.Typed β (Sum.inl b) ↔ β = ⊥ := Iff.rfl

@[simp] lemma Val.typed_inr {β : Stage} {ℓ : Label} : Val.Typed β (Sum.inr ℓ) ↔ ℓ.1 < β :=
  Iff.rfl

/-- The typing in the form of the brief. -/
lemma Val.typed_iff {β : Stage} {v : Val} :
    Val.Typed β v ↔ (β = ⊥ ∧ ∃ b, v = Sum.inl b) ∨
      (β ≠ ⊥ ∧ ∃ γ m, v = Sum.inr (γ, m) ∧ γ < β) := by
  rcases v with b | ⟨γ, m⟩
  · simp
  · simp only [typed_inr, reduceCtorEq, exists_false, and_false, ne_eq, Sum.inr.injEq,
      Prod.mk.injEq, false_or]
    constructor
    · intro h
      exact ⟨fun hb ↦ not_lt_bot (hb ▸ h), γ, m, ⟨rfl, rfl⟩, h⟩
    · rintro ⟨-, γ', m', ⟨rfl, rfl⟩, h⟩
      exact h

/-! ### The action on labels and values -/

instance : MulAction HPerm Label where
  smul π ℓ := (ℓ.1, π ℓ.1 ℓ.2)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] lemma smul_label (π : HPerm) (β : Stage) (n : ℕ) : π • ((β, n) : Label) = (β, π β n) :=
  rfl

lemma smul_label' (π : HPerm) (ℓ : Label) : π • ℓ = (ℓ.1, π ℓ.1 ℓ.2) := rfl

@[simp] lemma smul_label_fst (π : HPerm) (ℓ : Label) : (π • ℓ).1 = ℓ.1 := rfl

lemma smul_label_eq_self_iff {π : HPerm} {ℓ : Label} : π • ℓ = ℓ ↔ π ℓ.1 ℓ.2 = ℓ.2 := by
  rcases ℓ with ⟨β, n⟩
  simp

instance : MulAction HPerm Val where
  smul π v := Sum.map id (π • ·) v
  one_smul v := by
    rcases v with b | ℓ
    · rfl
    · exact congrArg Sum.inr (one_smul HPerm ℓ)
  mul_smul π σ v := by
    rcases v with b | ℓ
    · rfl
    · exact congrArg Sum.inr (mul_smul π σ ℓ)

@[simp] lemma smul_inl (π : HPerm) (b : Bool) : π • (Sum.inl b : Val) = Sum.inl b := rfl

@[simp] lemma smul_inr (π : HPerm) (ℓ : Label) : π • (Sum.inr ℓ : Val) = Sum.inr (π • ℓ) := rfl

@[simp] lemma Val.typed_smul {π : HPerm} {β : Stage} {v : Val} :
    Val.Typed β (π • v) ↔ Val.Typed β v := by
  rcases v with b | ℓ <;> simp

/-- A legal value at stage `β` is fixed by every `π` that is trivial below `β`. -/
lemma Val.smul_eq_self {π : HPerm} {β : Stage} {v : Val} (hv : Val.Typed β v)
    (hπ : ∀ γ < β, π γ = 1) : π • v = v := by
  rcases v with b | ⟨γ, m⟩
  · rfl
  · simp [hπ γ hv]

/-! ### Conditions -/

/-- A flat Holy–Schilhan condition: a finite partial function on `Stage × ℕ × ℕ`
(stage, row, position) whose value at stage `β` is legal for `β`. -/
@[ext]
structure HCond where
  /-- The partial function; `none` = undefined. -/
  toFun : Stage × ℕ × ℕ → Option Val
  /-- Only finitely many entries are defined. -/
  finite_supp : {x | toFun x ≠ none}.Finite
  /-- Values are typed by stage. -/
  typed : ∀ β n k v, toFun (β, n, k) = some v → Val.Typed β v

namespace HCond

instance : CoeFun HCond (fun _ ↦ Stage × ℕ × ℕ → Option Val) := ⟨HCond.toFun⟩

@[simp] lemma toFun_eq_coe (p : HCond) : p.toFun = ⇑p := rfl

lemma ext' {p q : HCond} (h : ∀ x, p x = q x) : p = q := HCond.ext (funext h)

lemma typed' (p : HCond) {β : Stage} {n k : ℕ} {v : Val} (h : p (β, n, k) = some v) :
    Val.Typed β v := p.typed β n k v h

/-- A label value points to an earlier stage. -/
lemma lt_of_apply_inr (p : HCond) {β : Stage} {n k : ℕ} {ℓ : Label}
    (h : p (β, n, k) = some (Sum.inr ℓ)) : ℓ.1 < β := p.typed' h

/-! ### Extension order and compatibility -/

/-- `p ⊆ q`: `q` extends `p` (as graphs). In forcing notation this is `q ≤ p`. -/
instance : HasSubset HCond := ⟨fun p q ↦ ∀ x v, p x = some v → q x = some v⟩

lemma subset_def {p q : HCond} : p ⊆ q ↔ ∀ x v, p x = some v → q x = some v := Iff.rfl

@[refl] lemma subset_refl (p : HCond) : p ⊆ p := fun _ _ h ↦ h

lemma subset_trans {p q r : HCond} (h₁ : p ⊆ q) (h₂ : q ⊆ r) : p ⊆ r :=
  fun x v h ↦ h₂ x v (h₁ x v h)

lemma subset_antisymm {p q : HCond} (h₁ : p ⊆ q) (h₂ : q ⊆ p) : p = q := by
  refine ext' fun x ↦ ?_
  cases hp : p x with
  | none =>
    cases hq : q x with
    | none => rfl
    | some v => simp [h₂ x v hq] at hp
  | some v => exact (h₁ x v hp).symm

/-- Two conditions are compatible if they agree wherever both are defined. -/
def Compatible (p q : HCond) : Prop := ∀ x v w, p x = some v → q x = some w → v = w

lemma Compatible.symm {p q : HCond} (h : Compatible p q) : Compatible q p :=
  fun x v w hv hw ↦ (h x w v hw hv).symm

lemma Compatible.mono {p q p' q' : HCond} (h : Compatible p q) (hp : p' ⊆ p) (hq : q' ⊆ q) :
    Compatible p' q' :=
  fun x v w hv hw ↦ h x v w (hp x v hv) (hq x w hw)

lemma compatible_of_subset {p q r : HCond} (hp : p ⊆ r) (hq : q ⊆ r) : Compatible p q := by
  intro x v w hv hw
  have := (hp x v hv).symm.trans (hq x w hw)
  simpa using this

lemma Compatible.refl (p : HCond) : Compatible p p :=
  compatible_of_subset (subset_refl p) (subset_refl p)

/-! ### The empty condition and union -/

/-- The empty condition (the top element of the forcing). -/
def empty : HCond where
  toFun _ := none
  finite_supp := by simp
  typed := by simp

instance : EmptyCollection HCond := ⟨empty⟩

instance : Inhabited HCond := ⟨∅⟩

@[simp] lemma empty_apply (x : Stage × ℕ × ℕ) : (∅ : HCond) x = none := rfl

lemma empty_subset (p : HCond) : ∅ ⊆ p := fun x v h ↦ by simp at h

lemma compatible_empty_left (p : HCond) : Compatible ∅ p := fun x v w h ↦ by simp at h

/-- The union of two conditions (left-biased; it is the union of graphs when they are
compatible, see `subset_union_right`). The union of typed conditions is typed. -/
def union (p q : HCond) : HCond where
  toFun x := (p x).or (q x)
  finite_supp := by
    refine (p.finite_supp.union q.finite_supp).subset ?_
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hx ⊢
    cases h : p x <;> simp_all
  typed β n k v h := by
    cases hp : p (β, n, k) with
    | none => rw [toFun_eq_coe, hp, Option.none_or] at h; exact q.typed' h
    | some w =>
      rw [toFun_eq_coe, hp, Option.some_or, Option.some.injEq] at h
      exact h ▸ p.typed' hp

instance : Union HCond := ⟨union⟩

@[simp] lemma union_apply (p q : HCond) (x : Stage × ℕ × ℕ) : (p ∪ q) x = (p x).or (q x) := rfl

lemma subset_union_left (p q : HCond) : p ⊆ p ∪ q := by
  intro x v h
  simp [h]

lemma subset_union_right {p q : HCond} (h : Compatible p q) : q ⊆ p ∪ q := by
  intro x v hv
  cases hp : p x with
  | none => simp [hp, hv]
  | some w => simp [hp, h x w v hp hv]

lemma union_subset {p q r : HCond} (hp : p ⊆ r) (hq : q ⊆ r) : p ∪ q ⊆ r := by
  intro x v h
  cases hx : p x with
  | none => simp only [union_apply, hx, Option.none_or] at h; exact hq x v h
  | some w => simp only [union_apply, hx, Option.some_or, Option.some.injEq] at h; subst h;
                exact hp x w hx

lemma union_apply_ne_none {p q : HCond} {x : Stage × ℕ × ℕ} :
    (p ∪ q) x ≠ none ↔ p x ≠ none ∨ q x ≠ none := by
  cases hp : p x <;> simp [hp]

@[simp] lemma union_empty (p : HCond) : p ∪ ∅ = p := ext' fun x ↦ by simp

@[simp] lemma empty_union (p : HCond) : ∅ ∪ p = p := ext' fun x ↦ by simp

/-! ### Stages, rows and labels used -/

/-- `supp p`: the stages used by `p`. -/
noncomputable def supp (p : HCond) : Finset Stage := p.finite_supp.toFinset.image Prod.fst

lemma mem_supp {p : HCond} {β : Stage} : β ∈ p.supp ↔ ∃ n k, p (β, n, k) ≠ none := by
  simp [supp]

lemma mem_supp_of_apply {p : HCond} {β : Stage} {n k : ℕ} {v : Val} (h : p (β, n, k) = some v) :
    β ∈ p.supp :=
  mem_supp.2 ⟨n, k, by simp [h]⟩

lemma apply_eq_none_of_not_mem_supp {p : HCond} {β : Stage} (h : β ∉ p.supp) (n k : ℕ) :
    p (β, n, k) = none := by
  by_contra h'
  exact h (mem_supp.2 ⟨n, k, h'⟩)

/-- `rows p β`: the rows of stage `β` on which `p` is defined somewhere. -/
noncomputable def rows (p : HCond) (β : Stage) : Finset ℕ :=
  (p.finite_supp.preimage
    (Set.injOn_of_injective (Prod.mk_right_injective β))).toFinset.image Prod.fst

lemma mem_rows {p : HCond} {β : Stage} {n : ℕ} : n ∈ p.rows β ↔ ∃ k, p (β, n, k) ≠ none := by
  simp [rows]

lemma mem_rows_of_apply {p : HCond} {β : Stage} {n k : ℕ} {v : Val} (h : p (β, n, k) = some v) :
    n ∈ p.rows β :=
  mem_rows.2 ⟨k, by simp [h]⟩

lemma apply_eq_none_of_not_mem_rows {p : HCond} {β : Stage} {n : ℕ} (h : n ∉ p.rows β) (k : ℕ) :
    p (β, n, k) = none := by
  by_contra h'
  exact h (mem_rows.2 ⟨k, h'⟩)

lemma rows_eq_empty_of_not_mem_supp {p : HCond} {β : Stage} (h : β ∉ p.supp) : p.rows β = ∅ := by
  ext n
  simp [mem_rows, apply_eq_none_of_not_mem_supp h]

lemma supp_union (p q : HCond) : (p ∪ q).supp = p.supp ∪ q.supp := by
  ext β
  simp only [mem_supp, union_apply_ne_none, Finset.mem_union]
  constructor
  · rintro ⟨n, k, h | h⟩
    exacts [Or.inl ⟨n, k, h⟩, Or.inr ⟨n, k, h⟩]
  · rintro (⟨n, k, h⟩ | ⟨n, k, h⟩)
    exacts [⟨n, k, Or.inl h⟩, ⟨n, k, Or.inr h⟩]

lemma rows_union (p q : HCond) (β : Stage) : (p ∪ q).rows β = p.rows β ∪ q.rows β := by
  ext n
  simp only [mem_rows, union_apply_ne_none, Finset.mem_union]
  constructor
  · rintro ⟨k, h | h⟩
    exacts [Or.inl ⟨k, h⟩, Or.inr ⟨k, h⟩]
  · rintro (⟨k, h⟩ | ⟨k, h⟩)
    exacts [⟨k, Or.inl h⟩, ⟨k, Or.inr h⟩]

lemma supp_mono {p q : HCond} (h : p ⊆ q) : p.supp ⊆ q.supp := by
  intro β hβ
  obtain ⟨n, k, hk⟩ := mem_supp.1 hβ
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hk
  exact mem_supp_of_apply (h _ v hv)

lemma rows_mono {p q : HCond} (h : p ⊆ q) (β : Stage) : p.rows β ⊆ q.rows β := by
  intro n hn
  obtain ⟨k, hk⟩ := mem_rows.1 hn
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hk
  exact mem_rows_of_apply (h _ v hv)

/-- The set of labels of `p`: rows used, and labels pointed at. -/
def labSet (p : HCond) : Set Label :=
  {ℓ | (∃ k, p (ℓ.1, ℓ.2, k) ≠ none) ∨ ∃ x, p x = some (Sum.inr ℓ)}

lemma labSet_finite (p : HCond) : p.labSet.Finite := by
  have h1 : ((fun x : Stage × ℕ × ℕ ↦ ((x.1, x.2.1) : Label)) '' {x | p.toFun x ≠ none}).Finite :=
    p.finite_supp.image _
  have h2 : ((fun ℓ : Label ↦ (some (Sum.inr ℓ) : Option Val)) ⁻¹'
      (p.toFun '' {x | p.toFun x ≠ none})).Finite :=
    (p.finite_supp.image _).preimage
      (Set.injOn_of_injective fun a b h ↦ Sum.inr_injective (Option.some_injective _ h))
  refine (h1.union h2).subset ?_
  rintro ⟨β, n⟩ (⟨k, hk⟩ | ⟨x, hx⟩)
  · exact Or.inl ⟨(β, n, k), hk, rfl⟩
  · exact Or.inr ⟨x, by simp [hx], hx⟩

/-- `lab p`: the rows used by `p` together with the labels its values point at. -/
noncomputable def lab (p : HCond) : Finset Label := p.labSet_finite.toFinset

lemma mem_lab {p : HCond} {ℓ : Label} :
    ℓ ∈ p.lab ↔ (∃ k, p (ℓ.1, ℓ.2, k) ≠ none) ∨ ∃ x, p x = some (Sum.inr ℓ) := by
  simp [lab, labSet]

lemma mem_lab_iff {p : HCond} {β : Stage} {n : ℕ} :
    (β, n) ∈ p.lab ↔ n ∈ p.rows β ∨ ∃ x, p x = some (Sum.inr (β, n)) := by
  rw [mem_lab, mem_rows]

lemma mem_lab_of_mem_rows {p : HCond} {β : Stage} {n : ℕ} (h : n ∈ p.rows β) : (β, n) ∈ p.lab :=
  mem_lab_iff.2 (Or.inl h)

lemma mem_lab_of_apply {p : HCond} {β : Stage} {n k : ℕ} {v : Val} (h : p (β, n, k) = some v) :
    (β, n) ∈ p.lab :=
  mem_lab_of_mem_rows (mem_rows_of_apply h)

lemma mem_lab_of_apply_inr {p : HCond} {x : Stage × ℕ × ℕ} {ℓ : Label}
    (h : p x = some (Sum.inr ℓ)) : ℓ ∈ p.lab :=
  mem_lab.2 (Or.inr ⟨x, h⟩)

lemma lab_mono {p q : HCond} (h : p ⊆ q) : p.lab ⊆ q.lab := by
  intro ℓ hℓ
  rcases mem_lab.1 hℓ with ⟨k, hk⟩ | ⟨x, hx⟩
  · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hk
    exact mem_lab.2 (Or.inl ⟨k, by simp [h _ v hv]⟩)
  · exact mem_lab_of_apply_inr (h _ _ hx)

lemma lab_union_subset (p q : HCond) : (p ∪ q).lab ⊆ p.lab ∪ q.lab := by
  intro ℓ hℓ
  rw [Finset.mem_union]
  rcases mem_lab.1 hℓ with ⟨k, hk⟩ | ⟨x, hx⟩
  · rcases union_apply_ne_none.1 hk with h | h
    exacts [Or.inl (mem_lab.2 (Or.inl ⟨k, h⟩)), Or.inr (mem_lab.2 (Or.inl ⟨k, h⟩))]
  · cases hp : p x with
    | none =>
      rw [union_apply, hp, Option.none_or] at hx
      exact Or.inr (mem_lab_of_apply_inr hx)
    | some w =>
      rw [union_apply, hp, Option.some_or] at hx
      exact Or.inl (mem_lab_of_apply_inr (hp.trans hx))

lemma lab_union {p q : HCond} (h : Compatible p q) : (p ∪ q).lab = p.lab ∪ q.lab :=
  Finset.Subset.antisymm (lab_union_subset p q)
    (Finset.union_subset (lab_mono (subset_union_left p q)) (lab_mono (subset_union_right h)))

/-! ### Restriction -/

open Classical in
/-- Keep the entries `(β, n, k)` with `P β n`. Both restrictions are instances. -/
noncomputable def filter (p : HCond) (P : Stage → ℕ → Prop) : HCond where
  toFun x := if P x.1 x.2.1 then p x else none
  finite_supp := p.finite_supp.subset fun x hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    split_ifs at hx <;> simp_all
  typed β n k v h := by
    split_ifs at h
    exact p.typed' h

open Classical in
@[simp] lemma filter_apply (p : HCond) (P : Stage → ℕ → Prop) (x : Stage × ℕ × ℕ) :
    p.filter P x = if P x.1 x.2.1 then p x else none := rfl

lemma filter_apply_of_pos (p : HCond) {P : Stage → ℕ → Prop} {β : Stage} {n : ℕ} (h : P β n)
    (k : ℕ) : p.filter P (β, n, k) = p (β, n, k) := by
  simp [h]

lemma filter_apply_of_neg (p : HCond) {P : Stage → ℕ → Prop} {β : Stage} {n : ℕ} (h : ¬ P β n)
    (k : ℕ) : p.filter P (β, n, k) = none := by
  simp [h]

lemma filter_subset (p : HCond) (P : Stage → ℕ → Prop) : p.filter P ⊆ p := by
  intro x v h
  simp only [filter_apply] at h
  split_ifs at h
  exact h

lemma filter_mono {p q : HCond} (h : p ⊆ q) (P : Stage → ℕ → Prop) :
    p.filter P ⊆ q.filter P := by
  intro x v hv
  simp only [filter_apply] at hv ⊢
  split_ifs at hv ⊢
  exact h x v hv

lemma filter_mono_right (p : HCond) {P Q : Stage → ℕ → Prop} (h : ∀ β n, P β n → Q β n) :
    p.filter P ⊆ p.filter Q := by
  intro x v hv
  simp only [filter_apply] at hv ⊢
  split_ifs at hv with h1
  simpa only [h _ _ h1, ↓reduceIte] using hv

lemma filter_union (p q : HCond) (P : Stage → ℕ → Prop) :
    (p ∪ q).filter P = p.filter P ∪ q.filter P := by
  refine ext' fun x ↦ ?_
  simp only [filter_apply, union_apply]
  split_ifs <;> simp

lemma filter_filter (p : HCond) (P Q : Stage → ℕ → Prop) :
    (p.filter P).filter Q = p.filter fun β n ↦ P β n ∧ Q β n := by
  refine ext' fun x ↦ ?_
  simp only [filter_apply]
  split_ifs <;> simp_all

lemma filter_congr (p : HCond) {P Q : Stage → ℕ → Prop} (h : ∀ β n, P β n ↔ Q β n) :
    p.filter P = p.filter Q := by
  have : P = Q := funext fun β ↦ funext fun n ↦ propext (h β n)
  rw [this]

lemma filter_eq_self {p : HCond} {P : Stage → ℕ → Prop} (h : ∀ β, ∀ n ∈ p.rows β, P β n) :
    p.filter P = p := by
  refine ext' fun ⟨β, n, k⟩ ↦ ?_
  by_cases hP : P β n
  · exact filter_apply_of_pos p hP k
  · rw [filter_apply_of_neg p hP k, apply_eq_none_of_not_mem_rows (fun hn ↦ hP (h β n hn))]

lemma Compatible.filter {p q : HCond} (h : Compatible p q) (P : Stage → ℕ → Prop) :
    Compatible (p.filter P) (q.filter P) :=
  h.mono (filter_subset p P) (filter_subset q P)

/-- `p↾α`: the part of `p` at stages `< α`. -/
noncomputable def restrictLT (p : HCond) (α : Stage) : HCond := p.filter fun β _ ↦ β < α

/-- `p↾(α, E)`: the part of `p` at stages `< α` together with the stage-`α` entries whose row
lies in `E` (nothing above `α`). -/
noncomputable def restrictAt (p : HCond) (α : Stage) (E : Finset ℕ) : HCond :=
  p.filter fun β n ↦ β < α ∨ (β = α ∧ n ∈ E)

lemma restrictLT_apply_of_lt (p : HCond) {α β : Stage} (h : β < α) (n k : ℕ) :
    p.restrictLT α (β, n, k) = p (β, n, k) :=
  filter_apply_of_pos p h k

lemma restrictLT_apply_of_not_lt (p : HCond) {α β : Stage} (h : ¬ β < α) (n k : ℕ) :
    p.restrictLT α (β, n, k) = none :=
  filter_apply_of_neg p h k

lemma restrictAt_apply_of_lt (p : HCond) {α β : Stage} (E : Finset ℕ) (h : β < α) (n k : ℕ) :
    p.restrictAt α E (β, n, k) = p (β, n, k) :=
  filter_apply_of_pos p (P := fun β n ↦ β < α ∨ (β = α ∧ n ∈ E)) (Or.inl h) k

lemma restrictAt_apply_self (p : HCond) (α : Stage) {E : Finset ℕ} {n : ℕ} (h : n ∈ E) (k : ℕ) :
    p.restrictAt α E (α, n, k) = p (α, n, k) :=
  filter_apply_of_pos p (P := fun β n ↦ β < α ∨ (β = α ∧ n ∈ E)) (Or.inr ⟨rfl, h⟩) k

lemma restrictAt_apply_self_of_not_mem (p : HCond) (α : Stage) {E : Finset ℕ} {n : ℕ}
    (h : n ∉ E) (k : ℕ) : p.restrictAt α E (α, n, k) = none :=
  filter_apply_of_neg p (P := fun β n ↦ β < α ∨ (β = α ∧ n ∈ E))
    (by simp [h]) k

lemma restrictAt_apply_of_gt (p : HCond) {α β : Stage} (E : Finset ℕ) (h : α < β) (n k : ℕ) :
    p.restrictAt α E (β, n, k) = none :=
  filter_apply_of_neg p (P := fun β n ↦ β < α ∨ (β = α ∧ n ∈ E))
    (by simp [h.not_gt, h.ne']) k

lemma restrictLT_subset (p : HCond) (α : Stage) : p.restrictLT α ⊆ p := filter_subset p _

lemma restrictAt_subset (p : HCond) (α : Stage) (E : Finset ℕ) : p.restrictAt α E ⊆ p :=
  filter_subset p _

lemma restrictLT_mono {p q : HCond} (h : p ⊆ q) (α : Stage) : p.restrictLT α ⊆ q.restrictLT α :=
  filter_mono h _

lemma restrictAt_mono {p q : HCond} (h : p ⊆ q) (α : Stage) (E : Finset ℕ) :
    p.restrictAt α E ⊆ q.restrictAt α E :=
  filter_mono h _

lemma restrictLT_mono_right (p : HCond) {α α' : Stage} (h : α ≤ α') :
    p.restrictLT α ⊆ p.restrictLT α' :=
  filter_mono_right p fun _ _ hβ ↦ lt_of_lt_of_le hβ h

lemma restrictAt_mono_right (p : HCond) (α : Stage) {E E' : Finset ℕ} (h : E ⊆ E') :
    p.restrictAt α E ⊆ p.restrictAt α E' :=
  filter_mono_right p fun _ _ hβ ↦ hβ.imp_right fun h' ↦ ⟨h'.1, h h'.2⟩

lemma restrictLT_subset_restrictAt (p : HCond) (α : Stage) (E : Finset ℕ) :
    p.restrictLT α ⊆ p.restrictAt α E :=
  filter_mono_right p fun _ _ hβ ↦ Or.inl hβ

/-- `p↾(α,E) ⊆ p↾α'` for `α < α'`. -/
lemma restrictAt_subset_restrictLT (p : HCond) {α α' : Stage} (h : α < α') (E : Finset ℕ) :
    p.restrictAt α E ⊆ p.restrictLT α' :=
  filter_mono_right p fun _ _ hβ ↦ hβ.elim (fun h' ↦ h'.trans h) fun h' ↦ h'.1 ▸ h

lemma restrictLT_union (p q : HCond) (α : Stage) :
    (p ∪ q).restrictLT α = p.restrictLT α ∪ q.restrictLT α :=
  filter_union p q _

lemma restrictAt_union (p q : HCond) (α : Stage) (E : Finset ℕ) :
    (p ∪ q).restrictAt α E = p.restrictAt α E ∪ q.restrictAt α E :=
  filter_union p q _

/-- `(p↾(α,E))↾α = p↾α`. -/
lemma restrictLT_restrictAt (p : HCond) (α : Stage) (E : Finset ℕ) :
    (p.restrictAt α E).restrictLT α = p.restrictLT α := by
  rw [restrictAt, restrictLT, filter_filter]
  exact filter_congr p fun β n ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨Or.inl h, h⟩⟩

/-- `(p↾α)↾(α,E) = p↾α`. -/
lemma restrictAt_restrictLT (p : HCond) (α : Stage) (E : Finset ℕ) :
    (p.restrictLT α).restrictAt α E = p.restrictLT α := by
  rw [restrictAt, restrictLT, filter_filter]
  exact filter_congr p fun β n ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inl h⟩⟩

lemma restrictLT_restrictLT (p : HCond) (α α' : Stage) :
    (p.restrictLT α).restrictLT α' = p.restrictLT (min α α') := by
  rw [restrictLT, restrictLT, filter_filter]
  exact filter_congr p fun β n ↦ lt_min_iff.symm

lemma restrictAt_restrictAt (p : HCond) (α : Stage) (E E' : Finset ℕ) :
    (p.restrictAt α E).restrictAt α E' = p.restrictAt α (E ∩ E') := by
  rw [restrictAt, restrictAt, filter_filter]
  refine filter_congr p fun β n ↦ ?_
  simp only [Finset.mem_inter]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact Or.inl h1
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr ⟨h1.1, h1.2, h2.2⟩
  · rintro (h | h)
    · exact ⟨Or.inl h, Or.inl h⟩
    · exact ⟨Or.inr ⟨h.1, h.2.1⟩, Or.inr ⟨h.1, h.2.2⟩⟩

/-- If `p` uses only stages `< α` then `p↾α = p`. -/
lemma restrictLT_eq_self {p : HCond} {α : Stage} (h : ∀ β ∈ p.supp, β < α) :
    p.restrictLT α = p := by
  refine filter_eq_self fun β n hn ↦ h β ?_
  by_contra hβ
  simp [rows_eq_empty_of_not_mem_supp hβ] at hn

/-- If `p` uses only stages `≤ α` and its stage-`α` rows lie in `E` then `p↾(α,E) = p`. -/
lemma restrictAt_eq_self {p : HCond} {α : Stage} {E : Finset ℕ} (h : ∀ β ∈ p.supp, β ≤ α)
    (hE : p.rows α ⊆ E) : p.restrictAt α E = p := by
  refine filter_eq_self fun β n hn ↦ ?_
  have hβ : β ∈ p.supp := by
    by_contra hβ
    simp [rows_eq_empty_of_not_mem_supp hβ] at hn
  rcases (h β hβ).lt_or_eq with h' | rfl
  · exact Or.inl h'
  · exact Or.inr ⟨rfl, hE hn⟩

lemma supp_restrictLT_lt (p : HCond) (α : Stage) : ∀ β ∈ (p.restrictLT α).supp, β < α := by
  intro β hβ
  obtain ⟨n, k, h⟩ := mem_supp.1 hβ
  by_contra hlt
  exact h (restrictLT_apply_of_not_lt p hlt n k)

lemma supp_restrictAt_le (p : HCond) (α : Stage) (E : Finset ℕ) :
    ∀ β ∈ (p.restrictAt α E).supp, β ≤ α := by
  intro β hβ
  obtain ⟨n, k, h⟩ := mem_supp.1 hβ
  by_contra hle
  exact h (restrictAt_apply_of_gt p E (not_le.1 hle) n k)

lemma rows_restrictAt_subset (p : HCond) (α : Stage) (E : Finset ℕ) :
    (p.restrictAt α E).rows α ⊆ E := by
  intro n hn
  obtain ⟨k, h⟩ := mem_rows.1 hn
  by_contra hE
  exact h (restrictAt_apply_self_of_not_mem p α hE k)

/-- If `p↾α ⊆ r` then `r↾α` and `p` are compatible. -/
lemma compatible_restrictLT_of_subset {p r : HCond} {α : Stage} (h : p.restrictLT α ⊆ r) :
    Compatible (r.restrictLT α) p := by
  rintro ⟨β, n, k⟩ v w hv hw
  by_cases hβ : β < α
  · rw [restrictLT_apply_of_lt r hβ] at hv
    have := h (β, n, k) w (by rw [restrictLT_apply_of_lt p hβ]; exact hw)
    simpa using hv.symm.trans this
  · simp [restrictLT_apply_of_not_lt r hβ] at hv

/-! ### The action of `HPerm` on conditions -/

/-- `(π • p) (β, π_β n, k) = π • p (β, n, k)`: rows and values are relabelled. -/
def smul (π : HPerm) (p : HCond) : HCond where
  toFun x := (p (x.1, (π x.1)⁻¹ x.2.1, x.2.2)).map (π • ·)
  finite_supp := by
    refine (p.finite_supp.image fun x : Stage × ℕ × ℕ ↦ (x.1, π x.1 x.2.1, x.2.2)).subset ?_
    rintro ⟨β, n, k⟩ hx
    refine ⟨(β, (π β)⁻¹ n, k), ?_, by simp⟩
    simpa using hx
  typed β n k v h := by
    obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 h
    exact Val.typed_smul.2 (p.typed' hw)

instance : SMul HPerm HCond := ⟨smul⟩

@[simp] lemma smul_apply (π : HPerm) (p : HCond) (β : Stage) (n k : ℕ) :
    (π • p) (β, n, k) = (p (β, (π β)⁻¹ n, k)).map (π • ·) := rfl

lemma smul_apply' (π : HPerm) (p : HCond) (x : Stage × ℕ × ℕ) :
    (π • p) x = (p (x.1, (π x.1)⁻¹ x.2.1, x.2.2)).map (π • ·) := rfl

lemma smul_apply_self (π : HPerm) (p : HCond) (β : Stage) (n k : ℕ) :
    (π • p) (β, π β n, k) = (p (β, n, k)).map (π • ·) := by
  simp

instance : MulAction HPerm HCond where
  one_smul p := ext' fun ⟨β, n, k⟩ ↦ by
    rw [smul_apply]
    have : ((1 : HPerm) • · : Val → Val) = id := funext fun v ↦ one_smul _ v
    rw [this, Option.map_id, id]
    rfl
  mul_smul π σ p := ext' fun ⟨β, n, k⟩ ↦ by
    simp only [smul_apply, Option.map_map]
    have h1 : ((π * σ) • · : Val → Val) = (π • · : Val → Val) ∘ (σ • · : Val → Val) :=
      funext fun v ↦ mul_smul π σ v
    have h2 : ((π * σ) β)⁻¹ n = (σ β)⁻¹ ((π β)⁻¹ n) := by
      rw [Pi.mul_apply, mul_inv_rev, Perm.mul_apply]
    rw [h1, h2]

lemma smul_apply_ne_none {π : HPerm} {p : HCond} {β : Stage} {n k : ℕ} :
    (π • p) (β, n, k) ≠ none ↔ p (β, (π β)⁻¹ n, k) ≠ none := by
  simp

lemma smul_apply_eq_some {π : HPerm} {p : HCond} {β : Stage} {n k : ℕ} {v : Val} :
    (π • p) (β, n, k) = some v ↔ p (β, (π β)⁻¹ n, k) = some (π⁻¹ • v) := by
  rw [smul_apply, Option.map_eq_some_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa using hw
  · intro h
    exact ⟨_, h, by simp⟩

lemma smul_subset_smul {π : HPerm} {p q : HCond} (h : p ⊆ q) : π • p ⊆ π • q := by
  rintro ⟨β, n, k⟩ v hv
  rw [smul_apply_eq_some] at hv ⊢
  exact h _ _ hv

lemma smul_subset_smul_iff {π : HPerm} {p q : HCond} : π • p ⊆ π • q ↔ p ⊆ q := by
  refine ⟨fun h ↦ ?_, smul_subset_smul⟩
  have := smul_subset_smul (π := π⁻¹) h
  simpa [smul_smul] using this

/-- **L1.** The action commutes with unions. -/
lemma smul_union (π : HPerm) (p q : HCond) : π • (p ∪ q) = π • p ∪ π • q := by
  refine ext' fun ⟨β, n, k⟩ ↦ ?_
  simp only [smul_apply, union_apply]
  cases p (β, (π β)⁻¹ n, k) <;> simp

@[simp] lemma smul_empty (π : HPerm) : π • (∅ : HCond) = ∅ := ext' fun ⟨_, _, _⟩ ↦ rfl

/-- **L1.** The action preserves compatibility. -/
lemma Compatible.smul {p q : HCond} (h : Compatible p q) (π : HPerm) :
    Compatible (π • p) (π • q) := by
  rintro ⟨β, n, k⟩ v w hv hw
  rw [smul_apply_eq_some] at hv hw
  exact smul_left_cancel _ (h _ _ _ hv hw)

lemma compatible_smul_iff {π : HPerm} {p q : HCond} :
    Compatible (π • p) (π • q) ↔ Compatible p q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul π⟩
  simpa [smul_smul] using h.smul π⁻¹

lemma supp_smul (π : HPerm) (p : HCond) : (π • p).supp = p.supp := by
  ext β
  simp only [mem_supp, smul_apply_ne_none]
  constructor
  · rintro ⟨n, k, h⟩
    exact ⟨_, k, h⟩
  · rintro ⟨n, k, h⟩
    exact ⟨π β n, k, by simpa using h⟩

lemma mem_rows_smul {π : HPerm} {p : HCond} {β : Stage} {n : ℕ} :
    n ∈ (π • p).rows β ↔ (π β)⁻¹ n ∈ p.rows β := by
  simp only [mem_rows, smul_apply_ne_none]

lemma rows_smul (π : HPerm) (p : HCond) (β : Stage) :
    (π • p).rows β = (p.rows β).image (π β) := by
  ext n
  rw [mem_rows_smul, Finset.mem_image]
  constructor
  · intro h; exact ⟨(π β)⁻¹ n, h, by simp⟩
  · rintro ⟨k, hk, rfl⟩; simpa using hk

lemma mem_lab_smul {π : HPerm} {p : HCond} {ℓ : Label} :
    ℓ ∈ (π • p).lab ↔ π⁻¹ • ℓ ∈ p.lab := by
  rcases ℓ with ⟨β, n⟩
  simp only [mem_lab, smul_label, Pi.inv_apply]
  refine or_congr (exists_congr fun k ↦ smul_apply_ne_none) ?_
  constructor
  · rintro ⟨⟨γ, m, k⟩, hx⟩
    rw [smul_apply_eq_some] at hx
    exact ⟨_, hx⟩
  · rintro ⟨⟨γ, m, k⟩, hx⟩
    refine ⟨(γ, π γ m, k), ?_⟩
    rw [smul_apply_eq_some]
    simpa using hx

/-- `lab (π • p) = π • lab p`. -/
lemma lab_smul (π : HPerm) (p : HCond) : (π • p).lab = p.lab.image (π • ·) := by
  ext ℓ
  rw [mem_lab_smul, Finset.mem_image]
  constructor
  · intro h; exact ⟨_, h, by simp⟩
  · rintro ⟨ℓ', h, rfl⟩; simpa using h

/-- The action commutes with `filter`, relabelling the predicate. -/
lemma smul_filter (π : HPerm) (p : HCond) (P : Stage → ℕ → Prop) :
    π • p.filter P = (π • p).filter fun β n ↦ P β ((π β)⁻¹ n) := by
  refine ext' fun ⟨β, n, k⟩ ↦ ?_
  simp only [smul_apply, filter_apply]
  split_ifs <;> rfl

lemma smul_restrictLT (π : HPerm) (p : HCond) (α : Stage) :
    π • p.restrictLT α = (π • p).restrictLT α :=
  smul_filter π p _

lemma smul_restrictAt (π : HPerm) (p : HCond) (α : Stage) (E : Finset ℕ) :
    π • p.restrictAt α E = (π • p).restrictAt α (E.image (π α)) := by
  rw [restrictAt, smul_filter, restrictAt]
  refine filter_congr _ fun β n ↦ or_congr Iff.rfl ?_
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, Finset.mem_image.2 ⟨_, h, by simp⟩⟩
  · rintro ⟨rfl, h⟩
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h
    exact ⟨rfl, by simpa using hm⟩

end HCond

/-! ### `fix e` and the stage subgroups -/

/-- `fix e`: the elements of `𝒢` fixing every label in `e`. -/
def fix (e : Set Label) : Subgroup HPerm where
  carrier := {π | ∀ ℓ ∈ e, π • ℓ = ℓ}
  one_mem' _ _ := rfl
  mul_mem' hπ hσ ℓ hℓ := by rw [mul_smul, hσ ℓ hℓ, hπ ℓ hℓ]
  inv_mem' hπ ℓ hℓ := by rw [inv_smul_eq_iff, hπ ℓ hℓ]

lemma mem_fix {π : HPerm} {e : Set Label} : π ∈ fix e ↔ ∀ ℓ ∈ e, π • ℓ = ℓ := Iff.rfl

lemma mem_fix' {π : HPerm} {e : Set Label} : π ∈ fix e ↔ ∀ β n, (β, n) ∈ e → π β n = n := by
  rw [mem_fix]
  constructor
  · intro h β n hn
    simpa using h _ hn
  · rintro h ⟨β, n⟩ hn
    simp [h β n hn]

lemma mem_fix_finset {π : HPerm} {e : Finset Label} :
    π ∈ fix (e : Set Label) ↔ ∀ ℓ ∈ e, π • ℓ = ℓ := Iff.rfl

lemma fix_anti {e e' : Set Label} (h : e ⊆ e') : fix e' ≤ fix e :=
  fun _ hπ ℓ hℓ ↦ hπ ℓ (h hℓ)

@[simp] lemma fix_empty : fix ∅ = ⊤ := by
  ext π
  simp [mem_fix]

lemma fix_union (e₁ e₂ : Set Label) : fix (e₁ ∪ e₂) = fix e₁ ⊓ fix e₂ := by
  ext π
  simp only [mem_fix, Set.mem_union, Subgroup.mem_inf]
  exact ⟨fun h ↦ ⟨fun ℓ hℓ ↦ h ℓ (Or.inl hℓ), fun ℓ hℓ ↦ h ℓ (Or.inr hℓ)⟩,
    fun h ℓ hℓ ↦ hℓ.elim (h.1 ℓ) (h.2 ℓ)⟩

lemma fix_finset_union (e₁ e₂ : Finset Label) [DecidableEq Label] :
    fix ((e₁ ∪ e₂ : Finset Label) : Set Label) = fix (e₁ : Set Label) ⊓ fix (e₂ : Set Label) := by
  rw [Finset.coe_union, fix_union]

/-- **Conjugation**: `fix (π • e) = π (fix e) π⁻¹`. -/
lemma mem_fix_image {π σ : HPerm} {e : Set Label} :
    σ ∈ fix ((π • ·) '' e) ↔ π⁻¹ * σ * π ∈ fix e := by
  simp only [mem_fix, Set.forall_mem_image, mul_smul, inv_smul_eq_iff]

lemma mem_fix_finset_image {π σ : HPerm} {e : Finset Label} [DecidableEq Label] :
    σ ∈ fix ((e.image (π • ·) : Finset Label) : Set Label) ↔
      π⁻¹ * σ * π ∈ fix (e : Set Label) := by
  rw [Finset.coe_image, mem_fix_image]

/-- The other form: `π σ π⁻¹ ∈ fix (π • e) ↔ σ ∈ fix e`. -/
lemma conj_mem_fix_image {π σ : HPerm} {e : Set Label} :
    π * σ * π⁻¹ ∈ fix ((π • ·) '' e) ↔ σ ∈ fix e := by
  rw [mem_fix_image]
  simp [mul_assoc]

/-- `Π_α`: the elements that are the identity off stage `α`. -/
def stagePerm (α : Stage) : Subgroup HPerm where
  carrier := {π | ∀ β, β ≠ α → π β = 1}
  one_mem' _ _ := rfl
  mul_mem' hπ hσ β hβ := by rw [Pi.mul_apply, hπ β hβ, hσ β hβ, mul_one]
  inv_mem' hπ β hβ := by rw [Pi.inv_apply, hπ β hβ, inv_one]

/-- `Π_{α,D}`: the elements of `Π_α` fixing the rows in `D` at stage `α`. -/
def stagePermFix (α : Stage) (D : Set ℕ) : Subgroup HPerm where
  carrier := {π | (∀ β, β ≠ α → π β = 1) ∧ ∀ n ∈ D, π α n = n}
  one_mem' := ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  mul_mem' hπ hσ := ⟨(stagePerm α).mul_mem hπ.1 hσ.1, fun n hn ↦ by
    rw [Pi.mul_apply, Perm.mul_apply, hσ.2 n hn, hπ.2 n hn]⟩
  inv_mem' hπ := ⟨(stagePerm α).inv_mem hπ.1, fun n hn ↦ by
    rw [Pi.inv_apply, Perm.inv_eq_iff_eq, hπ.2 n hn]⟩

/-- The elements that are the identity at all stages `< α`. -/
def tailPerm (α : Stage) : Subgroup HPerm where
  carrier := {π | ∀ β, β < α → π β = 1}
  one_mem' _ _ := rfl
  mul_mem' hπ hσ β hβ := by rw [Pi.mul_apply, hπ β hβ, hσ β hβ, mul_one]
  inv_mem' hπ β hβ := by rw [Pi.inv_apply, hπ β hβ, inv_one]

lemma mem_stagePerm {π : HPerm} {α : Stage} : π ∈ stagePerm α ↔ ∀ β, β ≠ α → π β = 1 := Iff.rfl

lemma mem_stagePermFix {π : HPerm} {α : Stage} {D : Set ℕ} :
    π ∈ stagePermFix α D ↔ (∀ β, β ≠ α → π β = 1) ∧ ∀ n ∈ D, π α n = n := Iff.rfl

lemma mem_tailPerm {π : HPerm} {α : Stage} : π ∈ tailPerm α ↔ ∀ β, β < α → π β = 1 := Iff.rfl

lemma stagePermFix_le_stagePerm (α : Stage) (D : Set ℕ) : stagePermFix α D ≤ stagePerm α :=
  fun _ h ↦ h.1

lemma stagePerm_le_tailPerm (α : Stage) : stagePerm α ≤ tailPerm α :=
  fun _ h β hβ ↦ h β hβ.ne

lemma tailPerm_mono {α α' : Stage} (h : α ≤ α') : tailPerm α' ≤ tailPerm α :=
  fun _ hπ β hβ ↦ hπ β (lt_of_lt_of_le hβ h)

lemma stagePermFix_anti (α : Stage) {D D' : Set ℕ} (h : D ⊆ D') :
    stagePermFix α D' ≤ stagePermFix α D :=
  fun _ hπ ↦ ⟨hπ.1, fun n hn ↦ hπ.2 n (h hn)⟩

@[simp] lemma stagePermFix_empty (α : Stage) : stagePermFix α ∅ = stagePerm α := by
  ext π
  simp [mem_stagePermFix, mem_stagePerm]

/-- An element trivial below `α` fixes every label of a stage `< α`. -/
lemma tailPerm_le_fix {α : Stage} {e : Set Label} (h : ∀ ℓ ∈ e, ℓ.1 < α) : tailPerm α ≤ fix e := by
  intro π hπ
  rw [mem_fix']
  intro β n hn
  rw [hπ β (h _ hn)]
  rfl

/-- `Π_α` fixes every label not at stage `α`. -/
lemma stagePerm_le_fix {α : Stage} {e : Set Label} (h : ∀ ℓ ∈ e, ℓ.1 ≠ α) :
    stagePerm α ≤ fix e := by
  intro π hπ
  rw [mem_fix']
  intro β n hn
  rw [hπ β (h _ hn)]
  rfl

/-- `Π_{α,D} ≤ fix e` as soon as the stage-`α` part of `e` lies in `{α} × D`. -/
lemma stagePermFix_le_fix {α : Stage} {D : Set ℕ} {e : Set Label}
    (h : ∀ n, (α, n) ∈ e → n ∈ D) : stagePermFix α D ≤ fix e := by
  intro π hπ
  rw [mem_fix']
  intro β n hn
  by_cases hβ : β = α
  · subst hβ
    exact hπ.2 n (h n hn)
  · rw [hπ.1 β hβ]
    rfl

open Classical in
/-- The element of `Π_α` that is `σ` at stage `α`. -/
noncomputable def single (α : Stage) (σ : Perm ℕ) : HPerm := Pi.mulSingle α σ

@[simp] lemma single_apply_self (α : Stage) (σ : Perm ℕ) : single α σ α = σ := by
  simp [single]

lemma single_apply_of_ne {α β : Stage} (h : β ≠ α) (σ : Perm ℕ) : single α σ β = 1 := by
  simp [single, h]

lemma single_mem_stagePerm (α : Stage) (σ : Perm ℕ) : single α σ ∈ stagePerm α :=
  fun _ hβ ↦ single_apply_of_ne hβ σ

lemma single_mem_stagePermFix {α : Stage} {σ : Perm ℕ} {D : Set ℕ} (h : ∀ n ∈ D, σ n = n) :
    single α σ ∈ stagePermFix α D :=
  ⟨single_mem_stagePerm α σ, fun n hn ↦ by rw [single_apply_self]; exact h n hn⟩

/-- Stage 1's `fix K` embeds as `Π_{α,K}`. -/
lemma single_mem_stagePermFix_of_mem_fix {α : Stage} {σ : Perm ℕ} {K : Finset ℕ}
    (h : σ ∈ OnbCohen.fix K) : single α σ ∈ stagePermFix α (K : Set ℕ) :=
  single_mem_stagePermFix fun n hn ↦ h n hn

lemma mem_stagePerm_iff_eq_single {π : HPerm} {α : Stage} :
    π ∈ stagePerm α ↔ π = single α (π α) := by
  constructor
  · intro h
    funext β
    by_cases hβ : β = α
    · subst hβ; simp
    · rw [h β hβ, single_apply_of_ne hβ]
  · intro h
    rw [h]
    exact single_mem_stagePerm α _

/-! ### Lemma L1: elements fixing `lab p`, stage elements, tail elements -/

namespace HCond

/-- **L1.** An element fixing every label of `p` fixes `p`. -/
theorem smul_eq_self_of_mem_fix {π : HPerm} {p : HCond} (hπ : π ∈ fix (p.lab : Set Label)) :
    π • p = p := by
  rw [mem_fix'] at hπ
  refine ext' fun ⟨β, n, k⟩ ↦ ?_
  rw [smul_apply]
  have key : ∀ m, m ∈ p.rows β → (π β)⁻¹ m = m := fun m hm ↦ by
    rw [Perm.inv_eq_iff_eq]
    exact (hπ β m (Finset.mem_coe.2 (mem_lab_of_mem_rows hm))).symm
  by_cases hn : n ∈ p.rows β
  · rw [key n hn]
    cases hv : p (β, n, k) with
    | none => rfl
    | some v =>
      rcases v with b | ⟨γ, m⟩
      · rfl
      · have := hπ γ m (Finset.mem_coe.2 (mem_lab_of_apply_inr hv))
        simp [this]
  · have hn' : (π β)⁻¹ n ∉ p.rows β := fun h ↦ by
      have h1 := key _ h
      rw [Perm.inv_eq_iff_eq] at h1
      have h2 : (π β)⁻¹ n = n := by
        rw [Perm.inv_eq_iff_eq]
        have := congrArg (π β) h1
        simpa using this
      exact hn (h2 ▸ h)
    rw [apply_eq_none_of_not_mem_rows hn', apply_eq_none_of_not_mem_rows hn]
    rfl

/-- The same with any set of labels containing `lab p`. -/
lemma smul_eq_self_of_mem_fix_of_subset {π : HPerm} {p : HCond} {e : Set Label}
    (he : (p.lab : Set Label) ⊆ e) (hπ : π ∈ fix e) : π • p = p :=
  smul_eq_self_of_mem_fix (fix_anti he hπ)

/-- If `π` is trivial below `α`, it does not change the values of `p` at stages `≤ α`. -/
lemma smul_apply_of_mem_tailPerm {π : HPerm} {α : Stage} (hπ : π ∈ tailPerm α) (p : HCond)
    {β : Stage} (hβ : β ≤ α) (n k : ℕ) : (π • p) (β, n, k) = p (β, (π β)⁻¹ n, k) := by
  rw [smul_apply]
  cases hv : p (β, (π β)⁻¹ n, k) with
  | none => rfl
  | some v =>
    rw [Option.map_some]
    exact congrArg some
      (Val.smul_eq_self (p.typed' hv) fun γ hγ ↦ hπ γ (lt_of_lt_of_le hγ hβ))

/-- **L1 (stage-`α` elements).** If `π ∈ Π_α` and `p` uses only stages `≤ α`, then `π • p` only
renames the row indices at stage `α`: all values are unchanged. -/
theorem smul_apply_of_mem_stagePerm {π : HPerm} {α : Stage} (hπ : π ∈ stagePerm α) {p : HCond}
    (hp : ∀ β ∈ p.supp, β ≤ α) (β : Stage) (n k : ℕ) :
    (π • p) (β, n, k) = p (β, (π β)⁻¹ n, k) := by
  by_cases hβ : β ≤ α
  · exact smul_apply_of_mem_tailPerm (stagePerm_le_tailPerm α hπ) p hβ n k
  · have hs : β ∉ p.supp := fun h ↦ hβ (hp β h)
    rw [smul_apply, apply_eq_none_of_not_mem_supp hs]
    rfl

/-- Off stage `α` nothing changes at all. -/
lemma smul_apply_of_mem_stagePerm_of_ne {π : HPerm} {α : Stage} (hπ : π ∈ stagePerm α)
    {p : HCond} (hp : ∀ β ∈ p.supp, β ≤ α) {β : Stage} (hβ : β ≠ α) (n k : ℕ) :
    (π • p) (β, n, k) = p (β, n, k) := by
  rw [smul_apply_of_mem_stagePerm hπ hp, hπ β hβ]
  rfl

/-- **L1 (tail elements).** If `π` is trivial below `α` then `(π • p)↾α = p↾α`. (Uses the
typing: the values of `p` at stages `< α` point to stages `< α`.) -/
theorem restrictLT_smul_of_mem_tailPerm {π : HPerm} {α : Stage} (hπ : π ∈ tailPerm α)
    (p : HCond) : (π • p).restrictLT α = p.restrictLT α := by
  refine ext' fun ⟨β, n, k⟩ ↦ ?_
  by_cases hβ : β < α
  · rw [restrictLT_apply_of_lt _ hβ, restrictLT_apply_of_lt _ hβ,
      smul_apply_of_mem_tailPerm hπ p hβ.le, hπ β hβ]
    rfl
  · rw [restrictLT_apply_of_not_lt _ hβ, restrictLT_apply_of_not_lt _ hβ]

/-- If `π` is trivial below `α` and fixes the rows in `E` at stage `α`, then
`(π • p)↾(α,E) = p↾(α,E)`. -/
theorem restrictAt_smul_of_mem_tailPerm {π : HPerm} {α : Stage} {E : Finset ℕ}
    (hπ : π ∈ tailPerm α) (hE : ∀ n ∈ E, π α n = n) (p : HCond) :
    (π • p).restrictAt α E = p.restrictAt α E := by
  refine ext' fun ⟨β, n, k⟩ ↦ ?_
  rcases lt_trichotomy β α with hβ | rfl | hβ
  · rw [restrictAt_apply_of_lt _ _ hβ, restrictAt_apply_of_lt _ _ hβ,
      smul_apply_of_mem_tailPerm hπ p hβ.le, hπ β hβ]
    rfl
  · by_cases hn : n ∈ E
    · rw [restrictAt_apply_self _ _ hn, restrictAt_apply_self _ _ hn,
        smul_apply_of_mem_tailPerm hπ p le_rfl]
      have : (π β)⁻¹ n = n := by rw [Perm.inv_eq_iff_eq, hE n hn]
      rw [this]
    · rw [restrictAt_apply_self_of_not_mem _ _ hn, restrictAt_apply_self_of_not_mem _ _ hn]
  · rw [restrictAt_apply_of_gt _ _ hβ, restrictAt_apply_of_gt _ _ hβ]

/-- **L1 (stage-`α` elements).** `(π • p)↾α = p↾α` for `π ∈ Π_α`. -/
theorem restrictLT_smul_of_mem_stagePerm {π : HPerm} {α : Stage} (hπ : π ∈ stagePerm α)
    (p : HCond) : (π • p).restrictLT α = p.restrictLT α :=
  restrictLT_smul_of_mem_tailPerm (stagePerm_le_tailPerm α hπ) p

/-- **L1 (stage-`α` elements).** `(π • p)↾(α,E) = p↾(α,E)` for `π ∈ Π_{α,E}`. -/
theorem restrictAt_smul_of_mem_stagePermFix {π : HPerm} {α : Stage} {E : Finset ℕ}
    (hπ : π ∈ stagePermFix α (E : Set ℕ)) (p : HCond) :
    (π • p).restrictAt α E = p.restrictAt α E :=
  restrictAt_smul_of_mem_tailPerm (stagePerm_le_tailPerm α hπ.1) (fun n hn ↦ hπ.2 n hn) p

/-- For `π ∈ Π_{α,E}`: `π • p↾(α,E) = p↾(α,E)`. -/
lemma smul_restrictAt_of_mem_stagePermFix {π : HPerm} {α : Stage} {E : Finset ℕ}
    (hπ : π ∈ stagePermFix α (E : Set ℕ)) (p : HCond) :
    π • p.restrictAt α E = p.restrictAt α E := by
  have h := restrictAt_smul_of_mem_stagePermFix hπ (p.restrictAt α E)
  rwa [restrictAt_eq_self (p := π • p.restrictAt α E), restrictAt_restrictAt,
    Finset.inter_self] at h
  · intro β hβ
    rw [supp_smul] at hβ
    exact supp_restrictAt_le p α E β hβ
  · rw [rows_smul]
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    have hmE := rows_restrictAt_subset p α E hm
    rw [hπ.2 m hmE]
    exact hmE

/-- For `π` trivial below `α`: `π • p↾α = p↾α`. -/
lemma smul_restrictLT_of_mem_tailPerm {π : HPerm} {α : Stage} (hπ : π ∈ tailPerm α)
    (p : HCond) : π • p.restrictLT α = p.restrictLT α := by
  rw [smul_restrictLT, restrictLT_smul_of_mem_tailPerm hπ]

end HCond

/-! ### Extending finite injections; fresh rows -/

/-- **L1 (extension).** A finite injection `f : Γ → ℕ` with `Γ` and `f[Γ]` disjoint from `K`
extends to an element of `Π_{α,K}`. -/
theorem exists_stagePermFix_extend (α : Stage) (K Γ : Finset ℕ) (f : ℕ → ℕ)
    (hf : Set.InjOn f Γ) (hΓ : ∀ γ ∈ Γ, γ ∉ K) (hfΓ : ∀ γ ∈ Γ, f γ ∉ K) :
    ∃ π ∈ stagePermFix α (K : Set ℕ), ∀ γ ∈ Γ, π α γ = f γ := by
  obtain ⟨σ, hσK, hσ⟩ := exists_perm_fix_extend K Γ f hf hΓ hfΓ
  exact ⟨single α σ, single_mem_stagePermFix_of_mem_fix hσK, fun γ hγ ↦ by
    rw [single_apply_self]; exact hσ γ hγ⟩

/-- A permutation of `ℕ` fixing `K` and moving the finite set `R` (disjoint from `K`) off a
finite set `X`. -/
lemma exists_perm_fix_fresh (K R X : Finset ℕ) (hR : ∀ n ∈ R, n ∉ K) :
    ∃ σ ∈ OnbCohen.fix K, Disjoint (R.image σ) X := by
  classical
  set N := (K ∪ X).sup id + 1 with hN
  have hlt : ∀ n ∈ K ∪ X, n < N := fun n hn ↦
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
  obtain ⟨σ, hσK, hσ⟩ := exists_perm_fix_extend K R (fun n ↦ n + N)
    (fun a _ b _ h ↦ Nat.add_right_cancel h) hR
    (fun n _ h ↦ by have := hlt _ (Finset.mem_union_left _ h); omega)
  refine ⟨σ, hσK, Finset.disjoint_left.2 fun x hx hX ↦ ?_⟩
  obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
  rw [hσ n hn] at hX
  have := hlt _ (Finset.mem_union_right _ hX)
  omega

namespace HCond

/-- **Fresh-row mover** (the combinatorial core of L3). For conditions `p`, `r` and a stage
`α` there is `π`, trivial below `α`, such that at every stage `β ≥ α` the rows of `π • r` are
disjoint from the rows of `p`. -/
theorem exists_tailPerm_rows_disjoint (p r : HCond) (α : Stage) :
    ∃ π ∈ tailPerm α, ∀ β, α ≤ β → Disjoint ((π • r).rows β) (p.rows β) := by
  classical
  have h : ∀ β, ∃ σ : Perm ℕ, Disjoint ((r.rows β).image σ) (p.rows β) := fun β ↦ by
    obtain ⟨σ, -, hσ⟩ := exists_perm_fix_fresh ∅ (r.rows β) (p.rows β) (by simp)
    exact ⟨σ, hσ⟩
  choose σ hσ using h
  refine ⟨fun β ↦ if α ≤ β then σ β else 1, fun β hβ ↦ ?_, fun β hβ ↦ ?_⟩
  · simp [not_le.2 hβ]
  · rw [rows_smul]
    simpa [hβ] using hσ β

/-- If `π` is trivial below `α` and the rows of `π • r` and `p` are disjoint at all stages
`≥ α`, then compatibility of `π • r` with `p` reduces to that of `r↾α` with `p`. No extra
hypothesis is needed. -/
theorem compatible_smul_of_rows_disjoint {p r : HCond} {α : Stage} {π : HPerm}
    (hπ : π ∈ tailPerm α) (hd : ∀ β, α ≤ β → Disjoint ((π • r).rows β) (p.rows β))
    (hc : Compatible (r.restrictLT α) p) : Compatible (π • r) p := by
  rintro ⟨β, n, k⟩ v w hv hw
  by_cases hβ : β < α
  · refine hc (β, n, k) v w ?_ hw
    rw [← restrictLT_smul_of_mem_tailPerm hπ, restrictLT_apply_of_lt _ hβ]
    exact hv
  · exact absurd (mem_rows_of_apply hw)
      (Finset.disjoint_left.1 (hd β (not_lt.1 hβ)) (mem_rows_of_apply hv))

/-- The converse direction: compatibility of `π • r` with `p` always gives that of `r↾α`. -/
lemma compatible_restrictLT_of_compatible_smul {p r : HCond} {α : Stage} {π : HPerm}
    (hπ : π ∈ tailPerm α) (hc : Compatible (π • r) p) : Compatible (r.restrictLT α) p := by
  rw [← restrictLT_smul_of_mem_tailPerm hπ]
  exact hc.mono (restrictLT_subset _ _) (subset_refl p)

/-- **Fresh-row mover, compatibility form.** If `r↾α` is compatible with `p`, some `π` trivial
below `α` makes `π • r` compatible with `p`, with `(π • r)↾α = r↾α`. -/
theorem exists_tailPerm_compatible {p r : HCond} {α : Stage}
    (hc : Compatible (r.restrictLT α) p) :
    ∃ π ∈ tailPerm α, Compatible (π • r) p ∧ (π • r).restrictLT α = r.restrictLT α ∧
      ∀ β, α ≤ β → Disjoint ((π • r).rows β) (p.rows β) := by
  obtain ⟨π, hπ, hd⟩ := exists_tailPerm_rows_disjoint p r α
  exact ⟨π, hπ, compatible_smul_of_rows_disjoint hπ hd hc,
    restrictLT_smul_of_mem_tailPerm hπ r, hd⟩

/-- The form used in L3: if `p↾α ⊆ r` then some `π` trivial below `α` makes `π • r` compatible
with `p`. -/
theorem exists_tailPerm_compatible_of_subset {p r : HCond} {α : Stage}
    (h : p.restrictLT α ⊆ r) :
    ∃ π ∈ tailPerm α, Compatible (π • r) p ∧ (π • r).restrictLT α = r.restrictLT α :=
  let ⟨π, hπ, h1, h2, _⟩ := exists_tailPerm_compatible (compatible_restrictLT_of_subset h)
  ⟨π, hπ, h1, h2⟩

/-- The swap step of L9: if `p` uses only stages `≤ α` and `π ∈ Π_α` moves every row of `p` at
stage `α` either to itself or off the rows of `p`, then `p` and `π • p` are compatible. -/
theorem compatible_smul_of_mem_stagePerm {π : HPerm} {α : Stage} (hπ : π ∈ stagePerm α)
    {p : HCond} (hp : ∀ β ∈ p.supp, β ≤ α)
    (hrow : ∀ n ∈ p.rows α, π α n = n ∨ π α n ∉ p.rows α) : Compatible p (π • p) := by
  rintro ⟨β, n, k⟩ v w hv hw
  rw [smul_apply_of_mem_stagePerm hπ hp] at hw
  by_cases hβ : β = α
  · subst hβ
    have hm := mem_rows_of_apply hw
    have hn := mem_rows_of_apply hv
    rcases hrow _ hm with h | h
    · rw [perm_apply_inv] at h
      rw [← h, hv] at hw
      exact Option.some_injective _ hw
    · rw [perm_apply_inv] at h
      exact absurd hn h
  · rw [hπ β hβ] at hw
    exact Option.some_injective _ (hv.symm.trans hw)

/-! ### One-point conditions -/

open Classical in
/-- The condition with the single entry `(β, n, k) ↦ v`. -/
noncomputable def point (β : Stage) (n k : ℕ) (v : Val) (hv : Val.Typed β v) : HCond where
  toFun x := if x = (β, n, k) then some v else none
  finite_supp := (Set.finite_singleton (β, n, k)).subset fun x hx ↦ by
    simp only [Set.mem_ofPred_eq] at hx
    split_ifs at hx with h
    · exact h
    · exact absurd rfl hx
  typed β' n' k' w h := by
    split_ifs at h with hx
    simp only [Prod.mk.injEq] at hx
    rw [Option.some.injEq] at h
    rw [hx.1, ← h]
    exact hv

lemma point_apply_self {β : Stage} {n k : ℕ} {v : Val} (hv : Val.Typed β v) :
    point β n k v hv (β, n, k) = some v := by
  simp [point]

lemma point_apply_eq_some {β : Stage} {n k : ℕ} {v : Val} (hv : Val.Typed β v)
    {x : Stage × ℕ × ℕ} {w : Val} : point β n k v hv x = some w ↔ x = (β, n, k) ∧ w = v := by
  change (if x = (β, n, k) then some v else none) = some w ↔ _
  split_ifs with h
  · simp [h, eq_comm]
  · simp [h]

lemma point_subset_iff {β : Stage} {n k : ℕ} {v : Val} (hv : Val.Typed β v) {p : HCond} :
    point β n k v hv ⊆ p ↔ p (β, n, k) = some v := by
  constructor
  · intro h
    exact h _ _ (point_apply_self hv)
  · intro h x w hw
    obtain ⟨rfl, rfl⟩ := (point_apply_eq_some hv).1 hw
    exact h

end HCond

/-! ### The generic -/

/-- `p ∈ G` for the generic given by the table `a β n k` (`= c_{β,n}(k)`): every entry of `p`
is matched by `a`. -/
def InG (a : Stage → ℕ → ℕ → Val) (p : HCond) : Prop :=
  ∀ β n k v, p (β, n, k) = some v → a β n k = v

section InG

variable {a : Stage → ℕ → ℕ → Val} {p q : HCond}

lemma InG.mono (hq : InG a q) (h : p ⊆ q) : InG a p :=
  fun β n k v hv ↦ hq β n k v (h _ v hv)

lemma inG_empty : InG a ∅ := fun β n k v h ↦ by simp at h

lemma InG.filter (hp : InG a p) (P : Stage → ℕ → Prop) : InG a (p.filter P) :=
  hp.mono (p.filter_subset P)

lemma InG.restrictLT (hp : InG a p) (α : Stage) : InG a (p.restrictLT α) :=
  hp.mono (p.restrictLT_subset α)

lemma InG.restrictAt (hp : InG a p) (α : Stage) (E : Finset ℕ) : InG a (p.restrictAt α E) :=
  hp.mono (p.restrictAt_subset α E)

lemma InG.union (hp : InG a p) (hq : InG a q) : InG a (p ∪ q) := by
  intro β n k v h
  cases hx : p (β, n, k) with
  | none => simp only [HCond.union_apply, hx, Option.none_or] at h; exact hq β n k v h
  | some w =>
    simp only [HCond.union_apply, hx, Option.some_or, Option.some.injEq] at h
    subst h; exact hp β n k w hx

lemma inG_union_iff (h : HCond.Compatible p q) : InG a (p ∪ q) ↔ InG a p ∧ InG a q :=
  ⟨fun hpq ↦ ⟨hpq.mono (HCond.subset_union_left p q), hpq.mono (HCond.subset_union_right h)⟩,
    fun h ↦ h.1.union h.2⟩

/-- Two conditions in the generic are compatible. -/
lemma InG.compatible (hp : InG a p) (hq : InG a q) : HCond.Compatible p q :=
  fun ⟨β, n, k⟩ v w hv hw ↦ (hp β n k v hv).symm.trans (hq β n k w hw)

lemma inG_point_iff {β : Stage} {n k : ℕ} {v : Val} (hv : Val.Typed β v) :
    InG a (HCond.point β n k v hv) ↔ a β n k = v := by
  constructor
  · intro h
    exact h β n k v (HCond.point_apply_self hv)
  · intro h β' n' k' w hw
    obtain ⟨hx, rfl⟩ := (HCond.point_apply_eq_some hv).1 hw
    simp only [Prod.mk.injEq] at hx
    obtain ⟨rfl, rfl, rfl⟩ := hx
    exact h

/-- **Points of `G`** (replaces Note Lemma 4.4): a condition lies in `G` iff each of its points
does. -/
theorem inG_iff_points :
    InG a p ↔ ∀ β n k v (h : p (β, n, k) = some v), InG a (HCond.point β n k v (p.typed' h)) :=
  forall₄_congr fun _ _ _ _ ↦ forall_congr' fun h ↦ (inG_point_iff (p.typed' h)).symm

/-- The row-matching criterion: `π • p ∈ G` iff for every entry `p (β, n, k) = v`, the table has
`a β (π_β n) k = π • v`. -/
lemma inG_smul_iff {π : HPerm} :
    InG a (π • p) ↔ ∀ β n k v, p (β, n, k) = some v → a β (π β n) k = π • v := by
  constructor
  · intro h β n k v hv
    exact h β (π β n) k (π • v) (by rw [HCond.smul_apply_eq_some]; simpa using hv)
  · intro h β n k v hv
    rw [HCond.smul_apply_eq_some] at hv
    simpa using h β _ k _ hv

end InG

end OnbCohen.HS
