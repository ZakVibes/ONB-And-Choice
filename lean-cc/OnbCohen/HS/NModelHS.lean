import OnbCohen.Hilbert.NDef
import OnbCohen.HS.Definable
import OnbCohen.HS.DefFam

/-!
# Generic `NDef` set-closure helpers and L8 for `NDef` (Push H4e, Step 0)

Generalizes `Hilbert/NModel.lean` from `cohenData` to any transitive `N ⊨ ZF Lset`, and packages
L8 (`HasSupp.of_definable`, `HS/Definable.lean`) for `NDef` relations in the Holy–Schilhan model:

* `sep_mem_of_ndef`: Separation in any transitive `N ⊨ ZF Lset` for `NDef` relations.
* `coll_of_ndef`, `repl_mem_of_ndef`: Collection and Replacement in `N ⊨ ZF Lset` for `NDef`.
* `sUnion_mem_of_ZF`, `powSub_mem_of_ZF`: Union and subset-powerset in `N ⊨ ZF Lset`.
* `hasSupp_of_ndef`, `hasSupp_sep_of_ndef`: L8 (`HasSupp`) for a set uniquely defined or
  separated by an `NDef` relation in `modelNOf S G` (for `hsData`).
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen OnbCohen.Hilbert

section GenericZF

variable {N : ZFSet.{0}}

/-- Free variables `w` (numbered backwards) as an assignment into `N`. -/
def revAsgN {m : ℕ} (w : Fin m → ZFSet.{0}) (hw : ∀ i, w i ∈ N) :
    Fin m → {x // x ∈ N} :=
  fun j ↦ ⟨w (Fin.rev j), hw _⟩

theorem revAsgN_rev {m : ℕ} (w : Fin m → ZFSet.{0}) (hw : ∀ i, w i ∈ N) :
    (fun i ↦ (revAsgN w hw (Fin.rev i)).1) = w := by
  funext i; simp [revAsgN]

variable (hN : N.IsTransitive)
include hN

variable {p : ℕ} {ps : Fin p → {x // x ∈ N}}

/-- **Separation in any transitive `N ⊨ ZF Lset`** for `NDef` relations. -/
theorem sep_mem_of_ndef (hZF : letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) {m : ℕ}
    {R : (Fin (m + 1) → ZFSet.{0}) → Prop} (hR : NDef ps (m + 1) R)
    (w : Fin m → ZFSet.{0}) (hw : ∀ i, w i ∈ N) {x : ZFSet.{0}} (hx : x ∈ N) :
    x.sep (fun z ↦ R (Matrix.vecCons z w)) ∈ N := by
  let := setStr N
  have : SetStructure Lset {z // z ∈ N} (memN N) := Lset.setStructureOf _
  have := hZF
  obtain ⟨φ, hφ⟩ := hR
  have hsep := (realize_separation (L := Lset) (r := memN N) (p + m) φ).1
    (Theory.realize_sentence_of_mem (ZF Lset) (separation_mem_ZF Lset (p + m) φ))
  obtain ⟨y, hy⟩ := hsep (Fin.append ps (revAsgN w hw)) ⟨x, hx⟩
  have key : ∀ z : {z // z ∈ N}, z.1 ∈ y.1 ↔ z.1 ∈ x ∧ R (Matrix.vecCons z.1 w) := by
    intro z
    have h1 := hy z
    rw [← Fin.append_snoc] at h1
    have h2 := hφ (Fin.snoc (α := fun _ ↦ {z // z ∈ N}) (revAsgN w hw) z)
    rw [NDef.snoc_rev, revAsgN_rev] at h2
    exact h1.trans (and_congr Iff.rfl h2)
  have heq : x.sep (fun z ↦ R (Matrix.vecCons z w)) = y.1 := by
    ext z
    rw [ZFSet.mem_sep]
    exact ⟨fun ⟨hz, hRz⟩ ↦ (key ⟨z, hN.mem_trans hz hx⟩).2 ⟨hz, hRz⟩,
      fun hz ↦ (key ⟨z, hN.mem_trans hz y.2⟩).1 hz⟩
  exact heq ▸ y.2

/-- **Collection in any transitive `N ⊨ ZF Lset`** for `NDef` relations. -/
theorem coll_of_ndef (hZF : letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) {m : ℕ}
    {R : (Fin (m + 2) → ZFSet.{0}) → Prop} (hR : NDef ps (m + 2) R)
    (w : Fin m → ZFSet.{0}) (hw : ∀ i, w i ∈ N) {A : ZFSet.{0}} (hA : A ∈ N)
    (htot : ∀ x ∈ A, ∃ y ∈ N, R (Matrix.vecCons y (Matrix.vecCons x w))) :
    ∃ B ∈ N, ∀ x ∈ A, ∃ y ∈ B, R (Matrix.vecCons y (Matrix.vecCons x w)) := by
  let := setStr N
  have : SetStructure Lset {z // z ∈ N} (memN N) := Lset.setStructureOf _
  have := hZF
  obtain ⟨φ, hφ⟩ := hR
  have key : ∀ x y : {z // z ∈ N},
      φ.Realize default (Fin.snoc (Fin.snoc (Fin.append ps (revAsgN w hw)) x) y) ↔
        R (Matrix.vecCons y.1 (Matrix.vecCons x.1 w)) := by
    intro x y
    rw [← Fin.append_snoc, ← Fin.append_snoc]
    refine (hφ _).trans ?_
    rw [NDef.snoc_rev, NDef.snoc_rev, revAsgN_rev]
  have hcoll := (realize_collection (L := Lset) (r := memN N) (p + m) φ).1
    (Theory.realize_sentence_of_mem (ZF Lset) (collection_mem_ZF Lset (p + m) φ))
  obtain ⟨B, hB⟩ := hcoll (Fin.append ps (revAsgN w hw)) ⟨A, hA⟩ fun x hx ↦ by
    obtain ⟨y, hy, hR⟩ := htot x.1 hx
    exact ⟨⟨y, hy⟩, (key x ⟨y, hy⟩).2 hR⟩
  refine ⟨B.1, B.2, fun x hx ↦ ?_⟩
  obtain ⟨y, hyB, hy⟩ := hB ⟨x, hN.mem_trans hx hA⟩ hx
  exact ⟨y.1, hyB, (key _ y).1 hy⟩

omit hN in
/-- Helper `∃ x ∈ v₁, R(v₀, x, v₂, …)` for Replacement. -/
theorem ndef_exImage {m : ℕ} {R : (Fin (m + 2) → ZFSet.{0}) → Prop} (hR : NDef ps (m + 2) R) :
    NDef ps (m + 2) fun v ↦ ∃ x ∈ N, x ∈ v 1 ∧
      R (Matrix.vecCons (v 0) (Matrix.vecCons x fun j ↦ v j.succ.succ)) := by
  have h1 := (NDef.mem ps (k := m + 3) (.inr 0) (.inr 2)).and
    (hR.subst (Fin.cons (.inr 1) (Fin.cons (.inr 0) fun j ↦ .inr j.succ.succ.succ)))
  refine h1.exN.of_iff fun v _ ↦ ?_
  refine exists_congr fun x ↦ and_congr Iff.rfl (and_congr (by simp) (iff_of_eq ?_))
  congr 1
  funext j
  refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun j ↦ ?_) j) j <;> simp

/-- **Replacement in any transitive `N ⊨ ZF Lset`** for `NDef` relations. -/
theorem repl_mem_of_ndef (hZF : letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) {m : ℕ}
    {R : (Fin (m + 2) → ZFSet.{0}) → Prop} (hR : NDef ps (m + 2) R)
    (w : Fin m → ZFSet.{0}) (hw : ∀ i, w i ∈ N) {A : ZFSet.{0}} (hA : A ∈ N)
    (htot : ∀ x ∈ A, ∃ y ∈ N, R (Matrix.vecCons y (Matrix.vecCons x w)))
    (huniq : ∀ x ∈ A, ∀ y ∈ N, ∀ y' ∈ N,
      R (Matrix.vecCons y (Matrix.vecCons x w)) →
        R (Matrix.vecCons y' (Matrix.vecCons x w)) → y = y') :
    ∃ C ∈ N, ∀ y, y ∈ C ↔
      y ∈ N ∧ ∃ x ∈ A, R (Matrix.vecCons y (Matrix.vecCons x w)) := by
  obtain ⟨B, hB, hBA⟩ := coll_of_ndef hN hZF hR w hw hA htot
  have hs := sep_mem_of_ndef hN hZF (ndef_exImage hR) (Matrix.vecCons A w)
    (fun i ↦ Fin.cases hA (fun j ↦ hw j) i) hB
  refine ⟨_, hs, fun y ↦ ?_⟩
  rw [ZFSet.mem_sep]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_succ]
  constructor
  · rintro ⟨hyB, x, -, hxA, hRy⟩
    exact ⟨hN.mem_trans hyB hB, x, hxA, hRy⟩
  · rintro ⟨hy, x, hxA, hRy⟩
    obtain ⟨y', hy'B, hR'⟩ := hBA x hxA
    have hy'N := hN.mem_trans hy'B hB
    rw [huniq x hxA y hy y' hy'N hRy hR']
    exact ⟨hy'B, x, hN.mem_trans hxA hA, hxA, hR'⟩

/-- **Union in any transitive `N ⊨ ZF Lset`.** -/
theorem sUnion_mem_of_ZF (hZF : letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) {x : ZFSet.{0}}
    (hx : x ∈ N) : ⋃₀ x ∈ N := by
  obtain ⟨U, hUN, hU⟩ := exists_sUnion_superset hN hZF hx
  let ps0 : Fin 0 → {z // z ∈ N} := Fin.elim0
  have hR : NDef ps0 2 fun v ↦ ∃ Y ∈ N, Y ∈ v 1 ∧ v 0 ∈ Y :=
    ((NDef.mem ps0 (k := 3) (.inr 0) (.inr 2)).and (NDef.mem ps0 (.inr 1) (.inr 0))).exN.of_iff
      fun v _ ↦ by simp
  have hs := sep_mem_of_ndef hN hZF hR ![x] (fun i ↦ by fin_cases i; exact hx) hUN
  convert hs using 1
  ext z
  simp only [ZFSet.mem_sUnion, ZFSet.mem_sep, Matrix.cons_val_one, Matrix.cons_val_zero]
  constructor
  · rintro ⟨Y, hY, hzY⟩
    exact ⟨hU Y hY z hzY, Y, hN.mem_trans hY hx, hY, hzY⟩
  · rintro ⟨-, Y, -, hY, hzY⟩
    exact ⟨Y, hY, hzY⟩

/-- **Subsets of `A` lying in `N` form a set of `N`** (Power set + Separation). -/
theorem powSub_mem_of_ZF (hZF : letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) {A : ZFSet.{0}}
    (hA : A ∈ N) : ∃ PA ∈ N, ∀ e, e ∈ PA ↔ e ∈ N ∧ e ⊆ A := by
  obtain ⟨P, hPN, hP⟩ := exists_powerset_superset hZF hA
  let ps0 : Fin 0 → {z // z ∈ N} := Fin.elim0
  have hR : NDef ps0 2 fun v ↦ ∀ z ∈ N, z ∈ v 0 → z ∈ v 1 :=
    ((NDef.mem ps0 (k := 3) (.inr 0) (.inr 1)).imp
      (NDef.mem ps0 (.inr 0) (.inr 2))).allN.of_iff fun v _ ↦ by simp
  refine ⟨_, sep_mem_of_ndef hN hZF hR ![A] (fun i ↦ by fin_cases i; exact hA) hPN,
    fun e ↦ ?_⟩
  rw [ZFSet.mem_sep]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨he, hsub⟩
    have heN := hN.mem_trans he hPN
    exact ⟨heN, fun z hz ↦ hsub z (hN.mem_trans hz heN) hz⟩
  · rintro ⟨heN, hsub⟩
    exact ⟨hP e heN fun w hw ↦ hsub hw, fun z _ hz ↦ hsub hz⟩

end GenericZF

/-! ### HS-model wrappers and L8 (`HasSupp`) for `NDef` -/

section HSSupp

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- **L8 (`HasSupp`) for `NDef`**: if `y ∈ modelNOf S G` is the unique solution in `N` of an
`NDef` predicate whose parameters all have support `e`, then `y` has support `e`. -/
theorem hasSupp_of_ndef (hG : IsGenericM S G) {p : ℕ}
    {ps : Fin p → {x // x ∈ modelNOf S G}} {e : Set Label}
    (hps : ∀ i, HasSupp S G e (ps i).1) {R : (Fin 1 → ZFSet.{0}) → Prop} (hR : NDef ps 1 R)
    {y : ZFSet.{0}} (hy : y ∈ modelNOf S G) (huniq : ∀ z ∈ modelNOf S G, R ![z] ↔ z = y) :
    HasSupp S G e y := by
  obtain ⟨φ, hφ⟩ := hR
  refine HasSupp.of_definable hG φ ps hps ⟨y, hy⟩ fun z ↦ ?_
  have h1 := hφ ![z]
  rw [Fin.append_right_eq_snoc] at h1
  refine h1.trans ?_
  have he : (fun i : Fin 1 ↦ (![z] (Fin.rev i)).1) = ![z.1] := by
    funext i; fin_cases i; rfl
  rw [he, huniq z.1 z.2, Subtype.ext_iff]

/-- **L8 for a set defined by its members via `NDef`**: if `Y ∈ N` satisfies
`∀ z, z ∈ Y ↔ R ![z]` for an `NDef` relation with parameters of support `e`, then `Y` has
support `e`. -/
theorem hasSupp_set_of_ndef (hG : IsGenericM S G) {p : ℕ}
    {ps : Fin p → {x // x ∈ modelNOf S G}} {e : Set Label}
    (hps : ∀ i, HasSupp S G e (ps i).1) {R : (Fin 1 → ZFSet.{0}) → Prop} (hR : NDef ps 1 R)
    {Y : ZFSet.{0}} (hY : Y ∈ modelNOf S G) (hmem : ∀ z, z ∈ Y ↔ R ![z]) :
    HasSupp S G e Y := by
  have hN : (modelNOf S G).IsTransitive := isTransitive_modelNOf
  have hR' : NDef ps 1 fun v ↦ ∀ z ∈ modelNOf S G, z ∈ v 0 ↔ R ![z] :=
    ((NDef.mem ps (k := 2) (.inr 0) (.inr 1)).iff (hR.subst ![.inr 0])).allN.of_iff fun v _ ↦ by
      refine forall₂_congr fun z _ ↦ iff_congr (by simp) (iff_of_eq ?_)
      congr 1; funext i; fin_cases i; rfl
  refine hasSupp_of_ndef hG hps hR' hY fun Z hZ ↦ ?_
  simp only [Matrix.cons_val_zero]
  constructor
  · intro H
    ext z
    exact ⟨fun hz ↦ (hmem z).2 ((H z (hN.mem_trans hz hZ)).1 hz),
      fun hz ↦ (H z (hN.mem_trans hz hY)).2 ((hmem z).1 hz)⟩
  · rintro rfl z _
    exact hmem z

end HSSupp

end OnbCohen.HS
