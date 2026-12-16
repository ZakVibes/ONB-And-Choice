import OnbCohen.Hilbert.M3.CpxMul
import OnbCohen.Hilbert.M3.CpxOrder

/-!
# Bounded quantifiers and graph values for the M3 space clauses

All indices are in the backwards order of `DefBy`. A graph value is introduced using the raw
graph atom. Its meaning requires only the function and range properties of that graph.
-/

open FirstOrder Language ZFSet OnbCohen.Forcing OnbCohen.Cohen

namespace OnbCohen.Hilbert

variable {N : ZFSet.{0}} {k : ℕ}

/-- Substitute backwards variables. -/
abbrev atSlots {m : ℕ} (φ : Lset.BoundedFormula Empty m) (ρ : Fin m → Fin k) :=
  reindex φ (Fin.rev ∘ ρ ∘ Fin.rev)

/-- Membership in a backwards variable context. -/
abbrev memAt (x X : Fin k) : Lset.BoundedFormula Empty k :=
  Term.mem (bv Lset (Fin.rev x)) (bv Lset (Fin.rev X))

/-- Equality in a backwards variable context. -/
abbrev eqAt (x y : Fin k) : Lset.BoundedFormula Empty k :=
  Term.bdEqual (bv Lset (Fin.rev x)) (bv Lset (Fin.rev y))

/-- Introduce an element of the set at slot `X`. -/
abbrev allInBF (X : Fin k) (φ : Lset.BoundedFormula Empty (k + 1)) :
    Lset.BoundedFormula Empty k :=
  ∀' ((memAt 0 X.succ).imp φ)

/-- Existential version of `allInBF`. -/
abbrev exInBF (X : Fin k) (φ : Lset.BoundedFormula Empty (k + 1)) :
    Lset.BoundedFormula Empty k :=
  ∃' (memAt 0 X.succ ⊓ φ)

namespace DefByOn

variable {C : (Fin k → ZFSet.{0}) → Prop} {R : (Fin (k + 1) → ZFSet.{0}) → Prop}
  {φ : Lset.BoundedFormula Empty (k + 1)}

/-- A bounded universal quantifier; transitivity removes the redundant model membership. -/
theorem allIn (hN : N.IsTransitive) (X : Fin k)
    (h : DefByOn N (fun u ↦ C (Matrix.vecTail u) ∧ u 0 ∈ u X.succ) φ R) :
    DefByOn N C (allInBF X φ) fun v ↦ ∀ x ∈ v X, R (Matrix.vecCons x v) := by
  refine (DefByOn.all_of ((DefBy.mem 0 X.succ).defByOn _) h).of_iff ?_
  intro v hv _
  exact ⟨fun h x hx ↦ h x (hN.mem_trans hx (hv X)) hx, fun h x _ hx ↦ h x hx⟩

/-- A bounded existential quantifier; transitivity removes the redundant model membership. -/
theorem exIn (hN : N.IsTransitive) (X : Fin k)
    (h : DefByOn N (fun u ↦ C (Matrix.vecTail u) ∧ u 0 ∈ u X.succ) φ R) :
    DefByOn N C (exInBF X φ) fun v ↦ ∃ x ∈ v X, R (Matrix.vecCons x v) := by
  refine (DefByOn.ex_of ((DefBy.mem 0 X.succ).defByOn _) h).of_iff ?_
  intro v hv _
  exact ⟨fun ⟨x, _, hx, hr⟩ ↦ ⟨x, hx, hr⟩, fun ⟨x, hx, hr⟩ ↦
    ⟨x, hN.mem_trans hx (hv X), hx, hr⟩⟩

end DefByOn

/-- Introduce the value of a binary graph at the given arguments. -/
@[irreducible]
def binaryValueBF (a b g : Fin k) (φ : Lset.BoundedFormula Empty (k + 1)) :
    Lset.BoundedFormula Empty k :=
  ∃' (reindex pairPairInBF (Fin.rev ∘ ![a.succ, b.succ, 0, g.succ]) ⊓ φ)

/-- Totality and uniqueness give the meaning of an existential graph-value witness. -/
theorem defByOn_binaryValueBF (hN : N.IsTransitive) (a b g : Fin k)
    {C : (Fin k → ZFSet.{0}) → Prop} {D R : (Fin (k + 1) → ZFSet.{0}) → Prop}
    {φ : Lset.BoundedFormula Empty (k + 1)}
    (hfun : ∀ v, C v → ∃ S, IsFunOn S (v g) ∧ ZFSet.pair (v a) (v b) ∈ S)
    (hguard : ∀ v, C v → D (Matrix.vecCons (funApp (v g) (ZFSet.pair (v a) (v b))) v))
    (hφ : DefByOn N D φ R) :
    DefByOn N C (binaryValueBF a b g φ) fun v ↦
      R (Matrix.vecCons (funApp (v g) (ZFSet.pair (v a) (v b))) v) := by
  rw [binaryValueBF]
  have body := hφ.mono (C' := fun u ↦ C (Matrix.vecTail u) ∧
      ZFSet.pair (ZFSet.pair (u a.succ) (u b.succ)) (u 0) ∈ u g.succ) (by
    intro u _ hu
    obtain ⟨S, hf, hab⟩ := hfun (Matrix.vecTail u) hu.1
    have he := funApp_eq_of_mem hf hab hu.2
    have hd := hguard (Matrix.vecTail u) hu.1
    rw [he] at hd
    change D (Matrix.vecCons (Matrix.vecHead u) (Matrix.vecTail u)) at hd
    simpa only [Matrix.cons_head_tail] using hd)
  refine (DefByOn.ex_of ((DefBy.pairPairIn hN a.succ b.succ 0 g.succ).defByOn _) body).of_iff ?_
  intro v hv hC
  obtain ⟨S, hf, hab⟩ := hfun v hC
  refine ⟨?_, ?_⟩
  · rintro ⟨r, _, hr, hR⟩
    rwa [funApp_eq_of_mem hf hab hr]
  · intro hR
    have hr := pair_funApp_mem hf hab
    exact ⟨_, (mem_of_pair_mem_N hN (hN.mem_trans hr (hv g))).2, hr, hR⟩

/-- A binary function graph with specified domain factors and range. -/
abbrev BinaryGraphOn (L R S g : ZFSet.{0}) : Prop :=
  IsFunOn (ZFSet.prod L R) g ∧ g ⊆ ZFSet.prod (ZFSet.prod L R) S

/-- Introduce a graph value and record its range membership in the continuation's guard. -/
theorem defByOn_binaryValueIn (hN : N.IsTransitive) (a b g : Fin k)
    {C : (Fin k → ZFSet.{0}) → Prop} (L R S : (Fin k → ZFSet.{0}) → ZFSet.{0})
    {φ : Lset.BoundedFormula Empty (k + 1)} {P : (Fin (k + 1) → ZFSet.{0}) → Prop}
    (hg : ∀ v, C v → BinaryGraphOn (L v) (R v) (S v) (v g))
    (ha : ∀ v, C v → v a ∈ L v) (hb : ∀ v, C v → v b ∈ R v)
    (hφ : DefByOn N (fun u ↦ C (Matrix.vecTail u) ∧ u 0 ∈ S (Matrix.vecTail u)) φ P) :
    DefByOn N C (binaryValueBF a b g φ) fun v ↦
      P (Matrix.vecCons (funApp (v g) (ZFSet.pair (v a) (v b))) v) :=
  defByOn_binaryValueBF hN a b g
    (fun v hv ↦ ⟨_, (hg v hv).1, ZFSet.pair_mem_prod.2 ⟨ha v hv, hb v hv⟩⟩)
    (fun v hv ↦ ⟨hv, funApp_mem_codomain (hg v hv).1 (hg v hv).2
      (ZFSet.pair_mem_prod.2 ⟨ha v hv, hb v hv⟩)⟩) hφ

/-- Introduce both coordinates of a pair, placing its second coordinate at slot zero. -/
@[irreducible]
def pairPartsBF (p : Fin k) (φ : Lset.BoundedFormula Empty (k + 1 + 1)) :
    Lset.BoundedFormula Empty k :=
  ∃' (∃' (reindex isPairBF (Fin.rev ∘ ![p.succ.succ, 1, 0]) ⊓ φ))

/-- The pair atom ensures both coordinates lie in the model. -/
theorem defByOn_pairPartsBF (hN : N.IsTransitive) (p : Fin k)
    {C : (Fin k → ZFSet.{0}) → Prop} {φ : Lset.BoundedFormula Empty (k + 1 + 1)}
    {R : (Fin (k + 1 + 1) → ZFSet.{0}) → Prop}
    (hφ : DefByOn N (fun u ↦ C (Matrix.vecTail (Matrix.vecTail u))) φ R) :
    DefByOn N C (pairPartsBF p φ) fun v ↦
      ∃ a b, v p = ZFSet.pair a b ∧ R (Matrix.vecCons b (Matrix.vecCons a v)) := by
  rw [pairPartsBF]
  have hh := DefByOn.ex_tail (C := C) (DefByOn.ex_tail (C := C ∘ Matrix.vecTail)
    (((DefBy.isPair hN p.succ.succ 1 0).defByOn
      (fun u ↦ C (Matrix.vecTail (Matrix.vecTail u)))).and hφ))
  refine hh.of_iff ?_
  intro v hv _
  refine ⟨?_, ?_⟩
  · rintro ⟨a, _, b, _, hp, hR⟩
    exact ⟨a, b, hp, hR⟩
  · rintro ⟨a, b, hp, hR⟩
    have hm := mem_of_pair_mem_N hN (hp ▸ hv p)
    exact ⟨a, hm.1, b, hm.2, hp, hR⟩

end OnbCohen.Hilbert
