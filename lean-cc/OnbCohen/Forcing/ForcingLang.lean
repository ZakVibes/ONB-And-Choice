import OnbCohen.Forcing.Forcing
import OnbCohen.Forcing.Hull
import OnbCohen.Forcing.NameRank

/-!
# The forcing language `Lfrc D`, its hull and the transported forcing symbols

For symmetric forcing data `D : SymForcingData 𝒢` this file sets up the expanded language
`L⁺ = Lset.sum (Lfrc D)` of the Stage 3 design (§2 item 3, §10 item 3) and applies the generic
hull-and-collapse construction of `OnbCohen.Forcing.Hull` to it.

## The language

`Lfrc D` is relational, with the symbols (`FrcRel`)
* `P` (arity 1): `x ∈ D.P`;
* `le` (arity 2): `D.le x y` (`x` is stronger than `y`; only meaningful on `P`);
* `one` (arity 1): `x = D.one`;
* `isName` (arity 1): `D.IsName x`;
* `hs` (arity 1): `D.HS x` (hereditarily symmetric);
* `chk` (arity 2): `y = D.chk x` (the check-name function, as a relation of `x` and `y`);
* `nrkLt` (arity 2): `nrk x < nrk y` (the intrinsic name rank of `NameRank.lean`; Push 18);
* `stab` (arity 2, arguments `![e, x]`): every `π ∈ D.sgOf e` fixes `x`, `D.actName π x = x`
  (Push 18);
* `actR` (arity 3, arguments `![g, σ, τ]`): `τ = D.actName (D.gOf g) σ` (Push 22);
* `cactR` (arity 3, arguments `![g, p, r]`): `r = D.act (D.gOf g) p` (Push 22);
* `inSg` (arity 2, arguments `![g, e]`): `D.gOf g ∈ D.sgOf e` (Push 22);
* `wo` (arity 2, arguments `![x, y]`): `WellOrderingRel x y` on `ZFSet.{0}` (Push 22);
* `frc φ` (arity `n + 1`) for every `n` and every `φ : Lset.BoundedFormula Empty n`:
  `frc φ (Fin.cons p xs)` means `D.Frc p φ default xs`, i.e. **the first argument is the
  condition and the remaining `n` arguments are the names** assigned to `φ`'s variables
  `&0, …, &(n-1)` (see `relMap_frc`).

Every symbol has **finite arity**, as audit O8 (design §10 item 3) requires: the forcing relation
for a formula is a relation between a condition and finitely many names, so it can be transported
to the collapsed model.

The language itself does not depend on `D` (`Lfrc D` unfolds to the same language for every
`D`); the argument `D` only tags it, so that its interpretation on `ZFSet.{0}` can be a global
instance found from the language (`instStructureZFSet`). This does not put a new structure on
`ZFSet` for any other language.

## The hull and the transported symbols

For an elementary substructure `S` of V in the language `Lset.sum (Lfrc D)` (e.g.
`D.hull s hs`, a countable one containing `s`), the collapsed model `Hull.Model S` carries the
transported relations `PM`, `leM`, `oneM`, `IsNameM`, `HSM`, `chkM`, `frcM φ`. At collapsed
arguments they mean the original relations of V at the original elements (`PM_collapse`, …,
`frcM_collapse`). The truth lemma (Push 15) must be proved from these transported relations, not
from `D.Frc` re-evaluated at collapsed names (design §10 item 3).
-/

open FirstOrder FirstOrder.Language

namespace OnbCohen.Forcing

/-- The relation symbols of the forcing language (see the module docstring for their meaning). -/
inductive FrcRel : ℕ → Type
  | /-- `x ∈ P` -/ P : FrcRel 1
  | /-- `x ≤ y` -/ le : FrcRel 2
  | /-- `x = 1` -/ one : FrcRel 1
  | /-- `x` is a name -/ isName : FrcRel 1
  | /-- `x` is hereditarily symmetric -/ hs : FrcRel 1
  | /-- `y = x̌`, arguments `![x, y]` -/ chk : FrcRel 2
  | /-- `nrk x < nrk y`, arguments `![x, y]` -/ nrkLt : FrcRel 2
  | /-- `x` is fixed by the subgroup coded by `e`, arguments `![e, x]` -/ stab : FrcRel 2
  | /-- `τ = D.actName (D.gOf g) σ`, arguments `![g, σ, τ]` -/ actR : FrcRel 3
  | /-- `r = D.act (D.gOf g) p`, arguments `![g, p, r]` -/ cactR : FrcRel 3
  | /-- `D.gOf g ∈ D.sgOf e`, arguments `![g, e]` -/ inSg : FrcRel 2
  | /-- `WellOrderingRel x y` on `ZFSet.{0}`, arguments `![x, y]` -/ wo : FrcRel 2
  | /-- `p ⊩ φ[xs]`, arguments `Fin.cons p xs` -/ frc {n : ℕ} (φ : Lset.BoundedFormula Empty n) :
      FrcRel (n + 1)

instance : Countable (Σ n, FrcRel n) := by
  let f : (Σ n, FrcRel n) → Fin 12 ⊕ (Σ n, Lset.BoundedFormula Empty n)
    | ⟨_, .P⟩ => Sum.inl 0
    | ⟨_, .le⟩ => Sum.inl 1
    | ⟨_, .one⟩ => Sum.inl 2
    | ⟨_, .isName⟩ => Sum.inl 3
    | ⟨_, .hs⟩ => Sum.inl 4
    | ⟨_, .chk⟩ => Sum.inl 5
    | ⟨_, .nrkLt⟩ => Sum.inl 6
    | ⟨_, .stab⟩ => Sum.inl 7
    | ⟨_, .actR⟩ => Sum.inl 8
    | ⟨_, .cactR⟩ => Sum.inl 9
    | ⟨_, .inSg⟩ => Sum.inl 10
    | ⟨_, .wo⟩ => Sum.inl 11
    | ⟨_, @FrcRel.frc n φ⟩ => Sum.inr ⟨n, φ⟩
  refine Function.Injective.countable (f := f) ?_
  rintro ⟨_, r₁⟩ ⟨_, r₂⟩ h
  cases r₁ <;> cases r₂ <;> simp [f] at h ⊢
  rcases h with ⟨rfl, h⟩
  cases h
  exact ⟨rfl, HEq.rfl⟩

namespace SymForcingData

variable {𝒢 : Type} [Group 𝒢] (D : SymForcingData 𝒢)

/-- The forcing language of `D`: relational, symbols `FrcRel` (the argument `D` is only a tag,
see the module docstring). -/
@[nolint unusedArguments]
def Lfrc (_D : SymForcingData 𝒢) : FirstOrder.Language.{0, 0} := ⟨fun _ ↦ Empty, FrcRel⟩

instance : (Lfrc D).IsRelational := fun _ ↦ (inferInstance : IsEmpty Empty)

instance : Countable (Lfrc D).Symbols := by
  change Countable ((Σ l, Empty) ⊕ (Σ l, FrcRel l))
  infer_instance

/-- The interpretation of the forcing symbols on V = `ZFSet.{0}`. -/
def frcRelMap : {n : ℕ} → FrcRel n → (Fin n → ZFSet.{0}) → Prop
  | _, .P, x => x 0 ∈ D.P
  | _, .le, x => D.le (x 0) (x 1)
  | _, .one, x => x 0 = D.one
  | _, .isName, x => D.IsName (x 0)
  | _, .hs, x => D.HS (x 0)
  | _, .chk, x => x 1 = D.chk (x 0)
  | _, .nrkLt, x => nrk (x 0) < nrk (x 1)
  | _, .stab, x => ∀ π ∈ D.sgOf (x 0), D.actName π (x 1) = x 1
  | _, .actR, x => x 2 = D.actName (D.gOf (x 0)) (x 1)
  | _, .cactR, x => x 2 = D.act (D.gOf (x 0)) (x 1)
  | _, .inSg, x => D.gOf (x 0) ∈ D.sgOf (x 1)
  | _, .wo, x => WellOrderingRel (x 0) (x 1)
  | _, .frc φ, x => D.Frc (x 0) φ default (Fin.tail x)

/-- V = `ZFSet.{0}` as an `Lfrc D`-structure. -/
instance instStructureZFSet : (Lfrc D).Structure ZFSet.{0} where
  funMap f _ := isEmptyElim (α := Empty) f
  RelMap := D.frcRelMap

/-! ### The symbols, and how they are interpreted on V -/

/-- The symbol `P`. -/
def rP : (Lfrc D).Relations 1 := FrcRel.P
/-- The symbol `le`. -/
def rLe : (Lfrc D).Relations 2 := FrcRel.le
/-- The symbol `one`. -/
def rOne : (Lfrc D).Relations 1 := FrcRel.one
/-- The symbol `isName`. -/
def rIsName : (Lfrc D).Relations 1 := FrcRel.isName
/-- The symbol `hs`. -/
def rHS : (Lfrc D).Relations 1 := FrcRel.hs
/-- The symbol `chk` (`chk ![x, y]` means `y = x̌`). -/
def rChk : (Lfrc D).Relations 2 := FrcRel.chk
/-- The symbol `nrkLt` (`nrkLt ![x, y]` means `nrk x < nrk y`). -/
def rNrkLt : (Lfrc D).Relations 2 := FrcRel.nrkLt
/-- The symbol `stab` (`stab ![e, x]` means that every `π ∈ D.sgOf e` fixes `x`). -/
def rStab : (Lfrc D).Relations 2 := FrcRel.stab
/-- The symbol `actR` (`actR ![g, σ, τ]` means `τ = D.actName (D.gOf g) σ`). -/
def rActR : (Lfrc D).Relations 3 := FrcRel.actR
/-- The symbol `cactR` (`cactR ![g, p, r]` means `r = D.act (D.gOf g) p`). -/
def rCactR : (Lfrc D).Relations 3 := FrcRel.cactR
/-- The symbol `inSg` (`inSg ![g, e]` means `D.gOf g ∈ D.sgOf e`). -/
def rInSg : (Lfrc D).Relations 2 := FrcRel.inSg
/-- The symbol `wo` (`wo ![x, y]` means `WellOrderingRel x y`). -/
def rWo : (Lfrc D).Relations 2 := FrcRel.wo
/-- The symbol `frc φ` (arguments: the condition, then `n` names). -/
def rFrc {n : ℕ} (φ : Lset.BoundedFormula Empty n) : (Lfrc D).Relations (n + 1) := FrcRel.frc φ

@[simp] theorem relMap_P (x : Fin 1 → ZFSet.{0}) : Structure.RelMap D.rP x ↔ x 0 ∈ D.P := Iff.rfl

@[simp] theorem relMap_le (x : Fin 2 → ZFSet.{0}) :
    Structure.RelMap D.rLe x ↔ D.le (x 0) (x 1) := Iff.rfl

@[simp] theorem relMap_one (x : Fin 1 → ZFSet.{0}) :
    Structure.RelMap D.rOne x ↔ x 0 = D.one := Iff.rfl

@[simp] theorem relMap_isName (x : Fin 1 → ZFSet.{0}) :
    Structure.RelMap D.rIsName x ↔ D.IsName (x 0) := Iff.rfl

@[simp] theorem relMap_hs (x : Fin 1 → ZFSet.{0}) : Structure.RelMap D.rHS x ↔ D.HS (x 0) :=
  Iff.rfl

@[simp] theorem relMap_chk (x : Fin 2 → ZFSet.{0}) :
    Structure.RelMap D.rChk x ↔ x 1 = D.chk (x 0) := Iff.rfl

@[simp] theorem relMap_nrkLt (x : Fin 2 → ZFSet.{0}) :
    Structure.RelMap D.rNrkLt x ↔ nrk (x 0) < nrk (x 1) := Iff.rfl

@[simp] theorem relMap_stab (x : Fin 2 → ZFSet.{0}) :
    Structure.RelMap D.rStab x ↔ ∀ π ∈ D.sgOf (x 0), D.actName π (x 1) = x 1 := Iff.rfl

@[simp] theorem relMap_actR (x : Fin 3 → ZFSet.{0}) :
    Structure.RelMap D.rActR x ↔ x 2 = D.actName (D.gOf (x 0)) (x 1) := Iff.rfl

@[simp] theorem relMap_cactR (x : Fin 3 → ZFSet.{0}) :
    Structure.RelMap D.rCactR x ↔ x 2 = D.act (D.gOf (x 0)) (x 1) := Iff.rfl

@[simp] theorem relMap_inSg (x : Fin 2 → ZFSet.{0}) :
    Structure.RelMap D.rInSg x ↔ D.gOf (x 0) ∈ D.sgOf (x 1) := Iff.rfl

@[simp] theorem relMap_wo (x : Fin 2 → ZFSet.{0}) :
    Structure.RelMap D.rWo x ↔ WellOrderingRel (x 0) (x 1) := Iff.rfl

/-- `frc φ` at `Fin.cons p xs` means `p ⊩ φ[xs]`. -/
@[simp] theorem relMap_frc {n : ℕ} (φ : Lset.BoundedFormula Empty n) (p : ZFSet.{0})
    (xs : Fin n → ZFSet.{0}) :
    Structure.RelMap (D.rFrc φ) (Fin.cons p xs) ↔ D.Frc p φ default xs := by
  change D.Frc _ φ default (Fin.tail (Fin.cons p xs : Fin (n + 1) → ZFSet.{0})) ↔ _
  rw [Fin.tail_cons, Fin.cons_zero]

/-- V is a model of ZFC in the expanded language `Lset.sum (Lfrc D)`. -/
theorem zfset_model_ZFC_frc : ZFSet.{0} ⊨ ZFC (Lset.sum (Lfrc D)) := zfset_model_ZFC_of

/-! ### The countable hull of V for `D` -/

/-- A countable elementary `Lset.sum (Lfrc D)`-substructure of V containing the countable set
`s` (downward Löwenheim–Skolem). -/
noncomputable def hull (s : Set ZFSet.{0}) (hs : s.Countable) :
    (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0} :=
  Hull.hull s hs

theorem subset_hull (s : Set ZFSet.{0}) (hs : s.Countable) : s ⊆ D.hull s hs :=
  Hull.subset_hull s hs

instance (s : Set ZFSet.{0}) (hs : s.Countable) : Countable (D.hull s hs) :=
  Hull.countable_hull s hs

/-! ### The transported forcing symbols on the collapsed model -/

section Transported

variable {D} (S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0}) [Small.{0} S]

/-- Shorthand for the collapse map `S → Hull.Model S`. -/
noncomputable abbrev coll : S → Hull.Model S := Hull.collapseEquiv S

/-- The transported `P` on the collapsed model. -/
def PM (w : Hull.Model S) : Prop := Structure.RelMap D.rP ![w]
/-- The transported order on the collapsed model. -/
def leM (w w' : Hull.Model S) : Prop := Structure.RelMap D.rLe ![w, w']
/-- The transported `x = 1` on the collapsed model. -/
def oneM (w : Hull.Model S) : Prop := Structure.RelMap D.rOne ![w]
/-- The transported `IsName` on the collapsed model. -/
def IsNameM (w : Hull.Model S) : Prop := Structure.RelMap D.rIsName ![w]
/-- The transported `HS` on the collapsed model. -/
def HSM (w : Hull.Model S) : Prop := Structure.RelMap D.rHS ![w]
/-- The transported check-name relation `y = x̌` on the collapsed model. -/
def chkM (w w' : Hull.Model S) : Prop := Structure.RelMap D.rChk ![w, w']
/-- The transported forcing relation `p ⊩^M φ[ws]` on the collapsed model. -/
def frcM {n : ℕ} (φ : Lset.BoundedFormula Empty n) (p : Hull.Model S) (ws : Fin n → Hull.Model S) :
    Prop :=
  Structure.RelMap (D.rFrc φ) (Fin.cons p ws)

theorem PM_collapse (x : S) : PM S (coll S x) ↔ x.1 ∈ D.P := by
  rw [PM, show ![coll S x] = fun i ↦ coll S (![x] i) by ext i; fin_cases i; rfl,
    Hull.relMap_model_collapse]
  rfl

theorem leM_collapse (x y : S) : leM S (coll S x) (coll S y) ↔ D.le x.1 y.1 := by
  rw [leM, show ![coll S x, coll S y] = fun i ↦ coll S (![x, y] i) by
    ext i; fin_cases i <;> rfl, Hull.relMap_model_collapse]
  rfl

theorem oneM_collapse (x : S) : oneM S (coll S x) ↔ x.1 = D.one := by
  rw [oneM, show ![coll S x] = fun i ↦ coll S (![x] i) by ext i; fin_cases i; rfl,
    Hull.relMap_model_collapse]
  rfl

theorem IsNameM_collapse (x : S) : IsNameM S (coll S x) ↔ D.IsName x.1 := by
  rw [IsNameM, show ![coll S x] = fun i ↦ coll S (![x] i) by ext i; fin_cases i; rfl,
    Hull.relMap_model_collapse]
  rfl

theorem HSM_collapse (x : S) : HSM S (coll S x) ↔ D.HS x.1 := by
  rw [HSM, show ![coll S x] = fun i ↦ coll S (![x] i) by ext i; fin_cases i; rfl,
    Hull.relMap_model_collapse]
  rfl

theorem chkM_collapse (x y : S) : chkM S (coll S x) (coll S y) ↔ y.1 = D.chk x.1 := by
  rw [chkM, show ![coll S x, coll S y] = fun i ↦ coll S (![x, y] i) by
    ext i; fin_cases i <;> rfl, Hull.relMap_model_collapse]
  rfl

/-- **Transported forcing at collapsed arguments**: for a condition `p` and names `xs` in the
hull, `p̄ ⊩^M φ[x̄s]` (collapsed) iff `p ⊩ φ[xs]` in V. -/
theorem frcM_collapse {n : ℕ} (φ : Lset.BoundedFormula Empty n) (p : S) (xs : Fin n → S) :
    frcM S φ (coll S p) (coll S ∘ xs) ↔ D.Frc p.1 φ default (Subtype.val ∘ xs) := by
  rw [frcM, ← Fin.comp_cons, Function.comp_def, Hull.relMap_model_collapse,
    show (fun i ↦ ((Fin.cons p xs : Fin (n + 1) → S) i).1) =
      Fin.cons p.1 (Subtype.val ∘ xs) from Fin.comp_cons _ _ _, relMap_frc]

end Transported

/-! ### Named formulas for the Push 22 symbols -/

/-- `τ = D.actName (D.gOf g) σ` (the symbol `actR`). -/
def actRAt (g σ τ : String) : (Lset.sum (Lfrc D)).Formula String :=
  Relations.formula (Sum.inr D.rActR) ![Term.var g, Term.var σ, Term.var τ]

/-- `r = D.act (D.gOf g) p` (the symbol `cactR`). -/
def cactRAt (g p r : String) : (Lset.sum (Lfrc D)).Formula String :=
  Relations.formula (Sum.inr D.rCactR) ![Term.var g, Term.var p, Term.var r]

/-- `D.gOf g ∈ D.sgOf e` (the symbol `inSg`). -/
def inSgAt (g e : String) : (Lset.sum (Lfrc D)).Formula String :=
  Relations.formula₂ (Sum.inr D.rInSg) (Term.var g) (Term.var e)

/-- `WellOrderingRel x y` (the symbol `wo`). -/
def woAt (x y : String) : (Lset.sum (Lfrc D)).Formula String :=
  Relations.formula₂ (Sum.inr D.rWo) (Term.var x) (Term.var y)

@[simp]
theorem realize_actRAt (g σ τ : String) (v : String → ZFSet.{0}) :
    (D.actRAt g σ τ).Realize v ↔ v τ = D.actName (D.gOf (v g)) (v σ) := by
  simp [actRAt, Formula.Realize, Relations.formula, Relations.boundedFormula,
    BoundedFormula.Realize]

@[simp]
theorem realize_cactRAt (g p r : String) (v : String → ZFSet.{0}) :
    (D.cactRAt g p r).Realize v ↔ v r = D.act (D.gOf (v g)) (v p) := by
  simp [cactRAt, Formula.Realize, Relations.formula, Relations.boundedFormula,
    BoundedFormula.Realize]

@[simp]
theorem realize_inSgAt (g e : String) (v : String → ZFSet.{0}) :
    (D.inSgAt g e).Realize v ↔ D.gOf (v g) ∈ D.sgOf (v e) := by
  simp [inSgAt, Formula.Realize, Relations.formula₂, Relations.formula, Relations.boundedFormula,
    BoundedFormula.Realize]

@[simp]
theorem realize_woAt (x y : String) (v : String → ZFSet.{0}) :
    (D.woAt x y).Realize v ↔ WellOrderingRel (v x) (v y) := by
  simp [woAt, Formula.Realize, Relations.formula₂, Relations.formula, Relations.boundedFormula,
    BoundedFormula.Realize]

end SymForcingData

end OnbCohen.Forcing
