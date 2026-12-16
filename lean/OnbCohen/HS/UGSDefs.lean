import OnbCohen.Hilbert.GSDefs
import OnbCohen.HS.UListingDefs

/-!
# Gram–Schmidt in `N` with the stage as a free variable (Push H4f, Step 2a)

The predicates of `Hilbert/GSDefs.lean` with the listing `(s, r)` replaced by the uniform listing
relations of `HS/UListingDefs.lean` (`UListSet`, `UListRel` at a stage code `b` and a level index
`c`; `UListSet0`, `UListRel0` at the bottom level of a stage, ordered through an external key
`c₀`). There is **no family `F`**, no `FinZ` and no `LevZ`: the levels of a stage are read off the
domain of `P.levF`.

## Main definitions
* `UEarZ`, `UInKZ`, `UOutAtZ`: earlier vectors, closed span of the earlier vectors, and "`z` is
  the normalised Gram–Schmidt residual of `x`" at `(b, c)`.
* `UEar0Z`, `UInK0Z`, `UOutAt0Z`: the same at the bottom level of stage `b`.
* `UGlobalZ`: **the global basis predicate** (one free variable `z`).
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.HS

open OnbCohen.Hilbert

/-- The Gram–Schmidt parameter bundle of a uniform bundle. Only the space `h` is used by the
atoms `UnitZ`, `RealPosZ`, `ScaleZ`, `VaddZ` that we reuse; the other fields are dummies. -/
def UP.gp (P : UP) : GP := ⟨P.h, ∅, ∅, ∅⟩

@[simp] theorem UP.gp_h (P : UP) : P.gp.h = P.h := rfl

section Defs

variable {N : ZFSet.{0}} {P : UP} (hh : IsIPS N P.h)

/-- `y` is earlier than `x` in the listing at `(b, c)`. -/
def UEarZ (b c x y : ZFSet.{0}) : Prop :=
  y ∈ ipsX P.h ∧ UListSet hh b c y ∧ UListRel hh b c y x

/-- `w` is in the closed span of the vectors earlier than `x` at `(b, c)` (read on `X`). -/
def UInKZ (b c x w : ZFSet.{0}) : Prop :=
  w ∈ ipsX P.h ∧ ∀ u ∈ N, u ∈ ipsX P.h →
    (∀ y ∈ N, UEarZ hh b c x y → UOrthZ P y u) → UOrthZ P u w

/-- `z` is the normalised Gram–Schmidt residual of the listed vector `x` at `(b, c)`. -/
def UOutAtZ (b c x z : ZFSet.{0}) : Prop :=
  UListSet hh b c x ∧ x ∈ ipsX P.h ∧ UnitZ N P.gp z ∧
    (∀ y ∈ N, UEarZ hh b c x y → UOrthZ P y z) ∧ RealPosZ N P.gp z x ∧
      ∃ w ∈ N, UInKZ hh b c x w ∧ ∃ y ∈ N, ScaleZ P.gp z x y ∧ VaddZ P.gp w y x

/-- `y` is earlier than `x` in the bottom-level listing of stage `b` (order key `c₀`). -/
def UEar0Z (b c₀ x y : ZFSet.{0}) : Prop :=
  y ∈ ipsX P.h ∧ UListSet0 hh b y ∧ UListRel0 hh b c₀ y x

/-- `w` is in the closed span of the vectors earlier than `x` at the bottom level of `b`. -/
def UInK0Z (b c₀ x w : ZFSet.{0}) : Prop :=
  w ∈ ipsX P.h ∧ ∀ u ∈ N, u ∈ ipsX P.h →
    (∀ y ∈ N, UEar0Z hh b c₀ x y → UOrthZ P y u) → UOrthZ P u w

/-- `z` is the normalised Gram–Schmidt residual of `x` at the bottom level of stage `b`. -/
def UOutAt0Z (b c₀ x z : ZFSet.{0}) : Prop :=
  UListSet0 hh b x ∧ x ∈ ipsX P.h ∧ UnitZ N P.gp z ∧
    (∀ y ∈ N, UEar0Z hh b c₀ x y → UOrthZ P y z) ∧ RealPosZ N P.gp z x ∧
      ∃ w ∈ N, UInK0Z hh b c₀ x w ∧ ∃ y ∈ N, ScaleZ P.gp z x y ∧ VaddZ P.gp w y x

/-- **`z` is in the global basis.** Parameters: `b₀` (the code of the base stage), `c₀` (the
order key of its bottom level) and `stg` (the set of stage codes). Either `z` is a normalised
residual at the bottom level of the base stage, or at a nonempty level `c` (a key `(b, c)` of
`P.levF` with `c ≠ ∅`) of a stage `b ∈ stg` with `b = b₀` or `b₀ ∈ b`. -/
def UGlobalZ (b₀ c₀ stg z : ZFSet.{0}) : Prop :=
  z ∈ ipsX P.h ∧
    ((∃ x ∈ N, UOutAt0Z hh b₀ c₀ x z) ∨
     (∃ b ∈ N, b ∈ stg ∧ (b = b₀ ∨ b₀ ∈ b) ∧
       ∃ c ∈ N, ¬ UIsEmptyZ N c ∧ (∃ s ∈ N, ZFSet.pair (ZFSet.pair b c) s ∈ P.levF) ∧
         ∃ x ∈ N, UOutAtZ hh b c x z))

end Defs

end OnbCohen.HS
