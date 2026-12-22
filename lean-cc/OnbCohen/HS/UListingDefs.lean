import OnbCohen.Hilbert.NDef

/-!
# Uniform listing relations in `N` (Push H4e, Step 3a)

Stage-independent predicates over a transitive set `N` for the Holy–Schilhan listing layer,
taking the stage code `b` (`= ordZ α`) and level index `c` (`= cSetV S G α E`) as free variables
instead of parameters. The six parameters (`UP` / `uPsOf`) are completely stage-independent:
`h`, `ω`, `distPar`, `levF` (`= levFam S G Xd`), `ordF` (`= levOrdFam S G Xd`), and
`ltF` (`= ltFam S G Xd`).

## Main definitions
* `UP`: the stage-independent parameter bundle (`h`, `levF`, `ordF`, `ltF`).
* `UIsEmptyZ`, `UInSZ`: level membership (`ltF` at `c = ∅`, `levF` at `c ≠ ∅`).
* `UOrthZ`, `USameIpZ`, `UErasedZ`, `UInLZ`, `UInMZ`, `UIsQZ`: the Hilbert-space predicates.
* `UListSet`: `x ∈ Q_{b,c}[S_{b,c}]`.
* `UMinPre`, `UListRel`: the canonical well-order on `Q_{b,c}[S_{b,c}]` pulled back from `ordF`.
* `UListSet0`, `UMinPre0`, `UListRel0`: bottom-level (`c = ∅`) analogues using an external
  well-order key `c₀` (e.g. `cSetV S G α₀ {0}` at the base stage `α₀`).
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.HS

open OnbCohen.Hilbert

/-- Stage-independent parameters of the uniform listing formulas in `N`. -/
structure UP where
  /-- The space `h`. -/
  h : ZFSet.{0}
  /-- The family `(α, c) ↦ S_{α,c}` (`levFam S G Xd`). -/
  levF : ZFSet.{0}
  /-- The family `(α, c) ↦ levOrd α c` (`levOrdFam S G Xd`). -/
  ordF : ZFSet.{0}
  /-- The family `α ↦ S_{<α}` (`ltFam S G Xd`). -/
  ltF : ZFSet.{0}

section Defs

variable (N : ZFSet.{0}) (P : UP)

/-- `c = ∅` inside `N`. -/
def UIsEmptyZ (c : ZFSet.{0}) : Prop := ∀ x ∈ N, x ∉ c

/-- `y ∈ S_{b,c}`: looked up in `ltF` when `c = ∅`, and in `levF` when `c ≠ ∅`. -/
def UInSZ (b c y : ZFSet.{0}) : Prop :=
  y ∈ ipsX P.h ∧
    ((UIsEmptyZ N c ∧ ∃ s ∈ N, ZFSet.pair b s ∈ P.ltF ∧ y ∈ s) ∨
     (¬ UIsEmptyZ N c ∧ ∃ s ∈ N, ZFSet.pair (ZFSet.pair b c) s ∈ P.levF ∧ y ∈ s))

/-- `⟨y, z⟩ = 0` (as `ip(y, z) = ip(y, 0)`). -/
def UOrthZ (y z : ZFSet.{0}) : Prop :=
  y ∈ ipsX P.h ∧ z ∈ ipsX P.h ∧ vip P.h y z = vip P.h y (vzero P.h)

/-- `⟨z, v⟩ = ⟨z, w⟩`. -/
def USameIpZ (v w z : ZFSet.{0}) : Prop :=
  z ∈ ipsX P.h ∧ v ∈ ipsX P.h ∧ w ∈ ipsX P.h ∧ vip P.h z v = vip P.h z w

/-- `c' = c ∖ {a}` inside `N`. -/
def UErasedZ (c a c' : ZFSet.{0}) : Prop := ∀ x ∈ N, x ∈ c' ↔ x ∈ c ∧ x ≠ a

variable {N P} (hh : IsIPS N P.h)

/-- `z ∈ L_{b,c}`: `z ∈ X` is a limit of vectors of `S_{b,c}`. -/
def UInLZ (b c z : ZFSet.{0}) : Prop :=
  z ∈ ipsX P.h ∧
    ∀ n ∈ N, n ∈ ZFSet.omega → ∃ y ∈ N, UInSZ N P b c y ∧ DistLtZ hh z y n

/-- `z ∈ N_{b,c}`: `z ∈ L_{b,c}` and `z ⊥ S_{b, c ∖ {a}}` for all `a ∈ c` (`E₀ = ∅`). -/
def UInMZ (b c z : ZFSet.{0}) : Prop :=
  UInLZ hh b c z ∧ ∀ a ∈ N, a ∈ c → ∀ c' ∈ N, UErasedZ N c a c' →
    ∀ y ∈ N, UInSZ N P b c' y → UOrthZ P y z

/-- `w = Q_{b,c} v`: `w ∈ N_{b,c}` and `⟨z, v⟩ = ⟨z, w⟩` for all `z ∈ N_{b,c}`. -/
def UIsQZ (b c v w : ZFSet.{0}) : Prop :=
  UInMZ hh b c w ∧ ∀ z ∈ N, UInMZ hh b c z → USameIpZ P v w z

/-- `x ∈ Q_{b,c}[S_{b,c}]`, as a relation between the stage code `b`, index `c`, and `x`. -/
def UListSet (b c x : ZFSet.{0}) : Prop :=
  x ∈ ipsX P.h ∧ ∃ v ∈ N, UInSZ N P b c v ∧ UIsQZ hh b c v x

/-- `u` is the `ordF(b, c)`-least preimage of `x` in `S_{b,c}` under `Q_{b,c}`. -/
def UMinPre (b c x u : ZFSet.{0}) : Prop :=
  UInSZ N P b c u ∧ UIsQZ hh b c u x ∧
    ∃ r ∈ N, ZFSet.pair (ZFSet.pair b c) r ∈ P.ordF ∧
      ∀ u' ∈ N, UInSZ N P b c u' → UIsQZ hh b c u' x → ZFSet.pair u' u ∉ r

/-- The well-order on `Q_{b,c}[S_{b,c}]`: compare `ordF(b, c)`-least preimages. -/
def UListRel (b c x y : ZFSet.{0}) : Prop :=
  UListSet hh b c x ∧ UListSet hh b c y ∧
    ∃ r ∈ N, ZFSet.pair (ZFSet.pair b c) r ∈ P.ordF ∧
      ∃ u ∈ N, ∃ v ∈ N, UMinPre hh b c x u ∧ UMinPre hh b c y v ∧ ZFSet.pair u v ∈ r

/-- Bottom-level set `x ∈ Q_{b,∅}[S_{b,∅}]`. -/
def UListSet0 (b x : ZFSet.{0}) : Prop :=
  ∃ e ∈ N, UIsEmptyZ N e ∧ UListSet hh b e x

/-- `u` is the `ordF(b, c₀)`-least preimage of `x` in `S_{b,∅}` under `Q_{b,∅}`. -/
def UMinPre0 (b c₀ x u : ZFSet.{0}) : Prop :=
  ∃ e ∈ N, UIsEmptyZ N e ∧ UInSZ N P b e u ∧ UIsQZ hh b e u x ∧
    ∃ r ∈ N, ZFSet.pair (ZFSet.pair b c₀) r ∈ P.ordF ∧
      ∀ u' ∈ N, UInSZ N P b e u' → UIsQZ hh b e u' x → ZFSet.pair u' u ∉ r

/-- Bottom-level well-order on `Q_{b,∅}[S_{b,∅}]`, pulled back via `ordF(b, c₀)`. -/
def UListRel0 (b c₀ x y : ZFSet.{0}) : Prop :=
  UListSet0 hh b x ∧ UListSet0 hh b y ∧
    ∃ r ∈ N, ZFSet.pair (ZFSet.pair b c₀) r ∈ P.ordF ∧
      ∃ u ∈ N, ∃ v ∈ N,
        UMinPre0 hh b c₀ x u ∧ UMinPre0 hh b c₀ y v ∧ ZFSet.pair u v ∈ r

end Defs

end OnbCohen.HS
