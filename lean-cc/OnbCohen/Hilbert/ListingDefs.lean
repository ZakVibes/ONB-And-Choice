import OnbCohen.Hilbert.NDef

/-!
# The listing relations, defined in `N` (Stage 4, Push 28b, item 2a)

The relations of Corollary "Uniform levels" (`onb-cohen.tex`, §"Supports and levels") written as
Lean predicates over a transitive set `N` with the quantifiers relativised to `N`, together with
the proof that each is `N`-definable (`NDef`) from eight parameters (`psOf`):
`h` (the space), `ω`, `distPar`, `A` (the Cohen reals), `Ev` (Lemma ev), `TF` (the templates
`k ↦ T_k`), `W` (the ground well-order `◁`) and `e₀` (`= {aₙ : n ∈ E₀}`).

Reading, for a finite `e ⊆ A` (decoded at `e = e_E` in `ListingDecode.lean`):
* `LexLtZ x y`: lexicographic order of rows (`min (x Δ y) ∈ y`);
* `IsLexEnumZ e k t`: `t : k → e` is the increasing enumeration of `e`;
* `InSZ e y`: `y ∈ S_e = X ∩ {Ev(ē, u) : u ∈ T_{|e|}}` (Lemma ev(c));
* `InLZ e z`: `z ∈ L_e`, the closure of `S_e` (within `X`);
* `OrthZ y z`, `SameIpZ v w z`: `⟨y, z⟩ = 0`, `⟨z, v⟩ = ⟨z, w⟩`;
* `InMZ e z`: `z ∈ N_e = L_e ∩ ⋂_{a ∈ e \ e₀} S_{e∖{a}}^⊥` (the range of `Q_e`, Lemma Q(a));
* `IsQZ e v w`: `w = Q_e v`, as `w ∈ N_e` and `v - w ⊥ N_e ∩ X`;
* `InSetZ e w`: `w ∈ Q_e[S_e]`;
* `RkZ e w u`: `u` is the `W`-least template with `Q_e(Ev(ē, u)) = w`;
* `InRelZ e w w'`: `w` comes before `w'` (their least templates, in `W`);
* `IsPZ e p`: `p = (Q_e[S_e], <_e)`; `IsFamZ F`: `F = {(e, p_e) : e ⊆ A, e ∈ N}`.
No choice is used inside `N`: every object is defined, and the well-order comes from `W`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen

/-- The parameters of the listing formulas. -/
structure LP where
  /-- The space `h`. -/
  h : ZFSet.{0}
  /-- The set `A` of Cohen reals. -/
  A : ZFSet.{0}
  /-- `Ev`, the evaluation function of Lemma ev. -/
  Ev : ZFSet.{0}
  /-- `k ↦ T_k`, the template sets. -/
  TF : ZFSet.{0}
  /-- The ground well-order `◁` (as a set of pairs). -/
  W : ZFSet.{0}
  /-- `e₀ = {aₙ : n ∈ E₀}`. -/
  e₀ : ZFSet.{0}

section Defs

variable (N : ZFSet.{0}) (P : LP)

/-- Lexicographic order on rows `x, y ⊆ ω`. -/
def LexLtZ (x y : ZFSet.{0}) : Prop :=
  ∃ k ∈ N, k ∈ ZFSet.omega ∧ (∀ j ∈ N, j ∈ k → (j ∈ x ↔ j ∈ y)) ∧ k ∉ x ∧ k ∈ y

/-- `t` is the `LexLtZ`-increasing enumeration `k → e` of `e`. -/
def IsLexEnumZ (e k t : ZFSet.{0}) : Prop :=
  k ∈ ZFSet.omega ∧
    (∀ z ∈ N, z ∈ t → ∃ i ∈ N, i ∈ k ∧ ∃ a ∈ N, a ∈ e ∧ z = ZFSet.pair i a) ∧
    (∀ i ∈ N, i ∈ k → ∃ a ∈ N, ZFSet.pair i a ∈ t) ∧
    (∀ a ∈ N, a ∈ e → ∃ i ∈ N, ZFSet.pair i a ∈ t) ∧
    (∀ i ∈ N, ∀ a ∈ N, ∀ b ∈ N, ZFSet.pair i a ∈ t → ZFSet.pair i b ∈ t → a = b) ∧
    (∀ i ∈ N, ∀ j ∈ N, ∀ a ∈ N, ∀ b ∈ N, ZFSet.pair i a ∈ t → ZFSet.pair j b ∈ t → i ∈ j →
      LexLtZ N a b)

/-- `y ∈ S_e`: `y ∈ X` and `y = Ev(ē, u)` for a template `u ∈ T_{|e|}`. -/
def InSZ (e y : ZFSet.{0}) : Prop :=
  y ∈ ipsX P.h ∧ ∃ k ∈ N, ∃ t ∈ N, IsLexEnumZ N e k t ∧ ∃ T ∈ N, ZFSet.pair k T ∈ P.TF ∧
    ∃ u ∈ N, u ∈ T ∧ ZFSet.pair (ZFSet.pair t u) y ∈ P.Ev

/-- `⟨y, z⟩ = 0` (as `ip(y, z) = ip(y, 0)`). -/
def OrthZ (y z : ZFSet.{0}) : Prop :=
  y ∈ ipsX P.h ∧ z ∈ ipsX P.h ∧ vip P.h y z = vip P.h y (vzero P.h)

/-- `⟨z, v⟩ = ⟨z, w⟩`. -/
def SameIpZ (v w z : ZFSet.{0}) : Prop :=
  z ∈ ipsX P.h ∧ v ∈ ipsX P.h ∧ w ∈ ipsX P.h ∧ vip P.h z v = vip P.h z w

/-- `e' = e ∖ {a}`. -/
def ErasedZ (e a e' : ZFSet.{0}) : Prop := ∀ x ∈ N, x ∈ e' ↔ x ∈ e ∧ x ≠ a

variable {N P} (hh : IsIPS N P.h)

/-- `z ∈ L_e`: `z ∈ X` is a limit of vectors of `S_e`. -/
def InLZ (e z : ZFSet.{0}) : Prop :=
  z ∈ ipsX P.h ∧ ∀ n ∈ N, n ∈ ZFSet.omega → ∃ y ∈ N, InSZ N P e y ∧ DistLtZ hh z y n

/-- `z ∈ N_e`: `z ∈ L_e` and `z ⊥ S_{e ∖ {a}}` for every `a ∈ e \ e₀`. -/
def InMZ (e z : ZFSet.{0}) : Prop :=
  InLZ hh e z ∧ ∀ a ∈ N, a ∈ e → a ∉ P.e₀ → ∀ e' ∈ N, ErasedZ N e a e' →
    ∀ y ∈ N, InSZ N P e' y → OrthZ P y z

/-- `w = Q_e v`: `w ∈ N_e` and `⟨z, v⟩ = ⟨z, w⟩` for all `z ∈ N_e`. -/
def IsQZ (e v w : ZFSet.{0}) : Prop :=
  InMZ hh e w ∧ ∀ z ∈ N, InMZ hh e z → SameIpZ P v w z

/-- `w ∈ Q_e[S_e]`. -/
def InSetZ (e w : ZFSet.{0}) : Prop :=
  w ∈ ipsX P.h ∧ ∃ v ∈ N, InSZ N P e v ∧ IsQZ hh e v w

/-- The template `u` (with tuple `t`) gives a preimage of `w`: `Q_e(Ev(t, u)) = w`. -/
def GoodZ (e t w u : ZFSet.{0}) : Prop :=
  ∃ x ∈ N, x ∈ ipsX P.h ∧ ZFSet.pair (ZFSet.pair t u) x ∈ P.Ev ∧ IsQZ hh e x w

/-- `u` is the `W`-least template giving a preimage of `w` under `Q_e`. -/
def RkZ (e w u : ZFSet.{0}) : Prop :=
  ∃ k ∈ N, ∃ t ∈ N, IsLexEnumZ N e k t ∧ ∃ T ∈ N, ZFSet.pair k T ∈ P.TF ∧ u ∈ T ∧
    GoodZ hh e t w u ∧ ∀ u' ∈ N, u' ∈ T → GoodZ hh e t w u' → ZFSet.pair u' u ∉ P.W

/-- The well-order on `Q_e[S_e]`: compare least templates in `W`. -/
def InRelZ (e w w' : ZFSet.{0}) : Prop :=
  InSetZ hh e w ∧ InSetZ hh e w' ∧
    ∃ u ∈ N, ∃ u' ∈ N, RkZ hh e w u ∧ RkZ hh e w' u' ∧ ZFSet.pair u u' ∈ P.W

/-- `p = (Q_e[S_e], <_e)`, both as sets of `N`. -/
def IsPZ (e p : ZFSet.{0}) : Prop :=
  ∃ s ∈ N, ∃ r ∈ N, p = ZFSet.pair s r ∧ (∀ y ∈ N, y ∈ s ↔ InSetZ hh e y) ∧
    (∀ q ∈ N, q ∈ r ↔ ∃ y ∈ N, ∃ y' ∈ N, q = ZFSet.pair y y' ∧ InRelZ hh e y y')

/-- `F = {(e, p_e) : e ⊆ A, e ∈ N}`. -/
def IsFamZ (F : ZFSet.{0}) : Prop :=
  ∀ q ∈ N, q ∈ F ↔ ∃ e ∈ N, (∀ x ∈ N, x ∈ e → x ∈ P.A) ∧ ∃ p ∈ N, IsPZ hh e p ∧
    q = ZFSet.pair e p

end Defs

end OnbCohen.Hilbert
