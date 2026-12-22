import OnbCohen.Hilbert.DefInstance
import OnbCohen.Hilbert.NModel

/-!
# The reading of family names for `AssemblyData` (Stage 4, Push 28b, item 1; O14 D2)

`AssemblyData` (A3, A4) reads a *family name* `f` at a level `E ⊆ ℕ` as a set of vectors
`fset f E` and a relation `frel f E`. For Cohen's `N` (audit O14, amendment D2):

* family names are hull sets, `FN := ZFSet.{0}`, and `fHS := HSin S` (HS names in the hull);
* the index of level `E` is `e_E = eOf S G E = {aₙ : n ∈ E}`, a finite subset of `A` in `N`;
* the value of `f` at `e_E` is read with a **choice-free uniqueness test** (`IsUniqueVal`): the
  unique `p` with `(e_E, p) ∈ f^G`, provided it is a pair `(s, r)`; then
  `listSet f E = j '' (s ∩ X)` and `listRel f E x x' ↔ (y, y') ∈ r` for `x = j y`, `x' = j y'`.
  If there is no such unique pair, `listSet f E = ∅` and `listRel f E` is empty.

Nothing here uses `funApp` or `Classical.choose` on sets of `N`, so the reading is definable in
`N` uniformly in `f` (as A4 `gs_named` needs for *every* HS family name). For `f ∉ S`,
`valOf S G f = ∅` and the reading is empty.

Push 29 builds `AssemblyData` with `FN := ZFSet.{0}`, `fHS := HSin S`, `fset := listSet hh`,
`frel := listRel hh`, `fset_subset := listSet_subset hh` and the listing theorem of
`Listing.lean`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

variable (S G) in
/-- **The index of level `E`**: `e_E = {aₙ : n ∈ E}`. -/
noncomputable def eOf (E : Finset ℕ) : ZFSet.{0} := ZFSet.range fun n : E ↦ aV S G n.1

theorem mem_eOf {E : Finset ℕ} {x : ZFSet.{0}} : x ∈ eOf S G E ↔ ∃ n ∈ E, aV S G n = x := by
  rw [eOf, ZFSet.mem_range]
  exact ⟨fun ⟨n, h⟩ ↦ ⟨n.1, n.2, h⟩, fun ⟨n, hn, h⟩ ↦ ⟨⟨n, hn⟩, h⟩⟩

/-- **The uniqueness test**: `p` is the one and only `q` with `(e, q) ∈ F`. -/
def IsUniqueVal (F e p : ZFSet.{0}) : Prop :=
  ZFSet.pair e p ∈ F ∧ ∀ q, ZFSet.pair e q ∈ F → q = p

theorem IsUniqueVal.unique {F e p q : ZFSet.{0}} (hp : IsUniqueVal F e p)
    (hq : IsUniqueVal F e q) : p = q :=
  hq.2 p hp.1

section Reading

variable {h : ZFSet.{0}} (hh : IsIPS (modelNOf S G) h)

/-- **`fset` for Cohen's `N`** (D2): the vectors `j y` with `y ∈ s`, where `(s, r)` is the unique
value of `f^G` at `e_E`. -/
def listSet (f : ZFSet.{0}) (E : Finset ℕ) : Set (HilbCompletion (modelNOf S G) h hh) :=
  {x | ∃ (y : Vec h) (s r : ZFSet.{0}),
    IsUniqueVal (valOf S G f) (eOf S G E) (ZFSet.pair s r) ∧ y.1 ∈ s ∧ embed hh y = x}

/-- **`frel` for Cohen's `N`** (D2): `j y` is below `j y'` iff `(y, y') ∈ r`, where `(s, r)` is
the unique value of `f^G` at `e_E`. -/
def listRel (f : ZFSet.{0}) (E : Finset ℕ) (x x' : HilbCompletion (modelNOf S G) h hh) : Prop :=
  ∃ (y y' : Vec h) (s r : ZFSet.{0}),
    IsUniqueVal (valOf S G f) (eOf S G E) (ZFSet.pair s r) ∧ ZFSet.pair y.1 y'.1 ∈ r ∧
      embed hh y = x ∧ embed hh y' = x'

/-- **`fset_subset`**: the sets read off a family consist of `N`-vectors. -/
theorem listSet_subset (f : ZFSet.{0}) (E : Finset ℕ) :
    listSet hh f E ⊆ Set.range (embed hh) := by
  rintro _ ⟨y, -, -, -, -, rfl⟩
  exact ⟨y, rfl⟩

/-- The reading at a level where the value is the pair `(s, r)`. -/
theorem listSet_eq {f s r : ZFSet.{0}} {E : Finset ℕ}
    (hu : IsUniqueVal (valOf S G f) (eOf S G E) (ZFSet.pair s r)) :
    listSet hh f E = embed hh '' {y | y.1 ∈ s} := by
  ext x
  constructor
  · rintro ⟨y, s', r', hu', hy, rfl⟩
    obtain ⟨rfl, -⟩ := ZFSet.pair_inj.1 (hu'.unique hu)
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, s, r, hu, hy, rfl⟩

theorem listRel_iff {f s r : ZFSet.{0}} {E : Finset ℕ}
    (hu : IsUniqueVal (valOf S G f) (eOf S G E) (ZFSet.pair s r)) (y y' : Vec h) :
    listRel hh f E (embed hh y) (embed hh y') ↔ ZFSet.pair y.1 y'.1 ∈ r := by
  constructor
  · rintro ⟨z, z', s', r', hu', hz, hzy, hzy'⟩
    obtain ⟨-, rfl⟩ := ZFSet.pair_inj.1 (hu'.unique hu)
    rwa [← embed_injective hh hzy, ← embed_injective hh hzy']
  · intro hy
    exact ⟨y, y', s, r, hu, hy, rfl, rfl⟩

end Reading

end OnbCohen.Hilbert
