import OnbCohen.Hilbert.GSNamed
import OnbCohen.Hilbert.CohenHull5
import OnbCohen.Hilbert.Listing

/-!
# `AssemblyData` for Cohen's `N` and the wrap-up (Stage 4, Push 29, part 9)

* `cohenAssembly`: `AssemblyData (cohenSystem …)` for `CohenHull5 S`, with the D2 reading:
  `FN := ZFSet.{0}`, `fHS := HSin S`, `fset := listSet hh`, `frel := listRel hh`;
  `rows_injective` is `aOf_injective`, A3 is `cohen_exists_listing` (with `dense_aOf`), A4 is
  `cohen_gs_named`.
* **`cohen_exists_onb`**: for `CohenHull5 S`, generic `G` and a σ-complete inner product space
  `h ∈ N` (`IsSigmaHilbN`), the completion of `h` has an orthonormal basis made of `N`-vectors
  whose set is named — no `AssemblyData` or `Dense` hypothesis left.
* **`cohen_exists_onb_concrete`**: the same for the concrete hull `cohenHull5` and the generic
  `genericG cohenHull5`, for every `h ∈ N` with `IsSigmaHilbN N h`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen CohenAct

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- **`AssemblyData` for Cohen's `N`** (D2 reading of family names). -/
noncomputable def cohenAssembly (hS : CohenHull5 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}} (hHd : HSin S Hd)
    (hHdv : val (GzOf S G) (coll S ⟨Hd, hHd.1⟩).1 = h) {E₀ : Finset ℕ}
    (hE₀ : fix E₀ ≤ cohenData.sym Hd) (hσ : IsSigmaHilbN (modelNOf S G) h) :
    AssemblyData (cohenSystem hS.toCohenHull4 hG hh hHd hHdv hE₀ hσ) where
  rows_injective := aOf_injective hS.toCohenHull hG
  FN := ZFSet.{0}
  fHS := HSin S
  fset := listSet hh
  frel := listRel hh
  fset_subset := listSet_subset hh
  exists_listing := cohen_exists_listing hS.toCohenHull4 hG hh hHd hHdv hE₀ hσ (dense_aOf hS hG)
  gs_named := cohen_gs_named hS.toCohenHull4 hG hh hHd hHdv hE₀ hσ

/-- **Cohen's `N` satisfies "every Hilbert space has an orthonormal basis"** in the Stage 2 sense,
for `CohenHull5` hulls: the completion of a σ-complete inner product space `h ∈ N` has an
orthonormal basis `B` of `N`-vectors which is named (`B = j '' b^G` for an HS hull name `b`). -/
theorem cohen_exists_onb (hS : CohenHull5 S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Hd : ZFSet.{0}} (hHd : HSin S Hd)
    (hHdv : val (GzOf S G) (coll S ⟨Hd, hHd.1⟩).1 = h) {E₀ : Finset ℕ}
    (hE₀ : fix E₀ ≤ cohenData.sym Hd) (hσ : IsSigmaHilbN (modelNOf S G) h) :
    ∃ B ⊆ (cohenCore hS.toCohenHull4 hG hh hHd hHdv hE₀).inN,
      Orthonormal ℂ (Subtype.val : B → HilbCompletion (modelNOf S G) h hh) ∧
      (Submodule.span ℂ B).topologicalClosure = ⊤ ∧
      (cohenCore hS.toCohenHull4 hG hh hHd hHdv hE₀).Named B :=
  cohen_exists_onb_of_assembly hS.toCohenHull4 hG hh hHd hHdv hE₀ hσ
    (cohenAssembly hS hG hh hHd hHdv hE₀ hσ) (dense_aOf hS hG)

/-- **The concrete instance**: for `S = cohenHull5`, `G = genericG S`, `N = modelNOf S G` and every
`h ∈ N` with `IsSigmaHilbN N h`, the completion of `h` has an orthonormal basis `B` consisting of
`N`-vectors (`B ⊆ range j`) and named by an HS hull name `b` (`B = j '' b^G`). -/
theorem cohen_exists_onb_concrete {h : ZFSet.{0}}
    (hσ : IsSigmaHilbN (modelNOf cohenHull5 (genericG cohenHull5)) h) :
    ∃ B ⊆ Set.range (embed hσ.isIPS),
      Orthonormal ℂ (Subtype.val : B →
        HilbCompletion (modelNOf cohenHull5 (genericG cohenHull5)) h hσ.isIPS) ∧
      (Submodule.span ℂ B).topologicalClosure = ⊤ ∧
      ∃ b, HSin cohenHull5 b ∧ svalS hσ.isIPS b = B := by
  obtain ⟨Hd, hHd, hv, E₀, hE₀⟩ := exists_spaceName hσ.isIPS.mem_N
  obtain ⟨B, hB, h1, h2, b, hb, hbv⟩ :=
    cohen_exists_onb cohenHull5_spec (isGenericM_genericG _) hσ.isIPS hHd hv hE₀ hσ
  exact ⟨B, hB, h1, h2, b, hb, hbv⟩

end OnbCohen.Hilbert
