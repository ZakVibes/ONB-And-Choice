import OnbCohen.Theorem
import OnbCohen.Projection

/-!
# The Theorem over the reduced interface (Stage 2, Push 9d)

Stage 1 proved the Theorem (`AssemblyData.exists_onb_named`) from a `SymmetricSystem`. Pushes
9a–9c proved its seven level-closure fields (`zero_mem_level`, `add_mem_level`,
`ratSmul_mem_level`, `I_smul_mem_level`, `exists_name_closure`, `exists_leastNorm`, `exists_proj`)
from `DefData`. Since Push 9d, `SymmetricSystem` `extends SymmetricCore` by exactly those seven
fields and `DefData` takes only a `SymmetricCore`, so `DefData.toSystem` rebuilds a full system in
which the seven fields are *theorems*. This file restates the Theorem on that system.

**What is now assumed** (by `exists_onb_named_of_defData`), and nothing else:

* **The core** `𝔠 : SymmetricCore a H E₀ VN SN` (forcing facts, names and values):
  `Gr` with `swap_mem`; the HS predicates `vHS`, `sHS` with `vHS_smul`, `sHS_smul`; the vectors
  `inN` of `H^N`; the values `vval` (with `vval_mem`) and `sval` (with `sval_subset`); the forcing
  relation `Forces` with `forces_mono`, `forces_and`, the truth lemma (`truth`,
  `exists_forces`), (F1) `forces_smul`, (F2) `forces_restrict`; and `exists_orbit_name` (Step 2's
  orbit name).
* **The Stage 2 primitives** `Dd : DefData 𝔠`: `zero_mem_inN`, `add_mem_inN`, `smul_mem_inN`
  (`H^N` is a `ℚ(i)`-subspace), `sep` (Separation in `N` + (F3) for `Fml`-definable sets),
  `mem_level_of_singleton` ((F3), core case), `sigma_complete` (σ-completeness of `H` in `N`
  for `Fml`-defined nested families) and `exists_name_level` (a name for `S_E`).
* **The assembly data** `𝔄 : AssemblyData Dd.toSystem`: `rows_injective`, A3
  (`FN`, `fHS`, `fset`, `frel`, `fset_subset`, `exists_listing`) and A4 `gs_named` (A2 is the
  definition `Named`). These mention only core data (`inN`, `S`, `Q`, `sHS`, `sval`, …); `Q`
  uses the projections onto `L_E`, which exist via the derived closure facts. *But* their
  statements are not their proofs: discharging A4 `gs_named` in Cohen's model still needs H2 in
  `N` for arbitrary internal closed subspaces (the closed spans of earlier Gram–Schmidt inputs),
  plus Replacement and Union, and A3 `exists_listing` needs H2 for `L_e` uniformly in `e`. Stage 2
  removed only H1 and H2 for the `L_D` (the fields `exists_leastNorm`, `exists_proj`).
* **`Dense a`**: the generic meets every dense set (F4).
* **`hlev`** `∀ h ∈ 𝔠.inN, ∃ E, h ∈ level 𝔠.Gr 𝔠.vHS 𝔠.vval E` (`⋃_E S_E = H^N`): needed for
  the full-space theorems `exists_onb_named_of_defData` and `exists_onb_named_inN_of_defData`
  (dropped from `SymmetricCore` in Push H4a so Holy–Schilhan stages can use the same core).
* **A1** `hdense : closure 𝔠.inN = Set.univ` (`H^N` is dense in its completion): only for the
  `= ⊤` form `exists_onb_named_of_defData`. The form `exists_onb_named_inN_of_defData`
  (`H^N ⊆ cl span B`) does not assume it.

**Consistency** (`stage2_consistent`): `trivialSystem`'s core, `trivialDefData`, `trivialAssembly`,
`binRows` and `trivialSystem_dense` (A1) satisfy all of these at once (for `trivialSystem` the
rebuilt system is the old one, by `rfl`). The instance is trivial (`N = V[G]`), so it does not
test Cohen symmetry.
-/

namespace OnbCohen

open Equiv Submodule

universe u

variable {X : Type*} {a : ℕ → ℕ → X} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {E₀ : Finset ℕ} {VN SN : Type*}
  [MulAction (Perm ℕ) VN] [MulAction (Perm ℕ) SN] {𝔠 : SymmetricCore a H E₀ VN SN}

/-- **The full system from the core and the Stage 2 primitives**: the seven level-closure fields
of `SymmetricSystem` are filled by the `DefData` theorems of Pushes 9a–9c. -/
def DefData.toSystem (Dd : DefData 𝔠) : SymmetricSystem a H E₀ VN SN where
  toSymmetricCore := 𝔠
  zero_mem_level := Dd.zero_mem_level
  add_mem_level := Dd.add_mem_level
  ratSmul_mem_level := Dd.ratSmul_mem_level
  I_smul_mem_level := Dd.I_smul_mem_level
  exists_name_closure := Dd.exists_name_closure
  exists_leastNorm := Dd.exists_leastNorm
  exists_proj := Dd.exists_proj

@[simp] lemma DefData.toSystem_toSymmetricCore (Dd : DefData 𝔠) :
    Dd.toSystem.toSymmetricCore = 𝔠 := rfl

/-- Naming in the rebuilt system is naming in the core. -/
lemma DefData.toSystem_named_iff (Dd : DefData 𝔠) {B : Set H} :
    Dd.toSystem.Named B ↔ 𝔠.Named B := Iff.rfl

/-- **The Theorem over the reduced interface.** From a symmetric core, the Stage 2 primitives,
assembly data on the rebuilt system, a dense generic, A1 (`H^N` dense in its completion) and
`hlev` (`⋃_E S_E = H^N`): some named `B ⊆ H^N` is orthonormal with dense span. -/
theorem exists_onb_named_of_defData (Dd : DefData 𝔠) (𝔄 : AssemblyData.{u} Dd.toSystem)
    (hd : Dense a) (hdense : closure 𝔠.inN = Set.univ)
    (hlev : ∀ h ∈ 𝔠.inN, ∃ E, h ∈ level 𝔠.Gr 𝔠.vHS 𝔠.vval E) :
    ∃ B ⊆ 𝔠.inN, Orthonormal ℂ (Subtype.val : B → H) ∧
      (span ℂ B).topologicalClosure = ⊤ ∧ 𝔠.Named B :=
  𝔄.exists_onb_named hd hdense hlev

/-- **The Theorem over the reduced interface, A1-free form:** under `hlev`, the closed span of `B`
contains `H^N`. No density hypothesis. -/
theorem exists_onb_named_inN_of_defData (Dd : DefData 𝔠) (𝔄 : AssemblyData.{u} Dd.toSystem)
    (hd : Dense a) (hlev : ∀ h ∈ 𝔠.inN, ∃ E, h ∈ level 𝔠.Gr 𝔠.vHS 𝔠.vval E) :
    ∃ B ⊆ 𝔠.inN, Orthonormal ℂ (Subtype.val : B → H) ∧
      𝔠.inN ⊆ (span ℂ B).topologicalClosure ∧ 𝔠.Named B :=
  𝔄.exists_onb_named_inN hd hlev

/-- For `trivialSystem`, rebuilding from the core and `trivialDefData` gives the old system. -/
lemma trivialDefData_toSystem {X : Type*} (a : ℕ → ℕ → X) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (E₀ : Finset ℕ) :
    (trivialDefData a H E₀).toSystem = trivialSystem a H E₀ := rfl

/-- **Joint consistency of the Stage 2 hypotheses.** A core, `DefData` on it, `AssemblyData` on
the rebuilt system, a dense generic, A1 (`closure inN = univ`), and `hlev` (`⋃_E S_E = inN`)
exist together (on `ℂ`, for any `E₀`). -/
theorem stage2_consistent (E₀ : Finset ℕ) :
    ∃ (𝔠 : SymmetricCore binRows ℂ E₀ (TrivName ℂ) (TrivName (Set ℂ))) (Dd : DefData 𝔠),
      Nonempty (AssemblyData.{0} Dd.toSystem) ∧ Dense binRows ∧ closure 𝔠.inN = Set.univ ∧
        (∀ h ∈ 𝔠.inN, ∃ E, h ∈ level 𝔠.Gr 𝔠.vHS 𝔠.vval E) :=
  ⟨_, trivialDefData binRows ℂ E₀,
    (trivialDefData_toSystem binRows ℂ E₀).symm ▸ (assemblyData_dense_nonempty E₀).2.1,
    dense_binRows, trivialSystem_dense binRows ℂ E₀,
    trivialSystem_exists_level binRows ℂ E₀⟩

end OnbCohen
