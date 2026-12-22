import OnbCohen.Hilbert.CpxGraphs

/-!
# Milestone M2 with full non-vacuity at a single hull and generic (Stage 4, Push 30b, part 4)

Design `stage4-design.md` §8 (O13 B1), §9 (O13b C1, C4): we generalise Push 30's
`cohen_onb_clause` to any `CohenHull5 S` and generic `G`, then instantiate every conjunct of
Milestone M2 **together with** full nontrivial non-vacuity (`cpxIPS N ∈ N`,
`IsSigmaHilbN N (cpxIPS N)`, `IsONBN N (cpxIPS N) {cpxCut 1}`, and `∃ x ∈ ipsX (cpxIPS N),
x ≠ vzero (cpxIPS N)`) at one hull `cohenHull6` and one generic `genericG cohenHull6`.

## Main results
* `cohen_onb_clause_of`: the ONB clause of `M2` for any `CohenHull5 S` and generic `G`.
* `cohen_model_M2_of`: all conjuncts of `M2` for any `CohenHull5 S` and generic `G`.
* `cohen_cpxIPS_nonvacuous_of`: `ℂ^N` (`cpxIPS N`) is a nonzero `σ`-complete Hilbert space of
  `N = modelNOf S G` with orthonormal basis `{cpxCut 1}`, for any `CohenHull6 S` and generic `G`.
* **`cohen_model_M2_full`**: all conjuncts of `def M2` and the full `ℂ^N` non-vacuity witness at
  the single model `N = modelNOf cohenHull6 (genericG cohenHull6)`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen

section General

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- **The ONB clause of M2 for any `CohenHull5` hull and generic `G`.** -/
theorem cohen_onb_clause_of (hS : CohenHull5 S) (hG : IsGenericM S G) :
    ∀ h ∈ modelNOf S G, IsSigmaHilbN (modelNOf S G) h →
      ∃ B ∈ modelNOf S G, IsONBN (modelNOf S G) h B := by
  intro h _ hσ
  set hh := hσ.isIPS
  obtain ⟨Hd, hHd, hv, E₀, hE₀⟩ := exists_spaceName hh.mem_N
  obtain ⟨B, -, horth, hspan, b, hb, hbv⟩ := cohen_exists_onb hS hG hh hHd hv hE₀ hσ
  set F := valOf S G b
  have hF : F ∈ modelNOf S G := valOf_mem_N_of_hsin hb
  have hBN := sep_mem_mem_modelNOf hG hF (hh.ipsX_mem_N isTransitive_modelNOf)
  have hsub : F.sep (· ∈ ipsX h) ⊆ ipsX h := fun z hz ↦ (ZFSet.mem_sep.1 hz).2
  have himg : embed hh '' {y : Vec h | y.1 ∈ F.sep (· ∈ ipsX h)} = B := by
    rw [← hbv]
    change _ = svalS hh b
    rw [svalS_of_mem hh hb.1, svalOf]
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq, ZFSet.mem_sep]
    exact ⟨fun h ↦ h.1, fun h' ↦ ⟨h', y.2⟩⟩
  refine ⟨_, hBN, isONBN_of_completion hh hBN hsub ?_ ?_⟩
  · rw [himg]; exact horth
  · rw [himg]; exact hspan

/-- **All conjuncts of Milestone M2 for any `CohenHull5` hull and generic `G`** (one `S`, one `G`,
design §9 C4). -/
theorem cohen_model_M2_of (hS : CohenHull5 S) (hG : IsGenericM S G) :
    let N := modelNOf S G
    N.IsTransitive ∧ ZFSet.omega ∈ N ∧ {x | x ∈ N}.Countable ∧
      NOf S G ⊨ ZF Lset ∧ NOf S G ⊨ ∼(CC Lset) ∧ HasGaussRat N ∧
      ∀ h ∈ N, IsSigmaHilbN N h → ∃ B ∈ N, IsONBN N h B :=
  ⟨isTransitive_modelNOf, omega_mem_modelNOf hG hS.omega_mem, countable_modelNOf _,
    NOf_ZF hG hS.omega_mem, NOf_not_CC hS.toCohenHull2 hG,
    hasGaussRat_modelNOf hS.toCohenHull4 hG, cohen_onb_clause_of hS hG⟩

/-- **Full nontrivial non-vacuity (`ℂ^N`) for any `CohenHull6` hull and generic `G`**:
`cpxIPS N ∈ N` is a nonzero `σ`-complete complex inner product space of `N` with orthonormal basis
`{cpxCut 1}`. -/
theorem cohen_cpxIPS_nonvacuous_of (hS : CohenHull6 S) (hG : IsGenericM S G) :
    let N := modelNOf S G
    cpxIPS N ∈ N ∧ IsSigmaHilbN N (cpxIPS N) ∧ IsONBN N (cpxIPS N) {cpxCut 1} ∧
      ∃ x ∈ ipsX (cpxIPS N), x ≠ vzero (cpxIPS N) := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hC := cpxClosed_modelNOf hS hG
  have hLim := cpxLimClosed_modelNOf hS.toCohenHull5 hG
  have hmem := cpxIPS_mem_modelNOf hS hG
  have hB := singleton_cpxCut_one_mem hS.toCohenHull4 hG
  exact ⟨hmem, isSigmaHilbN_cpxIPS' hN hC hLim hmem, isONBN_cpxIPS' hN hC hB,
    exists_ne_vzero_cpxIPS' hN hC⟩

end General

/-- **Milestone M2 with full nontrivial non-vacuity at one hull and one generic** (O13 B1,
O13b C1/C4). For `N = modelNOf cohenHull6 (genericG cohenHull6)`: `N` is transitive, countable,
contains `ω`, satisfies `ZF` and `¬CC` (real membership), contains every Gaussian-rational code,
every `σ`-complete complex inner product space `h ∈ N` has an orthonormal basis `B ∈ N`, and the
1-dimensional space `ℂ^N = cpxIPS N` lies in `N`, is a nonzero `σ`-complete space of `N`, and has
orthonormal basis `{cpxCut 1}`. -/
theorem cohen_model_M2_full :
    let N := modelNOf cohenHull6 (genericG cohenHull6)
    N.IsTransitive ∧ ZFSet.omega ∈ N ∧ {x | x ∈ N}.Countable ∧
      NOf cohenHull6 (genericG cohenHull6) ⊨ ZF Lset ∧
      NOf cohenHull6 (genericG cohenHull6) ⊨ ∼(CC Lset) ∧ HasGaussRat N ∧
      (∀ h ∈ N, IsSigmaHilbN N h → ∃ B ∈ N, IsONBN N h B) ∧
      cpxIPS N ∈ N ∧ IsSigmaHilbN N (cpxIPS N) ∧ IsONBN N (cpxIPS N) {cpxCut 1} ∧
      ∃ x ∈ ipsX (cpxIPS N), x ≠ vzero (cpxIPS N) := by
  have hG := isGenericM_genericG cohenHull6
  have ⟨h1, h2, h3, h4, h5, h6, h7⟩ := cohen_model_M2_of cohenHull6_spec.toCohenHull5 hG
  have ⟨h8, h9, h10, h11⟩ := cohen_cpxIPS_nonvacuous_of cohenHull6_spec hG
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩

end OnbCohen.Hilbert
