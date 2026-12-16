import OnbCohen.Hilbert.M3.CpxZF

/-!
# A nonzero Cauchy-complete space of the H-final model (Push H6)

`HS/HFinal.lean` proves that `N = modelNOf hsHull2 (genericG hsHull2)` satisfies
`ZF + DC + ONB_C + ¬AC`, and exhibits the zero space as a Cauchy-complete space of `N`. Here
the one-dimensional space `ℂ^N` (`cpxIPS N`) is shown to be a Cauchy-complete space of `N` as
well, so the clause "every Cauchy-complete space has an orthonormal basis" is not empty. This
is `cpxIPS_nonvacuous_of_ZF` (`Hilbert/M3/CpxZF.lean`, true in every transitive model of `ZF`)
applied to `N`.

## Main result
* `hs_HFinal_nonvacuous_cpx`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen OnbCohen.Hilbert

/-- **Non-vacuity of the Cauchy-complete clause in the H-final model** (the model of
`hs_model_HFinal`). For `N = modelNOf hsHull2 (genericG hsHull2)`: the one-dimensional space
`cpxIPS N` is an element of `N`, it is Cauchy-complete and σ-complete in the sense of `N`,
`{cpxCut 1}` is an orthonormal basis of it, and it is not the zero space. -/
theorem hs_HFinal_nonvacuous_cpx :
    let N := modelNOf hsHull2 (genericG hsHull2)
    cpxIPS N ∈ N ∧ IsCauchyHilbN N (cpxIPS N) ∧ IsSigmaHilbN N (cpxIPS N) ∧
      IsONBN N (cpxIPS N) {cpxCut 1} ∧ ∃ x ∈ ipsX (cpxIPS N), x ≠ vzero (cpxIPS N) := by
  have hG := isGenericM_genericG hsHull2
  exact cpxIPS_nonvacuous_of_ZF isTransitive_modelNOf
    (omega_mem_modelNOf hG hsHull2_spec.omega_mem) (NOf_ZF hG hsHull2_spec.omega_mem)

end OnbCohen.HS
