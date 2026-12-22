import OnbCohen.Hilbert.M3.CpxZF

/-!
# The length-`ω` model is not vacuous

The model of `HS/HOmega.lean` contains the one-dimensional space `ℂ`, which is nonzero and
Cauchy-complete there and so has an orthonormal basis there.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen OnbCohen.Hilbert

theorem omega_model_nonvacuous :
    let N := modelNOf hsHull2 (genericG hsHull2)
    cpxIPS N ∈ N ∧ IsCauchyHilbN N (cpxIPS N) ∧ (∃ B ∈ N, IsONBN N (cpxIPS N) B) ∧
      ∃ x ∈ ipsX (cpxIPS N), x ≠ vzero (cpxIPS N) := by
  have hG := isGenericM_genericG hsHull2
  have hN : (modelNOf hsHull2 (genericG hsHull2)).IsTransitive := isTransitive_modelNOf
  have hω := omega_mem_modelNOf hG hsHull2_spec.omega_mem
  have hZF := NOf_ZF hG hsHull2_spec.omega_mem
  have hnv := cpxIPS_nonvacuous_of_ZF hN hω hZF
  exact ⟨hnv.1, hnv.2.1,
    (realize_ONB_C_of_ZF hN hω hZF).1 (NOf_ONB_C hsHull2_spec hG) _ hnv.1 hnv.2.1, hnv.2.2.2.2⟩

end OnbCohen.HS
