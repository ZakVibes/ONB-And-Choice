# Lean formalization

Lean 4.36.0, Mathlib v4.36.0. 185 files, about 52,000 lines. It includes a library for symmetric extensions.

## Main theorems

```lean
-- OnbCohen/HS/HFinal.lean
theorem OnbCohen.HS.not_models_choice_of_ZF_DC_ONB_C :
    ¬ ((ZF Lset ∪ {Cohen.DC Lset, ONB_C}) ⊨ᵇ choice Lset)

-- OnbCohen/Hilbert/M3/M3ZF.lean
theorem OnbCohen.Hilbert.not_models_CC_of_ZF_ONBσ :
    ¬ ((ZF Lset ∪ {ONBσ}) ⊨ᵇ CC Lset)
```

`⊨ᵇ` is Mathlib's semantic entailment: true in every model. "Does not prove" follows by soundness, which is not stated
here. Both rest on explicit countable transitive models: `hs_model_HFinal` (`HS/HFinal.lean`) and `cohen_model_M3`
(`Hilbert/M3/M3.lean`).

- **`ONB_C`**: every Cauchy-complete complex inner product space has an orthonormal set with dense span.
- **`ONBσ`**: the same for σ-complete spaces.
- **`DC`, `CC`, `choice`**: dependent choice, countable choice, the axiom of choice.

All are sentences in the language with only ∈. Realization lemmas connect them to plain statements about the elements of
a transitive model: `realize_ONB_C_of_ZF`, `realize_ONBσ_of_ZF`, `realize_DC_set`, `realize_CC_set`.
`hs_HFinal_nonvacuous_cpx` (`HS/HFinalCpx.lean`) shows that the model contains a nonzero Hilbert space.

## Checking it

1. Install Lean with [elan](https://github.com/leanprover/elan).
2. In this folder run `lake exe cache get`, then `lake build`. The first build is slow and needs plenty of memory.
   `Hilbert/M3/CauchySentence.lean` alone takes about 7 minutes.
3. In a scratch file:

   ```lean
   import OnbCohen
   #print axioms OnbCohen.HS.not_models_choice_of_ZF_DC_ONB_C
   #print axioms OnbCohen.Hilbert.not_models_CC_of_ZF_ONBσ
   ```

   Both should show only `propext`, `Classical.choice` and `Quot.sound`.
4. To check the *meaning*, read `Forcing/ZF.lean`, `Cohen/CC.lean`, `Cohen/DC.lean`, `Hilbert/Predicates.lean`,
   `Hilbert/M3/Sentence.lean`, the start of `Hilbert/M3/CauchySentence.lean`, and the two headline files.

## Conventions and limits
- Complex spaces only. Scalars are pairs of Dedekind cuts belonging to the model.
- The inner product is linear in the second slot.
- "Dense span" is stated with Gaussian-rational coefficients.
- The HS model is a one-step symmetric extension. It is not proved equal to Holy and Schilhan's model.
- The ordering principle and the Boolean prime ideal theorem are not formalized.

Comments in the code mention "Push" numbers, audits and design files (`hs-design.md`, `onb-cohen.tex` and others). These
are internal working notes that are not included here.
