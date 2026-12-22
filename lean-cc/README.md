# Lean: ZF + "every Hilbert space has an orthonormal basis" does not prove countable choice

Lean 4.36.0, Mathlib v4.36.0. This is a variant of the project in [`lean/`](../lean/README.md): the symmetric model is built
with ω stages instead of ω₁. It is a complete project of its own, so most files are the same as in `lean/`.

```lean
-- OnbCohen/HS/HOmega.lean
theorem OnbCohen.HS.not_models_CC_of_ZF_ONB_C :
    ¬ ((ZF Lset ∪ {ONB_C}) ⊨ᵇ CC Lset)
```

`omega_model`, in the same file, gives the countable transitive model behind it: ZF + ONB_C + ONBσ + ¬CC.
`omega_model_nonvacuous` (`HS/HOmegaCpx.lean`) shows that this model contains a nonzero Hilbert space.
The sentences, `⊨ᵇ` and the conventions are explained in [`lean/README.md`](../lean/README.md).

## What is new
| File | Content |
| --- | --- |
| `HS/Cond.lean` | `Stage` has order type ω (ω₁ in `lean/`) |
| `Hilbert/M3/NearestPoint.lean` | nearest points inside a transitive model of ZF, without choice |
| `HS/CauchyComplete.lean` | in the model, Cauchy-complete implies σ-complete |
| `HS/NotCC.lean` | countable choice fails in the model |
| `HS/HOmega.lean`, `HS/HOmegaTrivial.lean`, `HS/HOmegaCpx.lean` | the main theorem and the non-vacuity check |

A few other files differ from `lean/` by one-line adjustments. The files that prove dependent choice and its
consequences are left out, because DC fails in this model.

Some names and comments still come from the ω₁ version. In particular `omega1Z` is the set of stages, which here is ω.

## Checking it
In this folder run `lake exe cache get`, then `lake build`. Then in a scratch file:

```lean
import OnbCohen
#print axioms OnbCohen.HS.not_models_CC_of_ZF_ONB_C
```

It should show only `propext`, `Classical.choice` and `Quot.sound`.

Licence: Apache 2.0 ([LICENSE](LICENSE)).
