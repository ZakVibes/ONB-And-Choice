# Orthonormal bases without the axiom of choice

In ZFC every Hilbert space has an orthonormal basis. Write **ONB** for that statement. How much choice does it need, and
how much does it give back? This repository has four results over ZF and a Lean 4 formalization of three of them.

**This is AI-generated research.** Language models found, wrote and checked the proofs, directed by a person who is not a
set theorist. **No human expert has read them.** Corrections are very welcome: please open an issue.

## Results

| Result | Prose proof | Lean |
| --- | --- | --- |
| **ZF + DC + ONB does not prove AC.** "Hilbert space" here means Cauchy-complete inner product space. | [theorem-hs.md](notes/theorem-hs.md) | Yes, for complex spaces: `not_models_choice_of_ZF_DC_ONB_C` |
| **ZF + ONB does not prove countable choice.** Again for Cauchy-complete spaces. Added 2026-12-21. | [theorem-cc.md](notes/theorem-cc.md) | Yes, for complex spaces: `not_models_CC_of_ZF_ONB_C` (in `lean-cc/`) |
| **The same for σ-complete spaces** (nested nonempty closed sets with diameters tending to 0 meet). This was the earlier result and now follows from the one above. Its proof uses a different model, Cohen's. | [theorem-cm.md](notes/theorem-cm.md) | Yes, for complex spaces: `not_models_CC_of_ZF_ONBσ` |
| **ZF + CC(ℝ) + ONB proves that some set of reals is not Lebesgue measurable**, and some set lacks the Baire property. This holds for either meaning of "Hilbert space". | [measurability.md](notes/measurability.md) | No |

The first result concerns a question that Pietsch lists as open (*History of Banach Spaces and Linear Operators*, 2007,
§7.5.18): does "every Hilbert space has an orthonormal basis" imply the axiom of choice? We found no earlier answer, but
our search was limited, so we do not claim priority.

### Connection with charges and Lebesgue measurability
Elliot Glazer's [manuscript](https://github.com/elliotglazer/astra-6-3-math/tree/lm-charge-v1.0.0/lm-charge) starts from a
strongly inaccessible cardinal and builds a model of ZF + DC in which every set of reals is Lebesgue measurable and there is
a charge on P(ω). By the fourth result, **ONB fails in that model**. So, given his theorem and the consistency of an
inaccessible, ZF + DC + "there is a charge" does not prove ONB. The proof uses one explicit Hilbert space. A free ultrafilter
on ω does give that space a basis, in ZF. His manuscript is also AI-generated and not yet externally reviewed, and we have
not checked its proofs. Details are in [measurability.md, §4](notes/measurability.md).

**A question we can't answer:** does ZF + DC + ONB prove that there is a charge on P(ω), or a free ultrafilter?

## How far each result has been checked
- **Lean.** The three formalized theorems compile with no `sorry` and use only Lean's three standard axioms. What Lean cannot
  check is whether the formal statements say what we claim. AI auditors read them; no human has.
- **Prose.** Referee passes by models from other companies than the one that wrote the draft (Claude, Gemini and GPT models
  were used). Each note says what was checked.
- **The Lean models for the first two results are not literally the ones in the notes.** They are one-step symmetric
  extensions designed after Holy and Schilhan's model (arXiv:2504.02744). Lean does not prove that they are the same.
- The prose proofs of the first two results use Holy and Schilhan's paper with some details filled in by us. Those details
  are also unchecked by a human. The Lean proofs do not depend on them.

## Layout
- `notes/`: the four proofs.
- `lean/`: the formalization (Lean 4.36.0, Mathlib v4.36.0). See [lean/README.md](lean/README.md) for the exact statements
  and how to check them.
- `lean-cc/`: the second result, a variant of the same project. See [lean-cc/README.md](lean-cc/README.md).

## Licence
Lean code: Apache 2.0 ([lean/LICENSE](lean/LICENSE), same in `lean-cc/`). Notes: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
