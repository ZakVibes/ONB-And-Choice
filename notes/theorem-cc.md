# "Every Hilbert space has an orthonormal basis" does not imply countable choice

*Draft note, 2026-12-21. Written and checked by AI models; no human expert has read it. The complex case is proved in Lean
([lean-cc/](../lean-cc/README.md)), for a one-step version of the model used here.*

**Theorem.** If ZF is consistent, so is ZF + ONB_C + ¬CC. Here ONB_C says that every Cauchy-complete real or complex
inner-product space has an orthonormal basis (an orthonormal set with dense span), and CC is countable choice.

This strengthens [Theorem CM](theorem-cm.md), which has the same conclusion for σ-complete spaces only. Every σ-complete
space is Cauchy-complete in ZF, so ONB_C implies the σ-complete version ONB_σ. Without countable choice the converse can
fail.

"HS" below is the note [theorem-hs.md](theorem-hs.md), whose notation we use, and "H–S" is Holy and Schilhan,
arXiv:2504.02744.

## The model
Let 𝒩 be the Holy–Schilhan symmetric iteration over L, stopped at length ω instead of ω₁. Stage n adds a sequence
⟨g_{n,i} : i < ω⟩. Put C_n = {g_{n,i} : i < ω} and A_n = ⋃_{k<n} C_k. For n ≥ 1 each g_{n,i} is a generic surjection
ω → A_n. By footnote 7 of H–S, the results of their §§5–6 hold for every length δ ≤ ω₁. The facts we need from HS §3
hold at length ω:
- **(collapse)** every x ∈ 𝒩 has support ∅ or {n} × a for a single stage n and a finite a ⊆ ω. We say that x has stage ≤ m if
  it has a finite support contained in (m+1) × ω;
- **(definability)** if x is definable in 𝒩 from parameters and from invariant classes, the union of supports of the
  parameters is a support of x;
- **(padding)** a set of stage ≤ m has support {(m+1, 0)};
- g_{n,i} has least support {(n,i)}.

"x has stage ≤ m" is expressible in 𝒩 from m and the invariant classes A and F (HS §5). 𝒩 fails DC, and the argument
below uses no choice in 𝒩.

## 1. Countable choice fails
The sequence ⟨C_n : n < ω⟩ has an invariant name. Suppose c ∈ 𝒩 chooses c(n) ∈ C_n for all n. By collapse, c has a support
at stages ≤ m for some m. For n > m, c(n) = g_{n,i} for some i. By definability it has that same support, which contradicts
its least support {(n,i)}. ∎

## 2. Cauchy-complete spaces are σ-complete in 𝒩
Let H ∈ 𝒩 be Cauchy-complete and let ⟨D_k : k < ω⟩ ∈ 𝒩 be decreasing nonempty closed subsets with diameters tending to 0.
We find a point in every D_k.

**The distance function.** For t ∈ H let d(t) = lim_k sup_{c ∈ D_k} ‖t − c‖. The limit exists because the suprema decrease
and are finite once diam D_k is finite.
Then:
1. |d(s) − d(t)| ≤ ‖s − t‖, and ‖s − t‖ ≤ d(s) + d(t);
2. if m = (s+t)/2 then ‖s − t‖² ≤ 2d(s)² + 2d(t)² − 4d(m)² (the parallelogram law at points c ∈ D_k, then k → ∞);
3. inf_H d = 0, since d(c) ≤ diam D_k for c ∈ D_k;
4. if d(y) = 0 then y ∈ D_k for every k, because D_k is closed.

By 4 it is enough to find y ∈ H with d(y) = 0.

**The levels.** By collapse and padding choose α such that H and d have support {(α,0)}. For n ≥ α let
W_n = {t ∈ H : t has stage ≤ n}. Then:
- W_n is nonempty (it contains 0) and closed under midpoints, by definability;
- W_n is definable from H, n and invariant classes, so it has support {(α,0)};
- W_n is well-orderable in 𝒩. Its elements all have support {(n+1,0)}, so 𝒩 injects it into Ord × (A_{n+2})^{<ω}, and
  g_{n+2,0} maps ω onto A_{n+2}, so least preimages well-order A_{n+2};
- ⋃_{n ≥ α} W_n = H.

**Nearest points.** Fix n ≥ α and let r = inf_{W_n} d. We claim there is a unique y_n ∈ H such that every sequence in W_n
with d → r converges to y_n. By 2 and closure under midpoints, ‖s − t‖² ≤ 2(d(s)² − r²) + 2(d(t)² − r²) for s, t ∈ W_n, so
every such sequence is Cauchy, and any two have the same limit. One exists: let s_j be the least element of W_n, in one fixed
well-order, with d(s_j) < r + 1/(j+1). As H is Cauchy-complete, y_n exists. By 1, d(y_n) = r.

**The nearest points do not leave W_α.** y_n is definable in 𝒩 from H, d and W_n, each with support {(α,0)}. So y_n has
support {(α,0)}, that is, y_n ∈ W_α.

**Conclusion.** Every vector of H lies in some W_n, so by 3 the numbers d(y_n) = inf_{W_n} d tend to 0. All the y_n lie in
W_α, so inf_{W_α} d = 0. Hence d(y_α) = 0. ∎

About the length of the iteration the proof uses only that it is a limit ordinal, so that there is always a next stage.

## 3. Orthonormal bases
In 𝒩 every σ-complete space has an orthonormal basis. This is the proof of Theorem HS (HS §§3–7) with ω₁ replaced by ω. DC
is used there only to pass from Cauchy-complete to σ-complete spaces, which is now §2. With §2 this gives ONB_C in 𝒩, and
with §1 the theorem. ∎

## How this has been checked
- **Lean.** `not_models_CC_of_ZF_ONB_C`: ZF + ONB_C does not entail CC, for complex spaces. The model there is a one-step
  symmetric extension designed after 𝒩. Lean does not prove that the two are the same. §2 is formalized as
  `isSigmaHilbN_of_isCauchyHilbN` and §1 as `not_CCin`.
- **Prose.** An earlier version, with two other proofs of §2, was refereed by a Gemini model. The same model audited this version
  and the Lean statements, and its corrections are included.
- **Prior art.** A short web search found no earlier answer. We do not claim priority.

**Open:** does ZF + ONB_C prove choice for countable families of pairs? This model does not decide it.
