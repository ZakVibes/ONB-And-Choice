# Orthonormal bases and non-measurable sets

*Draft note, 2026-12-16. AI-generated and AI-checked; no human expert has read it.*

**Summary.** Work in ZF with countable choice for sets of reals, CC(ℝ). If every Hilbert space has an orthonormal
basis, then there is a set of reals that is not Lebesgue measurable, and one without the Baire property. A single
explicit Hilbert space H is enough. So ONB ("every Hilbert space has an orthonormal basis") fails in every model of
ZF + DC + LM, where LM says that every set of reals is Lebesgue measurable.

**Corollary (using a theorem of Glazer's manuscript [G]).** Relative to a strongly inaccessible cardinal, ZF + DC + "there is a
charge on P(ω)" does not prove ONB, even for this one space H. A free ultrafilter on ω does give H an orthonormal basis,
in ZF.

## 1. Definitions

- A **Hilbert space** is an inner product space that is *σ-complete*: every decreasing sequence of nonempty closed sets
  with diameters tending to 0 has nonempty intersection [BFK]. This implies that Cauchy sequences converge, and under DC
  (or countable choice) the two are equivalent. So in models of DC the choice of definition does not matter.
- An **orthonormal basis** (ONB) is an orthonormal set with dense linear span.
- A **charge** is a finitely additive m: P(ω) → [0,1] with m(ω) = 1 and m({i}) = 0 for every i.

## 2. The space H

Fix an irrational α, say α = √2. Let 𝕋 = ℝ/ℤ and Z = 𝕋^ω. Let Γ be the group of finitely supported g: ω → ℤ, acting on
Z by (g·x)_r = x_r + g(r)α (mod 1). The action is free, because α is irrational.

- For x, y in the same orbit let g be the unique element with y = g·x, and put Δ(x,y) = Σ_r g(r) ∈ ℤ. Then
  Δ(x,z) = Δ(x,y) + Δ(y,z).
- For an orbit c let L_c = {f: c → ℂ : f(y) = e^{2πiαΔ(x,y)} f(x) for all x, y ∈ c}. This is a one-dimensional space with
  inner product ⟨f,h⟩ = f(x)·conj(h(x)), the same for every x ∈ c.
- H is the ℓ²-sum of the L_c over all orbits c.

**Lemma 1 (ZF).** H is σ-complete.

*Proof.* Let C_0 ⊇ C_1 ⊇ … be nonempty closed sets with diameters tending to 0. For each orbit c, the closures of the
projections of the C_k to L_c are nested, nonempty and closed, with diameters tending to 0. L_c is isometric to ℂ, so
they have exactly one common point v_c. No choice is made, since v_c is unique; so v = (v_c)_c is a set by Replacement.

Let u ∈ C_k, let F be a finite set of orbits and let ε > 0. Take m ≥ k with diam C_m < ε/(|F|+1), and some w ∈ C_m. Then
‖v_c − w_c‖ ≤ diam C_m for c ∈ F, so (Σ_{c∈F} ‖v_c − u_c‖²)^{1/2} ≤ ‖w − u‖ + ε ≤ diam C_k + ε. Hence v − u ∈ H and
‖v − u‖ ≤ diam C_k. So v ∈ H. For each k and each m ≥ k, C_m ⊆ C_k has a point within diam C_m of v, so v ∈ C_k. ∎

## 3. The theorem

**Theorem 2 (ZF + CC(ℝ)).** If H has an orthonormal basis, then some set of reals is not Lebesgue measurable, and some
set of reals does not have the Baire property.

### Step 1: a phase function (ZF)
Let B be an ONB of H. Fix an orbit c and, for this calculation only, a unit vector u in L_c. By Parseval,
Σ_{b∈B} ‖b_c‖² = Σ_{b∈B} |⟨b,u⟩|² = 1. So the maximum m_c = max_b ‖b_c‖ is positive and is attained on a finite nonempty
set F_c ⊆ B. For x ∈ c define

- A(x) = { b_c(x)/m_c : b ∈ F_c }, a finite nonempty set of complex numbers of modulus 1;
- N(x) = |A(x)| ≥ 1, the number of *distinct* phases;
- Φ(x) = the product of the elements of A(x). The order does not matter.

If y is in the orbit of x, then A(y) = e^{2πiαΔ(x,y)}·A(x). So N(y) = N(x) and

  Φ(y) = e^{2πiαN(x)Δ(x,y)} Φ(x).  (∗)

Cover the unit circle by finitely many arcs I_1, …, I_J of diameter less than 1/10. Let
E_{n,j} = {x ∈ Z : N(x) = n and Φ(x) ∈ I_j}. These countably many *cells* cover Z.

**Choice of shift.** Given n ≥ 1, αn is irrational, so there is k ∈ ℤ with |e^{2πiαnk} − 1| > 1. For M ∈ ω let T add kα to
coordinate M and fix all the others. Then Δ(x,Tx) = k. If both x and Tx were in E_{n,j}, then |Φ(Tx) − Φ(x)| < 1/10. But
(∗) gives |Φ(Tx) − Φ(x)| = |e^{2πiαnk} − 1| > 1. So **no cell E_{n,j} meets its own shift T⁻¹(E_{n,j})**, for any M.

### Step 2: measure
Let μ be the product measure on Z, defined through countable covers by finite unions of rational boxes. CC(ℝ) gives
countable subadditivity, since near-optimal covers are coded by reals. Binary digits identify (Z, μ) with Lebesgue measure
on [0,1] up to coded null sets, so a set that is not μ-measurable yields a set of reals that is not Lebesgue measurable.

Suppose every cell is measurable. By countable subadditivity some cell E = E_{n,j} has measure a > 0.
- Cover E by basic sets V_0, V_1, … (finite unions of rational boxes) of total measure less than 1.1a. Choose R so that
  the sets V_r with r ≥ R have total measure less than 0.1a. Let U = V_0 ∪ … ∪ V_{R−1}.
- Then μ(E∖U) < 0.1a, so μ(U) > 0.9a. Also U∖E ⊆ (⋃_r V_r)∖E, so
  μ(U∖E) < 1.1a − a = 0.1a.
- U depends only on coordinates below some M. Take T as above, shifting coordinate M. T preserves U and μ.
- So U ∖ (E ∩ T⁻¹E) ⊆ (U∖E) ∪ T⁻¹(U∖E) has measure less than 0.2a < μ(U). Hence E meets T⁻¹E, a contradiction.

### Step 3: category
Suppose every cell has the Baire property. CC(ℝ) makes countable unions of meagre subsets of Z meagre, so by the Baire
category theorem some cell E = E_{n,j} is non-meagre. It is therefore comeagre in some nonempty basic open set U that
restricts only coordinates below some M. Take T shifting coordinate M. T maps U to itself and is a homeomorphism, so E and
T⁻¹E are both comeagre in U and they meet, a contradiction. The Baire property passes between Z and ℝ through standard
homeomorphisms of comeagre subsets. ∎

**Real Hilbert spaces.** The same holds if each L_c is replaced by the two-dimensional real space of maps f: c → ℝ² with
f(y) = (rotation by 2παΔ(x,y)) f(x). Parseval then gives Σ_b ‖b_c‖² = 2, and the rest is unchanged.

**Corollary 3.** ONB fails in every model of ZF + DC + LM, and in every model of ZF + DC + "all sets of reals have the
Baire property". In particular it fails in Solovay's model.

## 4. Charges and ultrafilters

**Corollary 4.** Assume Theorem 1.2 of [G]: over a model of ZFC with a strongly inaccessible cardinal there is a
symmetric extension satisfying ZF + DC + LM + "there is a charge on P(ω)"; in particular, if ZFC + "there is a strongly
inaccessible cardinal" is consistent, then so is that theory. In any model of it, H has no orthonormal basis. So, under the
same consistency assumption, ZF + DC + "there is a charge" does not prove ONB.

*Proof.* Theorem 2, since DC implies CC(ℝ). ∎

Only the measure half of Theorem 2 applies. As [G] points out, any charge gives a set without the Baire property. The
corollary says nothing about the model of Theorem 1.1 of [G], because CC(ℝ) fails there. We have not checked the proofs
in [G], which is itself an AI-generated manuscript without outside review.

**Proposition 5 (ZF).** If there is a free ultrafilter 𝒰 on ω, then H has an orthonormal basis.

*Proof.* Let Ψ(x) be the 𝒰-limit, as k → ∞, of e^{2πi(x_0 + … + x_{k−1})}. It exists and is unique in ZF: take
𝒰-limits of the real and imaginary parts, which are bounded real sequences. If g is supported below M, then for every k ≥ M the k-th term for g·x is e^{2πiαΣg} times the k-th term for x. So
Ψ(g·x) = e^{2πiαΔ(x,g·x)} Ψ(x). Thus Ψ restricted to each orbit c is a unit vector in L_c, defined without choices, and these
vectors form an ONB. ∎

**Why a charge is not enough.** With a charge m in place of 𝒰, take the average
Ψ_m(x) = ∫ e^{2πi(x_0 + … + x_{k−1})} dm(k). It still transforms correctly, because m ignores finite sets. But it can be 0,
and then it gives no unit vector. Under CC(ℝ) + LM it is 0 for almost every x. Otherwise the invariant set
S = {x : Ψ_m(x) ≠ 0} would have positive measure, and Ψ_m/|Ψ_m| would satisfy (∗) on S with N = 1. One of its finitely many
cells in S would then have positive measure, and Step 2 applied to that cell gives a contradiction.

## 5. Related results and a question

- ONB does not give back full choice, even with DC: ZF + DC + ONB does not prove AC ([theorem-hs.md](theorem-hs.md), and
  a Lean proof for complex spaces in [`lean/`](../lean)).
- **Question (we don't know the answer).** Does ZF + DC + ONB prove that there is a charge on P(ω), or even a free
  ultrafilter? (A free ultrafilter gives a charge, so the second would be stronger.)

## 6. Status
- Theorem 2 and Lemma 1 were found with Gemini 4 Neon, refereed by GPT-6.2 Sol (which confirmed them after small repairs,
  included here), and re-read by Claude Opus 5.5. Corollary 4 and the remark on averaging against a charge were written by
  Claude on 2026-12-16. Gemini 4 Neon then re-derived the whole note and found no error; its wording repairs are included.
- **Nothing in this note is formalized in Lean.**
- A limited literature search found no earlier source for Theorem 2. We do not claim it is new.

## References
- [BFK] B. Blackadar, I. Farah, A. Karagila, *Hilbert spaces without countable AC*, arXiv:2304.09602.
- [G] E. Glazer, *Lebesgue measurability and a charge on the integers*, v1.0.0, 16 December 2026,
  https://github.com/elliotglazer/astra-6-3-math/tree/lm-charge-v1.0.0/lm-charge.
