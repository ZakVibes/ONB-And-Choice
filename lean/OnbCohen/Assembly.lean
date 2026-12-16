import OnbCohen.LemmaQ
import OnbCohen.GramSchmidt

/-!
# The assembly assumptions (Stage 1, Push 8a)

The Theorem's proof (`onb-cohen.tex`, "Proof of the Theorem") runs transfinite Gram–Schmidt in
each piece `N_E = cl Q_E[S_E]` and takes the union `B`. Three things about it are *not* consequences
of `SymmetricSystem` (Audit O2): that `H^N` is dense in its completion, that `N` lists the pieces
uniformly (Corollary "Uniform levels"), and that `B ∈ N`. The last two are stated here as the
fields of a separate structure `AssemblyData 𝔖` (Push 8 design); `SymmetricSystem`
is unchanged. A1 is not a field (Push 10a, Audit O5): it is a separate hypothesis
`closure 𝔖.inN = Set.univ` of only the `= ⊤` form of the Theorem, so the `H^N ⊆ cl span B` forms
genuinely do not assume it.

* **A1** (hypothesis `hdense`, not a field): `H^N` is dense in Lean's `H` (its
  `V[G]`-completion).
* **A2** `SymmetricSystem.Named B` (a definition, not a field): `B` is the value of an HS set
  name, i.e. "`B ∈ N`" for a set of `N`-vectors.
* **A3** family names `FN` with values `fset f E`, `frel f E`, and `exists_listing`: one named
  family lists every piece `Q_E[S_E]` with a well-order; plus `rows_injective`.
* **A4** `gs_named`: Gram–Schmidt applied piecewise to any named family, then united, is named.

The Gram–Schmidt used here is the non-recursive one of `GramSchmidt.lean` (`gsOut`).

**Consistency** (`trivialAssembly`, `trivialSystem_dense`, `assemblyData_dense_nonempty`):
`trivialSystem` carries `AssemblyData` for every injective generic, its `inN` is dense (A1), and the
binary-expansion rows `binRows` are injective and `Dense`. So the full hypothesis set of
`AssemblyData.exists_onb_named` (system, assembly data, `Dense a`, A1) is jointly satisfiable.
The instance is still trivial: every set is named, so it does not test Cohen symmetry.
-/

namespace OnbCohen

open Equiv

namespace SymmetricSystem

variable {X : Type*} {a : ℕ → ℕ → X} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {E₀ : Finset ℕ} {VN SN : Type*}
  [MulAction (Perm ℕ) VN] [MulAction (Perm ℕ) SN] (𝔖 : SymmetricSystem a H E₀ VN SN)

/-- **A2.** "`B ∈ N`" for a set `B` of vectors: `sval b` is the trace `Ḃ^G ∩ H^N` of an HS set
name `Ḃ`; that trace is in `N` by Separation, so `Named B` says that `B` (as a set of
`N`-vectors) is in `N`. -/
def Named (B : Set H) : Prop := ∃ b, 𝔖.sHS b ∧ 𝔖.sval b = B

/-- A named set consists of `N`-vectors. -/
lemma Named.subset_inN {𝔖 : SymmetricSystem a H E₀ VN SN} {B : Set H} (hB : 𝔖.Named B) :
    B ⊆ 𝔖.inN := by
  obtain ⟨b, -, rfl⟩ := hB
  exact 𝔖.sval_subset b

end SymmetricSystem

/-- **A2 for the core** (Stage 2): the same definition as `SymmetricSystem.Named`, on a
`SymmetricCore`; `𝔖.Named B ↔ 𝔖.toSymmetricCore.Named B` holds by `Iff.rfl`. -/
def SymmetricCore.Named {X : Type*} {a : ℕ → ℕ → X} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {E₀ : Finset ℕ} {VN SN : Type*}
    [MulAction (Perm ℕ) VN] [MulAction (Perm ℕ) SN] (𝔠 : SymmetricCore a H E₀ VN SN)
    (B : Set H) : Prop :=
  ∃ b, 𝔠.sHS b ∧ 𝔠.sval b = B

universe w

/-- **The assembly data** for a symmetric system `𝔖` (Push 8 design, A3, A4; A2 is the
definition `SymmetricSystem.Named`; A1 is a separate hypothesis since Push 10a). Each field is a
fact about Cohen's model `N` that the note uses in Corollary "Uniform levels" and the proof of the
Theorem; none says anything about bases.

*Family names.* `FN` is a sort of names for families, in `N`, indexed by the finite sets
`e ⊆ A` with `e₀ ⊆ e`, of pairs (set of vectors, binary relation on it). Lean reindexes such a
family by levels `E ⊆ ℕ` through `n ↦ aₙ` (`e = {aₙ : n ∈ E}`; the map is not in `N`, it is only
used in `V[G]` to read off the values, and `rows_injective` makes the reindexing well defined).
`fset f E` and `frel f E` are the `E`-th set and relation of the value of `f`. `fHS f` says `f` is
hereditarily symmetric (and in `V`), so its value is in `N`. Only levels `E ⊇ E₀` matter. -/
structure AssemblyData {X : Type*} {a : ℕ → ℕ → X} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {E₀ : Finset ℕ} {VN SN : Type*}
    [MulAction (Perm ℕ) VN] [MulAction (Perm ℕ) SN] (𝔖 : SymmetricSystem a H E₀ VN SN) where
  /-- The rows of the generic are pairwise distinct. A standard genericity fact (for `n ≠ m`,
  the conditions forcing `aₙ ≠ aₘ` are dense). Needed so that levels `E ⊆ ℕ` correspond to
  finite sets `e = {aₙ : n ∈ E} ⊆ A` (the paper's Lemma ev(b), Corollary "Uniform levels"). Not
  implied by `Dense a`, which allows duplicate rows. -/
  rows_injective : Function.Injective a
  /-- **A3.** Names for level-indexed families of (set of vectors, relation) pairs, as above. -/
  FN : Type w
  /-- **A3.** `f` is hereditarily symmetric (and in `V`), so its value is a family in `N`. -/
  fHS : FN → Prop
  /-- **A3.** The set at level `E` of the family named by `f` (read in `V[G]` via `n ↦ aₙ`). -/
  fset : FN → Finset ℕ → Set H
  /-- **A3.** The relation at level `E` of the family named by `f`. -/
  frel : FN → Finset ℕ → H → H → Prop
  /-- **A3.** The sets of a named family consist of `N`-vectors. (For a family whose value is not
  a family of subsets of `H^N`, Lean's `fset` may be read as its trace on `H^N`; only the listing
  of `exists_listing` and the families fed to `gs_named` matter.) -/
  fset_subset : ∀ f E, fset f E ⊆ 𝔖.inN
  /-- **A3, the uniform listing** (Corollary "Uniform levels" + Lemma Q): some HS family name
  lists, at every level `E ⊇ E₀`, the piece `Q_E[S_E]`, well-ordered. In `N`: by Lemma ev(c),
  `S_e = H ∩ {Ev(ē, τ) : τ ∈ T_{|e|}}` with `ē` the increasing (lexicographic) enumeration of `e`,
  uniformly in `e`; a ground-model well-order `◁` of `V_θ` well-orders each `S_e` by
  `h ↦ the ◁-least τ with Ev(ē, τ) = h` (`W_e`); `Q_e` is defined from `⟨P_e⟩` (in `N` by the same
  corollary); and `Q_e[S_e]` is well-ordered by "`W_e`-least preimage under `Q_e`". All of this is
  defined in `N` from parameters fixed by `fix(E₀)`, so the family has an HS name (F3), and its
  value at `e = {aₙ : n ∈ E}` is `Q_E[S_E]` with that well-order. Well-ordering is absolute, so
  the order is still a well-order in `V[G]`. -/
  exists_listing : ∃ f, fHS f ∧ ∀ E, E₀ ⊆ E →
    fset f E = 𝔖.Q E '' 𝔖.S E ∧ IsWellOrder (fset f E) fun x y ↦ frel f E x y
  /-- **A4, Gram–Schmidt in `N`.** For any HS family name `f`, the union over levels `E ⊇ E₀` of
  the (non-recursive) Gram–Schmidt outputs `gsOut (fset f E) (frel f E)` is named. In `N`: for
  each `x` in the level-`e` set, the closed span (in `N`) of the earlier elements is a closed
  subspace of the σ-complete `H`, so its orthogonal projection exists in `N` (H2); the residual
  `x - Px` and its normalisation are then defined in `N`; Replacement gives each level's output
  set and the family of them, and Union gives the union, all in `N` with an HS name (F3; the
  parameters are `f` and `Ḣ`). Each output agrees with Lean's `gsOut`: `N`'s projection `w` of
  `x` lies in `N`'s closed span `K^N` and `x - w ⊥ K^N`, hence `x - w` is orthogonal to the closure
  of `K^N` in the completion, which is Lean's closed `ℂ`-span of the earlier elements (`ℂ^N`-
  combinations are dense in `ℂ`-combinations); so `w` is the completion's projection too. Norms
  are absolute. Nothing is assumed about the outputs spanning or being a basis. -/
  gs_named : ∀ f, fHS f →
    𝔖.Named (⋃ E, ⋃ (_ : E₀ ⊆ E), gsOut (fset f E) (frel f E))

/-! ### Consistency: assembly data for `trivialSystem` -/

/-- A well-order on any subset, restricted from `WellOrderingRel`. -/
lemma isWellOrder_wellOrderingRel_subtype {α : Type*} (X : Set α) :
    IsWellOrder X fun x y ↦ WellOrderingRel (x : α) y :=
  (Subrel.relEmbedding WellOrderingRel (· ∈ X)).isWellOrder

/-- **Consistency of A2–A4.** For every injective generic, `trivialSystem` (where `inN = H` and
every set is named) carries assembly data: family names are all families of (set, relation)
pairs, and the listing well-orders `Q_E[S_E]` by `WellOrderingRel`. -/
noncomputable def trivialAssembly {X : Type*} (a : ℕ → ℕ → X) (ha : Function.Injective a)
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E₀ : Finset ℕ) : AssemblyData (trivialSystem a H E₀) where
  rows_injective := ha
  FN := TrivName (Finset ℕ → Set H × (H → H → Prop))
  fHS _ := True
  fset f E := (f.val E).1
  frel f E := (f.val E).2
  fset_subset _ _ := Set.subset_univ _
  exists_listing := by
    refine ⟨⟨fun E ↦ ((trivialSystem a H E₀).Q E '' (trivialSystem a H E₀).S E,
      WellOrderingRel)⟩, trivial, fun E _ ↦ ⟨rfl, ?_⟩⟩
    exact isWellOrder_wellOrderingRel_subtype _
  gs_named _ _ := ⟨⟨_⟩, trivial, rfl⟩

/-- **Consistency of A1.** In `trivialSystem`, `inN = H` is dense in `H`. -/
lemma trivialSystem_dense {X : Type*} (a : ℕ → ℕ → X) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (E₀ : Finset ℕ) :
    closure (trivialSystem a H E₀).inN = Set.univ := by
  simp [trivialSystem]

/-- An injective generic exists (row `n` is the indicator of `{n}`), so `trivialAssembly` is not
vacuous. -/
lemma injective_indicatorRows : Function.Injective fun n m : ℕ ↦ decide (m = n) := by
  intro n n' h
  simpa using congrFun h n

/-- The assembly assumptions have an instance (on `ℂ`, for any `E₀`). -/
theorem assemblyData_nonempty (E₀ : Finset ℕ) :
    Nonempty (AssemblyData.{0} (trivialSystem (fun n m : ℕ ↦ decide (m = n)) ℂ E₀)) :=
  ⟨trivialAssembly _ injective_indicatorRows ℂ E₀⟩

/-! ### Consistency together with `Dense a`: binary-expansion rows -/

/-- Every finite set of bit positions is the bit set of some natural number. -/
lemma exists_testBit_eq (T : Finset ℕ) : ∃ n : ℕ, ∀ m, n.testBit m = decide (m ∈ T) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert x T _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨n ||| 2 ^ x, fun m ↦ ?_⟩
    rw [Nat.testBit_lor, hn, Nat.testBit_two_pow]
    by_cases h : m = x
    · subst h; simp
    · simp [h, Ne.symm h]

/-- Binary-expansion rows: row `n` is the binary expansion of `n`. -/
def binRows : ℕ → ℕ → Bool := fun n m ↦ n.testBit m

/-- Distinct numbers have distinct binary expansions. -/
lemma injective_binRows : Function.Injective binRows := by
  intro n n' h
  exact Nat.eq_of_testBit_eq fun m ↦ congrFun h m

/-- **`binRows` is dense** (F4): row `nᵢ` has the bits `1` of the pattern `sᵢ`, plus one tag bit
`M + i` above every pattern column and every element of `F`; the tag makes the `nᵢ` distinct and
larger than `F`. -/
lemma dense_binRows : Dense binRows := by
  classical
  intro F k s hs
  let C : Finset ℕ := Finset.univ.biUnion (fun i : Fin k ↦ (hs i).toFinset) ∪ F
  set M := C.sup id + 1 with hM
  have hCM : ∀ c ∈ C, c < M := fun c hc ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hc)
  have hsM : ∀ i m, s i m ≠ none → m < M := fun i m h ↦
    hCM m (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simpa using h⟩))
  have hFM : ∀ f ∈ F, f < M := fun f hf ↦ hCM f (Finset.mem_union_right _ hf)
  choose N hN using fun i : Fin k ↦
    exists_testBit_eq ((hs i).toFinset.filter (fun m ↦ s i m = some true) ∪ {M + (i : ℕ)})
  have htop : ∀ i j : Fin k, (N i).testBit (M + j) = decide (i = j) := by
    intro i j
    rw [hN]
    by_cases hij : i = j
    · subst hij; simp
    · have : (i : ℕ) ≠ j := fun h ↦ hij (Fin.ext h)
      simp only [hij, decide_false, decide_eq_false_iff_not]
      simp only [Finset.mem_union, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        Finset.mem_singleton, not_or, not_and]
      refine ⟨fun h _ ↦ absurd (hsM i _ h) (by omega), by omega⟩
  refine ⟨N, fun i j h ↦ ?_, fun i ↦ ⟨fun hF ↦ ?_, fun m b hb ↦ ?_⟩⟩
  · have := htop j i
    rw [← h, htop i i] at this
    exact (by simpa using this : j = i).symm
  · have h1 : (N i).testBit (M + i) = true := by simp [htop]
    have h2 : 2 ^ (M + (i : ℕ)) ≤ N i := Nat.ge_two_pow_of_testBit h1
    have h3 : M + (i : ℕ) < 2 ^ (M + (i : ℕ)) := Nat.lt_two_pow_self
    have := hFM _ hF
    omega
  · have hm : m < M := hsM i m (by simp [hb])
    change (N i).testBit m = b
    rw [hN]
    cases b
    · simp [hb]; omega
    · simp [hb]

/-- **Consistency of the full hypothesis set** of `AssemblyData.exists_onb_named`: with the
binary-expansion rows, the generic is `Dense`, `trivialSystem` carries assembly data, and its
`inN` is dense (A1). -/
theorem assemblyData_dense_nonempty (E₀ : Finset ℕ) :
    Dense binRows ∧ Nonempty (AssemblyData.{0} (trivialSystem binRows ℂ E₀)) ∧
      closure (trivialSystem binRows ℂ E₀).inN = Set.univ :=
  ⟨dense_binRows, ⟨trivialAssembly _ injective_binRows ℂ E₀⟩, trivialSystem_dense _ ℂ E₀⟩

end OnbCohen
