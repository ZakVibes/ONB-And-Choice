import OnbCohen.Cohen.CC

/-!
# The dependent choice sentence `DC` and its shallow twins (Push H2b)

For any set language `L`:

`DC L` = "for every set `X`, every set `R` and every `x₀ ∈ X`: if every `x ∈ X` has some `y ∈ X`
with `(x, y) ∈ R`, then there is a function `f` with domain `ω` with `f(0) = x₀` and, for every
`n ∈ ω`, `f(n) ∈ X`, `f(n+1) ∈ X` and `(f(n), f(n+1)) ∈ R`".

This is dependent choice with a prescribed starting point. `R` is an arbitrary set: only its
pairs `(x, y)` with `x, y ∈ X` matter.

Written with the named builder from the helper formulas of `Cohen/CC.lean` (`isOmegaF`, `funOnF`,
`pairInF`, `isEmptyF`, `isSuccF`); nothing is duplicated here.

## Shallow twins (the audit targets)
* `realize_DC`: for every `L`-structure interpreting `∈` as `r`, `M ⊨ DC L ↔` the same statement
  in plain Lean about `r` (with `RIsOmega`, `RFunOn`, `RPairIn`, `RIsEmpty`, `RIsSucc`).
* `realize_DC_set`: for a **transitive** set `N` with `ω ∈ N`, the elements of `N` with real
  membership satisfy `DC Lset` iff `DCin N`.
* `DCin.exists_seq`: `DCin N` gives an honest Lean sequence `s : ℕ → ZFSet` with `s 0 = x₀`,
  `s n ∈ X` and `(s n, s (n+1)) ∈ R`.
-/

open FirstOrder FirstOrder.Language

universe u v w

namespace OnbCohen.Cohen

open OnbCohen.Forcing OnbCohen.Forcing.Named

/-! ### The sentence -/

section Sentence

variable (L : FirstOrder.Language.{u, v}) [IsSetLanguage L]

/-- **Dependent choice** `DC` (with a prescribed starting point):
`∀ X ∀ R ∀ x0 ∀ w ((w = ω ∧ x0 ∈ X ∧ ∀ x (x ∈ X → ∃ y (y ∈ X ∧ (x, y) ∈ R))) →
  ∃ f (f is a function with domain w ∧ ∀ e (e = ∅ → (e, x0) ∈ f) ∧
    ∀ n (n ∈ w → ∀ s (s = n ∪ {n} → ∀ a ∀ b (((n, a) ∈ f ∧ (s, b) ∈ f) →
      (a ∈ X ∧ b ∈ X ∧ (a, b) ∈ R))))))`.
Here `w = ω` is `isOmegaF` (the least inductive set), "function with domain `w`" is `funOnF`,
`(a, b) ∈ f` is `pairInF` (Kuratowski pairs), `e = ∅` is `isEmptyF "e"` and `s = n ∪ {n}` is
`isSuccF "s" "n"`: in `isSuccF s y` the **first** variable `s` is the successor of the second
variable `y`. So the last clause reads: `f(n) ∈ X`, `f(n+1) ∈ X` and `(f(n), f(n+1)) ∈ R`. -/
def DC : L.Sentence :=
  toSentence (∀ₛ "X", ∀ₛ "R", ∀ₛ "x0", ∀ₛ "w",
    (((isOmegaF "w" ⊓ ("x0" ∈ₛ "X")) ⊓
        (∀ₛ "x", (("x" ∈ₛ "X") ⟹ (∃ₛ "y", (("y" ∈ₛ "X") ⊓ pairInF "x" "y" "R"))))) ⟹
      (∃ₛ "f", ((funOnF "f" "w" ⊓ (∀ₛ "e", (isEmptyF "e" ⟹ pairInF "e" "x0" "f"))) ⊓
        (∀ₛ "n", (("n" ∈ₛ "w") ⟹ (∀ₛ "s", (isSuccF "s" "n" ⟹ (∀ₛ "a", ∀ₛ "b",
          ((pairInF "n" "a" "f" ⊓ pairInF "s" "b" "f") ⟹
            ((("a" ∈ₛ "X") ⊓ ("b" ∈ₛ "X")) ⊓ pairInF "a" "b" "R")))))))))))
    (by ext a; simp [isOmegaF, funOnF, inductiveF, pairInF, isPairF, isSingF, isDblF,
      isEmptyF, isSuccF]; tauto)

end Sentence

/-! ### Level 1: plain meaning for any structure interpreting `∈` as `r` -/

section Plain

variable {M : Type w} (r : M → M → Prop)

/-- `e` is empty in the sense of `r`. -/
def RIsEmpty (e : M) : Prop := ∀ t, ¬ r t e

/-- `s = y ∪ {y}` in the sense of `r`: `s` is the successor of `y`. -/
def RIsSucc (s y : M) : Prop := ∀ t, r t s ↔ r t y ∨ t = y

end Plain

section Twin

variable {L : FirstOrder.Language.{u, v}} [IsSetLanguage L]
  {M : Type w} [L.Structure M] {r : M → M → Prop} [SetStructure L M r]

/-- **Shallow twin of `DC`** for any structure interpreting `∈` as `r`: if `x₀ ∈ X` and every
`x ∈ X` has an `R`-successor in `X`, there is a function `f` with domain `ω` with `f(∅) = x₀`
and `f(n), f(n+1) ∈ X`, `(f(n), f(n+1)) ∈ R` for every `n ∈ ω`. -/
theorem realize_DC [Nonempty M] :
    M ⊨ DC L ↔ ∀ X R x₀ w : M, (RIsOmega r w ∧ r x₀ X ∧
        ∀ x, r x X → ∃ y, r y X ∧ RPairIn r x y R) →
      ∃ f, RFunOn r f w ∧ (∀ e, RIsEmpty r e → RPairIn r e x₀ f) ∧
        ∀ n, r n w → ∀ s, RIsSucc r s n → ∀ a b, RPairIn r n a f ∧ RPairIn r s b f →
          r a X ∧ r b X ∧ RPairIn r a b R := by
  rw [DC, realize_toSentence _ _ fun _ ↦ Classical.arbitrary M]
  simp [and_assoc, RIsEmpty, RIsSucc]

end Twin

/-! ### Level 2: transitive sets with real membership -/

/-- **Dependent choice for the relations in `N`**: for `X, R ∈ N` and `x₀ ∈ X` such that every
`x ∈ X` has some `y ∈ X` with `(x, y) ∈ R`, there is a function `f ∈ N` with domain `ω` with
`f(∅) = x₀` and, for every `n ∈ ω`, `f(n) ∈ X`, `f(n ∪ {n}) ∈ X` and `(f(n), f(n ∪ {n})) ∈ R`. -/
def DCin (N : ZFSet.{0}) : Prop :=
  ∀ X ∈ N, ∀ R ∈ N, ∀ x₀ ∈ X, (∀ x ∈ X, ∃ y ∈ X, ZFSet.pair x y ∈ R) →
    ∃ f ∈ N, IsFunOn ZFSet.omega f ∧ ZFSet.pair ∅ x₀ ∈ f ∧
      ∀ n ∈ ZFSet.omega, ∀ a b, ZFSet.pair n a ∈ f → ZFSet.pair (insert n n) b ∈ f →
        a ∈ X ∧ b ∈ X ∧ ZFSet.pair a b ∈ R

section SetModel

variable {N : ZFSet.{0}} (hN : N.IsTransitive)
include hN

theorem rIsEmpty_iff (e : {x // x ∈ N}) : RIsEmpty (memN N) e ↔ e.1 = ∅ := by
  rw [ZFSet.eq_empty]
  exact ⟨fun h z hz ↦ h ⟨z, mem_set_of_mem hN hz⟩ hz, fun h t ↦ h t.1⟩

theorem rIsSucc_iff (s n : {x // x ∈ N}) : RIsSucc (memN N) s n ↔ s.1 = insert n.1 n.1 := by
  constructor
  · intro h
    ext z
    rw [ZFSet.mem_insert_iff]
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · rcases (h ⟨z, mem_set_of_mem hN hz⟩).1 hz with h' | h'
      · exact Or.inr h'
      · exact Or.inl (congrArg Subtype.val h')
    · rcases hz with rfl | hz
      · exact (h n).2 (Or.inr rfl)
      · exact (h ⟨z, mem_set_of_mem hN hz⟩).2 (Or.inl hz)
  · intro h t
    change t.1 ∈ s.1 ↔ t.1 ∈ n.1 ∨ t = n
    rw [h, ZFSet.mem_insert_iff, Subtype.ext_iff]
    exact or_comm

/-- **Shallow twin of `DC` for a transitive set `N ∋ ω`** with real membership: `DC` holds in `N`
iff `DCin N`. -/
theorem realize_DC_set (hω : ZFSet.omega ∈ N) :
    (letI := setStr N; {x // x ∈ N} ⊨ DC Lset) ↔ DCin N := by
  let := setStr N
  have : SetStructure Lset {x // x ∈ N} (memN N) := Lset.setStructureOf _
  have : Nonempty {x // x ∈ N} := ⟨⟨_, hω⟩⟩
  rw [realize_DC]
  simp only [rIsOmega_iff hN hω, rFunOn_iff hN, rPairIn_iff hN, rIsEmpty_iff hN, rIsSucc_iff hN,
    memN]
  constructor
  · intro H X hX R hR x₀ hx₀ hstep
    obtain ⟨f, hf, h0, hs⟩ := H ⟨X, hX⟩ ⟨R, hR⟩ ⟨x₀, hN.mem_trans hx₀ hX⟩ ⟨_, hω⟩
      ⟨rfl, hx₀, fun x hx ↦ by
        obtain ⟨y, hy, hxy⟩ := hstep x.1 hx
        exact ⟨⟨y, hN.mem_trans hy hX⟩, hy, hxy⟩⟩
    refine ⟨f.1, f.2, hf, h0 ⟨∅, hN.mem_trans ZFSet.omega_zero hω⟩ rfl, fun n hn a b ha hb ↦ ?_⟩
    have h1 := pair_mem_N hN f.2 ha
    have h2 := pair_mem_N hN f.2 hb
    exact hs ⟨n, h1.1⟩ hn ⟨_, h2.1⟩ rfl ⟨a, h1.2⟩ ⟨b, h2.2⟩ ⟨ha, hb⟩
  · rintro H X R x₀ w ⟨hw, hx₀, hstep⟩
    obtain ⟨f, hfN, hf, h0, hs⟩ := H X.1 X.2 R.1 R.2 x₀.1 hx₀ fun x hx ↦ by
      obtain ⟨y, hy, hxy⟩ := hstep ⟨x, hN.mem_trans hx X.2⟩ hx
      exact ⟨y.1, hy, hxy⟩
    refine ⟨⟨f, hfN⟩, hw ▸ hf, fun e he ↦ ?_, fun n hn s hs' a b hab ↦ ?_⟩
    · rw [he]
      exact h0
    · exact hs n.1 (hw ▸ hn) a.1 b.1 hab.1 (hs' ▸ hab.2)

end SetModel

/-- `DCin N` unpacked into a Lean sequence: for `X, R ∈ N`, `x₀ ∈ X` and every `x ∈ X` having an
`R`-successor in `X`, there is `s : ℕ → ZFSet` with `s 0 = x₀`, `s n ∈ X` and
`(s n, s (n+1)) ∈ R` for all `n`. -/
theorem DCin.exists_seq {N : ZFSet.{0}} (h : DCin N) {X R x₀ : ZFSet.{0}} (hX : X ∈ N)
    (hR : R ∈ N) (hx₀ : x₀ ∈ X) (hstep : ∀ x ∈ X, ∃ y ∈ X, ZFSet.pair x y ∈ R) :
    ∃ s : ℕ → ZFSet.{0}, s 0 = x₀ ∧ ∀ n, s n ∈ X ∧ ZFSet.pair (s n) (s (n + 1)) ∈ R := by
  obtain ⟨f, -, hf, h0, hs⟩ := h X hX R hR x₀ hx₀ hstep
  have hex : ∀ n : ℕ, ∃ y, ZFSet.pair (natZ n) y ∈ f := fun n ↦ by
    obtain ⟨y, hy, -⟩ := hf.2 (natZ n) (mem_omega_iff.2 ⟨n, rfl⟩)
    exact ⟨y, hy⟩
  choose s hsf using hex
  have huniq : ∀ n y, ZFSet.pair (natZ n) y ∈ f → y = s n := fun n y hy ↦ by
    obtain ⟨z, -, hu⟩ := hf.2 (natZ n) (mem_omega_iff.2 ⟨n, rfl⟩)
    rw [hu y hy, hu _ (hsf n)]
  refine ⟨s, (huniq 0 x₀ h0).symm, fun n ↦ ?_⟩
  have := hs (natZ n) (mem_omega_iff.2 ⟨n, rfl⟩) (s n) (s (n + 1)) (hsf n) (hsf (n + 1))
  exact ⟨this.1, this.2.2⟩

end OnbCohen.Cohen
