import OnbCohen.Forcing.ZF
import OnbCohen.Forcing.ModelN

/-!
# The countable choice sentence `CC` and its shallow twins (Push 20b, part 1)

Design `stage3-design.md` §3, §9 item 8, §12 item 2. For any set language `L`:

`CC L` = "for every function `F` with domain `ω` whose values are all nonempty there is a
function `g` with domain `ω` and `g(n) ∈ F(n)` for every `n ∈ ω`".

Written with the named builder (as the axioms of `Forcing/ZF.lean`, audit O7), from small named
helper formulas (bound variables start with `c_`, the free variables of `CC` do not):
* `isEmptyF e`: `∀ t, t ∉ e`; `isSuccF s y`: `∀ t, t ∈ s ↔ t ∈ y ∨ t = y` (`s = y ∪ {y}`);
* `isPairF p a b`: `p = (a, b) = {{a}, {a, b}}` (Kuratowski), via `isSingF`, `isDblF`;
* `pairInF a b f`: `(a, b) ∈ f`;
* `inductiveF x`: `∅ ∈ x ∧ ∀ y ∈ x, y ∪ {y} ∈ x`;
  `isOmegaF x`: `x` is inductive and a subset of every inductive set (`x = ω`, the least
  inductive set);
* `funOnF f w`: every element of `f` is a pair `(n, b)` with `n ∈ w`, and each `n ∈ w` has
  exactly one `b` with `(n, b) ∈ f`.

## Shallow twins (the audit targets)
* `realize_CC`: for every `L`-structure interpreting `∈` as `r`, `M ⊨ CC L ↔` the same statement
  in plain Lean about `r` (with the plain predicates `RIsOmega`, `RFunOn`, `RPairIn`, …).
* `realize_CC_set`: for a **transitive** set `N` with `ω ∈ N`, the elements of `N` with real
  membership satisfy `CC Lset` iff `CCin N`: every `F ∈ N` that is a function on `ZFSet.omega`
  (Kuratowski pairs `ZFSet.pair`) with nonempty values has a choice function `g ∈ N`.
-/

open FirstOrder FirstOrder.Language

universe u v w

namespace OnbCohen.Cohen

open OnbCohen.Forcing OnbCohen.Forcing.Named

/-! ### The named helper formulas -/

section Helpers

variable {L : FirstOrder.Language.{u, v}} [IsSetLanguage L]

/-- `e` is empty: `∀ t, ¬ t ∈ e`. -/
def isEmptyF (e : String) : L.Formula String := ∀ₛ "c_t", ∼("c_t" ∈ₛ e)

/-- `s = y ∪ {y}`: `∀ t, t ∈ s ↔ (t ∈ y ∨ t = y)`. -/
def isSuccF (s y : String) : L.Formula String :=
  ∀ₛ "c_t", (("c_t" ∈ₛ s).iff (("c_t" ∈ₛ y) ⊔ ("c_t" =ₛ y)))

/-- `u = {y}`: `∀ t, t ∈ u ↔ t = y`. -/
def isSingF (u y : String) : L.Formula String := ∀ₛ "c_t", (("c_t" ∈ₛ u).iff ("c_t" =ₛ y))

/-- `u = {y, z}`: `∀ t, t ∈ u ↔ (t = y ∨ t = z)`. -/
def isDblF (u y z : String) : L.Formula String :=
  ∀ₛ "c_t", (("c_t" ∈ₛ u).iff (("c_t" =ₛ y) ⊔ ("c_t" =ₛ z)))

/-- `p = (a, b) = {{a}, {a, b}}` (Kuratowski), in a form that needs only transitivity of the
model: every element of `p` is `{a}` or `{a, b}`, and both occur:
`(∀ u, u ∈ p → (u = {a} ∨ u = {a, b})) ∧ (∃ u, u ∈ p ∧ u = {a}) ∧ (∃ u, u ∈ p ∧ u = {a, b})`. -/
def isPairF (p a b : String) : L.Formula String :=
  ((∀ₛ "c_u", (("c_u" ∈ₛ p) ⟹ (isSingF "c_u" a ⊔ isDblF "c_u" a b))) ⊓
    (∃ₛ "c_u", (("c_u" ∈ₛ p) ⊓ isSingF "c_u" a))) ⊓
    (∃ₛ "c_u", (("c_u" ∈ₛ p) ⊓ isDblF "c_u" a b))

/-- `(a, b) ∈ f`: `∃ p, p ∈ f ∧ p = (a, b)`. -/
def pairInF (a b f : String) : L.Formula String :=
  ∃ₛ "c_p", (("c_p" ∈ₛ f) ⊓ isPairF "c_p" a b)

/-- `x` is inductive: `(∃ e, e ∈ x ∧ e = ∅) ∧ ∀ y, y ∈ x → ∃ s, s ∈ x ∧ s = y ∪ {y}`. -/
def inductiveF (x : String) : L.Formula String :=
  (∃ₛ "c_e", (("c_e" ∈ₛ x) ⊓ isEmptyF "c_e")) ⊓
    (∀ₛ "c_y", (("c_y" ∈ₛ x) ⟹ (∃ₛ "c_s", (("c_s" ∈ₛ x) ⊓ isSuccF "c_s" "c_y"))))

/-- `x = ω`, the least inductive set: `x` is inductive and
`∀ z, z inductive → ∀ v, v ∈ x → v ∈ z`. -/
def isOmegaF (x : String) : L.Formula String :=
  inductiveF x ⊓ (∀ₛ "c_z", (inductiveF "c_z" ⟹ (∀ₛ "c_v", (("c_v" ∈ₛ x) ⟹ ("c_v" ∈ₛ "c_z")))))

/-- `f` is a function with domain `w`: every element of `f` is a pair `(n, b)` with `n ∈ w`, and
every `n ∈ w` has exactly one `b` with `(n, b) ∈ f`:
`(∀ q, q ∈ f → ∃ n, n ∈ w ∧ ∃ b, q = (n, b)) ∧
 ∀ n, n ∈ w → ∃ b, (n, b) ∈ f ∧ ∀ b', (n, b') ∈ f → b' = b`. -/
def funOnF (f w : String) : L.Formula String :=
  (∀ₛ "c_q", (("c_q" ∈ₛ f) ⟹
      (∃ₛ "c_n", (("c_n" ∈ₛ w) ⊓ (∃ₛ "c_b", isPairF "c_q" "c_n" "c_b"))))) ⊓
    (∀ₛ "c_n", (("c_n" ∈ₛ w) ⟹ (∃ₛ "c_b", (pairInF "c_n" "c_b" f ⊓
      (∀ₛ "c_b'", (pairInF "c_n" "c_b'" f ⟹ ("c_b'" =ₛ "c_b")))))))

/-! #### Free variables -/

omit [IsSetLanguage L] in
@[simp] lemma freeVarFinset_neg (φ : L.Formula String) : (∼φ).freeVarFinset = φ.freeVarFinset := by
  simp

end Helpers

/-! ### The sentence -/

section Sentence

variable (L : FirstOrder.Language.{u, v}) [IsSetLanguage L]

/-- **Countable choice** `CC`:
`∀ F ∀ w ((w = ω ∧ F is a function with domain w ∧ ∀ n ∈ w ∀ X ((n, X) ∈ F → ∃ y, y ∈ X)) →
  ∃ g (g is a function with domain w ∧ ∀ n ∈ w ∀ X ∀ y (((n, X) ∈ F ∧ (n, y) ∈ g) → y ∈ X)))`.
Here `w = ω` is `isOmegaF` (the least inductive set), "function with domain `w`" is `funOnF`
and `(a, b) ∈ f` is `pairInF` (Kuratowski pairs). -/
def CC : L.Sentence :=
  toSentence (∀ₛ "F", ∀ₛ "w",
    (((isOmegaF "w" ⊓ funOnF "F" "w") ⊓
        (∀ₛ "n", (("n" ∈ₛ "w") ⟹ (∀ₛ "X", (pairInF "n" "X" "F" ⟹ (∃ₛ "y", ("y" ∈ₛ "X"))))))) ⟹
      (∃ₛ "g", (funOnF "g" "w" ⊓ (∀ₛ "n", (("n" ∈ₛ "w") ⟹ (∀ₛ "X", ∀ₛ "y",
        ((pairInF "n" "X" "F" ⊓ pairInF "n" "y" "g") ⟹ ("y" ∈ₛ "X")))))))))
    (by ext a; simp [isOmegaF, funOnF, inductiveF, pairInF, isPairF, isSingF, isDblF,
      isEmptyF, isSuccF]; tauto)

end Sentence


/-! ### Level 1: plain meaning for any structure interpreting `∈` as `r` -/

section Plain

variable {M : Type w} (r : M → M → Prop)

/-- `u = {a}` in the sense of `r`. -/
def RIsSing (u a : M) : Prop := ∀ t, r t u ↔ t = a

/-- `u = {a, b}` in the sense of `r`. -/
def RIsDbl (u a b : M) : Prop := ∀ t, r t u ↔ t = a ∨ t = b

/-- `p = (a, b) = {{a}, {a, b}}` in the sense of `r`. -/
def RIsPair (p a b : M) : Prop :=
  ((∀ u, r u p → RIsSing r u a ∨ RIsDbl r u a b) ∧ ∃ u, r u p ∧ RIsSing r u a) ∧
    ∃ u, r u p ∧ RIsDbl r u a b

/-- `(a, b) ∈ f` in the sense of `r`. -/
def RPairIn (a b f : M) : Prop := ∃ p, r p f ∧ RIsPair r p a b

/-- `x` is inductive in the sense of `r`: it has an empty element and with every `y` it has an
element `s` with exactly the elements of `y` and `y` itself. -/
def RInductive (x : M) : Prop :=
  (∃ e, r e x ∧ ∀ t, ¬ r t e) ∧ ∀ y, r y x → ∃ s, r s x ∧ ∀ t, r t s ↔ r t y ∨ t = y

/-- `x` is the least inductive set in the sense of `r`. -/
def RIsOmega (x : M) : Prop := RInductive r x ∧ ∀ z, RInductive r z → ∀ t, r t x → r t z

/-- `f` is a function with domain `w` in the sense of `r`. -/
def RFunOn (f w : M) : Prop :=
  (∀ q, r q f → ∃ n, r n w ∧ ∃ b, RIsPair r q n b) ∧
    ∀ n, r n w → ∃ b, RPairIn r n b f ∧ ∀ b', RPairIn r n b' f → b' = b

end Plain

section Twin

variable {L : FirstOrder.Language.{u, v}} [IsSetLanguage L]
  {M : Type w} [L.Structure M] {r : M → M → Prop} [SetStructure L M r]

@[simp] lemma realize_isEmptyF {e : String} (he : e ≠ "c_t") (v : String → M) :
    (isEmptyF e : L.Formula String).Realize v ↔ ∀ t, ¬ r t (v e) := by
  simp [isEmptyF, Function.update_of_ne he]

@[simp] lemma realize_isSuccF {s y : String} (hs : s ≠ "c_t") (hy : y ≠ "c_t") (v : String → M) :
    (isSuccF s y : L.Formula String).Realize v ↔ ∀ t, r t (v s) ↔ r t (v y) ∨ t = v y := by
  simp [isSuccF, Function.update_of_ne hs, Function.update_of_ne hy]

@[simp] lemma realize_isPairF {p a b : String} (hp : p ≠ "c_u") (ha : a ≠ "c_u" ∧ a ≠ "c_t")
    (hb : b ≠ "c_u" ∧ b ≠ "c_t") (v : String → M) :
    (isPairF p a b : L.Formula String).Realize v ↔ RIsPair r (v p) (v a) (v b) := by
  simp [isPairF, isSingF, isDblF, RIsPair, RIsSing, RIsDbl, Function.update_of_ne hp,
    Function.update_of_ne ha.1, Function.update_of_ne ha.2, Function.update_of_ne hb.1,
    Function.update_of_ne hb.2]

@[simp] lemma realize_pairInF {a b f : String} (ha : a ≠ "c_p" ∧ a ≠ "c_u" ∧ a ≠ "c_t")
    (hb : b ≠ "c_p" ∧ b ≠ "c_u" ∧ b ≠ "c_t") (hf : f ≠ "c_p") (v : String → M) :
    (pairInF a b f : L.Formula String).Realize v ↔ RPairIn r (v a) (v b) (v f) := by
  simp [pairInF, RPairIn, realize_isPairF (r := r) (p := "c_p") (by decide) ha.2 hb.2,
    Function.update_of_ne ha.1, Function.update_of_ne hb.1, Function.update_of_ne hf]

@[simp] lemma realize_inductiveF {x : String}
    (hx : x ≠ "c_e" ∧ x ≠ "c_y" ∧ x ≠ "c_s" ∧ x ≠ "c_t") (v : String → M) :
    (inductiveF x : L.Formula String).Realize v ↔ RInductive r (v x) := by
  simp [inductiveF, RInductive, Function.update_of_ne hx.1, Function.update_of_ne hx.2.1,
    Function.update_of_ne hx.2.2.1]

@[simp] lemma realize_isOmegaF {x : String}
    (hx : x ≠ "c_e" ∧ x ≠ "c_y" ∧ x ≠ "c_s" ∧ x ≠ "c_t" ∧ x ≠ "c_z" ∧ x ≠ "c_v") (v : String → M) :
    (isOmegaF x : L.Formula String).Realize v ↔ RIsOmega r (v x) := by
  simp [isOmegaF, RIsOmega, realize_inductiveF (r := r) ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩,
    Function.update_of_ne hx.2.2.2.2.1, Function.update_of_ne hx.2.2.2.2.2]

@[simp] lemma realize_funOnF {f w : String}
    (hf : f ≠ "c_q" ∧ f ≠ "c_n" ∧ f ≠ "c_b" ∧ f ≠ "c_b'" ∧ f ≠ "c_p")
    (hw : w ≠ "c_q" ∧ w ≠ "c_n" ∧ w ≠ "c_b" ∧ w ≠ "c_b'") (v : String → M) :
    (funOnF f w : L.Formula String).Realize v ↔ RFunOn r (v f) (v w) := by
  have d : ∀ s : String, s = "c_n" ∨ s = "c_b" ∨ s = "c_b'" →
      s ≠ "c_p" ∧ s ≠ "c_u" ∧ s ≠ "c_t" := by
    rintro s (rfl | rfl | rfl) <;> decide
  simp [funOnF, RFunOn, realize_pairInF (r := r) (d _ (Or.inl rfl)) (d _ (Or.inr (Or.inl rfl)))
      hf.2.2.2.2, realize_pairInF (r := r) (d _ (Or.inl rfl)) (d _ (Or.inr (Or.inr rfl)))
      hf.2.2.2.2, Function.update_of_ne hf.1, Function.update_of_ne hf.2.1,
    Function.update_of_ne hf.2.2.1, Function.update_of_ne hf.2.2.2.1, Function.update_of_ne hw.1,
    Function.update_of_ne hw.2.1]

/-- **Shallow twin of `CC`** for any structure interpreting `∈` as `r`: every function `F` with
domain `ω` and nonempty values has a choice function `g` with domain `ω`. -/
theorem realize_CC [Nonempty M] :
    M ⊨ CC L ↔ ∀ F w : M, (RIsOmega r w ∧ RFunOn r F w ∧
        ∀ n, r n w → ∀ X, RPairIn r n X F → ∃ y, r y X) →
      ∃ g, RFunOn r g w ∧ ∀ n, r n w → ∀ X y, RPairIn r n X F ∧ RPairIn r n y g → r y X := by
  rw [CC, realize_toSentence _ _ fun _ ↦ Classical.arbitrary M]
  simp [and_assoc]

end Twin

/-! ### Level 2: transitive sets with real membership -/

/-- The `Lset`-structure on the elements of a set `N`, with real membership. -/
@[instance_reducible]
def setStr (N : ZFSet.{0}) : Lset.Structure {x // x ∈ N} := Lset.structureOf fun a b ↦ a.1 ∈ b.1

/-- `f` is (the graph of) a function with domain `A`: every element of `f` is a Kuratowski pair
`(n, y)` with `n ∈ A`, and every `n ∈ A` has exactly one `y` with `(n, y) ∈ f`. -/
def IsFunOn (A f : ZFSet.{0}) : Prop :=
  (∀ z ∈ f, ∃ n ∈ A, ∃ y, z = ZFSet.pair n y) ∧
    ∀ n ∈ A, ∃ y, ZFSet.pair n y ∈ f ∧ ∀ y', ZFSet.pair n y' ∈ f → y' = y

/-- **Countable choice for the families in `N`**: every `F ∈ N` that is a function with domain
`ω` and nonempty values has a choice function `g ∈ N` with domain `ω`. -/
def CCin (N : ZFSet.{0}) : Prop :=
  ∀ F ∈ N, IsFunOn ZFSet.omega F → (∀ n ∈ ZFSet.omega, ∀ X, ZFSet.pair n X ∈ F → ∃ y, y ∈ X) →
    ∃ g ∈ N, IsFunOn ZFSet.omega g ∧
      ∀ n ∈ ZFSet.omega, ∀ X y, ZFSet.pair n X ∈ F → ZFSet.pair n y ∈ g → y ∈ X

/-- A set that contains `∅` and is closed under `y ↦ y ∪ {y}` contains `ω`. -/
theorem omega_subset_of_inductive {z : ZFSet.{0}} (h0 : ∅ ∈ z)
    (hs : ∀ y ∈ z, insert y y ∈ z) : ZFSet.omega ⊆ z := by
  intro x hx
  obtain ⟨n, rfl⟩ := mem_omega_iff.1 hx
  induction n with
  | zero => exact h0
  | succ n ih => exact hs _ (ih (mem_omega_iff.2 ⟨n, rfl⟩))

/-- Real membership on the elements of `N`. -/
abbrev memN (N : ZFSet.{0}) : {x // x ∈ N} → {x // x ∈ N} → Prop := fun a b ↦ a.1 ∈ b.1

section SetModel

variable {N : ZFSet.{0}} (hN : N.IsTransitive)
include hN


theorem mem_set_of_mem {a : {x // x ∈ N}} {z : ZFSet.{0}} (h : z ∈ a.1) : z ∈ N :=
  hN.mem_trans h a.2

theorem pair_mem_N {f a b : ZFSet.{0}} (hf : f ∈ N) (h : ZFSet.pair a b ∈ f) :
    a ∈ N ∧ b ∈ N := by
  have h2 : ({a, b} : ZFSet.{0}) ∈ N :=
    hN.mem_trans (show ({a, b} : ZFSet.{0}) ∈ ZFSet.pair a b by simp [ZFSet.pair])
      (hN.mem_trans h hf)
  exact ⟨hN.mem_trans (by simp) h2, hN.mem_trans (by simp) h2⟩

theorem rIsSing_iff (u a : {x // x ∈ N}) : RIsSing (memN N) u a ↔ u.1 = {a.1} := by
  constructor
  · intro h
    ext z
    rw [ZFSet.mem_singleton]
    exact ⟨fun hz ↦ congrArg Subtype.val ((h ⟨z, mem_set_of_mem hN hz⟩).1 hz),
      fun hz ↦ hz ▸ (h a).2 rfl⟩
  · intro h t
    change t.1 ∈ u.1 ↔ _
    rw [h, ZFSet.mem_singleton, Subtype.ext_iff]

theorem rIsDbl_iff (u a b : {x // x ∈ N}) : RIsDbl (memN N) u a b ↔ u.1 = {a.1, b.1} := by
  constructor
  · intro h
    ext z
    rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton]
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · rcases (h ⟨z, mem_set_of_mem hN hz⟩).1 hz with h' | h'
      · exact Or.inl (congrArg Subtype.val h')
      · exact Or.inr (congrArg Subtype.val h')
    · rcases hz with rfl | rfl
      exacts [(h a).2 (Or.inl rfl), (h b).2 (Or.inr rfl)]
  · intro h t
    change t.1 ∈ u.1 ↔ _
    rw [h, ZFSet.mem_insert_iff, ZFSet.mem_singleton, Subtype.ext_iff, Subtype.ext_iff]

theorem rIsPair_iff (p a b : {x // x ∈ N}) : RIsPair (memN N) p a b ↔ p.1 = ZFSet.pair a.1 b.1 := by
  simp only [RIsPair, rIsSing_iff hN, rIsDbl_iff hN]
  have hp : ∀ t, t ∈ ZFSet.pair a.1 b.1 ↔ t = {a.1} ∨ t = {a.1, b.1} :=
    fun t ↦ by simp [ZFSet.pair]
  constructor
  · rintro ⟨⟨hall, u, hu, hu'⟩, u', hu2, hu2'⟩
    ext t
    rw [hp]
    refine ⟨fun h ↦ hall ⟨t, mem_set_of_mem hN h⟩ h, ?_⟩
    rintro (rfl | rfl)
    exacts [hu' ▸ hu, hu2' ▸ hu2]
  · intro h
    have h1 : ({a.1} : ZFSet.{0}) ∈ p.1 := h ▸ (hp _).2 (Or.inl rfl)
    have h2 : ({a.1, b.1} : ZFSet.{0}) ∈ p.1 := h ▸ (hp _).2 (Or.inr rfl)
    exact ⟨⟨fun u hu ↦ (hp _).1 (h ▸ hu), ⟨_, mem_set_of_mem hN h1⟩, h1, rfl⟩,
      ⟨_, mem_set_of_mem hN h2⟩, h2, rfl⟩

theorem rPairIn_iff (a b f : {x // x ∈ N}) : RPairIn (memN N) a b f ↔ ZFSet.pair a.1 b.1 ∈ f.1 := by
  simp only [RPairIn, rIsPair_iff hN]
  constructor
  · rintro ⟨p, hp, he⟩
    exact he ▸ hp
  · intro h
    exact ⟨⟨_, mem_set_of_mem hN h⟩, h, rfl⟩

theorem rInductive_iff (x : {x // x ∈ N}) :
    RInductive (memN N) x ↔ ∅ ∈ x.1 ∧ ∀ y ∈ x.1, insert y y ∈ x.1 := by
  have he : ∀ e : {x // x ∈ N}, (∀ t : {x // x ∈ N}, ¬ t.1 ∈ e.1) ↔ e.1 = ∅ := fun e ↦ by
    rw [ZFSet.eq_empty]
    exact ⟨fun h z hz ↦ h ⟨z, mem_set_of_mem hN hz⟩ hz, fun h t ↦ h t.1⟩
  have hs : ∀ s y : {x // x ∈ N},
      (∀ t : {x // x ∈ N}, t.1 ∈ s.1 ↔ t.1 ∈ y.1 ∨ t = y) ↔ s.1 = insert y.1 y.1 :=
    fun s y ↦ by
      constructor
      · intro h
        ext z
        rw [ZFSet.mem_insert_iff]
        refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
        · rcases (h ⟨z, mem_set_of_mem hN hz⟩).1 hz with h' | h'
          · exact Or.inr h'
          · exact Or.inl (congrArg Subtype.val h')
        · rcases hz with rfl | hz
          · exact (h y).2 (Or.inr rfl)
          · exact (h ⟨z, mem_set_of_mem hN hz⟩).2 (Or.inl hz)
      · intro h t
        rw [h, ZFSet.mem_insert_iff, Subtype.ext_iff]
        exact or_comm
  simp only [RInductive, he, hs]
  constructor
  · rintro ⟨⟨e, he1, he2⟩, hsucc⟩
    refine ⟨he2 ▸ he1, fun y hy ↦ ?_⟩
    obtain ⟨s, hs1, hs2⟩ := hsucc ⟨y, mem_set_of_mem hN hy⟩ hy
    exact hs2 ▸ hs1
  · rintro ⟨h0, hsucc⟩
    refine ⟨⟨⟨∅, mem_set_of_mem hN h0⟩, h0, rfl⟩, fun y hy ↦ ?_⟩
    have := hsucc y.1 hy
    exact ⟨⟨_, mem_set_of_mem hN this⟩, this, rfl⟩

theorem rIsOmega_iff (hω : ZFSet.omega ∈ N) (x : {x // x ∈ N}) :
    RIsOmega (memN N) x ↔ x.1 = ZFSet.omega := by
  simp only [RIsOmega, rInductive_iff hN]
  have hωi : ∅ ∈ ZFSet.omega ∧ ∀ y ∈ ZFSet.omega, insert y y ∈ ZFSet.omega :=
    ⟨ZFSet.omega_zero, fun _ h ↦ ZFSet.omega_succ h⟩
  constructor
  · rintro ⟨⟨h0, hs⟩, hmin⟩
    refine ZFSet.ext fun t ↦ ⟨fun ht ↦ ?_, fun ht ↦ omega_subset_of_inductive h0 hs ht⟩
    exact hmin ⟨_, hω⟩ hωi ⟨t, mem_set_of_mem hN ht⟩ ht
  · intro h
    rw [h]
    exact ⟨hωi, fun z hz t ht ↦ omega_subset_of_inductive hz.1 hz.2 (by
      rw [← h]; exact ht)⟩

theorem rFunOn_iff (f w : {x // x ∈ N}) : RFunOn (memN N) f w ↔ IsFunOn w.1 f.1 := by
  simp only [RFunOn, IsFunOn, rIsPair_iff hN, rPairIn_iff hN]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun z hz ↦ ?_, fun n hn ↦ ?_⟩
    · obtain ⟨n, hn, b, he⟩ := h1 ⟨z, mem_set_of_mem hN hz⟩ hz
      exact ⟨n.1, hn, b.1, he⟩
    · obtain ⟨b, hb, hu⟩ := h2 ⟨n, mem_set_of_mem hN hn⟩ hn
      refine ⟨b.1, hb, fun y' hy' ↦ ?_⟩
      have hy'N : y' ∈ N := by
        have hpN := mem_set_of_mem hN hy'
        have h4 : ({n, y'} : ZFSet.{0}) ∈ ZFSet.pair n y' := by simp [ZFSet.pair]
        exact hN.mem_trans (show y' ∈ ({n, y'} : ZFSet.{0}) by simp) (hN.mem_trans h4 hpN)
      exact congrArg Subtype.val (hu ⟨y', hy'N⟩ hy')
  · rintro ⟨h1, h2⟩
    refine ⟨fun q hq ↦ ?_, fun n hn ↦ ?_⟩
    · obtain ⟨n, hn, b, he⟩ := h1 q.1 hq
      have hbN : b ∈ N := by
        have h4 : ({n, b} : ZFSet.{0}) ∈ ZFSet.pair n b := by simp [ZFSet.pair]
        exact hN.mem_trans (show b ∈ ({n, b} : ZFSet.{0}) by simp)
          (hN.mem_trans h4 (he ▸ q.2))
      exact ⟨⟨n, mem_set_of_mem hN hn⟩, hn, ⟨b, hbN⟩, he⟩
    · obtain ⟨b, hb, hu⟩ := h2 n.1 hn
      have hbN : b ∈ N := by
        have h4 : ({n.1, b} : ZFSet.{0}) ∈ ZFSet.pair n.1 b := by simp [ZFSet.pair]
        exact hN.mem_trans (show b ∈ ({n.1, b} : ZFSet.{0}) by simp)
          (hN.mem_trans h4 (mem_set_of_mem hN hb))
      exact ⟨⟨b, hbN⟩, hb, fun b' hb' ↦ Subtype.ext (hu b'.1 hb')⟩

/-- **Shallow twin of `CC` for a transitive set `N ∋ ω`** with real membership: `CC` holds in `N`
iff every `F ∈ N` that is a function with domain `ω` and nonempty values has a choice function
`g ∈ N` (`CCin N`). -/
theorem realize_CC_set (hω : ZFSet.omega ∈ N) :
    (letI := setStr N; {x // x ∈ N} ⊨ CC Lset) ↔ CCin N := by
  let := setStr N
  have : SetStructure Lset {x // x ∈ N} (memN N) := Lset.setStructureOf _
  have : Nonempty {x // x ∈ N} := ⟨⟨_, hω⟩⟩
  rw [realize_CC]
  simp only [rIsOmega_iff hN hω, rFunOn_iff hN, rPairIn_iff hN, memN]
  constructor
  · intro H F hF hFf hne
    obtain ⟨g, hg, hsel⟩ := H ⟨F, hF⟩ ⟨_, hω⟩ ⟨rfl, hFf, fun n hn X hX ↦ by
      obtain ⟨y, hy⟩ := hne n.1 hn X.1 hX
      exact ⟨⟨y, hN.mem_trans hy X.2⟩, hy⟩⟩
    refine ⟨g.1, g.2, hg, fun n hn X y hX hy ↦ ?_⟩
    have h1 := pair_mem_N hN hF hX
    have h2 := pair_mem_N hN g.2 hy
    exact hsel ⟨n, h1.1⟩ hn ⟨X, h1.2⟩ ⟨y, h2.2⟩ ⟨hX, hy⟩
  · rintro H F w ⟨hw, hFf, hne⟩
    rw [hw] at hFf
    obtain ⟨g, hgN, hg, hsel⟩ := H F.1 F.2 hFf fun n hn X hX ↦ by
      have h1 := pair_mem_N hN F.2 hX
      obtain ⟨y, hy⟩ := hne ⟨n, h1.1⟩ (hw ▸ hn) ⟨X, h1.2⟩ hX
      exact ⟨y.1, hy⟩
    refine ⟨⟨g, hgN⟩, hw ▸ hg, fun n hn X y hXy ↦ hsel n.1 (hw ▸ hn) X.1 y.1 hXy.1 hXy.2⟩

end SetModel

end OnbCohen.Cohen
