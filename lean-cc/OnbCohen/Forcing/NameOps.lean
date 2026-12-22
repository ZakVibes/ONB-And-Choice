import OnbCohen.Forcing.Generic

/-!
# Name constructions for the axioms of `N`

Push 16 of the Stage 3 design (`stage3-design.md`, §11, audit O9). Two constructions of names in
V that are reused for Pairing and Union (and later Separation, Power set, Collection):

* `oneName A = A × {1} = {(a, 1) : a ∈ A}`: every element of `A` with the label `one`. It is a
  name if every `a ∈ A` is (`isName_oneName`), hereditarily symmetric if every `a ∈ A` is and some
  subgroup `H ∈ F` maps `A` into itself under the action on names (`hs_oneName`), and it lies in
  every elementary substructure `S` containing `A` (`oneName_mem_hull`).
* `dom2 τ = {π : ∃ ρ s t, (ρ, s) ∈ τ ∧ (π, t) ∈ ρ}`: the names of the second level of `τ`. It is
  in `S` with `τ` (`dom2_mem_hull`, Tarski–Vaught for the named formula `dom2F`), consists of HS
  names if `τ` is an HS name, and is mapped into itself by `sym τ` (`actName_mem_dom2`).

The closure facts use only Tarski–Vaught (`Hull.exists_mem_of_realize`) with the named formulas
`isPairF` (`z = (a, b)`) and `pairInG` (`(a, b) ∈ t`), for arbitrary variable names.
-/

open FirstOrder FirstOrder.Language

namespace OnbCohen.Forcing

open Named

/-! ### Named formulas for pairs, with arbitrary variable names -/

namespace Hull

variable {L' : FirstOrder.Language.{0, 0}} [L'.Structure ZFSet.{0}]

/-- `z = (a, b)` (Kuratowski pair); the variables `"_u"`, `"_w"` are bound. -/
def isPairF (z a b : String) : (Lset.sum L').Formula String :=
  allF "_u" ((memF "_u" z).iff
    (allF "_w" ((memF "_w" "_u").iff (eqF "_w" a)) ⊔
      allF "_w" ((memF "_w" "_u").iff (eqF "_w" a ⊔ eqF "_w" b))))

theorem realize_isPairF {z a b : String} (hz : z ≠ "_u") (ha : a ≠ "_u" ∧ a ≠ "_w")
    (hb : b ≠ "_u" ∧ b ≠ "_w") (v : String → ZFSet.{0}) :
    (isPairF (L' := L') z a b).Realize v ↔ v z = ZFSet.pair (v a) (v b) := by
  simp only [isPairF, realize_allF, Formula.realize_iff, Formula.realize_sup, realize_memF,
    realize_eqF, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
    Function.update_of_ne, Function.update_of_ne hz, Function.update_of_ne ha.1,
    Function.update_of_ne ha.2, Function.update_of_ne hb.1, Function.update_of_ne hb.2]
  have h1 : ∀ u A : ZFSet.{0}, (∀ w, w ∈ u ↔ w = A) ↔ u = {A} := fun u A ↦ by
    simp [ZFSet.ext_iff]
  have h2 : ∀ u A B : ZFSet.{0}, (∀ w, w ∈ u ↔ w = A ∨ w = B) ↔ u = {A, B} := fun u A B ↦ by
    simp [ZFSet.ext_iff]
  simp only [h1, h2]
  rw [ZFSet.pair, ZFSet.ext_iff]

/-- `(a, b) ∈ t`; the variables `"_z"`, `"_u"`, `"_w"` are bound. -/
def pairInG (a b t : String) : (Lset.sum L').Formula String :=
  exF "_z" (isPairF "_z" a b ⊓ memF "_z" t)

theorem realize_pairInG {a b t : String} (ha : a ≠ "_z" ∧ a ≠ "_u" ∧ a ≠ "_w")
    (hb : b ≠ "_z" ∧ b ≠ "_u" ∧ b ≠ "_w") (ht : t ≠ "_z") (v : String → ZFSet.{0}) :
    (pairInG (L' := L') a b t).Realize v ↔ ZFSet.pair (v a) (v b) ∈ v t := by
  simp only [pairInG, realize_exF, Formula.realize_inf,
    realize_isPairF (z := "_z") (by decide) ha.2 hb.2, realize_memF, Function.update_self,
    Function.update_of_ne ha.1, Function.update_of_ne hb.1, Function.update_of_ne ht]
  exact ⟨fun ⟨_, h, h'⟩ ↦ h ▸ h', fun h ↦ ⟨_, rfl, h⟩⟩

variable (S : (Lset.sum L').ElementarySubstructure ZFSet.{0})

/-- `S` is closed under the Cartesian product `ZFSet.prod`. -/
theorem prod_mem {x w : ZFSet.{0}} (hx : x ∈ S) (hw : w ∈ S) : ZFSet.prod x w ∈ S := by
  let φ : (Lset.sum L').Formula String :=
    allF "z" ((memF "z" "y").iff
      (exF "a" (memF "a" "x" ⊓ exF "b" (memF "b" "w" ⊓ isPairF "z" "a" "b"))))
  have key : ∀ c : ZFSet.{0}, φ.Realize (Function.update (Subtype.val ∘
      fun s : String ↦ if s = "x" then (⟨x, hx⟩ : S) else ⟨w, hw⟩) "y" c) ↔
      c = ZFSet.prod x w := fun c ↦ by
    simp only [φ, realize_allF, Formula.realize_iff, realize_exF, Formula.realize_inf,
      realize_memF, realize_isPairF (L' := L') (z := "z") (a := "a") (b := "b") (by decide)
        ⟨by decide, by decide⟩ ⟨by decide, by decide⟩,
      Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne,
      Function.comp_apply, ↓reduceIte]
    rw [ZFSet.ext_iff]
    simp only [ZFSet.mem_prod]
  obtain ⟨b, hb⟩ := exists_mem_of_realize S φ "y" _ ⟨_, (key _).2 rfl⟩
  exact (key _).1 hb ▸ b.2

end Hull

/-! ### The name `oneName A = {(a, 1) : a ∈ A}` -/

namespace SymForcingData

variable {𝒢 : Type} [Group 𝒢] (D : SymForcingData 𝒢)

/-- `oneName A = A × {1}`: every element of `A`, with the label `one`. -/
noncomputable def oneName (A : ZFSet.{0}) : ZFSet.{0} := ZFSet.prod A {D.one}

variable {D}

theorem mem_oneName {A z : ZFSet.{0}} : z ∈ D.oneName A ↔ ∃ a ∈ A, z = ZFSet.pair a D.one := by
  simp [oneName, ZFSet.mem_prod]

theorem pair_mem_oneName {A a : ZFSet.{0}} (ha : a ∈ A) : ZFSet.pair a D.one ∈ D.oneName A :=
  mem_oneName.2 ⟨a, ha, rfl⟩

/-- `oneName A` is a name if every element of `A` is. -/
theorem isName_oneName {A : ZFSet.{0}} (hA : ∀ a ∈ A, D.IsName a) : D.IsName (D.oneName A) := by
  rw [isName_iff]
  intro x hx
  obtain ⟨a, ha, rfl⟩ := mem_oneName.1 hx
  exact ⟨a, D.one, rfl, D.one_mem, hA a ha⟩

/-- A subgroup mapping `A` into itself fixes `oneName A`. -/
theorem le_sym_oneName {A : ZFSet.{0}} (H : Subgroup 𝒢)
    (hHA : ∀ π ∈ H, ∀ a ∈ A, D.actName π a ∈ A) : H ≤ D.sym (D.oneName A) := by
  intro π hπ
  rw [mem_sym]
  ext x
  rw [mem_actName]
  constructor
  · rintro (⟨τ, p, hτ, rfl⟩ | ⟨_, hx⟩)
    · obtain ⟨a, ha, he⟩ := mem_oneName.1 hτ
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 he
      rw [D.act_one_eq]
      exact pair_mem_oneName (hHA π hπ _ ha)
    · obtain ⟨a, -, rfl⟩ := mem_oneName.1 ‹x ∈ _›
      exact absurd (isPair_pair _ _) hx
  · intro hx
    obtain ⟨a, ha, rfl⟩ := mem_oneName.1 hx
    refine Or.inl ⟨D.actName π⁻¹ a, D.one, pair_mem_oneName (hHA _ (H.inv_mem hπ) a ha), ?_⟩
    rw [actName_inv_actName, D.act_one_eq]

/-- **`oneName A` is hereditarily symmetric** if every element of `A` is and a subgroup
`H ∈ F` maps `A` into itself. -/
theorem hs_oneName {A : ZFSet.{0}} (hA : ∀ a ∈ A, D.HS a) (H : Subgroup 𝒢) (hH : H ∈ D.F)
    (hHA : ∀ π ∈ H, ∀ a ∈ A, D.actName π a ∈ A) : D.HS (D.oneName A) := by
  rw [hs_iff]
  refine ⟨D.mem_of_le _ _ hH (le_sym_oneName H hHA), fun τ p h ↦ ?_⟩
  obtain ⟨a, ha, he⟩ := mem_oneName.1 h
  obtain ⟨rfl, -⟩ := ZFSet.pair_inj.1 he
  exact hA τ ha

/-- `oneName A ∈ S` for `A ∈ S`. -/
theorem oneName_mem_hull (S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0})
    {A : ZFSet.{0}} (hA : A ∈ S) : D.oneName A ∈ S :=
  Hull.prod_mem S hA (Hull.singleton_mem S (one_mem_hull S))

/-! ### The pair name `{(σ, 1), (τ, 1)}` -/

/-- `oneName {σ, τ}` is an HS name if `σ` and `τ` are. -/
theorem isName_oneName_pair {σ τ : ZFSet.{0}} (hσ : D.IsName σ) (hτ : D.IsName τ) :
    D.IsName (D.oneName {σ, τ}) :=
  isName_oneName fun a ha ↦ by
    rcases ZFSet.mem_pair.1 ha with rfl | rfl
    exacts [hσ, hτ]

theorem hs_oneName_pair {σ τ : ZFSet.{0}} (hσ : D.HS σ) (hτ : D.HS τ) :
    D.HS (D.oneName {σ, τ}) := by
  refine hs_oneName (fun a ha ↦ ?_) (D.sym σ ⊓ D.sym τ)
    (D.inf_mem _ _ ((hs_iff D σ).1 hσ).1 ((hs_iff D τ).1 hτ).1) fun π hπ a ha ↦ ?_
  · rcases ZFSet.mem_pair.1 ha with rfl | rfl
    exacts [hσ, hτ]
  · rcases ZFSet.mem_pair.1 ha with rfl | rfl
    · rw [(mem_sym D π a).1 (Subgroup.mem_inf.1 hπ).1]
      exact ZFSet.mem_pair.2 (Or.inl rfl)
    · rw [(mem_sym D π a).1 (Subgroup.mem_inf.1 hπ).2]
      exact ZFSet.mem_pair.2 (Or.inr rfl)

/-! ### The second-level domain `dom2 τ` -/

/-- The second level of the name `τ`: `{π : ∃ ρ s t, (ρ, s) ∈ τ ∧ (π, t) ∈ ρ}`. -/
noncomputable def dom2 (τ : ZFSet.{0}) : ZFSet.{0} :=
  (ZFSet.sUnion (ZFSet.sUnion (ZFSet.sUnion (ZFSet.sUnion (ZFSet.sUnion τ))))).sep
    fun π ↦ ∃ ρ s t, ZFSet.pair ρ s ∈ τ ∧ ZFSet.pair π t ∈ ρ

theorem mem_dom2 {τ π : ZFSet.{0}} :
    π ∈ dom2 τ ↔ ∃ ρ s t, ZFSet.pair ρ s ∈ τ ∧ ZFSet.pair π t ∈ ρ := by
  rw [dom2, ZFSet.mem_sep]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  obtain ⟨ρ, s, t, h1, h2⟩ := h
  have m : ∀ {x y X : ZFSet.{0}}, x ∈ y → y ∈ X → x ∈ ZFSet.sUnion X := fun hx hy ↦
    ZFSet.mem_sUnion.2 ⟨_, hy, hx⟩
  have hs : ∀ a b : ZFSet.{0}, ({a} : ZFSet.{0}) ∈ ZFSet.pair a b := fun a b ↦ by
    simp [ZFSet.pair]
  exact m (ZFSet.mem_singleton.2 rfl) (m (hs π t) (m h2 (m (ZFSet.mem_singleton.2 rfl)
    (m (hs ρ s) h1))))

/-- The elements of `dom2 τ` are names if `τ` is. -/
theorem isName_of_mem_dom2 {τ π : ZFSet.{0}} (hτ : D.IsName τ) (hπ : π ∈ dom2 τ) : D.IsName π := by
  obtain ⟨ρ, s, t, h1, h2⟩ := mem_dom2.1 hπ
  exact ((D.isName_iff' ρ).1 ((D.isName_iff' τ).1 hτ |>.2 ρ s h1).2).2 π t h2 |>.2

/-- The elements of `dom2 τ` are HS if `τ` is. -/
theorem hs_of_mem_dom2 {τ π : ZFSet.{0}} (hτ : D.HS τ) (hπ : π ∈ dom2 τ) : D.HS π := by
  obtain ⟨ρ, s, t, h1, h2⟩ := mem_dom2.1 hπ
  exact ((hs_iff D ρ).1 (((hs_iff D τ).1 hτ).2 ρ s h1)).2 π t h2

/-- `sym τ` maps `dom2 τ` into itself. -/
theorem actName_mem_dom2 {τ : ZFSet.{0}} {π : 𝒢} (hπ : π ∈ D.sym τ) {a : ZFSet.{0}}
    (ha : a ∈ dom2 τ) : D.actName π a ∈ dom2 τ := by
  obtain ⟨ρ, s, t, h1, h2⟩ := mem_dom2.1 ha
  refine mem_dom2.2 ⟨D.actName π ρ, D.act π s, D.act π t, ?_, ?_⟩
  · rw [← (mem_sym D π τ).1 hπ]
    exact (D.pair_mem_actName π τ _ _).2 ⟨ρ, s, h1, rfl, rfl⟩
  · exact (D.pair_mem_actName π ρ _ _).2 ⟨a, t, h2, rfl, rfl⟩

variable (D) in
/-- `∀ a, a ∈ y ↔ ∃ r s b, (r, s) ∈ t ∧ (a, b) ∈ r`, i.e. `y = dom2 t`. -/
def dom2F : (Lset.sum (Lfrc D)).Formula String :=
  allF "a" ((memF "a" "y").iff
    (exF "r" (exF "s" (exF "b" (Hull.pairInG "r" "s" "t" ⊓ Hull.pairInG "a" "b" "r")))))

/-- `dom2 τ ∈ S` for `τ ∈ S`. -/
theorem dom2_mem_hull (S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0})
    {τ : ZFSet.{0}} (hτ : τ ∈ S) : dom2 τ ∈ S := by
  have key : ∀ c : ZFSet.{0},
      (dom2F D).Realize (Function.update (Subtype.val ∘ fun _ : String ↦ (⟨τ, hτ⟩ : S)) "y" c) ↔
        c = dom2 τ := fun c ↦ by
    simp only [dom2F, realize_allF, Formula.realize_iff, realize_exF, Formula.realize_inf,
      realize_memF,
      Hull.realize_pairInG (L' := Lfrc D) (a := "r") (b := "s") (t := "t")
        ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (by decide),
      Hull.realize_pairInG (L' := Lfrc D) (a := "a") (b := "b") (t := "r")
        ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (by decide),
      Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne,
      Function.comp_apply]
    rw [ZFSet.ext_iff]
    simp only [mem_dom2]
  obtain ⟨b, hb⟩ := Hull.exists_mem_of_realize S (dom2F D) "y" _ ⟨_, (key _).2 rfl⟩
  exact (key _).1 hb ▸ b.2

end SymForcingData

end OnbCohen.Forcing
