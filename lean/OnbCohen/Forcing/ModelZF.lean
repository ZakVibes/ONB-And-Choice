import OnbCohen.Forcing.ModelSep

/-!
# `N` satisfies Collection and Replacement: `N ⊨ ZF`

Push 17b of the Stage 3 design (`stage3-design.md`, §11, audit O9 item 4). Setting as in
`ModelSep.lean`: `S` a countable elementary `Lset.sum (Lfrc D)`-substructure of V, any `G` with
`IsGenericM S G`, `N = modelNOf S G`. No ranks and no action symbol are needed.

## Collection

* **In V** (`exists_collName`): for parameters `ws` and a name `A`, choose for each
  `a ∈ dom A`, `q ∈ P` a witness `b(a, q)`, an HS name with `q ⊩ φ[ws, a, b]` if there is one
  (`collWit`), close under the whole group, `B₀ = {π · b(a, q)}` (`collSet`, a `ZFSet.range`
  over the small index `dom A × P × 𝒢`), and take `B = oneName B₀`. Every `π` maps `B₀` into
  itself, so `B` is HS with `H = ⊤`.
* **In `S`** (`exists_collName_hull`): the property of `B` is the `Lfrc`-formula `collF`
  (symbols `IsName`, `HS`, `frc φ`, parameters `ws`, `dom A`, `P`, `1`); Tarski–Vaught gives
  `B ∈ S`, and for `a, q ∈ S` a second Tarski–Vaught step (`collInF`) gives the witness
  `b ∈ S`. `D.Frc` is never fed collapsed arguments (O8): the V-level construction ranges over
  all names and conditions of V, and the truth step uses hull preimages only (O10 item 7).
* **In `N`** (`NOf_collection`): `x = (coll a)^G` with `(a, s) ∈ A`, a witness `y = (coll c)^G`,
  the truth lemma gives `p ∈ G` with `p ⊩ φ[ws, a, c]`, so `S` has `b` with `(b, 1) ∈ B` and
  `p ⊩ φ[ws, a, b]`; then `(coll b)^G ∈ (coll B)^G` (`1 ∈ G`) and `N ⊨ φ[w, x, (coll b)^G]`.

**Replacement** follows (`NOf_replacement`). With Push 16–17a: `NOf_ZF` (`N ⊨ ZF Lset`) and
`zf_summary`.
-/

open FirstOrder FirstOrder.Language

namespace OnbCohen.Forcing

namespace SymForcingData

open Named

variable {𝒢 : Type} [Group 𝒢] {D : SymForcingData 𝒢}

/-! ### The collecting name in V -/

section CollName

variable {k : ℕ} (φ : Lset.BoundedFormula Empty (k + 2)) (ws : Fin k → ZFSet.{0})

/-- `q ⊩ φ[ws, a, b]` for an HS name `b`. -/
def CollWit (D : SymForcingData 𝒢) (a q b : ZFSet.{0}) : Prop :=
  D.IsName b ∧ D.HS b ∧ D.Frc q φ default (Fin.snoc (Fin.snoc ws a) b)

open Classical in
/-- A chosen witness `b(a, q)` (or `∅̌` if there is none). -/
noncomputable def collWit (D : SymForcingData 𝒢) (a q : ZFSet.{0}) : ZFSet.{0} :=
  if h : ∃ b, CollWit φ ws D a q b then h.choose else D.chk ∅

theorem collWit_spec {a q : ZFSet.{0}} (h : ∃ b, CollWit φ ws D a q b) :
    CollWit φ ws D a q (collWit φ ws D a q) := by
  rw [collWit, dite_eq_left h]
  exact h.choose_spec

theorem isName_hs_collWit (a q : ZFSet.{0}) :
    D.IsName (collWit φ ws D a q) ∧ D.HS (collWit φ ws D a q) := by
  by_cases h : ∃ b, CollWit φ ws D a q b
  · exact ⟨(collWit_spec φ ws h).1, (collWit_spec φ ws h).2.1⟩
  · rw [collWit, dite_eq_right h]
    exact ⟨D.isName_check _, D.hs_check _⟩

/-- `B₀ = {π · b(a, q) : a ∈ dom A, q ∈ P, π ∈ 𝒢}`. -/
noncomputable def collSet (D : SymForcingData 𝒢) (A : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.range fun i : {a // a ∈ nameDom A} × {q // q ∈ D.P} × 𝒢 ↦
    D.actName i.2.2 (collWit φ ws D i.1.1 i.2.1.1)

theorem mem_collSet {A x : ZFSet.{0}} :
    x ∈ collSet φ ws D A ↔ ∃ a ∈ nameDom A, ∃ q ∈ D.P, ∃ π : 𝒢,
      x = D.actName π (collWit φ ws D a q) := by
  rw [collSet, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨a, ha⟩, ⟨q, hq⟩, π⟩, rfl⟩
    exact ⟨a, ha, q, hq, π, rfl⟩
  · rintro ⟨a, ha, q, hq, π, rfl⟩
    exact ⟨⟨⟨a, ha⟩, ⟨q, hq⟩, π⟩, rfl⟩

/-- **Collection in V, at the level of forcing.** -/
theorem exists_collName (A : ZFSet.{0}) :
    ∃ B, D.IsName B ∧ D.HS B ∧ ∀ a ∈ nameDom A, ∀ q ∈ D.P, (∃ b, CollWit φ ws D a q b) →
      ∃ b, ZFSet.pair b D.one ∈ B ∧ CollWit φ ws D a q b := by
  have hmem : ∀ x ∈ collSet φ ws D A, D.IsName x ∧ D.HS x := fun x hx ↦ by
    obtain ⟨a, -, q, -, π, rfl⟩ := (mem_collSet φ ws).1 hx
    exact ⟨D.isName_actName π (isName_hs_collWit φ ws a q).1,
      D.hs_actName π (isName_hs_collWit φ ws a q).2⟩
  refine ⟨D.oneName (collSet φ ws D A), isName_oneName fun x hx ↦ (hmem x hx).1,
    hs_oneName (fun x hx ↦ (hmem x hx).2) ⊤ D.top_mem fun π _ x hx ↦ ?_,
    fun a ha q hq h ↦ ⟨_, pair_mem_oneName ((mem_collSet φ ws).2 ⟨a, ha, q, hq, 1, rfl⟩), ?_⟩⟩
  · obtain ⟨a, ha, q, hq, ρ, rfl⟩ := (mem_collSet φ ws).1 hx
    exact (mem_collSet φ ws).2 ⟨a, ha, q, hq, π * ρ, (D.mul_actName π ρ _).symm⟩
  · rw [D.one_actName]
    exact collWit_spec φ ws h

end CollName

/-! ### The collecting formula -/

section Formulas

@[simp] theorem pn_ne_b (i : ℕ) : pn i ≠ "b" := pn_ne rfl
@[simp] theorem pn_ne_B (i : ℕ) : pn i ≠ "B" := pn_ne rfl
@[simp] theorem pn_ne_o (i : ℕ) : pn i ≠ "o" := pn_ne rfl

variable {k : ℕ} (φ : Lset.BoundedFormula Empty (k + 2))

variable (D) in
/-- `b` is an HS name with `q ⊩ φ[params, a, b]`. -/
def collWitF : (Lset.sum (Lfrc D)).Formula String :=
  isNameAt D "b" ⊓ (hsAt D "b" ⊓ frcAtF D φ "q" (Fin.snoc (Fin.snoc (pns k) "a") "b"))

theorem realize_collWitF (v : String → ZFSet.{0}) :
    (collWitF D φ).Realize v ↔ CollWit φ (fun i ↦ v (pn i)) D (v "a") (v "q") (v "b") := by
  simp only [collWitF, Formula.realize_inf, realize_isNameAt, realize_hsAt, realize_frcAtF,
    Fin.comp_snoc]
  rfl

variable (D) in
/-- `(b, o) ∈ B` and `b` is an HS name with `q ⊩ φ[params, a, b]`. -/
def collInF : (Lset.sum (Lfrc D)).Formula String :=
  Hull.pairInG "b" "o" "B" ⊓ collWitF D φ

theorem realize_collInF (v : String → ZFSet.{0}) :
    (collInF D φ).Realize v ↔ ZFSet.pair (v "b") (v "o") ∈ v "B" ∧
      CollWit φ (fun i ↦ v (pn i)) D (v "a") (v "q") (v "b") := by
  rw [collInF, Formula.realize_inf, realize_collWitF,
    Hull.realize_pairInG (L' := Lfrc D) ⟨by decide, by decide, by decide⟩
      ⟨by decide, by decide, by decide⟩ (by decide)]

variable (D) in
/-- `B` is an HS name, and for `a ∈ t`, `q ∈ A` with a witness, some witness `b` has
`(b, o) ∈ B`. -/
def collF : (Lset.sum (Lfrc D)).Formula String :=
  isNameAt D "B" ⊓ (hsAt D "B" ⊓ allF "a" (memF "a" "t" ⟹ allF "q" (memF "q" "A" ⟹
    (exF "b" (collWitF D φ) ⟹ exF "b" (collInF D φ)))))

theorem realize_collF (v : String → ZFSet.{0}) :
    (collF D φ).Realize v ↔ D.IsName (v "B") ∧ D.HS (v "B") ∧ ∀ a ∈ v "t", ∀ q ∈ v "A",
      (∃ b, CollWit φ (fun i ↦ v (pn i)) D a q b) →
      ∃ b, ZFSet.pair b (v "o") ∈ v "B" ∧ CollWit φ (fun i ↦ v (pn i)) D a q b := by
  simp only [collF, Formula.realize_inf, realize_isNameAt, realize_hsAt, realize_allF,
    Formula.realize_imp, realize_memF, realize_exF, realize_collWitF, realize_collInF,
    Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne,
    pn_ne_a, pn_ne_q, pn_ne_b]

end Formulas

/-! ### Reflecting the collecting name into `S` -/

section HullMem

variable (S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0})
  {k : ℕ} (φ : Lset.BoundedFormula Empty (k + 2))

/-- **The collecting name in `S`.** For parameters `ws` and a name `A` in `S` there is an HS
name `B ∈ S` such that for `a ∈ dom A` and `q ∈ P` in `S`, if some HS name `b` has
`q ⊩ φ[ws, a, b]`, then some such `b ∈ S` has `(b, 1) ∈ B`. -/
theorem exists_collName_hull (ws : Fin k → S) (A : S) :
    ∃ B : S, D.IsName B.1 ∧ D.HS B.1 ∧ ∀ a q : S, a.1 ∈ nameDom A.1 → q.1 ∈ D.P →
      (∃ b, CollWit φ (fun i ↦ (ws i).1) D a.1 q.1 b) →
      ∃ b : S, ZFSet.pair b.1 D.one ∈ B.1 ∧ CollWit φ (fun i ↦ (ws i).1) D a.1 q.1 b.1 := by
  let v₀ : String → S := Function.update (Function.update (pv S ws) "t"
    ⟨nameDom A.1, nameDom_mem_hull S A.2⟩) "o" ⟨D.one, one_mem_hull S⟩
  obtain ⟨B₀, hB₀1, hB₀2, hB₀⟩ := exists_collName (D := D) φ (fun i ↦ (ws i).1) A.1
  obtain ⟨B, hB⟩ := Hull.exists_mem_of_realize S (collF D φ) "B" v₀ ⟨B₀, by
    rw [realize_collF]
    simp only [v₀, Function.comp_apply, Function.update_self, ne_eq, String.reduceEq,
      not_false_eq_true, Function.update_of_ne, pn_ne_B, pn_ne_o, pn_ne_t, pv_pn, pv_A]
    exact ⟨hB₀1, hB₀2, hB₀⟩⟩
  rw [realize_collF] at hB
  simp only [v₀, Function.comp_apply, Function.update_self, ne_eq, String.reduceEq,
    not_false_eq_true, Function.update_of_ne, pn_ne_B, pn_ne_o, pn_ne_t, pv_pn, pv_A] at hB
  obtain ⟨hB1, hB2, hB⟩ := hB
  refine ⟨B, hB1, hB2, fun a q ha hq h ↦ ?_⟩
  let v₁ : String → S := Function.update (Function.update (Function.update v₀ "B" B) "a" a) "q" q
  obtain ⟨b, hb⟩ := Hull.exists_mem_of_realize S (collInF D φ) "b" v₁ (by
    obtain ⟨b, hb⟩ := hB a.1 ha q.1 hq h
    refine ⟨b, ?_⟩
    rw [realize_collInF]
    simpa [v₁, v₀, Function.update_of_ne] using hb)
  rw [realize_collInF] at hb
  refine ⟨b, ?_⟩
  simpa [v₁, v₀, Function.update_of_ne] using hb

end HullMem

/-! ### Collection and Replacement in `N` -/

section Values

variable {S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- The truth lemma with two extra names appended. -/
theorem truth_snoc₂ (hG : IsGenericM S G) {k : ℕ} (φ : Lset.BoundedFormula Empty (k + 2))
    (ws : Fin k → S) (hws : ∀ i, D.IsName (ws i).1 ∧ D.HS (ws i).1) (a b : S)
    (ha : D.IsName a.1 ∧ D.HS a.1) (hb : D.IsName b.1 ∧ D.HS b.1) (w : Fin k → NOf S G)
    (hw : ∀ i, (w i).1 = val (GzOf S G) (coll S (ws i)).1) (x z : NOf S G)
    (hx : x.1 = val (GzOf S G) (coll S a).1) (hz : z.1 = val (GzOf S G) (coll S b).1) :
    φ.Realize default (Fin.snoc (Fin.snoc w x) z) ↔
      ∃ p : S, coll S p ∈ G ∧
        D.Frc p.1 φ default (Fin.snoc (Fin.snoc (fun i ↦ (ws i).1) a.1) b.1) := by
  have h := truth_snoc hG φ (Fin.snoc ws a) (fun i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using ha
      · simpa using hws j) b hb (Fin.snoc w x) (fun i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using hx
      · simpa using hw j) z hz
  rwa [snoc_val] at h

/-- **`N ⊨ Collection`** (every instance). -/
theorem NOf_collection (hG : IsGenericM S G) (k : ℕ) (φ : Lset.BoundedFormula Empty (k + 2)) :
    NOf S G ⊨ collection Lset k φ := by
  rw [realize_collection]
  intro w A hA
  choose ws hws1 hws2 hwv using fun i ↦ mem_modelNOf.1 (w i).2
  have hws : ∀ i, D.IsName (ws i).1 ∧ D.HS (ws i).1 := fun i ↦ ⟨hws1 i, hws2 i⟩
  obtain ⟨τ, h1, h2, hτ⟩ := mem_modelNOf.1 A.2
  obtain ⟨B, hB1, hB2, hB⟩ := exists_collName_hull S φ ws τ
  refine ⟨⟨_, val_coll_mem_modelNOf hB1 hB2⟩, fun x hxA ↦ ?_⟩
  obtain ⟨y, hy⟩ := hA x hxA
  change x.1 ∈ A.1 at hxA
  rw [← hτ] at hxA
  obtain ⟨a, s, has, -, hxa⟩ := (mem_val_coll S h1 x.1).1 hxA
  have ha : D.IsName a.1 ∧ D.HS a.1 :=
    ⟨(((D.isName_iff' τ.1).1 h1).2 _ _ has).2, ((D.hs_iff τ.1).1 h2).2 _ _ has⟩
  obtain ⟨c, hc1, hc2, hcy⟩ := mem_modelNOf.1 y.2
  obtain ⟨p, hpG, hp⟩ := (truth_snoc₂ hG φ ws hws a c ha ⟨hc1, hc2⟩ w
    (fun i ↦ (hwv i).symm) x y hxa hcy.symm).1 hy
  obtain ⟨b, hbB, hb1, hb2, hbφ⟩ :=
    hB a p (mem_nameDom.2 ⟨s.1, has⟩) (Gp_P hG hpG) ⟨c.1, hc1, hc2, hp⟩
  refine ⟨⟨_, val_coll_mem_modelNOf hb1 hb2⟩,
    val_mem_val_coll S hB1 (s := ⟨D.one, one_mem_hull S⟩) hbB (Gp_one hG), ?_⟩
  exact (truth_snoc₂ hG φ ws hws a b ha ⟨hb1, hb2⟩ w (fun i ↦ (hwv i).symm) x _ hxa rfl).2
    ⟨p, hpG, hbφ⟩

/-- **`N ⊨ Replacement`** (every instance), from Collection. -/
theorem NOf_replacement (hG : IsGenericM S G) (k : ℕ)
    (φ : Lset.BoundedFormula Empty (k + 2)) : NOf S G ⊨ replacement Lset k φ := by
  rw [realize_replacement]
  intro w A h
  exact (realize_collection (M := NOf S G) k φ).1 (NOf_collection hG k φ) w A
    fun x hx ↦ (h x hx).imp fun _ hy ↦ hy.1

/-- **`N ⊨ ZF`** for any generic `G`, if `ω ∈ S`. -/
theorem NOf_ZF (hG : IsGenericM S G) (hω : ZFSet.omega ∈ S) : NOf S G ⊨ ZF Lset := by
  obtain ⟨-, hext, hfound, hinf, hpair, hunion, hpow, hsep⟩ := NOf_zf2 hG hω
  rw [Theory.model_iff]
  rintro σ (((hσ | ⟨⟨k, φ⟩, rfl⟩) | ⟨⟨k, φ⟩, rfl⟩) | ⟨⟨k, φ⟩, rfl⟩)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
    rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hext, hfound, hpair, hunion, hpow, hinf]
  · exact hsep k φ
  · exact NOf_replacement hG k φ
  · exact NOf_collection hG k φ

end Values

variable (D) in
/-- **Push 17b summary: the symmetric extension is a transitive model of ZF.** For a countable
seed `s` containing `ω`, with `S = D.hull s hs` and `G = genericG S`: `N` is transitive,
contains `ω` and the collapsed ground model `M`, and `N ⊨ ZF`. -/
theorem zf_summary (s : Set ZFSet.{0}) (hs : s.Countable) (hω : ZFSet.omega ∈ s) :
    (modelNOf (D.hull s hs) (genericG _)).IsTransitive ∧
      ZFSet.omega ∈ modelNOf (D.hull s hs) (genericG _) ∧
      Hull.collapseSet (D.hull s hs) ⊆ modelNOf (D.hull s hs) (genericG _) ∧
      NOf (D.hull s hs) (genericG _) ⊨ ZF Lset :=
  ⟨isTransitive_modelNOf, (generic_summary s hs hω).2.2.2.2.2.1,
    (generic_summary s hs hω).2.2.2.2.1,
    NOf_ZF (isGenericM_genericG _) (D.subset_hull s hs hω)⟩

end SymForcingData

end OnbCohen.Forcing
