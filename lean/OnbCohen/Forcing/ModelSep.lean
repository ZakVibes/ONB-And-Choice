import OnbCohen.Forcing.ModelZF1

/-!
# `N` satisfies Separation and Power set

Push 17a of the Stage 3 design (`stage3-design.md`, §11, audit O9). Setting as in
`ModelZF1.lean`: symmetric forcing data `D`, a countable elementary `Lset.sum (Lfrc D)`-substructure
`S` of V = `ZFSet.{0}`, any `G` with `IsGenericM S G`, and `N = modelNOf S G` (the type
`NOf S G`, real membership).

## Separation

For HS names `ws` (parameters) and `τ` (the set) in `S` and `φ : Lset.BoundedFormula Empty (k+1)`
the name
`sepName φ ws τ = {(a, q) ∈ dom τ × P : q ⊩ a ∈ τ ∧ q ⊩ φ[ws, a]}`
* is a name, and an HS name: `sym τ ⊓ ⨅ sym wᵢ ∈ F` maps it to itself by F1
  (`frc_actName_iff`, `frcMem_actName_iff`) (`hs_sepName`);
* lies in `S`: it is a subset of `dom τ × P ∈ S` defined by an `Lfrc D`-formula with the
  forcing symbols `frc memAt` and `frc φ` (`sepName_mem_hull`, via `sep_mem_hull`);
* has value `{z ∈ (coll τ)^G : N ⊨ φ[ws^G, z]}` (truth lemma, `val_mem_of_frcMem`,
  `frcMem_of_pair_mem`, directedness of `G` and `frc_mono`) (`val_sepName`).

## Power set

The bound `B = oneName (fam τ)` with `fam τ = {γ ⊆ dom τ × P : IsName γ ∧ HS γ}`: a name, HS
(`sym τ` maps `fam τ` into itself), in `S` (`powerset` and `sep_mem_hull` with the `IsName`,
`HS` symbols). Coverage: for `y = (coll γ)^G ⊆ x = (coll τ)^G` the separation name for
`z ∈ γ` (`k = 1`) lies in `fam τ ∩ S` and has value `y`.

## Main results

`NOf_separation`, `NOf_powerSet`, collected in `NOf_zf2` (with Push 16's `NOf_zf1`) and
`zf2_summary`.
-/

open FirstOrder FirstOrder.Language

namespace OnbCohen.Forcing

namespace SymForcingData

open Named

variable {𝒢 : Type} [Group 𝒢] {D : SymForcingData 𝒢}

/-! ### The domain of a name -/

/-- The domain `{a : ∃ s, (a, s) ∈ τ}` of a name `τ`. -/
noncomputable def nameDom (τ : ZFSet.{0}) : ZFSet.{0} :=
  (ZFSet.sUnion (ZFSet.sUnion τ)).sep fun a ↦ ∃ s, ZFSet.pair a s ∈ τ

theorem mem_nameDom {τ a : ZFSet.{0}} : a ∈ nameDom τ ↔ ∃ s, ZFSet.pair a s ∈ τ := by
  rw [nameDom, ZFSet.mem_sep]
  exact ⟨fun h ↦ h.2, fun ⟨s, h⟩ ↦ ⟨fst_mem_of_pair_mem h, s, h⟩⟩

theorem isName_of_mem_nameDom {τ a : ZFSet.{0}} (hτ : D.IsName τ) (ha : a ∈ nameDom τ) :
    D.IsName a := by
  obtain ⟨s, h⟩ := mem_nameDom.1 ha
  exact (((D.isName_iff' τ).1 hτ).2 a s h).2

theorem hs_of_mem_nameDom {τ a : ZFSet.{0}} (hτ : D.HS τ) (ha : a ∈ nameDom τ) : D.HS a := by
  obtain ⟨s, h⟩ := mem_nameDom.1 ha
  exact ((D.hs_iff τ).1 hτ).2 a s h

/-- `sym τ` maps `nameDom τ` into itself. -/
theorem actName_mem_nameDom {τ : ZFSet.{0}} {π : 𝒢} (hπ : π ∈ D.sym τ) {a : ZFSet.{0}}
    (ha : a ∈ nameDom τ) : D.actName π a ∈ nameDom τ := by
  obtain ⟨s, h⟩ := mem_nameDom.1 ha
  refine mem_nameDom.2 ⟨D.act π s, ?_⟩
  rw [← (mem_sym D π τ).1 hπ]
  exact (D.pair_mem_actName π τ _ _).2 ⟨a, s, h, rfl, rfl⟩

/-- **Labelled symmetry criterion.** If every element of `σ` is a pair and every `π ∈ H` maps
pairs of `σ` (name and label both moved) to pairs of `σ`, then `H ≤ sym σ`. -/
theorem le_sym_of_pairs {σ : ZFSet.{0}} (H : Subgroup 𝒢) (hpair : ∀ x ∈ σ, IsPair x)
    (h : ∀ π ∈ H, ∀ a q, ZFSet.pair a q ∈ σ → ZFSet.pair (D.actName π a) (D.act π q) ∈ σ) :
    H ≤ D.sym σ := by
  intro π hπ
  rw [mem_sym]
  ext x
  rw [mem_actName]
  constructor
  · rintro (⟨a, q, hσ, rfl⟩ | ⟨hx, hnp⟩)
    · exact h π hπ a q hσ
    · exact absurd (hpair x hx) hnp
  · intro hx
    obtain ⟨a, q, rfl⟩ := hpair x hx
    refine Or.inl ⟨D.actName π⁻¹ a, D.act π⁻¹ q, h _ (H.inv_mem hπ) a q hx, ?_⟩
    rw [actName_inv_actName, act_act_inv]

/-- A finite intersection of groups in `F` is in `F`. -/
theorem finset_inf_mem {k : ℕ} (f : Fin k → Subgroup 𝒢) (hf : ∀ i, f i ∈ D.F) :
    Finset.univ.inf f ∈ D.F :=
  Finset.inf_induction D.top_mem (fun a ha b hb ↦ D.inf_mem a b ha hb) fun i _ ↦ hf i

/-! ### The separation name -/

variable (D) in
/-- The separation name `{(a, q) ∈ dom τ × P : q ⊩ a ∈ τ ∧ q ⊩ φ[ws, a]}`. -/
noncomputable def sepName {k : ℕ} (φ : Lset.BoundedFormula Empty (k + 1))
    (ws : Fin k → ZFSet.{0}) (τ : ZFSet.{0}) : ZFSet.{0} :=
  (ZFSet.prod (nameDom τ) D.P).sep fun x ↦ ∃ a q, x = ZFSet.pair a q ∧ D.frcMem q a τ ∧
    D.Frc q φ default (Fin.snoc ws a)

section SepName

variable {k : ℕ} {φ : Lset.BoundedFormula Empty (k + 1)} {ws : Fin k → ZFSet.{0}}
  {τ : ZFSet.{0}}

theorem sepName_subset : D.sepName φ ws τ ⊆ ZFSet.prod (nameDom τ) D.P := fun _ h ↦
  (ZFSet.mem_sep.1 h).1

theorem isPair_of_mem_sepName {x : ZFSet.{0}} (h : x ∈ D.sepName φ ws τ) : IsPair x := by
  obtain ⟨-, a, q, rfl, -⟩ := ZFSet.mem_sep.1 h
  exact isPair_pair a q

theorem pair_mem_sepName {a q : ZFSet.{0}} :
    ZFSet.pair a q ∈ D.sepName φ ws τ ↔
      a ∈ nameDom τ ∧ q ∈ D.P ∧ D.frcMem q a τ ∧ D.Frc q φ default (Fin.snoc ws a) := by
  rw [sepName, ZFSet.mem_sep, ZFSet.pair_mem_prod]
  constructor
  · rintro ⟨⟨ha, hq⟩, a', q', he, h1, h2⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 he
    exact ⟨ha, hq, h1, h2⟩
  · rintro ⟨ha, hq, h1, h2⟩
    exact ⟨⟨ha, hq⟩, a, q, rfl, h1, h2⟩

theorem isName_sepName (hτ : D.IsName τ) : D.IsName (D.sepName φ ws τ) := by
  rw [isName_iff']
  refine ⟨fun x hx ↦ isPair_of_mem_sepName hx, fun a q h ↦ ?_⟩
  obtain ⟨ha, hq, -⟩ := pair_mem_sepName.1 h
  exact ⟨hq, isName_of_mem_nameDom hτ ha⟩

/-- **The separation name is hereditarily symmetric** (F1 for every `π` fixing `τ` and the
parameters). -/
theorem hs_sepName (hτ : D.IsName τ) (hτ' : D.HS τ) (hws : ∀ i, D.IsName (ws i) ∧ D.HS (ws i)) :
    D.HS (D.sepName φ ws τ) := by
  rw [hs_iff]
  have hH : D.sym τ ⊓ Finset.univ.inf (fun i ↦ D.sym (ws i)) ∈ D.F :=
    D.inf_mem _ _ ((D.hs_iff τ).1 hτ').1 (finset_inf_mem _ fun i ↦ ((D.hs_iff _).1 (hws i).2).1)
  refine ⟨D.mem_of_le _ _ hH (le_sym_of_pairs _ (fun x hx ↦ isPair_of_mem_sepName hx) ?_),
    fun a q h ↦ hs_of_mem_nameDom hτ' (pair_mem_sepName.1 h).1⟩
  intro π hπ a q h
  obtain ⟨hπτ, hπw⟩ := Subgroup.mem_inf.1 hπ
  have hw : D.actName π ∘ ws = ws := funext fun i ↦
    (mem_sym D π _).1 ((Finset.inf_le (Finset.mem_univ i) :
      Finset.univ.inf (fun i ↦ D.sym (ws i)) ≤ D.sym (ws i)) hπw)
  have hd : D.actName π ∘ (default : Empty → ZFSet.{0}) = default := funext fun e ↦ e.elim
  rw [pair_mem_sepName] at h ⊢
  obtain ⟨ha, hq, hm, hf⟩ := h
  have haN := isName_of_mem_nameDom hτ ha
  refine ⟨actName_mem_nameDom hπτ ha, D.act_mem π q hq, ?_, ?_⟩
  · have := (D.frcMem_actName_iff π haN hτ hq).1 hm
    rwa [(mem_sym D π τ).1 hπτ] at this
  · have hx : ∀ i, D.IsName (Fin.snoc (α := fun _ ↦ ZFSet.{0}) ws a i) := fun i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using haN
      · simpa using (hws j).1
    have := (D.frc_actName_iff π hq φ (v := default) (fun e ↦ e.elim) hx).1 hf
    rwa [Fin.comp_snoc, hw, hd] at this

/-- **Symmetry of the separation name** (audit O12, A3; exported from the proof of
`hs_sepName`): every `π` fixing `τ` and all parameters `ws i` fixes `sepName φ ws τ`. -/
theorem le_sym_sepName (hτ : D.IsName τ) (hws : ∀ i, D.IsName (ws i)) :
    D.sym τ ⊓ ⨅ i, D.sym (ws i) ≤ D.sym (D.sepName φ ws τ) := by
  refine le_sym_of_pairs _ (fun x hx ↦ isPair_of_mem_sepName hx) ?_
  intro π hπ a q h
  obtain ⟨hπτ, hπw⟩ := Subgroup.mem_inf.1 hπ
  have hw : D.actName π ∘ ws = ws := funext fun i ↦
    (mem_sym D π _).1 ((iInf_le (fun i ↦ D.sym (ws i)) i) hπw)
  have hd : D.actName π ∘ (default : Empty → ZFSet.{0}) = default := funext fun e ↦ e.elim
  rw [pair_mem_sepName] at h ⊢
  obtain ⟨ha, hq, hm, hf⟩ := h
  have haN := isName_of_mem_nameDom hτ ha
  refine ⟨actName_mem_nameDom hπτ ha, D.act_mem π q hq, ?_, ?_⟩
  · have := (D.frcMem_actName_iff π haN hτ hq).1 hm
    rwa [(mem_sym D π τ).1 hπτ] at this
  · have hx : ∀ i, D.IsName (Fin.snoc (α := fun _ ↦ ZFSet.{0}) ws a i) := fun i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using haN
      · simpa using hws j
    have := (D.frc_actName_iff π hq φ (v := default) (fun e ↦ e.elim) hx).1 hf
    rwa [Fin.comp_snoc, hw, hd] at this

end SepName

/-! ### The power-set family -/

/-- The family `{γ ⊆ dom τ × P : IsName γ ∧ HS γ}` bounding the subsets of `τ`'s value. -/
noncomputable def fam (D : SymForcingData 𝒢) (τ : ZFSet.{0}) : ZFSet.{0} :=
  (ZFSet.powerset (ZFSet.prod (nameDom τ) D.P)).sep fun γ ↦ D.IsName γ ∧ D.HS γ

theorem mem_fam {τ γ : ZFSet.{0}} :
    γ ∈ fam D τ ↔ γ ⊆ ZFSet.prod (nameDom τ) D.P ∧ D.IsName γ ∧ D.HS γ := by
  rw [fam, ZFSet.mem_sep, ZFSet.mem_powerset]

/-- `sym τ` maps `fam τ` into itself. -/
theorem actName_mem_fam {τ : ZFSet.{0}} {π : 𝒢} (hπ : π ∈ D.sym τ) {γ : ZFSet.{0}}
    (hγ : γ ∈ fam D τ) : D.actName π γ ∈ fam D τ := by
  obtain ⟨hsub, h1, h2⟩ := mem_fam.1 hγ
  refine mem_fam.2 ⟨fun x hx ↦ ?_, D.isName_actName π h1, D.hs_actName π h2⟩
  rcases (mem_actName D π γ x).1 hx with ⟨a, q, haq, rfl⟩ | ⟨hx, -⟩
  · have := hsub haq
    rw [ZFSet.pair_mem_prod] at this ⊢
    exact ⟨actName_mem_nameDom hπ this.1, D.act_mem π q this.2⟩
  · exact hsub hx

theorem isName_oneName_fam (τ : ZFSet.{0}) : D.IsName (D.oneName (fam D τ)) :=
  isName_oneName fun _ h ↦ (mem_fam.1 h).2.1

/-- The power-set bound `oneName (fam τ)` is hereditarily symmetric. -/
theorem hs_oneName_fam {τ : ZFSet.{0}} (hτ : D.HS τ) : D.HS (D.oneName (fam D τ)) :=
  hs_oneName (fun _ h ↦ (mem_fam.1 h).2.2) (D.sym τ) ((D.hs_iff τ).1 hτ).1
    fun _ hπ _ hγ ↦ actName_mem_fam hπ hγ

/-! ### Hull membership -/

section HullMem

variable (S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0})

variable (D) in
/-- `∀ a, a ∈ y ↔ ∃ s, (a, s) ∈ t`, i.e. `y = nameDom t`. -/
def nameDomF : (Lset.sum (Lfrc D)).Formula String :=
  allF "a" ((memF "a" "y").iff (exF "s" (Hull.pairInG "a" "s" "t")))

/-- `nameDom τ ∈ S` for `τ ∈ S`. -/
theorem nameDom_mem_hull {τ : ZFSet.{0}} (hτ : τ ∈ S) : nameDom τ ∈ S := by
  have key : ∀ c : ZFSet.{0},
      (nameDomF D).Realize
        (Function.update (Subtype.val ∘ fun _ : String ↦ (⟨τ, hτ⟩ : S)) "y" c) ↔
        c = nameDom τ := fun c ↦ by
    simp only [nameDomF, realize_allF, Formula.realize_iff, realize_exF, realize_memF,
      Hull.realize_pairInG (L' := Lfrc D) (a := "a") (b := "s") (t := "t")
        ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩ (by decide),
      Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne,
      Function.comp_apply]
    rw [ZFSet.ext_iff]
    simp only [mem_nameDom]
  obtain ⟨b, hb⟩ := Hull.exists_mem_of_realize S (nameDomF D) "y" _ ⟨_, (key _).2 rfl⟩
  exact (key _).1 hb ▸ b.2

/-- `S` is closed under `ZFSet.powerset`. -/
theorem powerset_mem_hull {X : ZFSet.{0}} (hX : X ∈ S) : ZFSet.powerset X ∈ S := by
  let φ : (Lset.sum (Lfrc D)).Formula String :=
    allF "g" ((memF "g" "y").iff (allF "z" ((memF "z" "g").imp (memF "z" "A"))))
  have key : ∀ c : ZFSet.{0},
      φ.Realize (Function.update (Subtype.val ∘ fun _ : String ↦ (⟨X, hX⟩ : S)) "y" c) ↔
        c = ZFSet.powerset X := fun c ↦ by
    simp only [φ, realize_allF, Formula.realize_iff, Formula.realize_imp, realize_memF,
      Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne,
      Function.comp_apply]
    rw [ZFSet.ext_iff]
    simp only [ZFSet.mem_powerset]
    rfl
  obtain ⟨b, hb⟩ := Hull.exists_mem_of_realize S φ "y" _ ⟨_, (key _).2 rfl⟩
  exact (key _).1 hb ▸ b.2

/-- `fam τ ∈ S` for `τ ∈ S` (`sep_mem_hull` with the `IsName` and `HS` symbols). -/
theorem fam_mem_hull {τ : ZFSet.{0}} (hτ : τ ∈ S) : fam D τ ∈ S := by
  have hX := powerset_mem_hull S (Hull.prod_mem S (nameDom_mem_hull S hτ) (P_mem_hull S))
  have h := sep_mem_hull S (isNameAt D "x" ⊓ hsAt D "x") (fun _ ↦ ⟨_, hX⟩)
    (fun γ ↦ D.IsName γ ∧ D.HS γ) fun a b ↦ by
      simp [Formula.realize_inf]
  exact h

theorem frc_memAt (p : ZFSet.{0}) (xs : Fin 2 → ZFSet.{0}) :
    D.Frc p memAt default xs ↔ D.frcMem p (xs 0) (xs 1) := Iff.rfl

@[simp] theorem pn_ne_a (i : ℕ) : pn i ≠ "a" := pn_ne rfl
@[simp] theorem pn_ne_q (i : ℕ) : pn i ≠ "q" := pn_ne rfl

variable (D) in
/-- `∃ a q, x = (a, q) ∧ q ⊩ a ∈ t ∧ q ⊩ φ[params, a]`. -/
def sepF {k : ℕ} (φ : Lset.BoundedFormula Empty (k + 1)) : (Lset.sum (Lfrc D)).Formula String :=
  exF "a" (exF "q" (Hull.isPairF "x" "a" "q" ⊓
    (frcAtF D memAt "q" !["a", "t"] ⊓ frcAtF D φ "q" (Fin.snoc (pns k) "a"))))

/-- **The separation name lies in `S`** for parameters and set in `S`. -/
theorem sepName_mem_hull {k : ℕ} (φ : Lset.BoundedFormula Empty (k + 1)) (ws : Fin k → S)
    (τ : S) : D.sepName φ (fun i ↦ (ws i).1) τ.1 ∈ S := by
  have hX : ZFSet.prod (nameDom τ.1) D.P ∈ S :=
    Hull.prod_mem S (nameDom_mem_hull S τ.2) (P_mem_hull S)
  have h := sep_mem_hull S (sepF D φ)
    (Function.update (Function.update (pv S ws) "A" ⟨_, hX⟩) "t" τ)
    (fun x ↦ ∃ a q, x = ZFSet.pair a q ∧ D.frcMem q a τ.1 ∧
      D.Frc q φ default (Fin.snoc (fun i ↦ (ws i).1) a)) fun x b ↦ by
      simp only [sepF, realize_exF, Formula.realize_inf,
        Hull.realize_isPairF (L' := Lfrc D) (z := "x") (a := "a") (b := "q") (by decide)
          ⟨by decide, by decide⟩ ⟨by decide, by decide⟩,
        realize_frcAtF, frc_memAt, Fin.comp_snoc]
      simp [Function.comp_def, Function.update_of_ne]
  simpa [sepName] using h

end HullMem

/-! ### Values: Separation and Power set in `N` -/

section Values

variable {S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- The truth lemma with one extra name appended. -/
theorem truth_snoc (hG : IsGenericM S G) {k : ℕ} (φ : Lset.BoundedFormula Empty (k + 1))
    (ws : Fin k → S) (hws : ∀ i, D.IsName (ws i).1 ∧ D.HS (ws i).1) (a : S)
    (ha : D.IsName a.1 ∧ D.HS a.1) (w : Fin k → NOf S G)
    (hw : ∀ i, (w i).1 = val (GzOf S G) (coll S (ws i)).1) (z : NOf S G)
    (hz : z.1 = val (GzOf S G) (coll S a).1) :
    φ.Realize default (Fin.snoc w z) ↔
      ∃ p : S, coll S p ∈ G ∧ D.Frc p.1 φ default (Fin.snoc (fun i ↦ (ws i).1) a.1) := by
  have h := truth_aux hG φ (Fin.snoc ws a) (Fin.snoc w z) (fun i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using ha
      · simpa using hws j) (fun i ↦ by
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simpa using hz
      · simpa using hw j)
  rwa [snoc_val] at h

/-- **The value of the separation name**: `z ∈ (coll σ)^G ↔ z ∈ (coll τ)^G ∧ N ⊨ φ[w, z]`. -/
theorem mem_val_sepName (hG : IsGenericM S G) {k : ℕ} (φ : Lset.BoundedFormula Empty (k + 1))
    (ws : Fin k → S) (hws : ∀ i, D.IsName (ws i).1 ∧ D.HS (ws i).1) (τ : S)
    (hτ1 : D.IsName τ.1) (hτ2 : D.HS τ.1) (w : Fin k → NOf S G)
    (hw : ∀ i, (w i).1 = val (GzOf S G) (coll S (ws i)).1) (z : NOf S G) :
    z.1 ∈ val (GzOf S G) (coll S ⟨_, sepName_mem_hull S φ ws τ⟩).1 ↔
      z.1 ∈ val (GzOf S G) (coll S τ).1 ∧ φ.Realize default (Fin.snoc w z) := by
  constructor
  · intro hz
    obtain ⟨a, q, haq, hqG, hza⟩ := (mem_val_coll S (isName_sepName hτ1) z.1).1 hz
    obtain ⟨ha, -, hm, hf⟩ := pair_mem_sepName.1 haq
    have haN := isName_of_mem_nameDom hτ1 ha
    have haH := hs_of_mem_nameDom hτ2 ha
    exact ⟨hza ▸ val_mem_of_frcMem hG haN hτ1 hqG hm,
      (truth_snoc hG φ ws hws a ⟨haN, haH⟩ w hw z hza).2 ⟨q, hqG, hf⟩⟩
  · rintro ⟨hz, hφ⟩
    obtain ⟨a, s, has, hsG, hza⟩ := (mem_val_coll S hτ1 z.1).1 hz
    obtain ⟨hsP, haN⟩ := ((D.isName_iff' τ.1).1 hτ1).2 _ _ has
    have haH := ((D.hs_iff τ.1).1 hτ2).2 _ _ has
    obtain ⟨p, hpG, hp⟩ := (truth_snoc hG φ ws hws a ⟨haN, haH⟩ w hw z hza).1 hφ
    obtain ⟨r, hrG, hrp, hrs⟩ := Gp_directed hG hpG hsG
    have hrP := Gp_P hG hrG
    rw [hza]
    exact val_mem_val_coll S (isName_sepName hτ1)
      (pair_mem_sepName.2 ⟨mem_nameDom.2 ⟨s.1, has⟩, hrP, D.frcMem_of_pair_mem has hsP hrP hrs,
        D.frc_mono (Gp_P hG hpG) hrP hrp φ _ _ hp⟩) hrG

/-- **`N ⊨ Separation`** (every instance). -/
theorem NOf_separation (hG : IsGenericM S G) (k : ℕ) (φ : Lset.BoundedFormula Empty (k + 1)) :
    NOf S G ⊨ separation Lset k φ := by
  rw [realize_separation]
  intro w x
  choose ws hws1 hws2 hwv using fun i ↦ mem_modelNOf.1 (w i).2
  obtain ⟨τ, h1, h2, hx⟩ := mem_modelNOf.1 x.2
  refine ⟨⟨_, val_coll_mem_modelNOf (τ := ⟨_, sepName_mem_hull S φ ws τ⟩) (isName_sepName h1)
    (hs_sepName h1 h2 fun i ↦ ⟨hws1 i, hws2 i⟩)⟩, fun z ↦ ?_⟩
  have h := mem_val_sepName hG φ ws (fun i ↦ ⟨hws1 i, hws2 i⟩) τ h1 h2 w
    (fun i ↦ (hwv i).symm) z
  rw [hx] at h
  exact h

/-- The formula `&1 ∈ &0` (separating the elements of the parameter `&0`). -/
def memRev : Lset.BoundedFormula Empty 2 := Term.mem (Term.var (Sum.inr 1)) (Term.var (Sum.inr 0))

/-- **`N ⊨ Power set`** (weak coded form): the value of `oneName (fam τ)` contains every subset
of `(coll τ)^G` that lies in `N`. -/
theorem NOf_powerSet (hG : IsGenericM S G) : NOf S G ⊨ powerSet Lset := by
  rw [realize_powerSet]
  rintro ⟨x, hx⟩
  obtain ⟨τ, h1, h2, rfl⟩ := mem_modelNOf.1 hx
  have hF : fam D τ.1 ∈ S := fam_mem_hull S τ.2
  refine ⟨⟨_, val_coll_mem_modelNOf (τ := ⟨_, oneName_mem_hull S hF⟩) (isName_oneName_fam _)
    (hs_oneName_fam h2)⟩, ?_⟩
  rintro ⟨y, hy⟩ hsub
  obtain ⟨γ, g1, g2, rfl⟩ := mem_modelNOf.1 hy
  have hval := mem_val_sepName hG memRev ![γ] (fun i ↦ by fin_cases i; exact ⟨g1, g2⟩) τ h1 h2
    ![⟨_, hy⟩] (fun i ↦ by fin_cases i; rfl)
  have hr : ∀ z : NOf S G, memRev.Realize default (Fin.snoc ![⟨_, hy⟩] z) ↔
      z.1 ∈ val (GzOf S G) (coll S γ).1 := fun z ↦ by
    simp [memRev]
  have hmem : ∀ {u : ZFSet.{0}} {v : ZFSet.{0}}, u ∈ v → v ∈ modelNOf S G → u ∈ modelNOf S G :=
    fun h hv ↦ isTransitive_modelNOf.mem_trans h hv
  have heq : val (GzOf S G) (coll S ⟨_, sepName_mem_hull S memRev ![γ] τ⟩).1 =
      val (GzOf S G) (coll S γ).1 := by
    ext z
    constructor
    · intro hz
      have hzN := hmem hz (val_coll_mem_modelNOf (isName_sepName h1)
        (hs_sepName h1 h2 fun i ↦ by fin_cases i; exact ⟨g1, g2⟩))
      exact (hr ⟨z, hzN⟩).1 ((hval ⟨z, hzN⟩).1 hz).2
    · intro hz
      have hzN := hmem hz hy
      exact (hval ⟨z, hzN⟩).2 ⟨hsub ⟨z, hzN⟩ hz, (hr ⟨z, hzN⟩).2 hz⟩
  change val (GzOf S G) (coll S γ).1 ∈ _
  rw [← heq]
  exact val_mem_val_oneName hG hF (fun _ ha ↦ (mem_fam.1 ha).2.1)
    (mem_fam.2 ⟨sepName_subset, isName_sepName h1,
      hs_sepName h1 h2 fun i ↦ by fin_cases i; exact ⟨g1, g2⟩⟩)

/-- **Push 16 + 17a, any generic `G`.** `N` is transitive and satisfies Extensionality,
Foundation, Infinity (if `ω ∈ S`), Pairing, Union, Power set and every instance of
Separation. -/
theorem NOf_zf2 (hG : IsGenericM S G) (hω : ZFSet.omega ∈ S) :
    (modelNOf S G).IsTransitive ∧ NOf S G ⊨ extensionality Lset ∧
      NOf S G ⊨ foundation Lset ∧ NOf S G ⊨ infinity Lset ∧ NOf S G ⊨ pairing Lset ∧
      NOf S G ⊨ union Lset ∧ NOf S G ⊨ powerSet Lset ∧
      ∀ (k : ℕ) (φ : Lset.BoundedFormula Empty (k + 1)), NOf S G ⊨ separation Lset k φ :=
  ⟨isTransitive_modelNOf, NOf_extensionality, NOf_foundation, NOf_infinity hG hω,
    NOf_pairing hG, NOf_union hG, NOf_powerSet hG, NOf_separation hG⟩

end Values

variable (D) in
/-- **Push 17a summary.** For a countable seed `s` containing `ω`, with `S = D.hull s hs` and
`G = genericG S`: `N` is transitive and satisfies Extensionality, Foundation, Infinity, Pairing,
Union, Power set and Separation. -/
theorem zf2_summary (s : Set ZFSet.{0}) (hs : s.Countable) (hω : ZFSet.omega ∈ s) :
    (modelNOf (D.hull s hs) (genericG _)).IsTransitive ∧
      NOf (D.hull s hs) (genericG _) ⊨ extensionality Lset ∧
      NOf (D.hull s hs) (genericG _) ⊨ foundation Lset ∧
      NOf (D.hull s hs) (genericG _) ⊨ infinity Lset ∧
      NOf (D.hull s hs) (genericG _) ⊨ pairing Lset ∧
      NOf (D.hull s hs) (genericG _) ⊨ union Lset ∧
      NOf (D.hull s hs) (genericG _) ⊨ powerSet Lset ∧
      ∀ (k : ℕ) (φ : Lset.BoundedFormula Empty (k + 1)),
        NOf (D.hull s hs) (genericG _) ⊨ separation Lset k φ :=
  NOf_zf2 (isGenericM_genericG _) (D.subset_hull s hs hω)

end SymForcingData

end OnbCohen.Forcing
