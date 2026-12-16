import OnbCohen.Cohen.Family

/-!
# `N ⊨ ¬CC` and milestone M1 (Push 20b, part 3)

Design `stage3-design.md` §12 item 2. For any hull `S` with `CohenHull2 S` and any generic `G`,
**no choice function for `F = {(n, Inj(n, A)) : n ∈ ω}` lies in `N`** (`not_CCin`), so
`N ⊨ ∼CC` (`NOf_not_CC`, through the shallow twin `realize_CC_set`).

Route (as `no_injection`, audit O10: compare conditions via F1 and a common extension):
* `g = ġ^G ∈ N` a choice function, `fix E ≤ sym ġ`; `n = |E| + 1`; `g(n) ∈ Inj_n`, so
  `g(n) = {(i, a_{j i}) : i < n}` with `j` injective, and some `i < n` has `m = j i ∉ E`.
* `ψ₂(x, y, i, z) := ∀ z', (∃ s, (y, s) ∈ x ∧ (i, z') ∈ s) ↔ z' = z` (`psi2F`). `N ⊨
  ψ₂[g, n, i, aₘ]`; truth lemma: `code c ∈ G` forces `ψ₂[ġ, ň, ǐ, ȧₘ]`.
* `m' ∉ E ∪ rows c ∪ {m}`, `π = (m m') ∈ fix E`; F1: `π c ⊩ ψ₂[ġ, ň, ǐ, ȧₘ']`; `c ∪ π c`
  forces both; `not_frc_psi2_two` (generic filter through it): contradiction.

## Milestone M1
`cohen_model_M1`: there is a transitive countable set `N ∋ ω` whose elements, with real
membership, satisfy `ZF Lset` and `∼ CC Lset`. `cohen_model_M1_concrete`: the same for
`N = modelNOf cohenHull2 (genericG cohenHull2)`. `zf_not_proves_CC_semantically`: not every
transitive set model of ZF containing `ω` satisfies CC.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.Cohen

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData

/-! ### The formula `ψ₂(x, y, i, z)`: "`x(y)(i) = z`, and only `z`" -/

section Formula

/-- `∃ s, (k, s) ∈ g ∧ (i, z) ∈ s` ("`g(k)(i) = z`" for functions). -/
def chiB {n : ℕ} (g k i z : Fin n) : Lset.BoundedFormula Empty n :=
  (pairInB g.castSucc k.castSucc (Fin.last n) ⊓ pairInB (Fin.last n) i.castSucc z.castSucc).ex

/-- **`ψ₂(x, y, i, z)`** (variables `0, 1, 2, 3`): `∀ z', (∃ s, (y, s) ∈ x ∧ (i, z') ∈ s) ↔
z' = z`. -/
def psi2F : Lset.BoundedFormula Empty 4 :=
  ((chiB 0 1 2 (Fin.last 4)).iff (eqB (Fin.last 4) 3)).all

end Formula

section Realize

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

theorem realize_chiB {n : ℕ} (v : Empty → NOf S G) (xs : Fin n → NOf S G) (g k i z : Fin n) :
    (chiB g k i z).Realize v xs ↔
      ∃ s : ZFSet.{0}, ZFSet.pair (xs k).1 s ∈ (xs g).1 ∧ ZFSet.pair (xs i).1 (xs z).1 ∈ s := by
  simp only [chiB, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_pairInB,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨s, h1, h2⟩
    exact ⟨s.1, h1, h2⟩
  · rintro ⟨s, h1, h2⟩
    exact ⟨⟨s, (pair_mem_N isTransitive_modelNOf (xs g).2 h1).2⟩, h1, h2⟩

/-- **`ψ₂` in `N`.** -/
theorem realize_psi2F (v : Empty → NOf S G) (xs : Fin 4 → NOf S G) :
    psi2F.Realize v xs ↔ ∀ z' : NOf S G,
      (∃ s : ZFSet.{0}, ZFSet.pair (xs 1).1 s ∈ (xs 0).1 ∧ ZFSet.pair (xs 2).1 z'.1 ∈ s) ↔
        z' = xs 3 := by
  simp only [psi2F, BoundedFormula.realize_all, BoundedFormula.realize_iff, realize_chiB,
    realize_eqB, Fin.snoc_last]
  exact Iff.rfl

end Realize

/-! ### Comparing two conditions -/

section Main

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]

/-- The four hull names `ġ, ň, ǐ, ȧₘ`. -/
noncomputable def quad (hS : CohenHull S) (gd : S) (n i m : ℕ) : Fin 4 → S :=
  ![gd, chkK S n, chkK S i, ⟨aName m, hS.aName_mem m⟩]

omit [Countable S] in
theorem quad_val (hS : CohenHull S) (gd : S) (n i m : ℕ) :
    (fun k ↦ (quad hS gd n i m k).1) =
      ![gd.1, cohenData.chk (natZ n), cohenData.chk (natZ i), aName m] := by
  funext k
  fin_cases k <;> rfl

omit [Countable S] in
theorem quad_names (hS : CohenHull S) {gd : S}
    (hgd : cohenData.IsName gd.1 ∧ cohenData.HS gd.1) (n i m : ℕ) (k : Fin 4) :
    cohenData.IsName (quad hS gd n i m k).1 ∧ cohenData.HS (quad hS gd n i m k).1 := by
  fin_cases k
  · exact hgd
  · exact ⟨cohenData.isName_check _, cohenData.hs_check _⟩
  · exact ⟨cohenData.isName_check _, cohenData.hs_check _⟩
  · exact ⟨isName_aName m, hs_aName m⟩

/-- **No condition forces `ψ₂[ġ, ň, ǐ, ȧₘ]` and `ψ₂[ġ, ň, ǐ, ȧₘ']` for `m ≠ m'`.** -/
theorem not_frc_psi2_two (hS : CohenHull S) {gd : S}
    (hgd : cohenData.IsName gd.1 ∧ cohenData.HS gd.1) {n i m m' : ℕ} (hm : m ≠ m')
    (q : Cond Bool)
    (h1 : cohenData.Frc (code q) psi2F default
      ![gd.1, cohenData.chk (natZ n), cohenData.chk (natZ i), aName m])
    (h2 : cohenData.Frc (code q) psi2F default
      ![gd.1, cohenData.chk (natZ n), cohenData.chk (natZ i), aName m']) :
    False := by
  let c : CondM S := ⟨coll S ⟨code q, code_mem_hull S q⟩,
    (PM_collapse S _).2 (code_mem_cohenP q)⟩
  have hG := isGenericM_genericGFrom S c
  have hc := mem_genericGFrom S c
  have r1 := (truth_lemma hG psi2F (quad hS gd n i m) (quad_names hS hgd n i m)).2
    ⟨_, hc, by rw [quad_val]; exact h1⟩
  have r2 := (truth_lemma hG psi2F (quad hS gd n i m') (quad_names hS hgd n i m')).2
    ⟨_, hc, by rw [quad_val]; exact h2⟩
  rw [realize_psi2F] at r1 r2
  have e := (r1 _).1 ((r2 _).2 rfl)
  have e' := congrArg Subtype.val e
  simp only [quad, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons] at e'
  rw [coll_aName hS, coll_aName hS] at e'
  exact hm (val_aName_injective hS hG e').symm

/-- **No choice function for `F = {(n, Inj(n, A))}` lies in `N`**, hence `N` fails countable
choice (`CCin`, the shallow form of `CC`). -/
theorem not_CCin (hS : CohenHull2 S) {G : Set (Hull.Model S)} (hG : IsGenericM S G) :
    ¬ CCin (modelNOf S G) := by
  intro H
  have hF := val_famName_mem_modelNOf (G := G) hS
  have hFun : IsFunOn ZFSet.omega (val (GzOf S G) famName) := by
    refine ⟨fun z hz ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨n, rfl⟩ := (mem_val_famName hG z).1 hz
      exact ⟨natZ n, mem_omega_iff.2 ⟨n, rfl⟩, _, rfl⟩
    · obtain ⟨n, rfl⟩ := mem_omega_iff.1 hx
      refine ⟨_, (mem_val_famName hG _).2 ⟨n, rfl⟩, fun y' hy' ↦ ?_⟩
      obtain ⟨n', he⟩ := (mem_val_famName hG _).1 hy'
      obtain ⟨h1, h2⟩ := ZFSet.pair_inj.1 he
      rw [h2, natZ_injective h1]
  have hne : ∀ x ∈ ZFSet.omega, ∀ X, ZFSet.pair x X ∈ val (GzOf S G) famName →
      ∃ y, y ∈ X := by
    intro x _ X hX
    obtain ⟨n', he⟩ := (mem_val_famName hG _).1 hX
    rw [(ZFSet.pair_inj.1 he).2]
    exact ⟨_, (mem_val_injSetName hG n' _).2 ⟨⟨Fin.val, Fin.val_injective⟩, rfl⟩⟩
  obtain ⟨g, hgN, hgFun, hsel⟩ := H _ hF hFun hne
  obtain ⟨gd, hgd1, hgd2, rfl⟩ := mem_modelNOf.1 hgN
  obtain ⟨E, hE⟩ := mem_cohenData_F.1 ((cohenData.hs_iff _).1 hgd2).1
  -- the value `s = g(n)` for `n = |E| + 1`
  set n := E.card + 1 with hn
  have hnω : natZ n ∈ ZFSet.omega := mem_omega_iff.2 ⟨n, rfl⟩
  obtain ⟨s, hs, hsu⟩ := hgFun.2 _ hnω
  have hsI := hsel _ hnω _ _ ((mem_val_famName hG _).2 ⟨n, rfl⟩) hs
  obtain ⟨j, rfl⟩ := (mem_val_injSetName hG n _).1 hsI
  -- some `i < n` has `j i ∉ E`
  have hex : ∃ i : Fin n, j.1 i ∉ E := by
    by_contra hcon
    push Not at hcon
    have hle := Finset.card_le_card (s := Finset.univ.image j.1) (t := E) fun x hx ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact hcon i
    rw [Finset.card_image_of_injective _ j.2, Finset.card_univ, Fintype.card_fin] at hle
    omega
  obtain ⟨i, hiE⟩ := hex
  -- `N ⊨ ψ₂[g, n, i, a_{j i}]`
  have hψ : psi2F.Realize (default : Empty → NOf S G) (fun k ↦ (⟨val (GzOf S G)
      (coll S (quad hS.toCohenHull gd n i (j.1 i) k)).1, val_coll_mem_modelNOf
        (quad_names hS.toCohenHull ⟨hgd1, hgd2⟩ n i (j.1 i) k).1
        (quad_names hS.toCohenHull ⟨hgd1, hgd2⟩ n i (j.1 i) k).2⟩ : NOf S G)) := by
    rw [realize_psi2F]
    intro z'
    change (∃ s' : ZFSet.{0}, ZFSet.pair (val (GzOf S G) (coll S (chkK S n)).1) s' ∈
        val (GzOf S G) (coll S gd).1 ∧
        ZFSet.pair (val (GzOf S G) (coll S (chkK S i)).1) z'.1 ∈ s') ↔
      z' = ⟨val (GzOf S G) (coll S ⟨aName (j.1 i), hS.aName_mem _⟩).1, _⟩
    rw [Subtype.ext_iff, val_coll_chkK hG, val_coll_chkK hG]
    dsimp only
    rw [coll_aName hS.toCohenHull]
    constructor
    · rintro ⟨s', h1, h2⟩
      rw [hsu s' h1] at h2
      obtain ⟨i', he⟩ := mem_injV.1 h2
      obtain ⟨h3, h4⟩ := ZFSet.pair_inj.1 he
      have hii : i = i' := Fin.ext (natZ_injective h3)
      rw [h4, hii]
    · intro h
      exact ⟨_, hs, h ▸ mem_injV.2 ⟨i, rfl⟩⟩
  obtain ⟨p, hpG, hp⟩ :=
    (truth_lemma hG psi2F _ (quad_names hS.toCohenHull ⟨hgd1, hgd2⟩ n i (j.1 i))).1 hψ
  rw [quad_val] at hp
  obtain ⟨c, hc⟩ := mem_cohenP.1 (Gp_P hG hpG)
  rw [← hc] at hp
  -- a fresh row `m'`
  set m := j.1 i
  obtain ⟨m', hm'⟩ := Infinite.exists_notMem_finset (E ∪ c.rows ∪ {m})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hm'
  obtain ⟨⟨hm'E, hm'c⟩, hm'm⟩ := hm'
  have hπ : Equiv.swap m m' ∈ fix E := mem_fix.2 fun x hx ↦
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hiE (h ▸ hx)) (fun h ↦ hm'E (h ▸ hx))
  have hfix : cohenData.actName (Equiv.swap m m') gd.1 = gd.1 := hE hπ
  -- F1 for `π = (m m')`
  have hcP : code c ∈ cohenData.P := code_mem_cohenP c
  have hF1 := (cohenData.frc_actName_iff (Equiv.swap m m') hcP psi2F (v := default)
    (xs := ![gd.1, cohenData.chk (natZ n), cohenData.chk (natZ i), aName m]) (fun a ↦ a.elim)
    (fun k ↦ congrFun (quad_val hS.toCohenHull gd n i m) k ▸
      (quad_names hS.toCohenHull ⟨hgd1, hgd2⟩ n i m k).1)).1 hp
  have e1 : cohenData.actName (Equiv.swap m m') ∘ (default : Empty → ZFSet.{0}) = default :=
    funext fun a ↦ a.elim
  have e2 : cohenData.actName (Equiv.swap m m') ∘
      ![gd.1, cohenData.chk (natZ n), cohenData.chk (natZ i), aName m] =
      ![gd.1, cohenData.chk (natZ n), cohenData.chk (natZ i), aName m'] := by
    funext k
    fin_cases k
    · exact hfix
    · exact cohenData.actName_check _ _
    · exact cohenData.actName_check _ _
    · simp [actName_aName]
  rw [e1, e2, cohenData_act, cact_code] at hF1
  -- the common extension `c ∪ π c`
  have hcomp := compatible_swap_smul (n := m) hm'c
  have hq1 := cohenData.frc_mono hcP (code_mem_cohenP _)
    (le_code_iff.2 (Cond.subset_union_left c (Equiv.swap m m' • c))) psi2F default _ hp
  have hq2 := cohenData.frc_mono (code_mem_cohenP _) (code_mem_cohenP _)
    (le_code_iff.2 (Cond.subset_union_right hcomp)) psi2F default _ hF1
  exact not_frc_psi2_two hS.toCohenHull ⟨hgd1, hgd2⟩ (Ne.symm hm'm) _ hq1 hq2

/-- **`N ⊨ ∼CC`** for every generic `G` over a hull with `CohenHull2 S`. -/
theorem NOf_not_CC (hS : CohenHull2 S) {G : Set (Hull.Model S)} (hG : IsGenericM S G) :
    NOf S G ⊨ ∼(CC Lset) := by
  rw [Sentence.realize_not]
  intro h
  exact not_CCin hS hG
    ((realize_CC_set isTransitive_modelNOf (omega_mem_modelNOf hG hS.omega_mem)).1 h)

end Main

/-! ### Milestone M1 -/

section M1

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]

/-- `N` is countable (the image of the countable collapsed hull). -/
theorem countable_modelNOf (G : Set (Hull.Model S)) : {x | x ∈ modelNOf S G}.Countable := by
  have : {x | x ∈ modelNOf S G} = Set.range fun σ : {σ : Hull.Model S // IsNameM S σ ∧ HSM S σ} ↦
      val (GzOf S G) σ.1.1 := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_range, modelNOf, ZFSet.mem_range]
  rw [this]
  exact Set.countable_range _

end M1

/-- **Milestone M1, concrete form.** For `N = modelNOf cohenHull2 (genericG cohenHull2)` (Cohen's
symmetric model built from the countable hull `cohenHull2`): `N` is a transitive countable set
containing `ω`, and its elements with real membership satisfy `ZF` and `¬CC`. -/
theorem cohen_model_M1_concrete :
    let N := modelNOf cohenHull2 (genericG cohenHull2)
    N.IsTransitive ∧ ZFSet.omega ∈ N ∧ {x | x ∈ N}.Countable ∧
      NOf cohenHull2 (genericG cohenHull2) ⊨ ZF Lset ∧
      NOf cohenHull2 (genericG cohenHull2) ⊨ ∼(CC Lset) := by
  have hG := isGenericM_genericG cohenHull2
  exact ⟨isTransitive_modelNOf, omega_mem_modelNOf hG cohenHull2_spec.omega_mem,
    countable_modelNOf _, NOf_ZF hG cohenHull2_spec.omega_mem, NOf_not_CC cohenHull2_spec hG⟩

/-- **Milestone M1: a transitive model of ZF + ¬CC.** There is a transitive, countable set
`N ∋ ω` whose elements, with real membership (`setStr N`), satisfy every axiom of `ZF Lset` and
the negation of the countable choice sentence `CC Lset`. -/
theorem cohen_model_M1 : ∃ N : ZFSet.{0}, N.IsTransitive ∧ ZFSet.omega ∈ N ∧
    {x | x ∈ N}.Countable ∧
    (letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) ∧
    (letI := setStr N; {x // x ∈ N} ⊨ ∼(CC Lset)) :=
  ⟨_, cohen_model_M1_concrete⟩

/-- **ZF does not semantically imply CC** over transitive set models: not every transitive set
`N ∋ ω` whose elements (with real membership) satisfy `ZF Lset` satisfies `CC Lset`. -/
theorem zf_not_proves_CC_semantically : ¬ ∀ N : ZFSet.{0}, N.IsTransitive →
    ZFSet.omega ∈ N → (letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) →
      (letI := setStr N; {x // x ∈ N} ⊨ CC Lset) := by
  intro h
  obtain ⟨N, h1, h2, -, h4, h5⟩ := cohen_model_M1
  let := setStr N
  rw [Sentence.realize_not] at h5
  exact h5 (h N h1 h2 h4)

end OnbCohen.Cohen
