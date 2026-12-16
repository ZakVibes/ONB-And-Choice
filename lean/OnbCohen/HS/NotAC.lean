import OnbCohen.HS.Distinct
import OnbCohen.HS.TailDrop
import OnbCohen.Forcing.ModelZF
import OnbCohen.Forcing.Reservoir

/-!
# L9: `N ⊨ ¬AC`, and milestone HM1 (Push H1c, checkpoint 3)

Design `hs-design.md` §4, L9. For a hull `S` with `HSHull S` and a generic `G`, the family
`F = {C_β : β a stage of S}` (`famVal S G ∈ N`) consists of nonempty, pairwise disjoint sets and
**has no choice set in `N`** (`no_choice_set`), so `N ⊨ ∼choice` (`NOf_not_choice`, through the
shallow twin `realize_choice`).

## Route
* `exists_stIn_lowFix`: an HS name `σ ∈ S` has a support below a stage `α` **of `S`**
  (`LowFix α σ`). The V-statement "some `a ∈ ω₁` and some `e` whose elements are pairs `(b, n)`
  with `b ∈ a` have `stab e σ`" is reflected into `S` by Tarski–Vaught (`suppF`, symbol `stab`);
  only the stage `a` is reflected, `e` stays in V.
* `selF(C, x, z)`: "`z ∈ C`, and every element of `x ∩ C` equals `z`".
* If `C = σ^G` is a choice set, `C ∩ C_α = {g_{α,n}}`; the truth lemma gives `p ∈ G` forcing
  `selF[σ, Ċ_α, ġ_{α,n}]`; L3 cuts `p` to the stages `≤ α` (`frc_restrictLT` at the successor
  of `α`); a swap `(n m)` at stage `α` with `m` fresh fixes `σ` and `Ċ_α`, so by F1 the swapped
  condition forces `selF[σ, Ċ_α, ġ_{α,m}]`; the union of the two conditions is a condition
  (`HCond.compatible_smul_of_mem_stagePerm`) and forces `ġ_{α,m} = ġ_{α,n}`, against L2 in
  forcing form (`not_frcEq_gName`).

## Milestone HM1
`hs_model_HM1`: there is a transitive countable set `N ∋ ω` whose elements, with real membership,
satisfy `ZF Lset` and `∼ choice Lset`. `hs_model_HM1_concrete`: the same for
`N = modelNOf hsHull (genericG hsHull)`. `zf_not_proves_choice_semantically`.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Forcing.Named OnbCohen.Cohen

/-! ### A support below a stage of the hull -/

section Support

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}}

/-- "`a ∈ W`, and some `e` whose elements are pairs `(b, n)` with `b ∈ a` codes a subgroup
fixing `s`" (free variables `"a"`, `"W"`, `"s"`). -/
noncomputable def suppF : (Lset.sum (Lfrc hsData)).Formula String :=
  memF "a" "W" ⊓ exF "e" (stabAt hsData "e" "s" ⊓
    allF "z" (memF "z" "e" ⟹ exF "b" (memF "b" "a" ⊓ exF "n" (pairEqAt "z" "b" "n"))))

theorem realize_suppF (v : String → ZFSet.{0}) :
    suppF.Realize v ↔ v "a" ∈ v "W" ∧ ∃ e : ZFSet.{0},
      (∀ π ∈ hsData.sgOf e, hsData.actName π (v "s") = v "s") ∧
        ∀ z ∈ e, ∃ b ∈ v "a", ∃ n, z = ZFSet.pair b n := by
  simp only [suppF, Formula.realize_inf, realize_allF, Formula.realize_imp, realize_exF,
    realize_memF, realize_stabAt, realize_pairEqAt, Function.update_self, ne_eq,
    String.reduceEq, not_false_eq_true, Function.update_of_ne]

/-- **The support of an HS name of the hull lies below a stage of the hull.** -/
theorem exists_stIn_lowFix (hS : HSHull S) (σ : S) (hσ : hsData.HS σ.1) :
    ∃ α, StIn S α ∧ LowFix α σ.1 := by
  classical
  obtain ⟨E, hE⟩ := mem_hsData_F.1 ((hsData.hs_iff _).1 hσ).1
  have : NoMaxOrder Stage := Cardinal.noMaxOrder (Cardinal.aleph0_le_aleph 1)
  obtain ⟨α₀, hα₀⟩ := Finset.exists_le (E.image Prod.fst)
  obtain ⟨α₁, hα₁⟩ := exists_gt α₀
  obtain ⟨a, ha⟩ := Hull.exists_mem_of_realize S suppF "a"
    (fun s ↦ if s = "W" then ⟨omega1Z, hS.omega1Z_mem⟩ else σ)
    ⟨ordZ α₁, by
      rw [realize_suppF]
      simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
        Function.update_of_ne, Function.comp_apply, ↓reduceIte]
      refine ⟨ordZ_mem_omega1Z α₁, labsetZ E, fun π hπ ↦ ?_, fun z hz ↦ ?_⟩
      · rw [hsData_sgOf_labsetZ] at hπ
        exact (hsData.mem_sym π _).1 (hE hπ)
      · obtain ⟨ℓ, hℓ, rfl⟩ := mem_labsetZ.1 hz
        exact ⟨ordZ ℓ.1, ordZ_mem_ordZ
          (lt_of_le_of_lt (hα₀ _ (Finset.mem_image_of_mem _ hℓ)) hα₁), natZ ℓ.2, rfl⟩⟩
  rw [realize_suppF] at ha
  simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
    Function.update_of_ne, Function.comp_apply, ↓reduceIte] at ha
  obtain ⟨haW, e, hstab, he⟩ := ha
  obtain ⟨α, hα⟩ := mem_omega1Z.1 haW
  refine ⟨α, by rw [StIn, ← hα]; exact a.2, fun π hπ ↦ (hsData.mem_sym π _).2 (hstab π ?_)⟩
  rw [hsData_sgOf, mem_hsSg]
  intro β n hβn
  obtain ⟨b, hb, n', hn'⟩ := he _ hβn
  rw [hα] at hb
  have hβ : β < α := by
    rw [← ordZ_mem_ordZ_iff, (ZFSet.pair_inj.1 hn').1]
    exact hb
  exact mem_fix'.1 hπ β n hβ

end Support

/-! ### The formula `selF(C, x, z)` -/

/-- **`selF(C, x, z)`** (variables `0, 1, 2`): `z ∈ C ∧ ∀ z', (z' ∈ x ∧ z' ∈ C) → z' = z`. -/
def selF : Lset.BoundedFormula Empty 3 :=
  memB 2 0 ⊓ ((memB (Fin.last 3) (1 : Fin 3).castSucc ⊓
    memB (Fin.last 3) (0 : Fin 3).castSucc).imp (eqB (Fin.last 3) (2 : Fin 3).castSucc)).all

/-- What forcing `selF[σ, C, g]` gives. -/
theorem frc_selF_elim {q σ C g : ZFSet.{0}} (hq : q ∈ hsData.P)
    (h : hsData.Frc q selF default ![σ, C, g]) :
    hsData.frcMem q g σ ∧ ∀ τ, hsData.IsName τ → hsData.HS τ → hsData.frcMem q τ C →
      hsData.frcMem q τ σ → hsData.frcEq q τ g := by
  obtain ⟨h1, h2⟩ := (hsData.frc_inf hq _ _ _ _).1 h
  refine ⟨h1, fun τ hτ hτ' hC hσ ↦ ?_⟩
  exact h2 τ hτ hτ' q hq (hsData.le_refl q hq) ((hsData.frc_inf hq _ _ _ _).2 ⟨hC, hσ⟩)

/-- **No condition forces `selF[σ, Ċ_α, ġ_{α,n}]` and `selF[σ, Ċ_α, ġ_{α,m}]` for `n ≠ m`**
(L2 in forcing form). -/
theorem not_frc_selF_two {σ : ZFSet.{0}} {α : Stage} {n m : ℕ} (hnm : n ≠ m) (q : HCond)
    (h1 : hsData.Frc (code q) selF default ![σ, bigC α, gName (α, n)])
    (h2 : hsData.Frc (code q) selF default ![σ, bigC α, gName (α, m)]) : False := by
  have hq : code q ∈ hsData.P := code_mem_hsP q
  obtain ⟨-, h1'⟩ := frc_selF_elim hq h1
  obtain ⟨h2m, -⟩ := frc_selF_elim hq h2
  have hC : hsData.frcMem (code q) (gName (α, m)) (bigC α) :=
    hsData.frcMem_of_pair_mem (hsData.pair_mem_oneName (gName_mem_cSet α m)) hsData.one_mem hq
      (hsData.le_one _ hq)
  exact not_frcEq_gName (ℓ := (α, m)) (ℓ' := (α, n))
    (fun e ↦ hnm (congrArg Prod.snd e).symm) q
    (h1' _ (isName_gName _) (hs_gName _) hC h2m)

section Main

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- **`selF` in `N`.** -/
theorem realizeN_selF (v : Empty → NOf S G) (xs : Fin 3 → NOf S G) :
    selF.Realize v xs ↔ (xs 2).1 ∈ (xs 0).1 ∧
      ∀ z : NOf S G, z.1 ∈ (xs 1).1 → z.1 ∈ (xs 0).1 → z = xs 2 := by
  simp only [selF, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realizeN_memB, realizeN_eqB, Fin.snoc_last, Fin.snoc_castSucc,
    and_imp]

/-- The three hull names `σ, Ċ_α, ġ_{α,n}`. -/
noncomputable def trip (hS : HSHull S) (σ : S) {α : Stage} (hα : StIn S α) (n : ℕ) :
    Fin 3 → S :=
  ![σ, ⟨bigC α, (bigC_mem_hull_iff hS).2 hα⟩, ⟨gName (α, n), gName_mem_hull hS hα⟩]

omit [Countable S] in
theorem trip_val (hS : HSHull S) (σ : S) {α : Stage} (hα : StIn S α) (n : ℕ) :
    (fun k ↦ (trip hS σ hα n k).1) = ![σ.1, bigC α, gName (α, n)] := by
  funext k
  fin_cases k <;> rfl

omit [Countable S] in
theorem trip_names (hS : HSHull S) {σ : S} (hσ : hsData.IsName σ.1 ∧ hsData.HS σ.1)
    {α : Stage} (hα : StIn S α) (n : ℕ) (k : Fin 3) :
    hsData.IsName (trip hS σ hα n k).1 ∧ hsData.HS (trip hS σ hα n k).1 := by
  fin_cases k
  · exact hσ
  · exact ⟨isName_bigC α, hs_bigC α⟩
  · exact ⟨isName_gName _, hs_gName _⟩

/-- **L9: the family `{C_β : β in S}` has no choice set in `N`.** -/
theorem no_choice_set (hS : HSHull S) (hG : IsGenericM S G) :
    ¬ ∃ C ∈ modelNOf S G, ∀ x ∈ famVal S G,
      ∃ z, (z ∈ x ∧ z ∈ C) ∧ ∀ z', z' ∈ x ∧ z' ∈ C → z' = z := by
  rintro ⟨C, hCN, hsel⟩
  obtain ⟨σ, hσ1, hσ2, rfl⟩ := mem_modelNOf.1 hCN
  obtain ⟨α, hα, hlow⟩ := exists_stIn_lowFix hS σ hσ2
  obtain ⟨z, ⟨hzx, hzC⟩, huniq⟩ := hsel _ (mem_famVal.2 ⟨α, hα, rfl⟩)
  obtain ⟨n, rfl⟩ := (mem_CVal hS hG).1 hzx
  have hnames := trip_names hS ⟨hσ1, hσ2⟩ hα n
  -- `N ⊨ selF[C, C_α, g_{α,n}]`
  have e1 : val (GzOf S G) (coll S (trip hS σ hα n 1)).1 = CVal S G α :=
    val_coll_bigC hS hG hα
  have e2 : val (GzOf S G) (coll S (trip hS σ hα n 2)).1 = gVal S G (α, n) :=
    val_coll_gName hS hG (α, n) hα
  have hψ : selF.Realize (default : Empty → NOf S G) (fun k ↦ (⟨val (GzOf S G)
      (coll S (trip hS σ hα n k)).1, val_coll_mem_modelNOf (hnames k).1 (hnames k).2⟩ :
        NOf S G)) := by
    rw [realizeN_selF]
    refine ⟨?_, fun z' h1 h2 ↦ Subtype.ext ?_⟩
    · change val (GzOf S G) (coll S (trip hS σ hα n 2)).1 ∈ val (GzOf S G) (coll S σ).1
      rw [e2]
      exact hzC
    · change z'.1 = val (GzOf S G) (coll S (trip hS σ hα n 2)).1
      rw [e2]
      exact huniq _ ⟨e1 ▸ h1, h2⟩
  obtain ⟨p, hpG, hp⟩ := (truth_lemma hG selF _ hnames).1 hψ
  rw [trip_val] at hp
  obtain ⟨c, hc⟩ := mem_hsP.1 (Gp_P hG hpG)
  rw [← hc] at hp
  -- L3: cut to the stages `≤ α`
  obtain ⟨γ, hαγ, hγ⟩ := exists_succ_stage α
  have hNm : ∀ k, hsData.IsName ((![σ.1, bigC α, gName (α, n)] : Fin 3 → ZFSet.{0}) k) :=
    fun k ↦ congrFun (trip_val hS σ hα n) k ▸ (hnames k).1
  have hcut : hsData.Frc (code (c.restrictLT γ)) selF default ![σ.1, bigC α, gName (α, n)] := by
    refine frc_restrictLT (fun a ↦ a.elim) hNm (fun a ↦ a.elim) (fun k ↦ ?_) hp
    fin_cases k
    · exact (tailPerm_mono hαγ.le).trans hlow.tailPerm_le
    · change tailPerm γ ≤ hsData.sym (bigC α)
      rw [sym_bigC]
      exact le_top
    · exact (tailPerm_le_fix (e := {(α, n)}) (fun ℓ hℓ ↦ by
        rw [Set.mem_singleton_iff.1 hℓ]; exact hαγ)).trans (fix_le_sym_gName (α, n))
  set c' := c.restrictLT γ with hc'
  have hsupp : ∀ β ∈ c'.supp, β ≤ α := fun β hβ ↦ hγ β (HCond.supp_restrictLT_lt c γ β hβ)
  -- a fresh row `m`
  obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset (c'.rows α ∪ {n})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hm
  obtain ⟨hmc, hmn⟩ := hm
  set π : HPerm := single α (Equiv.swap n m) with hπdef
  have hπ : π ∈ stagePerm α := single_mem_stagePerm α _
  have hfix : hsData.actName π σ.1 = σ.1 :=
    (hsData.mem_sym π _).1 (hlow.stagePerm_le le_rfl hπ)
  -- F1 for `π`
  have hcP : code c' ∈ hsData.P := code_mem_hsP c'
  have hF1 := (hsData.frc_actName_iff π hcP selF (v := default)
    (xs := ![σ.1, bigC α, gName (α, n)]) (fun a ↦ a.elim) hNm).1 hcut
  have e3 : hsData.actName π ∘ (default : Empty → ZFSet.{0}) = default :=
    funext fun a ↦ a.elim
  have e4 : hsData.actName π ∘ ![σ.1, bigC α, gName (α, n)] =
      ![σ.1, bigC α, gName (α, m)] := by
    funext k
    fin_cases k
    · exact hfix
    · exact actName_bigC π α
    · change hsData.actName π (gName (α, n)) = gName (α, m)
      rw [actName_gName, smul_label', hπdef, single_apply_self, Equiv.swap_apply_left]
  rw [e3, e4, hsData_act, hact_code] at hF1
  -- the common extension `c' ∪ π c'`
  have hcomp : HCond.Compatible c' (π • c') :=
    HCond.compatible_smul_of_mem_stagePerm hπ hsupp fun n' hn' ↦ by
      rw [hπdef, single_apply_self]
      by_cases h1 : n' = n
      · right
        rw [h1, Equiv.swap_apply_left]
        exact hmc
      · left
        exact Equiv.swap_apply_of_ne_of_ne h1 (fun h ↦ hmc (h ▸ hn'))
  have hq1 := hsData.frc_mono hcP (code_mem_hsP _)
    (le_code_iff.2 (HCond.subset_union_left c' (π • c'))) selF default _ hcut
  have hq2 := hsData.frc_mono (code_mem_hsP _) (code_mem_hsP _)
    (le_code_iff.2 (HCond.subset_union_right hcomp)) selF default _ hF1
  exact not_frc_selF_two (Ne.symm hmn) _ hq1 hq2

/-- **`N ⊨ ∼choice`** for every generic `G` over a hull with `HSHull S`. -/
theorem NOf_not_choice (hS : HSHull S) (hG : IsGenericM S G) :
    NOf S G ⊨ ∼(choice Lset) := by
  rw [Sentence.realize_not]
  intro h
  have : SetStructure Lset (NOf S G) (fun a b ↦ a.1 ∈ b.1) := Lset.setStructureOf _
  have : Nonempty (NOf S G) := ⟨⟨_, omega_mem_modelNOf hG hS.omega_mem⟩⟩
  rw [realize_choice (r := fun a b : NOf S G ↦ a.1 ∈ b.1)] at h
  obtain ⟨C, hC⟩ := h ⟨famVal S G, famVal_mem_modelNOf hS hG⟩ ⟨fun x hx ↦ by
      obtain ⟨β, hβ, hxβ⟩ := mem_famVal.1 hx
      refine ⟨⟨gVal S G (β, 0), gVal_mem_modelNOf hS hG (ℓ := (β, 0)) hβ⟩, ?_⟩
      change gVal S G (β, 0) ∈ x.1
      rw [hxβ]
      exact (mem_CVal hS hG).2 ⟨0, rfl⟩,
    fun x x' hx hx' hne ⟨z, hz, hz'⟩ ↦ by
      obtain ⟨β, hβ, hxβ⟩ := mem_famVal.1 hx
      obtain ⟨γ, hγ, hxγ⟩ := mem_famVal.1 hx'
      have hβγ : β ≠ γ := fun e ↦ hne (Subtype.ext (by rw [hxβ, hxγ, e]))
      exact CVal_disjoint hS hG hβ hγ hβγ (hxβ ▸ hz) (hxγ ▸ hz')⟩
  refine no_choice_set hS hG ⟨C.1, C.2, fun x hx ↦ ?_⟩
  have hxN : x ∈ modelNOf S G :=
    isTransitive_modelNOf.mem_trans hx (famVal_mem_modelNOf hS hG)
  obtain ⟨z, hz, hz'⟩ := hC ⟨x, hxN⟩ hx
  exact ⟨z.1, hz, fun z' h' ↦ congrArg Subtype.val
    (hz' ⟨z', isTransitive_modelNOf.mem_trans h'.1 hxN⟩ h')⟩

/-- `N` is countable (the image of the countable collapsed hull). -/
theorem countable_modelNOf_hs (G : Set (Hull.Model S)) : {x | x ∈ modelNOf S G}.Countable := by
  have : {x | x ∈ modelNOf S G} = Set.range fun σ : {σ : Hull.Model S // IsNameM S σ ∧ HSM S σ} ↦
      val (GzOf S G) σ.1.1 := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_range, modelNOf, ZFSet.mem_range]
  rw [this]
  exact Set.countable_range _

end Main

/-! ### Milestone HM1 -/

/-- **Milestone HM1, concrete form.** For `N = modelNOf hsHull (genericG hsHull)` (the flat
one-step symmetric model built from the countable hull `hsHull`): `N` is a transitive countable
set containing `ω`, and its elements with real membership satisfy `ZF` and `¬choice`. -/
theorem hs_model_HM1_concrete :
    let N := modelNOf hsHull (genericG hsHull)
    N.IsTransitive ∧ ZFSet.omega ∈ N ∧ {x | x ∈ N}.Countable ∧
      NOf hsHull (genericG hsHull) ⊨ ZF Lset ∧
      NOf hsHull (genericG hsHull) ⊨ ∼(choice Lset) := by
  have hG := isGenericM_genericG hsHull
  exact ⟨isTransitive_modelNOf, omega_mem_modelNOf hG hsHull_spec.omega_mem,
    countable_modelNOf_hs _, NOf_ZF hG hsHull_spec.omega_mem, NOf_not_choice hsHull_spec hG⟩

/-- **Milestone HM1: a countable transitive model of ZF + ¬AC.** There is a transitive,
countable set `N ∋ ω` whose elements, with real membership (`setStr N`), satisfy every axiom of
`ZF Lset` and the negation of the choice sentence `choice Lset`. -/
theorem hs_model_HM1 : ∃ N : ZFSet.{0}, N.IsTransitive ∧ ZFSet.omega ∈ N ∧
    {x | x ∈ N}.Countable ∧
    (letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) ∧
    (letI := setStr N; {x // x ∈ N} ⊨ ∼(choice Lset)) :=
  ⟨_, hs_model_HM1_concrete⟩

/-- **ZF does not semantically imply AC** over transitive set models: not every transitive set
`N ∋ ω` whose elements (with real membership) satisfy `ZF Lset` satisfies `choice Lset`. -/
theorem zf_not_proves_choice_semantically : ¬ ∀ N : ZFSet.{0}, N.IsTransitive →
    ZFSet.omega ∈ N → (letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) →
      (letI := setStr N; {x // x ∈ N} ⊨ choice Lset) := by
  intro h
  obtain ⟨N, h1, h2, -, h4, h5⟩ := hs_model_HM1
  let := setStr N
  rw [Sentence.realize_not] at h5
  exact h5 (h N h1 h2 h4)

end OnbCohen.HS
