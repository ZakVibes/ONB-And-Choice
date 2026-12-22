import OnbCohen.Hilbert.AssemblyInstance
import OnbCohen.Hilbert.NModel
import OnbCohen.Cohen.NotCC

/-!
# Milestone M2 for Cohen's model (Stage 4, Push 30, part 1)

Design `stage4-design.md` §2 (M2), §10 D4/D5; audit O13 §6 item 3–4.

* `isONBN_of_completion` (any `N`): if `B_N ∈ N`, `B_N ⊆ X`, and `j '' B_N` is an orthonormal
  family of the completion whose closed span is everything, then `IsONBN N h B_N`
  (orthonormality via `inner_embed` + `embed_injective`; density by approximating the closed
  `ℂ`-span with Gaussian-rational combinations, `exists_gaussRat_approx`, `norm_sub_embed_sq`).
* `hasGaussRat_modelNOf`: every Gaussian-rational code is in Cohen's `N` (for `CohenHull4` hulls;
  they are check-name values fixed by the collapse).
* `cohen_onb_clause`: for `N = modelNOf cohenHull5 (genericG cohenHull5)`, every `h ∈ N` with
  `IsSigmaHilbN N h` has `B ∈ N` with `IsONBN N h B` (from Push 29's
  `cohen_exists_onb_concrete`, with `B_N = b^G ∩ X`, in `N` by Separation).
* **`cohen_model_M2_concrete`** and **`cohen_model_M2 : M2`**, all conjuncts at the same hull
  `cohenHull5` and the same generic `genericG cohenHull5` (design §9 C4).
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen

/-! ### From a basis of the completion to `IsONBN` (any `N`) -/

section General

variable {N h : ZFSet.{0}} (hh : IsIPS N h)

/-- Total version of `embed` (`0` off `X`). -/
noncomputable def embedT (x : ZFSet.{0}) : HilbCompletion N h hh :=
  open Classical in if hx : x ∈ ipsX h then embed hh ⟨x, hx⟩ else 0

theorem embedT_of_mem {x : ZFSet.{0}} (hx : x ∈ ipsX h) : embedT hh x = embed hh ⟨x, hx⟩ := by
  simp [embedT, hx]

/-- `j (Σ cᵢ bᵢ) = Σ decC cᵢ • j bᵢ` with the total embedding. -/
theorem embedT_linCombN (l : List (ZFSet.{0} × ZFSet.{0}))
    (hl : ∀ p ∈ l, p.1 ∈ CN N ∧ p.2 ∈ ipsX h) :
    embedT hh (linCombN h l) = (l.map fun p ↦ decC p.1 • embedT hh p.2).sum := by
  induction l with
  | nil =>
    simp only [linCombN, List.map_nil, List.sum_nil]
    rw [embedT_of_mem hh hh.vzero_mem, embed_vzero]
  | cons p rest ih =>
    have hp := hl p List.mem_cons_self
    have hrest := fun q hq ↦ hl q (List.mem_cons_of_mem p hq)
    simp only [linCombN, List.map_cons, List.sum_cons]
    rw [embedT_of_mem hh (hh.vadd_mem (hh.vsmul_mem hp.1 hp.2) (linCombN_mem hh rest hrest)),
      embed_vadd hh ⟨vsmul h p.1 p.2, hh.vsmul_mem hp.1 hp.2⟩
        ⟨linCombN h rest, linCombN_mem hh rest hrest⟩,
      embed_vsmul hh hp.1 ⟨p.2, hp.2⟩, ← embedT_of_mem hh (linCombN_mem hh rest hrest), ih hrest,
      embedT_of_mem hh hp.2]

/-- Lists of Gaussian-rational coefficients on `B_N`. -/
def GoodList (N B : ZFSet.{0}) (l : List (ZFSet.{0} × ZFSet.{0})) : Prop :=
  ∀ p ∈ l, p.1 ∈ CN N ∧ (∃ a b : ℚ, decC p.1 = (a : ℂ) + (b : ℂ) * Complex.I) ∧ p.2 ∈ B

/-- `v` is approximable by Gaussian-rational combinations of `B_N`. -/
def Approx (B : ZFSet.{0}) (v : HilbCompletion N h hh) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ l, GoodList N B l ∧ ‖v - embedT hh (linCombN h l)‖ < δ

variable {hh}

theorem approx_zero (B : ZFSet.{0}) : Approx hh B 0 := by
  intro δ hδ
  refine ⟨[], fun _ hp ↦ absurd hp List.not_mem_nil, ?_⟩
  rw [linCombN, embedT_of_mem hh hh.vzero_mem, embed_vzero, sub_zero, norm_zero]
  exact hδ

theorem approx_add {B : ZFSet.{0}} (hsub : B ⊆ ipsX h) {u v : HilbCompletion N h hh}
    (hu : Approx hh B u) (hv : Approx hh B v) : Approx hh B (u + v) := by
  intro δ hδ
  obtain ⟨l₁, hl₁, h₁⟩ := hu (δ / 2) (by linarith)
  obtain ⟨l₂, hl₂, h₂⟩ := hv (δ / 2) (by linarith)
  have hgood : GoodList N B (l₁ ++ l₂) := fun p hp ↦ (List.mem_append.1 hp).elim (hl₁ p) (hl₂ p)
  refine ⟨l₁ ++ l₂, hgood, ?_⟩
  have hX : ∀ (l : List (ZFSet.{0} × ZFSet.{0})), GoodList N B l →
      ∀ p ∈ l, p.1 ∈ CN N ∧ p.2 ∈ ipsX h :=
    fun l hl p hp ↦ ⟨(hl p hp).1, hsub (hl p hp).2.2⟩
  rw [embedT_linCombN hh _ (hX _ hgood), List.map_append, List.sum_append,
    ← embedT_linCombN hh _ (hX _ hl₁), ← embedT_linCombN hh _ (hX _ hl₂)]
  calc ‖u + v - (embedT hh (linCombN h l₁) + embedT hh (linCombN h l₂))‖
      = ‖(u - embedT hh (linCombN h l₁)) + (v - embedT hh (linCombN h l₂))‖ := by
        congr 1; abel
    _ ≤ ‖u - embedT hh (linCombN h l₁)‖ + ‖v - embedT hh (linCombN h l₂)‖ := norm_add_le _ _
    _ < δ / 2 + δ / 2 := add_lt_add h₁ h₂
    _ = δ := add_halves δ

theorem approx_smul_gen {B : ZFSet.{0}} (c : ℂ) {y : ZFSet.{0}} (hyB : y ∈ B)
    (hy : y ∈ ipsX h) : Approx hh B (c • embed hh ⟨y, hy⟩) := by
  intro δ hδ
  have hden : (0 : ℝ) < ‖embed hh ⟨y, hy⟩‖ + 1 := by positivity
  obtain ⟨a, b, hab⟩ := exists_gaussRat_approx c (div_pos hδ hden)
  have hc := hh.has_gaussRat.mem_CN a b
  refine ⟨[(cpxRatCut a b, y)], ?_, ?_⟩
  · intro p hp
    rw [List.mem_singleton] at hp
    subst hp
    exact ⟨hc, ⟨a, b, decC_cpxRatCut a b⟩, hyB⟩
  · rw [embedT_linCombN hh _ (fun p hp ↦ by
        rw [List.mem_singleton] at hp; subst hp; exact ⟨hc, hy⟩)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      decC_cpxRatCut]
    rw [embedT_of_mem hh hy, ← sub_smul, norm_smul]
    calc ‖c - ((a : ℂ) + (b : ℂ) * Complex.I)‖ * ‖embed hh ⟨y, hy⟩‖
        ≤ ‖c - ((a : ℂ) + (b : ℂ) * Complex.I)‖ * (‖embed hh ⟨y, hy⟩‖ + 1) := by
          gcongr; linarith
      _ < δ / (‖embed hh ⟨y, hy⟩‖ + 1) * (‖embed hh ⟨y, hy⟩‖ + 1) :=
          mul_lt_mul_of_pos_right hab hden
      _ = δ := div_mul_cancel₀ _ (ne_of_gt hden)

variable (hh) in
/-- **From a basis of the completion to `IsONBN`.** If `B_N ∈ N`, `B_N ⊆ X`, and the image
`j '' B_N` is orthonormal in the completion with closed span `⊤`, then `B_N` is an orthonormal
basis of `h` in `N` in the sense of `IsONBN`. -/
theorem isONBN_of_completion {BN : ZFSet.{0}} (hBN : BN ∈ N) (hsub : BN ⊆ ipsX h)
    (horth : Orthonormal ℂ (Subtype.val :
      (embed hh '' {y : Vec h | y.1 ∈ BN}) → HilbCompletion N h hh))
    (hspan : (Submodule.span ℂ (embed hh '' {y : Vec h | y.1 ∈ BN})).topologicalClosure = ⊤) :
    IsONBN N h BN where
  mem_N := hBN
  subset_X := hsub
  orthonormal := by
    classical
    intro b hb b' hb'
    have hi : embed hh ⟨b, hsub hb⟩ ∈ embed hh '' {y : Vec h | y.1 ∈ BN} := ⟨_, hb, rfl⟩
    have hi' : embed hh ⟨b', hsub hb'⟩ ∈ embed hh '' {y : Vec h | y.1 ∈ BN} := ⟨_, hb', rfl⟩
    have := (orthonormal_iff_ite.1 horth) ⟨_, hi⟩ ⟨_, hi'⟩
    simp only [inner_embed] at this
    rw [this]
    by_cases hbb : b = b'
    · subst hbb; simp
    · rw [ite_eq_right hbb, ite_eq_right]
      intro heq
      exact hbb (congrArg Subtype.val (embed_injective hh (congrArg Subtype.val heq)))
  dense_span := by
    intro x hx ε hε
    have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
    -- every vector of the span is approximable
    have hspanA : ∀ v ∈ Submodule.span ℂ (embed hh '' {y : Vec h | y.1 ∈ BN}),
        ∀ c : ℂ, Approx hh BN (c • v) := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨y, hy, rfl⟩ := hv
        intro c
        exact approx_smul_gen c hy y.2
      | zero => intro c; rw [smul_zero]; exact approx_zero BN
      | add u v _ _ hu hv =>
        intro c; rw [smul_add]; exact approx_add hsub (hu c) (hv c)
      | smul a v _ hv =>
        intro c; rw [smul_smul]; exact hv (c * a)
    have hcl : embed hh ⟨x, hx⟩ ∈
        closure (Submodule.span ℂ (embed hh '' {y : Vec h | y.1 ∈ BN}) : Set _) := by
      rw [← Submodule.topologicalClosure_coe, hspan]
      exact Submodule.mem_top
    obtain ⟨v, hv, hdv⟩ := Metric.mem_closure_iff.1 hcl ((ε : ℝ) / 2) (by linarith)
    obtain ⟨l, hl, hlv⟩ := hspanA v hv 1 ((ε : ℝ) / 2) (by linarith)
    rw [one_smul] at hlv
    have hlX : ∀ p ∈ l, p.1 ∈ CN N ∧ p.2 ∈ ipsX h :=
      fun p hp ↦ ⟨(hl p hp).1, hsub (hl p hp).2.2⟩
    refine ⟨l, hl, ?_⟩
    have hmem := linCombN_mem hh l hlX
    rw [embedT_of_mem hh hmem] at hlv
    rw [dist_eq_norm] at hdv
    have htot : ‖embed hh ⟨x, hx⟩ - embed hh ⟨linCombN h l, hmem⟩‖ < (ε : ℝ) := by
      calc ‖embed hh ⟨x, hx⟩ - embed hh ⟨linCombN h l, hmem⟩‖
          = ‖(embed hh ⟨x, hx⟩ - v) + (v - embed hh ⟨linCombN h l, hmem⟩)‖ := by
            congr 1; abel
        _ ≤ ‖embed hh ⟨x, hx⟩ - v‖ + ‖v - embed hh ⟨linCombN h l, hmem⟩‖ := norm_add_le _ _
        _ < (ε : ℝ) / 2 + (ε : ℝ) / 2 := add_lt_add hdv hlv
        _ = (ε : ℝ) := add_halves _
    rw [← norm_sub_embed_sq hh ⟨x, hx⟩ ⟨linCombN h l, hmem⟩]
    nlinarith [norm_nonneg (embed hh ⟨x, hx⟩ - embed hh ⟨linCombN h l, hmem⟩)]

end General

/-! ### Cohen's `N`: Gaussian rationals, intersections -/

section Cohen

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- The parameter codes `ratZ q`, `ratCut q`, `cpxRatCut a b` (`StmtParams`) lie in Cohen's `N`:
each is the value of its own check name, as the collapse fixes it. -/
theorem mem_modelNOf_of_stmtParams (hS : CohenHull4 S) (hG : IsGenericM S G) {z : ZFSet.{0}}
    (hz : z ∈ StmtParams) : z ∈ modelNOf S G := by
  have hzS := stmtParams_subset_hull S hS.ratCut_mem z hz
  have h := val_coll_mem_modelNOf (G := G) (τ := ⟨cohenData.chk z, chk_mem_hull S hzS⟩)
    (cohenData.isName_check z) (cohenData.hs_check z)
  have h2 : (coll S ⟨z, hzS⟩).1 = z := collapse_stmtParams S hS.ratCut_mem z hz
  rwa [val_coll_chkOf hG ⟨z, hzS⟩, h2] at h

/-- **`HasGaussRat N`** for Cohen's `N` (any `CohenHull4` hull, any generic `G`). -/
theorem hasGaussRat_modelNOf (hS : CohenHull4 S) (hG : IsGenericM S G) :
    HasGaussRat (modelNOf S G) := by
  intro a b
  have hmem : cpxRatCut a b ∈ modelNOf S G :=
    mem_modelNOf_of_stmtParams hS hG (Or.inr ⟨(a, b), rfl⟩)
  rw [cpxRatCut_eq_cpxCut] at hmem ⊢
  exact isCpx_cpxCut isTransitive_modelNOf hmem

/-- `x ∩ y ∈ N` (as `x.sep (· ∈ y)`) for `x, y ∈ N` (Separation in `N`). -/
theorem sep_mem_mem_modelNOf (hG : IsGenericM S G) {x y : ZFSet.{0}} (hx : x ∈ modelNOf S G)
    (hy : y ∈ modelNOf S G) : x.sep (· ∈ y) ∈ modelNOf S G := by
  have hR : NDef (ps0 (S := S) (G := G)) 2 fun v ↦ v 0 ∈ v 1 := by
    simpa using NDef.mem ps0 (k := 2) (.inr 0) (.inr 1)
  have := sep_mem_N hG hR ![y] (fun i ↦ by fin_cases i; exact hy) hx
  simpa using this

end Cohen

/-! ### The ONB clause and Milestone M2 -/

/-- **The ONB clause of M2 for Cohen's `N`.** For `N = modelNOf cohenHull5 (genericG cohenHull5)`,
every `h ∈ N` with `IsSigmaHilbN N h` has an orthonormal basis `B ∈ N` in the sense of `IsONBN`:
`B = b^G ∩ X` for the HS name `b` of Push 29's basis (`cohen_exists_onb_concrete`). -/
theorem cohen_onb_clause :
    ∀ h ∈ modelNOf cohenHull5 (genericG cohenHull5),
      IsSigmaHilbN (modelNOf cohenHull5 (genericG cohenHull5)) h →
      ∃ B ∈ modelNOf cohenHull5 (genericG cohenHull5),
        IsONBN (modelNOf cohenHull5 (genericG cohenHull5)) h B := by
  intro h _ hσ
  have hG := isGenericM_genericG cohenHull5
  set hh := hσ.isIPS
  obtain ⟨B, -, horth, hspan, b, hb, hbv⟩ := cohen_exists_onb_concrete hσ
  set F := valOf cohenHull5 (genericG cohenHull5) b
  have hF : F ∈ modelNOf cohenHull5 (genericG cohenHull5) := valOf_mem_N_of_hsin hb
  have hBN := sep_mem_mem_modelNOf hG hF (hh.ipsX_mem_N isTransitive_modelNOf)
  have hsub : F.sep (· ∈ ipsX h) ⊆ ipsX h := fun z hz ↦ (ZFSet.mem_sep.1 hz).2
  have himg : embed hh '' {y : Vec h | y.1 ∈ F.sep (· ∈ ipsX h)} = B := by
    rw [← hbv, svalS_of_mem hh hb.1, svalOf]
    congr 1
    ext y
    simp only [Set.mem_ofPred_eq, ZFSet.mem_sep]
    exact ⟨fun h ↦ h.1, fun h' ↦ ⟨h', y.2⟩⟩
  refine ⟨_, hBN, isONBN_of_completion hh hBN hsub ?_ ?_⟩
  · rw [himg]; exact horth
  · rw [himg]; exact hspan

/-- **Milestone M2, concrete form.** For Cohen's model
`N = modelNOf cohenHull5 (genericG cohenHull5)` (one hull, one generic for every clause): `N` is
transitive, countable, contains `ω`, satisfies `ZF` and `¬CC` (real membership), contains every
Gaussian-rational code, and every σ-complete inner product space `h ∈ N` has an orthonormal basis
`B ∈ N` (shallow predicates `IsSigmaHilbN`, `IsONBN`). -/
theorem cohen_model_M2_concrete :
    let N := modelNOf cohenHull5 (genericG cohenHull5)
    N.IsTransitive ∧ ZFSet.omega ∈ N ∧ {x | x ∈ N}.Countable ∧
      NOf cohenHull5 (genericG cohenHull5) ⊨ ZF Lset ∧
      NOf cohenHull5 (genericG cohenHull5) ⊨ ∼(CC Lset) ∧ HasGaussRat N ∧
      ∀ h ∈ N, IsSigmaHilbN N h → ∃ B ∈ N, IsONBN N h B := by
  have hG := isGenericM_genericG cohenHull5
  exact ⟨isTransitive_modelNOf, omega_mem_modelNOf hG cohenHull5_spec.omega_mem,
    countable_modelNOf _, NOf_ZF hG cohenHull5_spec.omega_mem,
    NOf_not_CC cohenHull5_spec.toCohenHull2 hG,
    hasGaussRat_modelNOf cohenHull5_spec.toCohenHull4 hG, cohen_onb_clause⟩

/-- **Milestone M2** (`def M2`, `Predicates.lean`), witnessed by Cohen's model
`modelNOf cohenHull5 (genericG cohenHull5)`.

*What this says.* There is a countable transitive set `N ∋ ω` which, with real membership, is a
model of `ZF` in which countable choice fails (`∼CC`), contains all Gaussian-rational codes, and in
which every σ-complete complex inner product space `h ∈ N` (shallow predicate `IsSigmaHilbN`) has
an orthonormal basis `B ∈ N` (shallow predicate `IsONBN`: orthonormal, `ℚ(i)`-span dense).

*What it does not say.* `IsSigmaHilbN` and `IsONBN` are `N`-relativised Lean predicates, not a
first-order sentence of `Lset`. The formal non-derivability `ZF + ONBσ ⊬ CC` for a deep sentence
`ONBσ` needs its shallow twin (Milestone M3, design §7 A12). Non-vacuity checks of the ONB clause
in this very `N` are in `CpxNonvacuous.lean` (`cohen_M2_nonvacuous_trivial`; the `ℂ^N` version
`cohen_M2_nonvacuous_of_cpxClosed` still assumes `CpxClosed N` and `cpxIPS N ∈ N`). -/
theorem cohen_model_M2 : M2 :=
  ⟨_, cohen_model_M2_concrete⟩

end OnbCohen.Hilbert
