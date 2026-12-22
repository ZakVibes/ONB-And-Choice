import OnbCohen.Hilbert.Templates

/-!
# Tuple names, `tmplAct`, `evDot`, and Lemma ev(a) (Stage 4, Push 28a, part 2)

Hull-level construction of the tuple names, the template action `ι · τ`, and the evaluation name
`evDot`, proving Lemma ev(a) (`onb-cohen.tex` §"Supports and levels", Lemma ev(a);
`stage4-design.md` §4 and §7 A1/A10/A11).

## Design choices
* **Index representation**: injections `ι : Fin k → ℕ` (`InjIdx k` from `Cohen/Family.lean`),
  so the canonical tuple name `tupName ι` is literally `injName k ι`, reusing `actName_injName`,
  `fx_injName`, `val_injName`, and `CohenHull2.injName_mem`.
* **Hull membership (`evDot_mem_hull`)**: proved **without** modifying `ForcingLang.lean` or
  `cohenData`, using `evPairName (π ∘ Fin.val) τ = actName π (evBasePair k τ)` and defining
  `idTup k` and `evSet ρ` by elementary `Lset.sum (Lfrc cohenData)`-formulas using only the
  existing symbols `P`, `chk`, `isName`, `hs`, `nrkLt`, `stab`, `actR`.

## Main results
* `tmplAct`, `tmplAct_eq_actName`, `actName_tmplAct`, `tmplAct_mem_hull_iff`,
  `fix_image_le_sym_tmplAct`.
* **Lemma ev(a)**: `isName_evDot`, `sym_evDot` (`sym = ⊤`), `hs_evDot`, `evDot_mem_hull`,
  `hsin_evDot`.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen Named CohenAct

/-! ### Tuple names and template action `ι · τ` -/

section TmplAct

/-- Canonical name of the tuple `(a_{ι 0}, …, a_{ι (k-1)})` as a function on `natZ k`, reusing
`Cohen/Family.lean`'s `injName`. -/
noncomputable abbrev tupName {k : ℕ} (ι : Fin k → ℕ) : ZFSet.{0} := injName k ι

/-- The identity tuple name `tupName (0, …, k - 1)`. -/
noncomputable abbrev idTup (k : ℕ) : ZFSet.{0} := injName k fun i : Fin k ↦ i.1

/-- Every injection `ι : Fin k → ℕ` extends to a permutation `π : Perm ℕ` (via
`exists_perm_fix_extend` with `K = ∅`). -/
theorem exists_perm_extend {k : ℕ} {ι : Fin k → ℕ} (hι : Function.Injective ι) :
    ∃ π : Perm ℕ, ∀ i : Fin k, π i.1 = ι i := by
  let f : ℕ → ℕ := fun n ↦ if h : n < k then ι ⟨n, h⟩ else 0
  have hf : Set.InjOn f (Finset.range k) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    simp only [f, ha, hb, ↓reduceDIte] at hab
    exact congrArg Fin.val (hι hab)
  obtain ⟨π, -, hπ⟩ := exists_perm_fix_extend ∅ (Finset.range k) f hf
    (fun _ _ ↦ Finset.notMem_empty _) (fun _ _ ↦ Finset.notMem_empty _)
  refine ⟨π, fun i ↦ ?_⟩
  have := hπ i.1 (Finset.mem_range.2 i.isLt)
  simpa only [f, i.isLt, ↓reduceDIte] using this

/-- Every injection `ι : Fin k → ℕ` extends to a permutation in `GrS S` (when `CohenHull3 S`). -/
theorem exists_perm_extend_mem_GrS
    {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} (hS : CohenHull3 S)
    {k : ℕ} {ι : Fin k → ℕ} (hι : Function.Injective ι) :
    ∃ π ∈ GrS S, ∀ i : Fin k, π i.1 = ι i := by
  let f : ℕ → ℕ := fun n ↦ if h : n < k then ι ⟨n, h⟩ else 0
  have hf : Set.InjOn f (Finset.range k) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    simp only [f, ha, hb, ↓reduceDIte] at hab
    exact congrArg Fin.val (hι hab)
  obtain ⟨π, -, hπG, hπ⟩ := exists_perm_fix_mem_of_swap (swap_mem_GrS hS) ∅ (Finset.range k) f hf
    (fun _ _ ↦ Finset.notMem_empty _) (fun _ _ ↦ Finset.notMem_empty _)
  refine ⟨π, hπG, fun i ↦ ?_⟩
  have := hπ i.1 (Finset.mem_range.2 i.isLt)
  simpa only [f, i.isLt, ↓reduceDIte] using this

/-- A chosen permutation extending an injection `ι : Fin k → ℕ`. -/
noncomputable def extendInj {k : ℕ} (ι : Fin k → ℕ) (hι : Function.Injective ι) : Perm ℕ :=
  (exists_perm_extend hι).choose

theorem extendInj_apply {k : ℕ} {ι : Fin k → ℕ} (hι : Function.Injective ι) (i : Fin k) :
    extendInj ι hι i.1 = ι i :=
  (exists_perm_extend hι).choose_spec i

/-- **Action of an injection on a template**: `ι · τ := actName π τ` for any permutation `π ⊇ ι`.
Independent of the choice of `π` for `τ ∈ tmplSet k ρ` (`tmplAct_eq_actName`). -/
noncomputable def tmplAct {k : ℕ} (ι : Fin k → ℕ) (hι : Function.Injective ι)
    (τ : ZFSet.{0}) : ZFSet.{0} :=
  cohenData.actName (extendInj ι hι) τ

/-- **Independence of `π`**: for `τ ∈ tmplSet k ρ` and any `π : Perm ℕ` extending `ι`,
`tmplAct ι hι τ = actName π τ`. -/
theorem tmplAct_eq_actName {k : ℕ} {ι : Fin k → ℕ} {hι : Function.Injective ι}
    {ρ τ : ZFSet.{0}} (hτ : τ ∈ tmplSet k ρ) {π : Perm ℕ} (hπ : ∀ i : Fin k, π i.1 = ι i) :
    tmplAct ι hι τ = cohenData.actName π τ := by
  have hdiff : π⁻¹ * extendInj ι hι ∈ fix (Finset.range k) := by
    intro n hn
    have hnk : n < k := Finset.mem_range.1 hn
    rw [Perm.mul_apply, extendInj_apply hι ⟨n, hnk⟩, ← hπ ⟨n, hnk⟩, perm_inv_apply]
  have hfix : cohenData.actName (π⁻¹ * extendInj ι hι) τ = τ :=
    (cohenData.mem_sym _ _).1 (fix_le_sym_of_mem_tmplSet hτ hdiff)
  rw [tmplAct, ← mul_inv_cancel_left π (extendInj ι hι), cohenData.mul_actName, hfix]

theorem isName_tmplAct {k : ℕ} {ι : Fin k → ℕ} (hι : Function.Injective ι) {ρ τ : ZFSet.{0}}
    (hτ : τ ∈ tmplSet k ρ) : cohenData.IsName (tmplAct ι hι τ) :=
  cohenData.isName_actName _ (isName_of_mem_tmplSet hτ)

theorem hs_tmplAct {k : ℕ} {ι : Fin k → ℕ} (hι : Function.Injective ι) {ρ τ : ZFSet.{0}}
    (hτ : τ ∈ tmplSet k ρ) : cohenData.HS (tmplAct ι hι τ) :=
  cohenData.hs_actName _ (hs_of_mem_tmplSet hτ)

theorem nrk_tmplAct {k : ℕ} (ι : Fin k → ℕ) (hι : Function.Injective ι) (τ : ZFSet.{0}) :
    nrk (tmplAct ι hι τ) = nrk τ :=
  cohenData.nrk_actName _ τ

theorem tmplAct_mem_resv {k : ℕ} {ι : Fin k → ℕ} (hι : Function.Injective ι) {ρ τ : ZFSet.{0}}
    (hτ : τ ∈ tmplSet k ρ) : tmplAct ι hι τ ∈ cohenData.resv ρ :=
  (actName_mem_resv_iff _).2 (mem_resv_of_mem_tmplSet hτ)

/-- Equivariance: `σ • (ι · τ) = (σ ∘ ι) · τ` for `τ ∈ tmplSet k ρ`. -/
theorem actName_tmplAct (σ : Perm ℕ) {k : ℕ} {ι : Fin k → ℕ} (hι : Function.Injective ι)
    {ρ τ : ZFSet.{0}} (hτ : τ ∈ tmplSet k ρ) :
    cohenData.actName σ (tmplAct ι hι τ) = tmplAct (σ ∘ ι) (σ.injective.comp hι) τ := by
  rw [tmplAct, ← cohenData.mul_actName]
  exact (tmplAct_eq_actName hτ fun i ↦ by
    simp [Perm.mul_apply, extendInj_apply hι i]).symm

/-- For `τ ∈ tmplSet k ρ`, `tmplAct ι hι τ ∈ S ↔ τ ∈ S` (when `CohenHull3 S`). -/
theorem tmplAct_mem_hull_iff
    {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} (hS : CohenHull3 S)
    {k : ℕ} {ι : Fin k → ℕ} (hι : Function.Injective ι) {ρ τ : ZFSet.{0}}
    (hτ : τ ∈ tmplSet k ρ) : tmplAct ι hι τ ∈ S ↔ τ ∈ S := by
  obtain ⟨π, hπG, hπ⟩ := exists_perm_extend_mem_GrS hS hι
  rw [tmplAct_eq_actName hτ hπ]
  constructor
  · intro h
    have h1 := actName_mem_hull_of_mem_GrS ((GrS S).inv_mem hπG) h
    rwa [cohenData.inv_actName_actName] at h1
  · exact actName_mem_hull_of_mem_GrS hπG

/-- `fix (image ι)` literally fixes `ι · τ` for `τ ∈ tmplSet k ρ`. -/
theorem fix_image_le_sym_tmplAct {k : ℕ} {ι : Fin k → ℕ} (hι : Function.Injective ι)
    {ρ τ : ZFSet.{0}} (hτ : τ ∈ tmplSet k ρ) :
    fix (Finset.univ.image ι) ≤ cohenData.sym (tmplAct ι hι τ) := by
  let π := extendInj ι hι
  intro α hα
  rw [SymForcingData.mem_sym, tmplAct]
  have hconj : π⁻¹ * α * π ∈ fix (Finset.range k) := by
    intro n hn
    have hnk : n < k := Finset.mem_range.1 hn
    have hπn : π n = ι ⟨n, hnk⟩ := extendInj_apply hι ⟨n, hnk⟩
    have hαn : α (π n) = π n := hα (π n) (hπn ▸ Finset.mem_image_of_mem ι (Finset.mem_univ _))
    simp [Perm.mul_apply, hαn]
  have hfix : cohenData.actName (π⁻¹ * α * π) τ = τ :=
    (cohenData.mem_sym _ _).1 (fix_le_sym_of_mem_tmplSet hτ hconj)
  calc cohenData.actName α (cohenData.actName π τ)
      = cohenData.actName (π * (π⁻¹ * α * π)) τ := by
        rw [← cohenData.mul_actName, ← mul_assoc, mul_inv_cancel_left]
    _ = cohenData.actName π (cohenData.actName (π⁻¹ * α * π) τ) := cohenData.mul_actName _ _ _
    _ = cohenData.actName π τ := by rw [hfix]

end TmplAct

/-! ### The evaluation name `evDot` and Lemma ev(a) -/

section EvDot

/-- A single pair name `op(op(tupName ι, chk τ), ι · τ)` in `evSet`. -/
noncomputable def evPairName {k : ℕ} (ι : Fin k → ℕ) (hι : Function.Injective ι)
    (τ : ZFSet.{0}) : ZFSet.{0} :=
  pairName cohenData (pairName cohenData (tupName ι) (cohenData.chk τ)) (tmplAct ι hι τ)

/-- The base pair name `op(op(idTup k, chk τ), τ)` whose `Perm ℕ`-orbit gives the `k, τ` entries
of `evSet`. -/
noncomputable def evBasePair (k : ℕ) (τ : ZFSet.{0}) : ZFSet.{0} :=
  pairName cohenData (pairName cohenData (idTup k) (cohenData.chk τ)) τ

/-- Acting by `π` on `evBasePair k τ` produces `evPairName (π ∘ Fin.val) τ`. -/
theorem actName_evBasePair (π : Perm ℕ) {k : ℕ} {ρ τ : ZFSet.{0}} (hτ : τ ∈ tmplSet k ρ) :
    cohenData.actName π (evBasePair k τ) =
      evPairName (fun i : Fin k ↦ π i.1) (π.injective.comp Fin.val_injective) τ := by
  rw [evBasePair, evPairName, actName_pairName, actName_pairName, actName_injName,
    cohenData.actName_check]
  congr 1
  exact (tmplAct_eq_actName hτ fun _ ↦ rfl).symm

/-- The domain set of `evDot ρ`: `{op(op(tupName ι, chk τ), ι · τ) : k, ι injective, τ ∈ T_k}`. -/
noncomputable def evSet (ρ : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.range fun x : (Σ k : ℕ, InjIdx k × {τ : ZFSet.{0} // τ ∈ tmplSet k ρ}) ↦
    evPairName x.2.1.1 x.2.1.2 x.2.2.1

/-- **The evaluation name `evDot ρ`** = `oneName (evSet ρ)`. -/
noncomputable def evDot (ρ : ZFSet.{0}) : ZFSet.{0} := cohenData.oneName (evSet ρ)

theorem mem_evSet {ρ z : ZFSet.{0}} :
    z ∈ evSet ρ ↔ ∃ (k : ℕ) (ι : InjIdx k) (τ : ZFSet.{0}),
      τ ∈ tmplSet k ρ ∧ z = evPairName ι.1 ι.2 τ := by
  rw [evSet, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨k, ι, ⟨τ, hτ⟩⟩, rfl⟩
    exact ⟨k, ι, τ, hτ, rfl⟩
  · rintro ⟨k, ι, τ, hτ, rfl⟩
    exact ⟨⟨k, ι, ⟨τ, hτ⟩⟩, rfl⟩

/-- Orbit characterization of `evSet ρ`: its elements are exactly `actName π (evBasePair k τ)`
for `k : ℕ`, `τ ∈ tmplSet k ρ`, `π : Perm ℕ`. -/
theorem mem_evSet_iff_orbit {ρ z : ZFSet.{0}} :
    z ∈ evSet ρ ↔ ∃ (k : ℕ) (τ : ZFSet.{0}), τ ∈ tmplSet k ρ ∧
      ∃ π : Perm ℕ, z = cohenData.actName π (evBasePair k τ) := by
  rw [mem_evSet]
  constructor
  · rintro ⟨k, ι, τ, hτ, rfl⟩
    obtain ⟨π, hπ⟩ := exists_perm_extend ι.2
    refine ⟨k, τ, hτ, π, ?_⟩
    rw [actName_evBasePair π hτ]
    have hfun : (fun i : Fin k ↦ π i.1) = ι.1 := funext hπ
    rw [evPairName, evPairName, tmplAct_eq_actName hτ hπ, tmplAct_eq_actName hτ fun _ ↦ rfl]
    simp [hfun]
  · rintro ⟨k, τ, hτ, π, rfl⟩
    exact ⟨k, ⟨fun i ↦ π i.1, π.injective.comp Fin.val_injective⟩, τ, hτ, actName_evBasePair π hτ⟩

/-- **Lemma ev(a), part 1**: `evDot ρ` is a forcing name. -/
theorem isName_evDot (ρ : ZFSet.{0}) : cohenData.IsName (evDot ρ) :=
  isName_oneName fun _ h ↦ by
    obtain ⟨k, ι, τ, hτ, rfl⟩ := mem_evSet.1 h
    exact isName_pairName (isName_pairName (isName_injName k ι.1) (cohenData.isName_check τ))
      (isName_tmplAct ι.2 hτ)

theorem actName_mem_evSet (π : Perm ℕ) {ρ z : ZFSet.{0}} (hz : z ∈ evSet ρ) :
    cohenData.actName π z ∈ evSet ρ := by
  obtain ⟨k, τ, hτ, σ, rfl⟩ := mem_evSet_iff_orbit.1 hz
  rw [← cohenData.mul_actName]
  exact mem_evSet_iff_orbit.2 ⟨k, τ, hτ, π * σ, rfl⟩

/-- **Lemma ev(a), part 2**: `evDot ρ` is literally fixed by every permutation (`sym = ⊤`). -/
theorem sym_evDot (ρ : ZFSet.{0}) : cohenData.sym (evDot ρ) = ⊤ :=
  top_unique (le_sym_oneName ⊤ fun π _ _ hz ↦ actName_mem_evSet π hz)

/-- **Lemma ev(a), part 3**: `evDot ρ` is hereditarily symmetric. -/
theorem hs_evDot (ρ : ZFSet.{0}) : cohenData.HS (evDot ρ) :=
  hs_oneName (fun _ h ↦ by
    obtain ⟨k, ι, τ, hτ, rfl⟩ := mem_evSet.1 h
    exact hs_pairName (hs_pairName (hs_injName k ι.1) (cohenData.hs_check τ))
      (hs_tmplAct ι.2 hτ)) ⊤ cohenData.top_mem fun π _ _ hz ↦ actName_mem_evSet π hz

/-! #### Hull membership `evDot ρ ∈ S` (without adding symbols to `Lfrc`) -/

private def chkAt (D : SymForcingData (Perm ℕ)) (x y : String) :
    (Lset.sum (Lfrc D)).Formula String :=
  Relations.formula₂ (Sum.inr D.rChk) (Term.var x) (Term.var y)

@[simp]
private theorem realize_chkAt (x y : String) (v : String → ZFSet.{0}) :
    (chkAt cohenData x y).Realize v ↔ v y = cohenData.chk (v x) := by
  simp [chkAt, Formula.Realize, Relations.formula₂, Relations.formula, Relations.boundedFormula,
    BoundedFormula.Realize]

/-- `z = cohenData.oneName {a, b}` (with `v o = cohenData.one`); binds `"_p1"`, `"_u"`, `"_w"`. -/
private noncomputable def isOneNamePairF (o z a b : String) :
    (Lset.sum (Lfrc cohenData)).Formula String :=
  allF "_p1" ((memF "_p1" z).iff (Hull.isPairF "_p1" a o ⊔ Hull.isPairF "_p1" b o))

private theorem realize_isOneNamePairF {o z a b : String}
    (ho : o ≠ "_p1" ∧ o ≠ "_u" ∧ o ≠ "_w") (hz : z ≠ "_p1")
    (ha : a ≠ "_p1" ∧ a ≠ "_u" ∧ a ≠ "_w") (hb : b ≠ "_p1" ∧ b ≠ "_u" ∧ b ≠ "_w")
    {v : String → ZFSet.{0}} (hvo : v o = cohenData.one) :
    (isOneNamePairF o z a b).Realize v ↔ v z = cohenData.oneName {v a, v b} := by
  simp only [isOneNamePairF, realize_allF, Formula.realize_iff, Formula.realize_sup, realize_memF,
    Hull.realize_isPairF (L' := Lfrc cohenData) (z := "_p1") (a := a) (b := o)
      (by decide) ha.2 ho.2,
    Hull.realize_isPairF (L' := Lfrc cohenData) (z := "_p1") (a := b) (b := o)
      (by decide) hb.2 ho.2,
    Function.update_self, Function.update_of_ne ho.1, Function.update_of_ne hz,
    Function.update_of_ne ha.1, Function.update_of_ne hb.1, hvo]
  rw [oneName_pairSet_eq, ZFSet.ext_iff]
  simp

/-- `z = pairName cohenData a b` (with `v o = cohenData.one`); binds `"_q1"`, `"_q2"`, `"_p1"`,
`"_u"`, `"_w"`. -/
private noncomputable def isPairNameF (o z a b : String) :
    (Lset.sum (Lfrc cohenData)).Formula String :=
  exF "_q1" (exF "_q2" (isOneNamePairF o "_q1" a a ⊓
    (isOneNamePairF o "_q2" a b ⊓ isOneNamePairF o z "_q1" "_q2")))

private theorem realize_isPairNameF {o z a b : String}
    (ho : o ≠ "_q1" ∧ o ≠ "_q2" ∧ o ≠ "_p1" ∧ o ≠ "_u" ∧ o ≠ "_w")
    (hz : z ≠ "_q1" ∧ z ≠ "_q2" ∧ z ≠ "_p1")
    (ha : a ≠ "_q1" ∧ a ≠ "_q2" ∧ a ≠ "_p1" ∧ a ≠ "_u" ∧ a ≠ "_w")
    (hb : b ≠ "_q1" ∧ b ≠ "_q2" ∧ b ≠ "_p1" ∧ b ≠ "_u" ∧ b ≠ "_w")
    {v : String → ZFSet.{0}} (hvo : v o = cohenData.one) :
    (isPairNameF o z a b).Realize v ↔ v z = pairName cohenData (v a) (v b) := by
  simp only [isPairNameF, realize_exF, Formula.realize_inf]
  have h1 : ∀ q1 q2 : ZFSet.{0},
      (isOneNamePairF o "_q1" a a).Realize (Function.update (Function.update v "_q1" q1) "_q2" q2) ↔
        q1 = cohenData.oneName {v a, v a} := fun q1 q2 ↦ by
    rw [realize_isOneNamePairF ho.2.2 (by decide) ha.2.2 ha.2.2
      (by simp [Function.update_of_ne ho.1, Function.update_of_ne ho.2.1, hvo])]
    simp [Function.update_of_ne ha.1, Function.update_of_ne ha.2.1]
  have h2 : ∀ q1 q2 : ZFSet.{0},
      (isOneNamePairF o "_q2" a b).Realize (Function.update (Function.update v "_q1" q1) "_q2" q2) ↔
        q2 = cohenData.oneName {v a, v b} := fun q1 q2 ↦ by
    rw [realize_isOneNamePairF ho.2.2 (by decide) ha.2.2 hb.2.2
      (by simp [Function.update_of_ne ho.1, Function.update_of_ne ho.2.1, hvo])]
    simp [Function.update_of_ne ha.1, Function.update_of_ne ha.2.1,
      Function.update_of_ne hb.1, Function.update_of_ne hb.2.1]
  have h3 : ∀ q1 q2 : ZFSet.{0},
      (isOneNamePairF o z "_q1" "_q2").Realize
        (Function.update (Function.update v "_q1" q1) "_q2" q2) ↔
        v z = cohenData.oneName {q1, q2} := fun q1 q2 ↦ by
    rw [realize_isOneNamePairF ho.2.2 hz.2.2 ⟨by decide, by decide, by decide⟩
      ⟨by decide, by decide, by decide⟩
      (by simp [Function.update_of_ne ho.1, Function.update_of_ne ho.2.1, hvo])]
    simp [Function.update_of_ne hz.1, Function.update_of_ne hz.2.1]
  simp only [h1, h2, h3]
  constructor
  · rintro ⟨q1, q2, rfl, rfl, h⟩; exact h
  · intro h; exact ⟨_, _, rfl, rfl, h⟩

/-- `z = aName n` when `v w = ω`, `v n1 = natZ 1`, `v i = natZ n`. Binds `"_ax"`, `"_am"`,
`"_ap"`, `"_aim"`, `"_acm"`, `"_z"`, `"_u"`, `"_w"`. -/
private noncomputable def isANameF (w n1 z i : String) :
    (Lset.sum (Lfrc cohenData)).Formula String :=
  allF "_ax" ((memF "_ax" z).iff
    (exF "_am" (memF "_am" w ⊓ exF "_ap" (PAt cohenData "_ap" ⊓
      exF "_aim" (Hull.isPairF "_aim" i "_am" ⊓
        (Hull.pairInG "_aim" n1 "_ap" ⊓
          exF "_acm" (chkAt cohenData "_am" "_acm" ⊓
            Hull.isPairF "_ax" "_acm" "_ap")))))))

private theorem realize_isANameF {w n1 z i : String}
    (hw : w ≠ "_ax" ∧ w ≠ "_am")
    (hn1 : n1 ≠ "_ax" ∧ n1 ≠ "_am" ∧ n1 ≠ "_ap" ∧ n1 ≠ "_aim" ∧ n1 ≠ "_z" ∧ n1 ≠ "_u" ∧ n1 ≠ "_w")
    (hz : z ≠ "_ax")
    (hi : i ≠ "_ax" ∧ i ≠ "_am" ∧ i ≠ "_ap" ∧ i ≠ "_aim" ∧ i ≠ "_u" ∧ i ≠ "_w")
    {v : String → ZFSet.{0}} {n : ℕ} (hvw : v w = ZFSet.omega) (hvn1 : v n1 = natZ 1)
    (hvi : v i = natZ n) :
    (isANameF w n1 z i).Realize v ↔ v z = aName n := by
  simp only [isANameF, realize_allF, Formula.realize_iff, realize_memF, realize_exF,
    Formula.realize_inf, realize_PAt, realize_chkAt,
    Hull.realize_isPairF (L' := Lfrc cohenData) (z := "_aim") (a := i) (b := "_am")
      (by decide) hi.2.2.2.2 ⟨by decide, by decide⟩,
    Hull.realize_pairInG (L' := Lfrc cohenData) (a := "_aim") (b := n1) (t := "_ap")
      ⟨by decide, by decide, by decide⟩ hn1.2.2.2.2 (by decide),
    Hull.realize_isPairF (L' := Lfrc cohenData) (z := "_ax") (a := "_acm") (b := "_ap")
      (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩,
    Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne,
    Function.update_of_ne hw.1, Function.update_of_ne hw.2,
    Function.update_of_ne hn1.1, Function.update_of_ne hn1.2.1,
    Function.update_of_ne hn1.2.2.1, Function.update_of_ne hn1.2.2.2.1,
    Function.update_of_ne hz,
    Function.update_of_ne hi.1, Function.update_of_ne hi.2.1,
    Function.update_of_ne hi.2.2.1, Function.update_of_ne hi.2.2.2.1,
    hvw, hvn1, hvi]
  rw [ZFSet.ext_iff]
  refine forall_congr' fun x ↦ iff_congr Iff.rfl ?_
  rw [mem_aName]
  constructor
  · rintro ⟨m', hm', p, hp, _, rfl, htri, _, rfl, rfl⟩
    obtain ⟨m, rfl⟩ := mem_omega_iff.1 hm'
    obtain ⟨q, rfl⟩ := mem_cohenP.1 hp
    exact ⟨m, q, tri_mem_code.1 htri, rfl⟩
  · rintro ⟨m, q, hq, rfl⟩
    exact ⟨natZ m, mem_omega_iff.2 ⟨m, rfl⟩, code q, code_mem_cohenP q,
      ZFSet.pair (natZ n) (natZ m), rfl, tri_mem_code.2 hq, cohenData.chk (natZ m), rfl, rfl⟩

/-- `z = idTup n` when `v w = ω`, `v n1 = natZ 1`, `v o = cohenData.one`, `v k = natZ n`. -/
private noncomputable def isIdTupF (w n1 o z k : String) :
    (Lset.sum (Lfrc cohenData)).Formula String :=
  allF "_tu" ((memF "_tu" z).iff
    (exF "_ti" (memF "_ti" k ⊓ exF "_tci" (chkAt cohenData "_ti" "_tci" ⊓
      exF "_ta" (isANameF w n1 "_ta" "_ti" ⊓
        exF "_te" (isPairNameF o "_te" "_tci" "_ta" ⊓ Hull.isPairF "_tu" "_te" o))))))

private theorem realize_isIdTupF {v : String → ZFSet.{0}} {n : ℕ}
    (hvw : v "w" = ZFSet.omega) (hvn1 : v "n1" = natZ 1) (hvo : v "o" = cohenData.one)
    (hvk : v "k" = natZ n) :
    (isIdTupF "w" "n1" "o" "idt" "k").Realize v ↔ v "idt" = idTup n := by
  simp only [isIdTupF, realize_allF, Formula.realize_iff, realize_memF, realize_exF,
    Formula.realize_inf, realize_chkAt,
    Hull.realize_isPairF (L' := Lfrc cohenData) (z := "_tu") (a := "_te") (b := "o")
      (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩,
    Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne,
    hvk]
  rw [ZFSet.ext_iff]
  refine forall_congr' fun u ↦ iff_congr Iff.rfl ?_
  rw [idTup, injName, mem_oneName]
  constructor
  · rintro ⟨ti, hti, tci, htci, ta, hta, te, hte, hu⟩
    obtain ⟨j, hj, rfl⟩ := mem_natZ_iff.1 hti
    rw [realize_isANameF (n := j) ⟨by decide, by decide⟩
        ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
        (by decide) ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
        (by simp [Function.update_of_ne, hvw]) (by simp [Function.update_of_ne, hvn1])
        (by simp [Function.update_of_ne])] at hta
    rw [realize_isPairNameF ⟨by decide, by decide, by decide, by decide, by decide⟩
        ⟨by decide, by decide, by decide⟩
        ⟨by decide, by decide, by decide, by decide, by decide⟩
        ⟨by decide, by decide, by decide, by decide, by decide⟩
        (by simp [Function.update_of_ne, hvo])] at hte
    simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
      Function.update_of_ne] at hta hte
    rw [htci, hta] at hte
    rw [hte, hvo] at hu
    exact ⟨entryName j j, mem_range_entry.2 ⟨⟨j, hj⟩, rfl⟩, hu⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨j, rfl⟩ := mem_range_entry.1 he
    refine ⟨natZ j.1, natZ_mem_natZ j.isLt, cohenData.chk (natZ j.1), rfl, aName j.1, ?_,
      entryName j.1 j.1, ?_, by rw [hvo]⟩
    · rw [realize_isANameF (n := j.1) ⟨by decide, by decide⟩
        ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
        (by decide) ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
        (by simp [Function.update_of_ne, hvw]) (by simp [Function.update_of_ne, hvn1])
        (by simp [Function.update_of_ne])]
      simp
    · rw [realize_isPairNameF ⟨by decide, by decide, by decide, by decide, by decide⟩
        ⟨by decide, by decide, by decide⟩
        ⟨by decide, by decide, by decide, by decide, by decide⟩
        ⟨by decide, by decide, by decide, by decide, by decide⟩
        (by simp [Function.update_of_ne, hvo])]
      simp [entryName]

/-- `L⁺`-formula uniquely defining `y = evSet r` from `w = ω`, `n1 = natZ 1`, `o = one`, `r = ρ`. -/
private noncomputable def evSetF : (Lset.sum (Lfrc cohenData)).Formula String :=
  allF "z" ((memF "z" "y").iff
    (exF "k" (memF "k" "w" ⊓ exF "idt" (isIdTupF "w" "n1" "o" "idt" "k" ⊓
      exF "tau" (isNameAt cohenData "tau" ⊓ (hsAt cohenData "tau" ⊓
        (nrkLtAt cohenData "tau" "r" ⊓ (stabAt cohenData "k" "tau" ⊓
          exF "ctau" (chkAt cohenData "tau" "ctau" ⊓
            exF "p1" (isPairNameF "o" "p1" "idt" "ctau" ⊓
              exF "bp" (isPairNameF "o" "bp" "p1" "tau" ⊓
                exF "g" (cohenData.actRAt "g" "bp" "z"))))))))))))

/-- `evSet ρ ∈ S` whenever `ω ∈ S` and `ρ ∈ S`. -/
theorem evSet_mem_hull (S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0})
    (hω : ZFSet.omega ∈ S) {ρ : ZFSet.{0}} (hρ : ρ ∈ S) : evSet ρ ∈ S := by
  let v : String → S := fun s ↦
    if s = "w" then ⟨ZFSet.omega, hω⟩
    else if s = "n1" then ⟨natZ 1, Hull.natZ_mem S 1⟩
    else if s = "o" then ⟨cohenData.one, one_mem_hull S⟩
    else ⟨ρ, hρ⟩
  have key : ∀ c : ZFSet.{0},
      evSetF.Realize (Function.update (Subtype.val ∘ v) "y" c) ↔ c = evSet ρ := by
    intro c
    simp only [evSetF, realize_allF, Formula.realize_iff, realize_memF, realize_exF,
      Formula.realize_inf, realize_isNameAt, realize_hsAt, realize_nrkLtAt, realize_stabAt,
      realize_chkAt, realize_actRAt,
      Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne,
      Function.comp_apply, v, ↓reduceIte]
    rw [ZFSet.ext_iff]
    refine forall_congr' fun z ↦ iff_congr Iff.rfl ?_
    rw [mem_evSet_iff_orbit]
    constructor
    · rintro ⟨k, hk, idt, hidt, tau, hN, hH, hnrk, hstab, ctau, hctau, p1, hp1, bp, hbp, g, hg⟩
      obtain ⟨n, rfl⟩ := mem_omega_iff.1 hk
      rw [realize_isIdTupF (n := n) (by simp [Function.update_of_ne])
        (by simp [Function.update_of_ne]) (by simp [Function.update_of_ne])
        (by simp [Function.update_of_ne])] at hidt
      rw [realize_isPairNameF ⟨by decide, by decide, by decide, by decide, by decide⟩
        ⟨by decide, by decide, by decide⟩
        ⟨by decide, by decide, by decide, by decide, by decide⟩
        ⟨by decide, by decide, by decide, by decide, by decide⟩
        (by simp [Function.update_of_ne])] at hp1
      rw [realize_isPairNameF ⟨by decide, by decide, by decide, by decide, by decide⟩
        ⟨by decide, by decide, by decide⟩
        ⟨by decide, by decide, by decide, by decide, by decide⟩
        ⟨by decide, by decide, by decide, by decide, by decide⟩
        (by simp [Function.update_of_ne])] at hbp
      simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
        Function.update_of_ne] at hidt hp1 hbp
      have htau : tau ∈ tmplSet n ρ := by
        rw [tmplSet_eq, mem_fixedSet, mem_resv]
        exact ⟨⟨hN, hH, hnrk⟩, hstab⟩
      refine ⟨n, tau, htau, cohenData.gOf g, ?_⟩
      rw [hg, hbp, hp1, hidt, hctau]
      rfl
    · rintro ⟨n, tau, htau, π, rfl⟩
      have htau' := mem_fixedSet.1 (tmplSet_eq n ρ ▸ htau)
      obtain ⟨hN, hH, hnrk⟩ := mem_resv.1 htau'.1
      refine ⟨natZ n, mem_omega_iff.2 ⟨n, rfl⟩, idTup n, ?_, tau, hN, hH, hnrk, htau'.2,
        cohenData.chk tau, rfl, pairName cohenData (idTup n) (cohenData.chk tau), ?_,
        evBasePair n tau, ?_, permGraph π, ?_⟩
      · rw [realize_isIdTupF (n := n) (by simp [Function.update_of_ne])
          (by simp [Function.update_of_ne]) (by simp [Function.update_of_ne])
          (by simp [Function.update_of_ne])]
        simp
      · rw [realize_isPairNameF ⟨by decide, by decide, by decide, by decide, by decide⟩
          ⟨by decide, by decide, by decide⟩
          ⟨by decide, by decide, by decide, by decide, by decide⟩
          ⟨by decide, by decide, by decide, by decide, by decide⟩
          (by simp [Function.update_of_ne])]
        simp
      · rw [realize_isPairNameF ⟨by decide, by decide, by decide, by decide, by decide⟩
          ⟨by decide, by decide, by decide⟩
          ⟨by decide, by decide, by decide, by decide, by decide⟩
          ⟨by decide, by decide, by decide, by decide, by decide⟩
          (by simp [Function.update_of_ne])]
        simp [evBasePair]
      · simp
  obtain ⟨b, hb⟩ := Hull.exists_mem_of_realize S evSetF "y" v ⟨_, (key _).2 rfl⟩
  exact (key _).1 hb ▸ b.2

/-- **Lemma ev(a), part 4**: `evDot ρ ∈ S` whenever `ω ∈ S` and `ρ ∈ S`. -/
theorem evDot_mem_hull (S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0})
    (hω : ZFSet.omega ∈ S) {ρ : ZFSet.{0}} (hρ : ρ ∈ S) : evDot ρ ∈ S :=
  oneName_mem_hull S (evSet_mem_hull S hω hρ)

/-- Packaged Lemma ev(a): `evDot ρ` satisfies `HSin S` and `sym = ⊤`. -/
theorem hsin_evDot {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}}
    (hω : ZFSet.omega ∈ S) {ρ : ZFSet.{0}} (hρ : ρ ∈ S) :
    HSin S (evDot ρ) ∧ cohenData.sym (evDot ρ) = ⊤ :=
  ⟨⟨evDot_mem_hull S hω hρ, isName_evDot ρ, hs_evDot ρ⟩, sym_evDot ρ⟩

end EvDot

end OnbCohen.Hilbert
