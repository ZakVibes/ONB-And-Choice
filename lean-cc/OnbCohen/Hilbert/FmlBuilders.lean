import OnbCohen.Hilbert.FmlParams

/-!
# Deep `Lset` formulas for the atoms of `Fml` (Stage 4, Push 25)

Builders for the `Fml` translation (`FmlTranslate.lean`), on top of Push 24's `Builders.lean`.
Everything is about an **arbitrary transitive** `N : ZFSet.{0}` with real membership
(`setStr N`) and `IsIPS N h`; no forcing.

## Main definitions
* Naturals: `isEmptyBF` (`x = ∅`), `isSuccBF` (`k' = k ∪ {k}`), `isNatBF m` (`x = natZ m`, a
  constant defined without parameters).
* `smulAtomBF e`: `y = vsmul h c x` with `(natZ e, c) ∈ gqPar` (so `c = cpxRatCut p q` for
  `e = encode (p, q)`).
* `distLtBF`: `∃ s ∈ X, x = y + s ∧ ∃ t, (n, t) ∈ distPar ∧ t ∉ fst ⟨s, s⟩`
  (`‖x - y‖² < (1/(n+1))²`, audit O12 A7).
* `normSqLeBF`: `¬ ∃ t ∈ fst ⟨x, x⟩, ∃ u, ((n, u), t) ∈ shiftPar ∧ u ∉ fst ⟨y, y⟩`
  (`‖x‖² ≤ ‖y‖² + 1/(n+1)`).

## Main results
Realization lemmas in `setStr N`, each stated directly in the completion
`HilbCompletion N h hh` (`realize_smulAtomBF`, `realize_distLtBF`, `realize_normSqLeBF`).
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen

/-! ### Formulas -/

/-- `x = ∅` in variables `![x]`. -/
def isEmptyBF : Lset.BoundedFormula Empty 1 :=
  ∀' ∼(Term.mem (bv Lset 1) (bv Lset 0))

/-- `k' = k ∪ {k}` in variables `![k', k]`. -/
def isSuccBF : Lset.BoundedFormula Empty 2 :=
  ∀' ((Term.mem (bv Lset 2) (bv Lset 0)).iff
    (Term.mem (bv Lset 2) (bv Lset 1) ⊔ Term.bdEqual (bv Lset 2) (bv Lset 1)))

/-- `x = natZ m` in variables `![x]` (no parameters). -/
def isNatBF : ℕ → Lset.BoundedFormula Empty 1
  | 0 => isEmptyBF
  | m + 1 => ∃' (reindex (isNatBF m) ![1] ⊓ reindex isSuccBF ![0, 1])

/-- `y = vsmul h c x` with `(natZ e, c) ∈ gq`, in variables `![h, gq, x, y]`. -/
def smulAtomBF (e : ℕ) : Lset.BoundedFormula Empty 4 :=
  ∃' (reindex (isNatBF e) ![4] ⊓
    ∃' (reindex pairInBF ![4, 5, 1] ⊓ reindex vsmulEqBF ![0, 5, 2, 3]))

/-- `‖x - y‖² < (1/(n+1))²` in variables `![h, dP, x, y, n]` (with `dP = distPar`). -/
def distLtBF : Lset.BoundedFormula Empty 5 :=
  ∃' (reindex inXBF ![0, 5] ⊓ reindex vaddEqBF ![0, 3, 5, 2] ⊓
    ∃' (reindex vipEqBF ![0, 5, 5, 6] ⊓
      ∃' (reindex pairInBF ![4, 7, 1] ⊓ ∼(reindex memFstBF ![7, 6]))))

/-- `‖x‖² ≤ ‖y‖² + 1/(n+1)` in variables `![h, sP, x, y, n]` (with `sP = shiftPar`). -/
def normSqLeBF : Lset.BoundedFormula Empty 5 :=
  ∃' (reindex vipEqBF ![0, 2, 2, 5] ⊓
    ∃' (reindex vipEqBF ![0, 3, 3, 6] ⊓
      ∼(∃' (reindex memFstBF ![7, 5] ⊓
        ∃' (reindex pairPairInBF ![4, 8, 7, 1] ⊓ ∼(reindex memFstBF ![8, 6]))))))

/-! ### Realization -/

section Realize

variable {N : ZFSet.{0}} (hN : N.IsTransitive)
include hN

theorem realize_isEmptyBF (xs : Fin 1 → {x // x ∈ N}) :
    (letI := setStr N; isEmptyBF.Realize default xs) ↔ (xs 0).1 = ∅ := by
  let := setStr N
  have : SetStructure Lset {x // x ∈ N} (memN N) := Lset.setStructureOf _
  simp only [isEmptyBF, BoundedFormula.realize_all, BoundedFormula.realize_not,
    Forcing.Term.realize_mem, bv, Term.realize_var, Sum.elim_inr, memN]
  constructor
  · intro h
    ext z
    simp only [ZFSet.notMem_empty, iff_false]
    intro hz
    exact h ⟨z, hN.mem_trans hz (xs 0).2⟩ (hz)
  · intro h z hz
    have hz' : z.1 ∈ (xs 0).1 := by simpa [Fin.snoc] using hz
    rw [h] at hz'
    exact ZFSet.notMem_empty _ hz'

theorem realize_isSuccBF (xs : Fin 2 → {x // x ∈ N}) :
    (letI := setStr N; isSuccBF.Realize default xs) ↔
      (xs 0).1 = insert (xs 1).1 (xs 1).1 := by
  let := setStr N
  have : SetStructure Lset {x // x ∈ N} (memN N) := Lset.setStructureOf _
  simp only [isSuccBF, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, Forcing.Term.realize_mem, bv,
    Term.realize_var, Sum.elim_inr, memN]
  have e0 : ∀ z, Fin.snoc (α := fun _ ↦ {x // x ∈ N}) xs z 0 = xs 0 := fun z ↦ by
    simp [Fin.snoc]
  have e1 : ∀ z, Fin.snoc (α := fun _ ↦ {x // x ∈ N}) xs z 1 = xs 1 := fun z ↦ by
    simp [Fin.snoc]
  have e2 : ∀ z, Fin.snoc (α := fun _ ↦ {x // x ∈ N}) xs z 2 = z := fun z ↦ by
    simp [Fin.snoc]
  simp only [e0, e1, e2]
  constructor
  · intro h
    ext w
    rw [ZFSet.mem_insert_iff]
    constructor
    · intro hw
      rcases (h ⟨w, hN.mem_trans hw (xs 0).2⟩).1 hw with hw' | hw'
      · exact Or.inr hw'
      · exact Or.inl (congrArg Subtype.val hw')
    · rintro (rfl | hw)
      · exact (h (xs 1)).2 (Or.inr rfl)
      · exact (h ⟨w, hN.mem_trans hw (xs 1).2⟩).2 (Or.inl hw)
  · intro h z
    rw [h, ZFSet.mem_insert_iff, Subtype.ext_iff]
    tauto

theorem realize_isNatBF (m : ℕ) (xs : Fin 1 → {x // x ∈ N}) :
    (letI := setStr N; (isNatBF m).Realize default xs) ↔ (xs 0).1 = natZ m := by
  let := setStr N
  induction m generalizing xs with
  | zero => exact realize_isEmptyBF hN xs
  | succ m ih =>
    simp only [isNatBF, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex,
      ih, realize_isSuccBF hN]
    have e : ∀ y, (Fin.snoc (α := fun _ ↦ {x // x ∈ N}) xs y ∘ ![(1 : Fin 2)]) 0 = y :=
      fun y ↦ by simp [Fin.snoc]
    have e0 : ∀ y, (Fin.snoc (α := fun _ ↦ {x // x ∈ N}) xs y ∘ ![(0 : Fin 2), 1]) 0 = xs 0 :=
      fun y ↦ by simp [Fin.snoc]
    have e1 : ∀ y, (Fin.snoc (α := fun _ ↦ {x // x ∈ N}) xs y ∘ ![(0 : Fin 2), 1]) 1 = y :=
      fun y ↦ by simp [Fin.snoc]
    simp only [e, e0, e1]
    constructor
    · rintro ⟨y, hy, hx⟩
      rw [hx, hy]; rfl
    · intro hx
      have hm : natZ m ∈ N := hN.mem_trans (by rw [hx]; exact natZ_mem_natZ (Nat.lt_succ_self m))
        (xs 0).2
      exact ⟨⟨natZ m, hm⟩, rfl, hx⟩

variable {h : ZFSet.{0}} (hh : IsIPS N h)
include hh

theorem realize_smulAtomBF (p q : ℚ) {e : ℕ} (he : Encodable.encode (p, q) = e)
    (xs : Fin 4 → {x // x ∈ N}) (h0 : (xs 0).1 = h)
    (h1 : (xs 1).1 = gqPar) (h2 : (xs 2).1 ∈ ipsX h) (h3 : (xs 3).1 ∈ ipsX h) :
    (letI := setStr N; (smulAtomBF e).Realize default xs) ↔
      ((p : ℂ) + (q : ℂ) * Complex.I) • embed hh ⟨(xs 2).1, h2⟩ = embed hh ⟨(xs 3).1, h3⟩ := by
  let := setStr N
  have hc : cpxRatCut p q ∈ CN N := hh.has_gaussRat.mem_CN p q
  have hsem : (xs 3).1 = vsmul h (cpxRatCut p q) (xs 2).1 ↔
      ((p : ℂ) + (q : ℂ) * Complex.I) • embed hh ⟨(xs 2).1, h2⟩ = embed hh ⟨(xs 3).1, h3⟩ := by
    rw [← decC_cpxRatCut, ← embed_vsmul hh hc ⟨(xs 2).1, h2⟩]
    constructor
    · intro he; congr 1; exact Subtype.ext he.symm
    · intro he; exact (congrArg Subtype.val ((embed_injective hh) he)).symm
  rw [← hsem]
  simp only [smulAtomBF, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex,
    realize_isNatBF hN, realize_pairInBF hN]
  constructor
  · rintro ⟨m, hm, c, hmc, hv⟩
    change m.1 = natZ e at hm
    change ZFSet.pair m.1 c.1 ∈ (xs 1).1 at hmc
    rw [hm, h1, ← he, pair_encode_mem_gqPar] at hmc
    have hcN : c.1 ∈ CN N := by rw [hmc]; exact hc
    have := (realize_vsmulEqBF hN hh
      (Fin.snoc (α := fun _ ↦ {x // x ∈ N}) (Fin.snoc (α := fun _ ↦ {x // x ∈ N}) xs m) c ∘
        ![0, 5, 2, 3]) h0 hcN h2).1 hv
    change (xs 3).1 = vsmul h c.1 (xs 2).1 at this
    rwa [hmc] at this
  · intro hv
    have hpair : ZFSet.pair (natZ e) (cpxRatCut p q) ∈ gqPar := by
      rw [← he]; exact pair_encode_mem_gqPar.2 rfl
    have hmN := pair_mem_N hN (h1 ▸ (xs 1).2) hpair
    let m : {x // x ∈ N} := ⟨_, hmN.1⟩
    let c : {x // x ∈ N} := ⟨_, hmN.2⟩
    refine ⟨m, by change natZ e = natZ e; rfl, c,
      by change _ ∈ (xs 1).1; rw [h1]; exact hpair, ?_⟩
    rw [realize_vsmulEqBF hN hh
      (Fin.snoc (α := fun _ ↦ {x // x ∈ N}) (Fin.snoc (α := fun _ ↦ {x // x ∈ N}) xs m) c ∘
        ![0, 5, 2, 3]) h0 hc h2]
    exact hv

theorem realize_distLtBF (n : ℕ) (xs : Fin 5 → {x // x ∈ N}) (h0 : (xs 0).1 = h)
    (h1 : (xs 1).1 = distPar) (h2 : (xs 2).1 ∈ ipsX h) (h3 : (xs 3).1 ∈ ipsX h)
    (h4 : (xs 4).1 = natZ n) :
    (letI := setStr N; distLtBF.Realize default xs) ↔
      ‖embed hh ⟨(xs 2).1, h2⟩ - embed hh ⟨(xs 3).1, h3⟩‖ < 1 / ((n : ℝ) + 1) := by
  let := setStr N
  -- semantic core: the difference vector `s` and the cut of `⟨s, s⟩`
  have hlt : ∀ s : Vec h, embed hh ⟨(xs 2).1, h2⟩ - embed hh ⟨(xs 3).1, h3⟩ = embed hh s →
      ((∃ t₀ : ℚ, t₀ < invQ n ^ 2 ∧ ratZ t₀ ∉ fstZ (vip h s.1 s.1)) ↔
        ‖embed hh ⟨(xs 2).1, h2⟩ - embed hh ⟨(xs 3).1, h3⟩‖ < 1 / ((n : ℝ) + 1)) := by
    intro s hs
    rw [← dec_lt_iff (hh.fstZ_vip_isCut s.2 s.2), hs]
    have hsq : dec (fstZ (vip h s.1 s.1)) = ‖embed hh s‖ ^ 2 := by rw [norm_embed_sq hh]; rfl
    rw [hsq, Rat.cast_pow, invQ_cast]
    have hpos : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    exact sq_lt_sq₀ (norm_nonneg _) hpos
  have hdiff : ∀ s : Vec h, (xs 2).1 = vadd h (xs 3).1 s.1 ↔
      embed hh ⟨(xs 2).1, h2⟩ - embed hh ⟨(xs 3).1, h3⟩ = embed hh s := by
    intro s
    rw [sub_eq_iff_eq_add', ← embed_vadd hh ⟨(xs 3).1, h3⟩ s]
    constructor
    · intro he; congr 1; exact Subtype.ext he
    · intro he; exact congrArg Subtype.val ((embed_injective hh) he)
  simp only [distLtBF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, realize_reindex]
  constructor
  · rintro ⟨sN, ⟨hsX, hsadd⟩, ipN, hip, tN, htd, htm⟩
    have hsX' : sN.1 ∈ ipsX h := by
      simpa [Fin.snoc] using (realize_inXBF hN hh _ (h0)).1 hsX
    have hadd := (realize_vaddEqBF hN hh _ (h0)
      (h3) (hsX')).1 hsadd
    change (xs 2).1 = vadd h (xs 3).1 sN.1 at hadd
    have hipeq := (realize_vipEqBF hN hh _ (h0)
      (hsX') (hsX')).1 hip
    change ipN.1 = vip h sN.1 sN.1 at hipeq
    have htd' := (realize_pairInBF hN _).1 htd
    change ZFSet.pair (xs 4).1 tN.1 ∈ (xs 1).1 at htd'
    rw [h4, h1, pair_mem_distPar] at htd'
    obtain ⟨t₀, ht₀, ht⟩ := htd'
    have htm' : ¬ tN.1 ∈ fstZ ipN.1 := by
      rw [realize_memFstBF hN _ (by
        change ∃ a b, ipN.1 = ZFSet.pair a b; rw [hipeq]; exact hh.vip_isPair hsX' hsX')] at htm
      exact htm
    rw [hipeq, ht] at htm'
    exact (hlt ⟨sN.1, hsX'⟩ ((hdiff ⟨sN.1, hsX'⟩).1 hadd)).1 ⟨t₀, ht₀, htm'⟩
  · intro hnorm
    let s : Vec h := ⟨vsub h (xs 2).1 (xs 3).1, hh.vsub_mem h2 h3⟩
    have hs : embed hh ⟨(xs 2).1, h2⟩ - embed hh ⟨(xs 3).1, h3⟩ = embed hh s :=
      (embed_vsub hh ⟨(xs 2).1, h2⟩ ⟨(xs 3).1, h3⟩).symm
    obtain ⟨t₀, ht₀, htm⟩ := (hlt s hs).2 hnorm
    have hsN : s.1 ∈ N := hh.mem_N_of_mem_ipsX hN s.2
    have hpair : ZFSet.pair (natZ n) (ratZ t₀) ∈ distPar := pair_mem_distPar.2 ⟨t₀, ht₀, rfl⟩
    have htN := (pair_mem_N hN (h1 ▸ (xs 1).2) hpair).2
    refine ⟨⟨s.1, hsN⟩, ⟨?_, ?_⟩, ⟨vip h s.1 s.1, hh.vip_mem_N s.2 s.2⟩, ?_,
      ⟨ratZ t₀, htN⟩, ?_, ?_⟩
    · rw [realize_inXBF hN hh _ (h0)]
      exact s.2
    · rw [realize_vaddEqBF hN hh _ (h0) (h3)
        (s.2)]
      exact (hdiff s).2 hs
    · rw [realize_vipEqBF hN hh _ (h0) (s.2)
        (s.2)]
      simp [Fin.snoc]
    · rw [realize_pairInBF hN]
      change ZFSet.pair (xs 4).1 (ratZ t₀) ∈ (xs 1).1
      rw [h4, h1]; exact hpair
    · rw [realize_memFstBF hN _ (hh.vip_isPair s.2 s.2)]
      exact htm

theorem realize_normSqLeBF (n : ℕ) (xs : Fin 5 → {x // x ∈ N}) (h0 : (xs 0).1 = h)
    (h1 : (xs 1).1 = shiftPar) (h2 : (xs 2).1 ∈ ipsX h) (h3 : (xs 3).1 ∈ ipsX h)
    (h4 : (xs 4).1 = natZ n) :
    (letI := setStr N; normSqLeBF.Realize default xs) ↔
      ‖embed hh ⟨(xs 2).1, h2⟩‖ ^ 2 ≤ ‖embed hh ⟨(xs 3).1, h3⟩‖ ^ 2 + 1 / ((n : ℝ) + 1) := by
  let := setStr N
  set r₁ := fstZ (vip h (xs 2).1 (xs 2).1)
  set r₂ := fstZ (vip h (xs 3).1 (xs 3).1)
  have hr₁ : IsCut N r₁ := hh.fstZ_vip_isCut h2 h2
  have hr₂ : IsCut N r₂ := hh.fstZ_vip_isCut h3 h3
  have hd₁ : dec r₁ = ‖embed hh ⟨(xs 2).1, h2⟩‖ ^ 2 := by rw [norm_embed_sq hh]; rfl
  have hd₂ : dec r₂ = ‖embed hh ⟨(xs 3).1, h3⟩‖ ^ 2 := by rw [norm_embed_sq hh]; rfl
  -- O12 A7: `dec r₁ ≤ dec r₂ + q ↔ ¬ ∃ t ∈ r₁, ∃ u ∉ r₂, u + q ≤ t`
  have hsem : dec r₁ ≤ dec r₂ + (invQ n : ℝ) ↔
      ¬ ∃ t₀ u₀ : ℚ, ratZ t₀ ∈ r₁ ∧ u₀ + invQ n ≤ t₀ ∧ ratZ u₀ ∉ r₂ := by
    constructor
    · rintro hle ⟨t₀, u₀, ht, hut, hu⟩
      have h1' := (ratZ_mem_iff_lt_dec hr₁ t₀).1 ht
      have h2' := (dec_le_iff hr₂ u₀).2 hu
      have h3' : ((u₀ + invQ n : ℚ) : ℝ) ≤ (t₀ : ℝ) := by exact_mod_cast hut
      push_cast at h3'
      linarith
    · intro hno
      by_contra hlt
      push Not at hlt
      obtain ⟨u₀, hu1, hu2⟩ := exists_rat_btwn (show dec r₂ < dec r₁ - (invQ n : ℝ) by linarith)
      refine hno ⟨u₀ + invQ n, u₀, ?_, le_refl _, ?_⟩
      · rw [ratZ_mem_iff_lt_dec hr₁]; push_cast; linarith
      · rw [← dec_le_iff hr₂]; exact le_of_lt hu1
  rw [← hd₁, ← hd₂, ← invQ_cast, hsem]
  simp only [normSqLeBF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, realize_reindex]
  have hv₁ : ∀ a : {x // x ∈ N}, vipEqBF.Realize default
      (Fin.snoc (α := fun _ ↦ {x // x ∈ N}) xs a ∘ ![0, 2, 2, 5]) ↔
        a.1 = vip h (xs 2).1 (xs 2).1 := fun a ↦ by
    rw [realize_vipEqBF hN hh _ h0 h2 h2]
    exact Iff.rfl
  simp only [hv₁]
  constructor
  · rintro ⟨a, ha, b, hb, hno⟩ ⟨t₀, u₀, ht, hut, hu⟩
    have hb' := (realize_vipEqBF hN hh _ h0 h3 h3).1 hb
    change b.1 = vip h (xs 3).1 (xs 3).1 at hb'
    have hapair : ∃ r₁ r₂, a.1 = ZFSet.pair r₁ r₂ := by rw [ha]; exact hh.vip_isPair h2 h2
    have hbpair : ∃ r₁ r₂, b.1 = ZFSet.pair r₁ r₂ := by rw [hb']; exact hh.vip_isPair h3 h3
    apply hno
    have hpair : ZFSet.pair (ZFSet.pair (natZ n) (ratZ u₀)) (ratZ t₀) ∈ shiftPar :=
      pair_pair_mem_shiftPar.2 ⟨u₀, t₀, hut, rfl, rfl⟩
    have hP := pair_mem_N hN (h1 ▸ (xs 1).2) hpair
    have huN := (mem_of_pair_mem_N hN hP.1).2
    refine ⟨⟨ratZ t₀, hP.2⟩, ?_, ⟨ratZ u₀, huN⟩, ?_, ?_⟩
    · rw [realize_memFstBF hN _ hapair]
      change ratZ t₀ ∈ fstZ a.1
      rw [ha]; exact ht
    · rw [realize_pairPairInBF hN]
      change ZFSet.pair (ZFSet.pair (xs 4).1 (ratZ u₀)) (ratZ t₀) ∈ (xs 1).1
      rw [h4, h1]; exact hpair
    · rw [realize_memFstBF hN _ hbpair]
      change ¬ ratZ u₀ ∈ fstZ b.1
      rw [hb']; exact hu
  · intro hno
    refine ⟨⟨vip h (xs 2).1 (xs 2).1, hh.vip_mem_N h2 h2⟩, rfl,
      ⟨vip h (xs 3).1 (xs 3).1, hh.vip_mem_N h3 h3⟩, ?_, ?_⟩
    · rw [realize_vipEqBF hN hh _ h0 h3 h3]
      rfl
    · rintro ⟨tN, ht, uN, hp, hu⟩
      have hp' := (realize_pairPairInBF hN _).1 hp
      change ZFSet.pair (ZFSet.pair (xs 4).1 uN.1) tN.1 ∈ (xs 1).1 at hp'
      rw [h4, h1, pair_pair_mem_shiftPar] at hp'
      obtain ⟨u₀, t₀, hut, hu₀, ht₀⟩ := hp'
      have ht' : tN.1 ∈ r₁ := by
        rw [realize_memFstBF hN _ (hh.vip_isPair h2 h2)] at ht
        exact ht
      have hu' : ¬ uN.1 ∈ r₂ := by
        rw [realize_memFstBF hN _ (hh.vip_isPair h3 h3)] at hu
        exact hu
      rw [ht₀] at ht'
      rw [hu₀] at hu'
      exact hno ⟨t₀, u₀, ht', hut, hu'⟩

end Realize

end OnbCohen.Hilbert
