import OnbCohen.Hilbert.Predicates

/-!
# Deep `Lset` formula builders for Hilbert spaces in `N` (Stage 4, Push 24)

Shared builder library for Pushes 24 (`Stmt` translation) and 25 (`Fml` translation).
Everything here is about an **arbitrary transitive** set `N : ZFSet.{0}` with real membership
(`setStr N`), with no forcing and no hull.

Reuses `OnbCohen.Cohen.isPairF` and `OnbCohen.Cohen.pairInF` (`CC.lean`) via `Named.bindNames`
to produce `isPairBF` and `pairInBF` as `Lset.BoundedFormula Empty 3`, then builds all higher
predicates directly as `Lset.BoundedFormula Empty k` using `Forcing.reindex`, `∃'`, `∀'`, and
`Term.mem` (eliminating all variable-shadowing side conditions).

## Main definitions
* Pair & graph primitives: `isPairBF`, `pairInBF`, `isFstBF`, `isSndBF`, `memFstBF`, `memSndBF`,
  `pairPairInBF`.
* Space-tuple accessors (`packIPS X add smul ip`): `ipsXBF`, `ipsAddBF`, `ipsSmulBF`, `ipsIpBF`.
* Space operations: `inXBF`, `vaddEqBF`, `vsmulEqBF`, `vipEqBF`, `isZeroVecBF`.
* Finite conjunctions: `bigAnd`.

## Main results
* Transitivity helpers for `IsIPS N h` components (`ipsX_mem_N`, `ipsAdd_mem_N`, `ipsSmul_mem_N`,
  `ipsIp_mem_N`, `vzero_mem_N`, `vip_mem_N`).
* Realization lemmas in `setStr N` (for transitive `N`) for every builder, including `funApp`
  under `IsFunOn` (`realize_pairInBF_funApp`, `realize_pairPairInBF_funApp`).
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.Named OnbCohen.Cohen

/-! ### Transitivity helpers for `IsIPS` components -/

section TransitiveHelpers

variable {N h : ZFSet.{0}}

theorem IsIPS.tail1_mem_N (hN : N.IsTransitive) (hh : IsIPS N h) :
    ZFSet.pair (ipsAdd h) (ZFSet.pair (ipsSmul h) (ipsIp h)) ∈ N :=
  (mem_of_pair_mem_N hN (hh.is_tuple ▸ hh.mem_N)).2

theorem IsIPS.tail2_mem_N (hN : N.IsTransitive) (hh : IsIPS N h) :
    ZFSet.pair (ipsSmul h) (ipsIp h) ∈ N :=
  (mem_of_pair_mem_N hN (hh.tail1_mem_N hN)).2

theorem IsIPS.ipsX_mem_N (hN : N.IsTransitive) (hh : IsIPS N h) : ipsX h ∈ N :=
  (mem_of_pair_mem_N hN (hh.is_tuple ▸ hh.mem_N)).1

theorem IsIPS.ipsAdd_mem_N (hN : N.IsTransitive) (hh : IsIPS N h) : ipsAdd h ∈ N :=
  (mem_of_pair_mem_N hN (hh.tail1_mem_N hN)).1

theorem IsIPS.ipsSmul_mem_N (hN : N.IsTransitive) (hh : IsIPS N h) : ipsSmul h ∈ N :=
  (mem_of_pair_mem_N hN (hh.tail2_mem_N hN)).1

theorem IsIPS.ipsIp_mem_N (hN : N.IsTransitive) (hh : IsIPS N h) : ipsIp h ∈ N :=
  (mem_of_pair_mem_N hN (hh.tail2_mem_N hN)).2

theorem IsIPS.mem_N_of_mem_ipsX (hN : N.IsTransitive) (hh : IsIPS N h) {x : ZFSet.{0}}
    (hx : x ∈ ipsX h) : x ∈ N :=
  hN.mem_trans hx (hh.ipsX_mem_N hN)

theorem IsIPS.vzero_mem_N (hN : N.IsTransitive) (hh : IsIPS N h) : vzero h ∈ N :=
  hh.mem_N_of_mem_ipsX hN hh.vzero_mem

theorem IsIPS.vip_mem_N (hh : IsIPS N h) {x y : ZFSet.{0}}
    (hx : x ∈ ipsX h) (hy : y ∈ ipsX h) : vip h x y ∈ N :=
  (mem_CN.1 (hh.vip_mem hx hy)).1

theorem IsIPS.vip_isPair (hh : IsIPS N h) {x y : ZFSet.{0}}
    (hx : x ∈ ipsX h) (hy : y ∈ ipsX h) : ∃ r₁ r₂, vip h x y = ZFSet.pair r₁ r₂ := by
  obtain ⟨_, r₁, r₂, _, _, heq⟩ := mem_CN.1 (hh.vip_mem hx hy)
  exact ⟨r₁, r₂, heq⟩

theorem IsIPS.fstZ_vip_isCut (hh : IsIPS N h) {x y : ZFSet.{0}}
    (hx : x ∈ ipsX h) (hy : y ∈ ipsX h) : IsCut N (fstZ (vip h x y)) := by
  obtain ⟨_, r₁, r₂, hr₁, _, heq⟩ := mem_CN.1 (hh.vip_mem hx hy)
  simpa [heq] using hr₁

theorem IsIPS.sndZ_eq (hh : IsIPS N h) :
    sndZ h = ZFSet.pair (ipsAdd h) (ZFSet.pair (ipsSmul h) (ipsIp h)) := by
  conv_lhs => rw [hh.is_tuple]
  rw [packIPS, sndZ_pair]

end TransitiveHelpers

/-! ### Deep `Lset.BoundedFormula` builders -/

section Builders

/-- `p = (a, b)` in variables `![p, a, b]`, reusing `CC.lean`'s `isPairF`. -/
def isPairBF : Lset.BoundedFormula Empty 3 :=
  bindNames !["v0", "v1", "v2"] (isPairF "v0" "v1" "v2")

/-- `(a, b) ∈ f` in variables `![a, b, f]`, reusing `CC.lean`'s `pairInF`. -/
def pairInBF : Lset.BoundedFormula Empty 3 :=
  bindNames !["v0", "v1", "v2"] (pairInF "v0" "v1" "v2")

/-- `a = fstZ p` in variables `![a, p]`: `∃ b, p = (a, b)`. -/
def isFstBF : Lset.BoundedFormula Empty 2 :=
  ∃' reindex isPairBF ![1, 0, 2]

/-- `b = sndZ p` in variables `![b, p]`: `∃ a, p = (a, b)`. -/
def isSndBF : Lset.BoundedFormula Empty 2 :=
  ∃' reindex isPairBF ![1, 2, 0]

/-- `t ∈ fstZ p` in variables `![t, p]`: `∃ r, r = fstZ p ∧ t ∈ r`. -/
def memFstBF : Lset.BoundedFormula Empty 2 :=
  ∃' (reindex isFstBF ![2, 1] ⊓ Term.mem (bv Lset 0) (bv Lset 2))

/-- `t ∈ sndZ p` in variables `![t, p]`: `∃ i, i = sndZ p ∧ t ∈ i`. -/
def memSndBF : Lset.BoundedFormula Empty 2 :=
  ∃' (reindex isSndBF ![2, 1] ⊓ Term.mem (bv Lset 0) (bv Lset 2))

/-- `((a, b), c) ∈ f` in variables `![a, b, c, f]`: `∃ ab, ab = (a, b) ∧ (ab, c) ∈ f`. -/
def pairPairInBF : Lset.BoundedFormula Empty 4 :=
  ∃' (reindex isPairBF ![4, 0, 1] ⊓ reindex pairInBF ![4, 2, 3])

/-- `x = ipsX h` in variables `![x, h]` (1st coordinate of `packIPS X add smul ip`). -/
def ipsXBF : Lset.BoundedFormula Empty 2 :=
  isFstBF

/-- `a = ipsAdd h` in variables `![a, h]` (2nd coordinate of `packIPS X add smul ip`). -/
def ipsAddBF : Lset.BoundedFormula Empty 2 :=
  ∃' (reindex isSndBF ![2, 1] ⊓ reindex isFstBF ![0, 2])

/-- `s = ipsSmul h` in variables `![s, h]` (3rd coordinate of `packIPS X add smul ip`). -/
def ipsSmulBF : Lset.BoundedFormula Empty 2 :=
  ∃' (reindex isSndBF ![2, 1] ⊓ ∃' (reindex isSndBF ![3, 2] ⊓ reindex isFstBF ![0, 3]))

/-- `p = ipsIp h` in variables `![p, h]` (4th coordinate of `packIPS X add smul ip`). -/
def ipsIpBF : Lset.BoundedFormula Empty 2 :=
  ∃' (reindex isSndBF ![2, 1] ⊓ ∃' (reindex isSndBF ![3, 2] ⊓ reindex isSndBF ![0, 3]))

/-- `x ∈ ipsX h` in variables `![h, x]`. -/
def inXBF : Lset.BoundedFormula Empty 2 :=
  ∃' (reindex ipsXBF ![2, 0] ⊓ Term.mem (bv Lset 1) (bv Lset 2))

/-- `z = vadd h x y` in variables `![h, x, y, z]`. -/
def vaddEqBF : Lset.BoundedFormula Empty 4 :=
  ∃' (reindex ipsAddBF ![4, 0] ⊓ reindex pairPairInBF ![1, 2, 3, 4])

/-- `z = vsmul h c x` in variables `![h, c, x, z]`. -/
def vsmulEqBF : Lset.BoundedFormula Empty 4 :=
  ∃' (reindex ipsSmulBF ![4, 0] ⊓ reindex pairPairInBF ![1, 2, 3, 4])

/-- `c = vip h x y` in variables `![h, x, y, c]`. -/
def vipEqBF : Lset.BoundedFormula Empty 4 :=
  ∃' (reindex ipsIpBF ![4, 0] ⊓ reindex pairPairInBF ![1, 2, 3, 4])

/-- `z = vzero h` in variables `![h, z]`: `z ∈ ipsX h ∧ ∀ x ∈ ipsX h, vadd h z x = x`. -/
def isZeroVecBF : Lset.BoundedFormula Empty 2 :=
  inXBF ⊓ ∀' (reindex inXBF ![0, 2] ⟹ reindex vaddEqBF ![0, 1, 2, 2])

end Builders

/-! ### Realization in `setStr N` (arbitrary transitive `N`) -/

section Realize

private lemma v3_inj : Function.Injective (!["v0", "v1", "v2"] : Fin 3 → String) := by
  intro i j h; fin_cases i <;> fin_cases j <;> simp_all

variable {N : ZFSet.{0}} (hN : N.IsTransitive)
include hN

theorem realize_isPairBF (xs : Fin 3 → {x // x ∈ N}) :
    (letI := setStr N; isPairBF.Realize default xs) ↔
      (xs 0).1 = ZFSet.pair (xs 1).1 (xs 2).1 := by
  let := setStr N
  have : SetStructure Lset {x // x ∈ N} (memN N) := Lset.setStructureOf _
  rw [isPairBF, realize_bindNames,
    realize_isPairF (r := memN N) (p := "v0") (a := "v1") (b := "v2")
      (by decide) (by decide) (by decide),
    rIsPair_iff hN]
  have h0 : nameIdx !["v0", "v1", "v2"] "v0" = 0 := nameIdx_names v3_inj 0
  have h1 : nameIdx !["v0", "v1", "v2"] "v1" = 1 := nameIdx_names v3_inj 1
  have h2 : nameIdx !["v0", "v1", "v2"] "v2" = 2 := nameIdx_names v3_inj 2
  simp [h0, h1, h2]

theorem realize_pairInBF (xs : Fin 3 → {x // x ∈ N}) :
    (letI := setStr N; pairInBF.Realize default xs) ↔
      ZFSet.pair (xs 0).1 (xs 1).1 ∈ (xs 2).1 := by
  let := setStr N
  have : SetStructure Lset {x // x ∈ N} (memN N) := Lset.setStructureOf _
  rw [pairInBF, realize_bindNames,
    realize_pairInF (r := memN N) (a := "v0") (b := "v1") (f := "v2")
      (by decide) (by decide) (by decide),
    rPairIn_iff hN]
  have h0 : nameIdx !["v0", "v1", "v2"] "v0" = 0 := nameIdx_names v3_inj 0
  have h1 : nameIdx !["v0", "v1", "v2"] "v1" = 1 := nameIdx_names v3_inj 1
  have h2 : nameIdx !["v0", "v1", "v2"] "v2" = 2 := nameIdx_names v3_inj 2
  simp [h0, h1, h2]

theorem realize_pairInBF_funApp {A : ZFSet.{0}} (xs : Fin 3 → {x // x ∈ N})
    (hf : IsFunOn A (xs 2).1) (ha : (xs 0).1 ∈ A) :
    (letI := setStr N; pairInBF.Realize default xs) ↔ funApp (xs 2).1 (xs 0).1 = (xs 1).1 := by
  rw [realize_pairInBF hN xs, funApp_eq_iff hf ha]

theorem realize_isFstBF (xs : Fin 2 → {x // x ∈ N}) (hp : ∃ a b, (xs 1).1 = ZFSet.pair a b) :
    (letI := setStr N; isFstBF.Realize default xs) ↔ (xs 0).1 = fstZ (xs 1).1 := by
  let := setStr N
  simp only [isFstBF, BoundedFormula.realize_ex, realize_reindex, realize_isPairBF hN,
    Function.comp_apply]
  obtain ⟨a, b, hab⟩ := hp
  rw [hab, fstZ_pair]
  constructor
  · rintro ⟨y, hy⟩
    change (xs 1).1 = ZFSet.pair (xs 0).1 y.1 at hy
    rw [hab] at hy
    exact (ZFSet.pair_inj.1 hy).1.symm
  · intro haeq
    refine ⟨⟨b, (mem_of_pair_mem_N hN (hab ▸ (xs 1).2)).2⟩, ?_⟩
    change (xs 1).1 = ZFSet.pair (xs 0).1 b
    rw [hab, haeq]

theorem realize_isSndBF (xs : Fin 2 → {x // x ∈ N}) (hp : ∃ a b, (xs 1).1 = ZFSet.pair a b) :
    (letI := setStr N; isSndBF.Realize default xs) ↔ (xs 0).1 = sndZ (xs 1).1 := by
  let := setStr N
  simp only [isSndBF, BoundedFormula.realize_ex, realize_reindex, realize_isPairBF hN,
    Function.comp_apply]
  obtain ⟨a, b, hab⟩ := hp
  rw [hab, sndZ_pair]
  constructor
  · rintro ⟨x, hx⟩
    change (xs 1).1 = ZFSet.pair x.1 (xs 0).1 at hx
    rw [hab] at hx
    exact (ZFSet.pair_inj.1 hx).2.symm
  · intro hbeq
    refine ⟨⟨a, (mem_of_pair_mem_N hN (hab ▸ (xs 1).2)).1⟩, ?_⟩
    change (xs 1).1 = ZFSet.pair a (xs 0).1
    rw [hab, hbeq]

theorem realize_memFstBF (xs : Fin 2 → {x // x ∈ N}) (hp : ∃ a b, (xs 1).1 = ZFSet.pair a b) :
    (letI := setStr N; memFstBF.Realize default xs) ↔ (xs 0).1 ∈ fstZ (xs 1).1 := by
  let := setStr N
  have : SetStructure Lset {x // x ∈ N} (memN N) := Lset.setStructureOf _
  simp only [memFstBF, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex,
    Forcing.Term.realize_mem, bv, Term.realize_var, Sum.elim_inr, memN]
  constructor
  · rintro ⟨r, hr, htr⟩
    have hreq := (realize_isFstBF hN _ (by simpa [Fin.snoc] using hp)).1 hr
    change r.1 = fstZ (xs 1).1 at hreq
    change (xs 0).1 ∈ r.1 at htr
    exact hreq ▸ htr
  · intro hmem
    obtain ⟨a, b, hab⟩ := hp
    have haN : a ∈ N := (mem_of_pair_mem_N hN (hab ▸ (xs 1).2)).1
    refine ⟨⟨a, haN⟩, ?_, by simpa [Fin.snoc, hab] using hmem⟩
    rw [realize_isFstBF hN _ (by simpa [Fin.snoc] using ⟨a, b, hab⟩)]
    change a = fstZ (xs 1).1
    rw [hab, fstZ_pair]

theorem realize_memSndBF (xs : Fin 2 → {x // x ∈ N}) (hp : ∃ a b, (xs 1).1 = ZFSet.pair a b) :
    (letI := setStr N; memSndBF.Realize default xs) ↔ (xs 0).1 ∈ sndZ (xs 1).1 := by
  let := setStr N
  have : SetStructure Lset {x // x ∈ N} (memN N) := Lset.setStructureOf _
  simp only [memSndBF, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex,
    Forcing.Term.realize_mem, bv, Term.realize_var, Sum.elim_inr, memN]
  constructor
  · rintro ⟨i, hi, hti⟩
    have hieq := (realize_isSndBF hN _ (by simpa [Fin.snoc] using hp)).1 hi
    change i.1 = sndZ (xs 1).1 at hieq
    change (xs 0).1 ∈ i.1 at hti
    exact hieq ▸ hti
  · intro hmem
    obtain ⟨a, b, hab⟩ := hp
    have hbN : b ∈ N := (mem_of_pair_mem_N hN (hab ▸ (xs 1).2)).2
    refine ⟨⟨b, hbN⟩, ?_, by simpa [Fin.snoc, hab] using hmem⟩
    rw [realize_isSndBF hN _ (by simpa [Fin.snoc] using ⟨a, b, hab⟩)]
    change b = sndZ (xs 1).1
    rw [hab, sndZ_pair]

theorem realize_pairPairInBF (xs : Fin 4 → {x // x ∈ N}) :
    (letI := setStr N; pairPairInBF.Realize default xs) ↔
      ZFSet.pair (ZFSet.pair (xs 0).1 (xs 1).1) (xs 2).1 ∈ (xs 3).1 := by
  let := setStr N
  simp only [pairPairInBF, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex,
    realize_isPairBF hN, realize_pairInBF hN, Function.comp_apply]
  constructor
  · rintro ⟨ab, hab, hmem⟩
    change ab.1 = ZFSet.pair (xs 0).1 (xs 1).1 at hab
    change ZFSet.pair ab.1 (xs 2).1 ∈ (xs 3).1 at hmem
    exact hab ▸ hmem
  · intro hmem
    refine ⟨⟨ZFSet.pair (xs 0).1 (xs 1).1, (pair_mem_N hN (xs 3).2 hmem).1⟩, ?_, ?_⟩
    · change ZFSet.pair (xs 0).1 (xs 1).1 = ZFSet.pair (xs 0).1 (xs 1).1; rfl
    · change ZFSet.pair (ZFSet.pair (xs 0).1 (xs 1).1) (xs 2).1 ∈ (xs 3).1; exact hmem

theorem realize_pairPairInBF_funApp {A B : ZFSet.{0}} (xs : Fin 4 → {x // x ∈ N})
    (hf : IsFunOn (ZFSet.prod A B) (xs 3).1) (ha : (xs 0).1 ∈ A) (hb : (xs 1).1 ∈ B) :
    (letI := setStr N; pairPairInBF.Realize default xs) ↔
      funApp (xs 3).1 (ZFSet.pair (xs 0).1 (xs 1).1) = (xs 2).1 := by
  rw [realize_pairPairInBF hN xs, funApp_eq_iff hf (ZFSet.pair_mem_prod.2 ⟨ha, hb⟩)]

theorem realize_ipsXBF {h : ZFSet.{0}} (hh : IsIPS N h) (xs : Fin 2 → {x // x ∈ N})
    (h1 : (xs 1).1 = h) :
    (letI := setStr N; ipsXBF.Realize default xs) ↔ (xs 0).1 = ipsX h := by
  have hp : ∃ a b, (xs 1).1 = ZFSet.pair a b :=
    ⟨ipsX h, ZFSet.pair (ipsAdd h) (ZFSet.pair (ipsSmul h) (ipsIp h)), h1.trans hh.is_tuple⟩
  rw [ipsXBF, realize_isFstBF hN xs hp, h1]
  rfl

theorem realize_ipsAddBF {h : ZFSet.{0}} (hh : IsIPS N h) (xs : Fin 2 → {x // x ∈ N})
    (h1 : (xs 1).1 = h) :
    (letI := setStr N; ipsAddBF.Realize default xs) ↔ (xs 0).1 = ipsAdd h := by
  let := setStr N
  simp only [ipsAddBF, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex]
  have hp0 : ∀ t : {x // x ∈ N}, ∃ a b,
      ((Fin.snoc xs t ∘ (![2, 1] : Fin 2 → Fin 3)) 1).1 = ZFSet.pair a b := fun _ ↦
    ⟨ipsX h, ZFSet.pair (ipsAdd h) (ZFSet.pair (ipsSmul h) (ipsIp h)), by
      simpa [Fin.snoc, packIPS] using h1.trans hh.is_tuple⟩
  constructor
  · rintro ⟨t1, ht1, ha⟩
    have ht1eq := (realize_isSndBF hN _ (hp0 t1)).1 ht1
    change t1.1 = sndZ (xs 1).1 at ht1eq
    rw [h1, hh.sndZ_eq] at ht1eq
    have hp1 : ∃ a b, ((Fin.snoc xs t1 ∘ (![0, 2] : Fin 2 → Fin 3)) 1).1 = ZFSet.pair a b :=
      ⟨ipsAdd h, ZFSet.pair (ipsSmul h) (ipsIp h), by simpa [Fin.snoc] using ht1eq⟩
    have haeq := (realize_isFstBF hN _ hp1).1 ha
    simpa [Fin.snoc, ht1eq] using haeq
  · intro haeq
    let t1 : {x // x ∈ N} :=
      ⟨ZFSet.pair (ipsAdd h) (ZFSet.pair (ipsSmul h) (ipsIp h)), hh.tail1_mem_N hN⟩
    refine ⟨t1, ?_, ?_⟩
    · rw [realize_isSndBF hN _ (hp0 t1)]
      simp [t1, Fin.snoc, h1, hh.sndZ_eq]
    · have hp1 : ∃ a b, ((Fin.snoc xs t1 ∘ (![0, 2] : Fin 2 → Fin 3)) 1).1 = ZFSet.pair a b :=
        ⟨ipsAdd h, ZFSet.pair (ipsSmul h) (ipsIp h), by simp [t1, Fin.snoc]⟩
      rw [realize_isFstBF hN _ hp1]
      simpa [t1, Fin.snoc] using haeq

theorem realize_ipsSmulBF {h : ZFSet.{0}} (hh : IsIPS N h) (xs : Fin 2 → {x // x ∈ N})
    (h1 : (xs 1).1 = h) :
    (letI := setStr N; ipsSmulBF.Realize default xs) ↔ (xs 0).1 = ipsSmul h := by
  let := setStr N
  simp only [ipsSmulBF, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex]
  have hp0 : ∀ t1 : {x // x ∈ N}, ∃ a b,
      ((Fin.snoc xs t1 ∘ (![2, 1] : Fin 2 → Fin 3)) 1).1 = ZFSet.pair a b := fun _ ↦
    ⟨ipsX h, ZFSet.pair (ipsAdd h) (ZFSet.pair (ipsSmul h) (ipsIp h)), by
      simpa [Fin.snoc, packIPS] using h1.trans hh.is_tuple⟩
  constructor
  · rintro ⟨t1, ht1, t2, ht2, hs⟩
    have ht1eq := (realize_isSndBF hN _ (hp0 t1)).1 ht1
    change t1.1 = sndZ (xs 1).1 at ht1eq
    rw [h1, hh.sndZ_eq] at ht1eq
    have hp1 : ∃ a b,
        ((Fin.snoc (Fin.snoc xs t1) t2 ∘ (![3, 2] : Fin 2 → Fin 4)) 1).1 = ZFSet.pair a b :=
      ⟨ipsAdd h, ZFSet.pair (ipsSmul h) (ipsIp h), by simpa [Fin.snoc] using ht1eq⟩
    have ht2eq := (realize_isSndBF hN _ hp1).1 ht2
    change t2.1 = sndZ t1.1 at ht2eq
    rw [ht1eq, sndZ_pair] at ht2eq
    have hp2 : ∃ a b,
        ((Fin.snoc (Fin.snoc xs t1) t2 ∘ (![0, 3] : Fin 2 → Fin 4)) 1).1 = ZFSet.pair a b :=
      ⟨ipsSmul h, ipsIp h, by simpa [Fin.snoc] using ht2eq⟩
    have hseq := (realize_isFstBF hN _ hp2).1 hs
    simpa [Fin.snoc, ht2eq] using hseq
  · intro hseq
    let t1 : {x // x ∈ N} :=
      ⟨ZFSet.pair (ipsAdd h) (ZFSet.pair (ipsSmul h) (ipsIp h)), hh.tail1_mem_N hN⟩
    let t2 : {x // x ∈ N} := ⟨ZFSet.pair (ipsSmul h) (ipsIp h), hh.tail2_mem_N hN⟩
    refine ⟨t1, ?_, t2, ?_, ?_⟩
    · rw [realize_isSndBF hN _ (hp0 t1)]
      simp [t1, Fin.snoc, h1, hh.sndZ_eq]
    · have hp1 : ∃ a b,
          ((Fin.snoc (Fin.snoc xs t1) t2 ∘ (![3, 2] : Fin 2 → Fin 4)) 1).1 = ZFSet.pair a b :=
        ⟨ipsAdd h, ZFSet.pair (ipsSmul h) (ipsIp h), by simp [t1, Fin.snoc]⟩
      rw [realize_isSndBF hN _ hp1]
      simp [t1, t2, Fin.snoc]
    · have hp2 : ∃ a b,
          ((Fin.snoc (Fin.snoc xs t1) t2 ∘ (![0, 3] : Fin 2 → Fin 4)) 1).1 = ZFSet.pair a b :=
        ⟨ipsSmul h, ipsIp h, by simp [t2, Fin.snoc]⟩
      rw [realize_isFstBF hN _ hp2]
      simpa [t2, Fin.snoc] using hseq

theorem realize_ipsIpBF {h : ZFSet.{0}} (hh : IsIPS N h) (xs : Fin 2 → {x // x ∈ N})
    (h1 : (xs 1).1 = h) :
    (letI := setStr N; ipsIpBF.Realize default xs) ↔ (xs 0).1 = ipsIp h := by
  let := setStr N
  simp only [ipsIpBF, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex]
  have hp0 : ∀ t1 : {x // x ∈ N}, ∃ a b,
      ((Fin.snoc xs t1 ∘ (![2, 1] : Fin 2 → Fin 3)) 1).1 = ZFSet.pair a b := fun _ ↦
    ⟨ipsX h, ZFSet.pair (ipsAdd h) (ZFSet.pair (ipsSmul h) (ipsIp h)), by
      simpa [Fin.snoc, packIPS] using h1.trans hh.is_tuple⟩
  constructor
  · rintro ⟨t1, ht1, t2, ht2, hp⟩
    have ht1eq := (realize_isSndBF hN _ (hp0 t1)).1 ht1
    change t1.1 = sndZ (xs 1).1 at ht1eq
    rw [h1, hh.sndZ_eq] at ht1eq
    have hp1 : ∃ a b,
        ((Fin.snoc (Fin.snoc xs t1) t2 ∘ (![3, 2] : Fin 2 → Fin 4)) 1).1 = ZFSet.pair a b :=
      ⟨ipsAdd h, ZFSet.pair (ipsSmul h) (ipsIp h), by simpa [Fin.snoc] using ht1eq⟩
    have ht2eq := (realize_isSndBF hN _ hp1).1 ht2
    change t2.1 = sndZ t1.1 at ht2eq
    rw [ht1eq, sndZ_pair] at ht2eq
    have hp2 : ∃ a b,
        ((Fin.snoc (Fin.snoc xs t1) t2 ∘ (![0, 3] : Fin 2 → Fin 4)) 1).1 = ZFSet.pair a b :=
      ⟨ipsSmul h, ipsIp h, by simpa [Fin.snoc] using ht2eq⟩
    have hpeq := (realize_isSndBF hN _ hp2).1 hp
    simpa [Fin.snoc, ht2eq] using hpeq
  · intro hpeq
    let t1 : {x // x ∈ N} :=
      ⟨ZFSet.pair (ipsAdd h) (ZFSet.pair (ipsSmul h) (ipsIp h)), hh.tail1_mem_N hN⟩
    let t2 : {x // x ∈ N} := ⟨ZFSet.pair (ipsSmul h) (ipsIp h), hh.tail2_mem_N hN⟩
    refine ⟨t1, ?_, t2, ?_, ?_⟩
    · rw [realize_isSndBF hN _ (hp0 t1)]
      simp [t1, Fin.snoc, h1, hh.sndZ_eq]
    · have hp1 : ∃ a b,
          ((Fin.snoc (Fin.snoc xs t1) t2 ∘ (![3, 2] : Fin 2 → Fin 4)) 1).1 = ZFSet.pair a b :=
        ⟨ipsAdd h, ZFSet.pair (ipsSmul h) (ipsIp h), by simp [t1, Fin.snoc]⟩
      rw [realize_isSndBF hN _ hp1]
      simp [t1, t2, Fin.snoc]
    · have hp2 : ∃ a b,
          ((Fin.snoc (Fin.snoc xs t1) t2 ∘ (![0, 3] : Fin 2 → Fin 4)) 1).1 = ZFSet.pair a b :=
        ⟨ipsSmul h, ipsIp h, by simp [t2, Fin.snoc]⟩
      rw [realize_isSndBF hN _ hp2]
      simpa [t2, Fin.snoc] using hpeq

theorem realize_inXBF {h : ZFSet.{0}} (hh : IsIPS N h) (xs : Fin 2 → {x // x ∈ N})
    (h0 : (xs 0).1 = h) :
    (letI := setStr N; inXBF.Realize default xs) ↔ (xs 1).1 ∈ ipsX h := by
  let := setStr N
  have : SetStructure Lset {x // x ∈ N} (memN N) := Lset.setStructureOf _
  simp only [inXBF, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex,
    Forcing.Term.realize_mem, bv, Term.realize_var, Sum.elim_inr, memN]
  constructor
  · rintro ⟨X, hX, hxX⟩
    have hXeq := (realize_ipsXBF hN hh _ (by simpa [Fin.snoc] using h0)).1 hX
    change X.1 = ipsX h at hXeq
    change (xs 1).1 ∈ X.1 at hxX
    exact hXeq ▸ hxX
  · intro hxX
    refine ⟨⟨ipsX h, hh.ipsX_mem_N hN⟩, ?_, by simpa [Fin.snoc] using hxX⟩
    rw [realize_ipsXBF hN hh _ (by simpa [Fin.snoc] using h0)]
    rfl

theorem realize_vaddEqBF {h : ZFSet.{0}} (hh : IsIPS N h) (xs : Fin 4 → {x // x ∈ N})
    (h0 : (xs 0).1 = h) (h1 : (xs 1).1 ∈ ipsX h) (h2 : (xs 2).1 ∈ ipsX h) :
    (letI := setStr N; vaddEqBF.Realize default xs) ↔ (xs 3).1 = vadd h (xs 1).1 (xs 2).1 := by
  let := setStr N
  simp only [vaddEqBF, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex,
    realize_pairPairInBF hN]
  constructor
  · rintro ⟨f, hf, hmem⟩
    have hfeq := (realize_ipsAddBF hN hh _ (by simpa [Fin.snoc] using h0)).1 hf
    change f.1 = ipsAdd h at hfeq
    change ZFSet.pair (ZFSet.pair (xs 1).1 (xs 2).1) (xs 3).1 ∈ f.1 at hmem
    rw [hfeq] at hmem
    exact (funApp_eq_of_mem hh.add_fun (ZFSet.pair_mem_prod.2 ⟨h1, h2⟩) hmem).symm
  · intro hzeq
    refine ⟨⟨ipsAdd h, hh.ipsAdd_mem_N hN⟩, ?_, ?_⟩
    · rw [realize_ipsAddBF hN hh _ (by simpa [Fin.snoc] using h0)]
      rfl
    · change ZFSet.pair (ZFSet.pair (xs 1).1 (xs 2).1) (xs 3).1 ∈ ipsAdd h
      exact (funApp_eq_iff hh.add_fun (ZFSet.pair_mem_prod.2 ⟨h1, h2⟩)).1 hzeq.symm

theorem realize_vsmulEqBF {h : ZFSet.{0}} (hh : IsIPS N h) (xs : Fin 4 → {x // x ∈ N})
    (h0 : (xs 0).1 = h) (h1 : (xs 1).1 ∈ CN N) (h2 : (xs 2).1 ∈ ipsX h) :
    (letI := setStr N; vsmulEqBF.Realize default xs) ↔ (xs 3).1 = vsmul h (xs 1).1 (xs 2).1 := by
  let := setStr N
  simp only [vsmulEqBF, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex,
    realize_pairPairInBF hN]
  constructor
  · rintro ⟨f, hf, hmem⟩
    have hfeq := (realize_ipsSmulBF hN hh _ (by simpa [Fin.snoc] using h0)).1 hf
    change f.1 = ipsSmul h at hfeq
    change ZFSet.pair (ZFSet.pair (xs 1).1 (xs 2).1) (xs 3).1 ∈ f.1 at hmem
    rw [hfeq] at hmem
    exact (funApp_eq_of_mem hh.smul_fun (ZFSet.pair_mem_prod.2 ⟨h1, h2⟩) hmem).symm
  · intro hzeq
    refine ⟨⟨ipsSmul h, hh.ipsSmul_mem_N hN⟩, ?_, ?_⟩
    · rw [realize_ipsSmulBF hN hh _ (by simpa [Fin.snoc] using h0)]
      rfl
    · change ZFSet.pair (ZFSet.pair (xs 1).1 (xs 2).1) (xs 3).1 ∈ ipsSmul h
      exact (funApp_eq_iff hh.smul_fun (ZFSet.pair_mem_prod.2 ⟨h1, h2⟩)).1 hzeq.symm

theorem realize_vipEqBF {h : ZFSet.{0}} (hh : IsIPS N h) (xs : Fin 4 → {x // x ∈ N})
    (h0 : (xs 0).1 = h) (h1 : (xs 1).1 ∈ ipsX h) (h2 : (xs 2).1 ∈ ipsX h) :
    (letI := setStr N; vipEqBF.Realize default xs) ↔ (xs 3).1 = vip h (xs 1).1 (xs 2).1 := by
  let := setStr N
  simp only [vipEqBF, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex,
    realize_pairPairInBF hN]
  constructor
  · rintro ⟨f, hf, hmem⟩
    have hfeq := (realize_ipsIpBF hN hh _ (by simpa [Fin.snoc] using h0)).1 hf
    change f.1 = ipsIp h at hfeq
    change ZFSet.pair (ZFSet.pair (xs 1).1 (xs 2).1) (xs 3).1 ∈ f.1 at hmem
    rw [hfeq] at hmem
    exact (funApp_eq_of_mem hh.ip_fun (ZFSet.pair_mem_prod.2 ⟨h1, h2⟩) hmem).symm
  · intro hceq
    refine ⟨⟨ipsIp h, hh.ipsIp_mem_N hN⟩, ?_, ?_⟩
    · rw [realize_ipsIpBF hN hh _ (by simpa [Fin.snoc] using h0)]
      rfl
    · change ZFSet.pair (ZFSet.pair (xs 1).1 (xs 2).1) (xs 3).1 ∈ ipsIp h
      exact (funApp_eq_iff hh.ip_fun (ZFSet.pair_mem_prod.2 ⟨h1, h2⟩)).1 hceq.symm

theorem realize_isZeroVecBF {h : ZFSet.{0}} (hh : IsIPS N h) (xs : Fin 2 → {x // x ∈ N})
    (h0 : (xs 0).1 = h) :
    (letI := setStr N; isZeroVecBF.Realize default xs) ↔ (xs 1).1 = vzero h := by
  let := setStr N
  simp only [isZeroVecBF, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_reindex, realize_inXBF hN hh xs h0]
  constructor
  · rintro ⟨hzX, hall⟩
    apply hh.eq_vzero_of_isZeroVec
    refine ⟨hzX, fun x hxX ↦ ?_⟩
    let xN : {u // u ∈ N} := ⟨x, hh.mem_N_of_mem_ipsX hN hxX⟩
    have hxIn : inXBF.Realize default (Fin.snoc xs xN ∘ ![0, 2]) := by
      rw [realize_inXBF hN hh _ (by simpa [Fin.snoc] using h0)]
      simpa [Fin.snoc, xN] using hxX
    have hadd := hall xN hxIn
    have heq := (realize_vaddEqBF hN hh _ (by simpa [Fin.snoc] using h0)
      (by simpa [Fin.snoc] using hzX) (by simpa [Fin.snoc, xN] using hxX)).1 hadd
    simpa [Fin.snoc, xN] using heq.symm
  · intro hzeq
    have hzX : (xs 1).1 ∈ ipsX h := hzeq ▸ hh.vzero_mem
    refine ⟨hzX, fun xN hxIn ↦ ?_⟩
    have hxX : xN.1 ∈ ipsX h := by
      simpa [Fin.snoc] using (realize_inXBF hN hh _ (by simpa [Fin.snoc] using h0)).1 hxIn
    rw [realize_vaddEqBF hN hh _ (by simpa [Fin.snoc] using h0)
      (by simpa [Fin.snoc] using hzX) (by simpa [Fin.snoc] using hxX)]
    simpa [Fin.snoc, hzeq] using (hh.vadd_vzero_left hxX).symm

end Realize

/-! ### Finite conjunction helper -/

/-- Finite conjunction `⋀_{i : Fin k} fs i` in `Lset.BoundedFormula Empty n`. -/
def bigAnd {n : ℕ} : (k : ℕ) → (Fin k → Lset.BoundedFormula Empty n) → Lset.BoundedFormula Empty n
  | 0, _ => ⊤
  | k + 1, fs => fs 0 ⊓ bigAnd k (fun i ↦ fs i.succ)

theorem realize_bigAnd {M : Type*} [Lset.Structure M] {n : ℕ} (k : ℕ)
    (fs : Fin k → Lset.BoundedFormula Empty n) (xs : Fin n → M) :
    (bigAnd k fs).Realize default xs ↔ ∀ i : Fin k, (fs i).Realize default xs := by
  induction k with
  | zero => simp [bigAnd]
  | succ k ih => simp only [bigAnd, BoundedFormula.realize_inf, ih, Fin.forall_fin_succ]

end OnbCohen.Hilbert
