import OnbCohen.HS.DCEnumV

/-!
# L11 step 4 (in `S` and `N`): reflecting `Ė` and enumerating `Ż^G` (Push H2d)

Design `hs-design.md` §11 C3 (with amendments).

## Main definitions
* `chkAt`, `oneAt`, `pairSetOneNameAt`, `pairNameEqAt`, `pairEntryAt`: named `L⁺`-formulas for
  `hsData.chk`, `hsData.one`, `hsData.oneName {s, t}`, `Cohen.pairName hsData s t`, and pair-name
  entries `(opN (chk n) a, r) ∈ E`.
* `dcEnumF`: the `L⁺`-formula reflecting `exists_enumName_V` into an elementary hull `S` with
  parameters `Z = zOrbit c e` and `w = ω`.
* `dcEnumHitF`: the `L⁺`-formula defining the dense set `{q : ∃ n ∈ ω, ∃ r, q ≤ r ∧
  (opN (chk n) a, r) ∈ Ed}` for `a ∈ zOrbit c e ∩ S`.

## Main results
* `snd_mem_hull_of_pairName_mem_hull`: if `σ ∈ S` and `opN σ τ ∈ S`, then `τ ∈ S`.
* `exists_enumName_hull`: reflects `exists_enumName_V` into `S`, producing `Ed : S`.
* `exists_dcEnum`: evaluates `Ed` at a generic `G` to obtain `F = (coll Ed)^G ∈ modelNOf S G`,
  a function from a subset of `ω` onto `(coll Zs)^G`.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Forcing.Named OnbCohen.Cohen

/-- The ordered-pair name (`Cohen.pairName` at `hsData`). -/
local notation "opN" => Cohen.pairName hsData

/-! ### Named `L⁺`-formulas for `chk`, `one`, `pairName`, and entries of `Ė` -/

/-- `y = hsData.chk x` for arbitrary variable names. -/
noncomputable def chkAt (x y : String) : (Lset.sum (Lfrc hsData)).Formula String :=
  Relations.formula₂ (Sum.inr hsData.rChk) (Term.var x) (Term.var y)

/-- `o = hsData.one` for an arbitrary variable name. -/
noncomputable def oneAt (o : String) : (Lset.sum (Lfrc hsData)).Formula String :=
  Relations.formula₁ (Sum.inr hsData.rOne) (Term.var o)

@[simp]
theorem realize_chkAt (x y : String) (v : String → ZFSet.{0}) :
    (chkAt x y).Realize v ↔ v y = hsData.chk (v x) := by
  simp [chkAt, Formula.Realize, Relations.formula₂, Relations.formula,
    Relations.boundedFormula, BoundedFormula.Realize]

@[simp]
theorem realize_oneAt (o : String) (v : String → ZFSet.{0}) :
    (oneAt o).Realize v ↔ v o = hsData.one := by
  simp [oneAt, Formula.Realize, Relations.formula₁, Relations.formula,
    Relations.boundedFormula, BoundedFormula.Realize]

/-- `y = hsData.oneName {s, t}` (free variables `"y"`, `"s"`, `"t"`). -/
noncomputable def pairSetOneNameF : (Lset.sum (Lfrc hsData)).Formula String :=
  allF "z" ((memF "z" "y").iff
    (exF "o" (oneAt "o" ⊓ (pairEqAt "z" "s" "o" ⊔ pairEqAt "z" "t" "o"))))

theorem realize_pairSetOneNameF (v : String → ZFSet.{0}) :
    pairSetOneNameF.Realize v ↔ v "y" = hsData.oneName {v "s", v "t"} := by
  simp only [pairSetOneNameF, realize_allF, Formula.realize_iff, realize_memF, realize_exF,
    Formula.realize_inf, Formula.realize_sup, realize_oneAt, realize_pairEqAt,
    Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne]
  rw [ZFSet.ext_iff]
  refine forall_congr' fun z ↦ iff_congr Iff.rfl ?_
  rw [SymForcingData.mem_oneName]
  constructor
  · rintro ⟨o, rfl, h | h⟩
    · exact ⟨v "s", ZFSet.mem_pair.2 (Or.inl rfl), h⟩
    · exact ⟨v "t", ZFSet.mem_pair.2 (Or.inr rfl), h⟩
  · rintro ⟨a, ha, rfl⟩
    rcases ZFSet.mem_pair.1 ha with rfl | rfl
    · exact ⟨hsData.one, rfl, Or.inl rfl⟩
    · exact ⟨hsData.one, rfl, Or.inr rfl⟩

/-- `y = hsData.oneName {s, t}` for arbitrary variable names. -/
noncomputable def pairSetOneNameAt (y s t : String) : (Lset.sum (Lfrc hsData)).Formula String :=
  pairSetOneNameF.relabel fun k ↦ if k = "s" then s else if k = "t" then t else y

@[simp]
theorem realize_pairSetOneNameAt (y s t : String) (v : String → ZFSet.{0}) :
    (pairSetOneNameAt y s t).Realize v ↔ v y = hsData.oneName {v s, v t} := by
  rw [pairSetOneNameAt, Formula.realize_relabel, realize_pairSetOneNameF]
  simp

/-- `y = opN s t` (free variables `"y"`, `"s"`, `"t"`). -/
noncomputable def pairNameF : (Lset.sum (Lfrc hsData)).Formula String :=
  exF "u" (exF "v"
    (pairSetOneNameAt "u" "s" "s" ⊓ pairSetOneNameAt "v" "s" "t" ⊓ pairSetOneNameAt "y" "u" "v"))

theorem realize_pairNameF (v : String → ZFSet.{0}) :
    pairNameF.Realize v ↔ v "y" = opN (v "s") (v "t") := by
  simp only [pairNameF, realize_exF, Formula.realize_inf, realize_pairSetOneNameAt,
    Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne]
  constructor
  · rintro ⟨u, w, ⟨rfl, rfl⟩, hy⟩
    exact hy
  · intro hy
    exact ⟨hsData.oneName {v "s", v "s"}, hsData.oneName {v "s", v "t"}, ⟨rfl, rfl⟩, hy⟩

/-- `y = opN s t` for arbitrary variable names. -/
noncomputable def pairNameEqAt (y s t : String) : (Lset.sum (Lfrc hsData)).Formula String :=
  pairNameF.relabel fun k ↦ if k = "s" then s else if k = "t" then t else y

@[simp]
theorem realize_pairNameEqAt (y s t : String) (v : String → ZFSet.{0}) :
    (pairNameEqAt y s t).Realize v ↔ v y = opN (v s) (v t) := by
  rw [pairNameEqAt, Formula.realize_relabel, realize_pairNameF]
  simp

/-- `(opN (chk n) a, r) ∈ E` (free variables `"n"`, `"a"`, `"r"`, `"E"`). -/
noncomputable def pairEntryF : (Lset.sum (Lfrc hsData)).Formula String :=
  exF "c" (chkAt "n" "c" ⊓ exF "t" (pairNameEqAt "t" "c" "a" ⊓ pairAt hsData "t" "r" "E"))

theorem realize_pairEntryF (v : String → ZFSet.{0}) :
    pairEntryF.Realize v ↔ ZFSet.pair (opN (hsData.chk (v "n")) (v "a")) (v "r") ∈ v "E" := by
  simp only [pairEntryF, realize_exF, Formula.realize_inf, realize_chkAt, realize_pairNameEqAt,
    realize_pairAt, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
    Function.update_of_ne]
  constructor
  · rintro ⟨c, rfl, t, rfl, h⟩
    exact h
  · intro h
    exact ⟨hsData.chk (v "n"), rfl, opN (hsData.chk (v "n")) (v "a"), rfl, h⟩

/-- `(opN (chk n) a, r) ∈ E` for arbitrary variable names. -/
noncomputable def pairEntryAt (n a r E : String) : (Lset.sum (Lfrc hsData)).Formula String :=
  pairEntryF.relabel fun k ↦
    if k = "n" then n else if k = "a" then a else if k = "r" then r else E

@[simp]
theorem realize_pairEntryAt (n a r E : String) (v : String → ZFSet.{0}) :
    (pairEntryAt n a r E).Realize v ↔
      ZFSet.pair (opN (hsData.chk (v n)) (v a)) (v r) ∈ v E := by
  rw [pairEntryAt, Formula.realize_relabel, realize_pairEntryF]
  simp

/-- `x = (opN (chk n) a, r)` (free variables `"x"`, `"n"`, `"a"`, `"r"`). -/
noncomputable def pairEntryEqF : (Lset.sum (Lfrc hsData)).Formula String :=
  exF "c" (chkAt "n" "c" ⊓ exF "t" (pairNameEqAt "t" "c" "a" ⊓ pairEqAt "x" "t" "r"))

theorem realize_pairEntryEqF (v : String → ZFSet.{0}) :
    pairEntryEqF.Realize v ↔
      v "x" = ZFSet.pair (opN (hsData.chk (v "n")) (v "a")) (v "r") := by
  simp only [pairEntryEqF, realize_exF, Formula.realize_inf, realize_chkAt, realize_pairNameEqAt,
    realize_pairEqAt, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
    Function.update_of_ne]
  constructor
  · rintro ⟨c, rfl, t, rfl, h⟩
    exact h
  · intro h
    exact ⟨hsData.chk (v "n"), rfl, opN (hsData.chk (v "n")) (v "a"), rfl, h⟩

/-- `x = (opN (chk n) a, r)` for arbitrary variable names. -/
noncomputable def pairEntryEqAt (x n a r : String) : (Lset.sum (Lfrc hsData)).Formula String :=
  pairEntryEqF.relabel fun k ↦
    if k = "x" then x else if k = "n" then n else if k = "a" then a else r

@[simp]
theorem realize_pairEntryEqAt (x n a r : String) (v : String → ZFSet.{0}) :
    (pairEntryEqAt x n a r).Realize v ↔
      v x = ZFSet.pair (opN (hsData.chk (v n)) (v a)) (v r) := by
  rw [pairEntryEqAt, Formula.realize_relabel, realize_pairEntryEqF]
  simp

/-- If `σ ∈ S` and `opN σ τ ∈ S`, then `τ ∈ S`. -/
theorem snd_mem_hull_of_pairName_mem_hull
    (S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0})
    {σ τ : ZFSet.{0}} (hσ : σ ∈ S) (h : opN σ τ ∈ S) : τ ∈ S := by
  let v : String → S := fun k ↦ if k = "s" then ⟨σ, hσ⟩ else ⟨opN σ τ, h⟩
  obtain ⟨b, hb⟩ := Hull.exists_mem_of_realize S (pairNameEqAt "y" "s" "t") "t" v
    ⟨τ, by simp [v]⟩
  simp only [realize_pairNameEqAt, Function.update_self, ne_eq, String.reduceEq,
    not_false_eq_true, Function.update_of_ne, Function.comp_apply, v, ↓reduceIte] at hb
  exact (pairName_injective hb).2 ▸ b.2

/-! ### Reflection of `exists_enumName_V` into the hull `S` -/

/-- Compatibility `∃ q ∈ P, q ≤ r ∧ q ≤ r'` (free variables `"r"`, `"r'"`). -/
noncomputable def compatCondF : (Lset.sum (Lfrc hsData)).Formula String :=
  exF "q" (PAt hsData "q" ⊓ leAt hsData "q" "r" ⊓ leAt hsData "q" "r'")

@[simp]
theorem realize_compatCondF (v : String → ZFSet.{0}) :
    compatCondF.Realize v ↔
      ∃ q ∈ hsData.P, hsData.le q (v "r") ∧ hsData.le q (v "r'") := by
  simp only [compatCondF, realize_exF, Formula.realize_inf, realize_PAt, realize_leAt,
    Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne,
    and_assoc]

/-- Shape clause of `dcEnumF` (free variables `"E"`, `"Z"`, `"w"`). -/
noncomputable def dcEnumShapeF : (Lset.sum (Lfrc hsData)).Formula String :=
  allF "x" (memF "x" "E" ⟹
    exF "n" (memF "n" "w" ⊓ exF "a" (memF "a" "Z" ⊓
      exF "r" (PAt hsData "r" ⊓ pairEntryEqAt "x" "n" "a" "r"))))

theorem realize_dcEnumShapeF (v : String → ZFSet.{0}) :
    dcEnumShapeF.Realize v ↔
      ∀ x ∈ v "E", ∃ n ∈ v "w", ∃ a ∈ v "Z", ∃ r ∈ hsData.P,
        x = ZFSet.pair (opN (hsData.chk n) a) r := by
  simp only [dcEnumShapeF, realize_allF, Formula.realize_imp, realize_memF, realize_exF,
    Formula.realize_inf, realize_PAt, realize_pairEntryEqAt, Function.update_self, ne_eq,
    String.reduceEq, not_false_eq_true, Function.update_of_ne]

/-- Functional clause of `dcEnumF` (free variables `"E"`, `"w"`). -/
noncomputable def dcEnumFuncF : (Lset.sum (Lfrc hsData)).Formula String :=
  allF "n" (memF "n" "w" ⟹ allF "a" (allF "a'" (allF "r" (allF "r'" (
    PAt hsData "r" ⟹ PAt hsData "r'" ⟹
      pairEntryAt "n" "a" "r" "E" ⟹ pairEntryAt "n" "a'" "r'" "E" ⟹
      compatCondF ⟹ eqF "a" "a'")))))

theorem realize_dcEnumFuncF (v : String → ZFSet.{0}) :
    dcEnumFuncF.Realize v ↔
      ∀ n ∈ v "w", ∀ a a' r r', r ∈ hsData.P → r' ∈ hsData.P →
        ZFSet.pair (opN (hsData.chk n) a) r ∈ v "E" →
        ZFSet.pair (opN (hsData.chk n) a') r' ∈ v "E" →
        (∃ q ∈ hsData.P, hsData.le q r ∧ hsData.le q r') → a = a' := by
  simp only [dcEnumFuncF, realize_allF, Formula.realize_imp, realize_memF, realize_PAt,
    realize_pairEntryAt, realize_compatCondF, realize_eqF, Function.update_self, ne_eq,
    String.reduceEq, not_false_eq_true, Function.update_of_ne]

/-- Onto clause of `dcEnumF` (free variables `"E"`, `"Z"`, `"w"`). -/
noncomputable def dcEnumOntoF : (Lset.sum (Lfrc hsData)).Formula String :=
  allF "a" (memF "a" "Z" ⟹ allF "p" (PAt hsData "p" ⟹
    exF "q" (PAt hsData "q" ⊓ leAt hsData "q" "p" ⊓
      exF "n" (memF "n" "w" ⊓ exF "r" (PAt hsData "r" ⊓ leAt hsData "q" "r" ⊓
        pairEntryAt "n" "a" "r" "E")))))

theorem realize_dcEnumOntoF (v : String → ZFSet.{0}) :
    dcEnumOntoF.Realize v ↔
      ∀ a ∈ v "Z", ∀ p ∈ hsData.P, ∃ q ∈ hsData.P, hsData.le q p ∧
        ∃ n ∈ v "w", ∃ r ∈ hsData.P, hsData.le q r ∧
          ZFSet.pair (opN (hsData.chk n) a) r ∈ v "E" := by
  simp only [dcEnumOntoF, realize_allF, Formula.realize_imp, realize_memF, realize_PAt,
    realize_exF, Formula.realize_inf, realize_leAt, realize_pairEntryAt, Function.update_self,
    ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, and_assoc]

/-- The `L⁺`-formula expressing that `"E"` is an HS name whose elements are pairs
`(opN (chk n) a, r)` with `n ∈ w`, `a ∈ Z`, `r ∈ P`, syntactically functional on compatible
conditions, and densely onto `Z` (free variables `"E"`, `"Z"`, `"w"`). -/
noncomputable def dcEnumF : (Lset.sum (Lfrc hsData)).Formula String :=
  isNameAt hsData "E" ⊓ hsAt hsData "E" ⊓ dcEnumShapeF ⊓ dcEnumFuncF ⊓ dcEnumOntoF

theorem realize_dcEnumF (v : String → ZFSet.{0}) :
    dcEnumF.Realize v ↔
      hsData.IsName (v "E") ∧ hsData.HS (v "E") ∧
      (∀ x ∈ v "E", ∃ n ∈ v "w", ∃ a ∈ v "Z", ∃ r ∈ hsData.P,
        x = ZFSet.pair (opN (hsData.chk n) a) r) ∧
      (∀ n ∈ v "w", ∀ a a' r r', r ∈ hsData.P → r' ∈ hsData.P →
        ZFSet.pair (opN (hsData.chk n) a) r ∈ v "E" →
        ZFSet.pair (opN (hsData.chk n) a') r' ∈ v "E" →
        (∃ q ∈ hsData.P, hsData.le q r ∧ hsData.le q r') → a = a') ∧
      ∀ a ∈ v "Z", ∀ p ∈ hsData.P, ∃ q ∈ hsData.P, hsData.le q p ∧
        ∃ n ∈ v "w", ∃ r ∈ hsData.P, hsData.le q r ∧
          ZFSet.pair (opN (hsData.chk n) a) r ∈ v "E" := by
  simp only [dcEnumF, Formula.realize_inf, realize_isNameAt, realize_hsAt, realize_dcEnumShapeF,
    realize_dcEnumFuncF, realize_dcEnumOntoF, and_assoc]

/-- **Reflected `exists_enumName_V`**: inside a countable hull `S`, there exists an HS name
`Ed : S` satisfying the shape, functionality, and onto clauses for `zOrbit c e`. -/
theorem exists_enumName_hull {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}}
    [Countable S] (hS : HSHull S) {c e : S} {α : Stage} {E : Finset Label}
    (he : e.1 = labsetZ E) (hα : ⊥ < α) (hE : ∀ ℓ ∈ E, ℓ.1 < α)
    (hc : ∀ z ∈ c.1, z ∈ S ∧ hsData.IsName z ∧ hsData.HS z ∧ LowFix α z) :
    ∃ Ed : S, hsData.IsName Ed.1 ∧ hsData.HS Ed.1 ∧
      (∀ x ∈ Ed.1, ∃ (n : ℕ) (a : ZFSet.{0}) (r : HCond), a ∈ zOrbit c.1 e.1 ∧
        x = ZFSet.pair (opN (hsData.chk (natZ n)) a) (code r)) ∧
      (∀ (n : ℕ) (a a' : ZFSet.{0}) (r r' : HCond),
        ZFSet.pair (opN (hsData.chk (natZ n)) a) (code r) ∈ Ed.1 →
        ZFSet.pair (opN (hsData.chk (natZ n)) a') (code r') ∈ Ed.1 →
        HCond.Compatible r r' → a = a') ∧
      ∀ a ∈ zOrbit c.1 e.1, ∀ p : HCond, ∃ (q : HCond) (n : ℕ) (r : HCond),
        p ⊆ q ∧ r ⊆ q ∧ ZFSet.pair (opN (hsData.chk (natZ n)) a) (code r) ∈ Ed.1 := by
  have hcnt : ∃ g : ℕ → ZFSet.{0}, ∀ y ∈ c.1, ∃ n, g n = y := by
    have : Nonempty S := ⟨⟨∅, Hull.empty_mem S⟩⟩
    obtain ⟨f, hf⟩ := exists_surjective_nat S
    refine ⟨fun n ↦ (f n).1, fun y hy ↦ ?_⟩
    obtain ⟨n, hn⟩ := hf ⟨y, (hc y hy).1⟩
    exact ⟨n, congrArg Subtype.val hn⟩
  obtain ⟨EdV, hNameV, hHSV, hShapeV, hFuncV, hOntoV⟩ :=
    exists_enumName_V he hα hE hcnt fun z hz ↦ ⟨(hc z hz).2.1, (hc z hz).2.2.1, (hc z hz).2.2.2⟩
  let v : String → S := fun k ↦
    if k = "Z" then ⟨zOrbit c.1 e.1, zOrbit_mem_hull S c.2 e.2⟩
    else ⟨ZFSet.omega, hS.omega_mem⟩
  obtain ⟨Ed, hEd⟩ := Hull.exists_mem_of_realize S dcEnumF "E" v ⟨EdV, by
    rw [realize_dcEnumF]
    simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
      Function.update_of_ne, Function.comp_apply, v, ↓reduceIte]
    refine ⟨hNameV, hHSV, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨n, a, r, ha, rfl⟩ := hShapeV x hx
      exact ⟨natZ n, mem_omega_iff.2 ⟨n, rfl⟩, a, ha, code r, code_mem_hsP r, rfl⟩
    · intro nw hnw a a' r r' hr hr' h1 h2 ⟨q, hqP, hqr, hqr'⟩
      obtain ⟨n, rfl⟩ := mem_omega_iff.1 hnw
      obtain ⟨r₀, rfl⟩ := mem_hsP.1 hr
      obtain ⟨r₀', rfl⟩ := mem_hsP.1 hr'
      obtain ⟨q₀, rfl⟩ := mem_hsP.1 hqP
      exact hFuncV n a a' r₀ r₀' h1 h2
        (HCond.compatible_of_subset (le_code_iff.1 hqr) (le_code_iff.1 hqr'))
    · intro a ha p hp
      obtain ⟨p₀, rfl⟩ := mem_hsP.1 hp
      obtain ⟨q₀, n, r₀, hpq, hrq, hmem⟩ := hOntoV a ha p₀
      exact ⟨code q₀, code_mem_hsP q₀, le_code_iff.2 hpq, natZ n, mem_omega_iff.2 ⟨n, rfl⟩,
        code r₀, code_mem_hsP r₀, le_code_iff.2 hrq, hmem⟩⟩
  rw [realize_dcEnumF] at hEd
  simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
    Function.update_of_ne, Function.comp_apply, v, ↓reduceIte] at hEd
  obtain ⟨hName, hHS, hShape, hFunc, hOnto⟩ := hEd
  refine ⟨Ed, hName, hHS, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨nw, hnw, a, ha, r, hr, rfl⟩ := hShape x hx
    obtain ⟨n, rfl⟩ := mem_omega_iff.1 hnw
    obtain ⟨r₀, rfl⟩ := mem_hsP.1 hr
    exact ⟨n, a, r₀, ha, rfl⟩
  · intro n a a' r r' h1 h2 hcomp
    exact hFunc (natZ n) (mem_omega_iff.2 ⟨n, rfl⟩) a a' (code r) (code r')
      (code_mem_hsP r) (code_mem_hsP r') h1 h2
      ⟨code (r ∪ r'), code_mem_hsP _, le_code_iff.2 (HCond.subset_union_left r r'),
        le_code_iff.2 (HCond.subset_union_right hcomp)⟩
  · intro a ha p
    obtain ⟨q, hqP, hqp, nw, hnw, r, hrP, hqr, hmem⟩ := hOnto a ha (code p) (code_mem_hsP p)
    obtain ⟨q₀, rfl⟩ := mem_hsP.1 hqP
    obtain ⟨n, rfl⟩ := mem_omega_iff.1 hnw
    obtain ⟨r₀, rfl⟩ := mem_hsP.1 hrP
    exact ⟨q₀, n, r₀, le_code_iff.1 hqp, le_code_iff.1 hqr, hmem⟩

/-! ### Evaluation in `N = modelNOf S G` -/

/-- The `L⁺`-formula `∃ n ∈ w, ∃ r ∈ P, x ≤ r ∧ (opN (chk n) a, r) ∈ E` (free variables `"x"`,
`"a"`, `"E"`, `"w"`). -/
noncomputable def dcEnumHitF : (Lset.sum (Lfrc hsData)).Formula String :=
  exF "n" (memF "n" "w" ⊓ exF "r" (PAt hsData "r" ⊓ leAt hsData "x" "r" ⊓
    pairEntryAt "n" "a" "r" "E"))

theorem realize_dcEnumHitF (v : String → ZFSet.{0}) :
    dcEnumHitF.Realize v ↔
      ∃ n ∈ v "w", ∃ r ∈ hsData.P, hsData.le (v "x") r ∧
        ZFSet.pair (opN (hsData.chk n) (v "a")) r ∈ v "E" := by
  simp only [dcEnumHitF, realize_exF, Formula.realize_inf, realize_memF, realize_PAt,
    realize_leAt, realize_pairEntryAt, Function.update_self, ne_eq, String.reduceEq,
    not_false_eq_true, Function.update_of_ne, and_assoc]

/-- **L11 step 4 (in `N`).** There exists a set `F ∈ modelNOf S G` that is a function from a
subset of `ω` onto `(coll Zs)^G`. -/
theorem exists_dcEnum {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
    {G : Set (Hull.Model S)} (hS : HSHull S) (hG : IsGenericM S G) {c e Zs : S} {α : Stage}
    {E : Finset Label} (he : e.1 = labsetZ E) (hZ : Zs.1 = zName c.1 e.1) (hα : ⊥ < α)
    (_hαS : StIn S α) (hE : ∀ ℓ ∈ E, ℓ.1 < α ∧ StIn S ℓ.1)
    (hc : ∀ z ∈ c.1, z ∈ S ∧ hsData.IsName z ∧ hsData.HS z ∧ LowFix α z) :
    ∃ F ∈ modelNOf S G,
      (∀ x ∈ F, ∃ n : ℕ, ∃ y ∈ val (GzOf S G) (coll S Zs).1, x = ZFSet.pair (natZ n) y) ∧
      (∀ n y y', ZFSet.pair n y ∈ F → ZFSet.pair n y' ∈ F → y = y') ∧
      ∀ y ∈ val (GzOf S G) (coll S Zs).1, ∃ n : ℕ, ZFSet.pair (natZ n) y ∈ F := by
  have hcN : ∀ z ∈ c.1, hsData.IsName z := fun z hz ↦ (hc z hz).2.1
  obtain ⟨Ed, hName, hHS, hShape, hFunc, hOnto⟩ :=
    exists_enumName_hull hS he hα (fun ℓ hℓ ↦ (hE ℓ hℓ).1) hc
  let F : ZFSet.{0} := val (GzOf S G) (coll S Ed).1
  have hmemF : ∀ x ∈ F, ∃ (n : ℕ) (a : S) (r : HCond),
      a.1 ∈ zOrbit c.1 e.1 ∧ r ∈ condG S G ∧
      ZFSet.pair (opN (hsData.chk (natZ n)) a.1) (code r) ∈ Ed.1 ∧
      x = ZFSet.pair (natZ n) (val (GzOf S G) (coll S a).1) := by
    intro x hx
    obtain ⟨τ, p, hτp, hpG, rfl⟩ := (mem_val_coll S hName x).1 hx
    obtain ⟨n, a, r, ha_orb, heq⟩ := hShape _ hτp
    obtain ⟨hτ_eq, hp_eq⟩ := ZFSet.pair_inj.1 heq
    have hrG : r ∈ condG S G := by
      have hpS : code r ∈ S := hp_eq ▸ p.2
      exact ⟨hpS, (show (⟨code r, hpS⟩ : S) = p from Subtype.ext hp_eq.symm) ▸ hpG⟩
    have hchkS : hsData.chk (natZ n) ∈ S := chk_mem_hull S (Hull.natZ_mem S n)
    have haS : a ∈ S := snd_mem_hull_of_pairName_mem_hull S hchkS (hτ_eq ▸ τ.2)
    let aS : S := ⟨a, haS⟩
    have haN : hsData.IsName aS.1 := isName_of_mem_zOrbit hcN ha_orb
    have hval : val (GzOf S G) (coll S τ).1 =
        ZFSet.pair (natZ n) (val (GzOf S G) (coll S aS).1) := by
      have hτS : τ = ⟨_, pairName_mem_hull ⟨_, hchkS⟩ aS⟩ := Subtype.ext hτ_eq
      have h1 : val (GzOf S G) (coll S ⟨hsData.chk (natZ n), hchkS⟩).1 = natZ n :=
        (val_coll_chk_of hG ⟨natZ n, Hull.natZ_mem S n⟩).trans (Hull.collapse_natZ S n)
      rw [hτS, val_coll_pairName hG (hsData.isName_check _) haN, h1]
    exact ⟨n, aS, r, ha_orb, hrG, heq ▸ hτp, hval⟩
  refine ⟨F, val_coll_mem_modelNOf hName hHS, ?_, ?_, ?_⟩
  · -- Range and domain shape
    intro x hx
    obtain ⟨n, a, -, ha_orb, -, -, rfl⟩ := hmemF x hx
    exact ⟨n, val (GzOf S G) (coll S a).1, (mem_val_coll_zName hG hZ hcN).2 ⟨a, ha_orb, rfl⟩, rfl⟩
  · -- Functional
    intro m y y' h1 h2
    obtain ⟨n, a, r, -, hrG, hEd1, he1⟩ := hmemF _ h1
    obtain ⟨n', a', r', -, hr'G, hEd2, he2⟩ := hmemF _ h2
    obtain ⟨hm1, rfl⟩ := ZFSet.pair_inj.1 he1
    obtain ⟨hm2, rfl⟩ := ZFSet.pair_inj.1 he2
    obtain rfl : n = n' := natZ_injective (hm1.symm.trans hm2)
    have ha_eq : a.1 = a'.1 := hFunc n a.1 a'.1 r r' hEd1 hEd2 (condG_compatible hG hrG hr'G)
    rw [Subtype.ext ha_eq]
  · -- Onto `(coll Zs)^G`
    intro y hy
    obtain ⟨a, ha_orb, rfl⟩ := (mem_val_coll_zName hG hZ hcN).1 hy
    let Q : ZFSet.{0} → Prop := fun q' ↦
      ∃ n ∈ ZFSet.omega, ∃ r ∈ hsData.P, hsData.le q' r ∧
        ZFSet.pair (opN (hsData.chk n) a.1) r ∈ Ed.1
    let v : String → S := fun k ↦
      if k = "A" then ⟨hsP, P_mem_hull S⟩
      else if k = "a" then a
      else if k = "E" then Ed
      else ⟨ZFSet.omega, hS.omega_mem⟩
    have hφ : ∀ q' b : ZFSet.{0},
        dcEnumHitF.Realize (Function.update (Function.update (Subtype.val ∘ v) "y" b) "x" q') ↔
          Q q' := fun q' b ↦ by
      rw [realize_dcEnumHitF]
      simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
        Function.update_of_ne, Function.comp_apply, v, ↓reduceIte, Q]
    have hd : ∀ p : HCond, ∃ q : HCond, p ⊆ q ∧ Q (code q) := fun p ↦ by
      obtain ⟨q, n, r, hpq, hrq, hmem⟩ := hOnto a.1 ha_orb p
      exact ⟨q, hpq, natZ n, mem_omega_iff.2 ⟨n, rfl⟩, code r, code_mem_hsP r,
        le_code_iff.2 hrq, hmem⟩
    obtain ⟨q, hqG, nw, hnw, r', hr'P, hqr, hmem⟩ :=
      exists_condG_of_dense hG dcEnumHitF v rfl Q hφ hd
    obtain ⟨n, rfl⟩ := mem_omega_iff.1 hnw
    obtain ⟨r, rfl⟩ := mem_hsP.1 hr'P
    have hrG : r ∈ condG S G := condG_down hS.omega_mem hG hqG (le_code_iff.1 hqr)
    have hchkS : hsData.chk (natZ n) ∈ S := chk_mem_hull S (Hull.natZ_mem S n)
    let τ : S := ⟨_, pairName_mem_hull ⟨_, hchkS⟩ a⟩
    have hval : val (GzOf S G) (coll S τ).1 =
        ZFSet.pair (natZ n) (val (GzOf S G) (coll S a).1) := by
      have h1 : val (GzOf S G) (coll S ⟨hsData.chk (natZ n), hchkS⟩).1 = natZ n :=
        (val_coll_chk_of hG ⟨natZ n, Hull.natZ_mem S n⟩).trans (Hull.collapse_natZ S n)
      rw [val_coll_pairName hG (hsData.isName_check _) (isName_of_mem_zOrbit hcN ha_orb), h1]
    refine ⟨n, (mem_val_coll S hName _).2 ⟨τ, ⟨code r, hrG.1⟩, hmem, hrG.2, hval.symm⟩⟩

end OnbCohen.HS
