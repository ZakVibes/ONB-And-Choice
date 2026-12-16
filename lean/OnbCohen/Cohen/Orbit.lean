import OnbCohen.Cohen.Group

/-!
# The orbit name at V and hull level (A4, `exists_orbit_name`)

Push 22 (Stage 4 design §4 row `exists_orbit_name`, §7 amendment A4).

## Main definitions
* `orbitName x q e`: the orbit name `{(actName π x, code (π • q)) : π ∈ cohenSg e}` (for `e`
  coding a finite set `D`, `cohenSg e = fix D`, e.g. `e = finsetZ D`).

## Main results
* `isHF_finsetZ`, `finsetZ_mem_hull`: `finsetZ D` is hereditarily finite, hence lies in every
  elementary hull `S`.
* `isName_orbitName`, `le_sym_orbitName`, `fix_le_sym_orbitName`, `hs_orbitName`,
  `hs_orbitName_of_eq_fix`: `orbitName x q e` is a name, literally fixed by `cohenSg e` (`fix D`),
  and HS whenever `x` is HS and `cohenSg e ∈ cohenData.F` (automatic when `cohenSg e = fix D`).
* `orbitName_mem_hull`: `orbitName x q e ∈ S` whenever `x, e ∈ S` (uniquely defined by an
  `Lset.sum (Lfrc cohenData)`-formula using `inSg`, `actR`, `cactR` from `x`, `code q`, `e`).
* `exists_mem_hull_of_pair_mem_orbitName`, `exists_mem_GrS_of_pair_mem_orbitName`: for every hull
  pair `(τ, r) ∈ orbitName x q e` with `τ, r ∈ S`, Tarski–Vaught extracts a witness `g ∈ S` with
  `cohenData.gOf g ∈ cohenSg e` (hence `π' ∈ GrS S ∩ fix D`), `τ = actName π' x`, and
  `r = code (π' • q)`.
* `mem_val_coll_orbitName`: the collapsed value at a generic `G` (for `CohenHull3 S`) consists
  precisely of the values `(coll (actName π x))^G` for `π ∈ fix D ∩ GrS S` with
  `InG (aOf S G) (π • q)`.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.Cohen

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData Named

/-! ### Finite-set codes are hereditarily finite -/

theorem isHF_finsetZ (E : Finset ℕ) : IsHF (finsetZ E) := by
  refine isHF_of_finite ?_ fun z hz ↦ ?_
  · refine (E.finite_toSet.image natZ).subset fun z hz ↦ ?_
    obtain ⟨n, hn, rfl⟩ := mem_finsetZ.1 hz
    exact ⟨n, hn, rfl⟩
  · obtain ⟨n, -, rfl⟩ := mem_finsetZ.1 hz
    exact isHF_natZ n

/-- Every finite-set code `finsetZ E` (with `cohenSg (finsetZ E) = fix E`) lies in `S`. -/
theorem finsetZ_mem_hull (S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0})
    (E : Finset ℕ) : finsetZ E ∈ S :=
  Hull.mem_of_isHF S (isHF_finsetZ E)

/-! ### The orbit name -/

/-- **The orbit name** `{(actName π x, code (π • q)) : π ∈ cohenSg e}`. When `cohenSg e = fix D`
(e.g. `e = finsetZ D`), this is the `fix D`-orbit of `(x, code q)`. -/
noncomputable def orbitName (x : ZFSet.{0}) (q : Cond Bool) (e : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.range fun π : cohenSg e ↦ ZFSet.pair (cohenData.actName π.1 x) (code (π.1 • q))

theorem mem_orbitName {x e z : ZFSet.{0}} {q : Cond Bool} :
    z ∈ orbitName x q e ↔
      ∃ π ∈ cohenSg e, z = ZFSet.pair (cohenData.actName π x) (code (π • q)) := by
  rw [orbitName, ZFSet.mem_range]
  exact ⟨fun ⟨π, h⟩ ↦ ⟨π.1, π.2, h.symm⟩, fun ⟨π, hπ, h⟩ ↦ ⟨⟨π, hπ⟩, h.symm⟩⟩

theorem pair_mem_orbitName {x e τ r : ZFSet.{0}} {q : Cond Bool} :
    ZFSet.pair τ r ∈ orbitName x q e ↔
      ∃ π ∈ cohenSg e, τ = cohenData.actName π x ∧ r = code (π • q) := by
  rw [mem_orbitName]
  simp only [ZFSet.pair_inj]

theorem isPair_of_mem_orbitName {x e z : ZFSet.{0}} {q : Cond Bool} (h : z ∈ orbitName x q e) :
    IsPair z := by
  obtain ⟨_, _, rfl⟩ := mem_orbitName.1 h
  exact isPair_pair _ _

/-- `orbitName x q e` is a name whenever `x` is a name. -/
theorem isName_orbitName {x e : ZFSet.{0}} {q : Cond Bool} (hx : cohenData.IsName x) :
    cohenData.IsName (orbitName x q e) := by
  rw [cohenData.isName_iff]
  intro z hz
  obtain ⟨π, -, rfl⟩ := mem_orbitName.1 hz
  exact ⟨_, _, rfl, code_mem_cohenP _, cohenData.isName_actName π hx⟩

/-- `orbitName x q e` is literally fixed by `cohenSg e`. -/
theorem le_sym_orbitName (x e : ZFSet.{0}) (q : Cond Bool) :
    cohenSg e ≤ cohenData.sym (orbitName x q e) := by
  refine le_sym_of_pairs (cohenSg e) (fun _ h ↦ isPair_of_mem_orbitName h) ?_
  intro ρ hρ τ r h
  obtain ⟨π, hπ, rfl, rfl⟩ := pair_mem_orbitName.1 h
  rw [← cohenData.mul_actName, cohenData_act, cact_code, ← mul_smul]
  exact pair_mem_orbitName.2 ⟨ρ * π, (cohenSg e).mul_mem hρ hπ, rfl, rfl⟩

/-- When `cohenSg e = fix D`, `orbitName x q e` is literally fixed by `fix D`. -/
theorem fix_le_sym_orbitName {x e : ZFSet.{0}} {D : Finset ℕ} (he : cohenSg e = fix D)
    (q : Cond Bool) : fix D ≤ cohenData.sym (orbitName x q e) :=
  he ▸ le_sym_orbitName x e q

/-- `orbitName x q e` is HS when `x` is HS and `cohenSg e ∈ cohenData.F`. -/
theorem hs_orbitName {x e : ZFSet.{0}} {q : Cond Bool} (hx : cohenData.HS x)
    (he : cohenSg e ∈ cohenData.F) : cohenData.HS (orbitName x q e) := by
  rw [cohenData.hs_iff]
  refine ⟨cohenData.mem_of_le _ _ he (le_sym_orbitName x e q), fun τ r h ↦ ?_⟩
  obtain ⟨π, -, rfl, -⟩ := pair_mem_orbitName.1 h
  exact cohenData.hs_actName π hx

/-- When `cohenSg e = fix D`, `orbitName x q e` is HS whenever `x` is HS. -/
theorem hs_orbitName_of_eq_fix {x e : ZFSet.{0}} {D : Finset ℕ} (he : cohenSg e = fix D)
    {q : Cond Bool} (hx : cohenData.HS x) : cohenData.HS (orbitName x q e) :=
  hs_orbitName hx (he ▸ mem_cohenData_F.2 ⟨D, le_rfl⟩)

/-! ### Hull membership and Tarski–Vaught witnesses -/

section Hull

/-- `inSg(g, e) ∧ actR(g, x, t) ∧ cactR(g, p, r)`. -/
noncomputable def orbitWitnessF : (Lset.sum (Lfrc cohenData)).Formula String :=
  cohenData.inSgAt "g" "e" ⊓ (cohenData.actRAt "g" "x" "t" ⊓ cohenData.cactRAt "g" "p" "r")

/-- `∃ g, inSg(g, e) ∧ actR(g, x, t) ∧ cactR(g, p, r)`. -/
noncomputable def orbitPairF : (Lset.sum (Lfrc cohenData)).Formula String :=
  exF "g" orbitWitnessF

/-- `∀ z, z ∈ y ↔ ∃ t r, z = (t, r) ∧ ∃ g, inSg(g, e) ∧ actR(g, x, t) ∧ cactR(g, p, r)`. -/
noncomputable def orbitNameF : (Lset.sum (Lfrc cohenData)).Formula String :=
  allF "z" ((memF "z" "y").iff (exF "t" (exF "r" (Hull.isPairF "z" "t" "r" ⊓ orbitPairF))))

@[simp]
theorem realize_orbitWitnessF (v : String → ZFSet.{0}) :
    orbitWitnessF.Realize v ↔
      cohenData.gOf (v "g") ∈ cohenSg (v "e") ∧
        v "t" = cohenData.actName (cohenData.gOf (v "g")) (v "x") ∧
        v "r" = cact (cohenData.gOf (v "g")) (v "p") := by
  simp [orbitWitnessF]

theorem realize_orbitPairF (v : String → ZFSet.{0}) :
    orbitPairF.Realize v ↔
      ∃ g : ZFSet.{0}, cohenData.gOf g ∈ cohenSg (v "e") ∧
        v "t" = cohenData.actName (cohenData.gOf g) (v "x") ∧
        v "r" = cact (cohenData.gOf g) (v "p") := by
  simp [orbitPairF, Function.update_of_ne]

/-- In V, `orbitName x q e` is uniquely defined by `orbitNameF` from `e`, `x`, `code q`. -/
theorem orbitName_mem_hull (S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0})
    {x e : ZFSet.{0}} (hx : x ∈ S) (he : e ∈ S) (q : Cond Bool) :
    orbitName x q e ∈ S := by
  let v : String → S := fun s ↦
    if s = "e" then ⟨e, he⟩
    else if s = "x" then ⟨x, hx⟩
    else ⟨code q, code_mem_hull S q⟩
  have key : ∀ c : ZFSet.{0},
      orbitNameF.Realize (Function.update (Subtype.val ∘ v) "y" c) ↔ c = orbitName x q e := by
    intro c
    simp only [orbitNameF, realize_allF, Formula.realize_iff, realize_memF, realize_exF,
      Formula.realize_inf,
      Hull.realize_isPairF (L' := Lfrc cohenData) (z := "z") (a := "t") (b := "r") (by decide)
        ⟨by decide, by decide⟩ ⟨by decide, by decide⟩,
      realize_orbitPairF, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
      Function.update_of_ne, Function.comp_apply, v, ↓reduceIte, cact_code]
    rw [ZFSet.ext_iff]
    refine forall_congr' fun z ↦ iff_congr Iff.rfl ?_
    rw [mem_orbitName]
    constructor
    · rintro ⟨τ, r, rfl, g, hg, rfl, rfl⟩
      exact ⟨cohenData.gOf g, hg, rfl⟩
    · rintro ⟨π, hπ, rfl⟩
      exact ⟨cohenData.actName π x, code (π • q), rfl, permGraph π,
        by simpa only [cohenData_gOf_permGraph] using hπ,
        by simp only [cohenData_gOf_permGraph],
        by simp only [cohenData_gOf_permGraph]⟩
  obtain ⟨b, hb⟩ := Hull.exists_mem_of_realize S orbitNameF "y" v ⟨_, (key _).2 rfl⟩
  exact (key _).1 hb ▸ b.2

/-- **Tarski–Vaught witness for hull pairs of `orbitName`**: if `(τ, r) ∈ orbitName x q e` with
`x, e, τ, r ∈ S`, then some `g ∈ S` witnesses it (`cohenData.gOf g ∈ cohenSg e`,
`τ = actName (gOf g) x`, `r = code (gOf g • q)`). -/
theorem exists_mem_hull_of_pair_mem_orbitName
    (S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0})
    {x e τ r : ZFSet.{0}} (hx : x ∈ S) (he : e ∈ S) (hτ : τ ∈ S) (hr : r ∈ S)
    {q : Cond Bool}
    (h : ZFSet.pair τ r ∈ orbitName x q e) :
    ∃ g ∈ S, cohenData.gOf g ∈ cohenSg e ∧
      τ = cohenData.actName (cohenData.gOf g) x ∧ r = code (cohenData.gOf g • q) := by
  let v : String → S := fun s ↦
    if s = "e" then ⟨e, he⟩
    else if s = "x" then ⟨x, hx⟩
    else if s = "p" then ⟨code q, code_mem_hull S q⟩
    else if s = "t" then ⟨τ, hτ⟩
    else ⟨r, hr⟩
  obtain ⟨π, hπ, hτ_eq, hr_eq⟩ := pair_mem_orbitName.1 h
  have hV : ∃ a : ZFSet.{0}, orbitWitnessF.Realize (Function.update (Subtype.val ∘ v) "g" a) := by
    refine ⟨permGraph π, ?_⟩
    simp only [realize_orbitWitnessF, Function.update_self, ne_eq, String.reduceEq,
      not_false_eq_true, Function.update_of_ne, Function.comp_apply, v, ↓reduceIte,
      cohenData_gOf_permGraph, cact_code]
    exact ⟨hπ, hτ_eq, hr_eq⟩
  obtain ⟨g, hg⟩ := Hull.exists_mem_of_realize S orbitWitnessF "g" v hV
  simp only [realize_orbitWitnessF, Function.update_self, ne_eq, String.reduceEq,
    not_false_eq_true, Function.update_of_ne, Function.comp_apply, v, ↓reduceIte,
    cact_code] at hg
  exact ⟨g.1, g.2, hg⟩

/-- **Hull-group witness for hull pairs of `orbitName`**: when `cohenSg e = fix D`, every hull
pair `(τ, r) ∈ orbitName x q e` is witnessed by some `π' ∈ fix D` with `π' ∈ GrS S`. -/
theorem exists_mem_GrS_of_pair_mem_orbitName
    (S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0})
    {x e τ r : ZFSet.{0}} (hx : x ∈ S) (he : e ∈ S) (hτ : τ ∈ S) (hr : r ∈ S)
    {D : Finset ℕ} (hsg : cohenSg e = fix D) {q : Cond Bool}
    (h : ZFSet.pair τ r ∈ orbitName x q e) :
    ∃ π' ∈ fix D, π' ∈ GrS S ∧ τ = cohenData.actName π' x ∧ r = code (π' • q) := by
  obtain ⟨g, hgS, hgD, hτ_eq, hr_eq⟩ := exists_mem_hull_of_pair_mem_orbitName S hx he hτ hr h
  exact ⟨cohenData.gOf g, hsg ▸ hgD, gOf_mem_GrS hgS, hτ_eq, hr_eq⟩

/-! ### Value of the collapsed orbit name -/

/-- **Value of the collapsed orbit name**: for `CohenHull3 S`, `IsGenericM S G`, `x, e ∈ S` with
`IsName x` and `cohenSg e = fix D`, the value of `coll (orbitName x q e)` at `G` consists of
`(coll (π • x))^G` for `π ∈ fix D ∩ GrS S` with `InG (aOf S G) (π • q)`. -/
theorem mem_val_coll_orbitName
    {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
    {G : Set (Hull.Model S)} (hS : CohenHull3 S) (hG : IsGenericM S G)
    {x e : ZFSet.{0}} (hx : x ∈ S) (hxN : cohenData.IsName x) (he : e ∈ S)
    {D : Finset ℕ} (hsg : cohenSg e = fix D) (q : Cond Bool) (z : ZFSet.{0}) :
    z ∈ val (GzOf S G) (coll S ⟨orbitName x q e, orbitName_mem_hull S hx he q⟩).1 ↔
      ∃ π ∈ fix D, ∃ hπ : π ∈ GrS S, InG (aOf S G) (π • q) ∧
        z = val (GzOf S G)
          (coll S ⟨cohenData.actName π x, actName_mem_hull_of_mem_GrS hπ hx⟩).1 := by
  rw [mem_val_coll S (isName_orbitName hxN)]
  constructor
  · rintro ⟨τ, r, hτr, hrG, rfl⟩
    obtain ⟨π, hπD, hπG, hτ_eq, hr_eq⟩ :=
      exists_mem_GrS_of_pair_mem_orbitName S hx he τ.2 r.2 hsg hτr
    have hrG' : π • q ∈ condG S G := by
      change coll S ⟨code (π • q), code_mem_hull S (π • q)⟩ ∈ G
      have : (⟨code (π • q), code_mem_hull S (π • q)⟩ : S) = r := Subtype.ext hr_eq.symm
      rwa [this]
    refine ⟨π, hπD, hπG, (inG_aOf_iff_mem_condG hS hG _).2 hrG', ?_⟩
    exact congrArg (fun a : S ↦ val (GzOf S G) (coll S a).1) (Subtype.ext hτ_eq)
  · rintro ⟨π, hπD, hπG, hπq, rfl⟩
    refine ⟨⟨cohenData.actName π x, actName_mem_hull_of_mem_GrS hπG hx⟩,
      ⟨code (π • q), code_mem_hull S (π • q)⟩,
      pair_mem_orbitName.2 ⟨π, hsg.symm ▸ hπD, rfl, rfl⟩,
      (inG_aOf_iff_mem_condG hS hG _).1 hπq, rfl⟩

end Hull

end OnbCohen.Cohen
