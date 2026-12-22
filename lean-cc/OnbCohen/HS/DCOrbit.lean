import OnbCohen.HS.Collapse

/-!
# L11 step 2: the orbit name `Ż` in `V` and in the hull `S` (Push H2c2)

Design `hs-design.md` §4 L11 step 2 and §11 C2.

## Main definitions
* `zOrbit c e`: the `hsData.sgOf e`-orbit `{π · z : z ∈ c, π ∈ hsData.sgOf e}` of `c` under
  `hsData.actName`.
* `zName c e`: the orbit name `Ż = hsData.oneName (zOrbit c e)` (`{(π · z, 1) : z ∈ c, π ∈ sg e}`).

## Main results
* `mem_zOrbit`, `mem_zName`, `pair_mem_zName`: membership characterizations of `zOrbit` and `zName`.
* `isName_zName`, `le_sym_zName`, `hs_zName`: `zName c e` is an HS name literally fixed by
  `hsData.sgOf e` whenever every member of `c` is an HS name and `hsData.sgOf e ∈ hsData.F`.
* `zOrbit_mem_hull`, `zName_mem_hull`: `zOrbit c e ∈ S` and `zName c e ∈ S` for `c, e ∈ S`
  (defined by `inSg` and `actR` via `Hull.exists_mem_of_realize`).
* `exists_mem_hull_of_mem_zOrbit`: Tarski–Vaught extracts hull witnesses `z ∈ c`, `g ∈ S` for
  every hull element `a ∈ zOrbit c e`.
* `mem_val_coll_zName`, `val_coll_mem_val_coll_zName`: evaluation of `coll (zName c e)` at a
  generic `G`. (`labsetZ_mem_hull` is already in `OnbCohen.HS.Collapse`.)
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Forcing.Named

/-! ### The orbit carrier `zOrbit` and the name `zName` -/

/-- The `hsData.sgOf e`-orbit `{π · z : z ∈ c, π ∈ hsData.sgOf e}` of `c` under `actName`. -/
noncomputable def zOrbit (c e : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.range fun p : {z // z ∈ c} × hsData.sgOf e ↦ hsData.actName p.2.1 p.1.1

/-- **The L11 step-2 name `Ż`**: `oneName {π · z : z ∈ c, π ∈ hsData.sgOf e}`. -/
noncomputable def zName (c e : ZFSet.{0}) : ZFSet.{0} :=
  hsData.oneName (zOrbit c e)

theorem mem_zOrbit {c e a : ZFSet.{0}} :
    a ∈ zOrbit c e ↔ ∃ z ∈ c, ∃ π ∈ hsData.sgOf e, a = hsData.actName π z := by
  rw [zOrbit, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨z, hz⟩, ⟨π, hπ⟩⟩, rfl⟩
    exact ⟨z, hz, π, hπ, rfl⟩
  · rintro ⟨z, hz, π, hπ, rfl⟩
    exact ⟨⟨⟨z, hz⟩, ⟨π, hπ⟩⟩, rfl⟩

theorem mem_zName {c e x : ZFSet.{0}} :
    x ∈ zName c e ↔
      ∃ z ∈ c, ∃ π ∈ hsData.sgOf e, x = ZFSet.pair (hsData.actName π z) hsData.one := by
  rw [zName, mem_oneName]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨z, hz, π, hπ, rfl⟩ := mem_zOrbit.1 ha
    exact ⟨z, hz, π, hπ, rfl⟩
  · rintro ⟨z, hz, π, hπ, rfl⟩
    exact ⟨hsData.actName π z, mem_zOrbit.2 ⟨z, hz, π, hπ, rfl⟩, rfl⟩

theorem pair_mem_zName {c e a : ZFSet.{0}} :
    ZFSet.pair a hsData.one ∈ zName c e ↔
      ∃ z ∈ c, ∃ π ∈ hsData.sgOf e, a = hsData.actName π z := by
  rw [mem_zName]
  simp only [ZFSet.pair_inj, and_true]

theorem mem_zOrbit_of_mem {c e z : ZFSet.{0}} (hz : z ∈ c) : z ∈ zOrbit c e :=
  mem_zOrbit.2 ⟨z, hz, 1, (hsData.sgOf e).one_mem, (hsData.one_actName z).symm⟩

theorem isName_of_mem_zOrbit {c e a : ZFSet.{0}} (hc : ∀ z ∈ c, hsData.IsName z)
    (ha : a ∈ zOrbit c e) : hsData.IsName a := by
  obtain ⟨z, hz, π, -, rfl⟩ := mem_zOrbit.1 ha
  exact hsData.isName_actName π (hc z hz)

theorem hs_of_mem_zOrbit {c e a : ZFSet.{0}} (hc : ∀ z ∈ c, hsData.HS z)
    (ha : a ∈ zOrbit c e) : hsData.HS a := by
  obtain ⟨z, hz, π, -, rfl⟩ := mem_zOrbit.1 ha
  exact hsData.hs_actName π (hc z hz)

theorem actName_mem_zOrbit {c e a : ZFSet.{0}} {ρ : HPerm} (hρ : ρ ∈ hsData.sgOf e)
    (ha : a ∈ zOrbit c e) : hsData.actName ρ a ∈ zOrbit c e := by
  obtain ⟨z, hz, π, hπ, rfl⟩ := mem_zOrbit.1 ha
  rw [← hsData.mul_actName]
  exact mem_zOrbit.2 ⟨z, hz, ρ * π, (hsData.sgOf e).mul_mem hρ hπ, rfl⟩

/-- `zName c e` is a name whenever every member of `c` is a name. -/
theorem isName_zName {c e : ZFSet.{0}} (hc : ∀ z ∈ c, hsData.IsName z) :
    hsData.IsName (zName c e) :=
  isName_oneName fun _ ha ↦ isName_of_mem_zOrbit hc ha

/-- `zName c e` is literally fixed by `hsData.sgOf e`. -/
theorem le_sym_zName (c e : ZFSet.{0}) : hsData.sgOf e ≤ hsData.sym (zName c e) :=
  le_sym_oneName (hsData.sgOf e) fun _ hρ _ ha ↦ actName_mem_zOrbit hρ ha

/-- `zName c e` is hereditarily symmetric when every member of `c` is HS and
`hsData.sgOf e ∈ hsData.F`. -/
theorem hs_zName {c e : ZFSet.{0}} (hc : ∀ z ∈ c, hsData.HS z)
    (he : hsData.sgOf e ∈ hsData.F) : hsData.HS (zName c e) :=
  hs_oneName (fun _ ha ↦ hs_of_mem_zOrbit hc ha) (hsData.sgOf e) he
    fun _ hρ _ ha ↦ actName_mem_zOrbit hρ ha

/-! ### Hull membership and Tarski–Vaught witnesses -/

section Hull

/-- `z ∈ c ∧ inSg(g, e) ∧ actR(g, z, a)`. -/
noncomputable def zOrbitWitnessF : (Lset.sum (Lfrc hsData)).Formula String :=
  memF "z" "c" ⊓ (hsData.inSgAt "g" "e" ⊓ hsData.actRAt "g" "z" "a")

/-- `∀ a, a ∈ y ↔ ∃ z g, z ∈ c ∧ inSg(g, e) ∧ actR(g, z, a)`. -/
noncomputable def zOrbitF : (Lset.sum (Lfrc hsData)).Formula String :=
  allF "a" ((memF "a" "y").iff (exF "z" (exF "g" zOrbitWitnessF)))

@[simp]
theorem realize_zOrbitWitnessF (v : String → ZFSet.{0}) :
    zOrbitWitnessF.Realize v ↔
      v "z" ∈ v "c" ∧ hsData.gOf (v "g") ∈ hsData.sgOf (v "e") ∧
        v "a" = hsData.actName (hsData.gOf (v "g")) (v "z") := by
  simp [zOrbitWitnessF]

/-- `zOrbit c e ∈ S` whenever `c, e ∈ S`. -/
theorem zOrbit_mem_hull (S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0})
    {c e : ZFSet.{0}} (hc : c ∈ S) (he : e ∈ S) : zOrbit c e ∈ S := by
  let v : String → S := fun s ↦ if s = "c" then ⟨c, hc⟩ else ⟨e, he⟩
  have key : ∀ y : ZFSet.{0},
      zOrbitF.Realize (Function.update (Subtype.val ∘ v) "y" y) ↔ y = zOrbit c e := by
    intro y
    simp only [zOrbitF, realize_allF, Formula.realize_iff, realize_memF, realize_exF,
      realize_zOrbitWitnessF, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
      Function.update_of_ne, Function.comp_apply, v, ↓reduceIte]
    rw [ZFSet.ext_iff]
    refine forall_congr' fun a ↦ iff_congr Iff.rfl ?_
    rw [mem_zOrbit]
    constructor
    · rintro ⟨z, g, hz, hg, ha⟩
      exact ⟨z, hz, hsData.gOf g, hg, ha⟩
    · rintro ⟨z, hz, π, hπ, ha⟩
      exact ⟨z, hpermGraph π, hz, by simpa only [hsData_gOf_hpermGraph] using hπ,
        by simpa only [hsData_gOf_hpermGraph] using ha⟩
  obtain ⟨b, hb⟩ := Hull.exists_mem_of_realize S zOrbitF "y" v ⟨_, (key _).2 rfl⟩
  exact (key _).1 hb ▸ b.2

/-- **`zName c e ∈ S` whenever `c, e ∈ S`.** -/
theorem zName_mem_hull (S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0})
    {c e : ZFSet.{0}} (hc : c ∈ S) (he : e ∈ S) : zName c e ∈ S :=
  oneName_mem_hull S (zOrbit_mem_hull S hc he)

/-- **Tarski–Vaught witnesses for hull elements of `zOrbit c e`**: if `c, e, a ∈ S` and
`a ∈ zOrbit c e`, some `z, g ∈ S` satisfy `z ∈ c`, `hsData.gOf g ∈ hsData.sgOf e`, and
`a = hsData.actName (hsData.gOf g) z`. -/
theorem exists_mem_hull_of_mem_zOrbit
    (S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0})
    {c e a : ZFSet.{0}} (hc : c ∈ S) (he : e ∈ S) (ha : a ∈ S) (h : a ∈ zOrbit c e) :
    ∃ z ∈ S, ∃ g ∈ S, z ∈ c ∧ hsData.gOf g ∈ hsData.sgOf e ∧
      a = hsData.actName (hsData.gOf g) z := by
  obtain ⟨z₀, hz₀, π₀, hπ₀, ha₀⟩ := mem_zOrbit.1 h
  let v1 : String → S := fun s ↦
    if s = "c" then ⟨c, hc⟩ else if s = "e" then ⟨e, he⟩ else ⟨a, ha⟩
  have hV1 : ∃ z : ZFSet.{0}, (exF "g" zOrbitWitnessF).Realize
      (Function.update (Subtype.val ∘ v1) "z" z) := by
    refine ⟨z₀, ?_⟩
    simp only [realize_exF, realize_zOrbitWitnessF, Function.update_self, ne_eq, String.reduceEq,
      not_false_eq_true, Function.update_of_ne, Function.comp_apply, v1, ↓reduceIte]
    exact ⟨hpermGraph π₀, hz₀, by simpa only [hsData_gOf_hpermGraph] using hπ₀,
      by simpa only [hsData_gOf_hpermGraph] using ha₀⟩
  obtain ⟨z, hz⟩ := Hull.exists_mem_of_realize S (exF "g" zOrbitWitnessF) "z" v1 hV1
  simp only [realize_exF, realize_zOrbitWitnessF, Function.update_self, ne_eq, String.reduceEq,
    not_false_eq_true, Function.update_of_ne, Function.comp_apply, v1, ↓reduceIte] at hz
  obtain ⟨g₀, hzc, hg₀, hag₀⟩ := hz
  let v2 : String → S := fun s ↦
    if s = "c" then ⟨c, hc⟩ else if s = "e" then ⟨e, he⟩
    else if s = "a" then ⟨a, ha⟩ else z
  have hV2 : ∃ g : ZFSet.{0}, zOrbitWitnessF.Realize
      (Function.update (Subtype.val ∘ v2) "g" g) := by
    refine ⟨g₀, ?_⟩
    simp only [realize_zOrbitWitnessF, Function.update_self, ne_eq, String.reduceEq,
      not_false_eq_true, Function.update_of_ne, Function.comp_apply, v2, ↓reduceIte]
    exact ⟨hzc, hg₀, hag₀⟩
  obtain ⟨g, hg⟩ := Hull.exists_mem_of_realize S zOrbitWitnessF "g" v2 hV2
  simp only [realize_zOrbitWitnessF, Function.update_self, ne_eq, String.reduceEq,
    not_false_eq_true, Function.update_of_ne, Function.comp_apply, v2, ↓reduceIte] at hg
  exact ⟨z.1, z.2, g.1, g.2, hg⟩

/-! ### Value of the collapsed orbit name -/

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- The elements of the value of a collapsed `zName c e`: the values of the hull elements of
`zOrbit c e`. -/
theorem mem_val_coll_zName (hG : IsGenericM S G) {c e Zs : S} (hZ : Zs.1 = zName c.1 e.1)
    (hc : ∀ z ∈ c.1, hsData.IsName z) {y : ZFSet.{0}} :
    y ∈ val (GzOf S G) (coll S Zs).1 ↔
      ∃ a : S, a.1 ∈ zOrbit c.1 e.1 ∧ y = val (GzOf S G) (coll S a).1 := by
  have hmem : zName c.1 e.1 ∈ S := hZ ▸ Zs.2
  have hZs : Zs = ⟨hsData.oneName (zOrbit c.1 e.1), hmem⟩ := Subtype.ext hZ
  rw [hZs]
  exact mem_val_coll_oneName hG hmem fun _ ha ↦ isName_of_mem_zOrbit hc ha

/-- Every hull member `z ∈ c` has its value in the value of `zName c e`. -/
theorem val_coll_mem_val_coll_zName (hG : IsGenericM S G) {c e Zs z : S}
    (hZ : Zs.1 = zName c.1 e.1) (hc : ∀ u ∈ c.1, hsData.IsName u) (hz : z.1 ∈ c.1) :
    val (GzOf S G) (coll S z).1 ∈ val (GzOf S G) (coll S Zs).1 :=
  (mem_val_coll_zName hG hZ hc).2 ⟨z, mem_zOrbit_of_mem hz, rfl⟩

end Hull

end OnbCohen.HS
