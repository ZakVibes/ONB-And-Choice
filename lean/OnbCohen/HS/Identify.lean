import OnbCohen.HS.Hull

/-!
# The HS hull: names, values and the points of the generic (Push H1b2, part 2)

Design `hs-design.md` §1 and §6.

## The hull
The stages are uncountable, so the seed holds *tables*: `gTable = {(labZ ℓ, ġ_ℓ)}`,
`aTable = {(ordZ δ, Ȧ_δ)}`, `cTable = {(ordZ β, Ċ_β)}`, together with `ω`, `ω₁` and `famC`.
`HSHull S` says these six sets are in `S`; `hsHull` is a countable hull of the seed `hsSeed`.
For a stage `β` in `S` the names `ġ_{β,n}`, `Ȧ_β`, `Ċ_β` are in `S` (`gName_mem_hull_iff`,
`bigA_mem_hull_iff`, `bigC_mem_hull_iff`: table application).

## Collapsed names (the point where this differs from the Cohen run)
`hsP ⊄ S`, and `ġ_ℓ` has pairs `(…, code p)` for *all* conditions `p` of V. So `ġ_ℓ ⊄ S` and the
collapse does **not** fix it. What is true, and all that is needed: the *value* of the collapsed
name is the value of the name itself, because `G ⊆ S` only sees the conditions of `S`:
`val_coll_gName`, `val_coll_bigA`, `val_coll_bigC`. So the objects of `N` are defined without
any collapse: `gVal S G ℓ = (ġ_ℓ)^G`, `AVal S G δ = (Ȧ_δ)^G`, `CVal S G β = (Ċ_β)^G`, and they
lie in `N` for stages in `S` (`gVal_mem_modelNOf`, …). For a stage outside `S`, `gVal` is `∅`
(`gVal_eq_empty`). The family is different: `famC^G` also has the junk element `{∅}` coming
from the stages outside `S`, so `famVal S G = {CVal β : β in S}` is defined directly and shown
to be the value of the collapsed `famC` (`val_coll_famC`).

## The points of the generic
`cOf S G β n k : Val` is the value `c_{β,n}(k)` (junk `inl false` at stages outside `S`);
`cOf_eq`, `exists_condG_cOf`, `cOf_typed`, `mem_condG_iff_inG` (`p ∈ G ↔ InG (cOf S G) p` for
`p ∈ S`). Value equations: `mem_gVal`, `mem_gVal_bot`, `mem_gVal_pos`, `mem_AVal`, `mem_CVal`,
`mem_famVal`.

## Density
`exists_cOf_two` (two rows of a stage take prescribed values at a common position),
`exists_cOf_eq` (onto-ness), and the instances `exists_cOf_sep_pos`, `exists_cOf_sep_bot` that
L2 needs.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Forcing.Named

/-- The ordered-pair name (`Cohen.pairName` at `hsData`). -/
local notation "opN" => Cohen.pairName hsData

/-! ### The tables -/

/-- The table `{(labZ ℓ, ġ_ℓ) : ℓ}` of the names of the generics. -/
noncomputable def gTable : ZFSet.{0} := ZFSet.range fun ℓ : Label ↦ ZFSet.pair (labZ ℓ) (gName ℓ)

/-- The table `{(ordZ δ, Ȧ_δ) : δ}`. -/
noncomputable def aTable : ZFSet.{0} := ZFSet.range fun δ : Stage ↦ ZFSet.pair (ordZ δ) (bigA δ)

/-- The table `{(ordZ β, Ċ_β) : β}`. -/
noncomputable def cTable : ZFSet.{0} := ZFSet.range fun β : Stage ↦ ZFSet.pair (ordZ β) (bigC β)

theorem pair_mem_gTable {a b : ZFSet.{0}} :
    ZFSet.pair a b ∈ gTable ↔ ∃ ℓ, a = labZ ℓ ∧ b = gName ℓ := by
  simp only [gTable, ZFSet.mem_range, ZFSet.pair_inj, eq_comm]

theorem pair_mem_aTable {a b : ZFSet.{0}} :
    ZFSet.pair a b ∈ aTable ↔ ∃ δ, a = ordZ δ ∧ b = bigA δ := by
  simp only [aTable, ZFSet.mem_range, ZFSet.pair_inj, eq_comm]

theorem pair_mem_cTable {a b : ZFSet.{0}} :
    ZFSet.pair a b ∈ cTable ↔ ∃ β, a = ordZ β ∧ b = bigC β := by
  simp only [cTable, ZFSet.mem_range, ZFSet.pair_inj, eq_comm]

theorem bigA_injective : Function.Injective bigA := by
  intro δ δ' h
  have key : ∀ {δ δ' : Stage}, bigA δ = bigA δ' → δ ≤ δ' := fun {δ δ'} h ↦ by
    by_contra hlt
    rw [not_le] at hlt
    have h1 : ZFSet.pair (gName (δ', 0)) hsData.one ∈ bigA δ' := by
      rw [← h]
      exact SymForcingData.pair_mem_oneName (gName_mem_aSet hlt 0)
    obtain ⟨a, ha, he⟩ := SymForcingData.mem_oneName.1 h1
    rw [← (ZFSet.pair_inj.1 he).1] at ha
    exact lt_irrefl _ (gName_mem_aSet_iff.1 ha)
  exact le_antisymm (key h) (key h.symm)

/-! ### The hull predicate and the seed -/

/-- What a hull needs for the flat Holy–Schilhan system: `ω`, `ω₁`, the three tables of names
and the name of the family `{C_β}`. (`hsP` and `1` are in every hull.) -/
structure HSHull (S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}) : Prop where
  omega_mem : ZFSet.omega ∈ S
  omega1Z_mem : omega1Z ∈ S
  gTable_mem : gTable ∈ S
  aTable_mem : aTable ∈ S
  cTable_mem : cTable ∈ S
  famC_mem : famC ∈ S

/-- **The seed** (six sets). -/
noncomputable def hsSeed : Set ZFSet.{0} := {ZFSet.omega, omega1Z, gTable, aTable, cTable, famC}

theorem countable_hsSeed : hsSeed.Countable := by
  simp only [hsSeed]
  exact Set.to_countable _

/-- **The HS hull**: a countable elementary hull of the seed. -/
noncomputable def hsHull : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0} :=
  hsData.hull hsSeed countable_hsSeed

instance : Countable hsHull := inferInstanceAs (Countable (hsData.hull _ _))

theorem hsHull_spec : HSHull hsHull := by
  have h := hsData.subset_hull hsSeed countable_hsSeed
  refine ⟨h ?_, h ?_, h ?_, h ?_, h ?_, h ?_⟩ <;> simp [hsSeed]

/-! ### Names in the hull -/

section Names

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} (hS : HSHull S)
include hS

/-- **`ġ_ℓ ∈ S` iff the stage of `ℓ` is in `S`.** -/
theorem gName_mem_hull_iff {ℓ : Label} : gName ℓ ∈ S ↔ StIn S ℓ.1 := by
  have hp : ZFSet.pair (labZ ℓ) (gName ℓ) ∈ gTable := pair_mem_gTable.2 ⟨ℓ, rfl, rfl⟩
  constructor
  · intro h
    refine stIn_of_labZ_mem (app_mem_hull' S hS.gTable_mem h hp fun a' ha' ↦ ?_)
    obtain ⟨ℓ', rfl, he⟩ := pair_mem_gTable.1 ha'
    rw [gName_injective he]
  · intro h
    refine app_mem_hull S hS.gTable_mem
      (Hull.pair_mem S h (Hull.natZ_mem S ℓ.2)) hp fun b' hb' ↦ ?_
    obtain ⟨ℓ', he, rfl⟩ := pair_mem_gTable.1 hb'
    rw [labZ_injective he]

theorem gName_mem_hull {ℓ : Label} (h : StIn S ℓ.1) : gName ℓ ∈ S :=
  (gName_mem_hull_iff hS).2 h

/-- **`Ȧ_δ ∈ S` iff `δ` is in `S`.** -/
theorem bigA_mem_hull_iff {δ : Stage} : bigA δ ∈ S ↔ StIn S δ := by
  have hp : ZFSet.pair (ordZ δ) (bigA δ) ∈ aTable := pair_mem_aTable.2 ⟨δ, rfl, rfl⟩
  constructor
  · intro h
    refine app_mem_hull' S hS.aTable_mem h hp fun a' ha' ↦ ?_
    obtain ⟨δ', rfl, he⟩ := pair_mem_aTable.1 ha'
    rw [bigA_injective he]
  · intro h
    refine app_mem_hull S hS.aTable_mem h hp fun b' hb' ↦ ?_
    obtain ⟨δ', he, rfl⟩ := pair_mem_aTable.1 hb'
    rw [ordZ_injective he]

/-- **`Ċ_β ∈ S` iff `β` is in `S`.** -/
theorem bigC_mem_hull_iff {β : Stage} : bigC β ∈ S ↔ StIn S β := by
  have hp : ZFSet.pair (ordZ β) (bigC β) ∈ cTable := pair_mem_cTable.2 ⟨β, rfl, rfl⟩
  constructor
  · intro h
    refine app_mem_hull' S hS.cTable_mem h hp fun a' ha' ↦ ?_
    obtain ⟨β', rfl, he⟩ := pair_mem_cTable.1 ha'
    rw [bigC_injective he]
  · intro h
    refine app_mem_hull S hS.cTable_mem h hp fun b' hb' ↦ ?_
    obtain ⟨β', he, rfl⟩ := pair_mem_cTable.1 hb'
    rw [ordZ_injective he]

/-- The name of a legal value at a stage of `S` is in `S`. -/
theorem vName_mem_hull {β : Stage} (h : StIn S β) {v : Val} (hv : Val.Typed β v) :
    vName v ∈ S := by
  rcases v with b | ℓ
  · exact chk_mem_hull S (Hull.natZ_mem S _)
  · exact gName_mem_hull hS (h.of_lt hS.omega_mem hv)

end Names

/-! ### Values of collapsed names (general tools) -/

section Values

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- The value of a collapsed check name is the collapsed set. -/
theorem val_coll_chk_of (hG : IsGenericM S G) (x : S) :
    val (GzOf S G) (coll S ⟨hsData.chk x.1, chk_mem_hull S x.2⟩).1 = (coll S x).1 := by
  rw [coll_chk]
  exact val_check _ _ ((coll_mem_GzOf S).2 hG.one_mem) _

/-- The elements of the value of a collapsed `oneName A`: the values of the collapsed elements
of `A` that lie in `S`. -/
theorem mem_val_coll_oneName (hG : IsGenericM S G) {A : ZFSet.{0}} (h : hsData.oneName A ∈ S)
    (hA : ∀ a ∈ A, hsData.IsName a) {z : ZFSet.{0}} :
    z ∈ val (GzOf S G) (coll S ⟨hsData.oneName A, h⟩).1 ↔
      ∃ a : S, a.1 ∈ A ∧ z = val (GzOf S G) (coll S a).1 := by
  rw [mem_val_coll S (σ := ⟨hsData.oneName A, h⟩) (SymForcingData.isName_oneName hA)]
  constructor
  · rintro ⟨π, s, hπs, -, rfl⟩
    obtain ⟨a, ha, he⟩ := SymForcingData.mem_oneName.1 hπs
    exact ⟨π, (ZFSet.pair_inj.1 he).1 ▸ ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ⟨hsData.one, one_mem_hull S⟩, SymForcingData.pair_mem_oneName ha, Gp_one hG, rfl⟩

omit [Countable S] in
theorem pairSetName_mem_hull (σ τ : S) : hsData.oneName {σ.1, τ.1} ∈ S :=
  oneName_mem_hull S (Hull.pairSet_mem S σ.2 τ.2)

omit [Countable S] in
theorem pairName_mem_hull (σ τ : S) : opN σ.1 τ.1 ∈ S :=
  oneName_mem_hull S (Hull.pairSet_mem S (pairSetName_mem_hull σ σ) (pairSetName_mem_hull σ τ))

theorem val_coll_pairSetName (hG : IsGenericM S G) {σ τ : S} (hσ : hsData.IsName σ.1)
    (hτ : hsData.IsName τ.1) :
    val (GzOf S G) (coll S ⟨_, pairSetName_mem_hull σ τ⟩).1 =
      {val (GzOf S G) (coll S σ).1, val (GzOf S G) (coll S τ).1} := by
  ext z
  rw [mem_val_coll_oneName hG _ (fun a ha ↦ by
    rcases ZFSet.mem_pair.1 ha with rfl | rfl
    exacts [hσ, hτ]), ZFSet.mem_pair]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rcases ZFSet.mem_pair.1 ha with h | h
    · exact Or.inl (by rw [show a = σ from Subtype.ext h])
    · exact Or.inr (by rw [show a = τ from Subtype.ext h])
  · rintro (rfl | rfl)
    · exact ⟨σ, ZFSet.mem_pair.2 (Or.inl rfl), rfl⟩
    · exact ⟨τ, ZFSet.mem_pair.2 (Or.inr rfl), rfl⟩

/-- **The value of a collapsed pair name** is the pair of the values of the collapsed
components. -/
theorem val_coll_pairName (hG : IsGenericM S G) {σ τ : S} (hσ : hsData.IsName σ.1)
    (hτ : hsData.IsName τ.1) :
    val (GzOf S G) (coll S ⟨_, pairName_mem_hull σ τ⟩).1 =
      ZFSet.pair (val (GzOf S G) (coll S σ).1) (val (GzOf S G) (coll S τ).1) := by
  have h := val_coll_pairSetName hG (σ := ⟨_, pairSetName_mem_hull σ σ⟩)
    (τ := ⟨_, pairSetName_mem_hull σ τ⟩) (SymForcingData.isName_oneName_pair hσ hσ)
    (SymForcingData.isName_oneName_pair hσ hτ)
  rw [val_coll_pairSetName hG hσ hσ, val_coll_pairSetName hG hσ hτ] at h
  refine Eq.trans h ?_
  ext z
  simp [ZFSet.pair]

end Values

/-! ### The objects of `N`: `gVal`, `AVal`, `CVal`, `famVal` -/

section Objects

variable (S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}) [Countable S]
  (G : Set (Hull.Model S))

/-- **The generic `g_ℓ = (ġ_ℓ)^G`** (the value of the name itself; for a stage in `S` this is
the value of the collapsed name, `val_coll_gName`; for a stage outside `S` it is `∅`). -/
noncomputable def gVal (ℓ : Label) : ZFSet.{0} := val (GzOf S G) (gName ℓ)

/-- The value of the name of a value: a bit, or a generic. -/
noncomputable def vVal (v : Val) : ZFSet.{0} := val (GzOf S G) (vName v)

/-- **`A_δ = (Ȧ_δ)^G`.** -/
noncomputable def AVal (δ : Stage) : ZFSet.{0} := val (GzOf S G) (bigA δ)

/-- **`C_β = (Ċ_β)^G`.** -/
noncomputable def CVal (β : Stage) : ZFSet.{0} := val (GzOf S G) (bigC β)

/-- **The family `{C_β : β a stage in S}`** (the value of the collapsed `famC`,
`val_coll_famC`). -/
noncomputable def famVal : ZFSet.{0} := ZFSet.range fun β : {β : Stage // StIn S β} ↦ CVal S G β.1

variable {S G}

@[simp] theorem vVal_inr (ℓ : Label) : vVal S G (Sum.inr ℓ) = gVal S G ℓ := rfl

theorem mem_famVal {z : ZFSet.{0}} : z ∈ famVal S G ↔ ∃ β, StIn S β ∧ z = CVal S G β := by
  rw [famVal, ZFSet.mem_range]
  exact ⟨fun ⟨β, h⟩ ↦ ⟨β.1, β.2, h.symm⟩, fun ⟨β, hβ, h⟩ ↦ ⟨⟨β, hβ⟩, h.symm⟩⟩

variable (hS : HSHull S) (hG : IsGenericM S G)
include hS hG

theorem vVal_inl (b : Bool) : vVal S G (Sum.inl b) = Cohen.boolZ b :=
  hsData.val_chk (one_mem_GzOf hS.omega_mem hG) _

/-- `z ∈ A_δ ↔ ∃ β < δ, ∃ n, z = g_{β,n}`. -/
theorem mem_AVal {δ : Stage} {z : ZFSet.{0}} :
    z ∈ AVal S G δ ↔ ∃ β, β < δ ∧ ∃ n, z = gVal S G (β, n) :=
  mem_val_bigA (one_mem_GzOf hS.omega_mem hG)

/-- `z ∈ C_β ↔ ∃ n, z = g_{β,n}`. -/
theorem mem_CVal {β : Stage} {z : ZFSet.{0}} : z ∈ CVal S G β ↔ ∃ n, z = gVal S G (β, n) :=
  mem_val_bigC (one_mem_GzOf hS.omega_mem hG)

/-- The elements of `g_{β,n}`, in terms of the conditions of the generic. -/
theorem mem_gVal_iff {β : Stage} {n : ℕ} {z : ZFSet.{0}} :
    z ∈ gVal S G (β, n) ↔ ∃ k v, (∃ p ∈ condG S G, p (β, n, k) = some v) ∧
      z = ZFSet.pair (natZ k) (vVal S G v) := by
  rw [gVal, mem_val_gName (one_mem_GzOf hS.omega_mem hG)]
  constructor
  · rintro ⟨k, v, p, hp, hpG, rfl⟩
    exact ⟨k, v, ⟨p, (code_mem_GzOf hS.omega_mem hG).1 hpG, hp⟩, rfl⟩
  · rintro ⟨k, v, ⟨p, hpG, hp⟩, rfl⟩
    exact ⟨k, v, p, hp, (code_mem_GzOf hS.omega_mem hG).2 hpG, rfl⟩

/-- At a stage outside `S` the value of `ġ` is empty (no condition of `G` mentions it). -/
theorem gVal_eq_empty {β : Stage} (h : ¬ StIn S β) (n : ℕ) : gVal S G (β, n) = ∅ := by
  rw [ZFSet.eq_empty]
  intro z hz
  obtain ⟨k, v, ⟨p, hpG, hp⟩, -⟩ := (mem_gVal_iff hS hG).1 hz
  exact h (stIn_of_mem_condG hS.omega_mem hpG hp)

/-- The value of a collapsed entry `op(ǩ, vName v)` of `ġ_{β,n}`, given the value lemma at the
earlier stages. -/
theorem val_coll_entry {β : Stage} (hβ : StIn S β)
    (ih : ∀ γ, γ < β → ∀ m (h : StIn S γ),
      val (GzOf S G) (coll S ⟨gName (γ, m), gName_mem_hull hS h⟩).1 = gVal S G (γ, m))
    (k : ℕ) {v : Val} (hv : Val.Typed β v) (π : S)
    (hπ : π.1 = opN (hsData.chk (natZ k)) (vName v)) :
    val (GzOf S G) (coll S π).1 = ZFSet.pair (natZ k) (vVal S G v) := by
  have hk : hsData.chk (natZ k) ∈ S := chk_mem_hull S (Hull.natZ_mem S k)
  have hvS : vName v ∈ S := vName_mem_hull hS hβ hv
  obtain rfl : π = ⟨_, pairName_mem_hull ⟨_, hk⟩ ⟨_, hvS⟩⟩ := Subtype.ext hπ
  rw [val_coll_pairName hG (hsData.isName_check _) (isName_vName v)]
  have h1 : val (GzOf S G) (coll S ⟨hsData.chk (natZ k), hk⟩).1 = natZ k :=
    (val_coll_chk_of hG ⟨natZ k, Hull.natZ_mem S k⟩).trans (Hull.collapse_natZ S k)
  have h2 : val (GzOf S G) (coll S ⟨vName v, hvS⟩).1 = vVal S G v := by
    rcases v with b | ⟨γ, m⟩
    · rw [vVal_inl hS hG]
      exact (val_coll_chk_of hG ⟨Cohen.boolZ b, Hull.natZ_mem S _⟩).trans
        (Hull.collapse_natZ S _)
    · exact ih γ hv m (hβ.of_lt hS.omega_mem hv)
  rw [h1, h2]

/-- **The value lemma.** For a stage in `S`, the value of the *collapsed* name of `ġ_ℓ` is the
value of `ġ_ℓ` itself. (The collapsed name is not `ġ_ℓ`: it keeps only the conditions of `S`.) -/
theorem val_coll_gName (ℓ : Label) (h : StIn S ℓ.1) :
    val (GzOf S G) (coll S ⟨gName ℓ, gName_mem_hull hS h⟩).1 = gVal S G ℓ := by
  induction ℓ using label_induction with
  | h β n ih =>
    ext z
    rw [mem_val_coll S (σ := ⟨gName (β, n), gName_mem_hull hS h⟩) (isName_gName _),
      mem_gVal_iff hS hG]
    constructor
    · rintro ⟨π, ⟨s, hsS⟩, hπs, hsG, rfl⟩
      obtain ⟨k, v, p, hp, hπ, rfl⟩ := pair_mem_gName.1 hπs
      exact ⟨k, v, ⟨p, ⟨hsS, hsG⟩, hp⟩, val_coll_entry hS hG h ih k (p.typed' hp) π hπ⟩
    · rintro ⟨k, v, ⟨p, ⟨hpS, hpG⟩, hp⟩, rfl⟩
      have hk : hsData.chk (natZ k) ∈ S := chk_mem_hull S (Hull.natZ_mem S k)
      have hvS : vName v ∈ S := vName_mem_hull hS h (p.typed' hp)
      exact ⟨⟨_, pairName_mem_hull ⟨_, hk⟩ ⟨_, hvS⟩⟩, ⟨code p, hpS⟩,
        pair_mem_gName.2 ⟨k, v, p, hp, rfl, rfl⟩, hpG,
        (val_coll_entry hS hG h ih k (p.typed' hp) _ rfl).symm⟩

/-- For `δ` in `S`, the value of the collapsed `Ȧ_δ` is `A_δ`. -/
theorem val_coll_bigA {δ : Stage} (h : StIn S δ) :
    val (GzOf S G) (coll S ⟨bigA δ, (bigA_mem_hull_iff hS).2 h⟩).1 = AVal S G δ := by
  ext z
  rw [mem_AVal hS hG]
  refine (mem_val_coll_oneName hG (A := aSet δ) ((bigA_mem_hull_iff hS).2 h) fun a ha ↦ ?_).trans
    ?_
  · obtain ⟨β, -, n, rfl⟩ := mem_aSet.1 ha
    exact isName_gName _
  constructor
  · rintro ⟨⟨a, haS⟩, ha, rfl⟩
    obtain ⟨β, hβ, n, rfl⟩ := mem_aSet.1 ha
    exact ⟨β, hβ, n, val_coll_gName hS hG (β, n) (h.of_lt hS.omega_mem hβ)⟩
  · rintro ⟨β, hβ, n, rfl⟩
    exact ⟨⟨_, gName_mem_hull hS (ℓ := (β, n)) (h.of_lt hS.omega_mem hβ)⟩,
      gName_mem_aSet hβ n, (val_coll_gName hS hG (β, n) (h.of_lt hS.omega_mem hβ)).symm⟩

/-- For `β` in `S`, the value of the collapsed `Ċ_β` is `C_β`. -/
theorem val_coll_bigC {β : Stage} (h : StIn S β) :
    val (GzOf S G) (coll S ⟨bigC β, (bigC_mem_hull_iff hS).2 h⟩).1 = CVal S G β := by
  ext z
  rw [mem_CVal hS hG]
  refine (mem_val_coll_oneName hG (A := cSet β) ((bigC_mem_hull_iff hS).2 h) fun a ha ↦ ?_).trans
    ?_
  · obtain ⟨n, rfl⟩ := mem_cSet.1 ha
    exact isName_gName _
  constructor
  · rintro ⟨⟨a, haS⟩, ha, rfl⟩
    obtain ⟨n, rfl⟩ := mem_cSet.1 ha
    exact ⟨n, val_coll_gName hS hG (β, n) h⟩
  · rintro ⟨n, rfl⟩
    exact ⟨⟨_, gName_mem_hull hS (ℓ := (β, n)) h⟩, gName_mem_cSet β n,
      (val_coll_gName hS hG (β, n) h).symm⟩

/-- **The value of the collapsed `famC` is `{C_β : β in S}`.** -/
theorem val_coll_famC : val (GzOf S G) (coll S ⟨famC, hS.famC_mem⟩).1 = famVal S G := by
  ext z
  rw [mem_famVal]
  refine (mem_val_coll_oneName hG (A := famSet) hS.famC_mem fun a ha ↦ ?_).trans ?_
  · obtain ⟨β, rfl⟩ := mem_famSet.1 ha
    exact isName_bigC β
  constructor
  · rintro ⟨⟨a, haS⟩, ha, rfl⟩
    obtain ⟨β, rfl⟩ := mem_famSet.1 ha
    have hβ : StIn S β := (bigC_mem_hull_iff hS).1 haS
    exact ⟨β, hβ, val_coll_bigC hS hG hβ⟩
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨⟨_, (bigC_mem_hull_iff hS).2 hβ⟩, bigC_mem_famSet β, (val_coll_bigC hS hG hβ).symm⟩

/-- **`g_ℓ ∈ N`** for a stage in `S`. -/
theorem gVal_mem_modelNOf {ℓ : Label} (h : StIn S ℓ.1) : gVal S G ℓ ∈ modelNOf S G := by
  rw [← val_coll_gName hS hG ℓ h]
  exact val_coll_mem_modelNOf (isName_gName ℓ) (hs_gName ℓ)

/-- **`A_δ ∈ N`** for `δ` in `S`. -/
theorem AVal_mem_modelNOf {δ : Stage} (h : StIn S δ) : AVal S G δ ∈ modelNOf S G := by
  rw [← val_coll_bigA hS hG h]
  exact val_coll_mem_modelNOf (isName_bigA δ) (hs_bigA δ)

/-- **`C_β ∈ N`** for `β` in `S`. -/
theorem CVal_mem_modelNOf {β : Stage} (h : StIn S β) : CVal S G β ∈ modelNOf S G := by
  rw [← val_coll_bigC hS hG h]
  exact val_coll_mem_modelNOf (isName_bigC β) (hs_bigC β)

/-- **The family `{C_β}` is in `N`.** -/
theorem famVal_mem_modelNOf : famVal S G ∈ modelNOf S G := by
  rw [← val_coll_famC hS hG]
  exact val_coll_mem_modelNOf isName_famC hs_famC

end Objects

/-! ### The points of the generic -/

/-- Every condition extends to one that is defined at `(β, n, k)`. -/
theorem exists_ext_apply (p : HCond) (β : Stage) (n k : ℕ) :
    ∃ (q : HCond) (v : Val), p ⊆ q ∧ q (β, n, k) = some v := by
  cases hp : p (β, n, k) with
  | some v => exact ⟨p, v, HCond.subset_refl p, hp⟩
  | none =>
    obtain ⟨v, hv⟩ := exists_typed β
    exact ⟨p ∪ HCond.point β n k v hv, v, HCond.subset_union_left _ _, by
      rw [HCond.union_apply, hp, Option.none_or, HCond.point_apply_self]⟩

/-- An entry of a code, read back. -/
theorem pair_mem_code {q : HCond} {β : Stage} {n : ℕ} {kk : ZFSet.{0}} {v : Val}
    (h : ZFSet.pair (ZFSet.pair (ordZ β) (ZFSet.pair (natZ n) kk)) (valZ v) ∈ code q) :
    ∃ k, kk = natZ k ∧ q (β, n, k) = some v := by
  obtain ⟨β', n', k', v', hv', he⟩ := mem_code.1 h
  rw [ent, ZFSet.pair_inj, ZFSet.pair_inj, ZFSet.pair_inj] at he
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := he
  obtain rfl := ordZ_injective h1
  obtain rfl := Cohen.natZ_injective h2
  obtain rfl := valZ_injective h4
  exact ⟨k', h3, hv'⟩

section Points

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- **Density**: at a stage in `S`, some condition of the generic is defined at `(β, n, k)`. -/
theorem exists_condG_apply (hG : IsGenericM S G) {β : Stage} (hβ : StIn S β) (n k : ℕ) :
    ∃ p ∈ condG S G, ∃ v, p (β, n, k) = some v := by
  have hc : ZFSet.pair (ordZ β) (ZFSet.pair (natZ n) (natZ k)) ∈ S :=
    Hull.pair_mem S hβ (Hull.pair_mem S (Hull.natZ_mem S n) (Hull.natZ_mem S k))
  obtain ⟨q, hqG, w, hw⟩ := exists_condG_of_dense hG (exF "b" (pairAt hsData "a" "b" "x"))
    (fun s ↦ if s = "A" then ⟨hsP, P_mem_hull (D := hsData) S⟩ else ⟨_, hc⟩) (by simp)
    (fun a ↦ ∃ w, ZFSet.pair (ZFSet.pair (ordZ β) (ZFSet.pair (natZ n) (natZ k))) w ∈ a)
    (fun a b ↦ by
      simp only [realize_exF, realize_pairAt, Function.update_self, ne_eq, String.reduceEq,
        not_false_eq_true, Function.update_of_ne, Function.comp_apply, ↓reduceIte])
    (fun p ↦ by
      obtain ⟨q, v, hpq, hq⟩ := exists_ext_apply p β n k
      exact ⟨q, hpq, valZ v, ent_mem_code.2 hq⟩)
  obtain ⟨β', n', k', v, hv, he⟩ := mem_code.1 hw
  rw [ent, ZFSet.pair_inj, ZFSet.pair_inj, ZFSet.pair_inj] at he
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := he
  obtain rfl := ordZ_injective h1
  obtain rfl := Cohen.natZ_injective h2
  obtain rfl := Cohen.natZ_injective h3
  exact ⟨q, hqG, v, hv⟩

variable (S G) in
open Classical in
/-- **The value `c_{β,n}(k)` of the generic**: the `v` with `p (β, n, k) = v` for some `p ∈ G`.
Total by density at the stages in `S`; junk `inl false` elsewhere (a stage outside `S` is not
mentioned by any condition of `G`). -/
noncomputable def cOf (β : Stage) (n k : ℕ) : Val :=
  if h : ∃ v, ∃ p ∈ condG S G, p (β, n, k) = some v then h.choose else Sum.inl false

theorem cOf_eq (hG : IsGenericM S G) {p : HCond} (hp : p ∈ condG S G) {β : Stage} {n k : ℕ}
    {v : Val} (hv : p (β, n, k) = some v) : cOf S G β n k = v := by
  have h : ∃ v, ∃ p ∈ condG S G, p (β, n, k) = some v := ⟨v, p, hp, hv⟩
  rw [cOf, dite_eq_left_of_eq_true (eq_true h)]
  obtain ⟨q, hq, hqv⟩ := h.choose_spec
  exact condG_compatible hG hq hp _ _ _ hqv hv

theorem exists_condG_cOf (hG : IsGenericM S G) {β : Stage} (hβ : StIn S β) (n k : ℕ) :
    ∃ p ∈ condG S G, p (β, n, k) = some (cOf S G β n k) := by
  obtain ⟨p, hp, v, hv⟩ := exists_condG_apply hG hβ n k
  exact ⟨p, hp, by rw [cOf_eq hG hp hv]; exact hv⟩

/-- The values of the generic are legal. -/
theorem cOf_typed (hG : IsGenericM S G) {β : Stage} (hβ : StIn S β) (n k : ℕ) :
    Val.Typed β (cOf S G β n k) := by
  obtain ⟨p, -, hp⟩ := exists_condG_cOf hG hβ n k
  exact p.typed' hp

theorem cOf_bot (hG : IsGenericM S G) (n k : ℕ) : ∃ b, cOf S G ⊥ n k = Sum.inl b := by
  have h := cOf_typed hG (stIn_bot S) n k
  rcases hc : cOf S G ⊥ n k with b | ℓ
  · exact ⟨b, rfl⟩
  · rw [hc] at h
    exact absurd h (not_lt_bot)

theorem cOf_pos (hG : IsGenericM S G) {β : Stage} (hβ : StIn S β) (hpos : β ≠ ⊥) (n k : ℕ) :
    ∃ ℓ : Label, cOf S G β n k = Sum.inr ℓ ∧ ℓ.1 < β := by
  have h := cOf_typed hG hβ n k
  rcases hc : cOf S G β n k with b | ℓ
  · rw [hc] at h
    exact absurd h hpos
  · rw [hc] at h
    exact ⟨ℓ, rfl, h⟩

/-- **`p ∈ G ↔ InG (cOf S G) p`** for the conditions of `S`. -/
theorem mem_condG_iff_inG (hω : ZFSet.omega ∈ S) (hG : IsGenericM S G) {p : HCond}
    (hp : code p ∈ S) : p ∈ condG S G ↔ InG (cOf S G) p := by
  constructor
  · exact fun h β n k v hv ↦ cOf_eq hG h hv
  · intro h
    have key : ∀ T : Finset (Stage × ℕ × ℕ),
        ∃ r ∈ condG S G, ∀ x ∈ T, ∀ v, p x = some v → r x = some v := by
      classical
      intro T
      induction T using Finset.induction_on with
      | empty => exact ⟨∅, empty_mem_condG hG, by simp⟩
      | insert x T _ ih =>
        obtain ⟨r, hr, hrT⟩ := ih
        cases hpx : p x with
        | none =>
          refine ⟨r, hr, fun y hy v hv ↦ ?_⟩
          rcases Finset.mem_insert.1 hy with rfl | hy
          · rw [hpx] at hv
            cases hv
          · exact hrT y hy v hv
        | some v =>
          obtain ⟨β, n, k⟩ := x
          obtain ⟨q, hq, hqv⟩ := exists_condG_cOf hG (stIn_of_code_mem hω hp hpx) n k
          rw [h β n k v hpx] at hqv
          obtain ⟨r', hr', hrr', hqr'⟩ := condG_directed hG hr hq
          refine ⟨r', hr', fun y hy w hw ↦ ?_⟩
          rcases Finset.mem_insert.1 hy with rfl | hy
          · rw [hpx] at hw
            cases hw
            exact hqr' _ _ hqv
          · exact hrr' _ _ (hrT y hy w hw)
    obtain ⟨r, hr, hrT⟩ := key p.finite_supp.toFinset
    exact condG_down hω hG hr fun x v hv ↦
      hrT x ((Set.Finite.mem_toFinset _).2 (show p x ≠ none by rw [hv]; simp)) v hv

/-! ### The value equations -/

variable (hS : HSHull S) (hG : IsGenericM S G)
include hS hG

/-- **`g_{β,n} = {(k, value of c_{β,n}(k)) : k}`** at a stage in `S`. -/
theorem mem_gVal {β : Stage} (hβ : StIn S β) {n : ℕ} {z : ZFSet.{0}} :
    z ∈ gVal S G (β, n) ↔ ∃ k, z = ZFSet.pair (natZ k) (vVal S G (cOf S G β n k)) := by
  rw [mem_gVal_iff hS hG]
  constructor
  · rintro ⟨k, v, ⟨p, hp, hpv⟩, rfl⟩
    exact ⟨k, by rw [cOf_eq hG hp hpv]⟩
  · rintro ⟨k, rfl⟩
    exact ⟨k, _, exists_condG_cOf hG hβ n k, rfl⟩

/-- **Stage `0`**: `g_{0,n}` is the Cohen real `{(k, bit c_{0,n}(k)) : k}`. -/
theorem mem_gVal_bot {n : ℕ} {z : ZFSet.{0}} :
    z ∈ gVal S G (⊥, n) ↔
      ∃ k b, cOf S G ⊥ n k = Sum.inl b ∧ z = ZFSet.pair (natZ k) (Cohen.boolZ b) := by
  rw [mem_gVal hS hG (stIn_bot S)]
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨b, hb⟩ := cOf_bot hG n k
    exact ⟨k, b, hb, by rw [hb, vVal_inl hS hG]⟩
  · rintro ⟨k, b, hb, rfl⟩
    exact ⟨k, by rw [hb, vVal_inl hS hG]⟩

/-- **Later stages**: `g_{β,n} = {(k, g_{c_{β,n}(k)}) : k}`, with `c_{β,n}(k)` a label of an
earlier stage. -/
theorem mem_gVal_pos {β : Stage} (hβ : StIn S β) (hpos : β ≠ ⊥) {n : ℕ} {z : ZFSet.{0}} :
    z ∈ gVal S G (β, n) ↔
      ∃ k ℓ, cOf S G β n k = Sum.inr ℓ ∧ ℓ.1 < β ∧ z = ZFSet.pair (natZ k) (gVal S G ℓ) := by
  rw [mem_gVal hS hG hβ]
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨ℓ, hℓ, hlt⟩ := cOf_pos hG hβ hpos n k
    exact ⟨k, ℓ, hℓ, hlt, by rw [hℓ, vVal_inr]⟩
  · rintro ⟨k, ℓ, hℓ, -, rfl⟩
    exact ⟨k, by rw [hℓ, vVal_inr]⟩

end Points

/-! ### Density: prescribed values at a common position -/

/-- `y = (a, b)` for arbitrary variable names. -/
noncomputable def pairEqAt (y a b : String) : (Lset.sum (Lfrc hsData)).Formula String :=
  (Hull.pairF (L' := Lfrc hsData)).relabel fun s ↦ if s = "a" then a else if s = "b" then b else y

@[simp]
theorem realize_pairEqAt (y a b : String) (v : String → ZFSet.{0}) :
    (pairEqAt y a b).Realize v ↔ v y = ZFSet.pair (v a) (v b) := by
  rw [pairEqAt, Formula.realize_relabel, Hull.realize_pairF]
  simp

/-- "Some `k` has `((s, (n, k)), v) ∈ x` and `((s, (m, k)), w) ∈ x`" (free variables `"s"`,
`"n"`, `"m"`, `"v"`, `"w"`, `"x"`). -/
noncomputable def twoF : (Lset.sum (Lfrc hsData)).Formula String :=
  exF "k" (exF "u" (exF "c" (exF "u'" (exF "c'"
    (pairEqAt "u" "n" "k" ⊓ pairEqAt "c" "s" "u" ⊓ pairAt hsData "c" "v" "x" ⊓
      pairEqAt "u'" "m" "k" ⊓ pairEqAt "c'" "s" "u'" ⊓ pairAt hsData "c'" "w" "x")))))

theorem realize_twoF (v : String → ZFSet.{0}) :
    twoF.Realize v ↔ ∃ k,
      ZFSet.pair (ZFSet.pair (v "s") (ZFSet.pair (v "n") k)) (v "v") ∈ v "x" ∧
      ZFSet.pair (ZFSet.pair (v "s") (ZFSet.pair (v "m") k)) (v "w") ∈ v "x" := by
  simp only [twoF, realize_exF, Formula.realize_inf, realize_pairEqAt, realize_pairAt,
    Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne]
  constructor
  · rintro ⟨k, u, c, u', c', ⟨⟨⟨⟨rfl, rfl⟩, h1⟩, rfl⟩, rfl⟩, h2⟩
    exact ⟨k, h1, h2⟩
  · rintro ⟨k, h1, h2⟩
    exact ⟨k, _, _, _, _, ⟨⟨⟨⟨rfl, rfl⟩, h1⟩, rfl⟩, rfl⟩, h2⟩

/-- Some position is undefined on two given rows. -/
theorem exists_fresh2 (p : HCond) (β : Stage) (n m : ℕ) :
    ∃ k, p (β, n, k) = none ∧ p (β, m, k) = none := by
  have hR : {k | p (β, n, k) ≠ none ∨ p (β, m, k) ≠ none}.Finite :=
    (p.finite_supp.image fun x ↦ x.2.2).subset fun k hk ↦ by
      rcases hk with hk | hk
      · exact ⟨(β, n, k), hk, rfl⟩
      · exact ⟨(β, m, k), hk, rfl⟩
  obtain ⟨k, hk⟩ := hR.infinite_compl.nonempty
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_not] at hk
  exact ⟨k, hk⟩

/-- Every condition extends to one with prescribed legal values on two different rows of a
stage at a common position. -/
theorem exists_ext_two (p : HCond) {β : Stage} {n m : ℕ} (hnm : n ≠ m) {v w : Val}
    (hv : Val.Typed β v) (hw : Val.Typed β w) :
    ∃ (q : HCond) (k : ℕ), p ⊆ q ∧ q (β, n, k) = some v ∧ q (β, m, k) = some w := by
  obtain ⟨k, hk1, hk2⟩ := exists_fresh2 p β n m
  have hne : HCond.point β n k v hv (β, m, k) = none := by
    rw [Option.eq_none_iff_forall_ne_some]
    intro x hx
    have := ((HCond.point_apply_eq_some hv).1 hx).1
    simp only [Prod.mk.injEq] at this
    exact hnm this.2.1.symm
  refine ⟨p ∪ HCond.point β n k v hv ∪ HCond.point β m k w hw, k,
    HCond.subset_trans (HCond.subset_union_left _ _) (HCond.subset_union_left _ _), ?_, ?_⟩
  · rw [HCond.union_apply, HCond.union_apply, hk1, Option.none_or, HCond.point_apply_self,
      Option.some_or]
  · rw [HCond.union_apply, HCond.union_apply, hk2, Option.none_or, hne, Option.none_or,
      HCond.point_apply_self]

section Density

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)} (hS : HSHull S) (hG : IsGenericM S G)
include hS hG

/-- **Two rows, prescribed values.** At a stage `β` in `S`, for rows `n ≠ m` and legal values
`v`, `w`, some position `k` has `c_{β,n}(k) = v` and `c_{β,m}(k) = w`. -/
theorem exists_cOf_two {β : Stage} (hβ : StIn S β) {n m : ℕ} (hnm : n ≠ m) {v w : Val}
    (hv : Val.Typed β v) (hw : Val.Typed β w) :
    ∃ k, cOf S G β n k = v ∧ cOf S G β m k = w := by
  obtain ⟨q, hqG, kk, h1, h2⟩ := exists_condG_of_dense hG twoF
    (fun s ↦ if s = "A" then ⟨hsP, P_mem_hull (D := hsData) S⟩
      else if s = "s" then ⟨ordZ β, hβ⟩
      else if s = "n" then ⟨natZ n, Hull.natZ_mem S n⟩
      else if s = "m" then ⟨natZ m, Hull.natZ_mem S m⟩
      else if s = "v" then ⟨valZ v, (fx_valZ hS.omega_mem hβ hv).1⟩
      else ⟨valZ w, (fx_valZ hS.omega_mem hβ hw).1⟩) (by simp)
    (fun a ↦ ∃ kk,
      ZFSet.pair (ZFSet.pair (ordZ β) (ZFSet.pair (natZ n) kk)) (valZ v) ∈ a ∧
      ZFSet.pair (ZFSet.pair (ordZ β) (ZFSet.pair (natZ m) kk)) (valZ w) ∈ a)
    (fun a b ↦ by
      rw [realize_twoF]
      simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
        Function.update_of_ne, Function.comp_apply, ↓reduceIte])
    (fun p ↦ by
      obtain ⟨q, k, hpq, hq1, hq2⟩ := exists_ext_two p hnm hv hw
      exact ⟨q, hpq, natZ k, ent_mem_code.2 hq1, ent_mem_code.2 hq2⟩)
  obtain ⟨k, rfl, hk1⟩ := pair_mem_code h1
  obtain ⟨k', hkk, hk2⟩ := pair_mem_code h2
  obtain rfl := Cohen.natZ_injective hkk
  exact ⟨k, cOf_eq hG hqG hk1, cOf_eq hG hqG hk2⟩

/-- **Onto-ness** (values): every legal value is taken by every row. -/
theorem exists_cOf_eq {β : Stage} (hβ : StIn S β) (n : ℕ) {v : Val} (hv : Val.Typed β v) :
    ∃ k, cOf S G β n k = v := by
  obtain ⟨k, hk, -⟩ := exists_cOf_two hS hG hβ (Nat.succ_ne_self n).symm hv hv
  exact ⟨k, hk⟩

/-- **Onto-ness**: for `β` in `S` and `γ < β`, every `g_{γ,m}` is a value of `g_{β,n}`, so
`g_{β,n}` maps `ω` onto `A_β`. -/
theorem exists_pair_mem_gVal {β γ : Stage} (hβ : StIn S β) (hγ : γ < β) (n m : ℕ) :
    ∃ k, ZFSet.pair (natZ k) (gVal S G (γ, m)) ∈ gVal S G (β, n) := by
  obtain ⟨k, hk⟩ := exists_cOf_eq hS hG hβ n (v := Sum.inr (γ, m)) hγ
  exact ⟨k, (mem_gVal hS hG hβ).2 ⟨k, by rw [hk, vVal_inr]⟩⟩

/-- **The dense sets of L2, later stages**: two different rows of a stage `β > 0` take the
values `(0, 0)` and `(0, 1)` at a common position. -/
theorem exists_cOf_sep_pos {β : Stage} (hβ : StIn S β) (hpos : β ≠ ⊥) {n m : ℕ} (hnm : n ≠ m) :
    ∃ k, cOf S G β n k = Sum.inr (⊥, 0) ∧ cOf S G β m k = Sum.inr (⊥, 1) :=
  exists_cOf_two hS hG hβ hnm (v := Sum.inr (⊥, 0)) (w := Sum.inr (⊥, 1))
    (bot_lt_iff_ne_bot.2 hpos) (bot_lt_iff_ne_bot.2 hpos)

/-- **The dense sets of L2, stage `0`**: two different rows differ at some bit. -/
theorem exists_cOf_sep_bot {n m : ℕ} (hnm : n ≠ m) :
    ∃ k, cOf S G ⊥ n k = Sum.inl true ∧ cOf S G ⊥ m k = Sum.inl false :=
  exists_cOf_two hS hG (stIn_bot S) hnm (v := Sum.inl true) (w := Sum.inl false) rfl rfl

end Density

/-! ### Summary -/

/-- **Push H1b2 summary** for the hull `S = hsHull` and `G = genericG S`: the generics of stage
`0` and the family `{C_β : β in S}` are in `N`, every `C_β` is `{g_{β,n} : n}`, the generics of
stage `0` are Cohen reals read off `cOf`, and two different rows of stage `0` differ at some
bit. -/
theorem hs_summary :
    HSHull hsHull ∧ IsGenericM hsHull (genericG hsHull) ∧
      (∀ n, gVal hsHull (genericG hsHull) (⊥, n) ∈ modelNOf hsHull (genericG hsHull)) ∧
      famVal hsHull (genericG hsHull) ∈ modelNOf hsHull (genericG hsHull) ∧
      (∀ β z, z ∈ CVal hsHull (genericG hsHull) β ↔
        ∃ n, z = gVal hsHull (genericG hsHull) (β, n)) ∧
      (∀ n z, z ∈ gVal hsHull (genericG hsHull) (⊥, n) ↔
        ∃ k b, cOf hsHull (genericG hsHull) ⊥ n k = Sum.inl b ∧
          z = ZFSet.pair (natZ k) (Cohen.boolZ b)) ∧
      ∀ n m, n ≠ m → ∃ k, cOf hsHull (genericG hsHull) ⊥ n k = Sum.inl true ∧
        cOf hsHull (genericG hsHull) ⊥ m k = Sum.inl false := by
  have hG := isGenericM_genericG hsHull
  have hS := hsHull_spec
  exact ⟨hS, hG, fun n ↦ gVal_mem_modelNOf hS hG (ℓ := (⊥, n)) (stIn_bot _),
    famVal_mem_modelNOf hS hG, fun _ _ ↦ mem_CVal hS hG, fun _ _ ↦ mem_gVal_bot hS hG,
    fun _ _ hnm ↦ exists_cOf_sep_bot hS hG hnm⟩

end OnbCohen.HS
