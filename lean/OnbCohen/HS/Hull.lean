import OnbCohen.HS.Instance
import OnbCohen.Forcing.TruthLemma

/-!
# Elementary hulls of the flat Holy–Schilhan data: ordinals and conditions (Push H1b2, part 1)

Design `hs-design.md` §6 ("Collapse (corrected by A2)"). Everything is for an elementary hull
`S` of `hsData` (`Lset.sum (Lfrc hsData)`).

## General hull tools (any `SymForcingData`)
* `app_mem_hull`: closure of `S` under application of a table: if `T, a ∈ S`, `(a, b) ∈ T` and
  `b` is the only such value, then `b ∈ S`.
* `app_mem_hull'`: the same for the inverse of an injective table.
* `subset_hull_of_countable`: a set `x ∈ S` whose elements are enumerated by some `g : ℕ → V`
  is a subset of `S` (needs `ω ∈ S`).
* `finite_mem_hull`: a finite set of elements of `S` is in `S`.

## Countable ordinals
* `countable_ordZ`: every `ordZ β` is countable (in V).
* `StIn S β` ("the stage `β` is in `S`"): `ordZ β ∈ S`; downward closed (`StIn.of_le`),
  `ordZ_subset_hull`, and the collapse fixes it (`coll_ordZ`).

## Conditions
* `code_mem_hull_iff`: `code p ∈ S` iff every stage of `p.supp` is in `S`.
* `coll_code`, `coll_of_mem_P`: the collapse fixes every condition of `S`.
* `PM_iff`, `leM_iff`: the collapsed conditions and order are the concrete ones.
* `condG S G : Set HCond` and its filter properties (`condG_down`, `condG_directed`,
  `condG_compatible`), `mem_GzOf_iff`, `GzOf_subset`, `one_mem_GzOf`.
* `exists_condG_of_dense`: a generic meets every dense property that is definable with
  parameters in `S`.

`ω ∈ S` is a hypothesis (`hω`) throughout; the hull predicate `HSHull` of part 2 provides it.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Forcing.Named

/-! ### General hull tools -/

section Tools

variable {𝒢 : Type} [Group 𝒢] (D : SymForcingData 𝒢)

/-- `(a, b) ∈ t` for arbitrary variable names `a`, `b`, `t`. -/
def pairAt (a b t : String) : (Lset.sum (Lfrc D)).Formula String :=
  (pairInF D "t").relabel fun s ↦ if s = "a" then a else if s = "b" then b else t

@[simp]
theorem realize_pairAt (a b t : String) (v : String → ZFSet.{0}) :
    (pairAt D a b t).Realize v ↔ ZFSet.pair (v a) (v b) ∈ v t := by
  rw [pairAt, Formula.realize_relabel, realize_pairInF _ (by decide)]
  simp

variable {D} (S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0})

/-- **Closure of the hull under application of a table.** If `T ∈ S`, `a ∈ S`, `(a, b) ∈ T`
and `b` is the only value of `T` at `a`, then `b ∈ S`. -/
theorem app_mem_hull {T a b : ZFSet.{0}} (hT : T ∈ S) (ha : a ∈ S) (hab : ZFSet.pair a b ∈ T)
    (huniq : ∀ b', ZFSet.pair a b' ∈ T → b' = b) : b ∈ S := by
  obtain ⟨c, hc⟩ := Hull.exists_mem_of_realize S (pairAt D "a" "b" "t") "b"
    (fun s ↦ if s = "t" then ⟨T, hT⟩ else ⟨a, ha⟩) ⟨b, by simpa using hab⟩
  simp only [realize_pairAt, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
    Function.update_of_ne, Function.comp_apply, ↓reduceIte] at hc
  exact huniq c.1 hc ▸ c.2

/-- The same for the inverse of an injective table: if `T, b ∈ S`, `(a, b) ∈ T` and `a` is the
only argument of `T` with value `b`, then `a ∈ S`. -/
theorem app_mem_hull' {T a b : ZFSet.{0}} (hT : T ∈ S) (hb : b ∈ S) (hab : ZFSet.pair a b ∈ T)
    (huniq : ∀ a', ZFSet.pair a' b ∈ T → a' = a) : a ∈ S := by
  obtain ⟨c, hc⟩ := Hull.exists_mem_of_realize S (pairAt D "a" "b" "t") "a"
    (fun s ↦ if s = "t" then ⟨T, hT⟩ else ⟨b, hb⟩) ⟨a, by simpa using hab⟩
  simp only [realize_pairAt, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
    Function.update_of_ne, Function.comp_apply, ↓reduceIte] at hc
  exact huniq c.1 hc ▸ c.2

variable (D) in
/-- "`f` is a functional set of pairs and every element of `x` is a value of `f` at an element
of `w`" (free variables `"f"`, `"x"`, `"w"`). -/
def ctblF : (Lset.sum (Lfrc D)).Formula String :=
  allF "y" (memF "y" "x" ⟹ exF "n" (memF "n" "w" ⊓ pairAt D "n" "y" "f")) ⊓
    allF "n" (allF "y" (allF "z" (pairAt D "n" "y" "f" ⟹ pairAt D "n" "z" "f" ⟹ eqF "y" "z")))

theorem realize_ctblF (v : String → ZFSet.{0}) :
    (ctblF D).Realize v ↔
      (∀ y ∈ v "x", ∃ n ∈ v "w", ZFSet.pair n y ∈ v "f") ∧
        ∀ n y z, ZFSet.pair n y ∈ v "f" → ZFSet.pair n z ∈ v "f" → y = z := by
  simp only [ctblF, Formula.realize_inf, realize_allF, Formula.realize_imp, realize_exF,
    realize_memF, realize_pairAt, realize_eqF, Function.update_self, ne_eq, String.reduceEq,
    not_false_eq_true, Function.update_of_ne]

/-- **Countable sets of the hull are subsets of the hull.** -/
theorem subset_hull_of_countable (hω : ZFSet.omega ∈ S) {x : ZFSet.{0}} (hx : x ∈ S)
    (hc : ∃ g : ℕ → ZFSet.{0}, ∀ y ∈ x, ∃ n, g n = y) : ∀ y ∈ x, y ∈ S := by
  obtain ⟨g, hg⟩ := hc
  obtain ⟨f, hf⟩ := Hull.exists_mem_of_realize S (ctblF D) "f"
    (fun s ↦ if s = "x" then ⟨x, hx⟩ else ⟨ZFSet.omega, hω⟩)
    ⟨ZFSet.range fun n : ℕ ↦ ZFSet.pair (natZ n) (g n), by
      rw [realize_ctblF]
      simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
        Function.update_of_ne, Function.comp_apply, ↓reduceIte, ZFSet.mem_range,
        ZFSet.pair_inj]
      refine ⟨fun y hy ↦ ?_, ?_⟩
      · obtain ⟨n, rfl⟩ := hg y hy
        exact ⟨natZ n, mem_omega_iff.2 ⟨n, rfl⟩, n, rfl, rfl⟩
      · rintro n y z ⟨m, hm, rfl⟩ ⟨m', hm', rfl⟩
        rw [Cohen.natZ_injective (hm.trans hm'.symm)]⟩
  rw [realize_ctblF] at hf
  simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
    Function.update_of_ne, Function.comp_apply, ↓reduceIte] at hf
  intro y hy
  obtain ⟨n, hn, hny⟩ := hf.1 y hy
  obtain ⟨m, rfl⟩ := mem_omega_iff.1 hn
  exact app_mem_hull S f.2 (Hull.natZ_mem S m) hny fun b' hb' ↦ hf.2 _ _ _ hb' hny

omit [Group 𝒢] in
/-- A finite set of elements of the hull is in the hull. -/
theorem finite_mem_hull {L' : FirstOrder.Language.{0, 0}} [L'.Structure ZFSet.{0}]
    (S : (Lset.sum L').ElementarySubstructure ZFSet.{0}) {x : ZFSet.{0}}
    (hfin : x.toSet.Finite) (h : ∀ z ∈ x, z ∈ S) : x ∈ S := by
  suffices key : ∀ t : Finset ZFSet.{0}, (∀ z ∈ t, z ∈ S) →
      ∀ x : ZFSet.{0}, (∀ z, z ∈ x ↔ z ∈ t) → x ∈ S by
    exact key hfin.toFinset (fun z hz ↦ h z ((Set.Finite.mem_toFinset _).1 hz)) x
      (fun z ↦ by rw [Set.Finite.mem_toFinset]; rfl)
  classical
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _ x hx
    have : x = ∅ := ZFSet.eq_empty x |>.2 fun z hz ↦ by simpa using (hx z).1 hz
    exact this ▸ Hull.empty_mem S
  | insert a t _ ih =>
    intro ht x hx
    have hy := ih (fun z hz ↦ ht z (Finset.mem_insert_of_mem hz)) (x.sep (· ∈ t)) fun z ↦ by
      rw [ZFSet.mem_sep, hx]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_insert_of_mem h, h⟩⟩
    have : x = insert a (x.sep (· ∈ t)) := by
      ext z
      rw [ZFSet.mem_insert_iff, ZFSet.mem_sep, hx, Finset.mem_insert]
      tauto
    exact this ▸ Hull.insert_mem S (ht a (Finset.mem_insert_self a t)) hy

end Tools

/-! ### Countable ordinals -/

/-- **Every `ordZ β` is countable**: its elements are enumerated by a map from `ℕ`. -/
theorem countable_ordZ (β : Stage) : ∃ g : ℕ → ZFSet.{0}, ∀ y ∈ ordZ β, ∃ n, g n = y := by
  have hlt : Cardinal.mk (Set.Iio β) < Cardinal.aleph 1 := by
    have h := Cardinal.mk_Iio_lt β (by rw [Cardinal.mk_toType, Ordinal.type_toType]; simp)
    rwa [Cardinal.mk_toType, Cardinal.card_ord] at h
  have hc : (Set.Iio β).Countable := by
    rw [← Set.countable_coe_iff, ← Cardinal.mk_le_aleph0_iff]
    exact Cardinal.lt_aleph_one_iff.1 hlt
  obtain ⟨f, hf⟩ := Set.countable_iff_exists_subset_range.1 hc
  refine ⟨fun n ↦ ordZ (f n), fun y hy ↦ ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := mem_ordZ.1 hy
  obtain ⟨n, hn⟩ := hf hγ
  exact ⟨n, congrArg ordZ hn⟩

/-! ### Stages in the hull -/

section Hull

variable (S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0})

/-- **The stage `β` is in `S`**: its von Neumann ordinal `ordZ β` is. -/
def StIn (β : Stage) : Prop := ordZ β ∈ S

theorem stIn_bot : StIn S ⊥ := by
  rw [StIn, ordZ_bot]
  exact Hull.empty_mem S

variable {S}

/-- **`α ∈ S ∩ ω₁ → α ⊆ S`.** -/
theorem ordZ_subset_hull (hω : ZFSet.omega ∈ S) {β : Stage} (h : StIn S β) :
    ∀ y ∈ ordZ β, y ∈ S :=
  subset_hull_of_countable S hω h (countable_ordZ β)

/-- The stages in `S` are downward closed. -/
theorem StIn.of_lt (hω : ZFSet.omega ∈ S) {β γ : Stage} (h : StIn S β) (hγ : γ < β) :
    StIn S γ :=
  ordZ_subset_hull hω h _ (ordZ_mem_ordZ hγ)

theorem StIn.of_le (hω : ZFSet.omega ∈ S) {β γ : Stage} (h : StIn S β) (hγ : γ ≤ β) :
    StIn S γ := by
  rcases hγ.eq_or_lt with rfl | hlt
  · exact h
  · exact h.of_lt hω hlt

/-- The von Neumann successor: `ordZ (α + 1) = ordZ α ∪ {ordZ α}`. -/
theorem ordZ_succ (α : Stage) : ordZ (Order.succ α) = insert (ordZ α) (ordZ α) := by
  have : NoMaxOrder Stage := Cardinal.noMaxOrder (Cardinal.aleph0_le_aleph 1)
  ext z
  rw [mem_ordZ, ZFSet.mem_insert_iff, mem_ordZ]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    rcases (Order.lt_succ_iff.1 hγ).eq_or_lt with rfl | h
    · exact Or.inl rfl
    · exact Or.inr ⟨γ, h, rfl⟩
  · rintro (rfl | ⟨γ, hγ, rfl⟩)
    · exact ⟨α, Order.lt_succ α, rfl⟩
    · exact ⟨γ, hγ.trans (Order.lt_succ α), rfl⟩

/-- The stages in `S` are closed under successor. -/
theorem StIn.succ {α : Stage} (h : StIn S α) : StIn S (Order.succ α) := by
  rw [StIn, ordZ_succ]
  exact Hull.succ_mem S h

/-- The components of a label code in `S`: its stage is in `S`. -/
theorem stIn_of_labZ_mem {ℓ : Label} (h : labZ ℓ ∈ S) : StIn S ℓ.1 :=
  (Hull.mem_of_pair_mem S h).1

variable [Countable S]

variable (S) in
/-- `x ∈ S` and the collapse fixes `x`. -/
def Fx (x : ZFSet.{0}) : Prop := ∃ h : x ∈ S, (coll S ⟨x, h⟩).1 = x

theorem Fx.mem {x : ZFSet.{0}} (h : Fx S x) : x ∈ S := h.1

theorem fx_pair {a b : ZFSet.{0}} (ha : Fx S a) (hb : Fx S b) : Fx S (ZFSet.pair a b) := by
  obtain ⟨ha, ea⟩ := ha
  obtain ⟨hb, eb⟩ := hb
  exact ⟨Hull.pair_mem S ha hb, (Hull.collapse_pair S ⟨a, ha⟩ ⟨b, hb⟩).trans
    (congrArg₂ ZFSet.pair ea eb)⟩

theorem fx_of_mem {x : ZFSet.{0}} (hx : x ∈ S) (h : ∀ y ∈ x, Fx S y) : Fx S x :=
  ⟨hx, Hull.collapse_eq_self S ⟨x, hx⟩ h⟩

theorem fx_isHF {x : ZFSet.{0}} (hx : IsHF x) : Fx S x :=
  ⟨Hull.mem_of_isHF S hx, Hull.collapse_isHF S hx⟩

theorem fx_natZ (n : ℕ) : Fx S (natZ n) := fx_isHF (isHF_natZ n)

theorem fx_boolZ (b : Bool) : Fx S (Cohen.boolZ b) := fx_natZ _

/-- **The collapse fixes the ordinals of `S` below `ω₁`.** -/
theorem fx_ordZ (hω : ZFSet.omega ∈ S) {β : Stage} (h : StIn S β) : Fx S (ordZ β) := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    refine fx_of_mem h fun y hy ↦ ?_
    obtain ⟨γ, hγ, rfl⟩ := mem_ordZ.1 hy
    exact ih γ hγ (h.of_lt hω hγ)

/-- `coll S (ordZ β) = ordZ β` for a stage `β` in `S`. -/
theorem coll_ordZ (hω : ZFSet.omega ∈ S) {β : Stage} (h : StIn S β) :
    (coll S ⟨ordZ β, h⟩).1 = ordZ β :=
  (fx_ordZ hω h).2

theorem fx_labZ (hω : ZFSet.omega ∈ S) {ℓ : Label} (h : StIn S ℓ.1) : Fx S (labZ ℓ) :=
  fx_pair (fx_ordZ hω h) (fx_natZ _)

theorem fx_valZ (hω : ZFSet.omega ∈ S) {β : Stage} (h : StIn S β) {v : Val}
    (hv : Val.Typed β v) : Fx S (valZ v) := by
  rcases v with b | ℓ
  · exact fx_boolZ b
  · exact fx_labZ hω (h.of_lt hω hv)

theorem fx_ent (hω : ZFSet.omega ∈ S) {β : Stage} (h : StIn S β) (n k : ℕ) {v : Val}
    (hv : Val.Typed β v) : Fx S (ent β n k v) :=
  fx_pair (fx_pair (fx_ordZ hω h) (fx_pair (fx_natZ n) (fx_natZ k))) (fx_valZ hω h hv)

/-! ### Conditions in the hull -/

/-- The code of a condition is a finite set. -/
theorem finite_code (p : HCond) : (code p).toSet.Finite := by
  refine (p.finite_supp.image fun x ↦ (p x).elim ∅ fun v ↦ ent x.1 x.2.1 x.2.2 v).subset ?_
  intro z hz
  obtain ⟨β, n, k, v, h, rfl⟩ := mem_code.1 hz
  exact ⟨(β, n, k), by simp [h], by simp [h]⟩

theorem fx_code (hω : ZFSet.omega ∈ S) {p : HCond} (h : ∀ β ∈ p.supp, StIn S β) :
    Fx S (code p) := by
  have hent : ∀ z ∈ code p, Fx S z := fun z hz ↦ by
    obtain ⟨β, n, k, v, hv, rfl⟩ := mem_code.1 hz
    exact fx_ent hω (h β (HCond.mem_supp_of_apply hv)) n k (p.typed' hv)
  exact fx_of_mem (finite_mem_hull S (finite_code p) fun z hz ↦ (hent z hz).1) hent

/-- **A condition is in `S` iff all its stages are.** -/
theorem code_mem_hull_iff (hω : ZFSet.omega ∈ S) {p : HCond} :
    code p ∈ S ↔ ∀ β ∈ p.supp, StIn S β := by
  refine ⟨fun h β hβ ↦ ?_, fun h ↦ (fx_code hω h).1⟩
  obtain ⟨n, k, hk⟩ := HCond.mem_supp.1 hβ
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hk
  have hc : ∃ g : ℕ → ZFSet.{0}, ∀ y ∈ code p, ∃ n, g n = y := by
    obtain ⟨g, hg⟩ := Set.countable_iff_exists_subset_range.1 (finite_code p).countable
    exact ⟨g, fun y hy ↦ hg hy⟩
  have he := subset_hull_of_countable S hω h hc _ (ent_mem_code.2 hv)
  exact (Hull.mem_of_pair_mem S (Hull.mem_of_pair_mem S he).1).1

theorem stIn_of_code_mem (hω : ZFSet.omega ∈ S) {p : HCond} (h : code p ∈ S) {β : Stage}
    {n k : ℕ} {v : Val} (hv : p (β, n, k) = some v) : StIn S β :=
  (code_mem_hull_iff hω).1 h β (HCond.mem_supp_of_apply hv)

/-- **The collapse fixes every condition of `S`.** -/
theorem coll_code (hω : ZFSet.omega ∈ S) {p : HCond} (h : code p ∈ S) :
    (coll S ⟨code p, h⟩).1 = code p :=
  (fx_code hω ((code_mem_hull_iff hω).1 h)).2

theorem coll_of_mem_P (hω : ZFSet.omega ∈ S) (x : S) (hx : x.1 ∈ hsP) : (coll S x).1 = x.1 := by
  obtain ⟨p, hp⟩ := mem_hsP.1 hx
  obtain ⟨x, hxS⟩ := x
  subst hp
  exact coll_code hω hxS

omit [Countable S] in
theorem empty_code_mem_hull : code ∅ ∈ S := one_mem_hull (D := hsData) S

theorem oneC_val (hω : ZFSet.omega ∈ S) : (oneC S).1 = code ∅ := coll_code hω _

/-- A collapsed condition is the collapse of a concrete code in `S`. -/
theorem exists_cond_of_PM {w : Hull.Model S} (hw : PM S w) :
    ∃ (c : HCond) (h : code c ∈ S), w = coll S ⟨code c, h⟩ := by
  obtain ⟨x, rfl⟩ := exists_coll S w
  obtain ⟨c, hc⟩ := mem_hsP.1 ((PM_collapse S x).1 hw)
  obtain ⟨x, hx⟩ := x
  subst hc
  exact ⟨c, hx, rfl⟩

/-- **The collapsed conditions are the concrete codes in `S`.** -/
theorem PM_iff (hω : ZFSet.omega ∈ S) (w : Hull.Model S) :
    PM S w ↔ ∃ p : HCond, code p ∈ S ∧ w.1 = code p := by
  constructor
  · intro hw
    obtain ⟨c, h, rfl⟩ := exists_cond_of_PM hw
    exact ⟨c, h, coll_code hω h⟩
  · rintro ⟨p, h, hp⟩
    have : w = coll S ⟨code p, h⟩ := Subtype.ext (hp.trans (coll_code hω h).symm)
    rw [this, PM_collapse]
    exact code_mem_hsP p

/-- **The collapsed order is the concrete one** (reverse inclusion). -/
theorem leM_iff (hω : ZFSet.omega ∈ S) {w w' : Hull.Model S} (hw : PM S w) (hw' : PM S w') :
    leM S w w' ↔ w'.1 ⊆ w.1 := by
  obtain ⟨c, h, rfl⟩ := exists_cond_of_PM hw
  obtain ⟨c', h', rfl⟩ := exists_cond_of_PM hw'
  rw [leM_collapse, coll_code hω, coll_code hω]
  rfl

/-! ### The generic filter as concrete conditions -/

variable {G : Set (Hull.Model S)}

variable (S G) in
/-- **The generic filter as a set of concrete conditions**: the `p` with `code p ∈ S` whose
(collapsed) code is in `G`. -/
def condG : Set HCond := {p | ∃ h : code p ∈ S, coll S ⟨code p, h⟩ ∈ G}

theorem code_mem_of_mem_condG {p : HCond} (hp : p ∈ condG S G) : code p ∈ S := hp.1

/-- The stages of a condition of the generic are in `S`. -/
theorem stIn_of_mem_condG (hω : ZFSet.omega ∈ S) {p : HCond} (hp : p ∈ condG S G) {β : Stage}
    {n k : ℕ} {v : Val} (hv : p (β, n, k) = some v) : StIn S β :=
  stIn_of_code_mem hω hp.1 hv

/-- **`G` consists of concrete conditions.** -/
theorem GzOf_subset (hω : ZFSet.omega ∈ S) (hG : IsGenericM S G) : GzOf S G ⊆ hsP := by
  intro z hz
  rw [GzOf, ZFSet.mem_range] at hz
  obtain ⟨g, rfl⟩ := hz
  obtain ⟨p, -, hp⟩ := (PM_iff hω g.1).1 (hG.subset_PM _ g.2)
  rw [hp]
  exact code_mem_hsP p

theorem code_mem_GzOf (hω : ZFSet.omega ∈ S) (hG : IsGenericM S G) {p : HCond} :
    code p ∈ GzOf S G ↔ p ∈ condG S G := by
  constructor
  · intro hz
    rw [GzOf, ZFSet.mem_range] at hz
    obtain ⟨g, hg⟩ := hz
    obtain ⟨c, h, hc⟩ := exists_cond_of_PM (hG.subset_PM _ g.2)
    have : c = p := code_injective (by rw [← hg, hc, coll_code hω h])
    subst this
    exact ⟨h, hc ▸ g.2⟩
  · rintro ⟨h, hp⟩
    have := (coll_mem_GzOf S (G := G) (x := ⟨code p, h⟩)).2 hp
    rwa [coll_code hω h] at this

theorem mem_GzOf_iff (hω : ZFSet.omega ∈ S) (hG : IsGenericM S G) {z : ZFSet.{0}} :
    z ∈ GzOf S G ↔ ∃ p ∈ condG S G, z = code p := by
  constructor
  · intro hz
    obtain ⟨p, rfl⟩ := mem_hsP.1 (GzOf_subset hω hG hz)
    exact ⟨p, (code_mem_GzOf hω hG).1 hz, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    exact (code_mem_GzOf hω hG).2 hp

theorem empty_mem_condG (hG : IsGenericM S G) : (∅ : HCond) ∈ condG S G :=
  ⟨empty_code_mem_hull, hG.one_mem⟩

theorem one_mem_GzOf (hω : ZFSet.omega ∈ S) (hG : IsGenericM S G) : hsData.one ∈ GzOf S G :=
  (code_mem_GzOf hω hG).2 (empty_mem_condG hG)

/-- `condG` is closed under restriction. -/
theorem condG_down (hω : ZFSet.omega ∈ S) (hG : IsGenericM S G) {p q : HCond}
    (hp : p ∈ condG S G) (h : q ⊆ p) : q ∈ condG S G := by
  obtain ⟨hpS, hpG⟩ := hp
  have hqS : code q ∈ S := (code_mem_hull_iff hω).2 fun β hβ ↦
    (code_mem_hull_iff hω).1 hpS β (HCond.supp_mono h hβ)
  exact ⟨hqS, Gp_up hG hpG (q := ⟨code q, hqS⟩) (code_mem_hsP q) (code_subset_code.2 h)⟩

/-- `condG` is directed. -/
theorem condG_directed (hG : IsGenericM S G) {p q : HCond} (hp : p ∈ condG S G)
    (hq : q ∈ condG S G) : ∃ r ∈ condG S G, p ⊆ r ∧ q ⊆ r := by
  obtain ⟨hpS, hpG⟩ := hp
  obtain ⟨hqS, hqG⟩ := hq
  obtain ⟨r, hrG, hrp, hrq⟩ := Gp_directed hG hpG hqG
  obtain ⟨c, hc⟩ := mem_hsP.1 (Gp_P hG hrG)
  obtain ⟨r, hrS⟩ := r
  subst hc
  exact ⟨c, ⟨hrS, hrG⟩, code_subset_code.1 hrp, code_subset_code.1 hrq⟩

/-- Any two conditions of `condG` are compatible. -/
theorem condG_compatible (hG : IsGenericM S G) {p q : HCond} (hp : p ∈ condG S G)
    (hq : q ∈ condG S G) : HCond.Compatible p q := by
  obtain ⟨r, -, hpr, hqr⟩ := condG_directed hG hp hq
  exact HCond.compatible_of_subset hpr hqr

/-- **Genericity for definable dense properties.** If `Q` is defined by a named formula `φ`
(variable `"x"`, parameters `v` in `S` with `v "A" = P`, not using `"y"`) and every condition
has an extension with `Q`, then some condition of the generic has `Q`. -/
theorem exists_condG_of_dense (hG : IsGenericM S G) (φ : (Lset.sum (Lfrc hsData)).Formula String)
    (v : String → S) (hA : (v "A").1 = hsP) (Q : ZFSet.{0} → Prop)
    (hφ : ∀ a b : ZFSet.{0},
      φ.Realize (Function.update (Function.update (Subtype.val ∘ v) "y" b) "x" a) ↔ Q a)
    (hd : ∀ p : HCond, ∃ q : HCond, p ⊆ q ∧ Q (code q)) :
    ∃ q ∈ condG S G, Q (code q) := by
  have hd' : hsData.DenseBelow Q hsData.one := fun q hq _ ↦ by
    obtain ⟨p, rfl⟩ := mem_hsP.1 hq
    obtain ⟨r, hpr, hr⟩ := hd p
    exact ⟨code r, code_mem_hsP r, code_subset_code.2 hpr, hr⟩
  obtain ⟨q₀, hqG, hQ, -⟩ := exists_G_of_denseBelow hG φ v hA Q hφ (Gp_one hG) hd'
  obtain ⟨c, hc⟩ := mem_hsP.1 (Gp_P hG hqG)
  obtain ⟨q₀, hq₀⟩ := q₀
  subst hc
  exact ⟨c, ⟨hq₀, hqG⟩, hQ⟩

end Hull

end OnbCohen.HS
