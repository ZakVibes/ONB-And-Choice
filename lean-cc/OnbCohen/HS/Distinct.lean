import OnbCohen.HS.Identify
import OnbCohen.Cohen.NotCC

/-!
# L2: distinct labels name distinct generics (Push H1c, checkpoint 1)

Design `hs-design.md` §4, L2 (with amendment A6: the *forcing form*).

## Hull level (one generic)
* `gVal_injective`: for a hull `S` (`HSHull S`), a generic `G` and labels `ℓ`, `ℓ'` whose stages
  are in `S`: `g_ℓ = g_ℓ' → ℓ = ℓ'`. Stage `0`: two rows differ at a bit; same later stage:
  two rows take the values `g_{0,0}`, `g_{0,1}` at a common position; different stages
  `β < γ`: `g_{β,n}` is a value of `g_{γ,m}`, so they differ by well-foundedness of `∈`.

## Forcing form (every condition of V)
* `not_frcEq_gName`: for labels `ℓ ≠ ℓ'` **no condition `p` of V** forces `ġ_ℓ = ġ_ℓ'`.
  Route: the truth lemma, in a countable hull built *for the given `p`, `ℓ`, `ℓ'`* (the seed of
  `hsHull` together with `code p` and the two stages), and a generic filter through `p`
  (`genericGFrom`). So the statement really is about every condition of V, not only about
  the conditions of one hull.
* `frc_gName_ne`: every condition forces `ġ_ℓ ≠ ġ_ℓ'`.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen

/-! ### Hull level -/

section HullLevel

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)} (hS : HSHull S) (hG : IsGenericM S G)
include hS hG

/-- Two different rows of stage `0` have different generics. -/
theorem gVal_bot_ne {n m : ℕ} (hnm : n ≠ m) : gVal S G (⊥, n) ≠ gVal S G (⊥, m) := by
  intro h
  obtain ⟨k, hk1, hk2⟩ := exists_cOf_sep_bot hS hG hnm
  have h1 : ZFSet.pair (natZ k) (boolZ true) ∈ gVal S G (⊥, n) :=
    (mem_gVal_bot hS hG).2 ⟨k, true, hk1, rfl⟩
  rw [h] at h1
  obtain ⟨k', b, hb, he⟩ := (mem_gVal_bot hS hG).1 h1
  obtain ⟨e1, e2⟩ := ZFSet.pair_inj.1 he
  obtain rfl := natZ_injective e1
  obtain rfl := boolZ_inj.1 e2
  rw [hk2] at hb
  simp at hb

/-- Two different rows of the same stage (in `S`) have different generics. -/
theorem gVal_row_ne {β : Stage} (hβ : StIn S β) {n m : ℕ} (hnm : n ≠ m) :
    gVal S G (β, n) ≠ gVal S G (β, m) := by
  by_cases hpos : β = ⊥
  · subst hpos
    exact gVal_bot_ne hS hG hnm
  intro h
  obtain ⟨k, hk1, hk2⟩ := exists_cOf_sep_pos hS hG hβ hpos hnm
  have h1 : ZFSet.pair (natZ k) (gVal S G (⊥, 0)) ∈ gVal S G (β, n) :=
    (mem_gVal_pos hS hG hβ hpos).2 ⟨k, _, hk1, bot_lt_iff_ne_bot.2 hpos, rfl⟩
  rw [h] at h1
  obtain ⟨k', ℓ, hℓ, -, he⟩ := (mem_gVal_pos hS hG hβ hpos).1 h1
  obtain ⟨e1, e2⟩ := ZFSet.pair_inj.1 he
  obtain rfl := natZ_injective e1
  rw [hk2] at hℓ
  obtain rfl := Sum.inr_injective hℓ
  exact gVal_bot_ne hS hG (by decide) e2

/-- Generics of different stages are different: the earlier one is a value of the later one. -/
theorem gVal_stage_ne {β γ : Stage} (hγ : StIn S γ) (hβγ : β < γ) (n m : ℕ) :
    gVal S G (β, n) ≠ gVal S G (γ, m) := by
  intro h
  obtain ⟨k, hk⟩ := exists_pair_mem_gVal hS hG hγ hβγ m n
  rw [h] at hk
  -- `x ∈ {natZ k, x} ∈ (natZ k, x) ∈ x`
  set x := gVal S G (γ, m)
  have h1 : x ∈ ({natZ k, x} : ZFSet.{0}) := by simp
  have h2 : ({natZ k, x} : ZFSet.{0}) ∈ ZFSet.pair (natZ k) x := by simp [ZFSet.pair]
  have hr1 := ZFSet.rank_lt_of_mem h1
  have hr2 := ZFSet.rank_lt_of_mem h2
  have hr3 := ZFSet.rank_lt_of_mem hk
  exact lt_irrefl _ (hr1.trans (hr2.trans hr3))

/-- **L2, hull level.** Labels with stages in `S` and equal generics are equal. -/
theorem gVal_injective {ℓ ℓ' : Label} (hℓ : StIn S ℓ.1) (hℓ' : StIn S ℓ'.1)
    (h : gVal S G ℓ = gVal S G ℓ') : ℓ = ℓ' := by
  obtain ⟨β, n⟩ := ℓ
  obtain ⟨γ, m⟩ := ℓ'
  rcases lt_trichotomy β γ with hlt | rfl | hgt
  · exact absurd h (gVal_stage_ne hS hG hℓ' hlt n m)
  · by_contra hne
    exact gVal_row_ne hS hG hℓ (fun e ↦ hne (by rw [e])) h
  · exact absurd h.symm (gVal_stage_ne hS hG hℓ hgt m n)

/-- The sets `C_β` at different stages of `S` are disjoint. -/
theorem CVal_disjoint {β γ : Stage} (hβ : StIn S β) (hγ : StIn S γ) (hne : β ≠ γ)
    {z : ZFSet.{0}} (h1 : z ∈ CVal S G β) (h2 : z ∈ CVal S G γ) : False := by
  obtain ⟨n, rfl⟩ := (mem_CVal hS hG).1 h1
  obtain ⟨m, hm⟩ := (mem_CVal hS hG).1 h2
  exact hne (congrArg Prod.fst (gVal_injective hS hG (ℓ := (β, n)) (ℓ' := (γ, m)) hβ hγ hm))

/-- `β ↦ C_β` is injective on the stages of `S`. -/
theorem CVal_injective {β γ : Stage} (hβ : StIn S β) (hγ : StIn S γ)
    (h : CVal S G β = CVal S G γ) : β = γ := by
  by_contra hne
  have h1 : gVal S G (β, 0) ∈ CVal S G β := (mem_CVal hS hG).2 ⟨0, rfl⟩
  exact CVal_disjoint hS hG hβ hγ hne h1 (h ▸ h1)

end HullLevel

/-! ### Forcing form -/

/-- The seed of the hull used for a given condition and two labels. -/
noncomputable def l2Seed (p : HCond) (ℓ ℓ' : Label) : Set ZFSet.{0} :=
  hsSeed ∪ {code p, ordZ ℓ.1, ordZ ℓ'.1}

theorem countable_l2Seed (p : HCond) (ℓ ℓ' : Label) : (l2Seed p ℓ ℓ').Countable :=
  countable_hsSeed.union (Set.to_countable _)

/-- A countable hull containing `code p` and the stages of `ℓ`, `ℓ'`. -/
noncomputable def l2Hull (p : HCond) (ℓ ℓ' : Label) :
    (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0} :=
  hsData.hull (l2Seed p ℓ ℓ') (countable_l2Seed p ℓ ℓ')

instance (p : HCond) (ℓ ℓ' : Label) : Countable (l2Hull p ℓ ℓ') :=
  inferInstanceAs (Countable (hsData.hull _ _))

theorem l2Hull_spec (p : HCond) (ℓ ℓ' : Label) : HSHull (l2Hull p ℓ ℓ') := by
  have h := hsData.subset_hull (l2Seed p ℓ ℓ') (countable_l2Seed p ℓ ℓ')
  refine ⟨h ?_, h ?_, h ?_, h ?_, h ?_, h ?_⟩ <;> simp [l2Seed, hsSeed]

theorem code_mem_l2Hull (p : HCond) (ℓ ℓ' : Label) : code p ∈ l2Hull p ℓ ℓ' :=
  hsData.subset_hull (l2Seed p ℓ ℓ') (countable_l2Seed p ℓ ℓ') (by simp [l2Seed])

theorem stIn_l2Hull_left (p : HCond) (ℓ ℓ' : Label) : StIn (l2Hull p ℓ ℓ') ℓ.1 :=
  hsData.subset_hull (l2Seed p ℓ ℓ') (countable_l2Seed p ℓ ℓ') (by simp [l2Seed])

theorem stIn_l2Hull_right (p : HCond) (ℓ ℓ' : Label) : StIn (l2Hull p ℓ ℓ') ℓ'.1 :=
  hsData.subset_hull (l2Seed p ℓ ℓ') (countable_l2Seed p ℓ ℓ') (by simp [l2Seed])

/-- `p ⊩ x₀ = x₁` at the names `a`, `b` is `frcEq p a b`. -/
theorem frc_eqB_pair (q a b : ZFSet.{0}) :
    hsData.Frc q (eqB 0 1) default ![a, b] ↔ hsData.frcEq q a b := Iff.rfl

/-- `p ⊩ x₀ ∈ x₁` at the names `a`, `b` is `frcMem p a b`. -/
theorem frc_memB_pair (q a b : ZFSet.{0}) :
    hsData.Frc q (memB 0 1) default ![a, b] ↔ hsData.frcMem q a b := Iff.rfl

section ForcingForm

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]

theorem realizeN_memB {G : Set (Hull.Model S)} {n : ℕ} (v : Empty → NOf S G)
    (xs : Fin n → NOf S G) (i j : Fin n) :
    (memB i j).Realize v xs ↔ (xs i).1 ∈ (xs j).1 := Iff.rfl

theorem realizeN_eqB {G : Set (Hull.Model S)} {n : ℕ} (v : Empty → NOf S G)
    (xs : Fin n → NOf S G) (i j : Fin n) :
    (eqB i j).Realize v xs ↔ xs i = xs j := Iff.rfl

/-- The two hull names `ġ_ℓ`, `ġ_ℓ'`. -/
noncomputable def gPair (hS : HSHull S) {ℓ ℓ' : Label} (h1 : StIn S ℓ.1) (h2 : StIn S ℓ'.1) :
    Fin 2 → S :=
  ![⟨gName ℓ, gName_mem_hull hS h1⟩, ⟨gName ℓ', gName_mem_hull hS h2⟩]

omit [Countable S] in
theorem gPair_val (hS : HSHull S) {ℓ ℓ' : Label} (h1 : StIn S ℓ.1) (h2 : StIn S ℓ'.1) :
    (fun k ↦ (gPair hS h1 h2 k).1) = ![gName ℓ, gName ℓ'] := by
  funext k
  fin_cases k <;> rfl

omit [Countable S] in
theorem gPair_names (hS : HSHull S) {ℓ ℓ' : Label} (h1 : StIn S ℓ.1) (h2 : StIn S ℓ'.1)
    (k : Fin 2) :
    hsData.IsName (gPair hS h1 h2 k).1 ∧ hsData.HS (gPair hS h1 h2 k).1 := by
  fin_cases k
  · exact ⟨isName_gName ℓ, hs_gName ℓ⟩
  · exact ⟨isName_gName ℓ', hs_gName ℓ'⟩

/-- L2 in forcing form for the conditions of one hull. -/
theorem not_frcEq_gName_of_hull (hS : HSHull S) {ℓ ℓ' : Label} (h1 : StIn S ℓ.1)
    (h2 : StIn S ℓ'.1) (hne : ℓ ≠ ℓ') {p : HCond} (hp : code p ∈ S) :
    ¬ hsData.frcEq (code p) (gName ℓ) (gName ℓ') := by
  intro hfrc
  let c : CondM S := ⟨coll S ⟨code p, hp⟩, (PM_collapse S _).2 (code_mem_hsP p)⟩
  have hG := isGenericM_genericGFrom S c
  have hc := mem_genericGFrom S c
  have hf : hsData.Frc (⟨code p, hp⟩ : S).1 (eqB 0 1) default
      (fun k ↦ (gPair hS h1 h2 k).1) := by
    rw [gPair_val]
    exact hfrc
  have r := (truth_lemma hG (eqB 0 1) (gPair hS h1 h2) (gPair_names hS h1 h2)).2 ⟨_, hc, hf⟩
  have e := congrArg Subtype.val ((realizeN_eqB _ _ 0 1).1 r)
  have e1 : val (GzOf S (genericGFrom S c)) (coll S (gPair hS h1 h2 0)).1 = gVal S _ ℓ :=
    val_coll_gName hS hG ℓ h1
  have e2 : val (GzOf S (genericGFrom S c)) (coll S (gPair hS h1 h2 1)).1 = gVal S _ ℓ' :=
    val_coll_gName hS hG ℓ' h2
  exact hne (gVal_injective hS hG h1 h2 (e1.symm.trans (e.trans e2)))

end ForcingForm

/-- **L2, forcing form.** For labels `ℓ ≠ ℓ'`, no condition of V forces `ġ_ℓ = ġ_ℓ'`. -/
theorem not_frcEq_gName {ℓ ℓ' : Label} (hne : ℓ ≠ ℓ') (p : HCond) :
    ¬ hsData.frcEq (code p) (gName ℓ) (gName ℓ') :=
  not_frcEq_gName_of_hull (l2Hull_spec p ℓ ℓ') (stIn_l2Hull_left p ℓ ℓ')
    (stIn_l2Hull_right p ℓ ℓ') hne (code_mem_l2Hull p ℓ ℓ')

/-- **L2, positive form.** Every condition forces `ġ_ℓ ≠ ġ_ℓ'` for `ℓ ≠ ℓ'`. -/
theorem frc_gName_ne {ℓ ℓ' : Label} (hne : ℓ ≠ ℓ') (p : HCond) :
    hsData.Frc (code p) (eqB 0 1).not default ![gName ℓ, gName ℓ'] := by
  rw [SymForcingData.frc_not]
  intro q hq _ h
  obtain ⟨q, rfl⟩ := mem_hsP.1 hq
  exact not_frcEq_gName hne q ((frc_eqB_pair _ _ _).1 h)

end OnbCohen.HS
