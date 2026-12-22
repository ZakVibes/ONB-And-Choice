import OnbCohen.HS.StageGroup
import OnbCohen.HS.StageCond

/-!
# The orbit name at a stage (Push H4b)

Step 2's orbit name of Lemma O at stage `α`,
`K̇ = {(ρ·ẋ, code (ρ·q)) : ρ ∈ Π_{α,D}}`, for a name `ẋ` supported at stages `≤ α` and a
stage-`α` slice `q` (design `hs-design.md` §5; pattern `Cohen/Orbit.lean`).

## Main definitions
* `orbH x p e = {(actName π x, code (π • p)) : π ∈ hsSg e}`.

## Main results
* `orbH_mem_hull`, `exists_mem_hull_of_pair_mem_orbH`: hull membership and Tarski–Vaught
  witnesses.
* `fix_le_sym_orbH`: `K̇` is fixed by `fix A` whenever `A` supports `ẋ`, contains the labels of
  `p` and the rows `{α} × D` (factor `π = π_α π_{≠α}`; the factors commute with `Π_α`).
* `hSat_orbH`: `K̇` is `HSat S α`.
* `mem_val_coll_orbH`: the value of the collapsed orbit name.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Forcing.Named

/-! ### The orbit name -/

/-- **The orbit name** `{(actName π x, code (π • p)) : π ∈ hsSg e}`. -/
noncomputable def orbH (x : ZFSet.{0}) (p : HCond) (e : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.range fun π : hsSg e ↦ ZFSet.pair (hsData.actName π.1 x) (code (π.1 • p))

theorem mem_orbH {x e z : ZFSet.{0}} {p : HCond} :
    z ∈ orbH x p e ↔ ∃ π ∈ hsSg e, z = ZFSet.pair (hsData.actName π x) (code (π • p)) := by
  rw [orbH, ZFSet.mem_range]
  exact ⟨fun ⟨π, h⟩ ↦ ⟨π.1, π.2, h.symm⟩, fun ⟨π, hπ, h⟩ ↦ ⟨⟨π, hπ⟩, h.symm⟩⟩

theorem pair_mem_orbH {x e τ r : ZFSet.{0}} {p : HCond} :
    ZFSet.pair τ r ∈ orbH x p e ↔
      ∃ π ∈ hsSg e, τ = hsData.actName π x ∧ r = code (π • p) := by
  rw [mem_orbH]
  simp only [ZFSet.pair_inj]

theorem isPair_of_mem_orbH {x e z : ZFSet.{0}} {p : HCond} (h : z ∈ orbH x p e) : IsPair z := by
  obtain ⟨_, _, rfl⟩ := mem_orbH.1 h
  exact isPair_pair _ _

theorem isName_orbH {x e : ZFSet.{0}} {p : HCond} (hx : hsData.IsName x) :
    hsData.IsName (orbH x p e) := by
  rw [hsData.isName_iff]
  intro z hz
  obtain ⟨π, -, rfl⟩ := mem_orbH.1 hz
  exact ⟨_, _, rfl, code_mem_hsP _, hsData.isName_actName π hx⟩

/-- `orbH x p e` is literally fixed by `hsSg e`. -/
theorem le_sym_orbH (x e : ZFSet.{0}) (p : HCond) : hsSg e ≤ hsData.sym (orbH x p e) := by
  refine le_sym_of_pairs (hsSg e) (fun _ h ↦ isPair_of_mem_orbH h) ?_
  intro ρ hρ τ r h
  obtain ⟨π, hπ, rfl, rfl⟩ := pair_mem_orbH.1 h
  rw [← hsData.mul_actName, hsData_act, hact_code, ← mul_smul]
  exact pair_mem_orbH.2 ⟨ρ * π, (hsSg e).mul_mem hρ hπ, rfl, rfl⟩

/-! ### Supports of the orbit name -/

/-- The part of `π` off stage `α` fixes every label `π` fixes. -/
lemma quot_mem_fix {α : Stage} {π : HPerm} {A : Set Label} (h : π ∈ fix A) :
    (single α (π α))⁻¹ * π ∈ fix A := by
  rw [mem_fix'] at h ⊢
  intro β n hn
  by_cases hβ : β = α
  · subst hβ
    rw [Pi.mul_apply, Pi.inv_apply, single_apply_self, Perm.mul_apply]
    simp
  · rw [Pi.mul_apply, Pi.inv_apply, single_apply_of_ne hβ]
    exact h β n hn

/-- An element that is trivial at stage `α` and fixes `x` and `p` fixes `orbH x p e` when
`hsSg e ≤ Π_α`. -/
theorem mem_sym_orbH_of_trivial {α : Stage} {e : ZFSet.{0}} (he : hsSg e ≤ stagePerm α)
    {x : ZFSet.{0}} {p : HCond} {τ : HPerm} (h1 : τ α = 1) (h2 : τ ∈ hsData.sym x)
    (h3 : τ • p = p) : τ ∈ hsData.sym (orbH x p e) := by
  let H : Subgroup HPerm :=
    hsData.sym x ⊓ MulAction.stabilizer HPerm p ⊓
      (Pi.evalMonoidHom (fun _ : Stage ↦ Perm ℕ) α).ker
  have hH : H ≤ hsData.sym (orbH x p e) := by
    refine le_sym_of_pairs H (fun _ h ↦ isPair_of_mem_orbH h) ?_
    rintro σ ⟨⟨hσx, hσp⟩, hσα⟩ a r h
    obtain ⟨ρ, hρ, rfl, rfl⟩ := pair_mem_orbH.1 h
    have hσα' : σ α = 1 := hσα
    have hcomm : σ * ρ = ρ * σ := by
      funext β
      by_cases hβ : β = α
      · subst hβ
        rw [Pi.mul_apply, Pi.mul_apply, hσα', one_mul, mul_one]
      · rw [Pi.mul_apply, Pi.mul_apply, he hρ β hβ, one_mul, mul_one]
    rw [← hsData.mul_actName, hsData_act, hact_code, ← mul_smul, hcomm, hsData.mul_actName,
      mul_smul, (hsData.mem_sym _ _).1 hσx, MulAction.mem_stabilizer_iff.1 hσp]
    exact h
  exact hH ⟨⟨h2, MulAction.mem_stabilizer_iff.2 h3⟩, h1⟩

/-- **Supports of the orbit name.** If `fix A` fixes `x`, and `A` contains the labels of `p`
and the rows `{α} × D`, then `fix A` fixes `orbH x p e` when `hsSg e = Π_{α,D}`. -/
theorem fix_le_sym_orbH {α : Stage} {D : Finset ℕ} {e : ZFSet.{0}}
    (he : hsSg e = stagePermFix α (D : Set ℕ)) {x : ZFSet.{0}} {p : HCond} {A : Set Label}
    (hx : fix A ≤ hsData.sym x) (hp : (p.lab : Set Label) ⊆ A)
    (hD : ∀ n ∈ D, ((α, n) : Label) ∈ A) : fix A ≤ hsData.sym (orbH x p e) := by
  intro π hπ
  have hq := quot_mem_fix (α := α) hπ
  have hA : single α (π α) ∈ hsData.sym (orbH x p e) := le_sym_orbH x e p (by
    rw [he]
    exact single_mem_stagePermFix fun n hn ↦ mem_fix'.1 hπ α n (hD n hn))
  have hB : (single α (π α))⁻¹ * π ∈ hsData.sym (orbH x p e) :=
    mem_sym_orbH_of_trivial (he ▸ stagePermFix_le_stagePerm α _)
      (by rw [Pi.mul_apply, Pi.inv_apply, single_apply_self, inv_mul_cancel]) (hx hq)
      (HCond.smul_eq_self_of_mem_fix_of_subset hp hq)
  have := (hsData.sym (orbH x p e)).mul_mem hA hB
  rwa [mul_inv_cancel_left] at this

/-- The labels of a stage-`α` slice are at stages `≤ α`. -/
lemma lab_embedStage_subset {α : Stage} (q : Cond (ValAt α)) :
    ((embedStage α q).lab : Set Label) ⊆ lowLabels (Order.succ α) := by
  have : NoMaxOrder Stage := Cardinal.noMaxOrder (Cardinal.aleph0_le_aleph 0)
  rintro ⟨β, n⟩ hℓ
  rw [Finset.mem_coe, HCond.mem_lab] at hℓ
  change β < Order.succ α
  rcases hℓ with ⟨k, hk⟩ | ⟨⟨γ, m, k⟩, hx⟩
  · have hβ : β = α := by
      by_contra hne
      exact hk (embedStage_apply_of_ne hne q n k)
    exact hβ ▸ Order.lt_succ α
  · obtain ⟨rfl, hv, -⟩ := embedStage_apply_eq_some.1 hx
    exact lt_trans (show β < γ from hv) (Order.lt_succ γ)

/-! ### Hull membership and Tarski–Vaught witnesses -/

section Hull

/-- `inSg(g, e) ∧ actR(g, x, t) ∧ cactR(g, p, r)`. -/
noncomputable def orbWitnessF : (Lset.sum (Lfrc hsData)).Formula String :=
  hsData.inSgAt "g" "e" ⊓ (hsData.actRAt "g" "x" "t" ⊓ hsData.cactRAt "g" "p" "r")

/-- `∀ z, z ∈ y ↔ ∃ t r, z = (t, r) ∧ ∃ g, inSg(g, e) ∧ actR(g, x, t) ∧ cactR(g, p, r)`. -/
noncomputable def orbF : (Lset.sum (Lfrc hsData)).Formula String :=
  allF "z" ((memF "z" "y").iff
    (exF "t" (exF "r" (Hull.isPairF "z" "t" "r" ⊓ exF "g" orbWitnessF))))

@[simp]
theorem realize_orbWitnessF (v : String → ZFSet.{0}) :
    orbWitnessF.Realize v ↔
      hsGOf (v "g") ∈ hsSg (v "e") ∧
        v "t" = hsData.actName (hsGOf (v "g")) (v "x") ∧
        v "r" = hact (hsGOf (v "g")) (v "p") := by
  simp [orbWitnessF]

variable (S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0})

/-- In V, `orbH x p e` is uniquely defined by `orbF` from `e`, `x`, `code p`. -/
theorem orbH_mem_hull {x e : ZFSet.{0}} (hx : x ∈ S) (he : e ∈ S) {p : HCond}
    (hp : code p ∈ S) : orbH x p e ∈ S := by
  let v : String → S := fun s ↦
    if s = "e" then ⟨e, he⟩
    else if s = "x" then ⟨x, hx⟩
    else ⟨code p, hp⟩
  have key : ∀ c : ZFSet.{0},
      orbF.Realize (Function.update (Subtype.val ∘ v) "y" c) ↔ c = orbH x p e := by
    intro c
    simp only [orbF, realize_allF, Formula.realize_iff, realize_memF, realize_exF,
      Formula.realize_inf,
      Hull.realize_isPairF (L' := Lfrc hsData) (z := "z") (a := "t") (b := "r") (by decide)
        ⟨by decide, by decide⟩ ⟨by decide, by decide⟩,
      realize_orbWitnessF, Function.update_self, ne_eq, String.reduceEq, not_false_eq_true,
      Function.update_of_ne, Function.comp_apply, v, ↓reduceIte, hact_code]
    rw [ZFSet.ext_iff]
    refine forall_congr' fun z ↦ iff_congr Iff.rfl ?_
    rw [mem_orbH]
    constructor
    · rintro ⟨τ, r, rfl, g, hg, rfl, rfl⟩
      exact ⟨hsGOf g, hg, rfl⟩
    · rintro ⟨π, hπ, rfl⟩
      exact ⟨hsData.actName π x, code (π • p), rfl, hpermGraph π,
        by simpa only [hsGOf_hpermGraph] using hπ,
        by simp only [hsGOf_hpermGraph],
        by simp only [hsGOf_hpermGraph]⟩
  obtain ⟨b, hb⟩ := Hull.exists_mem_of_realize S orbF "y" v ⟨_, (key _).2 rfl⟩
  exact (key _).1 hb ▸ b.2

/-- **Tarski–Vaught witness for hull pairs of `orbH`**: if `(τ, r) ∈ orbH x p e` with
`x, e, code p, τ, r ∈ S`, then some `g ∈ S` witnesses it. -/
theorem exists_mem_hull_of_pair_mem_orbH {x e τ r : ZFSet.{0}} (hx : x ∈ S) (he : e ∈ S)
    {p : HCond} (hp : code p ∈ S) (hτ : τ ∈ S) (hr : r ∈ S)
    (h : ZFSet.pair τ r ∈ orbH x p e) :
    ∃ g ∈ S, hsGOf g ∈ hsSg e ∧ τ = hsData.actName (hsGOf g) x ∧ r = code (hsGOf g • p) := by
  let v : String → S := fun s ↦
    if s = "e" then ⟨e, he⟩
    else if s = "x" then ⟨x, hx⟩
    else if s = "p" then ⟨code p, hp⟩
    else if s = "t" then ⟨τ, hτ⟩
    else ⟨r, hr⟩
  obtain ⟨π, hπ, hτ_eq, hr_eq⟩ := pair_mem_orbH.1 h
  have hV : ∃ a : ZFSet.{0}, orbWitnessF.Realize (Function.update (Subtype.val ∘ v) "g" a) := by
    refine ⟨hpermGraph π, ?_⟩
    simp only [realize_orbWitnessF, Function.update_self, ne_eq, String.reduceEq,
      not_false_eq_true, Function.update_of_ne, Function.comp_apply, v, ↓reduceIte,
      hsGOf_hpermGraph, hact_code]
    exact ⟨hπ, hτ_eq, hr_eq⟩
  obtain ⟨g, hg⟩ := Hull.exists_mem_of_realize S orbWitnessF "g" v hV
  simp only [realize_orbWitnessF, Function.update_self, ne_eq, String.reduceEq,
    not_false_eq_true, Function.update_of_ne, Function.comp_apply, v, ↓reduceIte,
    hact_code] at hg
  exact ⟨g.1, g.2, hg⟩

end Hull

/-! ### The orbit name at stage `α` -/

section Stage

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

theorem orbH_stage_mem_hull (hS : HSHull S) {α : Stage} (hα : StIn S α) {x : ZFSet.{0}}
    (hx : x ∈ S) (D : Finset ℕ) (q : Cond (ValAt α)) :
    orbH x (embedStage α q) (offSet α D) ∈ S :=
  orbH_mem_hull S hx (offSet_mem_hull hS hα D) (code_embedStage_mem hS.omega_mem hα q)

/-- **The stage-`α` orbit name is a hull HS name supported at stages `≤ α`.** -/
theorem hSat_orbH (hS : HSHull S) {α : Stage} (hα : StIn S α) {x : ZFSet.{0}}
    (hx : HSat S α x) (D : Finset ℕ) (q : Cond (ValAt α)) :
    HSat S α (orbH x (embedStage α q) (offSet α D)) := by
  classical
  have : NoMaxOrder Stage := Cardinal.noMaxOrder (Cardinal.aleph0_le_aleph 0)
  have hlow : LowFix (Order.succ α) (orbH x (embedStage α q) (offSet α D)) :=
    fix_le_sym_orbH (hsSg_offSet α D) hx.2.2.2 (lab_embedStage_subset q)
      fun n _ ↦ Order.lt_succ α
  refine ⟨orbH_stage_mem_hull hS hα hx.1 D q, isName_orbH hx.2.1, ?_, hlow⟩
  rw [hsData.hs_iff]
  refine ⟨?_, fun τ r h ↦ ?_⟩
  · obtain ⟨ex, -, hex⟩ := exists_finset_fix_le_sym ⟨x, hx.1⟩ hx.2.2.1
    refine mem_hsData_F.2 ⟨ex ∪ (embedStage α q).lab ∪ D.image fun n ↦ ((α, n) : Label), ?_⟩
    refine fix_le_sym_orbH (hsSg_offSet α D) ((fix_anti ?_).trans hex) ?_ ?_
    · intro ℓ hℓ
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hℓ ⊢
      exact Or.inl (Or.inl hℓ)
    · intro ℓ hℓ
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hℓ ⊢
      exact Or.inl (Or.inr hℓ)
    · intro n hn
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe]
      exact Or.inr (Finset.mem_image.2 ⟨n, hn, rfl⟩)
  · obtain ⟨π, -, rfl, -⟩ := pair_mem_orbH.1 h
    exact hsData.hs_actName π hx.2.2.1

/-- The stage-`α` orbit name is fixed by `single α π` for `π ∈ fix D`. -/
theorem actName_single_orbH {α : Stage} {x : ZFSet.{0}} (D : Finset ℕ) (q : Cond (ValAt α))
    {π : Perm ℕ} (hπ : π ∈ OnbCohen.fix D) :
    hsData.actName (single α π) (orbH x (embedStage α q) (offSet α D)) =
      orbH x (embedStage α q) (offSet α D) :=
  (hsData.mem_sym _ _).1 (le_sym_orbH _ _ _ (by
    rw [hsSg_offSet]
    exact single_mem_stagePermFix_of_mem_fix hπ))

/-- **Value of the collapsed stage-`α` orbit name**: the values of `(single α π) • x` for
`π ∈ fix D ∩ GrH S α` with `π • q` matched by the stage-`α` rows of the generic. -/
theorem mem_val_coll_orbH (hS : HSHull S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    {x : ZFSet.{0}} (hx : x ∈ S) (hxN : hsData.IsName x) (D : Finset ℕ) (q : Cond (ValAt α))
    (z : ZFSet.{0}) :
    z ∈ val (GzOf S G)
        (coll S ⟨orbH x (embedStage α q) (offSet α D), orbH_stage_mem_hull hS hα hx D q⟩).1 ↔
      ∃ π ∈ OnbCohen.fix D, ∃ hπ : π ∈ GrH S α, OnbCohen.InG (aAt hG hα) (π • q) ∧
        z = val (GzOf S G)
          (coll S ⟨hsData.actName (single α π) x, actName_single_mem_hull hπ hx⟩).1 := by
  have hω := hS.omega_mem
  rw [mem_val_coll S (isName_orbH hxN)]
  constructor
  · rintro ⟨τ, r, hτr, hrG, rfl⟩
    obtain ⟨g, hgS, hgD, hτ_eq, hr_eq⟩ := exists_mem_hull_of_pair_mem_orbH S hx
      (offSet_mem_hull hS hα D) (code_embedStage_mem hω hα q) τ.2 r.2 hτr
    rw [hsSg_offSet] at hgD
    have hρ : hsGOf g = single α (hsGOf g α) := mem_stagePerm_iff_eq_single.1 hgD.1
    set π : Perm ℕ := hsGOf g α with hπdef
    have hπG : π ∈ GrH S α := mem_GrH_of_gOf hgS hρ
    rw [hρ, single_smul_embedStage] at hr_eq
    rw [hρ] at hτ_eq
    have hmem := code_embedStage_mem hω hα (π • q)
    have hrG' : embedStage α (π • q) ∈ condG S G := by
      refine ⟨hmem, ?_⟩
      have : (⟨code (embedStage α (π • q)), hmem⟩ : S) = r := Subtype.ext hr_eq.symm
      rwa [this]
    refine ⟨π, fun n hn ↦ hgD.2 n hn, hπG,
      (inG_embedStage_iff hG hα).1 ((mem_condG_iff_inG hω hG hmem).1 hrG'), ?_⟩
    exact congrArg (fun a : S ↦ val (GzOf S G) (coll S a).1) (Subtype.ext hτ_eq)
  · rintro ⟨π, hπD, hπG, hπq, rfl⟩
    have hmem := code_embedStage_mem hω hα (π • q)
    obtain ⟨_, hcG⟩ := (mem_condG_iff_inG hω hG hmem).2 ((inG_embedStage_iff hG hα).2 hπq)
    refine ⟨⟨hsData.actName (single α π) x, actName_single_mem_hull hπG hx⟩,
      ⟨code (embedStage α (π • q)), hmem⟩,
      pair_mem_orbH.2 ⟨single α π, ?_, rfl, by rw [single_smul_embedStage]⟩, hcG, rfl⟩
    rw [hsSg_offSet]
    exact single_mem_stagePermFix_of_mem_fix hπD

end Stage

end OnbCohen.HS
