import OnbCohen.HS.EvFamVal
import OnbCohen.HS.OrderFam

/-!
# L13: the increasing enumeration `t_c` of a finite set of generics (Push H3d1, part 2)

Design `hs-design.md` §4 L13. For a stage `α` in `S` and a finite `a ⊆ ℕ`, the set
`c = {g_{α,n} : n ∈ a}` has a unique `LtC`-increasing enumeration; its tuple `t_c` is recognised
inside `N` by a pure set predicate (so no search over tuples is needed, Neon).

## Main definitions and results
* `cSetV S G α a = {g_{α,n} : n ∈ a}`, `mem_cSetV`, `cSetV_injective`.
* `incIdx hS hG hα a : Cohen.InjIdx a.card`: the `LtC`-increasing enumeration of `a`
  (`range_incIdx`, `incIdx_lt`).
* `IsIncTup lt c t`: "`t` is an `∈`- and `lt`-increasing bijection from some `k ∈ ω` onto `c`".
* **`isIncTup_iff`**: `IsIncTup (ltRel S G) (cSetV S G α a) t ↔ t = tupV S G α (incIdx … a)`.
-/

open ZFSet

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Forcing.Named

/-! ### Increasing enumerations of a finite set of naturals (pure combinatorics) -/

/-- A finite set of naturals has an `R`-increasing enumeration, for a strict total order `R`. -/
theorem exists_incr_enum (R : ℕ → ℕ → Prop) (hirr : ∀ n, ¬ R n n)
    (htr : ∀ {l m n}, R l m → R m n → R l n) (htot : ∀ {m n}, m ≠ n → R m n ∨ R n m)
    (a : Finset ℕ) :
    ∃ ι : Fin a.card → ℕ, Set.range ι = ↑a ∧ ∀ i j, i < j → R (ι i) (ι j) := by
  classical
  let f : a → ℕ := fun n ↦ (a.filter fun m ↦ R m n.1).card
  have hlt : ∀ n m : a, R n.1 m.1 → f n < f m := fun n m h ↦
    Finset.card_lt_card ⟨fun x hx ↦ by
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, htr hx.2 h⟩,
      fun hsub ↦ hirr n.1 (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨n.2, h⟩))).2⟩
  have hbound : ∀ n : a, f n < a.card := fun n ↦
    Finset.card_lt_card ⟨Finset.filter_subset _ _,
      fun hsub ↦ hirr n.1 (Finset.mem_filter.1 (hsub n.2)).2⟩
  let F : a → Fin a.card := fun n ↦ ⟨f n, hbound n⟩
  have hFinj : Function.Injective F := by
    intro n m hnm
    by_contra hne
    have hfe : f n = f m := congrArg Fin.val hnm
    rcases htot (fun e ↦ hne (Subtype.ext e)) with h | h
    · exact absurd hfe (hlt n m h).ne
    · exact absurd hfe (hlt m n h).ne'
  have hFbij : Function.Bijective F :=
    (Fintype.bijective_iff_injective_and_card F).2 ⟨hFinj, by simp⟩
  let e : a ≃ Fin a.card := Equiv.ofBijective F hFbij
  refine ⟨fun i ↦ (e.symm i).1, ?_, fun i j hij ↦ ?_⟩
  · ext n
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.mem_coe.2 (e.symm i).2
    · intro hn
      exact ⟨e ⟨n, Finset.mem_coe.1 hn⟩, by simp⟩
  · have hne : (e.symm i).1 ≠ (e.symm j).1 := fun h ↦
      hij.ne (e.symm.injective (Subtype.ext h))
    rcases htot hne with h | h
    · exact h
    · have h2 : (F (e.symm j)).1 < (F (e.symm i)).1 := hlt _ _ h
      have hi : F (e.symm i) = i := e.apply_symm_apply i
      have hj : F (e.symm j) = j := e.apply_symm_apply j
      rw [hi, hj] at h2
      exact absurd (Fin.lt_def.2 h2) (not_lt_of_gt hij)

/-- Two `R`-increasing enumerations with the same range are equal. -/
theorem incr_enum_unique (R : ℕ → ℕ → Prop) (hirr : ∀ n, ¬ R n n)
    (htr : ∀ {l m n}, R l m → R m n → R l n) {m : ℕ} {f g : Fin m → ℕ}
    (hf : ∀ i j, i < j → R (f i) (f j)) (hg : ∀ i j, i < j → R (g i) (g j))
    (hr : Set.range f = Set.range g) : f = g := by
  have key : ∀ n : ℕ, ∀ i : Fin m, i.1 = n → f i = g i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro i hi
      obtain ⟨p, hp⟩ : f i ∈ Set.range g := hr ▸ Set.mem_range_self i
      obtain ⟨q, hq⟩ : g i ∈ Set.range f := hr.symm ▸ Set.mem_range_self i
      have hpi : ¬ p < i := fun h ↦ by
        have e : f p = g p := ih p.1 (by have := Fin.lt_def.1 h; omega) p rfl
        have h2 := hf p i h
        rw [e, hp] at h2
        exact hirr _ h2
      have hqi : ¬ q < i := fun h ↦ by
        have e : f q = g q := ih q.1 (by have := Fin.lt_def.1 h; omega) q rfl
        have h2 := hg q i h
        rw [← e, hq] at h2
        exact hirr _ h2
      rcases lt_trichotomy p i with h | h | h
      · exact absurd h hpi
      · rw [← hp, h]
      · rcases lt_trichotomy q i with h' | h' | h'
        · exact absurd h' hqi
        · rw [← hq, h']
        · have h1 := hg i p h
          rw [hp] at h1
          have h2 := hf i q h'
          rw [hq] at h2
          exact absurd (htr h1 h2) (hirr _)
  funext i
  exact key i.1 i rfl

/-! ### The set `c = {g_{α,n} : n ∈ a}` and its increasing enumeration -/

section Defs

variable (S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}) [Countable S]
  (G : Set (Hull.Model S))

/-- `{g_{α,n} : n ∈ a}`. -/
noncomputable def cSetV (α : Stage) (a : Finset ℕ) : ZFSet.{0} :=
  ZFSet.range fun n : a ↦ gVal S G (α, n.1)

end Defs

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

theorem mem_cSetV {α : Stage} {a : Finset ℕ} {z : ZFSet.{0}} :
    z ∈ cSetV S G α a ↔ ∃ n ∈ a, z = gVal S G (α, n) := by
  rw [cSetV, ZFSet.mem_range]
  exact ⟨fun ⟨n, h⟩ ↦ ⟨n.1, n.2, h.symm⟩, fun ⟨n, hn, h⟩ ↦ ⟨⟨n, hn⟩, h.symm⟩⟩

/-- `c` determines `a` (L2, `gVal_injective`). -/
theorem cSetV_injective (hS : HSHull S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    {a b : Finset ℕ} (h : cSetV S G α a = cSetV S G α b) : a = b := by
  have key : ∀ a b : Finset ℕ, cSetV S G α a = cSetV S G α b → a ⊆ b := by
    intro a b h n hn
    have hmem : gVal S G (α, n) ∈ cSetV S G α b := h ▸ mem_cSetV.2 ⟨n, hn, rfl⟩
    obtain ⟨m, hm, e⟩ := mem_cSetV.1 hmem
    have hnm : n = m :=
      (Prod.mk.inj (gVal_injective hS hG (ℓ := (α, n)) (ℓ' := (α, m)) hα hα e)).2
    rw [hnm]
    exact hm
  exact Finset.Subset.antisymm (key a b h) (key b a h.symm)

/-- The `LtC`-increasing enumeration of `a` exists (`LtC` is a strict total order on `C_α`). -/
theorem exists_incIdx (hS : HSHull S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    (a : Finset ℕ) :
    ∃ ι : Cohen.InjIdx a.card, Set.range ι.1 = ↑a ∧ ∀ i j : Fin a.card, i < j →
      LtC (gVal S G (α, ι.1 i)) (gVal S G (α, ι.1 j)) := by
  obtain ⟨ι, hr, hinc⟩ := exists_incr_enum
    (fun n m ↦ LtC (gVal S G (α, n)) (gVal S G (α, m))) (fun _ ↦ LtC.irrefl)
    (fun h1 h2 ↦ h1.trans h2)
    (fun {m n} hmn ↦ ltC_total_CVal hS hG hα ((mem_CVal hS hG).2 ⟨m, rfl⟩)
      ((mem_CVal hS hG).2 ⟨n, rfl⟩) fun e ↦ hmn
        (Prod.mk.inj (gVal_injective hS hG (ℓ := (α, m)) (ℓ' := (α, n)) hα hα e)).2) a
  refine ⟨⟨ι, fun i j hij ↦ ?_⟩, hr, hinc⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have h2 := hinc i j h
    rw [hij] at h2
    exact LtC.irrefl h2
  · have h2 := hinc j i h
    rw [hij] at h2
    exact LtC.irrefl h2

/-- **The `LtC`-increasing enumeration of `a`** (of the generics `g_{α,n}`, `n ∈ a`). -/
noncomputable def incIdx (hS : HSHull S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    (a : Finset ℕ) : Cohen.InjIdx a.card :=
  (exists_incIdx hS hG hα a).choose

theorem range_incIdx (hS : HSHull S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    (a : Finset ℕ) : Set.range (incIdx hS hG hα a).1 = ↑a :=
  (exists_incIdx hS hG hα a).choose_spec.1

theorem incIdx_lt (hS : HSHull S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    (a : Finset ℕ) : ∀ i j : Fin a.card, i < j →
      LtC (gVal S G (α, (incIdx hS hG hα a).1 i)) (gVal S G (α, (incIdx hS hG hα a).1 j)) :=
  (exists_incIdx hS hG hα a).choose_spec.2

theorem incIdx_mem (hS : HSHull S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    (a : Finset ℕ) (i : Fin a.card) : (incIdx hS hG hα a).1 i ∈ a := by
  have h : (incIdx hS hG hα a).1 i ∈ Set.range (incIdx hS hG hα a).1 := Set.mem_range_self i
  rw [range_incIdx] at h
  exact Finset.mem_coe.1 h

/-! ### The internal recognition of `t_c` -/

/-- **"`t` is the increasing enumeration of `c`"**, as a pure set predicate: `t` is a bijection
from some `k ∈ ω` onto `c` which carries `∈` to `lt`. -/
def IsIncTup (lt c t : ZFSet.{0}) : Prop :=
  ∃ k ∈ ZFSet.omega,
    (∀ z ∈ t, ∃ i ∈ k, ∃ g ∈ c, z = ZFSet.pair i g) ∧
    (∀ i ∈ k, ∃ g, ZFSet.pair i g ∈ t) ∧
    (∀ g ∈ c, ∃ i ∈ k, ZFSet.pair i g ∈ t) ∧
    (∀ i g g', ZFSet.pair i g ∈ t → ZFSet.pair i g' ∈ t → g = g') ∧
    (∀ i j g h, ZFSet.pair i g ∈ t → ZFSet.pair j h ∈ t → i ∈ j → ZFSet.pair g h ∈ lt)

/-- The tuple of the increasing enumeration satisfies `IsIncTup`. -/
theorem isIncTup_tupV (hS : HSHull S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    (a : Finset ℕ) :
    IsIncTup (ltRel S G) (cSetV S G α a) (tupV S G α (incIdx hS hG hα a).1) := by
  refine ⟨natZ a.card, Hilbert.natZ_mem_omega _, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, rfl⟩ := mem_tupV.1 hz
    exact ⟨natZ i, Hilbert.natZ_mem_natZ_iff.2 i.isLt, _,
      mem_cSetV.2 ⟨_, incIdx_mem hS hG hα a i, rfl⟩, rfl⟩
  · intro i hi
    obtain ⟨i', hi', rfl⟩ := Cohen.mem_natZ_iff.1 hi
    exact ⟨_, pair_mem_tupV.2 ⟨⟨i', hi'⟩, rfl, rfl⟩⟩
  · intro g hg
    obtain ⟨n, hn, rfl⟩ := mem_cSetV.1 hg
    obtain ⟨i, rfl⟩ : n ∈ Set.range (incIdx hS hG hα a).1 := by
      rw [range_incIdx]
      exact Finset.mem_coe.2 hn
    exact ⟨natZ i, Hilbert.natZ_mem_natZ_iff.2 i.isLt, pair_mem_tupV.2 ⟨i, rfl, rfl⟩⟩
  · intro i g g' hg hg'
    obtain ⟨p, hp, rfl⟩ := pair_mem_tupV.1 hg
    obtain ⟨q, hq, rfl⟩ := pair_mem_tupV.1 hg'
    have hpq : p = q := Fin.ext (Cohen.natZ_injective (hp.symm.trans hq))
    rw [hpq]
  · intro i j g h hg hh hij
    obtain ⟨p, rfl, rfl⟩ := pair_mem_tupV.1 hg
    obtain ⟨q, rfl, rfl⟩ := pair_mem_tupV.1 hh
    exact mem_ltRel.2 ⟨α, hα, (mem_CVal hS hG).2 ⟨_, rfl⟩, (mem_CVal hS hG).2 ⟨_, rfl⟩,
      incIdx_lt hS hG hα a p q (Fin.lt_def.2 (Hilbert.natZ_mem_natZ_iff.1 hij))⟩

/-- **`IsIncTup` recognises exactly `t_c`**: the only `∈`- and `LtC`-increasing bijection from a
natural number onto `c = {g_{α,n} : n ∈ a}` is the tuple of the increasing enumeration. -/
theorem isIncTup_iff (hS : HSHull S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    (a : Finset ℕ) {t : ZFSet.{0}} :
    IsIncTup (ltRel S G) (cSetV S G α a) t ↔ t = tupV S G α (incIdx hS hG hα a).1 := by
  constructor
  · rintro ⟨k, hk, h1, h2, h3, h4, h5⟩
    obtain ⟨m, rfl⟩ := mem_omega_iff.1 hk
    have hex : ∀ i : Fin m, ∃ n ∈ a, ZFSet.pair (natZ i) (gVal S G (α, n)) ∈ t := by
      intro i
      obtain ⟨g, hg⟩ := h2 _ (Hilbert.natZ_mem_natZ_iff.2 i.isLt)
      obtain ⟨i', -, g', hg', e⟩ := h1 _ hg
      have hgg : g = g' := (ZFSet.pair_inj.1 e).2
      rw [← hgg] at hg'
      obtain ⟨n, hn, rfl⟩ := mem_cSetV.1 hg'
      exact ⟨n, hn, hg⟩
    choose j hja hjt using hex
    have hjinc : ∀ i i' : Fin m, i < i' →
        LtC (gVal S G (α, j i)) (gVal S G (α, j i')) := by
      intro i i' hii
      obtain ⟨β, -, -, -, hlt⟩ := mem_ltRel.1
        (h5 _ _ _ _ (hjt i) (hjt i') (Hilbert.natZ_mem_natZ_iff.2 hii))
      exact hlt
    have hjr : Set.range j = ↑a := by
      ext n
      constructor
      · rintro ⟨i, rfl⟩
        exact Finset.mem_coe.2 (hja i)
      · intro hn
        obtain ⟨i, hi, hit⟩ := h3 _ (mem_cSetV.2 ⟨n, Finset.mem_coe.1 hn, rfl⟩)
        obtain ⟨i', hi', rfl⟩ := Cohen.mem_natZ_iff.1 hi
        have e := h4 _ _ _ hit (hjt ⟨i', hi'⟩)
        exact ⟨⟨i', hi'⟩, ((Prod.mk.inj (gVal_injective hS hG (ℓ := (α, n))
          (ℓ' := (α, j ⟨i', hi'⟩)) hα hα e)).2).symm⟩
    have hjinj : Function.Injective j := by
      intro i i' hii
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have h2 := hjinc i i' h
        rw [hii] at h2
        exact LtC.irrefl h2
      · have h2 := hjinc i' i h
        rw [hii] at h2
        exact LtC.irrefl h2
    have hm : a.card = m := by
      have ha : a = Finset.univ.image j := by
        apply Finset.coe_injective
        rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hjr]
      rw [ha, Finset.card_image_of_injective _ hjinj, Finset.card_univ, Fintype.card_fin]
    subst hm
    have hjι : j = (incIdx hS hG hα a).1 :=
      incr_enum_unique (fun n m ↦ LtC (gVal S G (α, n)) (gVal S G (α, m)))
        (fun _ ↦ LtC.irrefl) (fun h1 h2 ↦ h1.trans h2) hjinc (incIdx_lt hS hG hα a)
        (hjr.trans (range_incIdx hS hG hα a).symm)
    ext z
    rw [mem_tupV, ← hjι]
    constructor
    · intro hz
      obtain ⟨i, hi, g, -, rfl⟩ := h1 z hz
      obtain ⟨i', hi', rfl⟩ := Cohen.mem_natZ_iff.1 hi
      exact ⟨⟨i', hi'⟩, by rw [h4 _ _ _ hz (hjt ⟨i', hi'⟩)]⟩
    · rintro ⟨i, rfl⟩
      exact hjt i
  · rintro rfl
    exact isIncTup_tupV hS hG hα a

end OnbCohen.HS
