import OnbCohen.HS.LevelFam

/-!
# L13: the strata `S_{≤β}` and `S_{<α}` (Push H3d2, item C, part 1)

Setting as in `HS/LevelFam.lean`: `H = hval S G Hd`.

## Main definitions
* `leSet S G Hd β`: the elements of `H` with a support at stage `β` (equivalently, a finite
  support at stages `≤ β`); `ltSet S G Hd α`: those with a finite support at stages `< α`.
* `leFam`, `ltFam`: the families `β ↦ S_{≤β}`, `α ↦ S_{<α}` over the stages of `S`.
* `LeMem`, `IsStg`, `LtMem`, `LeFamP`, `LtFamP`: the set predicates in the parameter `F = levFam`.

## Main results
* `mem_leSet_iff`, `mem_ltSet_iff`, `ltSet_succ`, `ltSet_subset_leSet`, `leSet_eq_iUnion`.
* `mem_leFam`, `mem_ltFam`.
* `leMem_iff`, `isStg_iff`, `ltMem_iff`, `leFamP_iff`, `ltFamP_iff`: the predicates describe
  the sets.
-/

open ZFSet

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Forcing.Named

/-! ### Set predicates -/

/-- `y` is in some level at stage `β`. -/
def LeMem (F β y : ZFSet.{0}) : Prop :=
  ∃ c s, ZFSet.pair (ZFSet.pair β c) s ∈ F ∧ y ∈ s

/-- `β` is the first coordinate of an index of `F`. -/
def IsStg (F β : ZFSet.{0}) : Prop :=
  ∃ c s, ZFSet.pair (ZFSet.pair β c) s ∈ F

/-- `y` is in the level `(0, ∅)` or in some level at a stage `β ∈ α`. -/
def LtMem (F α y : ZFSet.{0}) : Prop :=
  (∃ o c s, o = ∅ ∧ c = ∅ ∧ ZFSet.pair (ZFSet.pair o c) s ∈ F ∧ y ∈ s) ∨
    ∃ β ∈ α, LeMem F β y

/-- `z = (β, S_{≤β})`. -/
def LeFamP (F z : ZFSet.{0}) : Prop :=
  ∃ β s, z = ZFSet.pair β s ∧ IsStg F β ∧ ∀ y, y ∈ s ↔ LeMem F β y

/-- `z = (α, S_{<α})`. -/
def LtFamP (F z : ZFSet.{0}) : Prop :=
  ∃ α s, z = ZFSet.pair α s ∧ IsStg F α ∧ ∀ y, y ∈ s ↔ LtMem F α y

/-! ### The sets -/

section Defs

variable (S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}) [Countable S]
  (G : Set (Hull.Model S)) (Hd : S)

/-- `S_{≤β}`: elements of `H` with a support at stages `≤ β`. -/
noncomputable def leSet (β : Stage) : ZFSet.{0} :=
  (hval S G Hd.1).sep fun y ↦ ∃ a : Finset ℕ, HasSupp S G (({β} : Set Stage) ×ˢ (a : Set ℕ)) y

/-- `S_{<α}`: elements of `H` with a support at stages `< α`. -/
noncomputable def ltSet (α : Stage) : ZFSet.{0} :=
  (hval S G Hd.1).sep fun y ↦
    ∃ E : Finset Label, (∀ ℓ ∈ E, ℓ.1 < α) ∧ HasSupp S G (E : Set Label) y

/-- The family `β ↦ S_{≤β}`. -/
noncomputable def leFam : ZFSet.{0} :=
  ZFSet.range fun x : {β : Stage // StIn S β} ↦ ZFSet.pair (ordZ x.1) (leSet S G Hd x.1)

/-- The family `α ↦ S_{<α}`. -/
noncomputable def ltFam : ZFSet.{0} :=
  ZFSet.range fun x : {α : Stage // StIn S α} ↦ ZFSet.pair (ordZ x.1) (ltSet S G Hd x.1)

end Defs

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)} {Hd : S}

theorem mem_leFam {z : ZFSet.{0}} :
    z ∈ leFam S G Hd ↔ ∃ β, StIn S β ∧ z = ZFSet.pair (ordZ β) (leSet S G Hd β) := by
  rw [leFam, ZFSet.mem_range]
  exact ⟨fun ⟨x, h⟩ ↦ ⟨x.1, x.2, h.symm⟩, fun ⟨β, hβ, h⟩ ↦ ⟨⟨β, hβ⟩, h.symm⟩⟩

theorem mem_ltFam {z : ZFSet.{0}} :
    z ∈ ltFam S G Hd ↔ ∃ α, StIn S α ∧ z = ZFSet.pair (ordZ α) (ltSet S G Hd α) := by
  rw [ltFam, ZFSet.mem_range]
  exact ⟨fun ⟨x, h⟩ ↦ ⟨x.1, x.2, h.symm⟩, fun ⟨α, hα, h⟩ ↦ ⟨⟨α, hα⟩, h.symm⟩⟩

theorem leSet_subset {β : Stage} {y : ZFSet.{0}} (h : y ∈ leSet S G Hd β) :
    y ∈ hval S G Hd.1 := (ZFSet.mem_sep.1 h).1

theorem ltSet_subset {α : Stage} {y : ZFSet.{0}} (h : y ∈ ltSet S G Hd α) :
    y ∈ hval S G Hd.1 := (ZFSet.mem_sep.1 h).1

/-- `S_{≤β}` is the union of the levels at stage `β`. -/
theorem leSet_eq_iUnion {β : Stage} {y : ZFSet.{0}} :
    y ∈ leSet S G Hd β ↔ ∃ a : Finset ℕ, y ∈ levSet S G Hd β a := by
  rw [leSet, ZFSet.mem_sep]
  exact ⟨fun ⟨hy, a, ha⟩ ↦ ⟨a, mem_levSet.2 ⟨hy, ha⟩⟩,
    fun ⟨a, ha⟩ ↦ ⟨levSet_subset ha, a, (mem_levSet.1 ha).2⟩⟩

/-- **`S_{≤β}` = the elements of `H` with a finite support at stages `≤ β`** (supports pad
upward, `HasSupp.exists_single_of_le`). -/
theorem mem_leSet_iff (hS : HSHull S) (hG : IsGenericM S G) {β : Stage} (hβ : StIn S β)
    {y : ZFSet.{0}} : y ∈ leSet S G Hd β ↔
      y ∈ hval S G Hd.1 ∧
        ∃ E : Finset Label, (∀ ℓ ∈ E, ℓ.1 ≤ β) ∧ HasSupp S G (E : Set Label) y := by
  classical
  rw [leSet, ZFSet.mem_sep]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨a, ha⟩
    refine ⟨({β} : Finset Stage) ×ˢ a, fun ℓ hℓ ↦ ?_, ha.mono fun ℓ hℓ ↦ ?_⟩
    · exact le_of_eq (Finset.mem_singleton.1 (Finset.mem_product.1 hℓ).1)
    · exact Finset.mem_coe.2 (Finset.mem_product.2
        ⟨Finset.mem_singleton.2 hℓ.1, Finset.mem_coe.1 hℓ.2⟩)
  · rintro ⟨E, hE, h⟩
    obtain ⟨a, -, ha⟩ := h.exists_single_of_le hS hG E.finite_toSet hβ fun ℓ hℓ ↦ hE ℓ hℓ
    exact ⟨a, ha⟩

/-- **`S_{<α}` is the level `(0, ∅)` together with the `S_{≤β}`, `β < α`.** -/
theorem mem_ltSet_iff (hS : HSHull S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    {y : ZFSet.{0}} : y ∈ ltSet S G Hd α ↔
      y ∈ levSet S G Hd ⊥ ∅ ∨ ∃ β < α, y ∈ leSet S G Hd β := by
  classical
  constructor
  · intro hy
    obtain ⟨hyH, E, hE, h⟩ := ZFSet.mem_sep.1 hy
    rcases E.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl (mem_levSet.2 ⟨hyH, h.mono fun ℓ hℓ ↦ absurd hℓ (by simp)⟩)
    · obtain ⟨ℓ₀, hℓ₀, hmax⟩ := E.exists_max_image (fun ℓ ↦ ℓ.1) hne
      have hlt := hE ℓ₀ hℓ₀
      exact Or.inr ⟨ℓ₀.1, hlt, (mem_leSet_iff hS hG (hα.of_lt hS.omega_mem hlt)).2
        ⟨hyH, E, hmax, h⟩⟩
  · rintro (hy | ⟨β, hβ, hy⟩)
    · obtain ⟨hyH, h⟩ := mem_levSet.1 hy
      exact ZFSet.mem_sep.2 ⟨hyH, ∅, fun ℓ hℓ ↦ absurd hℓ (Finset.notMem_empty ℓ),
        h.mono fun ℓ hℓ ↦ absurd hℓ.2 (by simp)⟩
    · obtain ⟨hyH, a, ha⟩ := ZFSet.mem_sep.1 hy
      refine ZFSet.mem_sep.2 ⟨hyH, ({β} : Finset Stage) ×ˢ a, fun ℓ hℓ ↦ ?_,
        ha.mono fun ℓ hℓ ↦ ?_⟩
      · rw [Finset.mem_singleton.1 (Finset.mem_product.1 hℓ).1]
        exact hβ
      · exact Finset.mem_coe.2 (Finset.mem_product.2
          ⟨Finset.mem_singleton.2 hℓ.1, Finset.mem_coe.1 hℓ.2⟩)

theorem ltSet_succ (hS : HSHull S) (hG : IsGenericM S G) {β : Stage} (hβ : StIn S β) :
    ltSet S G Hd (Order.succ β) = leSet S G Hd β := by
  have : NoMaxOrder Stage := Cardinal.noMaxOrder (Cardinal.aleph0_le_aleph 1)
  ext y
  rw [mem_leSet_iff hS hG hβ, ltSet, ZFSet.mem_sep]
  simp only [Order.lt_succ_iff]

theorem ltSet_subset_leSet (hS : HSHull S) (hG : IsGenericM S G) {α : Stage}
    (hα : StIn S α) : ltSet S G Hd α ⊆ leSet S G Hd α := by
  intro y hy
  obtain ⟨hyH, E, hE, h⟩ := ZFSet.mem_sep.1 hy
  exact (mem_leSet_iff hS hG hα).2 ⟨hyH, E, fun ℓ hℓ ↦ (hE ℓ hℓ).le, h⟩

/-! ### The predicates describe the sets -/

theorem leMem_iff {β : Stage} (hβ : StIn S β)
    {y : ZFSet.{0}} : LeMem (levFam S G Hd) (ordZ β) y ↔ y ∈ leSet S G Hd β := by
  rw [leSet_eq_iUnion]
  constructor
  · rintro ⟨c, s, hF, hy⟩
    obtain ⟨α, hα, a, e⟩ := mem_levFam.1 hF
    obtain ⟨e1, rfl⟩ := ZFSet.pair_inj.1 e
    obtain rfl := ordZ_injective (ZFSet.pair_inj.1 e1).1
    exact ⟨a, hy⟩
  · rintro ⟨a, hy⟩
    exact ⟨_, _, mem_levFam.2 ⟨β, hβ, a, rfl⟩, hy⟩

theorem isStg_iff {b : ZFSet.{0}} :
    IsStg (levFam S G Hd) b ↔ ∃ β, StIn S β ∧ b = ordZ β := by
  constructor
  · rintro ⟨c, s, hF⟩
    obtain ⟨α, hα, a, e⟩ := mem_levFam.1 hF
    exact ⟨α, hα, (ZFSet.pair_inj.1 (ZFSet.pair_inj.1 e).1).1⟩
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨_, _, mem_levFam.2 ⟨β, hβ, ∅, rfl⟩⟩

theorem cSetV_empty {α : Stage} : cSetV S G α ∅ = ∅ := by
  rw [ZFSet.eq_empty]
  intro z hz
  obtain ⟨n, hn, -⟩ := mem_cSetV.1 hz
  exact absurd hn (Finset.notMem_empty n)

theorem ltMem_iff (hS : HSHull S) (hG : IsGenericM S G) {α : Stage} (hα : StIn S α)
    {y : ZFSet.{0}} : LtMem (levFam S G Hd) (ordZ α) y ↔ y ∈ ltSet S G Hd α := by
  rw [mem_ltSet_iff hS hG hα]
  refine or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rintro ⟨o, c, s, rfl, rfl, hF, hy⟩
    obtain ⟨γ, hγ, a, e⟩ := mem_levFam.1 hF
    obtain ⟨e1, rfl⟩ := ZFSet.pair_inj.1 e
    obtain ⟨e2, e3⟩ := ZFSet.pair_inj.1 e1
    obtain rfl : (⊥ : Stage) = γ := ordZ_injective (ordZ_bot.trans e2)
    obtain rfl : (∅ : Finset ℕ) = a := cSetV_injective hS hG hγ (cSetV_empty.trans e3)
    exact hy
  · intro hy
    exact ⟨∅, ∅, _, rfl, rfl, mem_levFam.2 ⟨⊥, stIn_bot S, ∅, by rw [ordZ_bot, cSetV_empty]⟩,
      hy⟩
  · rintro ⟨b, hb, hy⟩
    obtain ⟨γ, hγ, rfl⟩ := mem_ordZ.1 hb
    exact ⟨γ, hγ, (leMem_iff (hα.of_lt hS.omega_mem hγ)).1 hy⟩
  · rintro ⟨γ, hγ, hy⟩
    exact ⟨ordZ γ, ordZ_mem_ordZ hγ,
      (leMem_iff (hα.of_lt hS.omega_mem hγ)).2 hy⟩

theorem leFamP_iff {z : ZFSet.{0}} :
    LeFamP (levFam S G Hd) z ↔ z ∈ leFam S G Hd := by
  rw [mem_leFam]
  constructor
  · rintro ⟨b, s, rfl, hb, H⟩
    obtain ⟨β, hβ, rfl⟩ := isStg_iff.1 hb
    have hs : s = leSet S G Hd β := by
      ext y
      rw [H, leMem_iff hβ]
    exact ⟨β, hβ, by rw [hs]⟩
  · rintro ⟨β, hβ, rfl⟩
    exact ⟨_, _, rfl, isStg_iff.2 ⟨β, hβ, rfl⟩, fun y ↦ (leMem_iff hβ).symm⟩

theorem ltFamP_iff (hS : HSHull S) (hG : IsGenericM S G) {z : ZFSet.{0}} :
    LtFamP (levFam S G Hd) z ↔ z ∈ ltFam S G Hd := by
  rw [mem_ltFam]
  constructor
  · rintro ⟨b, s, rfl, hb, H⟩
    obtain ⟨α, hα, rfl⟩ := isStg_iff.1 hb
    have hs : s = ltSet S G Hd α := by
      ext y
      rw [H, ltMem_iff hS hG hα]
    exact ⟨α, hα, by rw [hs]⟩
  · rintro ⟨α, hα, rfl⟩
    exact ⟨_, _, rfl, isStg_iff.2 ⟨α, hα, rfl⟩, fun y ↦ (ltMem_iff hS hG hα).symm⟩

end OnbCohen.HS
