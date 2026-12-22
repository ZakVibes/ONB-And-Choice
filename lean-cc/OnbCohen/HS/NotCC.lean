import OnbCohen.HS.NotAC
import OnbCohen.HS.LevelFamN
import OnbCohen.HS.NModelHS
import OnbCohen.Cohen.CC

/-!
# Countable choice fails in the length-`ω` symmetric model

The stages are the natural numbers, so the family `{C_β}` of `HS/NotAC.lean` is a sequence
`n ↦ C_n` of `N = modelNOf S G`. A choice function for it would give a choice set for the family,
which `no_choice_set` excludes.

## Main results
* `exists_nat_of_stage`, `exists_stage_of_nat`: stages are natural numbers.
* `not_CCin`: `N` has a sequence of nonempty sets without a choice function.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen OnbCohen.Hilbert

/-- Every stage has finitely many predecessors. -/
theorem finite_Iio_stage (β : Stage) : (Set.Iio β).Finite := by
  have h := Cardinal.mk_Iio_lt β (by rw [Cardinal.mk_toType, Ordinal.type_toType]; simp)
  rw [Cardinal.mk_toType, Cardinal.card_ord] at h
  replace h := h.trans_eq Cardinal.aleph_zero
  exact Cardinal.lt_aleph0_iff_set_finite.1 h

/-- The von Neumann ordinal of a stage is a natural number. -/
theorem exists_nat_of_stage (β : Stage) : ∃ n : ℕ, ordZ β = natZ n := by
  have : NoMaxOrder Stage := Cardinal.noMaxOrder (Cardinal.aleph0_le_aleph 0)
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    rcases eq_or_ne β ⊥ with rfl | hne
    · exact ⟨0, ordZ_bot⟩
    · obtain ⟨γ, hγ, hmax⟩ := (finite_Iio_stage β).exists_maximalFor id _
        ⟨⊥, bot_lt_iff_ne_bot.2 hne⟩
      obtain ⟨n, hn⟩ := ih γ hγ
      have hβ : β = Order.succ γ := by
        refine le_antisymm (not_lt.1 fun hlt ↦ ?_) (Order.succ_le_of_lt hγ)
        exact absurd (hmax hlt (Order.le_succ γ)) (not_le.2 (Order.lt_succ γ))
      exact ⟨n + 1, by rw [hβ, ordZ_succ, hn, natZ_succ]⟩

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}}

/-- Every natural number is a stage of the hull. -/
theorem exists_stage_of_nat (n : ℕ) : ∃ β, StIn S β ∧ ordZ β = natZ n := by
  induction n with
  | zero => exact ⟨⊥, stIn_bot S, ordZ_bot⟩
  | succ n ih =>
    obtain ⟨β, hβ, h⟩ := ih
    exact ⟨Order.succ β, hβ.succ, by rw [ordZ_succ, h, natZ_succ]⟩

variable [Countable S] {G : Set (Hull.Model S)}

/-- **The sequence `n ↦ C_n` is in `N`.** -/
theorem exists_famFun (hS : HSHull S) (hG : IsGenericM S G) : ∃ F ∈ modelNOf S G,
    ∀ a x, ZFSet.pair a x ∈ F ↔ ∃ β, StIn S β ∧ a = ordZ β ∧ x = CVal S G β := by
  have hN : (modelNOf S G).IsTransitive := isTransitive_modelNOf
  have hω := omega_mem_modelNOf hG hS.omega_mem
  have hZF := NOf_ZF hG hS.omega_mem
  have hLN := levIdx_mem_modelNOf hS hG ⟨ZFSet.omega, hS.omega_mem⟩
  -- context: `g, c, x, a, z, L`
  have hd : DefBy (modelNOf S G) _ (fun v : Fin 2 → ZFSet.{0} ↦ ∃ a ∈ modelNOf S G,
      ∃ x ∈ modelNOf S G, v 0 = ZFSet.pair a x ∧ ∃ c ∈ modelNOf S G, ∃ g ∈ modelNOf S G,
        ZFSet.pair a c ∈ v 1 ∧ g ∈ c ∧ g ∈ x) :=
    ((DefBy.isPair hN (k := 4) 2 1 0).and
      ((DefBy.pairIn hN (k := 6) 3 1 5).and ((DefBy.mem 0 1).and (DefBy.mem 0 2))).ex.ex).ex.ex
  have hF := sep_mem_of_defBy hN hZF hd ![levIdx S G] (fun i ↦ by fin_cases i; exact hLN)
    (prod_mem_of_ZF hN hω hZF hω (famVal_mem_modelNOf hS hG))
  refine ⟨_, hF, fun a x ↦ ?_⟩
  rw [ZFSet.mem_sep, ZFSet.pair_mem_prod]
  constructor
  · rintro ⟨⟨-, hx⟩, a', -, x', -, e1, c, -, g, -, hL, hgc, hgx⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e1
    obtain ⟨β, hβ, E, e2⟩ := mem_levIdx.1 hL
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e2
    obtain ⟨γ, hγ, rfl⟩ := mem_famVal.1 hx
    obtain ⟨n, -, rfl⟩ := mem_cSetV.1 hgc
    refine ⟨β, hβ, rfl, ?_⟩
    by_contra hne
    exact CVal_disjoint hS hG hβ hγ (fun h ↦ hne (h ▸ rfl)) ((mem_CVal hS hG).2 ⟨n, rfl⟩) hgx
  · rintro ⟨β, hβ, rfl, rfl⟩
    obtain ⟨n, hn⟩ := exists_nat_of_stage β
    have hfam : CVal S G β ∈ famVal S G := mem_famVal.2 ⟨β, hβ, rfl⟩
    exact ⟨⟨hn ▸ natZ_mem_omega n, hfam⟩, ordZ β, ordZ_mem_modelNOf hS hG hβ, _,
      hN.mem_trans hfam (famVal_mem_modelNOf hS hG), rfl, cSetV S G β {0},
      cSetV_mem_modelNOf hS hG hβ {0}, gVal S G (β, 0),
      gVal_mem_modelNOf hS hG (ℓ := (β, 0)) hβ, mem_levIdx.2 ⟨β, hβ, {0}, rfl⟩,
      mem_cSetV.2 ⟨0, Finset.mem_singleton_self 0, rfl⟩, (mem_CVal hS hG).2 ⟨0, rfl⟩⟩

/-- **Countable choice fails in `N`.** -/
theorem not_CCin (hS : HSHull S) (hG : IsGenericM S G) : ¬ CCin (modelNOf S G) := by
  intro hCC
  have hN : (modelNOf S G).IsTransitive := isTransitive_modelNOf
  have hω := omega_mem_modelNOf hG hS.omega_mem
  have hZF := NOf_ZF hG hS.omega_mem
  obtain ⟨F, hFN, hF⟩ := exists_famFun hS hG
  -- restrict to pairs to have a function in the sense of `IsFunOn`
  have hd₀ : DefBy (modelNOf S G) _ (fun v : Fin 1 → ZFSet.{0} ↦ ∃ a ∈ modelNOf S G,
      ∃ x ∈ modelNOf S G, v 0 = ZFSet.pair a x) := (DefBy.isPair hN (k := 3) 2 1 0).ex.ex
  have hF₀N := sep_mem_of_defBy hN hZF hd₀ ![] (fun i ↦ i.elim0) hFN
  set F₀ : ZFSet.{0} := F.sep _ with hF₀def
  have hF₀ : ∀ a x, ZFSet.pair a x ∈ F₀ ↔ ∃ β, StIn S β ∧ a = ordZ β ∧ x = CVal S G β := by
    intro a x
    rw [hF₀def, ZFSet.mem_sep, hF]
    refine ⟨And.left, fun h ↦ ⟨h, a, ?_, x, ?_, rfl⟩⟩
    · exact (pair_mem_N hN hFN ((hF a x).2 h)).1
    · exact (pair_mem_N hN hFN ((hF a x).2 h)).2
  obtain ⟨g, hgN, hgf, hg⟩ := hCC F₀ hF₀N ⟨fun z hz ↦ by
      obtain ⟨hzF, a, -, x, -, e⟩ := ZFSet.mem_sep.1 hz
      change z = ZFSet.pair a x at e
      subst e
      obtain ⟨β, -, rfl, -⟩ := (hF _ _).1 hzF
      obtain ⟨n, hn⟩ := exists_nat_of_stage β
      exact ⟨_, hn ▸ natZ_mem_omega n, x, rfl⟩,
    fun n hn ↦ by
      obtain ⟨m, rfl⟩ := mem_omega_iff.1 hn
      obtain ⟨β, hβ, h⟩ := exists_stage_of_nat (S := S) m
      refine ⟨CVal S G β, (hF₀ _ _).2 ⟨β, hβ, h.symm, rfl⟩, fun y' hy' ↦ ?_⟩
      obtain ⟨β', -, h', rfl⟩ := (hF₀ _ _).1 hy'
      rw [ordZ_injective (h.trans h')]⟩
    (fun n _ X hX ↦ by
      obtain ⟨β, hβ, -, rfl⟩ := (hF₀ _ _).1 hX
      exact ⟨_, (mem_CVal hS hG).2 ⟨0, rfl⟩⟩)
  -- the set of chosen elements
  have hd : DefBy (modelNOf S G) _ (fun v : Fin 2 → ZFSet.{0} ↦ ∃ n ∈ modelNOf S G,
      ZFSet.pair n (v 0) ∈ v 1) := (DefBy.pairIn hN (k := 3) 0 1 2).ex
  have hCN := sep_mem_of_defBy hN hZF hd ![g] (fun i ↦ by fin_cases i; exact hgN)
    (sUnion_mem_of_ZF hN hZF (famVal_mem_modelNOf hS hG))
  refine no_choice_set hS hG ⟨_, hCN, fun x hx ↦ ?_⟩
  obtain ⟨β, hβ, rfl⟩ := mem_famVal.1 hx
  obtain ⟨n, hn⟩ := exists_nat_of_stage β
  have hnω : ordZ β ∈ ZFSet.omega := hn ▸ natZ_mem_omega n
  obtain ⟨y, hy, huniq⟩ := hgf.2 _ hnω
  have hyC : y ∈ CVal S G β := hg _ hnω _ y ((hF₀ _ _).2 ⟨β, hβ, rfl, rfl⟩) hy
  refine ⟨y, ⟨hyC, ZFSet.mem_sep.2 ⟨ZFSet.mem_sUnion.2 ⟨_, hx, hyC⟩, _,
    (pair_mem_N hN hgN hy).1, hy⟩⟩, ?_⟩
  rintro z ⟨hzx, hzC⟩
  obtain ⟨-, a, -, hz⟩ := ZFSet.mem_sep.1 hzC
  change ZFSet.pair a z ∈ g at hz
  obtain ⟨a', ha', w, e⟩ := hgf.1 _ hz
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e
  obtain ⟨m, rfl⟩ := mem_omega_iff.1 ha'
  obtain ⟨γ, hγ, hm⟩ := exists_stage_of_nat (S := S) m
  have hzγ : z ∈ CVal S G γ := hg _ ha' _ z ((hF₀ _ _).2 ⟨γ, hγ, hm.symm, rfl⟩) hz
  by_cases hβγ : β = γ
  · subst hβγ
    rw [← hm] at hz
    exact huniq z hz
  · exact absurd hzγ fun h ↦ CVal_disjoint hS hG hβ hγ hβγ hzx h

end OnbCohen.HS
