import OnbCohen.Hilbert.M3.NearestPoint
import OnbCohen.HS.GSProjHS
import OnbCohen.HS.StrataGlue

/-!
# In the symmetric model, Cauchy-complete implies σ-complete, without choice

`N = modelNOf S G`. Every Cauchy-complete inner product space of `N` is σ-complete in `N`. The
proof uses no form of choice in `N`, and about the length of the iteration only that there is no last
stage.

Let `C ∈ N` shrink to the missing point `x*`, and let `α` be a stage below which `h`, its carrier
and the table of distances to `x*` are supported. For a stage `β ≥ α` let `y_β` be the point
nearest to `x*` in the closure of the vectors supported at stages `≤ β`. It exists in `h`
(`exists_isNear`; one well-order is used) and is definable from parameters supported at stage
`α`, so it is itself supported at stage `α`. As `β` grows `y_β` gets arbitrarily close to `x*`,
so `x*` is a limit of vectors supported at stage `α`, hence `y_α = x*`.

## Main result
* `isSigmaHilbN_of_isCauchyHilbN`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen OnbCohen.Hilbert

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- The midpoint of two vectors has every support shared by them and the space. -/
theorem exists_midpoint_hasSupp (hS : HSHull S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {e : Set Label} (heh : HasSupp S G e h) {a b : ZFSet.{0}}
    (ha : a ∈ ipsX h) (hb : b ∈ ipsX h) (hea : HasSupp S G e a) (heb : HasSupp S G e b) :
    ∃ m ∈ ipsX h, vadd h m m = vadd h a b ∧ HasSupp S G e m := by
  have hN : (modelNOf S G).IsTransitive := isTransitive_modelNOf
  have hω := omega_mem_modelNOf hG hS.omega_mem
  have hZF := NOf_ZF hG hS.omega_mem
  have hI := insertClosed_of_ZF_set hN hZF
  have hab := hh.vadd_mem ha hb
  have hhalf := hh.has_gaussRat.mem_CN (1 / 2) 0
  have hone := hh.has_gaussRat.mem_CN 1 0
  have hd1 : decC (cpxRatCut 1 0) = 1 := by simp
  have hmX := hh.vsmul_mem hhalf hab
  have hsum : ∀ u ∈ ipsX h, vadd h (vsmul h (cpxRatCut (1 / 2) 0) u)
      (vsmul h (cpxRatCut (1 / 2) 0) u) = u := by
    intro u hu
    rw [← hh.add_smul _ hhalf _ hhalf _ hone (by rw [hd1, decC_cpxRatCut]; push_cast; ring) u hu,
      hh.one_smul _ hone hd1 u hu]
  have huniq : ∀ u ∈ ipsX h, vadd h u u = vadd h a b →
      u = vsmul h (cpxRatCut (1 / 2) 0) (vadd h a b) := by
    intro u hu he
    rw [← he, hh.smul_add _ hhalf u hu u hu, hsum u hu]
  refine ⟨_, hmX, hsum _ hab, ?_⟩
  set m := vsmul h (cpxRatCut (1 / 2) 0) (vadd h a b) with hm
  have hmN := hh.mem_N_of_mem_ipsX hN hmX
  -- context: `s, u, z, ω, h, a, b`
  have h0 : DefByOn (modelNOf S G) (fun _ : Fin 7 → ZFSet.{0} ↦ True) _
      fun v ↦ v 3 = ZFSet.omega := (DefBy.isOmega hN hω (3 : Fin 7)).defByOn _
  have h1 := h0.and_of (((defByOn_isIPSBF hN hω hI hh.has_gaussRat).substW
    (![3, 4] : Fin 2 → Fin 7)).mono fun _ _ h ↦ h.2)
  have h2 := h1.and_of ((((defByOn_spaceMemAt hN (4 : Fin 7) 1).and
    (defByOn_spaceMemAt hN (4 : Fin 7) 0)).and ((defByOn_spaceMemAt hN (4 : Fin 7) 5).and
    (defByOn_spaceMemAt hN (4 : Fin 7) 6))).mono fun _ _ h ↦ h.2.2)
  have h3 := (h2.and_of (((defByOn_addEqAt hN (4 : Fin 7) 1 1 0).mono fun _ _ h ↦
      ⟨h.2.1.2, h.2.2.1.1, h.2.2.1.1⟩).and
    ((defByOn_addEqAt hN (4 : Fin 7) 5 6 0).mono fun _ _ h ↦
      ⟨h.2.1.2, h.2.2.2.1, h.2.2.2.2⟩))).toDefBy fun _ _ ↦ trivial
  have hd := ((DefBy.mem (k := 7) 2 1).and h3).ex.ex
  refine hasSupp_of_defBy hG hd ![ZFSet.omega, h, a, b] (fun i ↦ ?_) hmN fun z ↦ ?_
  · fin_cases i
    · exact (hasSupp_omega hS hG).mono (Set.empty_subset _)
    · exact heh
    · exact hea
    · exact heb
  · constructor
    · intro hz
      exact ⟨m, hmN, _, hh.mem_N_of_mem_ipsX hN hab, hz, ⟨⟨rfl, hh⟩, ⟨hmX, hab⟩, ha, hb⟩,
        (hsum _ hab).symm, rfl⟩
    · rintro ⟨u, -, s, -, hz, ⟨-, ⟨hu, -⟩, -⟩, e1, e2⟩
      have : u = m := huniq u hu (e1.symm.trans e2)
      exact this ▸ hz

/-- The vectors supported at stages `≤ β` are closed under midpoints. -/
theorem leSet_midpoint (hS : HSHull S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hh : IsIPS (modelNOf S G) h) {Xd : S} (hXdv : hval S G Xd.1 = ipsX h) {β : Stage}
    (hβ : StIn S β) {E : Finset Label} (hE : ∀ ℓ ∈ E, ℓ.1 ≤ β)
    (heh : HasSupp S G (E : Set Label) h) :
    ∀ a ∈ leSet S G Xd β, ∀ b ∈ leSet S G Xd β, ∃ m ∈ leSet S G Xd β,
      vadd h m m = vadd h a b := by
  classical
  intro a ha b hb
  obtain ⟨haX, E₁, hE₁, h1⟩ := (mem_leSet_iff hS hG hβ).1 ha
  obtain ⟨hbX, E₂, hE₂, h2⟩ := (mem_leSet_iff hS hG hβ).1 hb
  rw [hXdv] at haX hbX
  obtain ⟨m, hmX, hmm, hm⟩ := exists_midpoint_hasSupp hS hG hh
    (e := ((E ∪ (E₁ ∪ E₂) : Finset Label) : Set Label))
    (heh.mono (Finset.coe_subset.2 Finset.subset_union_left)) haX hbX
    (h1.mono (Finset.coe_subset.2
      (Finset.subset_union_left.trans Finset.subset_union_right)))
    (h2.mono (Finset.coe_subset.2
      (Finset.subset_union_right.trans Finset.subset_union_right)))
  refine ⟨m, (mem_leSet_iff hS hG hβ).2 ⟨hXdv ▸ hmX, _, fun ℓ hℓ ↦ ?_, hm⟩, hmm⟩
  rcases Finset.mem_union.1 hℓ with h | h
  · exact hE ℓ h
  · rcases Finset.mem_union.1 h with h | h
    · exact hE₁ ℓ h
    · exact hE₂ ℓ h

/-- `N` has a well-order of the vectors supported at stages `≤ β`: they are all supported by the
one label `(β + 1, 0)`. -/
theorem exists_wellOrder_leSet (hS : HSHull S) (hG : IsGenericM S G) {Xd : S}
    (hX1 : hsData.IsName Xd.1) (hX2 : hsData.HS Xd.1) {β : Stage} (hβ : StIn S β) :
    ∃ o ∈ modelNOf S G,
      (∀ A ⊆ leSet S G Xd β, (∃ s, s ∈ A) → ∃ s ∈ A, ∀ s' ∈ A, ZFSet.pair s' s ∉ o) ∧
      ∀ s ∈ leSet S G Xd β, ∀ s' ∈ leSet S G Xd β, s ≠ s' →
        ZFSet.pair s s' ∈ o ∨ ZFSet.pair s' s ∈ o := by
  have : NoMaxOrder Stage := Cardinal.noMaxOrder (Cardinal.aleph0_le_aleph 0)
  have hγ := hβ.succ
  have hwo := levLt_isWellOrder hS hG hX1 hX2 hγ {0}
  have hlev : ∀ s ∈ leSet S G Xd β, LevMem (hval S G Xd.1) (evVal S G (hsData.oneName {Xd.1}))
      (ltRel S G) (ordZ (Order.succ β)) (cSetV S G (Order.succ β) {0}) s := by
    intro s hs
    obtain ⟨hsX, E, hE, h1⟩ := (mem_leSet_iff hS hG hβ).1 hs
    exact (levMem_iff hS hG hX1 hX2 hγ {0}).2 ⟨hsX, h1.pad hS hG E.finite_toSet hγ
      (fun ℓ hℓ ↦ Order.lt_succ_iff.2 (hE ℓ hℓ)) (Finset.singleton_nonempty 0)⟩
  have hord : ∀ s ∈ leSet S G Xd β, ∀ s' ∈ leSet S G Xd β,
      (ZFSet.pair s s' ∈ levOrd S G Xd (Order.succ β) {0} ↔
        LevLt (evVal S G (hsData.oneName {Xd.1})) (ltRel S G)
          (wbVal S G (hsData.oneName {Xd.1})) (ordZ (Order.succ β))
          (cSetV S G (Order.succ β) {0}) s s') := by
    intro s hs s' hs'
    rw [mem_levOrd_iff_ordMem hS hG hX1 hX2 hγ]
    constructor
    · rintro ⟨y, y', e1, -, -, hlt⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 e1
      exact hlt
    · exact fun hlt ↦ ⟨s, s', rfl, hlev s hs, hlev s' hs', hlt⟩
  refine ⟨_, levOrd_mem_modelNOf hS hG hX1 hX2 hγ {0}, ?_, ?_⟩
  · rintro A hA ⟨s, hs⟩
    obtain ⟨⟨m, hm⟩, hmA, hmin⟩ := hwo.wf.has_min {y | y.1 ∈ A} ⟨⟨s, hlev s (hA hs)⟩, hs⟩
    refine ⟨m, hmA, fun s' hs' h1 ↦ ?_⟩
    exact hmin ⟨s', hlev s' (hA hs')⟩ hs' ((hord s' (hA hs') m (hA hmA)).1 h1)
  · intro s hs s' hs' hne
    by_contra hcon
    rw [not_or] at hcon
    exact hne (congrArg Subtype.val (hwo.trichotomous ⟨s, hlev s hs⟩ ⟨s', hlev s' hs'⟩
      (fun h1 ↦ hcon.1 ((hord s hs s' hs').2 h1))
      fun h1 ↦ hcon.2 ((hord s' hs' s hs).2 h1)))

/-- **In `N`, Cauchy-complete implies σ-complete.** No choice in `N` is used. -/
theorem isSigmaHilbN_of_isCauchyHilbN (hS : HSHull S) (hG : IsGenericM S G) {h : ZFSet.{0}}
    (hhN : h ∈ modelNOf S G) (hc : IsCauchyHilbN (modelNOf S G) h) :
    IsSigmaHilbN (modelNOf S G) h := by
  classical
  have hh := hc.isIPS
  refine ⟨hh, fun C hC hCf hsub hne hcl hdec hshr ↦ ?_⟩
  have hN : (modelNOf S G).IsTransitive := isTransitive_modelNOf
  have hω := omega_mem_modelNOf hG hS.omega_mem
  have hZF := NOf_ZF hG hS.omega_mem
  have hXN : ipsX h ∈ modelNOf S G := hh.ipsX_mem_N hN
  have hmono : ∀ n m : ℕ, n ≤ m → funApp C (natZ m) ⊆ funApp C (natZ n) := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun _ hx ↦ hx
    | succ m _ ih => exact fun _ hx ↦ ih (hdec m hx)
  -- the missing point, outside `N`
  obtain ⟨x, hx⟩ : ∃ x, ShrinksTo hh C x := by
    choose c hcC using hne
    have hcau : CauchySeq fun n ↦ jv hh (c n) := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn hε
      obtain ⟨n, hn⟩ := hshr q (by exact_mod_cast hq0)
      refine ⟨n, fun m hm ↦ ?_⟩
      have := (distSq_lt_iff hh (hsub _ (hcC m)) (hsub _ (hcC n)) q).1
        (hn _ (hmono n m hm (hcC m)) _ (hcC n))
      rw [abs_of_pos hq0] at this
      rw [dist_eq_norm]
      exact this.trans hqε
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcau
    refine ⟨x, fun ε hε ↦ ?_⟩
    obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn (half_pos hε)
    obtain ⟨n, hn⟩ := hshr q (by exact_mod_cast hq0)
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.1 hx (ε / 2) (half_pos hε)
    refine ⟨n, fun d hd ↦ ?_⟩
    have h1 := (distSq_lt_iff hh (hsub _ hd) (hsub _ (hcC (max n k))) q).1
      (hn _ hd _ (hmono n _ (le_max_left _ _) (hcC _)))
    have h2 := hk (max n k) (le_max_right _ _)
    rw [abs_of_pos hq0] at h1
    rw [dist_eq_norm] at h2
    calc ‖jv hh d - x‖ ≤ ‖jv hh d - jv hh (c (max n k))‖ + ‖jv hh (c (max n k)) - x‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε := by linarith
  -- it is enough to find vectors of `h` that are nearest points at distance `0`
  suffices hy : ∃ y ∈ ipsX h, ∀ ε : ℚ, 0 < ε → ‖jv hh y - x‖ < 2 * ε by
    obtain ⟨y, hyX, hy⟩ := hy
    refine ⟨y, hyX, fun n ↦ hcl n y hyX fun ε hε ↦ ?_⟩
    have hεR : (0 : ℝ) < ε := by exact_mod_cast hε
    obtain ⟨m, hm⟩ := hx (ε / 2) (half_pos hεR)
    obtain ⟨d, hd⟩ := hne (max n m)
    refine ⟨d, hmono n _ (le_max_left _ _) hd, ?_⟩
    rw [distSq_lt_iff hh hyX (hsub _ hd), abs_of_pos hεR]
    have h1 := hm d (hmono m _ (le_max_right _ _) hd)
    have h2 := hy (ε / 4) (by positivity)
    push_cast at h2
    rw [norm_sub_rev] at h1
    calc ‖jv hh y - jv hh d‖ ≤ ‖jv hh y - x‖ + ‖x - jv hh d‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε := by linarith
  -- the parameters and the stage `α`
  obtain ⟨P, hPN, hP⟩ := exists_distTab hN hω hZF hhN hh hC hCf hsub hne
  obtain ⟨e, heN, he⟩ := exists_epsTab hN hω hZF
  obtain ⟨φ, R, hφ, hR⟩ := exists_defBy_mem_near hN hω hZF
  obtain ⟨α, hα, hlow⟩ := exists_stage_lowSupp [h, ipsX h, P, e] (by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption)
  have hsupp : ∀ z ∈ [h, ipsX h, P, e],
      HasSupp S G (({α} : Set Stage) ×ˢ (({0} : Finset ℕ) : Set ℕ)) z := fun z hz ↦
    (hlow z hz).pad_of_lowFix hS hG hα (Finset.singleton_nonempty 0)
  obtain ⟨Xd, hX1, hX2, hXv⟩ := mem_modelNOf.1 hXN
  have hXdv : hval S G Xd.1 = ipsX h := (hval_of_mem Xd.2).trans hXv
  have hWX : ∀ β, leSet S G Xd β ⊆ ipsX h := fun β s hs ↦ hXdv ▸ leSet_subset hs
  have hheh : HasSupp S G ((({α} : Finset Stage) ×ˢ ({0} : Finset ℕ) : Finset Label) :
      Set Label) h := by
    rw [Finset.coe_product, Finset.coe_singleton]
    exact hsupp h (by simp)
  -- the nearest point at each stage `β ≥ α`
  have hnear : ∀ β, StIn S β → α ≤ β → (∃ s, s ∈ leSet S G Xd β) →
      ∃ y, IsNear h C (leSet S G Xd β) y := by
    intro β hβ hαβ hnon
    obtain ⟨o, hoN, hmin, htri⟩ := exists_wellOrder_leSet hS hG hX1 hX2 hβ
    refine exists_isNear hN hω hZF hhN hc hC hCf hsub hne hdec hx
      (leSet_mem_modelNOf hS hG hX1 hX2 hβ) (hWX β) hnon
      (leSet_midpoint hS hG hh hXdv hβ (fun ℓ hℓ ↦ ?_) hheh) hoN hmin htri
    rw [Finset.mem_singleton.1 (Finset.mem_product.1 hℓ).1]
    exact hαβ
  -- it is supported at stage `α`
  have hdown : ∀ β, StIn S β → ∀ y, IsNear h C (leSet S G Xd β) y → y ∈ leSet S G Xd α := by
    intro β hβ y hy
    have hWN := leSet_mem_modelNOf (G := G) hS hG hX1 hX2 hβ
    refine ZFSet.mem_sep.2 ⟨hXdv ▸ hy.1, {0}, ?_⟩
    refine hasSupp_of_defBy hG hφ ![ZFSet.omega, h, P, leSet S G Xd β, e] (fun i ↦ ?_)
      (hh.mem_N_of_mem_ipsX hN hy.1) (hR hh hWN (hWX β) hP he hy)
    fin_cases i
    · exact (hasSupp_omega hS hG).mono (Set.empty_subset _)
    · exact hsupp h (by simp)
    · exact hsupp P (by simp)
    · exact hasSupp_leSet hS hG hX1 hX2 hβ (hXdv ▸ hsupp (ipsX h) (by simp))
    · exact hsupp e (by simp)
  -- so stage `α` already has vectors arbitrarily close to the missing point
  have hclose : ∀ ε : ℚ, 0 < ε → ∃ s ∈ leSet S G Xd α, ‖jv hh s - x‖ < ε := by
    intro ε hε
    have hε2 : (0 : ℚ) < ε / 2 := half_pos hε
    obtain ⟨m, hm⟩ := hx ((ε / 2 : ℚ) : ℝ) (by exact_mod_cast hε2)
    obtain ⟨c, hcC⟩ := hne m
    have hcX := hsub m hcC
    obtain ⟨β, hβ, hαβ, hcβ⟩ := exists_mem_leSet hS hG (Hd := Xd) hα (hXdv ▸ hcX)
      (hh.mem_N_of_mem_ipsX hN hcX)
    obtain ⟨y, hy⟩ := hnear β hβ hαβ ⟨c, hcβ⟩
    refine ⟨y, hdown β hβ y hy, ?_⟩
    have := hy.close hh hsub hne hdec (hWX β) hx hε2 hcβ (hm c hcC)
    push_cast at this
    linarith
  obtain ⟨s₀, hs₀, -⟩ := hclose 1 one_pos
  obtain ⟨y, hy⟩ := hnear α hα le_rfl ⟨s₀, hs₀⟩
  refine ⟨y, hy.1, fun ε hε ↦ ?_⟩
  obtain ⟨s, hs, hsε⟩ := hclose ε hε
  exact hy.close hh hsub hne hdec (hWX α) hx hε hs hsε

end OnbCohen.HS
