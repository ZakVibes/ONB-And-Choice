import OnbCohen.Hilbert.M2
import OnbCohen.HS.StageDefSeq
import OnbCohen.HS.UGSDecode

/-!
# The global basis in the Holy–Schilhan model (Push H4f, Step 4)

* `uGB`: the global basis, ONE set of `N = modelNOf S G`, cut out of `X` by the global basis
  predicate `UGlobalZ` (`uGB_mem`: Separation in `N`, via `ndef_uGlobal`).
* `uB`: the stage pieces in the completion (whole-stage Gram–Schmidt output at the base stage
  `α₀`, the output of the nonempty levels at the other stages).
* `embed_image_uGB`: the image of `uGB` in the completion is the union of the stage pieces over
  the hull stages `α ≥ α₀`.
* `hs_onb_completion`: that image is orthonormal with dense span.
* `hs_exists_onb`: **every σ-complete inner-product space of `N` has an orthonormal basis in
  `N`.**
-/

open FirstOrder FirstOrder.Language ZFSet Submodule

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen OnbCohen.Hilbert

section GlobalBasis

variable {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)} {h : ZFSet.{0}}

/-! ### The set `uGB` -/

/-- **The global basis**, one set of `N`: the vectors of `X` satisfying the global basis
predicate with base stage `α₀`. -/
noncomputable def uGB (hh : IsIPS (modelNOf S G) h) (Xd : S) (α₀ : Stage) : ZFSet.{0} :=
  (ipsX h).sep
    (UGlobalZ (P := hsUP S G h Xd) hh (ordZ α₀) (cSetV S G α₀ {0}) (stagesSet S))

theorem mem_uGB {hh : IsIPS (modelNOf S G) h} {Xd : S} {α₀ : Stage} {z : ZFSet.{0}} :
    z ∈ uGB hh Xd α₀ ↔ z ∈ ipsX h ∧
      UGlobalZ (P := hsUP S G h Xd) hh (ordZ α₀) (cSetV S G α₀ {0}) (stagesSet S) z :=
  ZFSet.mem_sep

/-- **The global basis is a set of `N`** (one application of Separation in `N`). -/
theorem uGB_mem (hS : HSHull2 S) (hG : IsGenericM S G) (hh : IsIPS (modelNOf S G) h) {Xd : S}
    (hXd1 : hsData.IsName Xd.1) (hXd2 : hsData.HS Xd.1) {α₀ : Stage} (hα₀ : StIn S α₀) :
    uGB hh Xd α₀ ∈ modelNOf S G := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have key := sep_mem_of_ndef hN (NOf_ZF hG hS.omega_mem)
    (ndef_uGlobal hS hG hh hXd1 hXd2 hα₀) ![] (fun i ↦ i.elim0) (hh.ipsX_mem_N hN)
  exact key

theorem uGB_subset (hh : IsIPS (modelNOf S G) h) (Xd : S) (α₀ : Stage) :
    uGB hh Xd α₀ ⊆ ipsX h :=
  fun _ hz ↦ (ZFSet.mem_sep.1 hz).1

/-! ### The stage pieces `uB` -/

open Classical in
/-- **The stage pieces**: the whole-stage Gram–Schmidt output at the base stage `α₀`, and the
output of the nonempty levels at every other stage. -/
noncomputable def uB (hh : IsIPS (modelNOf S G) h) (Xd : S) (α₀ α : Stage) :
    Set (HilbCompletion (modelNOf S G) h hh) :=
  if α = α₀ then ⋃ E, gsOut (uXWhole hh Xd α₀ E) (uRWhole hh Xd α₀ E)
  else ⋃ E, ⋃ (_ : E.Nonempty), gsOut (uX hh Xd α E) (uR hh Xd α E)

theorem uB_base (hh : IsIPS (modelNOf S G) h) (Xd : S) (α₀ : Stage) :
    uB hh Xd α₀ α₀ = ⋃ E, gsOut (uXWhole hh Xd α₀ E) (uRWhole hh Xd α₀ E) :=
  ite_eq_left rfl

theorem uB_of_ne (hh : IsIPS (modelNOf S G) h) (Xd : S) {α₀ α : Stage} (hne : α ≠ α₀) :
    uB hh Xd α₀ α = ⋃ E, ⋃ (_ : E.Nonempty), gsOut (uX hh Xd α E) (uR hh Xd α E) :=
  ite_eq_right hne

theorem uXWhole_empty (hh : IsIPS (modelNOf S G) h) (Xd : S) (α : Stage) :
    uXWhole hh Xd α ∅ = uX0 hh Xd α :=
  ite_eq_left rfl

theorem uRWhole_empty (hh : IsIPS (modelNOf S G) h) (Xd : S) (α : Stage) :
    uRWhole hh Xd α ∅ = uR0 hh Xd α := by
  funext u v
  exact ite_eq_left rfl

theorem uXWhole_of_nonempty (hh : IsIPS (modelNOf S G) h) (Xd : S) (α : Stage) {E : Finset ℕ}
    (hE : E.Nonempty) : uXWhole hh Xd α E = uX hh Xd α E :=
  ite_eq_right hE.ne_empty

theorem uRWhole_of_nonempty (hh : IsIPS (modelNOf S G) h) (Xd : S) (α : Stage) {E : Finset ℕ}
    (hE : E.Nonempty) : uRWhole hh Xd α E = uR hh Xd α E := by
  funext u v
  exact ite_eq_right hE.ne_empty

/-- The base piece: the bottom level, or a nonempty level, of the base stage. -/
theorem mem_uB_base {hh : IsIPS (modelNOf S G) h} {Xd : S} {α₀ : Stage}
    {v : HilbCompletion (modelNOf S G) h hh} :
    v ∈ uB hh Xd α₀ α₀ ↔ v ∈ gsOut (uX0 hh Xd α₀) (uR0 hh Xd α₀) ∨
      ∃ E : Finset ℕ, E.Nonempty ∧ v ∈ gsOut (uX hh Xd α₀ E) (uR hh Xd α₀ E) := by
  rw [uB_base, Set.mem_iUnion]
  constructor
  · rintro ⟨E, hE⟩
    rcases E.eq_empty_or_nonempty with he | hne
    · rw [he, uXWhole_empty, uRWhole_empty] at hE
      exact Or.inl hE
    · rw [uXWhole_of_nonempty hh Xd α₀ hne, uRWhole_of_nonempty hh Xd α₀ hne] at hE
      exact Or.inr ⟨E, hne, hE⟩
  · rintro (hv | ⟨E, hne, hv⟩)
    · refine ⟨∅, ?_⟩
      rw [uXWhole_empty, uRWhole_empty]
      exact hv
    · refine ⟨E, ?_⟩
      rw [uXWhole_of_nonempty hh Xd α₀ hne, uRWhole_of_nonempty hh Xd α₀ hne]
      exact hv

/-- The pieces of the other stages: the nonempty levels. -/
theorem mem_uB_of_ne {hh : IsIPS (modelNOf S G) h} {Xd : S} {α₀ α : Stage} (hne : α ≠ α₀)
    {v : HilbCompletion (modelNOf S G) h hh} :
    v ∈ uB hh Xd α₀ α ↔
      ∃ E : Finset ℕ, E.Nonempty ∧ v ∈ gsOut (uX hh Xd α E) (uR hh Xd α E) := by
  rw [uB_of_ne hh Xd hne, Set.mem_iUnion₂]
  exact ⟨fun ⟨E, hE, hv⟩ ↦ ⟨E, hE, hv⟩, fun ⟨E, hE, hv⟩ ↦ ⟨E, hE, hv⟩⟩

/-- The union of the stage pieces over the hull stages `α ≥ α₀`. -/
theorem mem_iUnion_uB {hh : IsIPS (modelNOf S G) h} {Xd : S} {α₀ : Stage} (hα₀ : StIn S α₀)
    {v : HilbCompletion (modelNOf S G) h hh} :
    v ∈ (⋃ α, ⋃ (_ : StIn S α ∧ α₀ ≤ α), uB hh Xd α₀ α) ↔
      v ∈ gsOut (uX0 hh Xd α₀) (uR0 hh Xd α₀) ∨
        ∃ α, StIn S α ∧ α₀ ≤ α ∧
          ∃ E : Finset ℕ, E.Nonempty ∧ v ∈ gsOut (uX hh Xd α E) (uR hh Xd α E) := by
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨α, ⟨hα, hle⟩, hv⟩
    by_cases he : α = α₀
    · rw [he] at hv
      rcases mem_uB_base.1 hv with h1 | ⟨E, hE, h2⟩
      · exact Or.inl h1
      · exact Or.inr ⟨α₀, hα₀, le_rfl, E, hE, h2⟩
    · obtain ⟨E, hE, h2⟩ := (mem_uB_of_ne he).1 hv
      exact Or.inr ⟨α, hα, hle, E, hE, h2⟩
  · rintro (h1 | ⟨α, hα, hle, E, hE, h2⟩)
    · exact ⟨α₀, ⟨hα₀, le_rfl⟩, mem_uB_base.2 (Or.inl h1)⟩
    · by_cases he : α = α₀
      · rw [he] at h2
        exact ⟨α₀, ⟨hα₀, le_rfl⟩, mem_uB_base.2 (Or.inr ⟨E, hE, h2⟩)⟩
      · exact ⟨α, ⟨hα, hle⟩, (mem_uB_of_ne he).2 ⟨E, hE, h2⟩⟩

/-! ### Decoding the global basis predicate -/

variable (hS : HSHull2 S) (hG : IsGenericM S G) (hh : IsIPS (modelNOf S G) h)
  (hσ : IsSigmaHilbN (modelNOf S G) h) {Xd : S}
  (hXd1 : hsData.IsName Xd.1) (hXd2 : hsData.HS Xd.1) {α₀ : Stage} (hα₀ : StIn S α₀)

include hS hG hσ hXd1 hXd2 in
/-- The second disjunct of `UGlobalZ`: a nonempty level of a hull stage `α ≥ α₀`. -/
theorem uGlobal_levels_iff (z : Vec h) :
    (∃ b ∈ modelNOf S G, b ∈ stagesSet S ∧ (b = ordZ α₀ ∨ ordZ α₀ ∈ b) ∧
      ∃ c ∈ modelNOf S G, ¬ UIsEmptyZ (modelNOf S G) c ∧
        (∃ s ∈ modelNOf S G, ZFSet.pair (ZFSet.pair b c) s ∈ levFam S G Xd) ∧
          ∃ x ∈ modelNOf S G, UOutAtZ (P := hsUP S G h Xd) hh b c x z.1) ↔
      ∃ α, StIn S α ∧ α₀ ≤ α ∧
        ∃ E : Finset ℕ, E.Nonempty ∧ embed hh z ∈ gsOut (uX hh Xd α E) (uR hh Xd α E) := by
  constructor
  · rintro ⟨b, -, hbs, hb0, c, -, hne, ⟨s, -, hs⟩, x, hxN, hO⟩
    obtain ⟨α, hα, hbα⟩ := mem_stagesSet.1 hbs
    rw [hbα] at hb0 hs hO
    have hle : α₀ ≤ α := by
      rcases hb0 with h1 | h1
      · exact (ordZ_injective h1).ge
      · exact (ordZ_mem_ordZ_iff.1 h1).le
    obtain ⟨α', hα', E, hE⟩ := mem_levFam.1 hs
    obtain ⟨h1, -⟩ := ZFSet.pair_inj.1 hE
    obtain ⟨h2, h3⟩ := ZFSet.pair_inj.1 h1
    have hαα : α' = α := (ordZ_injective h2).symm
    rw [hαα] at h3
    rw [h3] at hne hO
    have hEne : E.Nonempty := Finset.nonempty_iff_ne_empty.2 fun he ↦
      hne ((uIsEmptyZ_cSetV_iff hS.toHSHull hG hα E).2 he)
    exact ⟨α, hα, hle, E, hEne,
      (embed_mem_gsOut_uX_iff hS hG hh hσ hXd1 hXd2 hα E z).2 ⟨x, hxN, hO⟩⟩
  · rintro ⟨α, hα, hle, E, hE, hmem⟩
    obtain ⟨x, hxN, hO⟩ := (embed_mem_gsOut_uX_iff hS hG hh hσ hXd1 hXd2 hα E z).1 hmem
    have hb0 : ordZ α = ordZ α₀ ∨ ordZ α₀ ∈ ordZ α := by
      rcases hle.eq_or_lt with he | hlt
      · exact Or.inl (congrArg ordZ he.symm)
      · exact Or.inr (ordZ_mem_ordZ_iff.2 hlt)
    exact ⟨ordZ α, ordZ_mem_modelNOf hS.toHSHull hG hα, mem_stagesSet.2 ⟨α, hα, rfl⟩, hb0,
      cSetV S G α E, cSetV_mem_modelNOf hS.toHSHull hG hα E,
      fun hem ↦ hE.ne_empty ((uIsEmptyZ_cSetV_iff hS.toHSHull hG hα E).1 hem),
      ⟨levSet S G Xd α E, levSet_mem_modelNOf hS.toHSHull hG hXd1 hXd2 hα E,
        mem_levFam.2 ⟨α, hα, E, rfl⟩⟩, x, hxN, hO⟩

include hS hG hσ hXd1 hXd2 hα₀ in
/-- **The global basis predicate, decoded**: `z` satisfies it iff `j z` lies in a stage piece. -/
theorem uGlobalZ_iff (z : Vec h) :
    UGlobalZ (P := hsUP S G h Xd) hh (ordZ α₀) (cSetV S G α₀ {0}) (stagesSet S) z.1 ↔
      embed hh z ∈ (⋃ α, ⋃ (_ : StIn S α ∧ α₀ ≤ α), uB hh Xd α₀ α) := by
  constructor
  · rintro ⟨-, hx | hl⟩
    · exact (mem_iUnion_uB hα₀).2
        (Or.inl ((embed_mem_gsOut_uX0_iff hS hG hh hσ hXd1 hXd2 hα₀ z).2 hx))
    · exact (mem_iUnion_uB hα₀).2
        (Or.inr ((uGlobal_levels_iff hS hG hh hσ hXd1 hXd2 z).1 hl))
  · intro hv
    rcases (mem_iUnion_uB hα₀).1 hv with h1 | h2
    · exact ⟨z.2, Or.inl ((embed_mem_gsOut_uX0_iff hS hG hh hσ hXd1 hXd2 hα₀ z).1 h1)⟩
    · exact ⟨z.2, Or.inr ((uGlobal_levels_iff hS hG hh hσ hXd1 hXd2 z).2 h2)⟩

include hS hG hσ hXd1 hXd2 hα₀ in
/-- **The image of the global basis in the completion** is the union of the stage pieces. -/
theorem embed_image_uGB :
    embed hh '' {y : Vec h | y.1 ∈ uGB hh Xd α₀} =
      ⋃ α, ⋃ (_ : StIn S α ∧ α₀ ≤ α), uB hh Xd α₀ α := by
  ext v
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (uGlobalZ_iff hS hG hh hσ hXd1 hXd2 hα₀ z).1 (mem_uGB.1 hz).2
  · intro hv
    have hz : ∃ z : Vec h, embed hh z = v := by
      rcases (mem_iUnion_uB hα₀).1 hv with h1 | ⟨α, hα, -, E, -, h2⟩
      · exact exists_vec_of_mem_gsOut_uX0 hS hG hh hσ hXd1 hXd2 hα₀ h1
      · exact exists_vec_of_mem_gsOut_uX hS hG hh hσ hXd1 hXd2 hα E h2
    obtain ⟨z, hzv⟩ := hz
    rw [← hzv] at hv ⊢
    exact ⟨z, mem_uGB.2 ⟨z.2, (uGlobalZ_iff hS hG hh hσ hXd1 hXd2 hα₀ z).2 hv⟩, rfl⟩

/-! ### The stage pieces are the stage bases -/

variable {Hd : ZFSet.{0}} (hHd : Hd ∈ S ∧ hsData.IsName Hd ∧ hsData.HS Hd)
  (hHdv : hval S G Hd = h) (hXdv : hval S G Xd.1 = ipsX h)

include hS hG hσ hXd1 hXd2 hα₀ hHd hHdv hXdv in
/-- The base piece is orthonormal and spans what `S_{≤α₀}` spans. -/
theorem uB_base_spec (hlow : LowFix α₀ Hd) :
    Orthonormal ℂ (Subtype.val : uB hh Xd α₀ α₀ → HilbCompletion (modelNOf S G) h hh) ∧
      (span ℂ (uB hh Xd α₀ α₀)).topologicalClosure =
        (span ℂ (leVec hh Xd α₀)).topologicalClosure := by
  have hbeq : uB hh Xd α₀ α₀ =
      (hsSystem hS hG hα₀ hh hHd hHdv (E₀ := ∅)
        (fix_le_sym_of_lowFix_le hlow le_rfl) hσ).famSet
          (uXWhole hh Xd α₀) (uRWhole hh Xd α₀) := by
    ext v
    rw [uB_base, Set.mem_iUnion]
    constructor
    · rintro ⟨E, hE⟩
      exact SymmetricSystem.mem_famSet.2 ⟨E, Finset.empty_subset E, hE⟩
    · intro hv
      obtain ⟨E, -, hE⟩ := SymmetricSystem.mem_famSet.1 hv
      exact ⟨E, hE⟩
  rw [hbeq]
  exact hs_stage_whole_fam hS hG hα₀ hh hHd hHdv (fix_le_sym_of_lowFix_le hlow le_rfl) hσ Xd
    hXdv _ _ (hs_ulisting_base hS hG hh hHd hHdv hσ hXd1 hXd2 hXdv hα₀ hlow)

include hS hG hσ hXd1 hXd2 hα₀ hHd hHdv hXdv in
/-- A later piece is orthonormal, lies in the span of `S_{≤α}`, is orthogonal to `S_{<α}`, and
together with `S_{<α}` spans `S_{≤α}`. -/
theorem uB_above_spec (hlow : LowFix α₀ Hd) {α : Stage} (hα : StIn S α) (hlt : α₀ < α) :
    Orthonormal ℂ (Subtype.val : uB hh Xd α₀ α → HilbCompletion (modelNOf S G) h hh) ∧
      uB hh Xd α₀ α ⊆ (span ℂ (leVec hh Xd α)).topologicalClosure ∧
      (∀ b ∈ uB hh Xd α₀ α, ∀ x ∈ ltVec hh Xd α, inner ℂ x b = 0) ∧
      leVec hh Xd α ⊆ (span ℂ (uB hh Xd α₀ α ∪ ltVec hh Xd α)).topologicalClosure := by
  have hbeq : uB hh Xd α₀ α =
      (hsSystem hS hG hα hh hHd hHdv (E₀ := ∅)
        (fix_le_sym_of_lowFix_le hlow hlt.le) hσ).famSetAbove
          (uX hh Xd α) (uR hh Xd α) := by
    ext v
    rw [mem_uB_of_ne hlt.ne']
    constructor
    · rintro ⟨E, hE, hv⟩
      exact SymmetricSystem.mem_famSetAbove.2 ⟨E, Finset.empty_ssubset.2 hE, hv⟩
    · intro hv
      obtain ⟨E, hE, hv'⟩ := SymmetricSystem.mem_famSetAbove.1 hv
      exact ⟨E, Finset.empty_ssubset.1 hE, hv'⟩
  rw [hbeq]
  exact hs_stage_above_fam hS hG hα hh hHd hHdv (fix_le_sym_of_lowFix_le hlow hlt.le) hσ Xd
    hXdv _ _ (hs_ulisting hS hG hh hHd hHdv hσ hXd1 hXd2 hXdv hα₀ hlow hα hlt.le)

include hS hG hσ hXd1 hXd2 hα₀ hHd hHdv hXdv in
/-- **The global basis in the completion**: the image of `uGB` is orthonormal with dense
span. -/
theorem hs_onb_completion (hlow : LowFix α₀ Hd) :
    Orthonormal ℂ (Subtype.val :
        (embed hh '' {y : Vec h | y.1 ∈ uGB hh Xd α₀}) →
          HilbCompletion (modelNOf S G) h hh) ∧
      (span ℂ (embed hh '' {y : Vec h | y.1 ∈ uGB hh Xd α₀})).topologicalClosure = ⊤ := by
  rw [embed_image_uGB hS hG hh hσ hXd1 hXd2 hα₀]
  have hbase := uB_base_spec hS hG hh hσ hXd1 hXd2 hα₀ hHd hHdv hXdv hlow
  have habove := fun (α : Stage) (hα : StIn S α) (hlt : α₀ < α) ↦
    uB_above_spec hS hG hh hσ hXd1 hXd2 hα₀ hHd hHdv hXdv hlow hα hlt
  refine hs_chain_onb hS.toHSHull hG hh Xd hXdv hα₀ (uB hh Xd α₀) ?_ ?_ ?_ ?_ ?_
  · intro α hα hle
    rcases hle.eq_or_lt with he | hlt
    · rw [← he]
      exact hbase.1
    · exact (habove α hα hlt).1
  · intro α hα hle
    rcases hle.eq_or_lt with he | hlt
    · rw [← he, ← hbase.2]
      exact fun v hv ↦ le_topologicalClosure _ (subset_span hv)
    · exact (habove α hα hlt).2.1
  · rw [hbase.2]
    exact fun v hv ↦ le_topologicalClosure _ (subset_span hv)
  · exact fun α hα hlt ↦ (habove α hα hlt).2.2.1
  · exact fun α hα hlt ↦ (habove α hα hlt).2.2.2

end GlobalBasis

/-- **Every σ-complete inner-product space of `N` has an orthonormal basis in `N`**, for every
`HSHull2 S` and generic `G`. -/
theorem hs_exists_onb {S : (Lset.sum (Lfrc hsData)).ElementarySubstructure ZFSet.{0}}
    [Countable S] {G : Set (Hull.Model S)} (hS : HSHull2 S) (hG : IsGenericM S G) :
    ∀ h ∈ modelNOf S G, IsSigmaHilbN (modelNOf S G) h →
      ∃ B ∈ modelNOf S G, IsONBN (modelNOf S G) h B := by
  intro h hhN hσ
  have hh : IsIPS (modelNOf S G) h := hσ.isIPS
  obtain ⟨Hd, hHd, hHdv, α₀, hα₀, hlow⟩ := exists_spaceNameH hhN
  obtain ⟨Xd, hXd, hXdv, -⟩ := exists_ipsXNameH hG hh hHd hHdv (α := α₀) (E₀ := ∅)
    (fix_le_sym_of_lowFix_le hlow le_rfl)
  have hXdv' : hval S G (⟨Xd, hXd.1⟩ : S).1 = ipsX h := hXdv
  obtain ⟨horth, hspan⟩ := hs_onb_completion hS hG hh hσ (Xd := ⟨Xd, hXd.1⟩) hXd.2.1 hXd.2.2
    hα₀ hHd hHdv hXdv' hlow
  have hmem := uGB_mem hS hG hh (Xd := ⟨Xd, hXd.1⟩) hXd.2.1 hXd.2.2 hα₀
  exact ⟨uGB hh ⟨Xd, hXd.1⟩ α₀, hmem,
    isONBN_of_completion hh hmem (uGB_subset hh ⟨Xd, hXd.1⟩ α₀) horth hspan⟩

end OnbCohen.HS
