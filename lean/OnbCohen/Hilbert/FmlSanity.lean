import OnbCohen.Hilbert.FmlTranslate

/-!
# Sanity checks for the `Fml` translation (Stage 4, Push 25)

On the 1-dimensional space `ℂ^N` (`cpxIPS`, Push 23) with unit vector `b = cpxCut 1`, inside
`Vω2 = ⋃ₙ powTower n` (transitive and closed under `insert`, as `realize_trF` needs, and containing
all five parameter sets), with one set parameter `L = {b}`:

* `sanity_fml_pos`: `x ∈ hullQ S₀ ∧ ∃ n, ‖x − x‖ < 1/(n+1)` at `x = b` **is** realized by its
  translation (`trStd`), exercising `memHullQ` (the chain construction), `exNat` and `distLt`;
* `sanity_fml_neg`: `(2 + 0 i) • x = x` at `x = b` is **not** realized (`b ≠ 0`), exercising `smul`
  (the `gqPar` lookup).

The facts are proved on the Lean side (`Fml.Holds` in the completion) and transferred by
`realize_trStd`, so they check that the decoding lemma is usable end to end.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen OnbCohen

/-- `V_{ω·2} = ⋃ₙ powTower n`. -/
noncomputable def vOmega2 : ZFSet.{0} :=
  ZFSet.sUnion (ZFSet.range powTower)

theorem mem_vOmega2 {z : ZFSet.{0}} : z ∈ vOmega2 ↔ ∃ n, z ∈ powTower n := by
  simp only [vOmega2, ZFSet.mem_sUnion, ZFSet.mem_range]
  constructor
  · rintro ⟨_, ⟨n, rfl⟩, hz⟩; exact ⟨n, hz⟩
  · rintro ⟨n, hz⟩; exact ⟨_, ⟨n, rfl⟩, hz⟩

theorem isTransitive_vOmega2 : vOmega2.IsTransitive := by
  intro x hx y hy
  obtain ⟨n, hn⟩ := mem_vOmega2.1 hx
  exact mem_vOmega2.2 ⟨n, (isTransitive_powTower n).mem_trans hy hn⟩

theorem insertClosed_vOmega2 : InsertClosed vOmega2 := by
  intro x hx y hy
  obtain ⟨n, hn⟩ := mem_vOmega2.1 hx
  obtain ⟨k, hk⟩ := mem_vOmega2.1 hy
  refine mem_vOmega2.2 ⟨max n k + 1, ?_⟩
  rw [powTower, ZFSet.mem_powerset]
  intro z hz
  rcases ZFSet.mem_insert_iff.1 hz with rfl | hz
  · exact powTower_mono (le_max_left n k) hn
  · exact (isTransitive_powTower _).mem_trans hz (powTower_mono (le_max_right n k) hk)

private theorem set_mem_vOmega2 {A : ZFSet.{0}} {n : ℕ} (hA : A ⊆ powTower n) : A ∈ vOmega2 :=
  mem_vOmega2.2 ⟨n + 1, ZFSet.mem_powerset.2 hA⟩

private theorem natZ_mem_powTower (k : ℕ) : natZ k ∈ powTower 0 :=
  mem_omega_iff.2 ⟨k, rfl⟩

private theorem cpxRatCut_mem_powTower7 (a b : ℚ) : cpxRatCut a b ∈ powTower 7 := by
  rw [cpxRatCut_eq_cpxCut]; exact cpxCut_mem_powTower7 _

theorem fmlParamsIn_vOmega2 : FmlParamsIn vOmega2 := by
  intro z hz
  simp only [FmlParams, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · exact mem_vOmega2.2 ⟨1, ZFSet.mem_powerset.2 fun _ h ↦ h⟩
  · refine set_mem_vOmega2 (n := 6) fun y hy ↦ ?_
    obtain ⟨⟨⟨k, t⟩, _⟩, rfl⟩ := ZFSet.mem_range.1 hy
    exact pair_mem_powTower (powTower_mono (by omega) (natZ_mem_powTower k))
      (ratZ_mem_powTower4 t)
  · refine set_mem_vOmega2 (n := 8) fun y hy ↦ ?_
    obtain ⟨⟨⟨k, u, t⟩, _⟩, rfl⟩ := ZFSet.mem_range.1 hy
    exact pair_mem_powTower (pair_mem_powTower (powTower_mono (by omega) (natZ_mem_powTower k))
      (ratZ_mem_powTower4 u)) (powTower_mono (by omega) (ratZ_mem_powTower4 t))
  · refine set_mem_vOmega2 (n := 9) fun y hy ↦ ?_
    obtain ⟨⟨a, b⟩, rfl⟩ := ZFSet.mem_range.1 hy
    exact pair_mem_powTower (powTower_mono (by omega) (natZ_mem_powTower _))
      (cpxRatCut_mem_powTower7 a b)
  · refine set_mem_vOmega2 (n := 9) fun y hy ↦ ?_
    obtain ⟨k, rfl⟩ := ZFSet.mem_range.1 hy
    exact pair_mem_powTower (powTower_mono (by omega) (natZ_mem_powTower _))
      (cpxRatCut_mem_powTower7 _ _)

private theorem hAll_vOmega2 (z : ℂ) : cpxCut z ∈ vOmega2 :=
  mem_vOmega2.2 ⟨7, cpxCut_mem_powTower7 z⟩

private theorem cpxIPS_mem_vOmega2 : cpxIPS vOmega2 ∈ vOmega2 := by
  have hCN7 : CN vOmega2 ⊆ powTower 7 := CN_subset_powTower7 _
  have hCN : CN vOmega2 ∈ powTower 12 :=
    powTower_mono (m := 8) (by omega) (ZFSet.mem_powerset.2 hCN7)
  have hprod11 : ZFSet.prod (ZFSet.prod (CN vOmega2) (CN vOmega2)) (CN vOmega2) ⊆ powTower 11 :=
    prod_subset_powTower (prod_subset_powTower hCN7 hCN7)
      (fun _ hz ↦ powTower_mono (m := 7) (by omega) (hCN7 hz))
  have hg : ∀ {A : ZFSet.{0}}, A ⊆ ZFSet.prod (ZFSet.prod (CN vOmega2) (CN vOmega2))
      (CN vOmega2) → A ∈ powTower 12 := fun hA ↦ ZFSet.mem_powerset.2 fun _ hz ↦ hprod11 (hA hz)
  have hadd : cpxAdd vOmega2 ∈ powTower 12 := hg fun _ hz ↦ (ZFSet.mem_sep.1 hz).1
  have hsmul : cpxSmul vOmega2 ∈ powTower 12 := hg fun _ hz ↦ (ZFSet.mem_sep.1 hz).1
  have hip : cpxIp vOmega2 ∈ powTower 12 := hg fun _ hz ↦ (ZFSet.mem_sep.1 hz).1
  refine mem_vOmega2.2 ⟨18, ?_⟩
  exact pair_mem_powTower (powTower_mono (by omega) hCN)
    (pair_mem_powTower (powTower_mono (by omega) hadd) (pair_mem_powTower hsmul hip))

private theorem hh_vOmega2 : IsIPS vOmega2 (cpxIPS vOmega2) :=
  isIPS_cpxIPS isTransitive_vOmega2 hAll_vOmega2 cpxIPS_mem_vOmega2

private theorem b_mem : cpxCut 1 ∈ ipsX (cpxIPS vOmega2) := by
  simpa [cpxIPS] using cpxCut_mem_CN isTransitive_vOmega2 hAll_vOmega2 1

private theorem norm_embed_b : ‖embed hh_vOmega2 ⟨cpxCut 1, b_mem⟩‖ = 1 := by
  have hONB := isONBN_cpxIPS isTransitive_vOmega2 hAll_vOmega2
    (mem_vOmega2.2 ⟨8, singleton_mem_powTower (cpxCut_mem_powTower7 1)⟩)
  have h1 := hONB.orthonormal _ (ZFSet.mem_singleton.2 rfl) _ (ZFSet.mem_singleton.2 rfl)
  simp only [↓reduceIte] at h1
  have hsq : ‖embed hh_vOmega2 ⟨cpxCut 1, b_mem⟩‖ ^ 2 = 1 := by
    rw [norm_embed_sq hh_vOmega2 ⟨cpxCut 1, b_mem⟩, h1]; simp
  nlinarith [norm_nonneg (embed hh_vOmega2 ⟨cpxCut 1, b_mem⟩)]

/-- The standard assignment `[h, ω, distPar, shiftPar, gqPar, invPar, {b}, b]`. -/
private noncomputable def sanityArgs : Fin (6 + 1 + 0 + 0 + 1) → {x // x ∈ vOmega2} :=
  have hP := fmlParamsIn_vOmega2
  ![⟨_, cpxIPS_mem_vOmega2⟩, ⟨ZFSet.omega, hP _ (by simp [FmlParams])⟩,
    ⟨distPar, hP _ (by simp [FmlParams])⟩, ⟨shiftPar, hP _ (by simp [FmlParams])⟩,
    ⟨gqPar, hP _ (by simp [FmlParams])⟩, ⟨invPar, hP _ (by simp [FmlParams])⟩,
    ⟨{cpxCut 1}, mem_vOmega2.2 ⟨8, singleton_mem_powTower (cpxCut_mem_powTower7 1)⟩⟩,
    ⟨cpxCut 1, hAll_vOmega2 1⟩]

private theorem realize_sanity (φ : Fml 0 (0 + 1) 1) :
    (letI := setStr vOmega2; (trStd φ).Realize default sanityArgs) ↔
      φ.Holds (Set.range (embed hh_vOmega2)) ![]
        (Fin.cons (embed hh_vOmega2 ⟨cpxCut 1, b_mem⟩) (embed hh_vOmega2 ∘ Fin.elim0))
        (svalOf hh_vOmega2 ![{cpxCut 1}]) :=
  realize_trStd isTransitive_vOmega2 hh_vOmega2 insertClosed_vOmega2 φ sanityArgs ![]
    Fin.elim0 ⟨cpxCut 1, b_mem⟩ ![{cpxCut 1}] rfl rfl rfl rfl rfl rfl
    (fun j ↦ by refine Fin.cases ?_ (fun k ↦ k.elim0) j; rfl) (fun k ↦ k.elim0)
    (fun i ↦ i.elim0) rfl

/-- **Sanity (true):** `x ∈ hullQ S₀ ∧ ∃ n, ‖x - x‖ < 1/(n+1)` at `x = b`, `S₀ = j '' {b}`. -/
theorem sanity_fml_pos :
    letI := setStr vOmega2
    (trStd (.and (.memHullQ 0 0) (.exNat (.distLt 0 0 0)) : Fml 0 (0 + 1) 1)).Realize
      default sanityArgs := by
  rw [realize_sanity]
  refine ⟨⟨1, fun _ ↦ 1, fun _ ↦ embed hh_vOmega2 ⟨cpxCut 1, b_mem⟩, fun _ ↦ zero_le_one,
    by simp, fun _ ↦ ⟨⟨cpxCut 1, b_mem⟩,
      (show cpxCut 1 ∈ ({cpxCut 1} : ZFSet.{0}) from ZFSet.mem_singleton.2 rfl), rfl⟩,
    by simp⟩, 0, ?_⟩
  simp [Fml.Holds]

/-- **Sanity (false):** `(2 + 0 i) • x = x` fails at `x = b`, since `j b ≠ 0`. -/
theorem sanity_fml_neg :
    letI := setStr vOmega2
    ¬ (trStd (.smul 2 0 0 0 : Fml 0 (0 + 1) 1)).Realize default sanityArgs := by
  rw [realize_sanity]
  simp only [Fml.Holds, Fin.cons_zero]
  intro h2
  have hne : embed hh_vOmega2 ⟨cpxCut 1, b_mem⟩ ≠ 0 := by
    intro h0; have := norm_embed_b; rw [h0, norm_zero] at this; exact zero_ne_one this
  have : ((2 : ℚ) : ℂ) + ((0 : ℚ) : ℂ) * Complex.I = 1 := by
    have h3 : (((2 : ℚ) : ℂ) + ((0 : ℚ) : ℂ) * Complex.I - 1) •
        embed hh_vOmega2 ⟨cpxCut 1, b_mem⟩ = 0 := by
      rw [sub_smul, one_smul, h2, sub_self]
    rcases smul_eq_zero.1 h3 with h2 | h2
    · exact sub_eq_zero.1 h2
    · exact absurd h2 hne
  norm_num at this

end OnbCohen.Hilbert
