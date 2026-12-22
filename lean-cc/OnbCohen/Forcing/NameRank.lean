import OnbCohen.Forcing.Names

/-!
# The intrinsic rank of a name

Push 18 (audit O10, `stage3-design.md` §12 item 3). The von Neumann rank `ZFSet.rank σ` of a
name counts the codes of its conditions, so it need not be invariant under the action of the
symmetry group on names. This file defines an **intrinsic name rank** that ignores conditions:

* `skel σ = {skel τ : (τ, p) ∈ σ}` (the *skeleton* of `σ`: all conditions forgotten, non-pair
  elements ignored), by recursion on `ZFSet.mem_wf.transGen`;
* `nrk σ = ZFSet.rank (skel σ)`, so that `nrk σ = sup {nrk τ + 1 : (τ, p) ∈ σ}` (`nrk_eq`).

## Main results

* `nrk_lt_of_pair_mem`: `(τ, p) ∈ σ → nrk τ < nrk σ`; `nrk_le_iff`.
* `skel_nameMap`, **`nrk_actName`**: `nrk (π • σ) = nrk σ` for every `π` and every set `σ`
  (any forcing data).
-/

namespace OnbCohen.Forcing

/-- The skeleton `skel σ = {skel τ : (τ, p) ∈ σ}` of `σ`: the conditions are forgotten and the
non-pair elements of `σ` are ignored. -/
noncomputable def skel : ZFSet.{0} → ZFSet.{0} :=
  ZFSet.mem_wf.transGen.fix fun σ ih ↦
    ZFSet.range fun q : PairIdx σ ↦ ih q.1.1.1 (transGen_of_pair_mem q.2)

theorem skel_eq (σ : ZFSet.{0}) : skel σ = ZFSet.range fun q : PairIdx σ ↦ skel q.1.1.1 :=
  WellFounded.fix_eq ZFSet.mem_wf.transGen _ σ

theorem mem_skel {σ x : ZFSet.{0}} : x ∈ skel σ ↔ ∃ τ p, ZFSet.pair τ p ∈ σ ∧ x = skel τ := by
  rw [skel_eq, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨τ, p⟩, h⟩, rfl⟩
    exact ⟨τ.1, p.1, h, rfl⟩
  · rintro ⟨τ, p, h, rfl⟩
    exact ⟨⟨⟨⟨τ, fst_mem_of_pair_mem h⟩, ⟨p, snd_mem_of_pair_mem h⟩⟩, h⟩, rfl⟩

/-- Mapping the conditions does not change the skeleton. -/
theorem skel_nameMap (f : ZFSet.{0} → ZFSet.{0}) (σ : ZFSet.{0}) :
    skel (nameMap f σ) = skel σ := by
  induction σ using transGen_induction
  rename_i σ ih
  ext x
  rw [mem_skel, mem_skel]
  constructor
  · rintro ⟨a, b, h, rfl⟩
    obtain ⟨τ, p, hτ, rfl, rfl⟩ := (pair_mem_nameMap f σ a b).1 h
    exact ⟨τ, p, hτ, ih τ (transGen_of_pair_mem hτ)⟩
  · rintro ⟨τ, p, hτ, rfl⟩
    exact ⟨nameMap f τ, f p, (pair_mem_nameMap f σ _ _).2 ⟨τ, p, hτ, rfl, rfl⟩,
      (ih τ (transGen_of_pair_mem hτ)).symm⟩

/-- **The intrinsic name rank** `nrk σ = rank (skel σ) = sup {nrk τ + 1 : (τ, p) ∈ σ}`
(conditions ignored). -/
noncomputable def nrk (σ : ZFSet.{0}) : Ordinal.{0} := ZFSet.rank (skel σ)

/-- `nrk σ = sup {nrk τ + 1 : (τ, p) ∈ σ}`. -/
theorem nrk_eq (σ : ZFSet.{0}) : nrk σ = ⨆ q : PairIdx σ, Order.succ (nrk q.1.1.1) := by
  rw [nrk, skel_eq, ZFSet.rank_range]
  rfl

/-- **The name rank drops along pairs**: `(τ, p) ∈ σ → nrk τ < nrk σ`. -/
theorem nrk_lt_of_pair_mem {σ τ p : ZFSet.{0}} (h : ZFSet.pair τ p ∈ σ) : nrk τ < nrk σ :=
  ZFSet.rank_lt_of_mem (mem_skel.2 ⟨τ, p, h, rfl⟩)

/-- `nrk σ ≤ o` iff `nrk τ < o` for every pair `(τ, p) ∈ σ`. -/
theorem nrk_le_iff {σ : ZFSet.{0}} {o : Ordinal.{0}} :
    nrk σ ≤ o ↔ ∀ τ p, ZFSet.pair τ p ∈ σ → nrk τ < o := by
  rw [nrk, ZFSet.rank_le_iff]
  constructor
  · intro h τ p hτ
    exact h (mem_skel.2 ⟨τ, p, hτ, rfl⟩)
  · intro h x hx
    obtain ⟨τ, p, hτ, rfl⟩ := mem_skel.1 hx
    exact h τ p hτ

namespace SymForcingData

variable {𝒢 : Type} [Group 𝒢] (D : SymForcingData 𝒢)

/-- **The name rank is invariant under the action**: `nrk (π • σ) = nrk σ`. -/
@[simp]
theorem nrk_actName (π : 𝒢) (σ : ZFSet.{0}) : nrk (D.actName π σ) = nrk σ := by
  rw [nrk, nrk, actName, skel_nameMap]

end SymForcingData

end OnbCohen.Forcing
