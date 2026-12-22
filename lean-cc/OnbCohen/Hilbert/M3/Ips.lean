import OnbCohen.Hilbert.M3.IpsClauses

/-!
# The M3 inner product space formula

The formula first unpacks the space tuple, then checks the operation graphs and laws.
The two laws referring to zero use any left additive identity. Existence and commutativity
identify that identity with the externally chosen `vzero`.
-/

open FirstOrder Language ZFSet
open OnbCohen.Forcing OnbCohen.Cohen

namespace OnbCohen.Hilbert

variable {N : ZFSet.{0}}

/-- In variables `(w, X, A, M, I)`, all three operation graphs have their intended domains
and ranges. -/
@[irreducible]
def ipsGraphsBF : Lset.BoundedFormula Empty 5 :=
  (atSlots addGraphBF ![0, 1, 2] ⊓ atSlots smulGraphBF ![0, 1, 3]) ⊓ atSlots ipGraphBF ![0, 1, 4]

/-- Meaning of the conjunction of the three graph clauses. -/
theorem defByOn_ipsGraphsBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega) ipsGraphsBF fun v ↦ IpsGraphs N v := by
  rw [ipsGraphsBF]
  have ha := (defByOn_addGraphBF hN).substW (![0, 1, 2] : Fin 3 → Fin 5)
  have hm := (defByOn_smulGraphBF hN hω hI).substW (![0, 1, 3] : Fin 3 → Fin 5)
  have hi := (defByOn_ipGraphBF hN hω hI).substW (![0, 1, 4] : Fin 3 → Fin 5)
  exact ((ha.and hm).and hi).of_iff fun _ _ _ ↦
    ⟨fun ⟨⟨ha, hm⟩, hi⟩ ↦ ⟨ha, hm, hi⟩, fun hg ↦ ⟨⟨hg.add, hg.smul⟩, hg.ip⟩⟩

/-- In variables `(w, h)`, introduce the four components of `h` for a body in variables
`(w, X, A, M, I)`. -/
@[irreducible]
def ipsPartsBF (φ : Lset.BoundedFormula Empty 5) : Lset.BoundedFormula Empty 2 :=
  pairPartsBF 1 (pairPartsBF 0 (pairPartsBF 0 (atSlots φ ![6, 5, 3, 1, 0])))

/-- Meaning of the nested pair binder for a packed space tuple. -/
theorem defByOn_ipsPartsBF (hN : N.IsTransitive) {φ : Lset.BoundedFormula Empty 5}
    {R : (Fin 5 → ZFSet.{0}) → Prop}
    (hφ : DefByOn N (fun v ↦ v 0 = ZFSet.omega) φ R) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega) (ipsPartsBF φ) fun v ↦
      ∃ X A M I, v 1 = packIPS X A M I ∧ R ![v 0, X, A, M, I] := by
  rw [ipsPartsBF]
  have hb := hφ.substW (![6, 5, 3, 1, 0] : Fin 5 → Fin 8)
  have hi := defByOn_pairPartsBF hN (0 : Fin 6) (C := fun v ↦ v 4 = ZFSet.omega) hb
  have hm := defByOn_pairPartsBF hN (0 : Fin 4) (C := fun v ↦ v 2 = ZFSet.omega) hi
  have ht := defByOn_pairPartsBF hN (1 : Fin 2) (C := fun v ↦ v 0 = ZFSet.omega) hm
  refine ht.of_iff fun v _ _ ↦ ?_
  have hslots (X t A u M I : ZFSet.{0}) :
      (fun j : Fin 5 ↦
        (Matrix.vecCons I (Matrix.vecCons M (Matrix.vecCons u (Matrix.vecCons A
          (Matrix.vecCons t (Matrix.vecCons X v)))))) (![6, 5, 3, 1, 0] j)) =
        ![v 0, X, A, M, I] := by
    funext j
    fin_cases j <;> rfl
  constructor
  · rintro ⟨X, t, ht, A, u, hu, M, I, hi, hr⟩
    change t = ZFSet.pair A u at hu
    change u = ZFSet.pair M I at hi
    refine ⟨X, A, M, I, ?_, ?_⟩
    · rw [ht, hu, hi, packIPS]
    · change R _ at hr
      rw [hslots X t A u M I] at hr
      exact hr
  · rintro ⟨X, A, M, I, htuple, hr⟩
    refine ⟨X, ZFSet.pair A (ZFSet.pair M I), htuple, A, ZFSet.pair M I,
      rfl, M, I, rfl, ?_⟩
    rwa [hslots X (ZFSet.pair A (ZFSet.pair M I)) A (ZFSet.pair M I) M I]

/-- In variables `(w, h)`, the tuple `h` is a coded inner product space. -/
@[irreducible]
def isIPSBF : Lset.BoundedFormula Empty 2 :=
  ipsPartsBF (ipsGraphsBF ⊓ ipsLawsBF)

private theorem isIPS_of_ipsClauses {v : Fin 5 → ZFSet.{0}}
    (hG : HasGaussRat N) (hmem : packIPS (v 1) (v 2) (v 3) (v 4) ∈ N)
    (graphs : IpsGraphs N v) (laws : IpsLaws N v) :
    IsIPS N (packIPS (v 1) (v 2) (v 3) (v 4)) := by
  let h := packIPS (v 1) (v 2) (v 3) (v 4)
  have hz : IsZeroVec h (vzero h) := by
    classical
    have hex : ∃ z, IsZeroVec h z := laws.exists_zero
    rw [vzero, dite_eq_left hex]
    exact hex.choose_spec
  change IsIPS N h
  refine
    { mem_N := hmem
      is_tuple := by simp only [h, ipsX_packIPS, ipsAdd_packIPS, ipsSmul_packIPS, ipsIp_packIPS]
      has_gaussRat := hG
      add_fun := ?_
      add_sub := ?_
      smul_fun := ?_
      smul_sub := ?_
      ip_fun := ?_
      ip_sub := ?_
      exists_zero := laws.exists_zero
      add_comm := laws.add_comm
      add_assoc := laws.add_assoc
      exists_neg := ?_
      one_smul := laws.one_smul
      mul_smul := laws.mul_smul
      add_smul := laws.add_smul
      smul_add := laws.smul_add
      ip_conj_symm := laws.ip_conj_symm
      ip_add_right := laws.ip_add_right
      ip_smul_right := laws.ip_smul_right
      ip_self_nonneg := laws.ip_self_nonneg
      ip_self_eq_zero := ?_ }
  · simpa only [h, ipsX_packIPS, ipsAdd_packIPS] using graphs.add.1
  · simpa only [h, ipsX_packIPS, ipsAdd_packIPS] using graphs.add.2
  · simpa only [h, ipsX_packIPS, ipsSmul_packIPS] using graphs.smul.1
  · simpa only [h, ipsX_packIPS, ipsSmul_packIPS] using graphs.smul.2
  · simpa only [h, ipsX_packIPS, ipsIp_packIPS] using graphs.ip.1
  · simpa only [h, ipsX_packIPS, ipsIp_packIPS] using graphs.ip.2
  · intro x hx
    obtain ⟨y, hy, hneg⟩ := laws.exists_neg x hx
    exact ⟨y, hy, hneg _ hz⟩
  · intro x hx hip
    exact laws.ip_self_eq_zero x hx hip _ hz

private theorem ipsClauses_of_isIPS {v : Fin 5 → ZFSet.{0}}
    (hh : IsIPS N (packIPS (v 1) (v 2) (v 3) (v 4))) :
    IpsGraphs N v ∧ IpsLaws N v := by
  have ha := And.intro hh.add_fun hh.add_sub
  have hm := And.intro hh.smul_fun hh.smul_sub
  have hi := And.intro hh.ip_fun hh.ip_sub
  have hg : IpsGraphs N v :=
    ⟨by simpa only [ipsX_packIPS, ipsAdd_packIPS] using ha,
      by simpa only [ipsX_packIPS, ipsSmul_packIPS] using hm,
      by simpa only [ipsX_packIPS, ipsIp_packIPS] using hi⟩
  refine ⟨hg,
    { exists_zero := hh.exists_zero
      add_comm := hh.add_comm
      add_assoc := hh.add_assoc
      exists_neg := ?_
      one_smul := hh.one_smul
      mul_smul := hh.mul_smul
      add_smul := hh.add_smul
      smul_add := hh.smul_add
      ip_conj_symm := hh.ip_conj_symm
      ip_add_right := hh.ip_add_right
      ip_smul_right := hh.ip_smul_right
      ip_self_nonneg := hh.ip_self_nonneg
      ip_self_eq_zero := ?_ }⟩
  · intro x hx
    obtain ⟨y, hy, hneg⟩ := hh.exists_neg x hx
    exact ⟨y, hy, fun z hz ↦ hneg.trans (hh.eq_vzero_of_isZeroVec hz).symm⟩
  · intro x hx hip z hz
    exact (hh.ip_self_eq_zero x hx hip).trans (hh.eq_vzero_of_isZeroVec hz).symm

/-- Meaning of the whole inner product space conjunction under the omega guard. -/
theorem defByOn_isIPSBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N)
    (hG : HasGaussRat N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega) isIPSBF fun v ↦ IsIPS N (v 1) := by
  rw [isIPSBF]
  have hb := (defByOn_ipsGraphsBF hN hω hI).and_of (defByOn_ipsLawsBF hN hω hI)
  refine (defByOn_ipsPartsBF hN hb).of_iff fun v hv _ ↦ ?_
  constructor
  · rintro ⟨X, A, M, I, hpack, hg, hl⟩
    have hmem : packIPS X A M I ∈ N := hpack ▸ hv 1
    rw [hpack]
    exact isIPS_of_ipsClauses hG (v := ![v 0, X, A, M, I]) hmem hg hl
  · intro hh
    refine ⟨ipsX (v 1), ipsAdd (v 1), ipsSmul (v 1), ipsIp (v 1), hh.is_tuple, ?_⟩
    apply ipsClauses_of_isIPS
    exact hh.is_tuple ▸ hh

end OnbCohen.Hilbert
