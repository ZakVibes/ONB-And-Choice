import OnbCohen.Hilbert.Builders

/-!
# Deep `Lset` formulas for linear combinations and `Stmt` atoms (Stage 4, Push 24)

Built on top of `OnbCohen.Hilbert.Builders`, this file defines the deep `Lset`-formulas for
finite `N`-linear combinations (`linCombEqBF`) and the atomic `Stmt` constructors (`orthBF`,
`reIpGtBF`, `normCombLtPosBF`), together with their realization lemmas in `setStr N` for an
arbitrary transitive `N : ZFSet.{0}` with `IsIPS N h`.

## Main definitions
* `linCombEqBF k : Lset.BoundedFormula Empty (2 * k + 2)`:
  `s = linCombN h [(c₀, x₀), …, (c_{k-1}, x_{k-1})]`.
* `orthBF : Lset.BoundedFormula Empty 4`: `x ∈ ipsX h ∧ ∀ y ∈ L ∩ ipsX h, c₀ = vip h y x`.
* `reIpGtBF : Lset.BoundedFormula Empty 4`: `x, y ∈ ipsX h ∧ ratZ c ∈ fstZ (vip h x y)`.
* `normCombLtPosBF k : Lset.BoundedFormula Empty (2 * k + 2)`: all `xᵢ ∈ ipsX h` and the decoded
  squared norm of `linCombN h [(cᵢ, xᵢ)]` is `< q` (via `∃ t ∈ ratCut q, t ∉ fstZ (vip h s s)`,
  audit O12 amendment A7).

## Main results
* `realize_linCombEqBF`: realization of `linCombEqBF k` in `setStr N`.
* `realize_normCombLtPosBF`: realization of `normCombLtPosBF k` in `setStr N`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen

/-! ### `Fin.snoc` indexing helpers -/

private lemma snoc_lt {α : Type*} {n m : ℕ} (xs : Fin n → α) (y : α)
    (hm : m < n) (h : m < n + 1 := by omega) :
    Fin.snoc (α := fun _ ↦ α) xs y ⟨m, h⟩ = xs ⟨m, hm⟩ := by
  simp [Fin.snoc, hm]

private lemma snoc_eq_last {α : Type*} {n m : ℕ} (xs : Fin n → α) (y : α)
    (hm : m = n) (h : m < n + 1 := by omega) :
    Fin.snoc (α := fun _ ↦ α) xs y ⟨m, h⟩ = y := by
  subst hm; simp [Fin.snoc]

private lemma fin_mk_congr {α : Type*} {n : ℕ} (f : Fin n → α) {a b : ℕ}
    (ha : a < n) (hb : b < n) (h : a = b) : f ⟨a, ha⟩ = f ⟨b, hb⟩ := by
  subst h; rfl

/-! ### Finite linear-combination formula `linCombEqBF` -/

/-- Index map embedding `linCombEqBF k` into `linCombEqBF (k + 1)` under `∃' ∃'`. -/
def linCombTailIdx (k : ℕ) : Fin (2 * k + 2) → Fin (2 * k + 6) := fun j ↦
  if j.1 = 0 then ⟨0, by omega⟩
  else if j.1 ≤ k then ⟨j.1 + 1, by omega⟩
  else if j.1 ≤ 2 * k then ⟨j.1 + 2, by omega⟩
  else ⟨2 * k + 5, by omega⟩

/-- `s = linCombN h [(c₀, x₀), …, (c_{k-1}, x_{k-1})]` in `2 * k + 2` variables:
* `&0 = h`,
* `&(1 + i) = cᵢ` (`i : Fin k`),
* `&(1 + k + i) = xᵢ` (`i : Fin k`),
* `&(2 * k + 1) = s`.

Empty sum (`k = 0`) is `isZeroVecBF` (`s = vzero h`); inductive step existentially quantifies
`u = vsmul h c₀ x₀` and `r = linCombN h rest` and asserts `s = vadd h u r`. -/
def linCombEqBF : (k : ℕ) → Lset.BoundedFormula Empty (2 * k + 2)
  | 0 => isZeroVecBF
  | k + 1 =>
    ∃' ∃' (
      reindex vsmulEqBF
        ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨k + 2, by omega⟩, ⟨2 * k + 4, by omega⟩] ⊓
      reindex (linCombEqBF k) (linCombTailIdx k) ⊓
      reindex vaddEqBF
        ![⟨0, by omega⟩, ⟨2 * k + 4, by omega⟩, ⟨2 * k + 5, by omega⟩, ⟨2 * k + 3, by omega⟩])

theorem realize_linCombEqBF {N h : ZFSet.{0}} (hN : N.IsTransitive) (hh : IsIPS N h) :
    ∀ (k : ℕ) (xs : Fin (2 * k + 2) → {x // x ∈ N}),
      (xs ⟨0, by omega⟩).1 = h →
      (∀ i : Fin k, (xs ⟨1 + i.1, by omega⟩).1 ∈ CN N) →
      (∀ i : Fin k, (xs ⟨1 + k + i.1, by omega⟩).1 ∈ ipsX h) →
      ((letI := setStr N; (linCombEqBF k).Realize default xs) ↔
        (xs ⟨2 * k + 1, by omega⟩).1 =
          linCombN h (List.ofFn fun i : Fin k ↦
            ((xs ⟨1 + i.1, by omega⟩).1, (xs ⟨1 + k + i.1, by omega⟩).1)))
  | 0, xs, h0, _, _ => by
    let := setStr N
    simpa [linCombEqBF, linCombN] using realize_isZeroVecBF hN hh xs h0
  | k + 1, xs, h0, hc, hx => by
    let := setStr N
    simp only [linCombEqBF, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex]
    let tailList : List (ZFSet.{0} × ZFSet.{0}) :=
      List.ofFn fun i : Fin k ↦
        ((xs ⟨1 + i.succ.1, by omega⟩).1, (xs ⟨1 + (k + 1) + i.succ.1, by omega⟩).1)
    have htail_mem : ∀ p ∈ tailList, p.1 ∈ CN N ∧ p.2 ∈ ipsX h := by
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
      exact ⟨hc i.succ, hx i.succ⟩
    have hofFn :
        (List.ofFn fun i : Fin (k + 1) ↦
          ((xs ⟨1 + i.1, by omega⟩).1, (xs ⟨1 + (k + 1) + i.1, by omega⟩).1)) =
        ((xs ⟨1, by omega⟩).1, (xs ⟨k + 2, by omega⟩).1) :: tailList := by
      rw [List.ofFn_succ]
      congr 1
      exact Prod.ext
        (congrArg Subtype.val (fin_mk_congr xs _ _ (by simp)))
        (congrArg Subtype.val (fin_mk_congr xs _ _ (by simp; omega)))
    rw [hofFn, linCombN]
    have hhc0 : (xs ⟨1, by omega⟩).1 ∈ CN N := by
      have h1 := hc 0
      rwa [fin_mk_congr xs (by omega) (by omega) (show 1 + (0 : Fin (k + 1)).1 = 1 by simp)] at h1
    have hhx0 : (xs ⟨k + 2, by omega⟩).1 ∈ ipsX h := by
      have h1 := hx 0
      rwa [fin_mk_congr xs (by omega) (by omega)
        (show 1 + (k + 1) + (0 : Fin (k + 1)).1 = k + 2 by simp; omega)] at h1
    have hstep : ∀ (u r : {x // x ∈ N}),
        let ws : Fin (2 * k + 6) → {x // x ∈ N} := Fin.snoc (Fin.snoc xs u) r
        (vsmulEqBF.Realize default
            (ws ∘ ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨k + 2, by omega⟩, ⟨2 * k + 4, by omega⟩]) ↔
          u.1 = vsmul h (xs ⟨1, by omega⟩).1 (xs ⟨k + 2, by omega⟩).1) ∧
        ((linCombEqBF k).Realize default (ws ∘ linCombTailIdx k) ↔
          r.1 = linCombN h tailList) := by
      intro u r
      set ws : Fin (2 * k + 6) → {x // x ∈ N} := Fin.snoc (Fin.snoc xs u) r
      have hws_lt : ∀ m (hm : m < 2 * k + 4), ws ⟨m, by omega⟩ = xs ⟨m, by omega⟩ := fun m hm ↦ by
        simp only [ws]
        rw [snoc_lt (Fin.snoc xs u) r (by omega : m < 2 * (k + 1) + 2 + 1),
          snoc_lt xs u (by omega : m < 2 * (k + 1) + 2)]
      have hws_u : ws ⟨2 * k + 4, by omega⟩ = u := by
        simp only [ws]
        rw [snoc_lt (Fin.snoc xs u) r (by omega : 2 * k + 4 < 2 * (k + 1) + 2 + 1),
          snoc_eq_last xs u (by omega)]
      have hws_r : ws ⟨2 * k + 5, by omega⟩ = r :=
        snoc_eq_last (Fin.snoc xs u) r (by omega)
      constructor
      · have hv := realize_vsmulEqBF hN hh
          (ws ∘ ![⟨0, by omega⟩, ⟨1, by omega⟩, ⟨k + 2, by omega⟩, ⟨2 * k + 4, by omega⟩])
          (by change (ws ⟨0, by omega⟩).1 = h; rw [hws_lt 0 (by omega)]; exact h0)
          (by change (ws ⟨1, by omega⟩).1 ∈ CN N; rw [hws_lt 1 (by omega)]; exact hhc0)
          (by change (ws ⟨k + 2, by omega⟩).1 ∈ ipsX h; rw [hws_lt (k + 2) (by omega)]; exact hhx0)
        change _ ↔ (ws ⟨2 * k + 4, by omega⟩).1 =
          vsmul h (ws ⟨1, by omega⟩).1 (ws ⟨k + 2, by omega⟩).1 at hv
        rw [hws_u, hws_lt 1 (by omega), hws_lt (k + 2) (by omega)] at hv
        exact hv
      · have hih := realize_linCombEqBF hN hh k (ws ∘ linCombTailIdx k)
          (by
            change (ws (linCombTailIdx k ⟨0, by omega⟩)).1 = h
            simp only [linCombTailIdx, ↓reduceIte]
            rw [hws_lt 0 (by omega)]; exact h0)
          (fun i ↦ by
            have h1 : ¬ (1 + i.1 = 0) := by omega
            have h2 : 1 + i.1 ≤ k := by omega
            change (ws (linCombTailIdx k ⟨1 + i.1, by omega⟩)).1 ∈ CN N
            simp only [linCombTailIdx, h1, h2, ↓reduceIte]
            rw [hws_lt (1 + i.1 + 1) (by omega)]
            have hi := hc i.succ
            rwa [fin_mk_congr xs (by omega) (by omega)
              (show 1 + i.succ.1 = 1 + i.1 + 1 by simp; omega)] at hi)
          (fun i ↦ by
            have h1 : ¬ (1 + k + i.1 = 0) := by omega
            have h2 : ¬ (1 + k + i.1 ≤ k) := by omega
            have h3 : 1 + k + i.1 ≤ 2 * k := by omega
            change (ws (linCombTailIdx k ⟨1 + k + i.1, by omega⟩)).1 ∈ ipsX h
            simp only [linCombTailIdx, h1, h2, h3, ↓reduceIte]
            rw [hws_lt (1 + k + i.1 + 2) (by omega)]
            have hi := hx i.succ
            rwa [fin_mk_congr xs (by omega) (by omega)
              (show 1 + (k + 1) + i.succ.1 = 1 + k + i.1 + 2 by simp; omega)] at hi)
        have hlast : (ws (linCombTailIdx k ⟨2 * k + 1, by omega⟩)).1 = r.1 := by
          have h1 : ¬ (2 * k + 1 = 0) := by omega
          have h2 : ¬ (2 * k + 1 ≤ k) := by omega
          have h3 : ¬ (2 * k + 1 ≤ 2 * k) := by omega
          simp only [linCombTailIdx, h1, h2, h3, ↓reduceIte]
          rw [hws_r]
        have hlist :
            (List.ofFn fun i : Fin k ↦
              ((ws (linCombTailIdx k ⟨1 + i.1, by omega⟩)).1,
               (ws (linCombTailIdx k ⟨1 + k + i.1, by omega⟩)).1)) = tailList := by
          refine congrArg List.ofFn (funext fun i ↦ Prod.ext ?_ ?_)
          · have a1 : ¬ (1 + i.1 = 0) := by omega
            have a2 : 1 + i.1 ≤ k := by omega
            simp only [linCombTailIdx, a1, a2, ↓reduceIte]
            rw [hws_lt (1 + i.1 + 1) (by omega)]
            exact congrArg Subtype.val (fin_mk_congr xs _ _ (by simp; omega))
          · have b1 : ¬ (1 + k + i.1 = 0) := by omega
            have b2 : ¬ (1 + k + i.1 ≤ k) := by omega
            have b3 : 1 + k + i.1 ≤ 2 * k := by omega
            simp only [linCombTailIdx, b1, b2, b3, ↓reduceIte]
            rw [hws_lt (1 + k + i.1 + 2) (by omega)]
            exact congrArg Subtype.val (fin_mk_congr xs _ _ (by simp; omega))
        simpa only [Function.comp_apply, hlast, hlist] using hih
    constructor
    · rintro ⟨u, r, ⟨hu_f, hr_f⟩, hadd_f⟩
      have hu : u.1 = vsmul h (xs ⟨1, by omega⟩).1 (xs ⟨k + 2, by omega⟩).1 :=
        (hstep u r).1.1 hu_f
      have hr : r.1 = linCombN h tailList := (hstep u r).2.1 hr_f
      have huX : u.1 ∈ ipsX h := hu ▸ hh.vsmul_mem hhc0 hhx0
      have hrX : r.1 ∈ ipsX h := hr ▸ linCombN_mem hh tailList htail_mem
      set ws : Fin (2 * k + 6) → {x // x ∈ N} := Fin.snoc (Fin.snoc xs u) r
      have hws_lt : ∀ m (hm : m < 2 * k + 4), ws ⟨m, by omega⟩ = xs ⟨m, by omega⟩ := fun m hm ↦ by
        simp only [ws]
        rw [snoc_lt (Fin.snoc xs u) r (by omega : m < 2 * (k + 1) + 2 + 1),
          snoc_lt xs u (by omega : m < 2 * (k + 1) + 2)]
      have hws_u : ws ⟨2 * k + 4, by omega⟩ = u := by
        simp only [ws]
        rw [snoc_lt (Fin.snoc xs u) r (by omega : 2 * k + 4 < 2 * (k + 1) + 2 + 1),
          snoc_eq_last xs u (by omega)]
      have hws_r : ws ⟨2 * k + 5, by omega⟩ = r := snoc_eq_last (Fin.snoc xs u) r (by omega)
      have hadd := (realize_vaddEqBF hN hh
        (ws ∘ ![⟨0, by omega⟩, ⟨2 * k + 4, by omega⟩, ⟨2 * k + 5, by omega⟩, ⟨2 * k + 3, by omega⟩])
        (by change (ws ⟨0, by omega⟩).1 = h; rw [hws_lt 0 (by omega)]; exact h0)
        (by change (ws ⟨2 * k + 4, by omega⟩).1 ∈ ipsX h; rw [hws_u]; exact huX)
        (by change (ws ⟨2 * k + 5, by omega⟩).1 ∈ ipsX h; rw [hws_r]; exact hrX)).1 hadd_f
      change (ws ⟨2 * k + 3, by omega⟩).1 =
        vadd h (ws ⟨2 * k + 4, by omega⟩).1 (ws ⟨2 * k + 5, by omega⟩).1 at hadd
      rw [hws_lt (2 * k + 3) (by omega), hws_u, hws_r, hu, hr] at hadd
      rwa [fin_mk_congr xs (by omega) (by omega) (show 2 * (k + 1) + 1 = 2 * k + 3 by omega)]
    · intro hseq
      let u : {x // x ∈ N} :=
        ⟨vsmul h (xs ⟨1, by omega⟩).1 (xs ⟨k + 2, by omega⟩).1,
          hh.mem_N_of_mem_ipsX hN (hh.vsmul_mem hhc0 hhx0)⟩
      let r : {x // x ∈ N} :=
        ⟨linCombN h tailList, hh.mem_N_of_mem_ipsX hN (linCombN_mem hh tailList htail_mem)⟩
      refine ⟨u, r, ⟨(hstep u r).1.2 rfl, (hstep u r).2.2 rfl⟩, ?_⟩
      set ws : Fin (2 * k + 6) → {x // x ∈ N} := Fin.snoc (Fin.snoc xs u) r
      have hws_lt : ∀ m (hm : m < 2 * k + 4), ws ⟨m, by omega⟩ = xs ⟨m, by omega⟩ := fun m hm ↦ by
        simp only [ws]
        rw [snoc_lt (Fin.snoc xs u) r (by omega : m < 2 * (k + 1) + 2 + 1),
          snoc_lt xs u (by omega : m < 2 * (k + 1) + 2)]
      have hws_u : ws ⟨2 * k + 4, by omega⟩ = u := by
        simp only [ws]
        rw [snoc_lt (Fin.snoc xs u) r (by omega : 2 * k + 4 < 2 * (k + 1) + 2 + 1),
          snoc_eq_last xs u (by omega)]
      have hws_r : ws ⟨2 * k + 5, by omega⟩ = r := snoc_eq_last (Fin.snoc xs u) r (by omega)
      rw [realize_vaddEqBF hN hh
        (ws ∘ ![⟨0, by omega⟩, ⟨2 * k + 4, by omega⟩, ⟨2 * k + 5, by omega⟩, ⟨2 * k + 3, by omega⟩])
        (by change (ws ⟨0, by omega⟩).1 = h; rw [hws_lt 0 (by omega)]; exact h0)
        (by change (ws ⟨2 * k + 4, by omega⟩).1 ∈ ipsX h; rw [hws_u]; exact hh.vsmul_mem hhc0 hhx0)
        (by change (ws ⟨2 * k + 5, by omega⟩).1 ∈ ipsX h; rw [hws_r];
            exact linCombN_mem hh tailList htail_mem)]
      change (ws ⟨2 * k + 3, by omega⟩).1 =
        vadd h (ws ⟨2 * k + 4, by omega⟩).1 (ws ⟨2 * k + 5, by omega⟩).1
      rw [hws_lt (2 * k + 3) (by omega), hws_u, hws_r]
      rwa [fin_mk_congr xs (by omega) (by omega)
        (show 2 * (k + 1) + 1 = 2 * k + 3 by omega)] at hseq

/-! ### Atomic `Stmt` formulas (`orthBF`, `reIpGtBF`, `normCombLtPosBF`) -/

/-- `orth x L` in variables `![h, c₀, x, L]` (with `c₀ = cpxRatCut 0 0`). -/
def orthBF : Lset.BoundedFormula Empty 4 :=
  reindex inXBF ![0, 2] ⊓
    ∀' ((Term.mem (bv Lset 4) (bv Lset 3) ⊓ reindex inXBF ![0, 4]) ⟹
      reindex vipEqBF ![0, 4, 2, 1])

/-- Realization of `orthBF` in `setStr N` (for `xs 0 = h` and `xs 1 = cpxRatCut 0 0`). -/
theorem realize_orthBF {N h : ZFSet.{0}} (hN : N.IsTransitive) (hh : IsIPS N h)
    (xs : Fin 4 → {u // u ∈ N}) (h0 : (xs 0).1 = h) (h1 : (xs 1).1 = cpxRatCut 0 0) :
    (letI := setStr N; orthBF.Realize default xs) ↔
      (xs 2).1 ∈ ipsX h ∧ ∀ y ∈ ipsX h, y ∈ (xs 3).1 → decIp h y (xs 2).1 = 0 := by
  let := setStr N
  have : SetStructure Lset {x // x ∈ N} (memN N) := Lset.setStructureOf _
  simp only [orthBF, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_reindex, Forcing.Term.realize_mem, bv,
    Term.realize_var, Sum.elim_inr, memN]
  have hx_iff : inXBF.Realize default (xs ∘ ![0, 2]) ↔ (xs 2).1 ∈ ipsX h :=
    realize_inXBF hN hh _ (by simpa using h0)
  rw [hx_iff]
  refine and_congr_right fun hx ↦ ?_
  constructor
  · intro hall y hyX hyL
    let yN : {u // u ∈ N} := ⟨y, hh.mem_N_of_mem_ipsX hN hyX⟩
    have hyIn : inXBF.Realize default (Fin.snoc xs yN ∘ ![0, 4]) := by
      rw [realize_inXBF hN hh _ (by simpa [Fin.snoc] using h0)]
      change y ∈ ipsX h; exact hyX
    have hvip := hall yN ⟨by change y ∈ (xs 3).1; exact hyL, hyIn⟩
    have heq := (realize_vipEqBF hN hh _ (by simpa [Fin.snoc] using h0)
      (by change y ∈ ipsX h; exact hyX) (by change (xs 2).1 ∈ ipsX h; exact hx)).1 hvip
    change (xs 1).1 = vip h y (xs 2).1 at heq
    rw [h1] at heq
    rw [decIp, ← heq, decC_cpxRatCut]; simp
  · intro horth yN ⟨hyL, hyIn⟩
    change yN.1 ∈ (xs 3).1 at hyL
    have hyX : yN.1 ∈ ipsX h := by
      simpa [Fin.snoc] using (realize_inXBF hN hh _ (by simpa [Fin.snoc] using h0)).1 hyIn
    rw [realize_vipEqBF hN hh _ (by simpa [Fin.snoc] using h0)
      (by change yN.1 ∈ ipsX h; exact hyX) (by change (xs 2).1 ∈ ipsX h; exact hx)]
    change (xs 1).1 = vip h yN.1 (xs 2).1
    rw [h1]
    have hip0 : decIp h yN.1 (xs 2).1 = 0 := horth yN.1 hyX hyL
    exact decC_injective (hh.has_gaussRat 0 0) (mem_CN.1 (hh.vip_mem hyX hx))
      (by
        simp only [decC_cpxRatCut, Rat.cast_zero, zero_mul, add_zero]
        exact hip0.symm)

/-- `reIpGt x y c` in variables `![h, ratZ c, x, y]`. -/
def reIpGtBF : Lset.BoundedFormula Empty 4 :=
  reindex inXBF ![0, 2] ⊓ reindex inXBF ![0, 3] ⊓
    ∃' (reindex vipEqBF ![0, 2, 3, 4] ⊓ reindex memFstBF ![1, 4])

/-- Realization of `reIpGtBF` in `setStr N` (for `xs 0 = h` and `xs 1 = ratZ c`). -/
theorem realize_reIpGtBF {N h : ZFSet.{0}} (hN : N.IsTransitive) (hh : IsIPS N h) (c : ℚ)
    (xs : Fin 4 → {u // u ∈ N}) (h0 : (xs 0).1 = h) (h1 : (xs 1).1 = ratZ c) :
    (letI := setStr N; reIpGtBF.Realize default xs) ↔
      (xs 2).1 ∈ ipsX h ∧ (xs 3).1 ∈ ipsX h ∧ (c : ℝ) < (decIp h (xs 2).1 (xs 3).1).re := by
  let := setStr N
  simp only [reIpGtBF, BoundedFormula.realize_inf, BoundedFormula.realize_ex, realize_reindex]
  have hx_iff : inXBF.Realize default (xs ∘ ![0, 2]) ↔ (xs 2).1 ∈ ipsX h :=
    realize_inXBF hN hh _ (by simpa using h0)
  have hy_iff : inXBF.Realize default (xs ∘ ![0, 3]) ↔ (xs 3).1 ∈ ipsX h :=
    realize_inXBF hN hh _ (by simpa using h0)
  rw [hx_iff, hy_iff, and_assoc]
  refine and_congr_right fun hx ↦ and_congr_right fun hy ↦ ?_
  constructor
  · rintro ⟨ipN, hipEq, hmemFst⟩
    have hipeq := (realize_vipEqBF hN hh _ (by simpa [Fin.snoc] using h0)
      (by change (xs 2).1 ∈ ipsX h; exact hx) (by change (xs 3).1 ∈ ipsX h; exact hy)).1 hipEq
    change ipN.1 = vip h (xs 2).1 (xs 3).1 at hipeq
    have hpair : ∃ r₁ r₂, ((Fin.snoc xs ipN ∘ ![1, 4]) 1).1 = ZFSet.pair r₁ r₂ := by
      simpa [Fin.snoc, hipeq] using hh.vip_isPair hx hy
    have hmem := (realize_memFstBF hN _ hpair).1 hmemFst
    change (xs 1).1 ∈ fstZ ipN.1 at hmem
    rw [h1, hipeq] at hmem
    exact (ratZ_mem_iff_lt_dec (hh.fstZ_vip_isCut hx hy) c).1 hmem
  · intro hlt
    let ipN : {u // u ∈ N} := ⟨vip h (xs 2).1 (xs 3).1, hh.vip_mem_N hx hy⟩
    refine ⟨ipN, ?_, ?_⟩
    · rw [realize_vipEqBF hN hh _ (by simpa [Fin.snoc] using h0)
        (by change (xs 2).1 ∈ ipsX h; exact hx) (by change (xs 3).1 ∈ ipsX h; exact hy)]
      rfl
    · have hpair : ∃ r₁ r₂, ((Fin.snoc xs ipN ∘ ![1, 4]) 1).1 = ZFSet.pair r₁ r₂ := by
        simpa [Fin.snoc, ipN] using hh.vip_isPair hx hy
      rw [realize_memFstBF hN _ hpair]
      change (xs 1).1 ∈ fstZ (vip h (xs 2).1 (xs 3).1)
      rw [h1]
      exact (ratZ_mem_iff_lt_dec (hh.fstZ_vip_isCut hx hy) c).2 hlt

/-- Index map embedding `linCombEqBF k` into `normCombLtPosBF k` under `∃' s`.
Outer context has `2 * k + 2` variables (`0 = h`, `1 = ratCut q`, `2..k+1 = c₀..c_{k-1}`,
`k+2..2k+1 = x₀..x_{k-1}`), plus `2k+2 = s`. -/
def normCombIdx (k : ℕ) : Fin (2 * k + 2) → Fin (2 * k + 3) := fun j ↦
  if j.1 = 0 then ⟨0, by omega⟩
  else if j.1 ≤ 2 * k then ⟨j.1 + 1, by omega⟩
  else ⟨2 * k + 2, by omega⟩

/-- `normCombLt l ε` (for `0 < ε`, `k = l.length`) in `2 * k + 2` variables:
* `&0 = h`,
* `&1 = E = ratCut (ε ^ 2)`,
* `&(2 + i) = cᵢ = cpxRatCut qᵢ 0` (`i : Fin k`),
* `&(2 + k + i) = xᵢ` (`i : Fin k`).

Asserts: all `xᵢ ∈ ipsX h`, and `∃ s` computing `linCombN` such that `∃ ipss = vip h s s`
and `∃ t ∈ E, t ∉ fstZ ipss` (audit O12, A7). -/
def normCombLtPosBF (k : ℕ) : Lset.BoundedFormula Empty (2 * k + 2) :=
  bigAnd k (fun i ↦ reindex inXBF ![⟨0, by omega⟩, ⟨2 + k + i.1, by omega⟩]) ⊓
    ∃' (
      reindex (linCombEqBF k) (normCombIdx k) ⊓
      ∃' (
        reindex vipEqBF
          ![⟨0, by omega⟩, ⟨2 * k + 2, by omega⟩, ⟨2 * k + 2, by omega⟩,
            ⟨2 * k + 3, by omega⟩] ⊓
        ∃' (
          Term.mem (bv Lset ⟨2 * k + 4, by omega⟩) (bv Lset ⟨1, by omega⟩) ⊓
          ∼(reindex memFstBF ![⟨2 * k + 4, by omega⟩, ⟨2 * k + 3, by omega⟩]))))

/-- Realization of `normCombLtPosBF k` in `setStr N`: all `xᵢ ∈ ipsX h`, and the decoded squared
norm of `linCombN h [(cᵢ, xᵢ)]` is `< q` (where `&1 = ratCut q`). -/
theorem realize_normCombLtPosBF {N h : ZFSet.{0}} (hN : N.IsTransitive) (hh : IsIPS N h)
    (k : ℕ) (q : ℚ) (ys : Fin (2 * k + 2) → {u // u ∈ N})
    (hy0 : (ys ⟨0, by omega⟩).1 = h)
    (hy1 : (ys ⟨1, by omega⟩).1 = ratCut q)
    (hyc : ∀ i : Fin k, (ys ⟨2 + i.1, by omega⟩).1 ∈ CN N) :
    (letI := setStr N; (normCombLtPosBF k).Realize default ys) ↔
      (∀ i : Fin k, (ys ⟨2 + k + i.1, by omega⟩).1 ∈ ipsX h) ∧
        let s := linCombN h (List.ofFn fun i : Fin k ↦
          ((ys ⟨2 + i.1, by omega⟩).1, (ys ⟨2 + k + i.1, by omega⟩).1))
        dec (fstZ (vip h s s)) < (q : ℝ) := by
  let := setStr N
  have : SetStructure Lset {x // x ∈ N} (memN N) := Lset.setStructureOf _
  simp only [normCombLtPosBF, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    realize_bigAnd, realize_reindex]
  let lZ : List (ZFSet.{0} × ZFSet.{0}) :=
    List.ofFn fun i : Fin k ↦ ((ys ⟨2 + i.1, by omega⟩).1, (ys ⟨2 + k + i.1, by omega⟩).1)
  have hbig :
      (∀ i : Fin k, inXBF.Realize default (ys ∘ ![⟨0, by omega⟩, ⟨2 + k + i.1, by omega⟩])) ↔
      ∀ i : Fin k, (ys ⟨2 + k + i.1, by omega⟩).1 ∈ ipsX h :=
    forall_congr' fun i ↦ by
      rw [realize_inXBF hN hh _ (by change (ys ⟨0, by omega⟩).1 = h; exact hy0)]
      rfl
  rw [hbig]
  refine and_congr_right fun hx_all ↦ ?_
  have hlZ : ∀ p ∈ lZ, p.1 ∈ CN N ∧ p.2 ∈ ipsX h := fun p hp ↦ by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hp
    exact ⟨hyc i, hx_all i⟩
  have hsX0 : linCombN h lZ ∈ ipsX h := linCombN_mem hh lZ hlZ
  have hlin_iff : ∀ sN : {u // u ∈ N},
      (linCombEqBF k).Realize default (Fin.snoc (α := fun _ ↦ {u // u ∈ N}) ys sN ∘ normCombIdx k) ↔
        sN.1 = linCombN h lZ := fun sN ↦ by
    have hws_lt : ∀ m (hm : m < 2 * k + 2),
        Fin.snoc (α := fun _ ↦ {u // u ∈ N}) ys sN ⟨m, by omega⟩ = ys ⟨m, hm⟩ :=
      fun m hm ↦ snoc_lt ys sN hm
    have hws_s : Fin.snoc (α := fun _ ↦ {u // u ∈ N}) ys sN ⟨2 * k + 2, by omega⟩ = sN :=
      snoc_eq_last ys sN rfl
    have hlin := realize_linCombEqBF hN hh k
      (Fin.snoc (α := fun _ ↦ {u // u ∈ N}) ys sN ∘ normCombIdx k)
      (by
        change (Fin.snoc (α := fun _ ↦ {u // u ∈ N}) ys sN (normCombIdx k ⟨0, by omega⟩)).1 = h
        simp only [normCombIdx, ↓reduceIte]
        rw [hws_lt 0 (by omega)]; exact hy0)
      (fun i ↦ by
        have h1 : ¬ (1 + i.1 = 0) := by omega
        have h2 : 1 + i.1 ≤ 2 * k := by omega
        change (Fin.snoc (α := fun _ ↦ {u // u ∈ N}) ys sN
          (normCombIdx k ⟨1 + i.1, by omega⟩)).1 ∈ CN N
        simp only [normCombIdx, h1, h2, ↓reduceIte]
        rw [hws_lt (1 + i.1 + 1) (by omega)]
        have hi := hyc i
        rwa [fin_mk_congr ys (by omega) (by omega) (show 2 + i.1 = 1 + i.1 + 1 by omega)] at hi)
      (fun i ↦ by
        have h1 : ¬ (1 + k + i.1 = 0) := by omega
        have h2 : 1 + k + i.1 ≤ 2 * k := by omega
        change (Fin.snoc (α := fun _ ↦ {u // u ∈ N}) ys sN
          (normCombIdx k ⟨1 + k + i.1, by omega⟩)).1 ∈ ipsX h
        simp only [normCombIdx, h1, h2, ↓reduceIte]
        rw [hws_lt (1 + k + i.1 + 1) (by omega)]
        have hi := hx_all i
        rwa [fin_mk_congr ys (by omega) (by omega)
          (show 2 + k + i.1 = 1 + k + i.1 + 1 by omega)] at hi)
    have hlast : (Fin.snoc (α := fun _ ↦ {u // u ∈ N}) ys sN
        (normCombIdx k ⟨2 * k + 1, by omega⟩)).1 = sN.1 := by
      have h1 : ¬ (2 * k + 1 = 0) := by omega
      have h2 : ¬ (2 * k + 1 ≤ 2 * k) := by omega
      simp only [normCombIdx, h1, h2, ↓reduceIte]
      rw [hws_s]
    have hlist :
      (List.ofFn fun i : Fin k ↦
        ((Fin.snoc (α := fun _ ↦ {u // u ∈ N}) ys sN (normCombIdx k ⟨1 + i.1, by omega⟩)).1,
         (Fin.snoc (α := fun _ ↦ {u // u ∈ N}) ys sN
           (normCombIdx k ⟨1 + k + i.1, by omega⟩)).1)) =
        lZ := by
      refine congrArg List.ofFn (funext fun i ↦ Prod.ext ?_ ?_)
      · have a1 : ¬ (1 + i.1 = 0) := by omega
        have a2 : 1 + i.1 ≤ 2 * k := by omega
        simp only [normCombIdx, a1, a2, ↓reduceIte]
        rw [hws_lt (1 + i.1 + 1) (by omega)]
        exact congrArg Subtype.val (fin_mk_congr ys _ _ (by omega))
      · have b1 : ¬ (1 + k + i.1 = 0) := by omega
        have b2 : 1 + k + i.1 ≤ 2 * k := by omega
        simp only [normCombIdx, b1, b2, ↓reduceIte]
        rw [hws_lt (1 + k + i.1 + 1) (by omega)]
        exact congrArg Subtype.val (fin_mk_congr ys _ _ (by omega))
    simpa only [Function.comp_apply, hlast, hlist] using hlin
  constructor
  · rintro ⟨sN, hs_f, ipN, hip_f, tN, ht_mem, ht_not⟩
    have hs_val : sN.1 = linCombN h lZ := (hlin_iff sN).1 hs_f
    have hsX : sN.1 ∈ ipsX h := hs_val ▸ hsX0
    set ws1 : Fin (2 * k + 3) → {u // u ∈ N} := Fin.snoc ys sN
    set ws2 : Fin (2 * k + 4) → {u // u ∈ N} := Fin.snoc ws1 ipN
    set ws3 : Fin (2 * k + 5) → {u // u ∈ N} := Fin.snoc ws2 tN
    have hws2_0 : (ws2 ⟨0, by omega⟩).1 = h := by
      simp only [ws2, ws1]
      rw [snoc_lt _ ipN (by omega : 0 < 2 * k + 3), snoc_lt ys sN (by omega : 0 < 2 * k + 2)]
      exact hy0
    have hws2_s : ws2 ⟨2 * k + 2, by omega⟩ = sN := by
      simp only [ws2, ws1]
      rw [snoc_lt _ ipN (by omega : 2 * k + 2 < 2 * k + 3), snoc_eq_last ys sN rfl]
    have hws2_ip : ws2 ⟨2 * k + 3, by omega⟩ = ipN := snoc_eq_last ws1 ipN rfl
    have hip_eq := (realize_vipEqBF hN hh
      (ws2 ∘ ![⟨0, by omega⟩, ⟨2 * k + 2, by omega⟩, ⟨2 * k + 2, by omega⟩,
        ⟨2 * k + 3, by omega⟩])
      (by change (ws2 ⟨0, by omega⟩).1 = h; exact hws2_0)
      (by change (ws2 ⟨2 * k + 2, by omega⟩).1 ∈ ipsX h; rw [hws2_s]; exact hsX)
      (by change (ws2 ⟨2 * k + 2, by omega⟩).1 ∈ ipsX h; rw [hws2_s]; exact hsX)).1 hip_f
    change (ws2 ⟨2 * k + 3, by omega⟩).1 =
      vip h (ws2 ⟨2 * k + 2, by omega⟩).1 (ws2 ⟨2 * k + 2, by omega⟩).1 at hip_eq
    rw [hws2_s, hws2_ip] at hip_eq
    have hws3_1 : (ws3 ⟨1, by omega⟩).1 = ratCut q := by
      simp only [ws3, ws2, ws1]
      rw [snoc_lt _ tN (by omega : 1 < 2 * k + 4), snoc_lt _ ipN (by omega : 1 < 2 * k + 3),
        snoc_lt ys sN (by omega : 1 < 2 * k + 2)]
      exact hy1
    have hws3_ip : ws3 ⟨2 * k + 3, by omega⟩ = ipN := by
      simp only [ws3]; rw [snoc_lt ws2 tN (by omega : 2 * k + 3 < 2 * k + 4), hws2_ip]
    have hws3_t : ws3 ⟨2 * k + 4, by omega⟩ = tN := snoc_eq_last ws2 tN rfl
    have ht_in : tN.1 ∈ ratCut q := by
      rw [Forcing.Term.realize_mem] at ht_mem
      change (ws3 ⟨2 * k + 4, by omega⟩).1 ∈ (ws3 ⟨1, by omega⟩).1 at ht_mem
      rwa [hws3_t, hws3_1] at ht_mem
    have ht_notin : tN.1 ∉ fstZ (vip h sN.1 sN.1) := by
      rw [BoundedFormula.realize_not, realize_reindex,
        realize_memFstBF hN _ (by
          change ∃ a b, (ws3 ⟨2 * k + 3, by omega⟩).1 = ZFSet.pair a b
          rw [hws3_ip, hip_eq]; exact hh.vip_isPair hsX hsX)]
        at ht_not
      change ¬ ((ws3 ⟨2 * k + 4, by omega⟩).1 ∈ fstZ (ws3 ⟨2 * k + 3, by omega⟩).1) at ht_not
      rwa [hws3_t, hws3_ip, hip_eq] at ht_not
    unfold ratCut at ht_in
    rw [ZFSet.mem_sep] at ht_in
    obtain ⟨_, q', hq'lt, hteq⟩ := ht_in
    rw [hteq] at ht_notin
    have hdec := (dec_lt_iff (hh.fstZ_vip_isCut hsX hsX) q).2 ⟨q', hq'lt, ht_notin⟩
    simpa [hs_val] using hdec
  · intro hdec_lt
    let sN : {u // u ∈ N} := ⟨linCombN h lZ, hh.mem_N_of_mem_ipsX hN hsX0⟩
    let ipN : {u // u ∈ N} := ⟨vip h sN.1 sN.1, hh.vip_mem_N hsX0 hsX0⟩
    obtain ⟨q', hq'lt, hq'notin⟩ := (dec_lt_iff (hh.fstZ_vip_isCut hsX0 hsX0) q).1 hdec_lt
    have hq'mem : ratZ q' ∈ ratCut q := by
      unfold ratCut; rw [ZFSet.mem_sep]
      exact ⟨ratZ_mem_QZ q', q', hq'lt, rfl⟩
    let tN : {u // u ∈ N} := ⟨ratZ q', hN.mem_trans hq'mem (hy1 ▸ (ys ⟨1, by omega⟩).2)⟩
    set ws1 : Fin (2 * k + 3) → {u // u ∈ N} := Fin.snoc ys sN
    set ws2 : Fin (2 * k + 4) → {u // u ∈ N} := Fin.snoc ws1 ipN
    set ws3 : Fin (2 * k + 5) → {u // u ∈ N} := Fin.snoc ws2 tN
    have hws2_0 : (ws2 ⟨0, by omega⟩).1 = h := by
      simp only [ws2, ws1]
      rw [snoc_lt _ ipN (by omega : 0 < 2 * k + 3), snoc_lt ys sN (by omega : 0 < 2 * k + 2)]
      exact hy0
    have hws2_s : ws2 ⟨2 * k + 2, by omega⟩ = sN := by
      simp only [ws2, ws1]
      rw [snoc_lt _ ipN (by omega : 2 * k + 2 < 2 * k + 3), snoc_eq_last ys sN rfl]
    have hws2_ip : ws2 ⟨2 * k + 3, by omega⟩ = ipN := snoc_eq_last ws1 ipN rfl
    have hws3_1 : (ws3 ⟨1, by omega⟩).1 = ratCut q := by
      simp only [ws3, ws2, ws1]
      rw [snoc_lt _ tN (by omega : 1 < 2 * k + 4), snoc_lt _ ipN (by omega : 1 < 2 * k + 3),
        snoc_lt ys sN (by omega : 1 < 2 * k + 2)]
      exact hy1
    have hws3_ip : ws3 ⟨2 * k + 3, by omega⟩ = ipN := by
      simp only [ws3]; rw [snoc_lt ws2 tN (by omega : 2 * k + 3 < 2 * k + 4), hws2_ip]
    have hws3_t : ws3 ⟨2 * k + 4, by omega⟩ = tN := snoc_eq_last ws2 tN rfl
    refine ⟨sN, (hlin_iff sN).2 rfl, ipN, ?_, tN, ?_, ?_⟩
    · rw [realize_vipEqBF hN hh
        (ws2 ∘ ![⟨0, by omega⟩, ⟨2 * k + 2, by omega⟩, ⟨2 * k + 2, by omega⟩,
          ⟨2 * k + 3, by omega⟩])
        (by change (ws2 ⟨0, by omega⟩).1 = h; exact hws2_0)
        (by change (ws2 ⟨2 * k + 2, by omega⟩).1 ∈ ipsX h; rw [hws2_s]; exact hsX0)
        (by change (ws2 ⟨2 * k + 2, by omega⟩).1 ∈ ipsX h; rw [hws2_s]; exact hsX0)]
      change (ws2 ⟨2 * k + 3, by omega⟩).1 =
        vip h (ws2 ⟨2 * k + 2, by omega⟩).1 (ws2 ⟨2 * k + 2, by omega⟩).1
      rw [hws2_s, hws2_ip]
    · rw [Forcing.Term.realize_mem]
      change (ws3 ⟨2 * k + 4, by omega⟩).1 ∈ (ws3 ⟨1, by omega⟩).1
      rw [hws3_t, hws3_1]; exact hq'mem
    · rw [BoundedFormula.realize_not, realize_reindex,
        realize_memFstBF hN _ (by
          change ∃ a b, (ws3 ⟨2 * k + 3, by omega⟩).1 = ZFSet.pair a b
          rw [hws3_ip]; exact hh.vip_isPair hsX0 hsX0)]
      change ¬ ((ws3 ⟨2 * k + 4, by omega⟩).1 ∈ fstZ (ws3 ⟨2 * k + 3, by omega⟩).1)
      rw [hws3_t, hws3_ip]; exact hq'notin

end OnbCohen.Hilbert
