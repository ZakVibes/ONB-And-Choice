import OnbCohen.Hilbert.M3.CauchySentence
import OnbCohen.HS.DCSeq
import OnbCohen.Cohen.DC

/-!
# Under dependent choice, Cauchy-complete implies σ-complete (Push H5b)

For a transitive set `N ∋ ω` with `N ⊨ ZF` and dependent choice inside `N` (`DCin N`), every
Cauchy-complete inner product space of `N` (`IsCauchyHilbN`) is σ-complete (`IsSigmaHilbN`).
Hence, in such an `N`, the σ-complete basis sentence `ONBσ` gives the Cauchy-complete one `ONB_C`.

The choice of points `x_n ∈ C_n` is made by `DCin N` itself, so that the chosen sequence is an
element of `N` and `IsCauchyHilbN.complete` applies to it.

## Main results
* `IsIPS.distSq_comm`: the squared distance is symmetric.
* `IsCauchyHilbN.isSigmaHilbN`: Cauchy-complete implies σ-complete under `DCin N`.
* `onbC_of_onbσ_of_DC`: `N ⊨ ZF + DC + ONBσ` implies `N ⊨ ONB_C`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen OnbCohen.HS

/-- The squared distance of an inner product space is symmetric. -/
theorem IsIPS.distSq_comm {N h x y : ZFSet.{0}} (hh : IsIPS N h) (hx : x ∈ ipsX h)
    (hy : y ∈ ipsX h) : distSq h x y = distSq h y x := by
  have hm := hh.has_gaussRat.mem_CN (-1) 0
  have h1 := hh.has_gaussRat.mem_CN 1 0
  have dm : decC (cpxRatCut (-1) 0) = -1 := by simp
  have d1 : decC (cpxRatCut 1 0) = 1 := by simp
  have hmy := hh.vsmul_mem hm hy
  have hmx := hh.vsmul_mem hm hx
  have hu := hh.vsub_mem hx hy
  have key : vsub h y x = vsmul h (cpxRatCut (-1) 0) (vsub h x y) := by
    rw [vsub, vsub, hh.smul_add _ hm x hx _ hmy,
      ← hh.mul_smul _ hm _ hm _ h1 (by rw [d1, dm]; norm_num) y hy,
      hh.one_smul _ h1 d1 y hy, hh.add_comm _ hmx y hy]
  rw [distSq, distSq, key, hh.ip_smul_right _ hm _ (hh.vsmul_mem hm hu) _ hu,
    hh.ip_smul_left hm hu hu]
  simp [dm]

section Separations

variable {N : ZFSet.{0}} (hN : N.IsTransitive)
  (hZF : letI := setStr N; {x // x ∈ N} ⊨ ZF Lset)
include hN hZF

/-- Separation for the set of pairs `(n, x)` with `x` in the `n`-th value of the family `C`. -/
private theorem famSet_mem {A C : ZFSet.{0}} (hA : A ∈ N) (hC : C ∈ N) :
    A.sep (fun p ↦ ∃ n ∈ N, ∃ x ∈ N, p = ZFSet.pair n x ∧
      ∃ D ∈ N, ZFSet.pair n D ∈ C ∧ x ∈ D) ∈ N := by
  have hd : DefBy N _ (fun v : Fin 2 → ZFSet.{0} ↦ ∃ n ∈ N, ∃ x ∈ N,
      v 0 = ZFSet.pair n x ∧ ∃ D ∈ N, ZFSet.pair n D ∈ v 1 ∧ x ∈ D) :=
    (((DefBy.isPair hN (k := 4) 2 1 0).and
      (((DefBy.pairIn hN (k := 5) 2 0 4).and (DefBy.mem 1 0)).ex)).ex.ex).of_iff fun v _ ↦ by
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
    sep_mem_of_defBy hN hZF hd ![C] (fun i ↦ by fin_cases i; exact hC) hA

/-- Separation for the relation `(n, x) ↦ (n ∪ {n}, y)` (no parameters). -/
private theorem stepRel_mem {A : ZFSet.{0}} (hA : A ∈ N) :
    A.sep (fun q ↦ ∃ a ∈ N, ∃ b ∈ N, ∃ n ∈ N, ∃ x ∈ N, ∃ s ∈ N, ∃ y ∈ N,
      q = ZFSet.pair a b ∧ a = ZFSet.pair n x ∧ b = ZFSet.pair s y ∧ s = insert n n) ∈ N := by
  have hd : DefBy N _ (fun v : Fin 1 → ZFSet.{0} ↦ ∃ a ∈ N, ∃ b ∈ N, ∃ n ∈ N, ∃ x ∈ N,
      ∃ s ∈ N, ∃ y ∈ N, v 0 = ZFSet.pair a b ∧ a = ZFSet.pair n x ∧ b = ZFSet.pair s y ∧
        s = insert n n) :=
    (((DefBy.isPair hN (k := 7) 6 5 4).and ((DefBy.isPair hN 5 3 2).and
      ((DefBy.isPair hN 4 1 0).and (DefBy.isSucc hN 1 3)))).ex.ex.ex.ex.ex.ex).of_iff
      fun v _ ↦ by simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simpa only [Matrix.cons_val_zero] using
    sep_mem_of_defBy hN hZF hd ![] (fun i ↦ i.elim0) hA

/-- Separation for the projection `{(n, x) | (n, (n, x)) ∈ g}` of a chain `g`. -/
private theorem projSet_mem {A g : ZFSet.{0}} (hA : A ∈ N) (hg : g ∈ N) :
    A.sep (fun p ↦ ∃ n ∈ N, ∃ x ∈ N, p = ZFSet.pair n x ∧ ZFSet.pair n p ∈ g) ∈ N := by
  have hd : DefBy N _ (fun v : Fin 2 → ZFSet.{0} ↦ ∃ n ∈ N, ∃ x ∈ N,
      v 0 = ZFSet.pair n x ∧ ZFSet.pair n (v 0) ∈ v 1) :=
    (((DefBy.isPair hN (k := 4) 2 1 0).and (DefBy.pairIn hN 1 2 3)).ex.ex).of_iff fun v _ ↦ by
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using
    sep_mem_of_defBy hN hZF hd ![g] (fun i ↦ by fin_cases i; exact hg) hA

end Separations

/-- **Under dependent choice, Cauchy-complete implies σ-complete** (in any transitive `N ⊨ ZF`):
pick points `x_n ∈ C_n` by `DCin N`; they form a Cauchy sequence of `N`; its limit lies in every
`C_n` because the `C_n` are closed and decreasing. -/
theorem IsCauchyHilbN.isSigmaHilbN {N h : ZFSet.{0}} (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hZF : letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) (hDC : OnbCohen.Cohen.DCin N) (hhN : h ∈ N)
    (hc : IsCauchyHilbN N h) : IsSigmaHilbN N h := by
  have hh := hc.isIPS
  refine ⟨hh, fun C hCN hCf hsub hne hcl hdec hshr ↦ ?_⟩
  have hnat : ∀ n : ℕ, natZ n ∈ N := fun n ↦ hN.mem_trans (natZ_mem_omega n) hω
  have hXN : ipsX h ∈ N := by
    have h1 : ZFSet.pair (ipsX h) (ZFSet.pair (ipsAdd h) (ZFSet.pair (ipsSmul h) (ipsIp h))) ∈ N :=
      (show h = ZFSet.pair _ _ from hh.is_tuple) ▸ hhN
    exact (mem_of_pair_mem_N hN h1).1
  have hωX : ZFSet.prod ZFSet.omega (ipsX h) ∈ N := prod_mem_of_ZF hN hω hZF hω hXN
  have hmono : ∀ n m : ℕ, n ≤ m → funApp C (natZ m) ⊆ funApp C (natZ n) := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun _ hx ↦ hx
    | succ m _ ih => exact fun _ hx ↦ ih (hdec m hx)
  -- The set `T` of pairs `(n, x)` with `x ∈ C(n)`.
  let T : ZFSet.{0} := (ZFSet.prod ZFSet.omega (ipsX h)).sep fun p ↦
    ∃ n ∈ N, ∃ x ∈ N, p = ZFSet.pair n x ∧ ∃ D ∈ N, ZFSet.pair n D ∈ C ∧ x ∈ D
  have hTN : T ∈ N := famSet_mem hN hZF hωX hCN
  have hT_iff : ∀ (n : ℕ) (x : ZFSet.{0}),
      ZFSet.pair (natZ n) x ∈ T ↔ x ∈ funApp C (natZ n) := by
    intro n x
    simp only [T, ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨-, n', -, x', -, heq, D, -, hD, hxD⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 heq
      rw [funApp_eq_of_mem hCf (natZ_mem_omega n) hD]
      exact hxD
    · intro hx
      have hp := pair_funApp_mem hCf (natZ_mem_omega n)
      exact ⟨⟨natZ_mem_omega n, hsub n hx⟩, natZ n, hnat n, x,
        hN.mem_trans (hsub n hx) hXN, rfl, _, (pair_mem_N hN hCN hp).2, hp, hx⟩
  -- The relation `R`: `(n, x) R (n + 1, y)`.
  let R : ZFSet.{0} := (ZFSet.prod T T).sep fun q ↦
    ∃ a ∈ N, ∃ b ∈ N, ∃ n ∈ N, ∃ x ∈ N, ∃ s ∈ N, ∃ y ∈ N,
      q = ZFSet.pair a b ∧ a = ZFSet.pair n x ∧ b = ZFSet.pair s y ∧ s = insert n n
  have hRN : R ∈ N := stepRel_mem hN hZF (prod_mem_of_ZF hN hω hZF hTN hTN)
  have hR_shape : ∀ (n : ℕ) (x b : ZFSet.{0}), ZFSet.pair (ZFSet.pair (natZ n) x) b ∈ R →
      ∃ y, b = ZFSet.pair (natZ (n + 1)) y := by
    intro n x b hb
    obtain ⟨-, a, -, b', -, n', -, x', -, s, -, y, -, h1, h2, h3, h4⟩ := ZFSet.mem_sep.1 hb
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 h1
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 h2
    exact ⟨y, by rw [h3, h4]; rfl⟩
  have htot : ∀ t ∈ T, ∃ t' ∈ T, ZFSet.pair t t' ∈ R := by
    intro t ht
    obtain ⟨n, hn, x, hx, rfl⟩ := ZFSet.mem_prod.1 (ZFSet.mem_sep.1 ht).1
    obtain ⟨m, rfl⟩ := mem_omega_iff.1 hn
    obtain ⟨y, hy⟩ := hne (m + 1)
    have ht' : ZFSet.pair (natZ (m + 1)) y ∈ T := (hT_iff (m + 1) y).2 hy
    refine ⟨_, ht', ZFSet.mem_sep.2 ⟨ZFSet.pair_mem_prod.2 ⟨ht, ht'⟩, _, hN.mem_trans ht hTN, _,
      hN.mem_trans ht' hTN, natZ m, hnat m, x, hN.mem_trans hx hXN, natZ (m + 1), hnat _, y,
      hN.mem_trans (hsub _ hy) hXN, rfl, rfl, rfl, rfl⟩⟩
  -- Dependent choice inside `N`.
  obtain ⟨x₀, hx₀⟩ := hne 0
  have hx₀T : ZFSet.pair ∅ x₀ ∈ T := (hT_iff 0 x₀).2 hx₀
  obtain ⟨g, hgN, hgf, hg0, hgs⟩ := hDC T hTN R hRN _ hx₀T htot
  have hseq : ∀ n : ℕ, ∃ x, ZFSet.pair (natZ n) (ZFSet.pair (natZ n) x) ∈ g ∧
      x ∈ funApp C (natZ n) := by
    intro n
    induction n with
    | zero => exact ⟨x₀, hg0, hx₀⟩
    | succ n ih =>
      obtain ⟨x, hxg, -⟩ := ih
      obtain ⟨b, hb, -⟩ := hgf.2 (natZ (n + 1)) (natZ_mem_omega _)
      obtain ⟨-, hbT, hbR⟩ := hgs (natZ n) (natZ_mem_omega n) _ b hxg hb
      obtain ⟨y, rfl⟩ := hR_shape n x b hbR
      exact ⟨y, hb, (hT_iff (n + 1) y).1 hbT⟩
  choose x hxg hxC using hseq
  have hxX : ∀ n, x n ∈ ipsX h := fun n ↦ hsub n (hxC n)
  -- The sequence `f = {(n, x_n)}` is in `N`.
  let f : ZFSet.{0} := (ZFSet.prod ZFSet.omega (ipsX h)).sep fun p ↦
    ∃ n ∈ N, ∃ y ∈ N, p = ZFSet.pair n y ∧ ZFSet.pair n p ∈ g
  have hfN : f ∈ N := projSet_mem hN hZF hωX hgN
  have hf_iff : ∀ (n : ℕ) (y : ZFSet.{0}), ZFSet.pair (natZ n) y ∈ f ↔ y = x n := by
    intro n y
    simp only [f, ZFSet.mem_sep, ZFSet.pair_mem_prod]
    constructor
    · rintro ⟨-, n', -, y', -, heq, hg⟩
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 heq
      have e1 := funApp_eq_of_mem hgf (natZ_mem_omega n) hg
      have e2 := funApp_eq_of_mem hgf (natZ_mem_omega n) (hxg n)
      exact (ZFSet.pair_inj.1 (e1.symm.trans e2)).2
    · rintro rfl
      exact ⟨⟨natZ_mem_omega n, hxX n⟩, natZ n, hnat n, x n, hN.mem_trans (hxX n) hXN, rfl,
        hxg n⟩
  have hff : IsFunOn ZFSet.omega f := by
    refine ⟨fun z hz ↦ ?_, fun n hn ↦ ?_⟩
    · obtain ⟨j, hj, y, -, rfl⟩ := ZFSet.mem_prod.1 (ZFSet.mem_sep.1 hz).1
      exact ⟨j, hj, y, rfl⟩
    · obtain ⟨m, rfl⟩ := mem_omega_iff.1 hn
      exact ⟨x m, (hf_iff m _).2 rfl, fun y' hy' ↦ (hf_iff m y').1 hy'⟩
  have hfx : ∀ n : ℕ, funApp f (natZ n) = x n := fun n ↦
    funApp_eq_of_mem hff (natZ_mem_omega n) ((hf_iff n _).2 rfl)
  -- The sequence is Cauchy; its limit lies in every `C(n)`.
  obtain ⟨z, hzX, hz⟩ := hc.complete f hfN hff (fun n ↦ by rw [hfx]; exact hxX n)
    (fun ε hε ↦ by
      obtain ⟨n, hn⟩ := hshr ε hε
      refine ⟨n, fun m k hm hk ↦ ?_⟩
      rw [hfx, hfx]
      exact hn _ (hmono n m hm (hxC m)) _ (hmono n k hk (hxC k)))
  refine ⟨z, hzX, fun n ↦ hcl n z hzX fun ε hε ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := hz ε hε
  refine ⟨x (max n n₀), hmono n _ (le_max_left _ _) (hxC _), ?_⟩
  rw [hh.distSq_comm hzX (hxX _), ← hfx]
  exact hn₀ _ (le_max_right _ _)

/-- In a transitive `N ⊨ ZF + DC`, the σ-complete ONB clause gives the Cauchy-complete one. -/
theorem onbC_of_onbσ_of_DC {N : ZFSet.{0}} (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hZF : letI := setStr N; {x // x ∈ N} ⊨ ZF Lset)
    (hDC : letI := setStr N; {x // x ∈ N} ⊨ OnbCohen.Cohen.DC Lset)
    (hσ : letI := setStr N; {x // x ∈ N} ⊨ ONBσ) :
    (letI := setStr N; {x // x ∈ N} ⊨ ONB_C) :=
  (realize_ONB_C_of_ZF hN hω hZF).2 fun h hhN hc ↦
    (realize_ONBσ_of_ZF hN hω hZF).1 hσ h hhN
      (hc.isSigmaHilbN hN hω hZF ((realize_DC_set hN hω).1 hDC) hhN)

end OnbCohen.Hilbert
