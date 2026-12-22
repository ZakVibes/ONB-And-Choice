import OnbCohen.Hilbert.ListingWO

/-!
# The listing family in `N` and its name (Stage 4, Push 28b, item 3)

* `exists_name_of_ndef`: **(F3) for `NDef`**: the unique `y ∈ N` with an `N`-definable property
  (parameters with HS names fixed by `H`) has an HS name fixed by `H` (from `F3_le`).
* `exists_e₀Name`: `e₀ = e_{E₀}` has an HS name fixed by `fix E₀` (defined from `aₙ`, `n ∈ E₀`).
* `exists_pair_isPZ`, `isPZ_unique`: for `e ∈ N`, `p_e = (Q_e[S_e], <_e)` exists in `N`
  (Separation) and is unique; `exists_isFamZ`: the family `F = {(e, p_e) : e ⊆ A}` is in `N`
  (Power Set, Collection); `isFamZ_unique`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen CohenAct

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- **(F3) for `NDef`.** -/
theorem exists_name_of_ndef (hG : IsGenericM S G) {p : ℕ} (xs : Fin p → S)
    (hxs : ∀ i, cohenData.IsName (xs i).1 ∧ cohenData.HS (xs i).1)
    (ps : Fin p → {x // x ∈ modelNOf S G})
    (hps : ∀ i, (ps i).1 = val (GzOf S G) (coll S (xs i)).1)
    {R : (Fin 1 → ZFSet.{0}) → Prop} (hR : NDef ps 1 R) {y : ZFSet.{0}}
    (hy : y ∈ modelNOf S G) (huniq : ∀ z ∈ modelNOf S G, R ![z] ↔ z = y)
    (H : Subgroup (Equiv.Perm ℕ)) (hH : ∀ i, H ≤ cohenData.sym (xs i).1) :
    ∃ f, HSin S f ∧ valOf S G f = y ∧ H ≤ cohenData.sym f := by
  obtain ⟨φ, hφ⟩ := hR
  obtain ⟨yN, h1, h2, hval, hfix⟩ := F3_le hG φ xs hxs ps hps ⟨y, hy⟩ (fun z ↦ by
    have := hφ ![z]
    rw [Fin.append_right_eq_snoc] at this
    refine this.trans ?_
    have e : (fun i : Fin 1 ↦ (![z] (Fin.rev i)).1) = ![z.1] := by
      funext i; fin_cases i; rfl
    rw [e, huniq z.1 z.2, Subtype.ext_iff]) H hH
  exact ⟨yN.1, ⟨yN.2, h1, h2⟩, by rw [valOf_of_mem yN.2]; exact hval, hfix⟩

/-- Membership in a finite list of parameters is `N`-definable. -/
theorem NDef.memParams {N : ZFSet.{0}} {p k : ℕ} (ps : Fin p → {x // x ∈ N})
    (a : Fin p ⊕ Fin k) (l : List (Fin p)) :
    NDef ps k fun v ↦ ∃ i ∈ l, slotVal ps v a = (ps i).1 := by
  induction l with
  | nil => exact (NDef.const False).of_iff fun v _ ↦ by simp
  | cons i l ih =>
    refine ((NDef.eq ps a (.inl i)).or ih).of_iff fun v _ ↦ ?_
    simp

/-- **A name for `e₀ = e_{E₀}`**, fixed by `fix E₀`. -/
theorem exists_e₀Name (hS : CohenHull S) (hG : IsGenericM S G) (E₀ : Finset ℕ) :
    ∃ f, HSin S f ∧ valOf S G f = eOf S G E₀ ∧ fix E₀ ≤ cohenData.sym f := by
  let ι : Fin E₀.card → ℕ := fun i ↦ (E₀.equivFin.symm i).1
  have hι : ∀ n ∈ E₀, ∃ i, ι i = n := fun n hn ↦
    ⟨E₀.equivFin ⟨n, hn⟩, by simp [ι]⟩
  have hN := isTransitive_modelNOf (S := S) (G := G)
  let ps : Fin E₀.card → {x // x ∈ modelNOf S G} :=
    fun i ↦ ⟨aV S G (ι i), val_aName_mem_modelNOf hS _⟩
  have hR := ((NDef.mem ps (k := 2) (.inr 0) (.inr 1)).iff
    (NDef.memParams ps (k := 2) (.inr 0) (List.finRange _))).allN
  refine exists_name_of_ndef hG (fun i ↦ ⟨aName (ι i), hS.aName_mem _⟩)
    (fun i ↦ ⟨isName_aName _, hs_aName _⟩) ps (fun i ↦ by simp [ps, coll_aName hS]) hR
    (eOf_mem_N hG hS E₀) (fun z hz ↦ ?_) (fix E₀) fun i ↦
      (fix_anti (Finset.singleton_subset_iff.2 (E₀.equivFin.symm i).2)).trans
        (fix_le_sym_aName _)
  simp only [slotVal_inr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    List.mem_finRange, true_and, ps]
  constructor
  · intro H
    ext x
    rw [mem_eOf]
    constructor
    · intro hx
      obtain ⟨i, rfl⟩ := (H x (hN.mem_trans hx hz)).1 hx
      exact ⟨ι i, (E₀.equivFin.symm i).2, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨i, rfl⟩ := hι n hn
      exact (H _ (val_aName_mem_modelNOf hS _)).2 ⟨i, rfl⟩
  · rintro rfl x _
    rw [mem_eOf]
    constructor
    · rintro ⟨n, hn, rfl⟩
      obtain ⟨i, rfl⟩ := hι n hn
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨ι i, (E₀.equivFin.symm i).2, rfl⟩

/-! ### The family `F = {(e, p_e) : e ⊆ A}` in `N` -/

section Fam

variable (hG : IsGenericM S G) {P : LP} (hP : ParamsIn (modelNOf S G) P)
  (hh : IsIPS (modelNOf S G) P.h)
include hG hP

/-- `p_e = (Q_e[S_e], <_e)` exists in `N` (Separation). -/
theorem exists_isPZ {e : ZFSet.{0}} (he : e ∈ modelNOf S G) : ∃ p ∈ modelNOf S G, IsPZ hh e p := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hI := insertClosed_modelNOf hG
  have h0 := empty_mem_N hG
  have hX : ipsX P.h ∈ modelNOf S G := hh.ipsX_mem_N hN
  have hw : ∀ i, (![e] : Fin 1 → ZFSet.{0}) i ∈ modelNOf S G := fun i ↦ by
    fin_cases i; exact he
  have hs := sep_mem_N hG ((ndef_inSet hP hN hI h0 hh).subst (k := 2) ![.inr 1, .inr 0]) ![e] hw hX
  have hq : NDef (psOf hP) 2 fun v ↦ ∃ y ∈ modelNOf S G, ∃ y' ∈ modelNOf S G,
      v 0 = ZFSet.pair y y' ∧ InRelZ hh (v 1) y y' :=
    ((NDef.isPair (psOf hP) hN (k := 4) (.inr 2) (.inr 1) (.inr 0)).and
      ((ndef_inRel hP hN hI h0 hh).subst ![.inr 3, .inr 1, .inr 0])).exN.exN.of_iff
      fun v _ ↦ by simp
  have hr := sep_mem_N hG hq ![e] hw (prod_mem_N hG hX hX)
  refine ⟨_, pair_mem_N' hG hs hr, _, hs, _, hr, rfl, fun y _ ↦ ?_, fun q _ ↦ ?_⟩
  · simp only [ZFSet.mem_sep, slotVal_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1, h⟩⟩
  · simp only [ZFSet.mem_sep, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    obtain ⟨y, -, y', -, rfl, hrel⟩ := h
    exact ZFSet.pair_mem_prod.2 ⟨hrel.1.1, hrel.2.1.1⟩

omit hG hP in
theorem isPZ_unique {e p p' : ZFSet.{0}} (h₁ : IsPZ (N := modelNOf S G) hh e p)
    (h₂ : IsPZ hh e p') : p = p' := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  obtain ⟨s, hs, r, hr, rfl, hs1, hr1⟩ := h₁
  obtain ⟨s', hs', r', hr', rfl, hs1', hr1'⟩ := h₂
  have e1 : s = s' := by
    ext x
    exact ⟨fun hx ↦ (hs1' x (hN.mem_trans hx hs)).2 ((hs1 x (hN.mem_trans hx hs)).1 hx),
      fun hx ↦ (hs1 x (hN.mem_trans hx hs')).2 ((hs1' x (hN.mem_trans hx hs')).1 hx)⟩
  have e2 : r = r' := by
    ext x
    exact ⟨fun hx ↦ (hr1' x (hN.mem_trans hx hr)).2 ((hr1 x (hN.mem_trans hx hr)).1 hx),
      fun hx ↦ (hr1 x (hN.mem_trans hx hr')).2 ((hr1' x (hN.mem_trans hx hr')).1 hx)⟩
  rw [e1, e2]

/-- **The family is in `N`** (Power Set, Collection, Separation). -/
theorem exists_isFamZ : ∃ F ∈ modelNOf S G, IsFamZ hh F := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  have hI := insertClosed_modelNOf hG
  have h0 := empty_mem_N hG
  obtain ⟨PA, hPA, hPAi⟩ := powSub_mem_N hG hP.A
  have hR : NDef (psOf hP) 2 fun v ↦ ∃ p ∈ modelNOf S G, IsPZ hh (v 1) p ∧
      v 0 = ZFSet.pair (v 1) p :=
    (((ndef_isP hP hN hI h0 hh).subst (k := 3) ![.inr 2, .inr 0]).and
      (NDef.isPair (psOf hP) hN (.inr 1) (.inr 2) (.inr 0))).exN.of_iff fun v _ ↦ by simp
  obtain ⟨C, hC, hCi⟩ := repl_mem_N hG hR (m := 0) ![] (fun i ↦ i.elim0) hPA
    (fun x hx ↦ by
      have hxN := ((hPAi x).1 hx).1
      obtain ⟨p, hp, hpP⟩ := exists_isPZ hG hP hh hxN
      exact ⟨_, pair_mem_N' hG hxN hp, p, hp, by simpa using hpP, by simp⟩)
    (fun x _ y _ y' _ hy hy' ↦ by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hy hy'
      obtain ⟨p, -, hp, rfl⟩ := hy
      obtain ⟨p', -, hp', rfl⟩ := hy'
      rw [isPZ_unique hh hp hp'])
  refine ⟨C, hC, fun q hq ↦ ?_⟩
  rw [hCi]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨-, e, he, p, hp, hpP, rfl⟩
    obtain ⟨heN, heA⟩ := (hPAi e).1 he
    exact ⟨e, heN, fun x _ hx ↦ heA hx, p, hp, hpP, rfl⟩
  · rintro ⟨e, heN, heA, p, hp, hpP, rfl⟩
    exact ⟨hq, e, (hPAi e).2 ⟨heN, fun x hx ↦ heA x (hN.mem_trans hx heN) hx⟩, p, hp, hpP, rfl⟩

omit hG hP in
theorem isFamZ_unique {F F' : ZFSet.{0}} (hF : F ∈ modelNOf S G) (hF' : F' ∈ modelNOf S G)
    (h₁ : IsFamZ hh F) (h₂ : IsFamZ hh F') : F = F' := by
  have hN := isTransitive_modelNOf (S := S) (G := G)
  ext x
  exact ⟨fun hx ↦ (h₂ x (hN.mem_trans hx hF)).2 ((h₁ x (hN.mem_trans hx hF)).1 hx),
    fun hx ↦ (h₁ x (hN.mem_trans hx hF')).2 ((h₂ x (hN.mem_trans hx hF')).1 hx)⟩

end Fam

end OnbCohen.Hilbert
