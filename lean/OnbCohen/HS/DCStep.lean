import OnbCohen.HS.Instance
import OnbCohen.Forcing.Forcing
import OnbCohen.Cohen.DedekindFinite
import OnbCohen.Cohen.CC

/-!
# L11 step 1a: the DC-step formula `dcStepF` and density in `V` (Push H2c1)

Design `hs-design.md` §4, L11 step 1.

## Main definitions and results
* `totalOnB X R`: the bounded `Lset`-formula `∀ x ∈ X, ∃ y ∈ X, (x, y) ∈ R`.
* `dcStepF : Lset.BoundedFormula Empty 4` (variables `0 = z`, `1 = w`, `2 = X`, `3 = R`):
  `(z ∈ X ∧ ∀ x ∈ X, ∃ y ∈ X, (x, y) ∈ R) → (w ∈ X ∧ (z, w) ∈ R)`.
* `realize_dcStepF`: shallow twin for any transitive set `N` with real membership (`setStr N`).
* `exists_frc_dcStepF` (**D**): for every HS name `z`, any sets `X`, `R` and any condition `p`,
  some extension `q ⊇ p` and HS name `w` satisfy `code q ⊩ dcStepF[z, w, X, R]`.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Forcing.Named OnbCohen.Cohen

/-! ### The formula `dcStepF` -/

section Formula

/-- `∀ x ∈ X, ∃ y ∈ X, (x, y) ∈ R` as a bounded `Lset`-formula. -/
def totalOnB {n : ℕ} (X R : Fin n) : Lset.BoundedFormula Empty n :=
  ((memB (Fin.last n) X.castSucc).imp
    ((memB (Fin.last (n + 1)) X.castSucc.castSucc ⊓
      pairInB R.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n + 1))).ex)).all

/-- **`dcStepF(z, w, X, R)`** (variables `0 = z`, `1 = w`, `2 = X`, `3 = R`):
`(z ∈ X ∧ ∀ x ∈ X, ∃ y ∈ X, (x, y) ∈ R) → (w ∈ X ∧ (z, w) ∈ R)`. -/
def dcStepF : Lset.BoundedFormula Empty 4 :=
  (memB 0 2 ⊓ totalOnB 2 3).imp (memB 1 2 ⊓ pairInB 3 0 1)

end Formula

/-! ### Shallow twin in a transitive set with real membership -/

section SetModel

variable {N : ZFSet.{0}}

private theorem realize_memB_set {n : ℕ} (v : Empty → {x // x ∈ N})
    (xs : Fin n → {x // x ∈ N}) (i j : Fin n) :
    (letI := setStr N; (memB i j).Realize v xs) ↔ (xs i).1 ∈ (xs j).1 := Iff.rfl

private theorem realize_eqB_set {n : ℕ} (v : Empty → {x // x ∈ N})
    (xs : Fin n → {x // x ∈ N}) (i j : Fin n) :
    (letI := setStr N; (eqB i j).Realize v xs) ↔ xs i = xs j := Iff.rfl

private theorem realize_singB_set (hN : N.IsTransitive) {n : ℕ} (v : Empty → {x // x ∈ N})
    (xs : Fin n → {x // x ∈ N}) (u y : Fin n) :
    (letI := setStr N; (singB u y).Realize v xs) ↔ (xs u).1 = {(xs y).1} := by
  let := setStr N
  simp only [singB, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_memB_set, realize_eqB_set, Fin.snoc_last,
    Fin.snoc_castSucc]
  constructor
  · rintro ⟨hy, ht⟩
    ext t
    rw [ZFSet.mem_singleton]
    exact ⟨fun h ↦ congrArg Subtype.val (ht ⟨t, hN.mem_trans h (xs u).2⟩ h),
      fun h ↦ h ▸ hy⟩
  · intro h
    rw [h]
    exact ⟨ZFSet.mem_singleton.2 rfl, fun t ht ↦ Subtype.ext (ZFSet.mem_singleton.1 ht)⟩

private theorem realize_dblB_set (hN : N.IsTransitive) {n : ℕ} (v : Empty → {x // x ∈ N})
    (xs : Fin n → {x // x ∈ N}) (u y z : Fin n) :
    (letI := setStr N; (dblB u y z).Realize v xs) ↔ (xs u).1 = {(xs y).1, (xs z).1} := by
  let := setStr N
  simp only [dblB, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_memB_set, realize_eqB_set,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨⟨hy, hz⟩, ht⟩
    ext t
    rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases ht ⟨t, hN.mem_trans h (xs u).2⟩ h with h' | h'
      · exact Or.inl (congrArg Subtype.val h')
      · exact Or.inr (congrArg Subtype.val h')
    · rcases h with rfl | rfl
      exacts [hy, hz]
  · intro h
    rw [h]
    refine ⟨⟨ZFSet.mem_insert _ _, ZFSet.mem_insert_of_mem _ (ZFSet.mem_singleton.2 rfl)⟩,
      fun t ht ↦ ?_⟩
    rcases ZFSet.mem_insert_iff.1 ht with h' | h'
    · exact Or.inl (Subtype.ext h')
    · exact Or.inr (Subtype.ext (ZFSet.mem_singleton.1 h'))

private theorem realize_pairB_set (hN : N.IsTransitive) {n : ℕ} (v : Empty → {x // x ∈ N})
    (xs : Fin n → {x // x ∈ N}) (w y z : Fin n) :
    (letI := setStr N; (pairB w y z).Realize v xs) ↔
      (xs w).1 = ZFSet.pair (xs y).1 (xs z).1 := by
  let := setStr N
  simp only [pairB, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_imp,
    realize_memB_set, realize_singB_set hN, realize_dblB_set hN, Fin.snoc_last,
    Fin.snoc_castSucc]
  have hp : ∀ t, t ∈ ZFSet.pair (xs y).1 (xs z).1 ↔
      t = {(xs y).1} ∨ t = {(xs y).1, (xs z).1} :=
    fun t ↦ by simp [ZFSet.pair]
  constructor
  · rintro ⟨⟨hall, a, ha, ha'⟩, b, hb, hb'⟩
    ext t
    rw [hp]
    refine ⟨fun h ↦ hall ⟨t, hN.mem_trans h (xs w).2⟩ h, ?_⟩
    rintro (rfl | rfl)
    exacts [ha' ▸ ha, hb' ▸ hb]
  · intro h
    have h1 : ({(xs y).1} : ZFSet.{0}) ∈ (xs w).1 := h ▸ (hp _).2 (Or.inl rfl)
    have h2 : ({(xs y).1, (xs z).1} : ZFSet.{0}) ∈ (xs w).1 := h ▸ (hp _).2 (Or.inr rfl)
    refine ⟨⟨fun a ha ↦ (hp _).1 (h ▸ ha), ⟨_, hN.mem_trans h1 (xs w).2⟩, h1, rfl⟩,
      ⟨_, hN.mem_trans h2 (xs w).2⟩, h2, rfl⟩

theorem realize_pairInB_set (hN : N.IsTransitive) {n : ℕ} (v : Empty → {x // x ∈ N})
    (xs : Fin n → {x // x ∈ N}) (x y z : Fin n) :
    (letI := setStr N; (pairInB x y z).Realize v xs) ↔
      ZFSet.pair (xs y).1 (xs z).1 ∈ (xs x).1 := by
  let := setStr N
  simp only [pairInB, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    realize_memB_set, realize_pairB_set hN, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨w, hw, he⟩
    exact he ▸ hw
  · intro h
    exact ⟨⟨_, hN.mem_trans h (xs x).2⟩, h, rfl⟩

theorem realize_totalOnB_set (hN : N.IsTransitive) {n : ℕ} (v : Empty → {x // x ∈ N})
    (xs : Fin n → {x // x ∈ N}) (X R : Fin n) :
    (letI := setStr N; (totalOnB X R).Realize v xs) ↔
      ∀ x ∈ (xs X).1, ∃ y ∈ (xs X).1, ZFSet.pair x y ∈ (xs R).1 := by
  let := setStr N
  simp only [totalOnB, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_memB_set,
    realize_pairInB_set hN, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h x hx
    obtain ⟨y, hyX, hxy⟩ := h ⟨x, hN.mem_trans hx (xs X).2⟩ hx
    exact ⟨y.1, hyX, hxy⟩
  · intro h x hx
    obtain ⟨y, hyX, hxy⟩ := h x.1 hx
    exact ⟨⟨y, hN.mem_trans hyX (xs X).2⟩, hyX, hxy⟩

/-- **Shallow twin of `dcStepF`** for any transitive set `N` with real membership. -/
theorem realize_dcStepF {N : ZFSet.{0}} (hN : N.IsTransitive) (z w X R : {x // x ∈ N}) :
    (letI := setStr N; dcStepF.Realize default ![z, w, X, R]) ↔
      ((z.1 ∈ X.1 ∧ ∀ x ∈ X.1, ∃ y ∈ X.1, ZFSet.pair x y ∈ R.1) →
        (w.1 ∈ X.1 ∧ ZFSet.pair z.1 w.1 ∈ R.1)) := by
  let := setStr N
  simp only [dcStepF, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    realize_memB_set, realize_totalOnB_set hN, realize_pairInB_set hN]
  rfl

end SetModel

/-! ### Congruence of forcing for `pairInB` and density of `dcStepF` in `V` -/

section Density

private theorem frc_memB_apply {n : ℕ} (p : ZFSet.{0}) (xs : Fin n → ZFSet.{0}) (i j : Fin n) :
    hsData.Frc p (memB i j) default xs ↔ hsData.frcMem p (xs i) (xs j) := Iff.rfl

private theorem frc_eqB_apply {n : ℕ} (p : ZFSet.{0}) (xs : Fin n → ZFSet.{0}) (i j : Fin n) :
    hsData.Frc p (eqB i j) default xs ↔ hsData.frcEq p (xs i) (xs j) := Iff.rfl

private theorem frc_singB_congr {n m : ℕ} {p : ZFSet.{0}} (hp : p ∈ hsData.P)
    {xs : Fin n → ZFSet.{0}} {xs' : Fin m → ZFSet.{0}}
    {u y : Fin n} {u' y' : Fin m} (hu : xs u = xs' u') (hy : xs y = xs' y') :
    hsData.Frc p (singB u y) default xs ↔ hsData.Frc p (singB u' y') default xs' := by
  simp only [singB, hsData.frc_inf hp, frc_all, frc_imp, frc_memB_apply, frc_eqB_apply,
    Fin.snoc_last, Fin.snoc_castSucc, hu, hy]

private theorem frc_dblB_congr {n m : ℕ} {p : ZFSet.{0}} (hp : p ∈ hsData.P)
    {xs : Fin n → ZFSet.{0}} {xs' : Fin m → ZFSet.{0}}
    {u y z : Fin n} {u' y' z' : Fin m}
    (hu : xs u = xs' u') (hy : xs y = xs' y') (hz : xs z = xs' z') :
    hsData.Frc p (dblB u y z) default xs ↔ hsData.Frc p (dblB u' y' z') default xs' := by
  simp only [dblB, hsData.frc_inf hp, frc_all, frc_imp, frc_memB_apply,
    Fin.snoc_last, Fin.snoc_castSucc]
  rw [hu, hy, hz]
  refine and_congr Iff.rfl (forall_congr' fun σ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ forall_congr' fun q ↦ forall_congr' fun hq ↦
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_)
  simp only [hsData.frc_sup hq, SymForcingData.DenseBelow, frc_eqB_apply,
    Fin.snoc_last, Fin.snoc_castSucc, hy, hz]

private theorem frc_pairB_congr {n m : ℕ} {p : ZFSet.{0}} (hp : p ∈ hsData.P)
    {xs : Fin n → ZFSet.{0}} {xs' : Fin m → ZFSet.{0}}
    {w y z : Fin n} {w' y' z' : Fin m}
    (hw : xs w = xs' w') (hy : xs y = xs' y') (hz : xs z = xs' z') :
    hsData.Frc p (pairB w y z) default xs ↔ hsData.Frc p (pairB w' y' z') default xs' := by
  simp only [pairB, hsData.frc_inf hp]
  refine and_congr (and_congr ?_ ?_) ?_
  · simp only [frc_all, frc_imp, frc_memB_apply, Fin.snoc_last, Fin.snoc_castSucc, hw]
    refine forall_congr' fun σ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
      forall_congr' fun q ↦ forall_congr' fun hq ↦ forall_congr' fun _ ↦
      forall_congr' fun _ ↦ ?_
    simp only [hsData.frc_sup hq, SymForcingData.DenseBelow]
    refine forall_congr' fun r ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
      exists_congr fun s ↦ and_congr_right fun hs ↦ and_congr Iff.rfl (or_congr ?_ ?_)
    · exact frc_singB_congr hs (by simp) (by simp [hy])
    · exact frc_dblB_congr hs (by simp) (by simp [hy]) (by simp [hz])
  · simp only [frc_ex, SymForcingData.DenseBelow]
    refine forall_congr' fun q ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
      exists_congr fun r ↦ and_congr_right fun hr ↦ and_congr Iff.rfl
        (exists_congr fun σ ↦ and_congr Iff.rfl (and_congr Iff.rfl ?_))
    simp only [hsData.frc_inf hr, frc_memB_apply, Fin.snoc_last, Fin.snoc_castSucc, hw]
    exact and_congr Iff.rfl (frc_singB_congr hr (by simp) (by simp [hy]))
  · simp only [frc_ex, SymForcingData.DenseBelow]
    refine forall_congr' fun q ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
      exists_congr fun r ↦ and_congr_right fun hr ↦ and_congr Iff.rfl
        (exists_congr fun σ ↦ and_congr Iff.rfl (and_congr Iff.rfl ?_))
    simp only [hsData.frc_inf hr, frc_memB_apply, Fin.snoc_last, Fin.snoc_castSucc, hw]
    exact and_congr Iff.rfl (frc_dblB_congr hr (by simp) (by simp [hy]) (by simp [hz]))

private theorem frc_pairInB_congr {n m : ℕ} {p : ZFSet.{0}}
    {xs : Fin n → ZFSet.{0}} {xs' : Fin m → ZFSet.{0}}
    {x y z : Fin n} {x' y' z' : Fin m}
    (hx : xs x = xs' x') (hy : xs y = xs' y') (hz : xs z = xs' z') :
    hsData.Frc p (pairInB x y z) default xs ↔ hsData.Frc p (pairInB x' y' z') default xs' := by
  simp only [pairInB, frc_ex, SymForcingData.DenseBelow]
  refine forall_congr' fun q ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    exists_congr fun r ↦ and_congr_right fun hr ↦ and_congr Iff.rfl
      (exists_congr fun σ ↦ and_congr Iff.rfl (and_congr Iff.rfl ?_))
  simp only [hsData.frc_inf hr, frc_memB_apply, Fin.snoc_last, Fin.snoc_castSucc, hx]
  exact and_congr Iff.rfl (frc_pairB_congr hr (by simp) (by simp [hy]) (by simp [hz]))

/-- **(D) Density of `dcStepF` in `V`.** For every HS name `z`, any `X`, `R` and any condition `p`,
some extension `q ⊇ p` and HS name `w` satisfy `code q ⊩ dcStepF[z, w, X, R]`. -/
theorem exists_frc_dcStepF {z : ZFSet.{0}} (hz : hsData.IsName z ∧ hsData.HS z)
    (X R : ZFSet.{0}) (p : HCond) :
    ∃ q : HCond, p ⊆ q ∧ ∃ w, hsData.IsName w ∧ hsData.HS w ∧
      hsData.Frc (code q) dcStepF default ![z, w, X, R] := by
  let hyp : Lset.BoundedFormula Empty 4 := memB 0 2 ⊓ totalOnB 2 3
  obtain ⟨p', hp'P, hp'le, hdec⟩ :=
    hsData.exists_decide (code_mem_hsP p) hyp default ![z, z, X, R]
  obtain ⟨q₀, rfl⟩ := mem_hsP.1 hp'P
  have hpq₀ : p ⊆ q₀ := le_code_iff.1 hp'le
  rcases hdec with hpos | hneg
  · obtain ⟨hzX, htot⟩ := (hsData.frc_inf (code_mem_hsP q₀) _ _ _ _).1 hpos
    have hex : hsData.Frc (code q₀)
        ((memB (Fin.last 5) ((2 : Fin 4).castSucc).castSucc ⊓
          pairInB ((3 : Fin 4).castSucc).castSucc (Fin.last 4).castSucc (Fin.last 5)).ex)
        default (Fin.snoc ![z, z, X, R] z) :=
      htot z hz.1 hz.2 (code q₀) (code_mem_hsP q₀) (hsData.le_refl _ (code_mem_hsP q₀)) hzX
    obtain ⟨r, hrP, hrle, w, hw1, hw2, hbody⟩ :=
      (hsData.frc_ex _ _ _ _).1 hex (code q₀) (code_mem_hsP q₀)
        (hsData.le_refl _ (code_mem_hsP q₀))
    obtain ⟨q, rfl⟩ := mem_hsP.1 hrP
    have hpq : p ⊆ q := le_code_iff.1
      (hsData.le_trans _ (code_mem_hsP q) _ (code_mem_hsP q₀) _ (code_mem_hsP p) hrle hp'le)
    obtain ⟨hwX, hzwR⟩ := (hsData.frc_inf (code_mem_hsP q) _ _ _ _).1 hbody
    have hzwR' : hsData.Frc (code q) (pairInB 3 0 1) default ![z, w, X, R] :=
      (frc_pairInB_congr (by simp) (by simp) (by simp)).1 hzwR
    have hconc : hsData.Frc (code q) (memB 1 2 ⊓ pairInB 3 0 1) default ![z, w, X, R] :=
      (hsData.frc_inf (code_mem_hsP q) _ _ _ _).2 ⟨hwX, hzwR'⟩
    exact ⟨q, hpq, w, hw1, hw2, fun s hs hsq _ ↦
      hsData.frc_mono (code_mem_hsP q) hs hsq _ _ _ hconc⟩
  · exact ⟨q₀, hpq₀, z, hz.1, hz.2, fun r hr hrq hhyp ↦ False.elim (hneg r hr hrq hhyp)⟩

end Density

end OnbCohen.HS
