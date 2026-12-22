import OnbCohen.Cohen.Identify

/-!
# `A` is Dedekind-finite in `N` (Push 20a)

Design `stage3-design.md` §12 item 2. For any hull `S` with `CohenHull S` and any generic `G`:
`A = Ȧ^G` is infinite in `N = modelNOf S G` (`n ↦ aₙ` is injective) and **no injection
`ω → A` lies in `N`** (`no_injection`).

Route (audit O10: compare conditions via F1 and a common extension, never move `G`):
* `f = ḟ^G` with `fix E ≤ sym ḟ`; pick `k` with `f(k) = aₙ`, `n ∉ E`.
* `ψ(x, y, z) := ∀ z', pair y z' ∈ x ↔ z' = z` (`psiF`, de Bruijn, pairs spelled out by bounded
  formulas, so `realize_psiF` needs only transitivity of `N`). `N ⊨ ψ[f, k, aₙ]`, so by the truth
  lemma some `p = code c` with `coll p ∈ G` forces `ψ[ḟ, ǩ, ȧₙ]`.
* `n' ∉ E ∪ rows c ∪ {n}`, `π = (n n') ∈ fix E`; F1 gives `π c ⊩ ψ[ḟ, ǩ, ȧₙ']`; `q = c ∪ π c`
  forces both (`frc_mono`).
* `not_frc_psi_two`: no condition forces both. Take a generic `G'` **through `q`**
  (`genericGFrom`, the Rasiowa–Sikorski ideal started at `q`); by the truth lemma `N[G']` has
  `ḟ^{G'}(k) = aₙ^{G'}` and `ḟ^{G'}(k) = aₙ'^{G'}`, contradicting `val_aName_injective` for `G'`.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.Forcing.SymForcingData

variable {𝒢 : Type} [Group 𝒢] {D : SymForcingData 𝒢}

/-! ### A generic filter through any condition -/

section GenericFrom

variable (S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0}) [Countable S]

/-- The Rasiowa–Sikorski ideal starting at a condition `c` of `M`. -/
noncomputable def genericIdealFrom (c : CondM S) : Order.Ideal (CondM S) :=
  @Order.idealOfCofinals _ _ c _ (encMM S) (genCofinal S)

/-- A generic filter containing the condition `c`. -/
def genericGFrom (c : CondM S) : Set (Hull.Model S) :=
  {w | ∃ h : PM S w, (⟨w, h⟩ : CondM S) ∈ genericIdealFrom S c}

theorem mem_genericGFrom (c : CondM S) : c.1 ∈ genericGFrom S c := by
  let _ := encMM S
  exact ⟨c.pm, Order.mem_idealOfCofinals _ _⟩

/-- **Every condition of `M` lies in some generic filter.** -/
theorem isGenericM_genericGFrom (c : CondM S) : IsGenericM S (genericGFrom S c) := by
  let _ := encMM S
  have meets : ∀ p ∈ genericGFrom S c, ∀ x, DenseBelowM S x p →
      ∃ q ∈ genericGFrom S c, q.1 ∈ x.1 ∧ leM S q p := by
    rintro p ⟨hp, hpG⟩ x hx
    obtain ⟨q, hqD, hqG⟩ := Order.cofinal_meets_idealOfCofinals c (genCofinal S) (x, p)
    obtain ⟨r, hrG, hqr, hpr⟩ := (genericIdealFrom S c).directed q hqG ⟨p, hp⟩ hpG
    rcases hqD with h | h | h
    · exact ⟨q.1, ⟨q.pm, hqG⟩, h⟩
    · exact (h ⟨r.1, r.pm, hqr, hpr⟩).elim
    · exact (h ⟨hp, hx⟩).elim
  have hone : oneC S ∈ genericGFrom S c :=
    ⟨PM_oneC S, (genericIdealFrom S c).lower
      (show (⟨oneC S, PM_oneC S⟩ : CondM S) ≤ c from leM_oneC S c.pm)
      (Order.mem_idealOfCofinals _ _)⟩
  refine ⟨fun p hp ↦ hp.1, ?_, ?_, hone, meets, ?_⟩
  · rintro p ⟨hp, hpG⟩ q hq hpq
    exact ⟨hq, (genericIdealFrom S c).lower (show (⟨q, hq⟩ : CondM S) ≤ ⟨p, hp⟩ from hpq) hpG⟩
  · rintro p ⟨hp, hpG⟩ q ⟨hq, hqG⟩
    obtain ⟨r, hrG, hpr, hqr⟩ := (genericIdealFrom S c).directed _ hpG _ hqG
    exact ⟨r.1, ⟨r.pm, hrG⟩, hpr, hqr⟩
  · intro x hx
    obtain ⟨q, hqG, hqx, -⟩ := meets (oneC S) hone x (hx.denseBelowM S _)
    exact ⟨q, hqG, hqx⟩

end GenericFrom

end OnbCohen.Forcing.SymForcingData

namespace OnbCohen.Cohen

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData

/-! ### The formula `ψ(x, y, z)`: "`x` maps `y` to `z` and only to `z`" -/

section Formula

/-- The bound variable `i` as a term. -/
abbrev bv {n : ℕ} (i : Fin n) : Lset.Term (Empty ⊕ Fin n) := Term.var (Sum.inr i)

/-- `i ∈ j`. -/
def memB {n : ℕ} (i j : Fin n) : Lset.BoundedFormula Empty n := Term.mem (bv i) (bv j)

/-- `i = j`. -/
def eqB {n : ℕ} (i j : Fin n) : Lset.BoundedFormula Empty n := (bv i).bdEqual (bv j)

/-- `u = {y}`, bounded: `y ∈ u ∧ ∀ t ∈ u, t = y`. -/
def singB {n : ℕ} (u y : Fin n) : Lset.BoundedFormula Empty n :=
  memB y u ⊓ ((memB (Fin.last n) u.castSucc).imp (eqB (Fin.last n) y.castSucc)).all

/-- `u = {y, z}`, bounded: `y ∈ u ∧ z ∈ u ∧ ∀ t ∈ u, t = y ∨ t = z`. -/
def dblB {n : ℕ} (u y z : Fin n) : Lset.BoundedFormula Empty n :=
  memB y u ⊓ memB z u ⊓ ((memB (Fin.last n) u.castSucc).imp
    (eqB (Fin.last n) y.castSucc ⊔ eqB (Fin.last n) z.castSucc)).all

/-- `w = pair y z = {{y}, {y, z}}`, bounded. -/
def pairB {n : ℕ} (w y z : Fin n) : Lset.BoundedFormula Empty n :=
  ((memB (Fin.last n) w.castSucc).imp
      (singB (Fin.last n) y.castSucc ⊔ dblB (Fin.last n) y.castSucc z.castSucc)).all ⊓
    (memB (Fin.last n) w.castSucc ⊓ singB (Fin.last n) y.castSucc).ex ⊓
    (memB (Fin.last n) w.castSucc ⊓ dblB (Fin.last n) y.castSucc z.castSucc).ex

/-- `pair y z ∈ x`. -/
def pairInB {n : ℕ} (x y z : Fin n) : Lset.BoundedFormula Empty n :=
  (memB (Fin.last n) x.castSucc ⊓ pairB (Fin.last n) y.castSucc z.castSucc).ex

/-- **`ψ(x, y, z)`** (variables `0, 1, 2`): `∀ z', pair y z' ∈ x ↔ z' = z`. -/
def psiF : Lset.BoundedFormula Empty 3 :=
  ((pairInB 0 1 (Fin.last 3)).iff (eqB (Fin.last 3) 2)).all

end Formula

/-! ### Realizing `ψ` in `N` -/

section Realize

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

theorem realize_memB {n : ℕ} (v : Empty → NOf S G) (xs : Fin n → NOf S G) (i j : Fin n) :
    (memB i j).Realize v xs ↔ (xs i).1 ∈ (xs j).1 := Iff.rfl

theorem realize_eqB {n : ℕ} (v : Empty → NOf S G) (xs : Fin n → NOf S G) (i j : Fin n) :
    (eqB i j).Realize v xs ↔ xs i = xs j := Iff.rfl

theorem mem_N_of_mem {a : NOf S G} {z : ZFSet.{0}} (h : z ∈ a.1) : z ∈ modelNOf S G :=
  isTransitive_modelNOf.mem_trans h a.2

theorem realize_singB {n : ℕ} (v : Empty → NOf S G) (xs : Fin n → NOf S G) (u y : Fin n) :
    (singB u y).Realize v xs ↔ (xs u).1 = {(xs y).1} := by
  simp only [singB, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, realize_memB, realize_eqB, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨hy, ht⟩
    ext t
    rw [ZFSet.mem_singleton]
    exact ⟨fun h ↦ congrArg Subtype.val (ht ⟨t, mem_N_of_mem h⟩ h), fun h ↦ h ▸ hy⟩
  · intro h
    rw [h]
    refine ⟨ZFSet.mem_singleton.2 rfl, fun t ht ↦ Subtype.ext (ZFSet.mem_singleton.1 ht)⟩

theorem realize_dblB {n : ℕ} (v : Empty → NOf S G) (xs : Fin n → NOf S G) (u y z : Fin n) :
    (dblB u y z).Realize v xs ↔ (xs u).1 = {(xs y).1, (xs z).1} := by
  simp only [dblB, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_memB, realize_eqB,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨⟨hy, hz⟩, ht⟩
    ext t
    rw [ZFSet.mem_insert_iff, ZFSet.mem_singleton]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases ht ⟨t, mem_N_of_mem h⟩ h with h' | h'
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

theorem realize_pairB {n : ℕ} (v : Empty → NOf S G) (xs : Fin n → NOf S G) (w y z : Fin n) :
    (pairB w y z).Realize v xs ↔ (xs w).1 = ZFSet.pair (xs y).1 (xs z).1 := by
  simp only [pairB, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_imp,
    realize_memB, realize_singB, realize_dblB, Fin.snoc_last, Fin.snoc_castSucc]
  have hp : ∀ t, t ∈ ZFSet.pair (xs y).1 (xs z).1 ↔ t = {(xs y).1} ∨ t = {(xs y).1, (xs z).1} :=
    fun t ↦ by simp [ZFSet.pair]
  constructor
  · rintro ⟨⟨hall, a, ha, ha'⟩, b, hb, hb'⟩
    ext t
    rw [hp]
    refine ⟨fun h ↦ hall ⟨t, mem_N_of_mem h⟩ h, ?_⟩
    rintro (rfl | rfl)
    exacts [ha' ▸ ha, hb' ▸ hb]
  · intro h
    have h1 : ({(xs y).1} : ZFSet.{0}) ∈ (xs w).1 := h ▸ (hp _).2 (Or.inl rfl)
    have h2 : ({(xs y).1, (xs z).1} : ZFSet.{0}) ∈ (xs w).1 := h ▸ (hp _).2 (Or.inr rfl)
    refine ⟨⟨fun a ha ↦ (hp _).1 (h ▸ ha), ⟨_, mem_N_of_mem h1⟩, h1, rfl⟩,
      ⟨_, mem_N_of_mem h2⟩, h2, rfl⟩

theorem realize_pairInB {n : ℕ} (v : Empty → NOf S G) (xs : Fin n → NOf S G) (x y z : Fin n) :
    (pairInB x y z).Realize v xs ↔ ZFSet.pair (xs y).1 (xs z).1 ∈ (xs x).1 := by
  simp only [pairInB, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    realize_memB, realize_pairB, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨w, hw, he⟩
    exact he ▸ hw
  · intro h
    exact ⟨⟨_, mem_N_of_mem h⟩, h, rfl⟩

/-- **`ψ` in `N`.** -/
theorem realize_psiF (v : Empty → NOf S G) (xs : Fin 3 → NOf S G) :
    psiF.Realize v xs ↔ ∀ z' : NOf S G, ZFSet.pair (xs 1).1 z'.1 ∈ (xs 0).1 ↔ z' = xs 2 := by
  simp only [psiF, BoundedFormula.realize_all, BoundedFormula.realize_iff, realize_pairInB,
    realize_eqB, Fin.snoc_last]
  exact Iff.rfl

end Realize

/-! ### Comparing two conditions through a generic filter containing their union -/

section Main

variable {S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0}} [Countable S]

/-- The check name of `natZ k` as a hull element. -/
noncomputable def chkK (S : (Lset.sum (Lfrc cohenData)).ElementarySubstructure ZFSet.{0})
    (k : ℕ) : S :=
  ⟨cohenData.chk (natZ k), chk_mem_hull S (Hull.natZ_mem S k)⟩

theorem coll_chkK (k : ℕ) : (coll S (chkK S k)).1 = cohenData.chk (natZ k) := by
  have hc := coll_chk S ⟨natZ k, Hull.natZ_mem S k⟩
  rw [oneC_val S, show (coll S ⟨natZ k, Hull.natZ_mem S k⟩).1 = natZ k from
    Hull.collapse_natZ S k] at hc
  exact hc

theorem val_coll_chkK {G : Set (Hull.Model S)} (hG : IsGenericM S G) (k : ℕ) :
    val (GzOf S G) (coll S (chkK S k)).1 = natZ k := by
  rw [coll_chkK]
  exact cohenData.val_chk (one_mem_GzOf hG) _

/-- The three hull names `ḟ, ǩ, ȧₙ`. -/
noncomputable def triple (hS : CohenHull S) (fd : S) (k n : ℕ) : Fin 3 → S :=
  ![fd, chkK S k, ⟨aName n, hS.aName_mem n⟩]

omit [Countable S] in
theorem triple_val (hS : CohenHull S) (fd : S) (k n : ℕ) :
    (fun i ↦ (triple hS fd k n i).1) = ![fd.1, cohenData.chk (natZ k), aName n] := by
  funext i
  fin_cases i <;> rfl

omit [Countable S] in
theorem triple_names (hS : CohenHull S) {fd : S} (hfd : cohenData.IsName fd.1 ∧ cohenData.HS fd.1)
    (k n : ℕ) (i : Fin 3) :
    cohenData.IsName (triple hS fd k n i).1 ∧ cohenData.HS (triple hS fd k n i).1 := by
  fin_cases i
  · exact hfd
  · exact ⟨cohenData.isName_check _, cohenData.hs_check _⟩
  · exact ⟨isName_aName n, hs_aName n⟩

/-- **No condition forces `ψ[ḟ, ǩ, ȧₙ]` and `ψ[ḟ, ǩ, ȧₙ']` for `n ≠ n'`**: otherwise, in the
extension by a generic filter through that condition, `ḟ^G` would map `k` to both `aₙ` and `aₙ'`,
which are distinct. -/
theorem not_frc_psi_two (hS : CohenHull S) {fd : S}
    (hfd : cohenData.IsName fd.1 ∧ cohenData.HS fd.1) {k n n' : ℕ} (hn : n ≠ n')
    (q : Cond Bool)
    (h1 : cohenData.Frc (code q) psiF default ![fd.1, cohenData.chk (natZ k), aName n])
    (h2 : cohenData.Frc (code q) psiF default ![fd.1, cohenData.chk (natZ k), aName n']) :
    False := by
  let c : CondM S := ⟨coll S ⟨code q, code_mem_hull S q⟩,
    (PM_collapse S _).2 (code_mem_cohenP q)⟩
  have hG := isGenericM_genericGFrom S c
  have hc := mem_genericGFrom S c
  have r1 := (truth_lemma hG psiF (triple hS fd k n) (triple_names hS hfd k n)).2
    ⟨_, hc, by rw [triple_val]; exact h1⟩
  have r2 := (truth_lemma hG psiF (triple hS fd k n') (triple_names hS hfd k n')).2
    ⟨_, hc, by rw [triple_val]; exact h2⟩
  rw [realize_psiF] at r1 r2
  have e := (r1 _).1 ((r2 _).2 rfl)
  have e' := congrArg Subtype.val e
  simp only [triple, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at e'
  rw [coll_aName hS, coll_aName hS] at e'
  exact hn (val_aName_injective hS hG e').symm


/-- **No injection `ω → A` lies in `N`.** For a hull `S` with `CohenHull S` and any generic `G`,
no `f ∈ N` is the graph (a set of Kuratowski pairs) of an injective function from `ω` to
`A = Ȧ^G`. -/
theorem no_injection (hS : CohenHull S) {G : Set (Hull.Model S)} (hG : IsGenericM S G) :
    ¬ ∃ f ∈ modelNOf S G,
      (∀ k ∈ ZFSet.omega, ∃ y ∈ val (GzOf S G) bigA, ZFSet.pair k y ∈ f) ∧
      (∀ k y y', ZFSet.pair k y ∈ f → ZFSet.pair k y' ∈ f → y = y') ∧
      (∀ k k' y, ZFSet.pair k y ∈ f → ZFSet.pair k' y ∈ f → k = k') := by
  rintro ⟨f, hfN, htot, hfun, hinj⟩
  obtain ⟨fd, hfd1, hfd2, rfl⟩ := mem_modelNOf.1 hfN
  obtain ⟨E, hE⟩ := mem_cohenData_F.1 ((cohenData.hs_iff _).1 hfd2).1
  -- `g k` is the index of `f(k)`
  have hex : ∀ k : ℕ, ∃ n, ZFSet.pair (natZ k) (val (GzOf S G) (aName n)) ∈
      val (GzOf S G) (coll S fd).1 := fun k ↦ by
    obtain ⟨y, hy, hky⟩ := htot (natZ k) (mem_omega_iff.2 ⟨k, rfl⟩)
    obtain ⟨n, rfl⟩ := (mem_val_bigA hG y).1 hy
    exact ⟨n, hky⟩
  choose g hg using hex
  have hginj : Function.Injective g := fun k k' h ↦ by
    have := hinj _ _ _ (hg k) (h ▸ hg k')
    exact natZ_injective this
  obtain ⟨n, ⟨k, rfl⟩, hnE⟩ := (Set.infinite_range_of_injective hginj).exists_notMem_finset E
  -- `N ⊨ ψ[f, k, a_{g k}]`
  have hψ : psiF.Realize (default : Empty → NOf S G) (fun i ↦ (⟨val (GzOf S G)
      (coll S (triple hS fd k (g k) i)).1, val_coll_mem_modelNOf (triple_names hS ⟨hfd1, hfd2⟩
        k (g k) i).1 (triple_names hS ⟨hfd1, hfd2⟩ k (g k) i).2⟩ : NOf S G)) := by
    rw [realize_psiF]
    intro z'
    change ZFSet.pair (val (GzOf S G) (coll S (chkK S k)).1) z'.1 ∈ val (GzOf S G) (coll S fd).1
      ↔ z' = ⟨val (GzOf S G) (coll S ⟨aName (g k), hS.aName_mem _⟩).1, _⟩
    rw [Subtype.ext_iff, val_coll_chkK hG]
    dsimp only
    rw [coll_aName hS]
    exact ⟨fun h ↦ hfun _ _ _ h (hg k), fun h ↦ h ▸ hg k⟩
  obtain ⟨p, hpG, hp⟩ := (truth_lemma hG psiF _ (triple_names hS ⟨hfd1, hfd2⟩ k (g k))).1 hψ
  rw [triple_val] at hp
  obtain ⟨c, hc⟩ := mem_cohenP.1 (Gp_P hG hpG)
  rw [← hc] at hp
  -- a fresh row `n'`
  obtain ⟨n', hn'⟩ := Infinite.exists_notMem_finset (E ∪ c.rows ∪ {g k})
  simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hn'
  obtain ⟨⟨hn'E, hn'c⟩, hn'n⟩ := hn'
  have hπ : Equiv.swap (g k) n' ∈ fix E := mem_fix.2 fun m hm ↦
    Equiv.swap_apply_of_ne_of_ne (fun h ↦ hnE (h ▸ hm)) (fun h ↦ hn'E (h ▸ hm))
  have hfix : cohenData.actName (Equiv.swap (g k) n') fd.1 = fd.1 := hE hπ
  -- F1 for `π = (g k  n')`
  have hcP : code c ∈ cohenData.P := code_mem_cohenP c
  have hF1 := (cohenData.frc_actName_iff (Equiv.swap (g k) n') hcP psiF (v := default)
    (xs := ![fd.1, cohenData.chk (natZ k), aName (g k)]) (fun a ↦ a.elim)
    (fun i ↦ congrFun (triple_val hS fd k (g k)) i ▸
      (triple_names hS ⟨hfd1, hfd2⟩ k (g k) i).1)).1 hp
  have e1 : cohenData.actName (Equiv.swap (g k) n') ∘ (default : Empty → ZFSet.{0}) = default :=
    funext fun a ↦ a.elim
  have e2 : cohenData.actName (Equiv.swap (g k) n') ∘
      ![fd.1, cohenData.chk (natZ k), aName (g k)] =
      ![fd.1, cohenData.chk (natZ k), aName n'] := by
    funext i
    fin_cases i
    · exact hfix
    · exact cohenData.actName_check _ _
    · simp [actName_aName]
  rw [e1, e2, cohenData_act, cact_code] at hF1
  -- the common extension `c ∪ π c`
  have hcomp := compatible_swap_smul (n := g k) hn'c
  have hq1 := cohenData.frc_mono hcP (code_mem_cohenP _)
    (le_code_iff.2 (Cond.subset_union_left c (Equiv.swap (g k) n' • c))) psiF default _ hp
  have hq2 := cohenData.frc_mono (code_mem_cohenP _) (code_mem_cohenP _)
    (le_code_iff.2 (Cond.subset_union_right hcomp)) psiF default _ hF1
  exact not_frc_psi_two hS ⟨hfd1, hfd2⟩ (Ne.symm hn'n) _ hq1 hq2


/-- **`A` is infinite**: its elements are the pairwise distinct `aₙ`. -/
theorem val_bigA_infinite (hS : CohenHull S) {G : Set (Hull.Model S)} (hG : IsGenericM S G) :
    {z | z ∈ val (GzOf S G) bigA}.Infinite := by
  have he : {z | z ∈ val (GzOf S G) bigA} = Set.range fun n ↦ val (GzOf S G) (aName n) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_range, mem_val_bigA hG, eq_comm]
  rw [he]
  exact Set.infinite_range_of_injective (val_aName_injective hS hG)

end Main

/-- **Push 20a summary.** For `S = cohenHull` and `G = genericG S`, in `N = modelNOf S G`:
`A = Ȧ^G ∈ N`, `A = {aₙ : n ∈ ℕ}` with `n ↦ aₙ` injective (so `A` is infinite), and no injection
`ω → A` (as a set of Kuratowski pairs) lies in `N`: `A` is infinite but Dedekind-finite in `N`. -/
theorem dedekind_finite_summary :
    let G := genericG cohenHull
    let A := val (GzOf cohenHull G) bigA
    A ∈ modelNOf cohenHull G ∧
      (∀ z, z ∈ A ↔ ∃ n, z = val (GzOf cohenHull G) (aName n)) ∧
      Function.Injective (fun n ↦ val (GzOf cohenHull G) (aName n)) ∧
      {z | z ∈ A}.Infinite ∧
      ¬ ∃ f ∈ modelNOf cohenHull G,
        (∀ k ∈ ZFSet.omega, ∃ y ∈ A, ZFSet.pair k y ∈ f) ∧
        (∀ k y y', ZFSet.pair k y ∈ f → ZFSet.pair k y' ∈ f → y = y') ∧
        (∀ k k' y, ZFSet.pair k y ∈ f → ZFSet.pair k' y ∈ f → k = k') := by
  have hG := isGenericM_genericG cohenHull
  exact ⟨val_bigA_mem_modelNOf cohenHull_spec, mem_val_bigA hG,
    val_aName_injective cohenHull_spec hG, val_bigA_infinite cohenHull_spec hG,
    no_injection cohenHull_spec hG⟩

end OnbCohen.Cohen
