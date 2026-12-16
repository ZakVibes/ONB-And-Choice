import OnbCohen.HS.DCOrbit
import OnbCohen.HS.TailDrop

/-!
# L11 step 4 (in `V`): the enumerating name `Ė` (Push H2d)

Design `hs-design.md` §11 C3 (with amendments).

## Main definitions
* `restrictPermLT α π`: agrees with `π` below `α` and is the identity from `α` on.
* `mkRowCond α m ks ls hlt`: the finite condition mapping `(α, 0, ks j)` to `Sum.inr (ls j)`
  for `j : Fin m` (legal because every `ls j` has stage `< α`).
* `EnumIdx c g ls`, `enumCond`, `enumName`: the enumerating name
  `Ė = {(opN (chk (natZ (encode (i, ks)))) (π · g i), code (π • q₀(i, ks))) :
    g i ∈ c, ks.Nodup, ks.length = (ls i).length, π ∈ fix (insert (α, 0) E)}`,
  where `opN := Cohen.pairName hsData`.

## Main results
* `oneName_injective`, `pairName_injective`: injectivity of `hsData.oneName` and
  `Cohen.pairName hsData`.
* `exists_finset_fix_le_sym_of_lowFix_V`: a V-level HS name with `LowFix α` has a finite support
  strictly below `α`.
* `isName_enumName`, `le_sym_enumName`, `hs_enumName`: `Ė` is an HS name fixed by
  `fix (insert (α, 0) E)`.
* `exists_enumName_V`: packages the construction, HS name property, shape, syntactic functionality,
  and density/onto-ness of `Ė` in `V`.
-/

open FirstOrder FirstOrder.Language ZFSet Equiv

namespace OnbCohen.HS

open OnbCohen.Forcing OnbCohen.Forcing.SymForcingData OnbCohen.Cohen

/-- The ordered-pair name (`Cohen.pairName` at `hsData`). -/
local notation "opN" => Cohen.pairName hsData

/-! ### Injectivity of `oneName` and `pairName` -/

/-- `hsData.oneName` is injective. -/
theorem oneName_injective {A B : ZFSet.{0}} (h : hsData.oneName A = hsData.oneName B) : A = B := by
  ext a
  have hmem : ZFSet.pair a hsData.one ∈ hsData.oneName A ↔
      ZFSet.pair a hsData.one ∈ hsData.oneName B := by
    rw [h]
  simp only [SymForcingData.mem_oneName, ZFSet.pair_inj, and_true] at hmem
  simpa using hmem

/-- `Cohen.pairName hsData` is injective in both arguments. -/
theorem pairName_injective {σ τ σ' τ' : ZFSet.{0}}
    (h : opN σ τ = opN σ' τ') : σ = σ' ∧ τ = τ' := by
  have h1 : ({hsData.oneName {σ, σ}, hsData.oneName {σ, τ}} : ZFSet.{0}) =
      {hsData.oneName {σ', σ'}, hsData.oneName {σ', τ'}} := oneName_injective h
  have hσ : σ = σ' := by
    have hmem : hsData.oneName {σ, σ} ∈
        ({hsData.oneName {σ', σ'}, hsData.oneName {σ', τ'}} : ZFSet.{0}) := by
      rw [← h1]
      exact ZFSet.mem_pair.2 (Or.inl rfl)
    rcases ZFSet.mem_pair.1 hmem with he | he
    · have hset : ({σ, σ} : ZFSet.{0}) = {σ', σ'} := oneName_injective he
      have hm : σ' ∈ ({σ, σ} : ZFSet.{0}) := hset ▸ ZFSet.mem_pair.2 (Or.inl rfl)
      rcases ZFSet.mem_pair.1 hm with h' | h' <;> exact h'.symm
    · have hset : ({σ, σ} : ZFSet.{0}) = {σ', τ'} := oneName_injective he
      have hm : σ' ∈ ({σ, σ} : ZFSet.{0}) := hset ▸ ZFSet.mem_pair.2 (Or.inl rfl)
      rcases ZFSet.mem_pair.1 hm with h' | h' <;> exact h'.symm
  subst hσ
  refine ⟨rfl, ?_⟩
  have hmem : hsData.oneName {σ, τ} ∈
      ({hsData.oneName {σ, σ}, hsData.oneName {σ, τ'}} : ZFSet.{0}) := by
    rw [← h1]
    exact ZFSet.mem_pair.2 (Or.inr rfl)
  rcases ZFSet.mem_pair.1 hmem with he | he
  · have hset : ({σ, τ} : ZFSet.{0}) = {σ, σ} := oneName_injective he
    have hτσ : τ = σ := by
      have hm : τ ∈ ({σ, σ} : ZFSet.{0}) := hset ▸ ZFSet.mem_pair.2 (Or.inr rfl)
      rcases ZFSet.mem_pair.1 hm with h' | h' <;> exact h'
    have hmem' : hsData.oneName {σ, τ'} ∈
        ({hsData.oneName {σ, σ}, hsData.oneName {σ, τ}} : ZFSet.{0}) := by
      rw [h1]
      exact ZFSet.mem_pair.2 (Or.inr rfl)
    have hset' : ({σ, τ'} : ZFSet.{0}) = {σ, σ} := by
      rcases ZFSet.mem_pair.1 hmem' with he' | he'
      · exact oneName_injective he'
      · exact (oneName_injective he').trans hset
    have hτ'σ : τ' = σ := by
      have hm : τ' ∈ ({σ, σ} : ZFSet.{0}) := hset' ▸ ZFSet.mem_pair.2 (Or.inr rfl)
      rcases ZFSet.mem_pair.1 hm with h' | h' <;> exact h'
    exact hτσ.trans hτ'σ.symm
  · have hset : ({σ, τ} : ZFSet.{0}) = {σ, τ'} := oneName_injective he
    by_cases hτσ : τ = σ
    · subst hτσ
      have hm : τ' ∈ ({τ, τ} : ZFSet.{0}) := hset ▸ ZFSet.mem_pair.2 (Or.inr rfl)
      rcases ZFSet.mem_pair.1 hm with h' | h' <;> exact h'.symm
    · have hm : τ ∈ ({σ, τ'} : ZFSet.{0}) := hset ▸ ZFSet.mem_pair.2 (Or.inr rfl)
      rcases ZFSet.mem_pair.1 hm with h' | h'
      · exact absurd h' hτσ
      · exact h'

/-! ### Restricting a permutation below a stage -/

open Classical in
/-- The permutation that agrees with `π` at stages `< α` and is `1` at stages `≥ α`. -/
noncomputable def restrictPermLT (α : Stage) (π : HPerm) : HPerm :=
  fun β ↦ if β < α then π β else 1

theorem restrictPermLT_apply_lt {α β : Stage} (π : HPerm) (h : β < α) :
    restrictPermLT α π β = π β := by
  simp [restrictPermLT, h]

theorem restrictPermLT_apply_not_lt {α β : Stage} (π : HPerm) (h : ¬ β < α) :
    restrictPermLT α π β = 1 := by
  simp [restrictPermLT, h]

theorem restrictPermLT_inv_mul_mem_fix_lowLabels (α : Stage) (π : HPerm) :
    (restrictPermLT α π)⁻¹ * π ∈ fix (lowLabels α) := by
  rw [mem_fix']
  intro β n hβ
  change (((restrictPermLT α π) β)⁻¹ * π β) n = n
  rw [restrictPermLT_apply_lt π hβ, inv_mul_cancel]
  rfl

theorem actName_restrictPermLT_of_lowFix {α : Stage} {σ : ZFSet.{0}} (h : LowFix α σ)
    (π : HPerm) : hsData.actName (restrictPermLT α π) σ = hsData.actName π σ := by
  have h1 : hsData.actName ((restrictPermLT α π)⁻¹ * π) σ = σ :=
    (hsData.mem_sym _ σ).1 (h (restrictPermLT_inv_mul_mem_fix_lowLabels α π))
  calc
    hsData.actName (restrictPermLT α π) σ
        = hsData.actName (restrictPermLT α π)
            (hsData.actName ((restrictPermLT α π)⁻¹ * π) σ) := by
          rw [h1]
    _ = hsData.actName (restrictPermLT α π * ((restrictPermLT α π)⁻¹ * π)) σ := by
          rw [← hsData.mul_actName]
    _ = hsData.actName π σ := by
          rw [mul_inv_cancel_left]

/-- A V-level HS name with `LowFix α` has a finite support whose labels all lie below `α`. -/
theorem exists_finset_fix_le_sym_of_lowFix_V {σ : ZFSet.{0}} (hσ : hsData.HS σ) {α : Stage}
    (h : LowFix α σ) :
    ∃ E : Finset Label, (∀ ℓ ∈ E, ℓ.1 < α) ∧
      fix (E : Set Label) ≤ hsData.sym σ := by
  classical
  obtain ⟨E₀, hE₀⟩ := mem_hsData_F.1 ((hsData.hs_iff σ).1 hσ).1
  refine ⟨E₀.filter fun ℓ ↦ ℓ.1 < α, fun ℓ hℓ ↦ (Finset.mem_filter.1 hℓ).2, ?_⟩
  intro π hπ
  rw [hsData.mem_sym, ← actName_restrictPermLT_of_lowFix h π]
  refine (hsData.mem_sym _ σ).1 (hE₀ ?_)
  rw [mem_fix']
  intro β n hβn
  by_cases hβ : β < α
  · rw [restrictPermLT_apply_lt π hβ]
    exact mem_fix'.1 hπ β n
      (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_coe.1 hβn, hβ⟩))
  · rw [restrictPermLT_apply_not_lt π hβ]
    rfl

/-! ### Finite conditions on row `(α, 0)` -/

open Classical in
/-- The finite condition on row `(α, 0)` mapping `ks j ↦ Sum.inr (ls j)` for `j : Fin m`. -/
noncomputable def mkRowCond (α : Stage) (m : ℕ) (ks : Fin m → ℕ) (ls : Fin m → Label)
    (hlt : ∀ j, (ls j).1 < α) : HCond where
  toFun x :=
    if h : x.1 = α ∧ x.2.1 = 0 ∧ ∃ j : Fin m, ks j = x.2.2 then
      some (Sum.inr (ls h.2.2.choose))
    else none
  finite_supp := by
    refine (Set.finite_range fun j : Fin m ↦ (α, 0, ks j)).subset ?_
    rintro ⟨β, n, k⟩ hx
    simp only [Set.mem_ofPred_eq, ne_eq, dite_eq_right_iff, reduceCtorEq, imp_false,
      not_not] at hx
    obtain ⟨rfl, rfl, j, rfl⟩ := hx
    exact ⟨j, rfl⟩
  typed β n k v hv := by
    split_ifs at hv with h
    cases hv
    have hβα : β = α := h.1
    exact hβα.symm ▸ hlt h.2.2.choose

theorem mkRowCond_apply_self {α : Stage} {m : ℕ} {ks : Fin m → ℕ} {ls : Fin m → Label}
    (hlt : ∀ j, (ls j).1 < α) (hks : Function.Injective ks) (j : Fin m) :
    mkRowCond α m ks ls hlt (α, 0, ks j) = some (Sum.inr (ls j)) := by
  have h : (α, 0, ks j).1 = α ∧ (α, 0, ks j).2.1 = 0 ∧
      ∃ i : Fin m, ks i = (α, 0, ks j).2.2 := ⟨rfl, rfl, j, rfl⟩
  change (if h' : (α, 0, ks j).1 = α ∧ (α, 0, ks j).2.1 = 0 ∧
      ∃ i : Fin m, ks i = (α, 0, ks j).2.2 then some (Sum.inr (ls h'.2.2.choose)) else none) =
    some (Sum.inr (ls j))
  rw [dite_eq_left h]
  congr 2
  exact congrArg ls (hks h.2.2.choose_spec)

theorem mkRowCond_apply_ne_none {α : Stage} {m : ℕ} {ks : Fin m → ℕ} {ls : Fin m → Label}
    {hlt : ∀ j, (ls j).1 < α} {β : Stage} {n k : ℕ}
    (h : mkRowCond α m ks ls hlt (β, n, k) ≠ none) :
    β = α ∧ n = 0 ∧ ∃ j : Fin m, ks j = k := by
  change (if h' : β = α ∧ n = 0 ∧ ∃ j : Fin m, ks j = k then _ else none) ≠ none at h
  by_contra hnot
  simp [hnot] at h

theorem smul_mkRowCond_apply_self {α : Stage} {m : ℕ} {ks : Fin m → ℕ} {ls : Fin m → Label}
    (hlt : ∀ j, (ls j).1 < α) (hks : Function.Injective ks) {π : HPerm} (hπ0 : π α 0 = 0)
    (j : Fin m) :
    (π • mkRowCond α m ks ls hlt) (α, 0, ks j) = some (Sum.inr (π • ls j)) := by
  rw [HCond.smul_apply]
  have hinv : (π α)⁻¹ 0 = 0 := Perm.inv_eq_iff_eq.2 hπ0.symm
  rw [hinv, mkRowCond_apply_self hlt hks j]
  rfl

theorem compatible_smul_mkRowCond {α : Stage} {m : ℕ} {ks : Fin m → ℕ} {ls : Fin m → Label}
    (hlt : ∀ j, (ls j).1 < α) {p : HCond} {π : HPerm} (hπ0 : π α 0 = 0)
    (hfresh : ∀ j : Fin m, p (α, 0, ks j) = none) :
    HCond.Compatible p (π • mkRowCond α m ks ls hlt) := by
  rintro ⟨β, n, k⟩ v w hp hq
  have hne : mkRowCond α m ks ls hlt (β, (π β)⁻¹ n, k) ≠ none := by
    rw [HCond.smul_apply, Option.map_eq_some_iff] at hq
    obtain ⟨u, hu, -⟩ := hq
    rw [hu]
    exact Option.some_ne_none u
  obtain ⟨rfl, hn0, j, rfl⟩ := mkRowCond_apply_ne_none hne
  have hn : n = 0 := by
    have := congrArg (π β) hn0
    simpa [hπ0] using this
  subst hn
  rw [hfresh j] at hp
  cases hp

/-! ### The enumerating name `Ė` in `V` -/

/-- Valid `(i, ks)` indices for `enumName`: `g i ∈ c`, `ks` has no duplicates, and
`ks.length = (ls i).length`. -/
abbrev EnumIdx (c : ZFSet.{0}) (g : ℕ → ZFSet.{0}) (ls : ℕ → List Label) : Type :=
  {t : ℕ × List ℕ // g t.1 ∈ c ∧ t.2.Nodup ∧ t.2.length = (ls t.1).length}

/-- The base condition `q₀(i, ks)` mapping `(α, 0, ks[j]) ↦ ls i [j]`. -/
noncomputable def enumCond (α : Stage) (c : ZFSet.{0}) (g : ℕ → ZFSet.{0})
    (ls : ℕ → List Label) (hlt : ∀ i, ∀ ℓ ∈ ls i, ℓ.1 < α)
    (t : EnumIdx c g ls) : HCond :=
  mkRowCond α (ls t.1.1).length
    (fun j ↦ t.1.2[j.1]'(t.2.2.2.symm ▸ j.2))
    (fun j ↦ (ls t.1.1)[j.1])
    (fun j ↦ hlt t.1.1 _ (List.getElem_mem j.2))

/-- **The L11 step-4 enumerating name `Ė`**:
`{(opN (chk (natZ (encode (i, ks)))) (π · g i), code (π • q₀(i, ks))) :
  (i, ks) : EnumIdx c g ls, π ∈ fix (insert (α, 0) E)}`. -/
noncomputable def enumName (α : Stage) (E : Finset Label) (c : ZFSet.{0}) (g : ℕ → ZFSet.{0})
    (ls : ℕ → List Label) (hlt : ∀ i, ∀ ℓ ∈ ls i, ℓ.1 < α) : ZFSet.{0} :=
  ZFSet.range fun p :
      EnumIdx c g ls × fix ((insert (α, 0) E : Finset Label) : Set Label) ↦
    ZFSet.pair
      (opN (hsData.chk (natZ (Encodable.encode p.1.1))) (hsData.actName p.2.1 (g p.1.1.1)))
      (code (p.2.1 • enumCond α c g ls hlt p.1))

theorem mem_enumName {α : Stage} {E : Finset Label} {c : ZFSet.{0}} {g : ℕ → ZFSet.{0}}
    {ls : ℕ → List Label} {hlt : ∀ i, ∀ ℓ ∈ ls i, ℓ.1 < α} {x : ZFSet.{0}} :
    x ∈ enumName α E c g ls hlt ↔
      ∃ (t : EnumIdx c g ls) (π : HPerm),
        π ∈ fix ((insert (α, 0) E : Finset Label) : Set Label) ∧
        x = ZFSet.pair
          (opN (hsData.chk (natZ (Encodable.encode t.1))) (hsData.actName π (g t.1.1)))
          (code (π • enumCond α c g ls hlt t)) := by
  rw [enumName, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨t, ⟨π, hπ⟩⟩, rfl⟩
    exact ⟨t, π, hπ, rfl⟩
  · rintro ⟨t, π, hπ, rfl⟩
    exact ⟨⟨t, ⟨π, hπ⟩⟩, rfl⟩

/-- `enumName` is a name whenever every member of `c` is a name. -/
theorem isName_enumName {α : Stage} {E : Finset Label} {c : ZFSet.{0}} {g : ℕ → ZFSet.{0}}
    {ls : ℕ → List Label} {hlt : ∀ i, ∀ ℓ ∈ ls i, ℓ.1 < α}
    (hc : ∀ z ∈ c, hsData.IsName z) :
    hsData.IsName (enumName α E c g ls hlt) := by
  rw [hsData.isName_iff]
  intro x hx
  obtain ⟨t, π, -, rfl⟩ := mem_enumName.1 hx
  exact ⟨_, _, rfl, code_mem_hsP _,
    isName_pairName (hsData.isName_check _) (hsData.isName_actName π (hc _ t.2.1))⟩

/-- `enumName` is literally fixed by `fix (insert (α, 0) E)`. -/
theorem le_sym_enumName (α : Stage) (E : Finset Label) (c : ZFSet.{0}) (g : ℕ → ZFSet.{0})
    (ls : ℕ → List Label) (hlt : ∀ i, ∀ ℓ ∈ ls i, ℓ.1 < α) :
    fix ((insert (α, 0) E : Finset Label) : Set Label) ≤
      hsData.sym (enumName α E c g ls hlt) := by
  refine le_sym_of_pairs _ (fun x hx ↦ ?_) fun σ hσ τ s hτs ↦ ?_
  · obtain ⟨_, _, -, rfl⟩ := mem_enumName.1 hx
    exact isPair_pair _ _
  · obtain ⟨t, π, hπ, he⟩ := mem_enumName.1 hτs
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 he
    rw [actName_pairName, hsData.actName_check, ← hsData.mul_actName, hsData_act, hact_code,
      ← mul_smul]
    exact mem_enumName.2 ⟨t, σ * π, mul_mem hσ hπ, rfl⟩

/-- `enumName` is hereditarily symmetric whenever every member of `c` is HS. -/
theorem hs_enumName {α : Stage} {E : Finset Label} {c : ZFSet.{0}} {g : ℕ → ZFSet.{0}}
    {ls : ℕ → List Label} {hlt : ∀ i, ∀ ℓ ∈ ls i, ℓ.1 < α}
    (hc : ∀ z ∈ c, hsData.HS z) :
    hsData.HS (enumName α E c g ls hlt) := by
  rw [hsData.hs_iff]
  refine ⟨hsData.mem_of_le _ _ (fix_mem_hsData_F (insert (α, 0) E))
    (le_sym_enumName α E c g ls hlt), fun τ s hτs ↦ ?_⟩
  obtain ⟨t, π, -, he⟩ := mem_enumName.1 hτs
  obtain ⟨rfl, -⟩ := ZFSet.pair_inj.1 he
  exact hs_pairName (hsData.hs_check _) (hsData.hs_actName π (hc _ t.2.1))

/-- **L11 step 4, in `V`.** Given a countable set `c` of HS names with `LowFix α` and a finite
support `E` below `α` (`e = labsetZ E`), there exists an HS name `Ed` whose elements are pairs
`(opN (chk (natZ n)) a, code r)` with `a ∈ zOrbit c e`, which is syntactically functional on
compatible conditions and densely onto `zOrbit c e`. -/
theorem exists_enumName_V {c e : ZFSet.{0}} {α : Stage} {E : Finset Label} (he : e = labsetZ E)
    (_hα : ⊥ < α) (hE : ∀ ℓ ∈ E, ℓ.1 < α)
    (hcnt : ∃ g : ℕ → ZFSet.{0}, ∀ y ∈ c, ∃ n, g n = y)
    (hc : ∀ z ∈ c, hsData.IsName z ∧ hsData.HS z ∧ LowFix α z) :
    ∃ Ed : ZFSet.{0}, hsData.IsName Ed ∧ hsData.HS Ed ∧
      (∀ x ∈ Ed, ∃ (n : ℕ) (a : ZFSet.{0}) (r : HCond), a ∈ zOrbit c e ∧
        x = ZFSet.pair (opN (hsData.chk (natZ n)) a) (code r)) ∧
      (∀ (n : ℕ) (a a' : ZFSet.{0}) (r r' : HCond),
        ZFSet.pair (opN (hsData.chk (natZ n)) a) (code r) ∈ Ed →
        ZFSet.pair (opN (hsData.chk (natZ n)) a') (code r') ∈ Ed →
        HCond.Compatible r r' → a = a') ∧
      ∀ a ∈ zOrbit c e, ∀ p : HCond, ∃ (q : HCond) (n : ℕ) (r : HCond),
        p ⊆ q ∧ r ⊆ q ∧ ZFSet.pair (opN (hsData.chk (natZ n)) a) (code r) ∈ Ed := by
  classical
  obtain ⟨g, hg⟩ := hcnt
  have hsupp : ∀ i : ℕ, ∃ l : List Label, (∀ ℓ ∈ l, ℓ.1 < α) ∧
      (g i ∈ c → fix {ℓ | ℓ ∈ l} ≤ hsData.sym (g i)) := fun i ↦ by
    by_cases hgi : g i ∈ c
    · obtain ⟨Ei, hEi_lt, hEi_fix⟩ :=
        exists_finset_fix_le_sym_of_lowFix_V (hc _ hgi).2.1 (hc _ hgi).2.2
      refine ⟨Ei.toList, fun ℓ hℓ ↦ hEi_lt ℓ (Finset.mem_toList.1 hℓ), fun _ ↦ ?_⟩
      have hset : ({ℓ : Label | ℓ ∈ Ei.toList} : Set Label) = (Ei : Set Label) := by
        ext ℓ
        simp [Finset.mem_toList]
      rw [hset]
      exact hEi_fix
    · exact ⟨[], by simp, fun h ↦ absurd h hgi⟩
  choose ls hls_lt hls_fix using hsupp
  let Ed : ZFSet.{0} := enumName α E c g ls hls_lt
  refine ⟨Ed, isName_enumName fun z hz ↦ (hc z hz).1,
    hs_enumName fun z hz ↦ (hc z hz).2.1, ?_, ?_, ?_⟩
  · -- Shape
    intro x hx
    obtain ⟨t, π, hπ, rfl⟩ := mem_enumName.1 hx
    have hπE : π ∈ hsData.sgOf e := by
      rw [he, hsData_sgOf_labsetZ]
      exact fix_anti (Finset.coe_subset.2 (Finset.subset_insert (α, 0) E)) hπ
    exact ⟨Encodable.encode t.1, hsData.actName π (g t.1.1), π • enumCond α c g ls hls_lt t,
      mem_zOrbit.2 ⟨g t.1.1, t.2.1, π, hπE, rfl⟩, rfl⟩
  · -- Functional
    intro n a a' r r' h1 h2 hcomp
    obtain ⟨t, π, hπ, he1⟩ := mem_enumName.1 h1
    obtain ⟨t', π', hπ', he2⟩ := mem_enumName.1 h2
    obtain ⟨he1_op, he1_c⟩ := ZFSet.pair_inj.1 he1
    obtain ⟨he2_op, he2_c⟩ := ZFSet.pair_inj.1 he2
    obtain ⟨he1_n, rfl⟩ := pairName_injective he1_op
    obtain ⟨he2_n, rfl⟩ := pairName_injective he2_op
    have hcode1 : n = Encodable.encode t.1 := natZ_injective (chk_injective he1_n)
    have hcode2 : n = Encodable.encode t'.1 := natZ_injective (chk_injective he2_n)
    have htt' : t = t' := Subtype.ext (Encodable.encode_injective (hcode1.symm.trans hcode2))
    subst htt'
    obtain rfl : r = π • enumCond α c g ls hls_lt t := code_injective he1_c
    obtain rfl : r' = π' • enumCond α c g ls hls_lt t := code_injective he2_c
    have hπ0 : π α 0 = 0 := mem_fix'.1 hπ α 0 (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
    have hπ'0 : π' α 0 = 0 :=
      mem_fix'.1 hπ' α 0 (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
    have hks_inj : Function.Injective (fun j : Fin (ls t.1.1).length ↦
        t.1.2[j.1]'(t.2.2.2.symm ▸ j.2)) := fun j₁ j₂ hj ↦ by
      have := (List.Nodup.getElem_inj_iff t.2.2.1).1 hj
      exact Fin.ext this
    have hfix_inv : π⁻¹ * π' ∈ fix {ℓ | ℓ ∈ ls t.1.1} := by
      rw [mem_fix]
      intro ℓ hℓ
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hℓ
      let jf : Fin (ls t.1.1).length := ⟨j, hj⟩
      have hr1 := smul_mkRowCond_apply_self
        (fun j' : Fin (ls t.1.1).length ↦ hls_lt t.1.1 _ (List.getElem_mem j'.2))
        hks_inj hπ0 jf
      have hr2 := smul_mkRowCond_apply_self
        (fun j' : Fin (ls t.1.1).length ↦ hls_lt t.1.1 _ (List.getElem_mem j'.2))
        hks_inj hπ'0 jf
      have heq := Sum.inr_injective (hcomp _ _ _ hr1 hr2)
      rw [mul_smul, inv_smul_eq_iff]
      exact heq.symm
    have hsym : hsData.actName (π⁻¹ * π') (g t.1.1) = g t.1.1 :=
      (hsData.mem_sym _ _).1 (hls_fix t.1.1 t.2.1 hfix_inv)
    calc
      hsData.actName π (g t.1.1)
          = hsData.actName π (hsData.actName (π⁻¹ * π') (g t.1.1)) := by rw [hsym]
      _ = hsData.actName (π * (π⁻¹ * π')) (g t.1.1) := by rw [← hsData.mul_actName]
      _ = hsData.actName π' (g t.1.1) := by rw [mul_inv_cancel_left]
  · -- Onto
    intro a ha p
    obtain ⟨z, hz, π, hπ, rfl⟩ := mem_zOrbit.1 ha
    rw [he, hsData_sgOf_labsetZ] at hπ
    obtain ⟨i, rfl⟩ := hg z hz
    let π' : HPerm := restrictPermLT α π
    have hπ'E : π' ∈ fix ((insert (α, 0) E : Finset Label) : Set Label) := by
      rw [mem_fix']
      intro β n hβn
      dsimp only [π']
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hβn) with h0 | hmem
      · obtain ⟨hβα, rfl⟩ := Prod.mk.inj h0
        rw [hβα, restrictPermLT_apply_not_lt π (lt_irrefl α)]
        rfl
      · rw [restrictPermLT_apply_lt π (hE (β, n) hmem)]
        exact mem_fix'.1 hπ β n (Finset.mem_coe.2 hmem)
    have hπ'z : hsData.actName π' (g i) = hsData.actName π (g i) :=
      actName_restrictPermLT_of_lowFix (hc _ hz).2.2 π
    let M : ℕ := (p.finite_supp.toFinset.image fun x ↦ x.2.2).sup id + 1
    let ks : List ℕ := (List.range (ls i).length).map (M + ·)
    have hks_nd : ks.Nodup := List.nodup_range.map (add_right_injective M)
    have hks_len : ks.length = (ls i).length := by simp [ks]
    let t : EnumIdx c g ls := ⟨(i, ks), hz, hks_nd, hks_len⟩
    let r : HCond := π' • enumCond α c g ls hls_lt t
    have hπ'0 : π' α 0 = 0 := by
      dsimp only [π']
      rw [restrictPermLT_apply_not_lt π (lt_irrefl α)]
      rfl
    have hfresh : ∀ j : Fin (ls i).length,
        p (α, 0, ks[j.1]'(hks_len.symm ▸ j.2)) = none := fun j ↦ by
      by_contra hne
      have hmem : (α, 0, ks[j.1]'(hks_len.symm ▸ j.2)) ∈ p.finite_supp.toFinset :=
        (Set.Finite.mem_toFinset _).2 hne
      have hle : ks[j.1]'(hks_len.symm ▸ j.2) ≤
          (p.finite_supp.toFinset.image fun x ↦ x.2.2).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image.2 ⟨_, hmem, rfl⟩)
      have hge : M ≤ ks[j.1]'(hks_len.symm ▸ j.2) := by
        simp only [ks, List.getElem_map, List.getElem_range]
        omega
      omega
    have hcomp : HCond.Compatible p r :=
      compatible_smul_mkRowCond (fun j ↦ hls_lt i _ (List.getElem_mem j.2)) hπ'0 hfresh
    refine ⟨p ∪ r, Encodable.encode t.1, r, HCond.subset_union_left p r,
      HCond.subset_union_right hcomp, ?_⟩
    rw [← hπ'z]
    exact mem_enumName.2 ⟨t, π', hπ'E, rfl⟩

end OnbCohen.HS
