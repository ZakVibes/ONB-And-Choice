import OnbCohen.Conditions
import OnbCohen.Forcing.NameOps
import OnbCohen.Forcing.ModelN

/-!
# The Cohen instance of the symmetric forcing data (Push 19, part 1)

Design `stage3-design.md` §12 item 1 (audit O10). Cohen's symmetric model as an instance of
`SymForcingData (Equiv.Perm ℕ)`:

* **Coding.** A Stage 1 condition `p : Cond Bool` (a finite partial function
  `ℕ × ℕ → Bool`) is coded
  by the hereditarily finite set `code p = {((n, m), b) : p (n, m) = b}` of Kuratowski triples
  `tri n m b` of von Neumann naturals (`natZ` of `ModelN.lean`; `false ↦ 0`, `true ↦ 1`).
  `code` is injective and `code p ⊆ code q ↔ p ⊆ q` (`code_subset_code`).
* **Poset.** `cohenP = {code p : p : Cond Bool}`, `q ≤ p` iff `p ⊆ q` (reverse inclusion of
  graphs;
  defined on all sets), `one = code ∅`.
* **Group action.** `Equiv.Perm ℕ` acts on codes by `π • code p = code (π • p)` (permuting the
  row coordinate, Stage 1's action) and **as the identity off `cohenP`** (`cact`).
* **Filter.** `F = {H | ∃ E : Finset ℕ, fix E ≤ H}` (normal: `π fix(E) π⁻¹ = fix(π E)`).
* **Coded subgroups** (Push 18, symbol `stab`): `sgOf e = cohenSg e`, the pointwise stabilizer
  of the naturals `n` with `natZ n ∈ e`; it is `fix E` when `e` codes `E` (`cohenSg_eq_fix`).
* **Coded permutations** (Push 22, symbols `actR`, `cactR`, `inSg`): `permGraph π` is the graph
  `{(natZ n, natZ (π n)) : n ∈ ℕ}`, injective in `π`; `gOf g = cohenGOf g` decodes `permGraph π`
  back to `π` (else `1`).
* **Names.** `aName n = {(m̌, code p) : p (n, m) = true}` (the `n`-th Cohen real) and
  `bigA = oneName {aName n : n ∈ ℕ}`; `actName π (aName n) = aName (π n)` (`actName_aName`),
  `fix {n} ≤ sym (aName n)`, `bigA` is fixed by every `π`; all are hereditarily symmetric names.
-/

open ZFSet Equiv

namespace OnbCohen.Cohen

open OnbCohen.Forcing

/-! ### Von Neumann naturals are injective -/

theorem natZ_mem_natZ {n m : ℕ} (h : n < m) : natZ n ∈ natZ m := by
  induction m with
  | zero => omega
  | succ m ih =>
    change natZ n ∈ insert (natZ m) (natZ m)
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · exact ZFSet.mem_insert_of_mem _ (ih h)
    · subst h
      exact ZFSet.mem_insert _ _

theorem natZ_injective : Function.Injective natZ := by
  intro n m h
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := natZ_mem_natZ hlt
    rw [h] at this
    exact ZFSet.mem_irrefl _ this
  · have := natZ_mem_natZ hlt
    rw [h] at this
    exact ZFSet.mem_irrefl _ this

/-! ### Coding conditions -/

/-- The code of a bit: `false ↦ 0`, `true ↦ 1`. -/
def boolZ (b : Bool) : ZFSet.{0} := natZ b.toNat

theorem boolZ_inj {b b' : Bool} : boolZ b = boolZ b' ↔ b = b' := by
  rw [boolZ, boolZ, natZ_injective.eq_iff]
  cases b <;> cases b' <;> simp

/-- The code `((n, m), b)` of the entry "bit `m` of row `n` is `b`". -/
def tri (n m : ℕ) (b : Bool) : ZFSet.{0} := ZFSet.pair (ZFSet.pair (natZ n) (natZ m)) (boolZ b)

theorem tri_inj {n m n' m' : ℕ} {b b' : Bool} :
    tri n m b = tri n' m' b' ↔ n = n' ∧ m = m' ∧ b = b' := by
  rw [tri, tri, ZFSet.pair_inj, ZFSet.pair_inj, natZ_injective.eq_iff, natZ_injective.eq_iff,
    boolZ_inj, and_assoc]

/-- The entries of a condition, as a small type. -/
abbrev Entry (p : Cond Bool) : Type := {x : ℕ × ℕ × Bool // p (x.1, x.2.1) = some x.2.2}

/-- **The code of a condition**: the (finite) set of its entries `tri n m b`. -/
noncomputable def code (p : Cond Bool) : ZFSet.{0} :=
  ZFSet.range fun x : Entry p ↦ tri x.1.1 x.1.2.1 x.1.2.2

theorem mem_code {p : Cond Bool} {z : ZFSet.{0}} :
    z ∈ code p ↔ ∃ n m b, p (n, m) = some b ∧ z = tri n m b := by
  rw [code, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨n, m, b⟩, h⟩, rfl⟩
    exact ⟨n, m, b, h, rfl⟩
  · rintro ⟨n, m, b, h, rfl⟩
    exact ⟨⟨⟨n, m, b⟩, h⟩, rfl⟩

theorem tri_mem_code {p : Cond Bool} {n m : ℕ} {b : Bool} :
    tri n m b ∈ code p ↔ p (n, m) = some b := by
  rw [mem_code]
  constructor
  · rintro ⟨n', m', b', h, he⟩
    obtain ⟨rfl, rfl, rfl⟩ := tri_inj.1 he
    exact h
  · exact fun h ↦ ⟨n, m, b, h, rfl⟩

/-- Inclusion of codes is extension of conditions. -/
theorem code_subset_code {p q : Cond Bool} : code p ⊆ code q ↔ p ⊆ q := by
  constructor
  · intro h ⟨n, m⟩ b hb
    exact tri_mem_code.1 (h (tri_mem_code.2 hb))
  · intro h z hz
    obtain ⟨n, m, b, hb, rfl⟩ := mem_code.1 hz
    exact tri_mem_code.2 (h _ b hb)

theorem code_injective : Function.Injective code := fun _ _ h ↦
  Cond.subset_antisymm (code_subset_code.1 (h ▸ fun _ hz ↦ hz))
    (code_subset_code.1 (h ▸ fun _ hz ↦ hz))

/-- The set of entries of a condition is finite. -/
theorem finite_entries (p : Cond Bool) :
    {x : ℕ × ℕ × Bool | p (x.1, x.2.1) = some x.2.2}.Finite := by
  refine ((p.finite_supp.prod (Set.finite_univ (α := Bool))).image
    (fun y ↦ (y.1.1, y.1.2, y.2))).subset ?_
  rintro ⟨n, m, b⟩ h
  refine ⟨((n, m), b), ⟨?_, Set.mem_univ _⟩, rfl⟩
  simp only [Set.mem_ofPred_eq] at h ⊢
  rw [Cond.toFun_eq_coe, h]
  simp

/-- The empty condition. -/
def emptyC : Cond Bool where
  toFun _ := none
  finite_supp := by simp

theorem not_mem_code_emptyC (z : ZFSet.{0}) : z ∉ code emptyC := by
  rw [mem_code]
  rintro ⟨n, m, b, h, -⟩
  simp [emptyC] at h

theorem smul_emptyC (π : Perm ℕ) : π • emptyC = emptyC := Cond.ext' fun _ ↦ rfl

/-! ### The poset and the action -/

/-- **The Cohen poset**: the set of codes of all conditions. -/
noncomputable def cohenP : ZFSet.{0} := ZFSet.range code

theorem mem_cohenP {x : ZFSet.{0}} : x ∈ cohenP ↔ ∃ p, code p = x := ZFSet.mem_range

theorem code_mem_cohenP (p : Cond Bool) : code p ∈ cohenP := mem_cohenP.2 ⟨p, rfl⟩

open Classical in
/-- Decoding a set (the empty condition off `cohenP`). -/
noncomputable def decode (x : ZFSet.{0}) : Cond Bool :=
  if h : ∃ p, code p = x then h.choose else emptyC

theorem code_decode {x : ZFSet.{0}} (hx : x ∈ cohenP) : code (decode x) = x := by
  have h := mem_cohenP.1 hx
  rw [decode, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

@[simp]
theorem decode_code (p : Cond Bool) : decode (code p) = p :=
  code_injective (code_decode (code_mem_cohenP p))

open Classical in
/-- The action on all sets: `π • code p = code (π • p)`, the identity off `cohenP`. -/
noncomputable def cact (π : Perm ℕ) (x : ZFSet.{0}) : ZFSet.{0} :=
  if x ∈ cohenP then code (π • decode x) else x

@[simp]
theorem cact_code (π : Perm ℕ) (p : Cond Bool) : cact π (code p) = code (π • p) := by
  simp [cact, code_mem_cohenP]

theorem cact_of_not_mem {π : Perm ℕ} {x : ZFSet.{0}} (hx : x ∉ cohenP) : cact π x = x := by
  simp [cact, hx]

theorem cact_one (x : ZFSet.{0}) : cact 1 x = x := by
  by_cases hx : x ∈ cohenP
  · obtain ⟨p, rfl⟩ := mem_cohenP.1 hx
    rw [cact_code, one_smul]
  · exact cact_of_not_mem hx

theorem cact_mul (π π' : Perm ℕ) (x : ZFSet.{0}) : cact (π * π') x = cact π (cact π' x) := by
  by_cases hx : x ∈ cohenP
  · obtain ⟨p, rfl⟩ := mem_cohenP.1 hx
    rw [cact_code, cact_code, cact_code, mul_smul]
  · rw [cact_of_not_mem hx, cact_of_not_mem hx, cact_of_not_mem hx]

/-! ### The normal filter of finite supports -/

/-- `π fix(E) π⁻¹ ⊇ fix(π E)` (in fact equal). -/
theorem fix_image_le_map (π : Perm ℕ) (E : Finset ℕ) :
    fix (E.image π) ≤ (fix E).map (MulAut.conj π).toMonoidHom := by
  intro ρ hρ
  rw [Subgroup.mem_map_equiv, MulAut.conj_symm_apply, mem_fix]
  intro n hn
  have := mem_fix.1 hρ (π n) (Finset.mem_image_of_mem π hn)
  simp [Perm.mul_apply, this]

/-- The subgroup coded by a set `e` (Push 18): the pointwise stabilizer of the naturals `n` with
`natZ n ∈ e`. For `e` coding a finite set `E` this is `fix E` (`cohenSg_eq_fix`). -/
def cohenSg (e : ZFSet.{0}) : Subgroup (Perm ℕ) where
  carrier := {π | ∀ n, natZ n ∈ e → π n = n}
  one_mem' _ _ := rfl
  mul_mem' hπ hσ n hn := by simp [Perm.mul_apply, hσ n hn, hπ n hn]
  inv_mem' hπ n hn := by
    have := hπ n hn
    rw [Perm.inv_eq_iff_eq]
    exact this.symm

theorem cohenSg_eq_fix {e : ZFSet.{0}} {E : Finset ℕ} (h : ∀ n, natZ n ∈ e ↔ n ∈ E) :
    cohenSg e = fix E := by
  ext π
  change (∀ n, natZ n ∈ e → π n = n) ↔ ∀ n ∈ E, π n = n
  simp only [h]

/-- The set `{natZ n : n ∈ E}` coding a finite set of naturals. -/
noncomputable def finsetZ (E : Finset ℕ) : ZFSet.{0} :=
  ZFSet.range fun n : E ↦ natZ n.1

theorem mem_finsetZ {E : Finset ℕ} {z : ZFSet.{0}} :
    z ∈ finsetZ E ↔ ∃ n ∈ E, z = natZ n := by
  rw [finsetZ, ZFSet.mem_range]
  exact ⟨fun ⟨n, h⟩ ↦ ⟨n.1, n.2, h.symm⟩, fun ⟨n, hn, h⟩ ↦ ⟨⟨n, hn⟩, h.symm⟩⟩

theorem natZ_mem_finsetZ {E : Finset ℕ} {n : ℕ} : natZ n ∈ finsetZ E ↔ n ∈ E := by
  rw [mem_finsetZ]
  constructor
  · rintro ⟨m, hm, h⟩
    exact natZ_injective h ▸ hm
  · exact fun hn ↦ ⟨n, hn, rfl⟩

/-- `cohenSg (finsetZ E) = fix E`. -/
theorem cohenSg_finsetZ (E : Finset ℕ) : cohenSg (finsetZ E) = fix E :=
  cohenSg_eq_fix fun _ ↦ natZ_mem_finsetZ

/-! ### Coding permutations by their graphs on `ω` -/

/-- The graph `{(natZ n, natZ (π n)) : n ∈ ℕ}` of a permutation `π : Perm ℕ`. -/
noncomputable def permGraph (π : Perm ℕ) : ZFSet.{0} :=
  ZFSet.range fun n : ℕ ↦ ZFSet.pair (natZ n) (natZ (π n))

theorem mem_permGraph {π : Perm ℕ} {z : ZFSet.{0}} :
    z ∈ permGraph π ↔ ∃ n : ℕ, z = ZFSet.pair (natZ n) (natZ (π n)) := by
  rw [permGraph, ZFSet.mem_range]
  exact ⟨fun ⟨n, h⟩ ↦ ⟨n, h.symm⟩, fun ⟨n, h⟩ ↦ ⟨n, h.symm⟩⟩

theorem pair_mem_permGraph {π : Perm ℕ} {a b : ZFSet.{0}} :
    ZFSet.pair a b ∈ permGraph π ↔ ∃ n : ℕ, a = natZ n ∧ b = natZ (π n) := by
  rw [mem_permGraph]
  simp only [ZFSet.pair_inj]

/-- `permGraph` is injective. -/
theorem permGraph_injective : Function.Injective permGraph := by
  intro π σ h
  ext n
  have hmem : ZFSet.pair (natZ n) (natZ (π n)) ∈ permGraph σ := by
    rw [← h]
    exact mem_permGraph.2 ⟨n, rfl⟩
  obtain ⟨m, h1, h2⟩ := pair_mem_permGraph.1 hmem
  have hnm : n = m := natZ_injective h1
  subst hnm
  exact natZ_injective h2

open Classical in
/-- Decoding a permutation from its graph on `ω` (`1` off the range of `permGraph`). -/
noncomputable def cohenGOf (g : ZFSet.{0}) : Perm ℕ :=
  if h : ∃ π, permGraph π = g then h.choose else 1

@[simp]
theorem cohenGOf_permGraph (π : Perm ℕ) : cohenGOf (permGraph π) = π := by
  have h : ∃ σ, permGraph σ = permGraph π := ⟨π, rfl⟩
  rw [cohenGOf, dite_eq_left_of_eq_true (eq_true h)]
  exact permGraph_injective h.choose_spec

/-! ### The forcing data -/

/-- **Cohen's symmetric forcing data**: `P` = codes of finite partial functions `ℕ × ℕ → Bool`,
`q ≤ p` iff `p ⊆ q`, `one = code ∅`, `Perm ℕ` acting on rows (identity off `P`), and the filter
of subgroups containing some `fix E`, `E` finite. -/
noncomputable def cohenData : SymForcingData (Perm ℕ) where
  P := cohenP
  le q p := p ⊆ q
  le_refl _ _ _ h := h
  le_trans _ _ _ _ _ _ hpq hqr _ h := hpq (hqr h)
  one := code emptyC
  one_mem := code_mem_cohenP _
  le_one _ _ z h := absurd h (not_mem_code_emptyC z)
  act := cact
  act_one := cact_one
  act_mul := cact_mul
  act_mem π p hp := by
    obtain ⟨p, rfl⟩ := mem_cohenP.1 hp
    rw [cact_code]
    exact code_mem_cohenP _
  act_le_act π p hp q hq := by
    obtain ⟨p, rfl⟩ := mem_cohenP.1 hp
    obtain ⟨q, rfl⟩ := mem_cohenP.1 hq
    rw [cact_code, cact_code, code_subset_code, code_subset_code, Cond.smul_subset_smul_iff]
  act_one_eq π := by rw [cact_code, smul_emptyC]
  F := {H | ∃ E : Finset ℕ, fix E ≤ H}
  top_mem := ⟨∅, le_top⟩
  mem_of_le _ _ := fun ⟨E, hE⟩ hHK ↦ ⟨E, hE.trans hHK⟩
  inf_mem _ _ := fun ⟨E, hE⟩ ⟨E', hE'⟩ ↦
    ⟨E ∪ E', le_inf ((fix_anti Finset.subset_union_left).trans hE)
      ((fix_anti Finset.subset_union_right).trans hE')⟩
  conj_mem π _ := fun ⟨E, hE⟩ ↦
    ⟨E.image π, (fix_image_le_map π E).trans (Subgroup.map_mono hE)⟩
  sgOf := cohenSg
  gOf := cohenGOf

@[simp] theorem cohenData_P : cohenData.P = cohenP := rfl
@[simp] theorem cohenData_one : cohenData.one = code emptyC := rfl
@[simp] theorem cohenData_act : cohenData.act = cact := rfl
theorem cohenData_le {q p : ZFSet.{0}} : cohenData.le q p ↔ p ⊆ q := Iff.rfl
@[simp] theorem cohenData_sgOf : cohenData.sgOf = cohenSg := rfl
@[simp] theorem cohenData_gOf : cohenData.gOf = cohenGOf := rfl
@[simp] theorem cohenData_gOf_permGraph (π : Perm ℕ) : cohenData.gOf (permGraph π) = π :=
  cohenGOf_permGraph π
theorem mem_cohenData_F {H : Subgroup (Perm ℕ)} : H ∈ cohenData.F ↔ ∃ E : Finset ℕ, fix E ≤ H :=
  Iff.rfl

/-- On codes the order is extension of conditions. -/
theorem le_code_iff {p q : Cond Bool} :
    cohenData.le (code q) (code p) ↔ p ⊆ q := code_subset_code

/-! ### The names of the Cohen reals -/

/-- Index type for the pairs of `aName n`: bit `m` of row `n` is `1` in `p`. -/
abbrev AIdx (n : ℕ) : Type := {x : ℕ × Cond Bool // x.2 (n, x.1) = some true}

/-- **The name of the `n`-th Cohen real**: `ȧₙ = {(m̌, p) : p ∈ P, p (n, m) = 1}`. -/
noncomputable def aName (n : ℕ) : ZFSet.{0} :=
  ZFSet.range fun x : AIdx n ↦ ZFSet.pair (cohenData.chk (natZ x.1.1)) (code x.1.2)

theorem mem_aName {n : ℕ} {z : ZFSet.{0}} :
    z ∈ aName n ↔
      ∃ m p, p (n, m) = some true ∧ z = ZFSet.pair (cohenData.chk (natZ m)) (code p) := by
  rw [aName, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨m, p⟩, h⟩, rfl⟩
    exact ⟨m, p, h, rfl⟩
  · rintro ⟨m, p, h, rfl⟩
    exact ⟨⟨⟨m, p⟩, h⟩, rfl⟩

theorem pair_mem_aName {n : ℕ} {a b : ZFSet.{0}} :
    ZFSet.pair a b ∈ aName n ↔
      ∃ m p, p (n, m) = some true ∧ a = cohenData.chk (natZ m) ∧ b = code p := by
  rw [mem_aName]
  simp only [ZFSet.pair_inj]

theorem isName_aName (n : ℕ) : cohenData.IsName (aName n) := by
  rw [SymForcingData.isName_iff]
  intro x hx
  obtain ⟨m, p, -, rfl⟩ := mem_aName.1 hx
  exact ⟨_, _, rfl, code_mem_cohenP p, cohenData.isName_check _⟩

/-- **`π • ȧₙ = ȧ_{π n}`.** -/
theorem actName_aName (π : Perm ℕ) (n : ℕ) : cohenData.actName π (aName n) = aName (π n) := by
  ext x
  rw [SymForcingData.mem_actName]
  constructor
  · rintro (⟨τ, q, hτ, rfl⟩ | ⟨hx, hnp⟩)
    · obtain ⟨m, p, hp, rfl, rfl⟩ := pair_mem_aName.1 hτ
      rw [SymForcingData.actName_check, cohenData_act, cact_code]
      exact mem_aName.2 ⟨m, π • p, by rw [Cond.smul_apply_self]; exact hp, rfl⟩
    · obtain ⟨m, p, -, rfl⟩ := mem_aName.1 hx
      exact absurd (isPair_pair _ _) hnp
  · intro hx
    obtain ⟨m, p, hp, rfl⟩ := mem_aName.1 hx
    refine Or.inl ⟨cohenData.chk (natZ m), code (π⁻¹ • p), mem_aName.2 ⟨m, π⁻¹ • p, ?_, rfl⟩, ?_⟩
    · rw [Cond.smul_apply, inv_inv]
      exact hp
    · rw [SymForcingData.actName_check, cohenData_act, cact_code, smul_inv_smul]

/-- `fix {n} ⊆ sym ȧₙ`. -/
theorem fix_le_sym_aName (n : ℕ) : fix {n} ≤ cohenData.sym (aName n) := by
  intro π hπ
  rw [SymForcingData.mem_sym, actName_aName, mem_fix.1 hπ n (Finset.mem_singleton_self n)]

theorem hs_aName (n : ℕ) : cohenData.HS (aName n) := by
  rw [SymForcingData.hs_iff]
  refine ⟨⟨{n}, fix_le_sym_aName n⟩, fun τ p h ↦ ?_⟩
  obtain ⟨m, q, -, rfl, -⟩ := pair_mem_aName.1 h
  exact cohenData.hs_check _

theorem aName_injective : Function.Injective aName := by
  intro n n' h
  by_contra hne
  -- the condition with the single entry `(n, 0) ↦ 1`
  let p : Cond Bool := ⟨fun x ↦ if x = (n, 0) then some true else none,
    (Set.finite_singleton (n, 0)).subset fun x hx ↦ by
      by_contra h'
      rw [Set.mem_singleton_iff] at h'
      exact hx (by simp [h'])⟩
  have hp : ZFSet.pair (cohenData.chk (natZ 0)) (code p) ∈ aName n :=
    mem_aName.2 ⟨0, p, by simp [p], rfl⟩
  rw [h, pair_mem_aName] at hp
  obtain ⟨m, q, hq, -, hpq⟩ := hp
  rw [← code_injective hpq] at hq
  have : ((n', m) : ℕ × ℕ) = (n, 0) := by
    by_contra h'
    simp [p, h'] at hq
  exact hne (congrArg Prod.fst this).symm

/-! ### The name of the set of Cohen reals -/

/-- The set `{ȧₙ : n ∈ ℕ}` of names. -/
noncomputable def aSet : ZFSet.{0} := ZFSet.range aName

theorem mem_aSet {a : ZFSet.{0}} : a ∈ aSet ↔ ∃ n, aName n = a := ZFSet.mem_range

theorem aName_mem_aSet (n : ℕ) : aName n ∈ aSet := mem_aSet.2 ⟨n, rfl⟩

/-- **The name `Ȧ = {(ȧₙ, 1) : n ∈ ℕ}`** of the set of Cohen reals. -/
noncomputable def bigA : ZFSet.{0} := cohenData.oneName aSet

theorem isName_bigA : cohenData.IsName bigA :=
  SymForcingData.isName_oneName fun a ha ↦ by
    obtain ⟨n, rfl⟩ := mem_aSet.1 ha
    exact isName_aName n

theorem actName_mem_aSet (π : Perm ℕ) {a : ZFSet.{0}} (ha : a ∈ aSet) :
    cohenData.actName π a ∈ aSet := by
  obtain ⟨n, rfl⟩ := mem_aSet.1 ha
  rw [actName_aName]
  exact aName_mem_aSet _

/-- **`Ȧ` is fixed by every permutation.** -/
theorem sym_bigA : cohenData.sym bigA = ⊤ :=
  top_unique (SymForcingData.le_sym_oneName ⊤ fun π _ _ ha ↦ actName_mem_aSet π ha)

theorem actName_bigA (π : Perm ℕ) : cohenData.actName π bigA = bigA := by
  rw [← SymForcingData.mem_sym, sym_bigA]
  exact Subgroup.mem_top π

theorem hs_bigA : cohenData.HS bigA :=
  SymForcingData.hs_oneName (fun a ha ↦ by
      obtain ⟨n, rfl⟩ := mem_aSet.1 ha
      exact hs_aName n)
    ⊤ cohenData.top_mem fun π _ _ ha ↦ actName_mem_aSet π ha

end OnbCohen.Cohen
