import OnbCohen.Forcing.Reservoir

/-!
# (F3) Definability and compression of names (the paper's Lemma rank)

Push 18, part B (audit O10, `stage3-design.md` §12 item 3; paper `onb-cohen.tex`, Fact F, (F3),
and Lemma rank). Setting: symmetric forcing data `D`, a countable elementary
`Lset.sum (Lfrc D)`-substructure `S` of V, any `G` with `IsGenericM S G`, `N = NOf S G`.

## The reservoir name

For a formula `ψ : Lset.BoundedFormula Empty (k+1)`, parameters `ws` and a rank bound `ρ`,
`resvName ψ ws ρ = {(a, q) ∈ resv ρ × P : q ⊩ ψ[ws, a]}`.
* It is a name, lies in `S` when `ws, ρ` do (the `frc ψ` symbol, `resvName_mem_hull`), and
  **every `π` fixing all `wsᵢ` literally fixes it** (F1 + invariance of the reservoir;
  `mem_sym_resvName`); so it is HS when the `wsᵢ` are HS names.
* Its value consists of the values `(coll a)^G` of the names `a ∈ S ∩ resv ρ` with
  `N ⊨ ψ[ws^G, (coll a)^G]` (truth lemma at hull names; `val_mem_val_resvName_iff`,
  `exists_of_mem_val_resvName`).

## Main results

* **(F3) `F3`**: if `y` is the unique element of `N` with `N ⊨ φ[xs^G, y]` (`xs` HS names in
  `S`), then `y = (coll ẏ)^G` for an HS name `ẏ ∈ S` that is **literally fixed by every `π`
  fixing all `xsᵢ`**. Recipe of the paper with the intrinsic rank: `ẏ = resvName ψ xs y₀` with
  `ψ(xs, z) = ∃ y (φ(xs, y) ∧ z ∈ y)` and `y₀ ∈ S` any name of `y`.
* **`F3_singleton`** (Stage 2's `mem_level_of_singleton`): if `K ∈ S` is an HS name fixed by a
  subgroup `H` with value `{z}`, then `z` has an HS name in `S` fixed by `H`.
* **Compression** (`compress_*`): for an HS name `x ∈ S` and `ρ ∈ S`,
  `x' = resvName (z ∈ x) ![x] ρ ⊆ resv ρ × P` lies in `S`, `sym x ≤ sym x'`, `x'^G ⊆ x^G`, and
  `x'^G = x^G` as soon as every element of `x^G` is the value of a name in `S ∩ resv ρ` (e.g.
  `ρ = x`, or `ρ = τ` when `x^G ∈ τ^G`: `exists_resv_name`, `exists_resv_name₂`).
-/

open FirstOrder FirstOrder.Language

namespace OnbCohen.Forcing

namespace SymForcingData

open Named

variable {𝒢 : Type} [Group 𝒢] {D : SymForcingData 𝒢}

/-! ### The reservoir name -/

variable (D) in
/-- The reservoir name `{(a, q) ∈ resv ρ × P : q ⊩ ψ[ws, a]}`. -/
noncomputable def resvName {k : ℕ} (ψ : Lset.BoundedFormula Empty (k + 1))
    (ws : Fin k → ZFSet.{0}) (ρ : ZFSet.{0}) : ZFSet.{0} :=
  (ZFSet.prod (D.resv ρ) D.P).sep fun x ↦ ∃ a q, x = ZFSet.pair a q ∧
    D.Frc q ψ default (Fin.snoc ws a)

section ResvName

variable {k : ℕ} {ψ : Lset.BoundedFormula Empty (k + 1)} {ws : Fin k → ZFSet.{0}}
  {ρ : ZFSet.{0}}

theorem resvName_subset : D.resvName ψ ws ρ ⊆ ZFSet.prod (D.resv ρ) D.P := fun _ h ↦
  (ZFSet.mem_sep.1 h).1

theorem isPair_of_mem_resvName {x : ZFSet.{0}} (h : x ∈ D.resvName ψ ws ρ) : IsPair x := by
  obtain ⟨-, a, q, rfl, -⟩ := ZFSet.mem_sep.1 h
  exact isPair_pair a q

theorem pair_mem_resvName {a q : ZFSet.{0}} :
    ZFSet.pair a q ∈ D.resvName ψ ws ρ ↔
      a ∈ D.resv ρ ∧ q ∈ D.P ∧ D.Frc q ψ default (Fin.snoc ws a) := by
  rw [resvName, ZFSet.mem_sep, ZFSet.pair_mem_prod]
  constructor
  · rintro ⟨⟨ha, hq⟩, a', q', he, h⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.1 he
    exact ⟨ha, hq, h⟩
  · rintro ⟨ha, hq, h⟩
    exact ⟨⟨ha, hq⟩, a, q, rfl, h⟩

theorem isName_resvName : D.IsName (D.resvName ψ ws ρ) := by
  rw [isName_iff']
  refine ⟨fun x hx ↦ isPair_of_mem_resvName hx, fun a q h ↦ ?_⟩
  obtain ⟨ha, hq, -⟩ := pair_mem_resvName.1 h
  exact ⟨hq, (mem_resv.1 ha).1⟩

/-- **Literal symmetry of the reservoir name**: every `π` fixing all parameters fixes it (F1 and
the invariance of the reservoir; `ρ` need not be fixed). -/
theorem mem_sym_resvName (hws : ∀ i, D.IsName (ws i)) {π : 𝒢}
    (hπ : ∀ i, π ∈ D.sym (ws i)) : π ∈ D.sym (D.resvName ψ ws ρ) := by
  refine le_sym_of_pairs (Subgroup.zpowers π) (fun x hx ↦ isPair_of_mem_resvName hx) ?_
    (Subgroup.mem_zpowers π)
  intro π' hπ' a q h
  have hπ'i : ∀ i, π' ∈ D.sym (ws i) := fun i ↦
    (Subgroup.zpowers_le.2 (hπ i)) hπ'
  have hw : D.actName π' ∘ ws = ws := funext fun i ↦ (mem_sym D π' _).1 (hπ'i i)
  have hd : D.actName π' ∘ (default : Empty → ZFSet.{0}) = default := funext fun e ↦ e.elim
  rw [pair_mem_resvName] at h ⊢
  obtain ⟨ha, hq, hf⟩ := h
  refine ⟨(actName_mem_resv_iff π').2 ha, D.act_mem π' q hq, ?_⟩
  have := (D.frc_actName_iff π' hq ψ (v := default) (fun e ↦ e.elim)
    (D.isName_snoc hws (mem_resv.1 ha).1)).1 hf
  rwa [Fin.comp_snoc, hw, hd] at this

/-- `⨅ sym wsᵢ ≤ sym (resvName ψ ws ρ)`. -/
theorem inf_sym_le_sym_resvName (hws : ∀ i, D.IsName (ws i)) :
    Finset.univ.inf (fun i ↦ D.sym (ws i)) ≤ D.sym (D.resvName ψ ws ρ) := fun _ hπ ↦
  mem_sym_resvName hws fun i ↦
    (Finset.inf_le (Finset.mem_univ i) : Finset.univ.inf (fun i ↦ D.sym (ws i)) ≤ _) hπ

/-- The reservoir name is hereditarily symmetric for HS name parameters. -/
theorem hs_resvName (hws : ∀ i, D.IsName (ws i) ∧ D.HS (ws i)) :
    D.HS (D.resvName ψ ws ρ) := by
  rw [hs_iff]
  refine ⟨D.mem_of_le _ _ (finset_inf_mem _ fun i ↦ ((D.hs_iff _).1 (hws i).2).1)
    (inf_sym_le_sym_resvName fun i ↦ (hws i).1), fun a q h ↦ ?_⟩
  exact (mem_resv.1 (pair_mem_resvName.1 h).1).2.1

end ResvName

/-! ### Hull membership -/

section HullMem

variable (S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0})

variable (D) in
/-- `∃ a q, x = (a, q) ∧ q ⊩ ψ[params, a]`. -/
def resvNameF {k : ℕ} (ψ : Lset.BoundedFormula Empty (k + 1)) :
    (Lset.sum (Lfrc D)).Formula String :=
  exF "a" (exF "q" (Hull.isPairF "x" "a" "q" ⊓ frcAtF D ψ "q" (Fin.snoc (pns k) "a")))

/-- **The reservoir name lies in `S`** for parameters and rank bound in `S`. -/
theorem resvName_mem_hull {k : ℕ} (ψ : Lset.BoundedFormula Empty (k + 1)) (ws : Fin k → S)
    (ρ : S) : D.resvName ψ (fun i ↦ (ws i).1) ρ.1 ∈ S := by
  have hX : ZFSet.prod (D.resv ρ.1) D.P ∈ S :=
    Hull.prod_mem S (resv_mem_hull S ρ.2) (P_mem_hull S)
  have h := sep_mem_hull S (resvNameF D ψ) (Function.update (pv S ws) "A" ⟨_, hX⟩)
    (fun x ↦ ∃ a q, x = ZFSet.pair a q ∧
      D.Frc q ψ default (Fin.snoc (fun i ↦ (ws i).1) a)) fun x b ↦ by
      simp only [resvNameF, realize_exF, Formula.realize_inf,
        Hull.realize_isPairF (L' := Lfrc D) (z := "x") (a := "a") (b := "q") (by decide)
          ⟨by decide, by decide⟩ ⟨by decide, by decide⟩,
        realize_frcAtF, Fin.comp_snoc]
      simp [Function.comp_def, Function.update_of_ne]
  simpa [resvName] using h

end HullMem

/-! ### Values of reservoir names -/

section Values

variable {S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- Elements of the value of a reservoir name are values of hull names in the reservoir. -/
theorem exists_of_mem_val_resvName {k : ℕ} (ψ : Lset.BoundedFormula Empty (k + 1))
    (ws : Fin k → S) (ρ : S) {z : ZFSet.{0}}
    (hz : z ∈ val (GzOf S G) (coll S ⟨_, resvName_mem_hull S ψ ws ρ⟩).1) :
    ∃ a : S, a.1 ∈ D.resv ρ.1 ∧ z = val (GzOf S G) (coll S a).1 := by
  obtain ⟨a, q, haq, -, rfl⟩ := (mem_val_coll S isName_resvName z).1 hz
  exact ⟨a, (pair_mem_resvName.1 haq).1, rfl⟩

/-- For a hull name `a` in the reservoir: `a^G ∈ (resvName ψ ws ρ)^G ↔ N ⊨ ψ[ws^G, a^G]`. -/
theorem val_mem_val_resvName_iff (hG : IsGenericM S G) {k : ℕ}
    (ψ : Lset.BoundedFormula Empty (k + 1)) (ws : Fin k → S)
    (hws : ∀ i, D.IsName (ws i).1 ∧ D.HS (ws i).1) (ρ : S) (w : Fin k → NOf S G)
    (hw : ∀ i, (w i).1 = val (GzOf S G) (coll S (ws i)).1) (a : S) (ha : a.1 ∈ D.resv ρ.1) :
    val (GzOf S G) (coll S a).1 ∈
        val (GzOf S G) (coll S ⟨_, resvName_mem_hull S ψ ws ρ⟩).1 ↔
      ψ.Realize default (Fin.snoc w
        ⟨_, val_coll_mem_modelNOf (mem_resv.1 ha).1 (mem_resv.1 ha).2.1⟩) := by
  constructor
  · intro h
    obtain ⟨a', q, haq, hqG, he⟩ := (mem_val_coll S isName_resvName _).1 h
    obtain ⟨ha', -, hf⟩ := pair_mem_resvName.1 haq
    obtain ⟨h1, h2, -⟩ := mem_resv.1 ha'
    exact (truth_snoc hG ψ ws hws a' ⟨h1, h2⟩ w hw _ he).2 ⟨q, hqG, hf⟩
  · intro h
    obtain ⟨h1, h2, -⟩ := mem_resv.1 ha
    obtain ⟨p, hpG, hp⟩ := (truth_snoc hG ψ ws hws a ⟨h1, h2⟩ w hw _ rfl).1 h
    exact val_mem_val_coll S isName_resvName (pair_mem_resvName.2 ⟨ha, Gp_P hG hpG, hp⟩) hpG

/-! ### (F3) Definability -/

/-- `ψ(xs, z) = ∃ y (φ(xs, y) ∧ z ∈ y)`: `φ`'s last variable is moved up by one
(`liftAt 1 k`), so that `z` is variable `k` and the bound `y` is variable `k + 1`. -/
def exMemF {k : ℕ} (φ : Lset.BoundedFormula Empty (k + 1)) : Lset.BoundedFormula Empty (k + 1) :=
  (φ.liftAt 1 k ⊓ Term.mem (Term.var (Sum.inr (Fin.last k).castSucc))
    (Term.var (Sum.inr (Fin.last (k + 1))))).ex

theorem realize_exMemF {k : ℕ} (φ : Lset.BoundedFormula Empty (k + 1)) (w : Fin k → NOf S G)
    (z : NOf S G) :
    (exMemF φ).Realize default (Fin.snoc w z) ↔
      ∃ y : NOf S G, φ.Realize default (Fin.snoc w y) ∧ z.1 ∈ y.1 := by
  have hc (a : NOf S G) : (Fin.snoc (Fin.snoc w z) a ∘ fun i : Fin (k + 1) ↦
      if (i : ℕ) < k then i.castSucc else i.succ) = Fin.snoc w a := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp
  simp only [exMemF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    BoundedFormula.realize_liftAt_one (Nat.le_succ k), Term.realize_mem, hc]
  simp

/-- **(F3) Definability.** Let `y` be the unique element of `N` with `N ⊨ φ[xs^G, y]`, for HS
names `xs` in `S`. Then `y = (coll ẏ)^G` for an HS name `ẏ ∈ S` that is **literally fixed by
every `π` fixing all `xsᵢ`** (`π • ẏ = ẏ`). -/
theorem F3 (hG : IsGenericM S G) {k : ℕ} (φ : Lset.BoundedFormula Empty (k + 1))
    (xs : Fin k → S) (hxs : ∀ i, D.IsName (xs i).1 ∧ D.HS (xs i).1) (w : Fin k → NOf S G)
    (hw : ∀ i, (w i).1 = val (GzOf S G) (coll S (xs i)).1) (y : NOf S G)
    (hy : ∀ z : NOf S G, φ.Realize default (Fin.snoc w z) ↔ z = y) :
    ∃ yN : S, D.IsName yN.1 ∧ D.HS yN.1 ∧ val (GzOf S G) (coll S yN).1 = y.1 ∧
      ∀ π : 𝒢, (∀ i, π ∈ D.sym (xs i).1) → π ∈ D.sym yN.1 := by
  obtain ⟨y₀, hy1, hy2, hyv⟩ := mem_modelNOf.1 y.2
  refine ⟨⟨_, resvName_mem_hull S (exMemF φ) xs y₀⟩, isName_resvName, hs_resvName hxs, ?_,
    fun π hπ ↦ mem_sym_resvName (fun i ↦ (hxs i).1) hπ⟩
  ext z
  constructor
  · intro hz
    obtain ⟨a, ha, rfl⟩ := exists_of_mem_val_resvName (exMemF φ) xs y₀ hz
    obtain ⟨y', hy', hzy'⟩ := (realize_exMemF φ w _).1
      ((val_mem_val_resvName_iff hG (exMemF φ) xs hxs y₀ w hw a ha).1 hz)
    rwa [(hy y').1 hy'] at hzy'
  · intro hz
    rw [← hyv] at hz
    obtain ⟨a, s, has, -, rfl⟩ := (mem_val_coll S hy1 z).1 hz
    have ha := mem_resv_of_pair_mem hy1 hy2 has
    refine (val_mem_val_resvName_iff hG (exMemF φ) xs hxs y₀ w hw a ha).2
      ((realize_exMemF φ w _).2 ⟨y, (hy y).2 rfl, ?_⟩)
    rw [← hyv]
    exact hz

/-- **(F3), subgroup form**: if a subgroup `H` fixes every `xsᵢ`, it fixes the name `ẏ`. -/
theorem F3_le (hG : IsGenericM S G) {k : ℕ} (φ : Lset.BoundedFormula Empty (k + 1))
    (xs : Fin k → S) (hxs : ∀ i, D.IsName (xs i).1 ∧ D.HS (xs i).1) (w : Fin k → NOf S G)
    (hw : ∀ i, (w i).1 = val (GzOf S G) (coll S (xs i)).1) (y : NOf S G)
    (hy : ∀ z : NOf S G, φ.Realize default (Fin.snoc w z) ↔ z = y) (H : Subgroup 𝒢)
    (hH : ∀ i, H ≤ D.sym (xs i).1) :
    ∃ yN : S, D.IsName yN.1 ∧ D.HS yN.1 ∧ val (GzOf S G) (coll S yN).1 = y.1 ∧ H ≤ D.sym yN.1 := by
  obtain ⟨yN, h1, h2, h3, h4⟩ := F3 hG φ xs hxs w hw y hy
  exact ⟨yN, h1, h2, h3, fun π hπ ↦ h4 π fun i ↦ hH i hπ⟩

/-- **(F3) for singletons** (Stage 2's `mem_level_of_singleton`): if an HS name `K ∈ S` fixed by
a subgroup `H` has value `{z}`, then `z` has an HS name in `S` literally fixed by `H`. -/
theorem F3_singleton (hG : IsGenericM S G) (K : S) (hK1 : D.IsName K.1) (hK2 : D.HS K.1)
    (H : Subgroup 𝒢) (hH : H ≤ D.sym K.1) {z : ZFSet.{0}}
    (hKz : val (GzOf S G) (coll S K).1 = {z}) :
    ∃ zN : S, D.IsName zN.1 ∧ D.HS zN.1 ∧ val (GzOf S G) (coll S zN).1 = z ∧ H ≤ D.sym zN.1 := by
  have hzN : z ∈ modelNOf S G := isTransitive_modelNOf.mem_trans
    (by rw [hKz]; exact ZFSet.mem_singleton.2 rfl) (val_coll_mem_modelNOf hK1 hK2)
  exact F3_le hG memRev ![K] (fun i ↦ by fin_cases i; exact ⟨hK1, hK2⟩)
    ![⟨_, val_coll_mem_modelNOf hK1 hK2⟩] (fun i ↦ by fin_cases i; rfl) ⟨z, hzN⟩
    (fun z' ↦ by
      have hKz' : val (GzOf S G) (Hull.collapse S K) = {z} := hKz
      simp [memRev, hKz', Subtype.ext_iff]) H fun i ↦ by fin_cases i; exact hH

end Values

/-! ### Compression (the paper's Lemma rank) -/

variable (D) in
/-- **The compressed name** `x' = {(a, q) ∈ resv ρ × P : q ⊩ a ∈ x}`. -/
noncomputable def compress (x ρ : ZFSet.{0}) : ZFSet.{0} := D.resvName memRev ![x] ρ

section Compress

variable {x ρ : ZFSet.{0}}

theorem frc_memRev (q a : ZFSet.{0}) :
    D.Frc q memRev default (Fin.snoc ![x] a) ↔ D.frcMem q a x :=
  Iff.rfl

theorem compress_subset : D.compress x ρ ⊆ ZFSet.prod (D.resv ρ) D.P := resvName_subset

theorem pair_mem_compress {a q : ZFSet.{0}} :
    ZFSet.pair a q ∈ D.compress x ρ ↔ a ∈ D.resv ρ ∧ q ∈ D.P ∧ D.frcMem q a x := by
  rw [compress, pair_mem_resvName, frc_memRev]

theorem isName_compress : D.IsName (D.compress x ρ) := isName_resvName

/-- `sym x ≤ sym x'`: every `π` fixing `x` literally fixes the compressed name. -/
theorem sym_le_sym_compress (hx : D.IsName x) : D.sym x ≤ D.sym (D.compress x ρ) :=
  fun _ hπ ↦ mem_sym_resvName (fun i ↦ by fin_cases i; exact hx) fun i ↦ by
    fin_cases i; exact hπ

theorem hs_compress (hx : D.IsName x) (hx' : D.HS x) : D.HS (D.compress x ρ) :=
  hs_resvName fun i ↦ by fin_cases i; exact ⟨hx, hx'⟩

theorem compress_mem_hull (S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0}) (x ρ : S) :
    D.compress x.1 ρ.1 ∈ S := by
  have h := resvName_mem_hull S memRev ![x] ρ
  have he : (fun i ↦ (![x] i).1) = ![x.1] := by
    funext i
    fin_cases i
    rfl
  rwa [he] at h

end Compress

section CompressVal

variable {S : (Lset.sum (Lfrc D)).ElementarySubstructure ZFSet.{0}} [Countable S]
  {G : Set (Hull.Model S)}

/-- `x'^G ⊆ x^G`. -/
theorem val_compress_subset (hG : IsGenericM S G) (x ρ : S) (hx : D.IsName x.1) :
    val (GzOf S G) (coll S ⟨_, compress_mem_hull S x ρ⟩).1 ⊆ val (GzOf S G) (coll S x).1 := by
  intro z hz
  obtain ⟨a, q, haq, hqG, rfl⟩ := (mem_val_coll S isName_compress z).1 hz
  obtain ⟨ha, -, hm⟩ := pair_mem_compress.1 haq
  exact val_mem_of_frcMem hG (mem_resv.1 ha).1 hx hqG hm

/-- **Compression keeps the value** when every element of `x^G` is the value of a hull name in
the reservoir `resv ρ`. -/
theorem val_compress (hG : IsGenericM S G) (x ρ : S) (hx : D.IsName x.1)
    (hcov : ∀ z ∈ val (GzOf S G) (coll S x).1,
      ∃ a : S, a.1 ∈ D.resv ρ.1 ∧ z = val (GzOf S G) (coll S a).1) :
    val (GzOf S G) (coll S ⟨_, compress_mem_hull S x ρ⟩).1 = val (GzOf S G) (coll S x).1 := by
  refine (val_compress_subset hG x ρ hx).antisymm fun z hz ↦ ?_
  obtain ⟨a, ha, rfl⟩ := hcov z hz
  obtain ⟨p, hpG, hp⟩ := exists_frcMem_of_val_mem hG (mem_resv.1 ha).1 hx hz
  exact val_mem_val_coll S isName_compress (pair_mem_compress.2 ⟨ha, Gp_P hG hpG, hp⟩) hpG

/-- Every element of `x^G` is the value of a hull name in `resv x`. -/
theorem exists_resv_name (x : S) (hx1 : D.IsName x.1) (hx2 : D.HS x.1) {z : ZFSet.{0}}
    (hz : z ∈ val (GzOf S G) (coll S x).1) :
    ∃ a : S, a.1 ∈ D.resv x.1 ∧ z = val (GzOf S G) (coll S a).1 := by
  obtain ⟨a, s, has, -, rfl⟩ := (mem_val_coll S hx1 z).1 hz
  exact ⟨a, mem_resv_of_pair_mem hx1 hx2 has, rfl⟩

/-- Every element of an element of `τ^G` is the value of a hull name in `resv τ`. -/
theorem exists_resv_name₂ (τ : S) (hτ1 : D.IsName τ.1) (hτ2 : D.HS τ.1) {h z : ZFSet.{0}}
    (hh : h ∈ val (GzOf S G) (coll S τ).1) (hz : z ∈ h) :
    ∃ a : S, a.1 ∈ D.resv τ.1 ∧ z = val (GzOf S G) (coll S a).1 := by
  obtain ⟨b, s, hbs, -, rfl⟩ := (mem_val_coll S hτ1 h).1 hh
  obtain ⟨-, hb1⟩ := ((D.isName_iff' τ.1).1 hτ1).2 _ _ hbs
  have hb2 := ((D.hs_iff τ.1).1 hτ2).2 _ _ hbs
  obtain ⟨a, s', has, -, rfl⟩ := (mem_val_coll S hb1 z).1 hz
  obtain ⟨h1, h2, h3⟩ := mem_resv.1 (mem_resv_of_pair_mem hb1 hb2 has)
  exact ⟨a, mem_resv.2 ⟨h1, h2, h3.trans (nrk_lt_of_pair_mem hbs)⟩, rfl⟩

/-- **Lemma rank (compression).** If `x ∈ S` is an HS name whose value is an element of `τ^G`
(`τ ∈ S` an HS name), the compressed name `x' = compress x τ` is an HS name in `S`, a subset of
`resv τ × P` (one fixed set for all such `x`), fixed by every `π` fixing `x`, with
`x'^G = x^G`. -/
theorem compress_spec (hG : IsGenericM S G) (x τ : S) (hx1 : D.IsName x.1) (hx2 : D.HS x.1)
    (hτ1 : D.IsName τ.1) (hτ2 : D.HS τ.1)
    (hxτ : val (GzOf S G) (coll S x).1 ∈ val (GzOf S G) (coll S τ).1) :
    D.IsName (D.compress x.1 τ.1) ∧ D.HS (D.compress x.1 τ.1) ∧
      D.compress x.1 τ.1 ⊆ ZFSet.prod (D.resv τ.1) D.P ∧
      D.sym x.1 ≤ D.sym (D.compress x.1 τ.1) ∧
      val (GzOf S G) (coll S ⟨_, compress_mem_hull S x τ⟩).1 = val (GzOf S G) (coll S x).1 :=
  ⟨isName_compress, hs_compress hx1 hx2, compress_subset, sym_le_sym_compress hx1,
    val_compress hG x τ hx1 fun _ hz ↦ exists_resv_name₂ τ hτ1 hτ2 hxτ hz⟩

/-- **Push 18 summary** (any generic `G` over the hull `S`):
1. the intrinsic name rank is invariant under every `π` (`nrk_actName`);
2. the reservoir `resv ρ` (HS names of smaller name rank) is invariant under every `π`, and lies
   in `S` for `ρ ∈ S`;
3. for `e, ρ ∈ S`, the fixed-names name `fixedName e ρ` lies in `S`, is a name, is literally
   fixed by every `π ∈ D.sgOf e`, and is HS when `D.sgOf e ∈ D.F`;
4. **(F3)**: the unique `y ∈ N` with `N ⊨ φ[xs^G, y]` (HS names `xs ∈ S`) has an HS name in `S`
   literally fixed by every `π` that fixes all `xsᵢ`;
5. **(F3) for singletons**: if an HS name `K ∈ S` fixed by `H` has value `{z}`, then `z` has an HS
   name in `S` fixed by `H`;
6. **compression (Lemma rank)**: an HS name `x ∈ S` with `x^G ∈ τ^G` (`τ ∈ S` HS) has an HS name
   `compress x τ ∈ S`, a subset of `resv τ × P`, fixed by `sym x`, with the same value. -/
theorem definability_summary (hG : IsGenericM S G) :
    (∀ (π : 𝒢) (σ : ZFSet.{0}), nrk (D.actName π σ) = nrk σ) ∧
    (∀ (π : 𝒢) (ρ σ : ZFSet.{0}), D.actName π σ ∈ D.resv ρ ↔ σ ∈ D.resv ρ) ∧
    (∀ ρ ∈ S, D.resv ρ ∈ S) ∧
    (∀ e ∈ S, ∀ ρ ∈ S, D.fixedName e ρ ∈ S ∧ D.IsName (D.fixedName e ρ) ∧
      D.sgOf e ≤ D.sym (D.fixedName e ρ) ∧ (D.sgOf e ∈ D.F → D.HS (D.fixedName e ρ))) ∧
    (∀ (k : ℕ) (φ : Lset.BoundedFormula Empty (k + 1)) (xs : Fin k → S),
      (∀ i, D.IsName (xs i).1 ∧ D.HS (xs i).1) → ∀ (w : Fin k → NOf S G),
      (∀ i, (w i).1 = val (GzOf S G) (coll S (xs i)).1) → ∀ y : NOf S G,
      (∀ z : NOf S G, φ.Realize default (Fin.snoc w z) ↔ z = y) →
      ∃ yN : S, D.IsName yN.1 ∧ D.HS yN.1 ∧ val (GzOf S G) (coll S yN).1 = y.1 ∧
        ∀ π : 𝒢, (∀ i, π ∈ D.sym (xs i).1) → π ∈ D.sym yN.1) ∧
    (∀ K : S, D.IsName K.1 → D.HS K.1 → ∀ H : Subgroup 𝒢, H ≤ D.sym K.1 → ∀ z : ZFSet.{0},
      val (GzOf S G) (coll S K).1 = {z} →
      ∃ zN : S, D.IsName zN.1 ∧ D.HS zN.1 ∧ val (GzOf S G) (coll S zN).1 = z ∧
        H ≤ D.sym zN.1) ∧
    (∀ x τ : S, D.IsName x.1 → D.HS x.1 → D.IsName τ.1 → D.HS τ.1 →
      val (GzOf S G) (coll S x).1 ∈ val (GzOf S G) (coll S τ).1 →
      D.compress x.1 τ.1 ∈ S ∧ D.IsName (D.compress x.1 τ.1) ∧ D.HS (D.compress x.1 τ.1) ∧
        D.compress x.1 τ.1 ⊆ ZFSet.prod (D.resv τ.1) D.P ∧
        D.sym x.1 ≤ D.sym (D.compress x.1 τ.1) ∧
        val (GzOf S G) (coll S ⟨_, compress_mem_hull S x τ⟩).1 =
          val (GzOf S G) (coll S x).1) :=
  ⟨D.nrk_actName, fun π _ _ ↦ actName_mem_resv_iff π, fun _ hρ ↦ resv_mem_hull S hρ,
    fun _ he _ hρ ↦ ⟨fixedName_mem_hull S he hρ, isName_fixedName _ _, le_sym_fixedName _ _,
      fun hF ↦ hs_fixedName hF _⟩,
    fun _ φ xs hxs w hw y hy ↦ F3 hG φ xs hxs w hw y hy,
    fun K h1 h2 H hH _ hz ↦ F3_singleton hG K h1 h2 H hH hz,
    fun x τ hx1 hx2 hτ1 hτ2 hxτ ↦
      ⟨compress_mem_hull S x τ, compress_spec hG x τ hx1 hx2 hτ1 hτ2 hxτ⟩⟩

end CompressVal

end SymForcingData

end OnbCohen.Forcing
