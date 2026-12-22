import OnbCohen.Definable
import OnbCohen.Hilbert.HullQ

/-!
# Translation of Stage 2's `Fml` into `Lset`-formulas and decoding lemma (Stage 4, Push 25)

Design `stage4-design.md` §4 (DefData row `sep`), §5 (Push 25), §7 A7. Everything is about an
**arbitrary transitive** `N : ZFSet.{0}` with real membership (`setStr N`) and `IsIPS N h`;
no forcing.

## Translation shape
A formula `φ : Fml a b c` is translated relative to a **context** `C : FCtx a b c n`, which says
which of the `n` variables of the target formula hold
* the space `h` (`C.sp`) and the five V-set parameters of `FmlParams.lean`
  (`C.om = ω`, `C.dP = distPar`, `C.sP = shiftPar`, `C.gP = gqPar`, `C.iP = invPar`);
* the natural-number variables (`C.nv k`, holding `natZ (m k)`);
* the vector variables (`C.vv i`, holding elements of `X = ipsX h`);
* the set variables (`C.sv j`, holding sets `L` of `N`, read as `j '' (L ∩ X)`).
`trF φ C : Lset.BoundedFormula Empty n`. Quantifiers append a new last variable (`∃'`): `exNat`
ranges over `ω`, `exVec` over `X`. Atoms use only O12 A7's decoding facts (no cut arithmetic).

`stdCtx a b c : FCtx a (b + 1) c (6 + c + a + b + 1)` is the standard layout
`[h, ω, distPar, shiftPar, gqPar, invPar, L₀ … L_{c-1}, natZ m₀ …, v₁ … v_b, x]` with **vector
variable `0` last**, the shape of `sepName` (`Fin.snoc ws x`) for `DefData.sep`.

## Main results
* `realize_trF`: for an assignment matching the context (`FVal`),
  `(trF φ C).Realize ↔ φ.Holds (Set.range (embed hh)) m (embed hh ∘ x) (svalOf hh Ls)`.
  Hypothesis besides `IsIPS`: `InsertClosed N` (only for `memHullQ`).
* `realize_trStd`: the same for `stdCtx`, with `Fin.cons (embed x) (embed ∘ v)` as in `DefData.sep`.
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen OnbCohen

/-! ### Contexts and the translation -/

/-- Positions of the fixed slots and of the variables of an `Fml a b c` among `n` variables. -/
structure FCtx (a b c n : ℕ) where
  sp : Fin n
  om : Fin n
  dP : Fin n
  sP : Fin n
  gP : Fin n
  iP : Fin n
  nv : Fin a → Fin n
  vv : Fin b → Fin n
  sv : Fin c → Fin n

namespace FCtx

variable {a b c n : ℕ}

/-- The context under `∃'` binding a new natural-number variable `0` (the new last slot). -/
def liftNat (C : FCtx a b c n) : FCtx (a + 1) b c (n + 1) where
  sp := C.sp.castSucc
  om := C.om.castSucc
  dP := C.dP.castSucc
  sP := C.sP.castSucc
  gP := C.gP.castSucc
  iP := C.iP.castSucc
  nv := Fin.cons (Fin.last n) (Fin.castSucc ∘ C.nv)
  vv := Fin.castSucc ∘ C.vv
  sv := Fin.castSucc ∘ C.sv

/-- The context under `∃'` binding a new vector variable `0` (the new last slot). -/
def liftVec (C : FCtx a b c n) : FCtx a (b + 1) c (n + 1) where
  sp := C.sp.castSucc
  om := C.om.castSucc
  dP := C.dP.castSucc
  sP := C.sP.castSucc
  gP := C.gP.castSucc
  iP := C.iP.castSucc
  nv := Fin.castSucc ∘ C.nv
  vv := Fin.cons (Fin.last n) (Fin.castSucc ∘ C.vv)
  sv := Fin.castSucc ∘ C.sv

end FCtx

/-- **Translation of `Fml` into deep `Lset`-formulas** relative to a context. -/
noncomputable def trF : {a b c : ℕ} → Fml a b c → {n : ℕ} → FCtx a b c n →
    Lset.BoundedFormula Empty n
  | _, _, _, .add i j k, _, C => reindex vaddEqBF ![C.sp, C.vv i, C.vv j, C.vv k]
  | _, _, _, .smul p q i j, _, C =>
      reindex (smulAtomBF (Encodable.encode (p, q))) ![C.sp, C.gP, C.vv i, C.vv j]
  | _, _, _, .distLt i j k, _, C => reindex distLtBF ![C.sp, C.dP, C.vv i, C.vv j, C.nv k]
  | _, _, _, .normSqLe i j k, _, C => reindex normSqLeBF ![C.sp, C.sP, C.vv i, C.vv j, C.nv k]
  | _, _, _, .mem i s, _, C => Term.mem (bv Lset (C.vv i)) (bv Lset (C.sv s))
  | _, _, _, .memHullQ i s, _, C => reindex memHullBF ![C.sp, C.om, C.iP, C.vv i, C.sv s]
  | _, _, _, .not φ, _, C => ∼(trF φ C)
  | _, _, _, .and φ ψ, _, C => trF φ C ⊓ trF ψ C
  | _, _, _, .exNat φ, n, C =>
      ∃' (Term.mem (bv Lset (Fin.last n)) (bv Lset C.om.castSucc) ⊓ trF φ C.liftNat)
  | _, _, _, .exVec φ, n, C =>
      ∃' (reindex inXBF ![C.sp.castSucc, Fin.last n] ⊓ trF φ C.liftVec)

/-! ### Assignments matching a context -/

/-- `xs` assigns to each slot of `C` its intended value: the space `h`, the five parameters,
`natZ (m k)`, the vectors `x i` and the sets `Ls j`. -/
structure FVal {N : ZFSet.{0}} {a b c n : ℕ} (C : FCtx a b c n) (xs : Fin n → {x // x ∈ N})
    (h : ZFSet.{0}) (m : Fin a → ℕ) (x : Fin b → Vec h) (Ls : Fin c → ZFSet.{0}) : Prop where
  sp : (xs C.sp).1 = h
  om : (xs C.om).1 = ZFSet.omega
  dP : (xs C.dP).1 = distPar
  sP : (xs C.sP).1 = shiftPar
  gP : (xs C.gP).1 = gqPar
  iP : (xs C.iP).1 = invPar
  nv : ∀ k, (xs (C.nv k)).1 = natZ (m k)
  vv : ∀ i, (xs (C.vv i)).1 = (x i).1
  sv : ∀ j, (xs (C.sv j)).1 = Ls j

namespace FVal

variable {N h : ZFSet.{0}} {a b c n : ℕ} {C : FCtx a b c n} {xs : Fin n → {x // x ∈ N}}
  {m : Fin a → ℕ} {x : Fin b → Vec h} {Ls : Fin c → ZFSet.{0}}

theorem liftNat (hv : FVal C xs h m x Ls) (k : {x // x ∈ N}) (m₀ : ℕ) (hk : k.1 = natZ m₀) :
    FVal C.liftNat (sn xs k) h (Fin.cons m₀ m) x Ls where
  sp := by simpa [FCtx.liftNat] using hv.sp
  om := by simpa [FCtx.liftNat] using hv.om
  dP := by simpa [FCtx.liftNat] using hv.dP
  sP := by simpa [FCtx.liftNat] using hv.sP
  gP := by simpa [FCtx.liftNat] using hv.gP
  iP := by simpa [FCtx.liftNat] using hv.iP
  nv := Fin.cases (by simpa [FCtx.liftNat] using hk) fun k' ↦ by
    simpa [FCtx.liftNat] using hv.nv k'
  vv := fun i ↦ by simpa [FCtx.liftNat] using hv.vv i
  sv := fun j ↦ by simpa [FCtx.liftNat] using hv.sv j

theorem liftVec (hv : FVal C xs h m x Ls) (y : {x // x ∈ N}) (yv : Vec h) (hy : y.1 = yv.1) :
    FVal C.liftVec (sn xs y) h m (Fin.cons yv x) Ls where
  sp := by simpa [FCtx.liftVec] using hv.sp
  om := by simpa [FCtx.liftVec] using hv.om
  dP := by simpa [FCtx.liftVec] using hv.dP
  sP := by simpa [FCtx.liftVec] using hv.sP
  gP := by simpa [FCtx.liftVec] using hv.gP
  iP := by simpa [FCtx.liftVec] using hv.iP
  nv := fun k ↦ by simpa [FCtx.liftVec] using hv.nv k
  vv := Fin.cases (by simpa [FCtx.liftVec] using hy) fun i ↦ by
    simpa [FCtx.liftVec] using hv.vv i
  sv := fun j ↦ by simpa [FCtx.liftVec] using hv.sv j

end FVal

/-! ### The decoding lemma -/

section Decode

variable {N h : ZFSet.{0}}

private theorem vec_eq {u : ZFSet.{0}} {v : Vec h} (hu : u ∈ ipsX h) (huv : u = v.1) :
    (⟨u, hu⟩ : Vec h) = v :=
  Subtype.ext huv

/-- **Main decoding lemma (Stage 4, Push 25).** For a transitive `N` closed under `insert`,
`hh : IsIPS N h` and an assignment `xs` matching the context `C`, the translation `trF φ C`
holds in `setStr N` iff `φ.Holds` holds in the completion `HilbCompletion N h hh`, with
`inN = j '' X`, vector variables `j (x i)` and set variables `j '' (Ls s ∩ X)`. -/
theorem realize_trF (hN : N.IsTransitive) (hh : IsIPS N h) (hI : InsertClosed N) :
    ∀ {a b c : ℕ} (φ : Fml a b c) {n : ℕ} (C : FCtx a b c n) (xs : Fin n → {x // x ∈ N})
      (m : Fin a → ℕ) (x : Fin b → Vec h) (Ls : Fin c → ZFSet.{0}), FVal C xs h m x Ls →
      ((letI := setStr N; (trF φ C).Realize default xs) ↔
        φ.Holds (Set.range (embed hh)) m (embed hh ∘ x) (svalOf hh Ls)) := by
  intro a b c φ
  induction φ with
  | add i j k =>
    intro n C xs m x Ls hv
    let := setStr N
    have key := realize_vaddEqBF hN hh (xs ∘ ![C.sp, C.vv i, C.vv j, C.vv k]) hv.sp
      (show (xs (C.vv i)).1 ∈ ipsX h from hv.vv i ▸ (x i).2)
      (show (xs (C.vv j)).1 ∈ ipsX h from hv.vv j ▸ (x j).2)
    rw [trF, realize_reindex, key]
    change (xs (C.vv k)).1 = vadd h (xs (C.vv i)).1 (xs (C.vv j)).1 ↔ _
    simp only [hv.vv, Fml.Holds, Function.comp_apply]
    rw [← embed_vadd hh (x i) (x j)]
    constructor
    · intro he; congr 1; exact Subtype.ext he.symm
    · intro he; exact (congrArg Subtype.val ((embed_injective hh) he)).symm
  | smul p q i j =>
    intro n C xs m x Ls hv
    let := setStr N
    have h2 : ((xs ∘ ![C.sp, C.gP, C.vv i, C.vv j]) 2).1 ∈ ipsX h :=
      (show (xs (C.vv i)).1 ∈ ipsX h from hv.vv i ▸ (x i).2)
    have h3 : ((xs ∘ ![C.sp, C.gP, C.vv i, C.vv j]) 3).1 ∈ ipsX h :=
      (show (xs (C.vv j)).1 ∈ ipsX h from hv.vv j ▸ (x j).2)
    have key := realize_smulAtomBF hN hh p q rfl (xs ∘ ![C.sp, C.gP, C.vv i, C.vv j]) hv.sp hv.gP
      h2 h3
    rw [vec_eq h2 (hv.vv i), vec_eq h3 (hv.vv j)] at key
    rw [trF, realize_reindex, key]
    rfl
  | distLt i j k =>
    intro n C xs m x Ls hv
    let := setStr N
    have h2 : ((xs ∘ ![C.sp, C.dP, C.vv i, C.vv j, C.nv k]) 2).1 ∈ ipsX h :=
      (show (xs (C.vv i)).1 ∈ ipsX h from hv.vv i ▸ (x i).2)
    have h3 : ((xs ∘ ![C.sp, C.dP, C.vv i, C.vv j, C.nv k]) 3).1 ∈ ipsX h :=
      (show (xs (C.vv j)).1 ∈ ipsX h from hv.vv j ▸ (x j).2)
    have key := realize_distLtBF hN hh (m k) (xs ∘ ![C.sp, C.dP, C.vv i, C.vv j, C.nv k]) hv.sp
      hv.dP h2 h3 (hv.nv k)
    rw [vec_eq h2 (hv.vv i), vec_eq h3 (hv.vv j)] at key
    rw [trF, realize_reindex, key]
    rfl
  | normSqLe i j k =>
    intro n C xs m x Ls hv
    let := setStr N
    have h2 : ((xs ∘ ![C.sp, C.sP, C.vv i, C.vv j, C.nv k]) 2).1 ∈ ipsX h :=
      (show (xs (C.vv i)).1 ∈ ipsX h from hv.vv i ▸ (x i).2)
    have h3 : ((xs ∘ ![C.sp, C.sP, C.vv i, C.vv j, C.nv k]) 3).1 ∈ ipsX h :=
      (show (xs (C.vv j)).1 ∈ ipsX h from hv.vv j ▸ (x j).2)
    have key := realize_normSqLeBF hN hh (m k) (xs ∘ ![C.sp, C.sP, C.vv i, C.vv j, C.nv k]) hv.sp
      hv.sP h2 h3 (hv.nv k)
    rw [vec_eq h2 (hv.vv i), vec_eq h3 (hv.vv j)] at key
    rw [trF, realize_reindex, key]
    rfl
  | mem i s =>
    intro n C xs m x Ls hv
    let := setStr N
    have : SetStructure Lset {x // x ∈ N} (memN N) := Lset.setStructureOf _
    simp only [trF, Forcing.Term.realize_mem, bv, Term.realize_var, Sum.elim_inr, memN,
      hv.vv, hv.sv, Fml.Holds, Function.comp_apply, svalOf]
    constructor
    · intro hm; exact ⟨x i, hm, rfl⟩
    · rintro ⟨y, hy, he⟩
      rw [← (embed_injective hh) he]; exact hy
  | memHullQ i s =>
    intro n C xs m x Ls hv
    let := setStr N
    have key := realize_memHullBF hN hh (xs ∘ ![C.sp, C.om, C.iP, C.vv i, C.sv s]) hv.sp hv.om
      hv.iP
    rw [trF, realize_reindex, key]
    change (∃ n₀ : ℕ, ∃ g ∈ N, ChainOK h (xs (C.sv s)).1 g ∧ ∃ w,
      ZFSet.pair (natZ (n₀ + 1)) w ∈ g ∧ w ∈ ipsX h ∧
        (xs (C.vv i)).1 = vsmul h (cpxRatCut (invQ n₀) 0) w) ↔ _
    rw [hv.sv, hv.vv]
    have h0N : (∅ : ZFSet.{0}) ∈ N :=
      hN.mem_trans (mem_omega_iff.2 ⟨0, rfl⟩) (hv.om ▸ (xs C.om).2)
    exact memHull_iff hh hN hI h0N (x i).2
  | not φ ih =>
    intro n C xs m x Ls hv
    let := setStr N
    rw [trF, BoundedFormula.realize_not, ih C xs m x Ls hv]
    rfl
  | and φ ψ ihφ ihψ =>
    intro n C xs m x Ls hv
    let := setStr N
    rw [trF, BoundedFormula.realize_inf, ihφ C xs m x Ls hv, ihψ C xs m x Ls hv]
    rfl
  | exNat φ ih =>
    intro n C xs m x Ls hv
    let := setStr N
    have : SetStructure Lset {x // x ∈ N} (memN N) := Lset.setStructureOf _
    simp only [trF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      Forcing.Term.realize_mem, bv, Term.realize_var, Sum.elim_inr, memN]
    change (∃ k : {x // x ∈ N}, (sn xs k (Fin.last n)).1 ∈ (sn xs k C.om.castSucc).1 ∧ _) ↔ _
    simp only [sn, Fin.snoc_last, Fin.snoc_castSucc, hv.om]
    constructor
    · rintro ⟨k, hk, hφ⟩
      obtain ⟨m₀, hm₀⟩ := mem_omega_iff.1 hk
      exact ⟨m₀, (ih C.liftNat (sn xs k) (Fin.cons m₀ m) x Ls (hv.liftNat k m₀ hm₀)).1 hφ⟩
    · rintro ⟨m₀, hφ⟩
      have hkN : natZ m₀ ∈ N := hN.mem_trans (mem_omega_iff.2 ⟨m₀, rfl⟩) (hv.om ▸ (xs C.om).2)
      exact ⟨⟨natZ m₀, hkN⟩, mem_omega_iff.2 ⟨m₀, rfl⟩,
        (ih C.liftNat (sn xs ⟨natZ m₀, hkN⟩) (Fin.cons m₀ m) x Ls
          (hv.liftNat _ m₀ rfl)).2 hφ⟩
  | exVec φ ih =>
    intro n C xs m x Ls hv
    let := setStr N
    simp only [trF, BoundedFormula.realize_ex, BoundedFormula.realize_inf, realize_reindex]
    have hin : ∀ y : {x // x ∈ N}, inXBF.Realize default
        (sn xs y ∘ ![C.sp.castSucc, Fin.last n]) ↔ y.1 ∈ ipsX h := fun y ↦ by
      rw [realize_inXBF hN hh (sn xs y ∘ ![C.sp.castSucc, Fin.last n])
        (by simpa [sn] using hv.sp)]
      simp [sn]
    simp only [hin]
    constructor
    · rintro ⟨y, hyX', hφ⟩
      have := (ih C.liftVec (sn xs y) m (Fin.cons ⟨y.1, hyX'⟩ x) Ls
        (hv.liftVec y ⟨y.1, hyX'⟩ rfl)).1 hφ
      rw [Fin.comp_cons] at this
      exact ⟨_, ⟨⟨y.1, hyX'⟩, rfl⟩, this⟩
    · rintro ⟨_, ⟨yv, rfl⟩, hφ⟩
      let y : {x // x ∈ N} := ⟨yv.1, hh.mem_N_of_mem_ipsX hN yv.2⟩
      refine ⟨y, yv.2, ?_⟩
      rw [ih C.liftVec (sn xs y) m (Fin.cons yv x) Ls (hv.liftVec y yv rfl), Fin.comp_cons]
      exact hφ

end Decode

/-! ### The standard layout (for `DefData.sep` / `sepName`, Pushes 26–27) -/

/-- The standard context: slots `[h, ω, distPar, shiftPar, gqPar, invPar]`, then the `c` sets,
the `a` naturals, the vectors `1 … b`, and **vector `0` last**. -/
def stdCtx (a b c : ℕ) : FCtx a (b + 1) c (6 + c + a + b + 1) where
  sp := ⟨0, by omega⟩
  om := ⟨1, by omega⟩
  dP := ⟨2, by omega⟩
  sP := ⟨3, by omega⟩
  gP := ⟨4, by omega⟩
  iP := ⟨5, by omega⟩
  sv := fun j ↦ ⟨6 + j, by omega⟩
  nv := fun k ↦ ⟨6 + c + k, by omega⟩
  vv := Fin.cons (Fin.last _) fun i ↦ ⟨6 + c + a + i, by omega⟩

/-- The translation in the standard layout: a formula with `6 + c + a + b` parameters and the
separated vector last (the shape `Lset.BoundedFormula Empty (k + 1)` of `sepName`). -/
noncomputable def trStd {a b c : ℕ} (φ : Fml a (b + 1) c) :
    Lset.BoundedFormula Empty (6 + c + a + b + 1) :=
  trF φ (stdCtx a b c)

/-- **Decoding in the standard layout**, in the form of `DefData.sep` (`a = 0`, `m = ![]`) and
`DefData.sigma_complete` (`a = 1`, `m = ![n]`): vector variable `0` is `x`, the others `v`. -/
theorem realize_trStd {N h : ZFSet.{0}} (hN : N.IsTransitive) (hh : IsIPS N h)
    (hI : InsertClosed N) {a b c : ℕ} (φ : Fml a (b + 1) c)
    (xs : Fin (6 + c + a + b + 1) → {x // x ∈ N}) (m : Fin a → ℕ) (v : Fin b → Vec h)
    (x : Vec h) (Ls : Fin c → ZFSet.{0})
    (h0 : (xs ⟨0, by omega⟩).1 = h) (h1 : (xs ⟨1, by omega⟩).1 = ZFSet.omega)
    (h2 : (xs ⟨2, by omega⟩).1 = distPar) (h3 : (xs ⟨3, by omega⟩).1 = shiftPar)
    (h4 : (xs ⟨4, by omega⟩).1 = gqPar) (h5 : (xs ⟨5, by omega⟩).1 = invPar)
    (hs : ∀ j : Fin c, (xs ⟨6 + j, by omega⟩).1 = Ls j)
    (hn : ∀ k : Fin a, (xs ⟨6 + c + k, by omega⟩).1 = natZ (m k))
    (hv : ∀ i : Fin b, (xs ⟨6 + c + a + i, by omega⟩).1 = (v i).1)
    (hx : (xs (Fin.last _)).1 = x.1) :
    (letI := setStr N; (trStd φ).Realize default xs) ↔
      φ.Holds (Set.range (embed hh)) m (Fin.cons (embed hh x) (embed hh ∘ v))
        (svalOf hh Ls) := by
  have hval : FVal (stdCtx a b c) xs h m (Fin.cons x v) Ls :=
    { sp := h0, om := h1, dP := h2, sP := h3, gP := h4, iP := h5, nv := hn
      vv := Fin.cases (by simpa [stdCtx] using hx) fun i ↦ by simpa [stdCtx] using hv i
      sv := hs }
  rw [trStd, realize_trF hN hh hI φ _ xs m _ Ls hval, Fin.comp_cons]

end OnbCohen.Hilbert
