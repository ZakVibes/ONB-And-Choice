import OnbCohen.Hilbert.M3.IpsValues

/-!
# The graph clauses of the M3 inner product space formula

The three operation graphs are total and single-valued on the prescribed pair domain. Every
entry is an ordered pair with an input in that domain and an output in the prescribed codomain.
The formula names the two inputs separately, so it never quantifies over a product set as a
single object and never assumes that the product set belongs to the model.
-/

open FirstOrder Language ZFSet
open OnbCohen.Forcing OnbCohen.Cohen

namespace OnbCohen.Hilbert

variable {N : ZFSet.{0}}

/-- The decoded operation graphs in slots `(w, X, A, M, I)`. -/
structure IpsGraphs (N : ZFSet.{0}) (v : Fin 5 → ZFSet.{0}) : Prop where
  add : BinaryGraphOn (v 1) (v 1) (v 1) (v 2)
  smul : BinaryGraphOn (CN N) (v 1) (v 1) (v 3)
  ip : BinaryGraphOn (v 1) (v 1) (CN N) (v 4)

private abbrev pairAt {k : ℕ} (p x y : Fin k) : Lset.BoundedFormula Empty k :=
  reindex isPairBF (Fin.rev ∘ ![p, x, y])

private abbrev entryAt {k : ℕ} (x y z G : Fin k) : Lset.BoundedFormula Empty k :=
  reindex pairPairInBF (Fin.rev ∘ ![x, y, z, G])

private abbrev graphSubst {k : ℕ} (P : Lset.BoundedFormula Empty 3) (w X a : Fin k) :
    Lset.BoundedFormula Empty k :=
  atSlots P ![w, X, a]

/-- In variables `(w, X, G)`, the graph `G` is a function with input domain `L × X`
and output in `R`. The formulas `left` and `out` express membership in `L` and `R`
in variables `(w, X, a)`. -/
@[irreducible]
def binaryGraphBF (left out : Lset.BoundedFormula Empty 3) : Lset.BoundedFormula Empty 3 :=
  -- The innermost context of the subset clause is (p₀, z, y, x, p, w, X, G).
  (∀' ((memAt 0 3).imp (∃' (∃' (∃' (∃'
    (pairAt 4 0 1 ⊓ pairAt 0 3 2 ⊓ graphSubst left 5 6 3 ⊓ memAt 2 6 ⊓
      graphSubst out 5 6 1))))))) ⊓
  -- The uniqueness test has context (z', z, y, x, w, X, G).
  (∀' (∀' ((graphSubst left 2 3 1 ⊓ memAt 0 3).imp
    (∃' (entryAt 2 1 0 5 ⊓ (∀' ((entryAt 3 2 0 6).imp (eqAt 0 1))))))))

/-- The binary graph clause describes `IsFunOn` and the product subset separately. -/
theorem defByOn_binaryGraphBF (hN : N.IsTransitive)
    {L R : ZFSet.{0} → ZFSet.{0}} {left out : Lset.BoundedFormula Empty 3}
    (hleft : DefByOn N (fun v ↦ v 0 = ZFSet.omega) left fun v ↦ v 2 ∈ L (v 1))
    (hout : DefByOn N (fun v ↦ v 0 = ZFSet.omega) out fun v ↦ v 2 ∈ R (v 1))
    (hL : ∀ {X x}, X ∈ N → x ∈ L X → x ∈ N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega) (binaryGraphBF left out) fun v ↦
      IsFunOn (ZFSet.prod (L (v 1)) (v 1)) (v 2) ∧
        v 2 ⊆ ZFSet.prod (ZFSet.prod (L (v 1)) (v 1)) (R (v 1)) := by
  rw [binaryGraphBF]
  have hp := (DefBy.isPair (N := N) hN (4 : Fin 8) 0 1).defByOn
    (fun v ↦ v 5 = ZFSet.omega)
  have hq := (DefBy.isPair (N := N) hN (0 : Fin 8) 3 2).defByOn
    (fun v ↦ v 5 = ZFSet.omega)
  have hx := hleft.substW (![5, 6, 3] : Fin 3 → Fin 8)
  have hy := (DefBy.mem (N := N) (2 : Fin 8) 6).defByOn (fun v ↦ v 5 = ZFSet.omega)
  have hz := hout.substW (![5, 6, 1] : Fin 3 → Fin 8)
  have hsubBody := (((hp.and hq).and hx).and hy).and hz
  have hsubExists := (((hsubBody.ex_tail (C := fun u ↦ u 4 = ZFSet.omega)).ex_tail
    (C := fun u ↦ u 3 = ZFSet.omega)).ex_tail (C := fun u ↦ u 2 = ZFSet.omega)).ex_tail
      (C := fun u ↦ u 1 = ZFSet.omega)
  have hmem := (DefBy.mem (N := N) (0 : Fin 4) 3).defByOn (fun u ↦ u 1 = ZFSet.omega)
  have hsub := (hmem.imp hsubExists).all_tail (C := fun u ↦ u 0 = ZFSet.omega)
  have hentry := (DefBy.pairPairIn (N := N) hN (2 : Fin 6) 1 0 5).defByOn
    (fun u ↦ u 3 = ZFSet.omega)
  have hentry' := (DefBy.pairPairIn (N := N) hN (3 : Fin 7) 2 0 6).defByOn
    (fun u ↦ u 4 = ZFSet.omega)
  have heq := (DefBy.eq (N := N) (0 : Fin 7) 1).defByOn (fun u ↦ u 4 = ZFSet.omega)
  have hunique := (hentry'.imp heq).all_tail (C := fun u ↦ u 3 = ZFSet.omega)
  have hvalue := (hentry.and hunique).ex_tail (C := fun u ↦ u 2 = ZFSet.omega)
  have hdom := (hleft.substW (![2, 3, 1] : Fin 3 → Fin 5)).and
    ((DefBy.mem (N := N) (0 : Fin 5) 3).defByOn (fun u ↦ u 2 = ZFSet.omega))
  have htotal := ((hdom.imp hvalue).all_tail
    (C := fun u ↦ u 1 = ZFSet.omega)).all_tail (C := fun u ↦ u 0 = ZFSet.omega)
  refine (hsub.and htotal).of_iff fun v hv _ ↦ ?_
  let X := v 1
  let G := v 2
  change
    ((∀ p ∈ N, p ∈ G → ∃ x ∈ N, ∃ y ∈ N, ∃ z ∈ N, ∃ q ∈ N,
      (((p = ZFSet.pair q z ∧ q = ZFSet.pair x y) ∧ x ∈ L X) ∧ y ∈ X) ∧ z ∈ R X) ∧
     (∀ x ∈ N, ∀ y ∈ N, x ∈ L X ∧ y ∈ X →
      ∃ z ∈ N, ZFSet.pair (ZFSet.pair x y) z ∈ G ∧
        ∀ z' ∈ N, ZFSet.pair (ZFSet.pair x y) z' ∈ G → z' = z)) ↔
    IsFunOn (ZFSet.prod (L X) X) G ∧ G ⊆ ZFSet.prod (ZFSet.prod (L X) X) (R X)
  constructor
  · rintro ⟨hsub', htotal'⟩
    have hs : G ⊆ ZFSet.prod (ZFSet.prod (L X) X) (R X) := by
      intro p hpG
      obtain ⟨x, _, y, _, z, _, q, _, ⟨⟨⟨hp', hq'⟩, hx'⟩, hy'⟩, hz'⟩ :=
        hsub' p (hN.mem_trans hpG (hv 2)) hpG
      exact ZFSet.mem_prod.2 ⟨q, ZFSet.mem_prod.2 ⟨x, hx', y, hy', hq'⟩, z, hz', hp'⟩
    refine ⟨⟨?_, ?_⟩, hs⟩
    · intro p hpG
      obtain ⟨q, hq', z, _, hp'⟩ := ZFSet.mem_prod.1 (hs hpG)
      exact ⟨q, hq', z, hp'⟩
    · intro q hq'
      obtain ⟨x, hx', y, hy', rfl⟩ := ZFSet.mem_prod.1 hq'
      obtain ⟨z, _, hz', hu⟩ :=
        htotal' x (hL (hv 1) hx') y (hN.mem_trans hy' (hv 1)) ⟨hx', hy'⟩
      exact ⟨z, hz', fun z' hz' ↦ hu z' (mem_of_pair_mem_N hN (hN.mem_trans hz' (hv 2))).2 hz'⟩
  · rintro ⟨hf, hs⟩
    refine ⟨?_, ?_⟩
    · intro p hpN hpG
      obtain ⟨q, hq', z, hz', rfl⟩ := ZFSet.mem_prod.1 (hs hpG)
      have ⟨hqN, hzN⟩ := mem_of_pair_mem_N hN hpN
      obtain ⟨x, hx', y, hy', rfl⟩ := ZFSet.mem_prod.1 hq'
      have ⟨hxN, hyN⟩ := mem_of_pair_mem_N hN hqN
      exact ⟨x, hxN, y, hyN, z, hzN, _, hqN, ⟨⟨⟨rfl, rfl⟩, hx'⟩, hy'⟩, hz'⟩
    · rintro x _ y _ ⟨hx', hy'⟩
      obtain ⟨z, hz', hu⟩ := hf.2 _ (ZFSet.pair_mem_prod.2 ⟨hx', hy'⟩)
      exact ⟨z, (mem_of_pair_mem_N hN (hN.mem_trans hz' (hv 2))).2, hz', fun z' _ ↦ hu z'⟩

/-- In variables `(w, X, A)`, addition is a function from `X × X` to `X`. -/
@[irreducible]
def addGraphBF : Lset.BoundedFormula Empty 3 :=
  binaryGraphBF (memAt 2 1) (memAt 2 1)

/-- In variables `(w, X, M)`, scalar multiplication is a function from `CN × X` to `X`. -/
@[irreducible]
def smulGraphBF : Lset.BoundedFormula Empty 3 :=
  binaryGraphBF (reindex isCpxBF (Fin.rev ∘ ![0, 2] ∘ Fin.rev)) (memAt 2 1)

/-- In variables `(w, X, I)`, the inner product is a function from `X × X` to `CN`. -/
@[irreducible]
def ipGraphBF : Lset.BoundedFormula Empty 3 :=
  binaryGraphBF (memAt 2 1) (reindex isCpxBF (Fin.rev ∘ ![0, 2] ∘ Fin.rev))

/-- Meaning of the addition graph clause. -/
theorem defByOn_addGraphBF (hN : N.IsTransitive) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega) addGraphBF fun v ↦
      IsFunOn (ZFSet.prod (v 1) (v 1)) (v 2) ∧
        v 2 ⊆ ZFSet.prod (ZFSet.prod (v 1) (v 1)) (v 1) := by
  rw [addGraphBF]
  have hm := (DefBy.mem (N := N) (2 : Fin 3) 1).defByOn (fun v ↦ v 0 = ZFSet.omega)
  exact defByOn_binaryGraphBF hN (L := id) (R := id) hm hm fun hX hx ↦ hN.mem_trans hx hX

/-- Meaning of the scalar multiplication graph clause. -/
theorem defByOn_smulGraphBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega) smulGraphBF fun v ↦
      IsFunOn (ZFSet.prod (CN N) (v 1)) (v 2) ∧
        v 2 ⊆ ZFSet.prod (ZFSet.prod (CN N) (v 1)) (v 1) := by
  rw [smulGraphBF]
  have hleft := ((defByOn_isCpxBF hN hω hI).substW (![0, 2] : Fin 2 → Fin 3)).of_iff
    fun _ _ _ ↦ mem_CN.symm
  have hm := (DefBy.mem (N := N) (2 : Fin 3) 1).defByOn (fun v ↦ v 0 = ZFSet.omega)
  exact defByOn_binaryGraphBF hN (L := fun _ ↦ CN N) (R := id) hleft hm
    fun _ hx ↦ (mem_CN.1 hx).1

/-- Meaning of the inner product graph clause. -/
theorem defByOn_ipGraphBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N) (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega) ipGraphBF fun v ↦
      IsFunOn (ZFSet.prod (v 1) (v 1)) (v 2) ∧
        v 2 ⊆ ZFSet.prod (ZFSet.prod (v 1) (v 1)) (CN N) := by
  rw [ipGraphBF]
  have hout := ((defByOn_isCpxBF hN hω hI).substW (![0, 2] : Fin 2 → Fin 3)).of_iff
    fun _ _ _ ↦ mem_CN.symm
  have hm := (DefBy.mem (N := N) (2 : Fin 3) 1).defByOn (fun v ↦ v 0 = ZFSet.omega)
  exact defByOn_binaryGraphBF hN (L := id) (R := fun _ ↦ CN N) hm hout
    fun hX hx ↦ hN.mem_trans hx hX

end OnbCohen.Hilbert
