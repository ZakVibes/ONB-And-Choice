import OnbCohen.Hilbert.M3.OnbList

/-!
# The M3 orthonormal-basis formula `onbBF` (Push 36, part 2)

Design `m3-design.md` §5. Combines carrier inclusion (`B ⊆ ipsX h`), orthonormality
(`decIp h b b' = if b = b' then 1 else 0` via `isGaussBF 1 0` and `isGaussBF 0 0`), and density
of the `ℚ(i)`-linear span (via `approxSpanBF`) into `onbBF` and proves its exact equivalence
with `IsONBN`.

## Main definitions
* `orthoBF`, `denseSpanBF`, `onbBF`: irreducible builders in slots `(w, h, B)`.

## Main results
* `defByOn_orthoBF`, `defByOn_denseSpanBF`, `defByOn_onbBF`.
-/

open FirstOrder Language ZFSet OnbCohen.Forcing OnbCohen.Cohen

namespace OnbCohen.Hilbert

variable {N : ZFSet.{0}}

private abbrev OnbSubGuard (N : ZFSet.{0}) (v : Fin 3 → ZFSet.{0}) : Prop :=
  v 0 = ZFSet.omega ∧ IsIPS N (v 1) ∧ v 2 ⊆ ipsX (v 1)

/-- In slots `(w, h, B)`, any two elements `b, b' ∈ B` have inner product `1` if equal and `0`
otherwise. -/
@[irreducible]
def orthoBF : Lset.BoundedFormula Empty 3 :=
  allInBF 2 (allInBF 3 (∃' (ipEqAt 4 2 1 0 ⊓
    ((eqAt 2 1).imp (atSlots (isGaussBF 1 0) ![3, 0]) ⊓
      (∼(eqAt 2 1)).imp (atSlots (isGaussBF 0 0) ![3, 0])))))

theorem defByOn_orthoBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsIPS N (v 1) ∧ v 2 ⊆ ipsX (v 1))
      orthoBF fun v ↦
        ∀ b ∈ v 2, ∀ b' ∈ v 2,
          open Classical in decIp (v 1) b b' = if b = b' then 1 else 0 := by
  rw [orthoBF]
  let G1 (u : Fin 4 → ZFSet.{0}) := OnbSubGuard N (Matrix.vecTail u) ∧ u 0 ∈ u 3
  let G2 (u : Fin 5 → ZFSet.{0}) := G1 (Matrix.vecTail u) ∧ u 0 ∈ u 4
  have hip : DefByOn N (fun u : Fin 6 → ZFSet.{0} ↦ G2 (Matrix.vecTail u))
      (ipEqAt 4 2 1 0) (fun u ↦ u 0 = vip (u 4) (u 2) (u 1)) :=
    (defByOn_ipEqAt hN 4 2 1 0).mono fun _ _ h ↦
      ⟨h.1.1.2.1, h.1.1.2.2 h.1.2, h.1.1.2.2 h.2⟩
  have h1 := (defByOn_isGaussBF_dec hN hω hI 1 0).subst (![3, 0] : Fin 2 → Fin 6)
  have h0 := (defByOn_isGaussBF_dec hN hω hI 0 0).subst (![3, 0] : Fin 2 → Fin 6)
  have h1' : DefByOn N
      (fun u : Fin 6 → ZFSet.{0} ↦ G2 (Matrix.vecTail u) ∧ u 0 = vip (u 4) (u 2) (u 1))
      (atSlots (isGaussBF 1 0) ![3, 0])
      (fun u ↦ decC (u 0) = ((1 : ℚ) : ℂ) + ((0 : ℚ) : ℂ) * Complex.I) :=
    h1.mono fun u _ hu ↦ by
      refine ⟨hu.1.1.1.1, ?_⟩
      change IsCpx N (u 0)
      rw [hu.2]
      exact mem_CN.1 (hu.1.1.1.2.1.vip_mem (hu.1.1.1.2.2 hu.1.1.2) (hu.1.1.1.2.2 hu.1.2))
  have h0' : DefByOn N
      (fun u : Fin 6 → ZFSet.{0} ↦ G2 (Matrix.vecTail u) ∧ u 0 = vip (u 4) (u 2) (u 1))
      (atSlots (isGaussBF 0 0) ![3, 0])
      (fun u ↦ decC (u 0) = ((0 : ℚ) : ℂ) + ((0 : ℚ) : ℂ) * Complex.I) :=
    h0.mono fun u _ hu ↦ by
      refine ⟨hu.1.1.1.1, ?_⟩
      change IsCpx N (u 0)
      rw [hu.2]
      exact mem_CN.1 (hu.1.1.1.2.1.vip_mem (hu.1.1.1.2.2 hu.1.1.2) (hu.1.1.1.2.2 hu.1.2))
  have heq := (DefBy.eq (N := N) (2 : Fin 6) 1).defByOn
    (fun u ↦ G2 (Matrix.vecTail u) ∧ u 0 = vip (u 4) (u 2) (u 1))
  have hcase := (heq.imp h1').and (heq.not.imp h0')
  have hall := DefByOn.allIn (C := OnbSubGuard N) hN 2
    (DefByOn.allIn (C := G1) hN 3 (DefByOn.ex_of (C := G2) hip hcase))
  refine hall.of_iff fun v _ hG ↦ ?_
  refine forall₂_congr fun b hb ↦ forall₂_congr fun b' hb' ↦ ?_
  have hipN : vip (v 1) b b' ∈ N := hG.2.1.vip_mem_N (hG.2.2 hb) (hG.2.2 hb')
  change (∃ i ∈ N, i = vip (v 1) b b' ∧
      (b = b' → decC i = ((1 : ℚ) : ℂ) + ((0 : ℚ) : ℂ) * Complex.I) ∧
      (b ≠ b' → decC i = ((0 : ℚ) : ℂ) + ((0 : ℚ) : ℂ) * Complex.I)) ↔ _
  classical
  constructor
  · rintro ⟨i, _, rfl, hsame, hdiff⟩
    by_cases hbb : b = b'
    · rw [ite_eq_left hbb]
      simpa [decIp] using hsame hbb
    · rw [ite_eq_right hbb]
      simpa [decIp] using hdiff hbb
  · intro horth
    refine ⟨vip (v 1) b b', hipN, rfl, ?_, ?_⟩
    · intro hbb
      rw [ite_eq_left hbb] at horth
      simpa [decIp] using horth
    · intro hbb
      rw [ite_eq_right hbb] at horth
      simpa [decIp] using horth

/-- In slots `(w, h, B)`, every vector in `ipsX h` is approximated within every positive rational
radius by a finite `ℚ(i)`-linear combination of elements of `B`. -/
@[irreducible]
def denseSpanBF : Lset.BoundedFormula Empty 3 :=
  allSpaceBF 1 (allPositiveRatBF 1 (atSlots approxSpanBF ![2, 3, 4, 1, 0]))

theorem defByOn_denseSpanBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsIPS N (v 1) ∧ v 2 ⊆ ipsX (v 1))
      denseSpanBF fun v ↦
        ∀ x ∈ ipsX (v 1), ∀ ε : ℚ, 0 < ε →
          ∃ l : List (ZFSet.{0} × ZFSet.{0}),
            (∀ p ∈ l, p.1 ∈ CN N ∧
              (∃ a b : ℚ, decC p.1 = (a : ℂ) + (b : ℂ) * Complex.I) ∧ p.2 ∈ v 2) ∧
            distSq (v 1) x (linCombN (v 1) l) < (ε : ℝ) ^ 2 := by
  rw [denseSpanBF]
  have ha := (defByOn_approxSpanBF hN hω hI).subst (![2, 3, 4, 1, 0] : Fin 5 → Fin 5)
  have h := DefByOn.allSpace (C := OnbSubGuard N) hN 1 (fun _ h ↦ h.2.1)
    (defByOn_allPositiveRatBF hN hω hI 1 (fun _ h ↦ h.1.1)
      (ha.mono fun _ _ h ↦ ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2, h.1.2⟩))
  refine h.of_iff fun v _ _ ↦ ?_
  refine forall₂_congr fun x _ ↦ forall₂_congr fun ε _ ↦ ?_
  change (∃ q : ℚ, ratZ ε = ratZ q ∧
      ∃ l : List (ZFSet.{0} × ZFSet.{0}),
        (∀ p ∈ l, p.1 ∈ CN N ∧
          (∃ a b : ℚ, decC p.1 = (a : ℂ) + (b : ℂ) * Complex.I) ∧ p.2 ∈ v 2) ∧
        distSq (v 1) x (linCombN (v 1) l) < (q : ℝ) ^ 2) ↔ _
  constructor
  · rintro ⟨q, hq, l, hl, hdist⟩
    rw [← ratZ_injective hq] at hdist
    exact ⟨l, hl, hdist⟩
  · rintro ⟨l, hl, hdist⟩
    exact ⟨ε, rfl, l, hl, hdist⟩

/-- In slots `(w, h, B)`, `B` is an orthonormal basis of the coded inner product space `h`. -/
@[irreducible]
def onbBF : Lset.BoundedFormula Empty 3 :=
  spaceSubsetAt 1 2 ⊓ (orthoBF ⊓ denseSpanBF)

theorem defByOn_onbBF (hN : N.IsTransitive) (hω : ZFSet.omega ∈ N)
    (hI : InsertClosed N) :
    DefByOn N (fun v ↦ v 0 = ZFSet.omega ∧ IsIPS N (v 1))
      onbBF fun v ↦ IsONBN N (v 1) (v 2) := by
  rw [onbBF]
  let G (v : Fin 3 → ZFSet.{0}) := v 0 = ZFSet.omega ∧ IsIPS N (v 1)
  have hsub := (defByOn_spaceSubsetAt hN (1 : Fin 3) 2).mono (C' := G) fun _ _ h ↦ h.2
  have horth := (defByOn_orthoBF hN hω hI).mono
    (C' := fun v ↦ G v ∧ v 2 ⊆ ipsX (v 1)) fun _ _ h ↦ ⟨h.1.1, h.1.2, h.2⟩
  have hspan := (defByOn_denseSpanBF hN hω hI).mono
    (C' := fun v ↦ G v ∧ v 2 ⊆ ipsX (v 1)) fun _ _ h ↦ ⟨h.1.1, h.1.2, h.2⟩
  refine (hsub.and_of (horth.and hspan)).of_iff fun v hv _ ↦ ?_
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨hv 2, h1, h2, h3⟩, fun h ↦ ⟨h.subset_X, h.orthonormal, h.dense_span⟩⟩

end OnbCohen.Hilbert
