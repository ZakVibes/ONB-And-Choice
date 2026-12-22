import OnbCohen.Hilbert.Codes
import OnbCohen.Cohen.CC

/-!
# Shallow `N`-relativised Hilbert-space predicates and Milestone M2 (Stage 4, Push 23)

Design `stage4-design.md` §2 and audit O12 §4 (amendments A7, A12). Everything here is defined for
an arbitrary transitive `N : ZFSet.{0}` (no forcing, no hull), with all set quantifiers visibly
bounded to `N`.

## Main definitions
* `funApp`, `packIPS`, `ipsX`, `ipsAdd`, `ipsSmul`, `ipsIp`, `vadd`, `vsmul`, `vip`, `decIp`,
  `vsub`, `distSq`, `IsZeroVec`, `vzero`: unpacking a 4-tuple `h = (X, add, smul, ip)` of function
  graphs in `N`.
* `IsIPS N h`: `h` is a complex inner product space in `N` over `N`'s complex numbers `CN N`
  (note `CN N` need not contain every Lean complex number `ℂ`; scalars range over `CN N`, with
  `HasGaussRat N` ensuring `ℚ(i) ⊆ CN N`, which is automatic whenever `N` is transitive,
  `N ⊨ ZF`, and `ω ∈ N`).
  Inner product axioms are stated on decoded values (`decC`), linear in the **second** slot
  (Mathlib's convention, A7).
* `IsSigmaHilbN N h`: `IsIPS N h` together with BFK `σ`-completeness in `N` (every decreasing
  sequence `C ∈ N` of nonempty closed subsets of `X` with diameters → 0 has nonempty intersection,
  measured via squared norms `distSq h x y < ε²` without square roots).
* `linCombN`, `IsONBN N h B`: `B ∈ N` is an orthonormal subset of `X` whose `ℚ(i)`-linear span
  (using scalars in `CN N` and `h`'s operations) is dense in `X`.
* `M2`: the Milestone M2 statement (`∃ N`, transitive countable model of `ZF + ¬CC` containing `ω`
  in which every `h ∈ N` satisfying `IsSigmaHilbN N h` has a `B ∈ N` satisfying `IsONBN N h B`).
-/

open FirstOrder FirstOrder.Language ZFSet

namespace OnbCohen.Hilbert

open OnbCohen.Forcing OnbCohen.Cohen

/-! ### Function graph application -/

/-- Value of a function graph `f` at `a` (the unique `y` with `(a, y) ∈ f`, or `∅` if none). -/
noncomputable def funApp (f a : ZFSet.{0}) : ZFSet.{0} :=
  open Classical in
  if h : ∃ y, ZFSet.pair a y ∈ f then h.choose else ∅

theorem pair_funApp_mem {A f a : ZFSet.{0}} (hf : IsFunOn A f) (ha : a ∈ A) :
    ZFSet.pair a (funApp f a) ∈ f := by
  classical
  obtain ⟨y, hy, _⟩ := hf.2 a ha
  have hex : ∃ y', ZFSet.pair a y' ∈ f := ⟨y, hy⟩
  rw [funApp, dite_eq_left hex]
  exact hex.choose_spec

theorem funApp_eq_of_mem {A f a y : ZFSet.{0}} (hf : IsFunOn A f) (ha : a ∈ A)
    (hy : ZFSet.pair a y ∈ f) : funApp f a = y := by
  obtain ⟨y₀, _, huniq⟩ := hf.2 a ha
  have h1 := huniq _ (pair_funApp_mem hf ha)
  have h2 := huniq _ hy
  exact h1.trans h2.symm

theorem funApp_eq_iff {A f a y : ZFSet.{0}} (hf : IsFunOn A f) (ha : a ∈ A) :
    funApp f a = y ↔ ZFSet.pair a y ∈ f :=
  ⟨fun h ↦ h ▸ pair_funApp_mem hf ha, funApp_eq_of_mem hf ha⟩

theorem funApp_mem_codomain {A B f a : ZFSet.{0}} (hf : IsFunOn A f)
    (hsub : f ⊆ ZFSet.prod A B) (ha : a ∈ A) : funApp f a ∈ B := by
  have hmem := hsub (pair_funApp_mem hf ha)
  obtain ⟨a', _, b', hb', heq⟩ := ZFSet.mem_prod.1 hmem
  rw [(ZFSet.pair_inj.1 heq).2]
  exact hb'

/-! ### Inner product space tuples `(X, add, smul, ip)` in `N` -/

/-- Pack `(X, add, smul, ip)` as nested right-associated Kuratowski pairs. -/
def packIPS (X add smul ip : ZFSet.{0}) : ZFSet.{0} :=
  ZFSet.pair X (ZFSet.pair add (ZFSet.pair smul ip))

/-- Underlying carrier set `X` of a space tuple `h = (X, add, smul, ip)`. -/
noncomputable def ipsX (h : ZFSet.{0}) : ZFSet.{0} := fstZ h

/-- Addition graph `add` of a space tuple `h = (X, add, smul, ip)`. -/
noncomputable def ipsAdd (h : ZFSet.{0}) : ZFSet.{0} := fstZ (sndZ h)

/-- Scalar multiplication graph `smul` of a space tuple `h = (X, add, smul, ip)`. -/
noncomputable def ipsSmul (h : ZFSet.{0}) : ZFSet.{0} := fstZ (sndZ (sndZ h))

/-- Inner product graph `ip` of a space tuple `h = (X, add, smul, ip)`. -/
noncomputable def ipsIp (h : ZFSet.{0}) : ZFSet.{0} := sndZ (sndZ (sndZ h))

@[simp] theorem ipsX_packIPS (X add smul ip : ZFSet.{0}) :
    ipsX (packIPS X add smul ip) = X := by
  simp [ipsX, packIPS]

@[simp] theorem ipsAdd_packIPS (X add smul ip : ZFSet.{0}) :
    ipsAdd (packIPS X add smul ip) = add := by
  simp [ipsAdd, packIPS]

@[simp] theorem ipsSmul_packIPS (X add smul ip : ZFSet.{0}) :
    ipsSmul (packIPS X add smul ip) = smul := by
  simp [ipsSmul, packIPS]

@[simp] theorem ipsIp_packIPS (X add smul ip : ZFSet.{0}) :
    ipsIp (packIPS X add smul ip) = ip := by
  simp [ipsIp, packIPS]

/-- Vector addition in `h`: `add(x, y)`. -/
noncomputable def vadd (h x y : ZFSet.{0}) : ZFSet.{0} :=
  funApp (ipsAdd h) (ZFSet.pair x y)

/-- Scalar multiplication in `h`: `smul(c, x)`. -/
noncomputable def vsmul (h c x : ZFSet.{0}) : ZFSet.{0} :=
  funApp (ipsSmul h) (ZFSet.pair c x)

/-- Coded inner product in `h`: `ip(x, y) ∈ CN N`. -/
noncomputable def vip (h x y : ZFSet.{0}) : ZFSet.{0} :=
  funApp (ipsIp h) (ZFSet.pair x y)

/-- Decoded complex inner product `decC (ip(x, y)) : ℂ`. -/
noncomputable def decIp (h x y : ZFSet.{0}) : ℂ :=
  decC (vip h x y)

/-- Vector subtraction in `h`: `x - y := add(x, smul(-1, y))`. -/
noncomputable def vsub (h x y : ZFSet.{0}) : ZFSet.{0} :=
  vadd h x (vsmul h (cpxRatCut (-1) 0) y)

/-- Decoded squared distance `‖x - y‖² = Re ⟨x - y, x - y⟩` in `h` (no square roots). -/
noncomputable def distSq (h x y : ZFSet.{0}) : ℝ :=
  (decIp h (vsub h x y) (vsub h x y)).re

/-- `z` is a left additive identity in `h`. -/
def IsZeroVec (h z : ZFSet.{0}) : Prop :=
  z ∈ ipsX h ∧ ∀ x ∈ ipsX h, vadd h z x = x

/-- The zero vector of `h` (unique once `IsIPS N h` holds). -/
noncomputable def vzero (h : ZFSet.{0}) : ZFSet.{0} :=
  open Classical in
  if h0 : ∃ z, IsZeroVec h z then h0.choose else ∅

/-! ### `IsIPS`: complex inner product space in `N` -/

/-- **`h` is a complex inner product space in `N`** (shallow `N`-relativised predicate).

`h ∈ N` is a 4-tuple `(X, add, smul, ip)` of function graphs (each of `ipsX h`, `ipsAdd h`,
`ipsSmul h`, `ipsIp h` lies in `N` when `N.IsTransitive`, via `mem_of_pair_mem_N`):
* `add ⊆ (X × X) × X`, `smul ⊆ (CN N × X) × X`, `ip ⊆ (X × X) × CN N`, each a total function on
  its domain (`IsFunOn`).
* Scalars range over `CN N` (the complex Dedekind-cut codes in `N`), which need **not** contain
  every complex number of Lean's `ℂ`. The field `has_gaussRat : HasGaussRat N` ensures that `CN N`
  at least contains all Gaussian rational codes `cpxRatCut a b` (automatic whenever `N` is
  transitive, `N ⊨ ZF`, and `ω ∈ N`), so `0`, `1`, `-1`, and `ℚ(i)`-combinations are well-defined
  inside `N`.
* Vector-space laws for `add`/`smul` hold on `X`, with scalar addition and multiplication laws
  stated through `decC` (audit O12, amendment A7).
* The inner product is conjugate-symmetric, **linear in the second slot** (Mathlib's convention),
  positive semidefinite, and vanishes on the diagonal only at `vzero h`. -/
structure IsIPS (N h : ZFSet.{0}) : Prop where
  mem_N : h ∈ N
  is_tuple : h = packIPS (ipsX h) (ipsAdd h) (ipsSmul h) (ipsIp h)
  has_gaussRat : HasGaussRat N
  add_fun : IsFunOn (ZFSet.prod (ipsX h) (ipsX h)) (ipsAdd h)
  add_sub : ipsAdd h ⊆ ZFSet.prod (ZFSet.prod (ipsX h) (ipsX h)) (ipsX h)
  smul_fun : IsFunOn (ZFSet.prod (CN N) (ipsX h)) (ipsSmul h)
  smul_sub : ipsSmul h ⊆ ZFSet.prod (ZFSet.prod (CN N) (ipsX h)) (ipsX h)
  ip_fun : IsFunOn (ZFSet.prod (ipsX h) (ipsX h)) (ipsIp h)
  ip_sub : ipsIp h ⊆ ZFSet.prod (ZFSet.prod (ipsX h) (ipsX h)) (CN N)
  exists_zero : ∃ z, IsZeroVec h z
  add_comm : ∀ x ∈ ipsX h, ∀ y ∈ ipsX h, vadd h x y = vadd h y x
  add_assoc : ∀ x ∈ ipsX h, ∀ y ∈ ipsX h, ∀ z ∈ ipsX h,
    vadd h (vadd h x y) z = vadd h x (vadd h y z)
  exists_neg : ∀ x ∈ ipsX h, ∃ y ∈ ipsX h, vadd h x y = vzero h
  one_smul : ∀ c ∈ CN N, decC c = 1 → ∀ x ∈ ipsX h, vsmul h c x = x
  mul_smul : ∀ c₁ ∈ CN N, ∀ c₂ ∈ CN N, ∀ c₃ ∈ CN N,
    decC c₃ = decC c₁ * decC c₂ →
    ∀ x ∈ ipsX h, vsmul h c₃ x = vsmul h c₁ (vsmul h c₂ x)
  add_smul : ∀ c₁ ∈ CN N, ∀ c₂ ∈ CN N, ∀ c₃ ∈ CN N,
    decC c₃ = decC c₁ + decC c₂ →
    ∀ x ∈ ipsX h, vsmul h c₃ x = vadd h (vsmul h c₁ x) (vsmul h c₂ x)
  smul_add : ∀ c ∈ CN N, ∀ x ∈ ipsX h, ∀ y ∈ ipsX h,
    vsmul h c (vadd h x y) = vadd h (vsmul h c x) (vsmul h c y)
  ip_conj_symm : ∀ x ∈ ipsX h, ∀ y ∈ ipsX h,
    starRingEnd ℂ (decIp h x y) = decIp h y x
  ip_add_right : ∀ x ∈ ipsX h, ∀ y ∈ ipsX h, ∀ z ∈ ipsX h,
    decIp h x (vadd h y z) = decIp h x y + decIp h x z
  ip_smul_right : ∀ c ∈ CN N, ∀ x ∈ ipsX h, ∀ y ∈ ipsX h,
    decIp h x (vsmul h c y) = decC c * decIp h x y
  ip_self_nonneg : ∀ x ∈ ipsX h, 0 ≤ (decIp h x x).re
  ip_self_eq_zero : ∀ x ∈ ipsX h, decIp h x x = 0 → x = vzero h

namespace IsIPS

variable {N h : ZFSet.{0}} (hh : IsIPS N h)
include hh

theorem vadd_mem {x y : ZFSet.{0}} (hx : x ∈ ipsX h) (hy : y ∈ ipsX h) :
    vadd h x y ∈ ipsX h :=
  funApp_mem_codomain hh.add_fun hh.add_sub (ZFSet.pair_mem_prod.2 ⟨hx, hy⟩)

theorem vsmul_mem {c x : ZFSet.{0}} (hc : c ∈ CN N) (hx : x ∈ ipsX h) :
    vsmul h c x ∈ ipsX h :=
  funApp_mem_codomain hh.smul_fun hh.smul_sub (ZFSet.pair_mem_prod.2 ⟨hc, hx⟩)

theorem vip_mem {x y : ZFSet.{0}} (hx : x ∈ ipsX h) (hy : y ∈ ipsX h) :
    vip h x y ∈ CN N :=
  funApp_mem_codomain hh.ip_fun hh.ip_sub (ZFSet.pair_mem_prod.2 ⟨hx, hy⟩)

theorem vsub_mem {x y : ZFSet.{0}} (hx : x ∈ ipsX h) (hy : y ∈ ipsX h) :
    vsub h x y ∈ ipsX h :=
  hh.vadd_mem hx (hh.vsmul_mem (hh.has_gaussRat.mem_CN (-1) 0) hy)

theorem isZeroVec_vzero : IsZeroVec h (vzero h) := by
  classical
  rw [vzero, dite_eq_left hh.exists_zero]
  exact hh.exists_zero.choose_spec

theorem vzero_mem : vzero h ∈ ipsX h :=
  hh.isZeroVec_vzero.1

theorem vadd_vzero_left {x : ZFSet.{0}} (hx : x ∈ ipsX h) : vadd h (vzero h) x = x :=
  hh.isZeroVec_vzero.2 x hx

theorem vadd_vzero_right {x : ZFSet.{0}} (hx : x ∈ ipsX h) : vadd h x (vzero h) = x := by
  rw [hh.add_comm x hx (vzero h) hh.vzero_mem, hh.vadd_vzero_left hx]

theorem eq_vzero_of_isZeroVec {z : ZFSet.{0}} (hz : IsZeroVec h z) : z = vzero h := by
  calc z = vadd h (vzero h) z := (hh.vadd_vzero_left hz.1).symm
    _ = vadd h z (vzero h) := hh.add_comm _ hh.vzero_mem _ hz.1
    _ = vzero h := hz.2 _ hh.vzero_mem

theorem vadd_left_cancel {x y z : ZFSet.{0}} (hx : x ∈ ipsX h) (hy : y ∈ ipsX h)
    (hz : z ∈ ipsX h) (heq : vadd h x y = vadd h x z) : y = z := by
  obtain ⟨w, hw, hxw⟩ := hh.exists_neg x hx
  have hwx : vadd h w x = vzero h := by rw [hh.add_comm w hw x hx, hxw]
  calc y = vadd h (vzero h) y := (hh.vadd_vzero_left hy).symm
    _ = vadd h (vadd h w x) y := by rw [hwx]
    _ = vadd h w (vadd h x y) := hh.add_assoc w hw x hx y hy
    _ = vadd h w (vadd h x z) := by rw [heq]
    _ = vadd h (vadd h w x) z := (hh.add_assoc w hw x hx z hz).symm
    _ = vadd h (vzero h) z := by rw [hwx]
    _ = z := hh.vadd_vzero_left hz

theorem zero_smul {c x : ZFSet.{0}} (hc : c ∈ CN N) (hc0 : decC c = 0) (hx : x ∈ ipsX h) :
    vsmul h c x = vzero h := by
  have h1 : vsmul h c x = vadd h (vsmul h c x) (vsmul h c x) :=
    hh.add_smul c hc c hc c hc (by simp [hc0]) x hx
  have h2 : vadd h (vsmul h c x) (vzero h) = vadd h (vsmul h c x) (vsmul h c x) := by
    rw [hh.vadd_vzero_right (hh.vsmul_mem hc hx), ← h1]
  exact (hh.vadd_left_cancel (hh.vsmul_mem hc hx) hh.vzero_mem (hh.vsmul_mem hc hx) h2).symm

theorem smul_zero {c : ZFSet.{0}} (hc : c ∈ CN N) : vsmul h c (vzero h) = vzero h := by
  have h1 : vsmul h c (vzero h) = vadd h (vsmul h c (vzero h)) (vsmul h c (vzero h)) := by
    conv_lhs => rw [← hh.vadd_vzero_left hh.vzero_mem]
    exact hh.smul_add c hc _ hh.vzero_mem _ hh.vzero_mem
  have h2 : vadd h (vsmul h c (vzero h)) (vzero h) =
      vadd h (vsmul h c (vzero h)) (vsmul h c (vzero h)) := by
    rw [hh.vadd_vzero_right (hh.vsmul_mem hc hh.vzero_mem), ← h1]
  exact (hh.vadd_left_cancel (hh.vsmul_mem hc hh.vzero_mem) hh.vzero_mem
    (hh.vsmul_mem hc hh.vzero_mem) h2).symm

theorem vsub_self {x : ZFSet.{0}} (hx : x ∈ ipsX h) : vsub h x x = vzero h := by
  have h1 : cpxRatCut 1 0 ∈ CN N := hh.has_gaussRat.mem_CN 1 0
  have hm1 : cpxRatCut (-1) 0 ∈ CN N := hh.has_gaussRat.mem_CN (-1) 0
  have h0 : cpxRatCut 0 0 ∈ CN N := hh.has_gaussRat.mem_CN 0 0
  have d1 : decC (cpxRatCut 1 0) = 1 := by simp
  have dm1 : decC (cpxRatCut (-1) 0) = -1 := by simp
  have d0 : decC (cpxRatCut 0 0) = 0 := by simp
  rw [vsub]
  calc vadd h x (vsmul h (cpxRatCut (-1) 0) x)
      = vadd h (vsmul h (cpxRatCut 1 0) x) (vsmul h (cpxRatCut (-1) 0) x) := by
          rw [hh.one_smul _ h1 d1 x hx]
    _ = vsmul h (cpxRatCut 0 0) x :=
          (hh.add_smul _ h1 _ hm1 _ h0 (by simp [d1, dm1, d0]) x hx).symm
    _ = vzero h := hh.zero_smul h0 d0 hx

theorem vsub_eq_vzero_iff {x y : ZFSet.{0}} (hx : x ∈ ipsX h) (hy : y ∈ ipsX h) :
    vsub h x y = vzero h ↔ x = y := by
  constructor
  · intro heq
    have hmy : vsmul h (cpxRatCut (-1) 0) y ∈ ipsX h :=
      hh.vsmul_mem (hh.has_gaussRat.mem_CN (-1) 0) hy
    have h1 : vadd h (vsmul h (cpxRatCut (-1) 0) y) x =
        vadd h (vsmul h (cpxRatCut (-1) 0) y) y := by
      rw [hh.add_comm _ hmy x hx, hh.add_comm _ hmy y hy]
      exact heq.trans (hh.vsub_self hy).symm
    exact hh.vadd_left_cancel hmy hx hy h1
  · rintro rfl
    exact hh.vsub_self hx

theorem ip_add_left {x y z : ZFSet.{0}} (hx : x ∈ ipsX h) (hy : y ∈ ipsX h) (hz : z ∈ ipsX h) :
    decIp h (vadd h x y) z = decIp h x z + decIp h y z := by
  rw [← hh.ip_conj_symm z hz (vadd h x y) (hh.vadd_mem hx hy),
    hh.ip_add_right z hz x hx y hy, map_add,
    hh.ip_conj_symm z hz x hx, hh.ip_conj_symm z hz y hy]

theorem ip_smul_left {c x y : ZFSet.{0}} (hc : c ∈ CN N) (hx : x ∈ ipsX h) (hy : y ∈ ipsX h) :
    decIp h (vsmul h c x) y = starRingEnd ℂ (decC c) * decIp h x y := by
  rw [← hh.ip_conj_symm y hy (vsmul h c x) (hh.vsmul_mem hc hx),
    hh.ip_smul_right c hc y hy x hx, map_mul, hh.ip_conj_symm y hy x hx]

theorem ip_zero_right {x : ZFSet.{0}} (hx : x ∈ ipsX h) : decIp h x (vzero h) = 0 := by
  have h0 := hh.has_gaussRat.mem_CN 0 0
  have d0 : decC (cpxRatCut 0 0) = 0 := by simp
  rw [← hh.zero_smul h0 d0 hh.vzero_mem, hh.ip_smul_right _ h0 x hx _ hh.vzero_mem, d0, zero_mul]

theorem ip_zero_left {x : ZFSet.{0}} (hx : x ∈ ipsX h) : decIp h (vzero h) x = 0 := by
  rw [← hh.ip_conj_symm x hx _ hh.vzero_mem, hh.ip_zero_right hx, map_zero]

theorem ip_self_im {x : ZFSet.{0}} (hx : x ∈ ipsX h) : (decIp h x x).im = 0 := by
  have hsym := hh.ip_conj_symm x hx x hx
  have him : -(decIp h x x).im = (decIp h x x).im := by
    simpa [Complex.conj_im] using congrArg Complex.im hsym
  linarith

theorem ip_self_eq_re {x : ZFSet.{0}} (hx : x ∈ ipsX h) :
    decIp h x x = ((decIp h x x).re : ℂ) := by
  apply Complex.ext <;> simp [hh.ip_self_im hx]

theorem ip_self_eq_zero_iff {x : ZFSet.{0}} (hx : x ∈ ipsX h) :
    decIp h x x = 0 ↔ x = vzero h :=
  ⟨hh.ip_self_eq_zero x hx, fun h ↦ h ▸ hh.ip_zero_right hh.vzero_mem⟩

theorem distSq_nonneg {x y : ZFSet.{0}} (hx : x ∈ ipsX h) (hy : y ∈ ipsX h) :
    0 ≤ distSq h x y :=
  hh.ip_self_nonneg _ (hh.vsub_mem hx hy)

theorem distSq_self {x : ZFSet.{0}} (hx : x ∈ ipsX h) : distSq h x x = 0 := by
  simp [distSq, hh.vsub_self hx, hh.ip_zero_right hh.vzero_mem]

theorem distSq_eq_zero_iff {x y : ZFSet.{0}} (hx : x ∈ ipsX h) (hy : y ∈ ipsX h) :
    distSq h x y = 0 ↔ x = y := by
  rw [← hh.vsub_eq_vzero_iff hx hy, ← hh.ip_self_eq_zero_iff (hh.vsub_mem hx hy),
    hh.ip_self_eq_re (hh.vsub_mem hx hy), Complex.ofReal_eq_zero, distSq]

end IsIPS

/-! ### `IsSigmaHilbN`: `σ`-complete Hilbert space in `N` (BFK form) -/

/-- **`h` is a `σ`-complete complex Hilbert space in `N`** (Blackadar–Farah–Karagila / BFK form).

`IsIPS N h` together with: every sequence `C ∈ N` (`IsFunOn ZFSet.omega C`) of subsets of `X`
which are nonempty, closed in `X` (approximable within every rational `ε > 0` implies membership),
decreasing (`C_{n+1} ⊆ C_n`), and have diameters tending to `0` (`distSq h x y < ε²` for all
`x, y ∈ C_n` for some `n`), has a common point `z ∈ X` lying in every `C_n`.
All distances use decoded squared norms `distSq h x y = Re ⟨x - y, x - y⟩` without square roots. -/
structure IsSigmaHilbN (N h : ZFSet.{0}) : Prop where
  isIPS : IsIPS N h
  complete : ∀ C ∈ N, IsFunOn ZFSet.omega C →
    (∀ n : ℕ, funApp C (natZ n) ⊆ ipsX h) →
    (∀ n : ℕ, ∃ x, x ∈ funApp C (natZ n)) →
    (∀ n : ℕ, ∀ x ∈ ipsX h,
      (∀ ε : ℚ, 0 < ε → ∃ y ∈ funApp C (natZ n), distSq h x y < (ε : ℝ) ^ 2) →
      x ∈ funApp C (natZ n)) →
    (∀ n : ℕ, funApp C (natZ (n + 1)) ⊆ funApp C (natZ n)) →
    (∀ ε : ℚ, 0 < ε → ∃ n : ℕ, ∀ x ∈ funApp C (natZ n), ∀ y ∈ funApp C (natZ n),
      distSq h x y < (ε : ℝ) ^ 2) →
    ∃ z ∈ ipsX h, ∀ n : ℕ, z ∈ funApp C (natZ n)

/-! ### `IsONBN`: orthonormal basis in `N` -/

/-- Finite linear combination in `h` of a list of `(scalar, vector)` pairs
(empty sum = `vzero h`). -/
noncomputable def linCombN (h : ZFSet.{0}) : List (ZFSet.{0} × ZFSet.{0}) → ZFSet.{0}
  | [] => vzero h
  | (c, b) :: rest => vadd h (vsmul h c b) (linCombN h rest)

theorem linCombN_mem {N h : ZFSet.{0}} (hh : IsIPS N h) (l : List (ZFSet.{0} × ZFSet.{0}))
    (hl : ∀ p ∈ l, p.1 ∈ CN N ∧ p.2 ∈ ipsX h) : linCombN h l ∈ ipsX h := by
  induction l with
  | nil => exact hh.vzero_mem
  | cons p rest ih =>
    have hp := hl p List.mem_cons_self
    have hrest := ih fun q hq ↦ hl q (List.mem_cons_of_mem p hq)
    exact hh.vadd_mem (hh.vsmul_mem hp.1 hp.2) hrest

/-- **`B` is an orthonormal basis of `h` in `N`.**

* `B ∈ N` and `B ⊆ X`;
* `B` is orthonormal: `decIp h b b' = if b = b' then 1 else 0` for all `b, b' ∈ B`;
* density of the span: for every `x ∈ X` and rational `ε > 0`, there is a finite list of pairs
  `(c, b)` with `c ∈ CN N` decoding to a Gaussian rational `a + b' i` (`a, b' : ℚ`) and `b ∈ B`,
  whose `N`-linear combination `linCombN h l` satisfies `distSq h x (linCombN h l) < ε²`.

**Why this is `N`'s "closed span of `B` is `X`":** in `ZF`, every finite list of elements of `N` is
coded inside `N` (via finite functions from `natZ k`), and `ℚ(i)` is dense in `ℂ^N`. Thus
approximating `x ∈ X` by a finite `ℂ^N`-combination of elements of `B` within every positive real
of `N` is equivalent to approximating `x` by a finite `ℚ(i)`-combination (with codes in `CN N`)
within every rational `ε > 0`. -/
structure IsONBN (N h B : ZFSet.{0}) : Prop where
  mem_N : B ∈ N
  subset_X : B ⊆ ipsX h
  orthonormal : ∀ b ∈ B, ∀ b' ∈ B,
    open Classical in decIp h b b' = if b = b' then 1 else 0
  dense_span : ∀ x ∈ ipsX h, ∀ ε : ℚ, 0 < ε →
    ∃ l : List (ZFSet.{0} × ZFSet.{0}),
      (∀ p ∈ l, p.1 ∈ CN N ∧
        (∃ a b : ℚ, decC p.1 = (a : ℂ) + (b : ℂ) * Complex.I) ∧ p.2 ∈ B) ∧
      distSq h x (linCombN h l) < (ε : ℝ) ^ 2

/-! ### Milestone M2 statement -/

/-- **Milestone M2 (shallow `ONBσ` + `¬CC` in a countable transitive model of `ZF`).**

There is a transitive, countable set `N ∋ ω` whose elements, with real membership (`setStr N`),
satisfy `ZF Lset` and `∼(CC Lset)`, and in which every `σ`-complete complex inner product space
`h ∈ N` (`IsSigmaHilbN N h`) has an orthonormal basis `B ∈ N` (`IsONBN N h B`).

*Note (audit O12, A12):* `IsSigmaHilbN` and `IsONBN` are shallow (`N`-relativised meta-level)
predicates. Establishing semantic non-derivability `ZF + ONBσ ⊬ CC` for a first-order sentence
`ONBσ` in `Lset` additionally requires the deep sentence and its shallow twin (Milestone M3).

*`HasGaussRat N` is stated explicitly (orchestrator, Push 23 check):* `IsIPS` requires it, so an
`N` lacking the Gaussian-rational codes would satisfy the last clause vacuously. With it, the
trivial space `({0}, …)` is a σ-complete space of `N` whenever it is in `N`. -/
def M2 : Prop :=
  ∃ N : ZFSet.{0}, N.IsTransitive ∧ ZFSet.omega ∈ N ∧
    {x | x ∈ N}.Countable ∧
    (letI := setStr N; {x // x ∈ N} ⊨ ZF Lset) ∧
    (letI := setStr N; {x // x ∈ N} ⊨ ∼(CC Lset)) ∧ HasGaussRat N ∧
    ∀ h ∈ N, IsSigmaHilbN N h → ∃ B ∈ N, IsONBN N h B

end OnbCohen.Hilbert
