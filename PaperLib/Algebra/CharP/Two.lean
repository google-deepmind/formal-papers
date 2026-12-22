module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Prod
public import TauCeti.Algebra.CharP.Invertible
public import TauCeti.Algebra.CharP.Two

import Mathlib.Tactic.Abel

import Mathlib.Tactic.Ring

/-!
# Characteristic Two Versus Invertible Two: Involution Splitting and Quadratics

This module bridges `TauCeti.Algebra.CharP.Two` and `TauCeti.Algebra.CharP.Invertible` to develop
the algebraic dichotomy between modules over rings in which `2` is invertible and modules or
domains of characteristic `2`:

1. **Complementary eigenspace decomposition when `2` is invertible**: For any linear endomorphism
   `τ : Module.End R M` over a ring `R` equipped with `[Invertible (2 : R)]`, the even and odd
   operators `Module.End.evenProj τ` (`⅟2 • (1 + τ)`) and `Module.End.oddProj τ` (`⅟2 • (1 - τ)`)
   sum to `1`. When `τ ^ 2 = 1`, they form orthogonal idempotents with images `ker (τ - 1)` and
   `ker (τ + 1)`, splitting `M` into complementary `+1`- and `-1`-eigenspaces via the explicit
   linear isomorphism `Module.End.involutionEigenspaceEquiv`.
2. **Unipotent collapse and non-semisimplicity in characteristic `2`**: Over a ring `R` with
   `[CharP R 2]`, `τ - 1 = τ + 1`, the `+1`- and `-1`-eigenspaces coincide, and `τ ^ 2 = 1`
   implies `(τ + 1) ^ 2 = 0`. For the coordinate-swap involution `Module.End.swapProd R` on
   `R × R`, the fixed submodule is the diagonal `{(x, x) : x ∈ R}`, and over any ring of
   characteristic `2` (`1 ≠ 0` automatically) there exists no `swapProd R`-invariant complementary
   submodule in `R × R` (contrasted with `ZMod 3`, where `2` is invertible and an invariant
   complement exists).
3. **Separable versus purely inseparable quadratics in characteristic `2`**: In a commutative
   ring `S` of characteristic `2` without nonzero zero divisors, `x ^ 2 = s` has at most one
   solution (`CharTwo.eq_of_sq_eq_of_sq_eq`), whereas for `t ≠ 0` any root `a` of
   `x ^ 2 + t * x = s` generates the two-element solution set `{a, a + t}`
   (`CharTwo.setOf_sq_add_mul_eq`), and over a field `K` solvability of `x ^ 2 + t * x = s` for
   `t ≠ 0` reduces to the normalized Artin–Schreier equation `y ^ 2 + y = s / t ^ 2`
   (`Field.exists_sq_add_mul_eq_iff`).

## Main declarations

* `Module.End.evenProj`, `Module.End.oddProj`: even and odd linear operators `⅟2 • (1 ± τ)`.
* `Module.End.isIdempotentElem_evenProj`, `Module.End.isIdempotentElem_oddProj`,
  `Module.End.evenProj_mul_oddProj`, `Module.End.oddProj_mul_evenProj`: orthogonal idempotent laws
  when `τ ^ 2 = 1`.
* `Module.End.range_evenProj`, `Module.End.range_oddProj`: identification of the images of
  `evenProj τ` and `oddProj τ` with `LinearMap.ker (τ - 1)` and `LinearMap.ker (τ + 1)`.
* `Module.End.isCompl_ker_sub_one_ker_add_one`: `IsCompl (ker (τ - 1)) (ker (τ + 1))` when `2` is
  invertible and `τ ^ 2 = 1`.
* `Module.End.involutionEigenspaceEquiv`: explicit `R`-linear equivalence
  `M ≃ₗ[R] LinearMap.ker (τ - 1) × LinearMap.ker (τ + 1)`.
* `Module.End.ker_sub_one_eq_top_iff`, `Module.End.swapProd`, `Module.End.swapProd_sq`,
  `Module.End.mem_ker_swapProd_sub_one_iff`, `Module.End.swapProd_ne_one`: fixed-submodule criteria
  and coordinate-swap involution `(x, y) ↦ (y, x)` on `R × R`.
* `Module.End.exists_invariant_isCompl_swapProd_zmod_three`: positive invariant-complement witness
  for `swapProd (ZMod 3)`.
* `CharTwo.endo_sub_one_eq_add_one`, `CharTwo.ker_sub_one_eq_ker_add_one`,
  `CharTwo.add_one_sq_eq_zero`, `CharTwo.range_add_one_le_ker_sub_one`,
  `CharTwo.not_exists_invariant_isCompl_swapProd`: unipotent collapse of involutions and failure of
  invariant eigenspace complementation for `swapProd R` in characteristic `2`.
* `CharTwo.eq_of_sq_eq_of_sq_eq`, `CharTwo.ne_add_of_ne_zero`, `CharTwo.add_sq_add_mul_eq`,
  `CommSemiring.mul_add_eq_of_sq_add_mul_eq`, `CharTwo.setOf_sq_add_mul_eq`,
  `Field.exists_sq_add_mul_eq_iff`: purely inseparable and separable quadratic root structure.
-/

@[expose] public section

namespace Module.End

section InvertibleTwo

variable {R M : Type*} [Ring R] [Invertible (2 : R)] [AddCommGroup M] [Module R M]

/-- The even projection operator `x ↦ ⅟2 • (x + τ x)` associated to a linear endomorphism `τ` over
a ring in which `2` is invertible. -/
def evenProj (τ : Module.End R M) : Module.End R M :=
  (⟨⅟(2 : R), Set.invOf_mem_center (Set.ofNat_mem_center R 2)⟩ : Submonoid.center R) • (1 + τ)

/-- The odd projection operator `x ↦ ⅟2 • (x - τ x)` associated to a linear endomorphism `τ` over
a ring in which `2` is invertible. -/
def oddProj (τ : Module.End R M) : Module.End R M :=
  (⟨⅟(2 : R), Set.invOf_mem_center (Set.ofNat_mem_center R 2)⟩ : Submonoid.center R) • (1 - τ)

/-- Definitional expansion of `Module.End.evenProj` via the central scalar `⅟(2 : R)`. -/
theorem evenProj_def (τ : Module.End R M) :
    evenProj τ =
      (⟨⅟(2 : R), Set.invOf_mem_center (Set.ofNat_mem_center R 2)⟩ : Submonoid.center R) •
        (1 + τ) :=
  rfl

/-- Definitional expansion of `Module.End.oddProj` via the central scalar `⅟(2 : R)`. -/
theorem oddProj_def (τ : Module.End R M) :
    oddProj τ =
      (⟨⅟(2 : R), Set.invOf_mem_center (Set.ofNat_mem_center R 2)⟩ : Submonoid.center R) •
        (1 - τ) :=
  rfl

/-- Pointwise evaluation of `Module.End.evenProj τ` at `x : M`. -/
@[simp, grind =]
theorem evenProj_apply (τ : Module.End R M) (x : M) :
    evenProj τ x = ⅟(2 : R) • (x + τ x) :=
  rfl

/-- Pointwise evaluation of `Module.End.oddProj τ` at `x : M`. -/
@[simp, grind =]
theorem oddProj_apply (τ : Module.End R M) (x : M) :
    oddProj τ x = ⅟(2 : R) • (x - τ x) :=
  rfl

private lemma invOf_two_smul_add_self (x : M) : ⅟(2 : R) • (x + x) = x := by
  rw [← two_smul R x, smul_smul, invOf_mul_self, one_smul]

/-- For every linear endomorphism `τ`, the even and odd operators `evenProj τ` and `oddProj τ`
sum to the identity endomorphism `1`. -/
@[simp]
theorem evenProj_add_oddProj (τ : Module.End R M) :
    evenProj τ + oddProj τ = 1 := by
  ext x
  simp only [LinearMap.add_apply, evenProj_apply, oddProj_apply, one_apply_eq_self, ← smul_add,
    add_add_sub_cancel]
  exact invOf_two_smul_add_self x

private lemma apply_sq_eq_self {S N : Type*} [Semiring S] [AddCommMonoid N] [Module S N]
    {τ : Module.End S N} (hτ : τ ^ 2 = 1) (x : N) :
    τ (τ x) = x := by
  have h := LinearMap.congr_fun hτ x
  simpa [sq, mul_apply_eq_comp] using h

private lemma apply_evenProj_of_sq_eq_one {τ : Module.End R M} (hτ : τ ^ 2 = 1) (x : M) :
    τ (evenProj τ x) = evenProj τ x := by
  rw [evenProj_apply, map_smul, map_add, apply_sq_eq_self hτ, add_comm]

private lemma apply_oddProj_of_sq_eq_one {τ : Module.End R M} (hτ : τ ^ 2 = 1) (x : M) :
    τ (oddProj τ x) = -oddProj τ x := by
  rw [oddProj_apply, map_smul, map_sub, apply_sq_eq_self hτ, ← smul_neg, neg_sub]

/-- If `τ ^ 2 = 1` and `2` is invertible in `R`, then `evenProj τ` is idempotent. -/
theorem isIdempotentElem_evenProj {τ : Module.End R M} (hτ : τ ^ 2 = 1) :
    IsIdempotentElem (evenProj τ) := by
  ext x
  rw [mul_apply_eq_comp, evenProj_apply, apply_evenProj_of_sq_eq_one hτ,
    invOf_two_smul_add_self]

/-- If `τ ^ 2 = 1` and `2` is invertible in `R`, then `oddProj τ` is idempotent. -/
theorem isIdempotentElem_oddProj {τ : Module.End R M} (hτ : τ ^ 2 = 1) :
    IsIdempotentElem (oddProj τ) := by
  ext x
  rw [mul_apply_eq_comp, oddProj_apply, apply_oddProj_of_sq_eq_one hτ, sub_neg_eq_add,
    invOf_two_smul_add_self]

/-- If `τ ^ 2 = 1` and `2` is invertible in `R`, then `evenProj τ * oddProj τ = 0`. -/
theorem evenProj_mul_oddProj {τ : Module.End R M} (hτ : τ ^ 2 = 1) :
    evenProj τ * oddProj τ = 0 := by
  ext x
  rw [mul_apply_eq_comp, evenProj_apply, apply_oddProj_of_sq_eq_one hτ, add_neg_cancel, smul_zero,
    LinearMap.zero_apply]

/-- If `τ ^ 2 = 1` and `2` is invertible in `R`, then `oddProj τ * evenProj τ = 0`. -/
theorem oddProj_mul_evenProj {τ : Module.End R M} (hτ : τ ^ 2 = 1) :
    oddProj τ * evenProj τ = 0 := by
  ext x
  rw [mul_apply_eq_comp, oddProj_apply, apply_evenProj_of_sq_eq_one hτ, sub_self, smul_zero,
    LinearMap.zero_apply]

/-- If `τ ^ 2 = 1` and `2` is invertible in `R`, the image of `evenProj τ` equals the
`+1`-eigenspace `ker (τ - 1)`. -/
theorem range_evenProj {τ : Module.End R M} (hτ : τ ^ 2 = 1) :
    LinearMap.range (evenProj τ) = LinearMap.ker (τ - 1) := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self,
    sub_eq_zero]
  refine ⟨?_, fun hx ↦ ⟨x, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    exact apply_evenProj_of_sq_eq_one hτ y
  · rw [evenProj_apply, hx, invOf_two_smul_add_self]

/-- If `τ ^ 2 = 1` and `2` is invertible in `R`, the image of `oddProj τ` equals the
`-1`-eigenspace `ker (τ + 1)`. -/
theorem range_oddProj {τ : Module.End R M} (hτ : τ ^ 2 = 1) :
    LinearMap.range (oddProj τ) = LinearMap.ker (τ + 1) := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.add_apply, one_apply_eq_self,
    add_eq_zero_iff_eq_neg]
  refine ⟨?_, fun hx ↦ ⟨x, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    exact apply_oddProj_of_sq_eq_one hτ y
  · rw [oddProj_apply, hx, sub_neg_eq_add, invOf_two_smul_add_self]

/-- When `2` is invertible in `R` and `τ ^ 2 = 1`, `evenProj τ x` belongs to `ker (τ - 1)`. -/
theorem evenProj_mem_ker_sub_one {τ : Module.End R M} (hτ : τ ^ 2 = 1) (x : M) :
    evenProj τ x ∈ LinearMap.ker (τ - 1) := by
  rw [← range_evenProj hτ]
  exact LinearMap.mem_range_self (evenProj τ) x

/-- When `2` is invertible in `R` and `τ ^ 2 = 1`, `oddProj τ x` belongs to `ker (τ + 1)`. -/
theorem oddProj_mem_ker_add_one {τ : Module.End R M} (hτ : τ ^ 2 = 1) (x : M) :
    oddProj τ x ∈ LinearMap.ker (τ + 1) := by
  rw [← range_oddProj hτ]
  exact LinearMap.mem_range_self (oddProj τ) x

/-- Pointwise decomposition `evenProj τ x + oddProj τ x = x`. -/
theorem evenProj_add_oddProj_apply (τ : Module.End R M) (x : M) :
    evenProj τ x + oddProj τ x = x := by
  have h := LinearMap.congr_fun (evenProj_add_oddProj τ) x
  simpa only [LinearMap.add_apply, one_apply_eq_self] using h

/-- When `2` is invertible in `R` and `τ ^ 2 = 1`, the `+1`-eigenspace `ker (τ - 1)` and the
`-1`-eigenspace `ker (τ + 1)` are complementary submodules of `M`. -/
theorem isCompl_ker_sub_one_ker_add_one {τ : Module.End R M} (hτ : τ ^ 2 = 1) :
    IsCompl (LinearMap.ker (τ - 1)) (LinearMap.ker (τ + 1)) := by
  refine ⟨disjoint_iff_inf_le.mpr ?_, codisjoint_iff.mpr ?_⟩
  · intro x hx
    have hx1 : τ x = x := by
      simpa [LinearMap.mem_ker, sub_eq_zero] using hx.1
    have hx2 : τ x = -x := by
      simpa [LinearMap.mem_ker, add_eq_zero_iff_eq_neg] using hx.2
    exact (Submodule.mem_bot R).mpr
      (TauCeti.eq_zero_of_eq_neg_of_invertible_two (R := R) (hx1.symm.trans hx2))
  · rw [eq_top_iff]
    intro x _
    rw [← evenProj_add_oddProj_apply τ x]
    exact Submodule.add_mem_sup (evenProj_mem_ker_sub_one hτ x) (oddProj_mem_ker_add_one hτ x)

/-- Explicit `R`-linear eigenspace decomposition `M ≃ₗ[R] ker (τ - 1) × ker (τ + 1)` of a module
under an involution `τ` (`τ ^ 2 = 1`) when `2` is invertible in `R`, sending `x` to
`(evenProj τ x, oddProj τ x)` with inverse `(u, v) ↦ u + v`. -/
def involutionEigenspaceEquiv {τ : Module.End R M} (hτ : τ ^ 2 = 1) :
    M ≃ₗ[R] LinearMap.ker (τ - 1) × LinearMap.ker (τ + 1) where
  toFun x := (⟨evenProj τ x, evenProj_mem_ker_sub_one hτ x⟩,
    ⟨oddProj τ x, oddProj_mem_ker_add_one hτ x⟩)
  map_add' x y := by
    ext <;> simp only [Prod.mk_add_mk, Submodule.coe_add, map_add]
  map_smul' r x := by
    ext <;> simp only [Prod.smul_mk, Submodule.coe_smul_of_tower, map_smul, RingHom.id_apply]
  invFun p := (p.1 : M) + (p.2 : M)
  left_inv x := evenProj_add_oddProj_apply τ x
  right_inv := by
    rintro ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    have hu' : τ u = u := by
      simpa [LinearMap.mem_ker, sub_eq_zero] using hu
    have hv' : τ v = -v := by
      simpa [LinearMap.mem_ker, add_eq_zero_iff_eq_neg] using hv
    ext
    · change evenProj τ (u + v) = u
      rw [evenProj_apply, map_add, hu', hv']
      have hsum : u + v + (u + -v) = u + u := by abel
      rw [hsum, invOf_two_smul_add_self]
    · change oddProj τ (u + v) = v
      rw [oddProj_apply, map_add, hu', hv']
      have hdiff : u + v - (u + -v) = v + v := by abel
      rw [hdiff, invOf_two_smul_add_self]

/-- Underlying `+1`-eigenspace component of `Module.End.involutionEigenspaceEquiv`. -/
@[simp, grind =]
theorem coe_fst_involutionEigenspaceEquiv {τ : Module.End R M} (hτ : τ ^ 2 = 1) (x : M) :
    ((involutionEigenspaceEquiv hτ x).1 : M) = evenProj τ x :=
  rfl

/-- Underlying `-1`-eigenspace component of `Module.End.involutionEigenspaceEquiv`. -/
@[simp, grind =]
theorem coe_snd_involutionEigenspaceEquiv {τ : Module.End R M} (hτ : τ ^ 2 = 1) (x : M) :
    ((involutionEigenspaceEquiv hτ x).2 : M) = oddProj τ x :=
  rfl

/-- Inverse evaluation of `Module.End.involutionEigenspaceEquiv`, summing the two eigenspace
components in `M`. -/
@[simp, grind =]
theorem involutionEigenspaceEquiv_symm_apply {τ : Module.End R M} (hτ : τ ^ 2 = 1)
    (p : LinearMap.ker (τ - 1) × LinearMap.ker (τ + 1)) :
    (involutionEigenspaceEquiv hτ).symm p = (p.1 : M) + (p.2 : M) :=
  rfl

end InvertibleTwo

section SwapProd

/-- For any linear endomorphism `τ`, the fixed submodule `ker (τ - 1)` equals `⊤` if and only if
`τ = 1`. -/
theorem ker_sub_one_eq_top_iff {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {τ : Module.End R M} :
    LinearMap.ker (τ - 1) = ⊤ ↔ τ = 1 := by
  rw [LinearMap.ker_eq_top, sub_eq_zero]

/-- The coordinate-swap `R`-linear endomorphism `(x, y) ↦ (y, x)` on `R × R`. -/
def swapProd (R : Type*) [Semiring R] : Module.End R (R × R) :=
  (LinearEquiv.prodComm R R R).toLinearMap

/-- Definitional expansion of `Module.End.swapProd`. -/
theorem swapProd_def (R : Type*) [Semiring R] :
    swapProd R = (LinearEquiv.prodComm R R R).toLinearMap :=
  rfl

/-- Pointwise evaluation of `Module.End.swapProd R` at `p : R × R`. -/
@[simp, grind =]
theorem swapProd_apply {R : Type*} [Semiring R] (p : R × R) :
    swapProd R p = (p.2, p.1) :=
  rfl

/-- The coordinate-swap endomorphism `swapProd R` is an involution: `swapProd R ^ 2 = 1`. -/
@[simp]
theorem swapProd_sq (R : Type*) [Semiring R] :
    swapProd R ^ 2 = 1 := by
  ext <;> simp [sq]

/-- For a ring `R`, a pair `p : R × R` lies in `ker (swapProd R - 1)` if and only if its
coordinates are equal (`p.1 = p.2`). -/
@[grind =]
theorem mem_ker_swapProd_sub_one_iff {R : Type*} [Ring R] {p : R × R} :
    p ∈ LinearMap.ker (swapProd R - 1) ↔ p.1 = p.2 := by
  rcases p with ⟨p1, p2⟩
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, swapProd_apply, one_apply_eq_self,
    Prod.mk_sub_mk, Prod.mk_eq_zero, sub_eq_zero]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.symm, h⟩⟩

/-- Over any nontrivial semiring `R`, the coordinate-swap involution `swapProd R` is distinct from
the identity endomorphism `1`. -/
theorem swapProd_ne_one {R : Type*} [Semiring R] [Nontrivial R] :
    swapProd R ≠ 1 := by
  intro h
  have h10 := LinearMap.congr_fun h (1, 0)
  simp only [swapProd_apply, one_apply_eq_self, Prod.mk.injEq] at h10
  exact one_ne_zero h10.2

/-- Over `ZMod 3` (where `2` is invertible), the coordinate-swap involution `swapProd (ZMod 3)`
admits an invariant submodule complementary to its fixed submodule `ker (swapProd (ZMod 3) - 1)`,
namely `ker (swapProd (ZMod 3) + 1)`. -/
theorem exists_invariant_isCompl_swapProd_zmod_three :
    ∃ W : Submodule (ZMod 3) (ZMod 3 × ZMod 3),
      (∀ w ∈ W, swapProd (ZMod 3) w ∈ W) ∧
      IsCompl (LinearMap.ker (swapProd (ZMod 3) - 1)) W := by
  let hinv : Invertible (2 : ZMod 3) := ⟨2, by decide, by decide⟩
  refine ⟨LinearMap.ker (swapProd (ZMod 3) + 1), ?_,
    @isCompl_ker_sub_one_ker_add_one (ZMod 3) (ZMod 3 × ZMod 3) _ hinv _ _ _
      (swapProd_sq (ZMod 3))⟩
  intro w hw
  rw [LinearMap.mem_ker, LinearMap.add_apply, one_apply_eq_self, add_eq_zero_iff_eq_neg] at hw ⊢
  rw [apply_sq_eq_self (swapProd_sq (ZMod 3)) w, hw, neg_neg]

end SwapProd

end Module.End

namespace CharTwo

section Involution

private lemma sub_eq_add_of_charTwo (R : Type*) {M : Type*} [Ring R] [CharP R 2]
    [AddCommGroup M] [Module R M] (x y : M) : x - y = x + y := by
  rw [sub_eq_add_neg, TauCeti.neg_eq_self_of_charTwo R]

/-- Over a ring of characteristic `2`, `τ - 1 = τ + 1` in `Module.End R M`. -/
theorem endo_sub_one_eq_add_one {R M : Type*} [Ring R] [CharP R 2] [AddCommGroup M] [Module R M]
    (τ : Module.End R M) :
    τ - 1 = τ + 1 := by
  ext x
  simp [sub_eq_add_of_charTwo R]

/-- Over a ring of characteristic `2`, the `+1`-eigenspace `ker (τ - 1)` and `-1`-eigenspace
`ker (τ + 1)` of any linear endomorphism `τ` coincide. -/
theorem ker_sub_one_eq_ker_add_one {R M : Type*} [Ring R] [CharP R 2] [AddCommGroup M]
    [Module R M] (τ : Module.End R M) :
    LinearMap.ker (τ - 1) = LinearMap.ker (τ + 1) := by
  rw [endo_sub_one_eq_add_one]

/-- Over a ring of characteristic `2`, if `τ ^ 2 = 1`, then `(τ + 1) ^ 2 = 0`. -/
theorem add_one_sq_eq_zero {R M : Type*} [Ring R] [CharP R 2] [AddCommGroup M] [Module R M]
    {τ : Module.End R M} (hτ : τ ^ 2 = 1) :
    (τ + 1) ^ 2 = 0 := by
  ext x
  have hx : τ (τ x) = x := by simpa [sq, mul_apply_eq_comp] using LinearMap.congr_fun hτ x
  simp only [sq, mul_apply_eq_comp, LinearMap.add_apply, one_apply_eq_self, map_add, hx,
    LinearMap.zero_apply]
  calc
    x + τ x + (τ x + x) = (x + x) + (τ x + τ x) := by abel
    _ = 0 := by
      rw [TauCeti.add_self_eq_zero_of_charTwo R x,
        TauCeti.add_self_eq_zero_of_charTwo R (τ x), add_zero]

/-- Over a ring of characteristic `2`, if `τ ^ 2 = 1`, then `range (τ + 1) ≤ ker (τ - 1)`. -/
theorem range_add_one_le_ker_sub_one {R M : Type*} [Ring R] [CharP R 2] [AddCommGroup M]
    [Module R M] {τ : Module.End R M} (hτ : τ ^ 2 = 1) :
    LinearMap.range (τ + 1) ≤ LinearMap.ker (τ - 1) := by
  rw [ker_sub_one_eq_ker_add_one]
  rintro _ ⟨x, rfl⟩
  rw [LinearMap.mem_ker]
  simpa [sq, mul_apply_eq_comp] using LinearMap.congr_fun (add_one_sq_eq_zero hτ) x

/-- Over any ring `R` of characteristic `2`, there exists no `swapProd R`-invariant `R`-submodule
`W ≤ R × R` complementary to `ker (swapProd R - 1)`. -/
theorem not_exists_invariant_isCompl_swapProd {R : Type*} [Ring R] [CharP R 2] :
    ¬ ∃ W : Submodule R (R × R),
      (∀ w ∈ W, Module.End.swapProd R w ∈ W) ∧
      IsCompl (LinearMap.ker (Module.End.swapProd R - 1)) W := by
  have : Nontrivial R := CharP.nontrivial_of_char_ne_one (by decide : 2 ≠ 1)
  rintro ⟨W, hinv, hcompl⟩
  have htop : LinearMap.ker (Module.End.swapProd R - 1) ⊔ W = ⊤ := hcompl.codisjoint.eq_top
  have hmem : ((1 : R), (0 : R)) ∈ LinearMap.ker (Module.End.swapProd R - 1) ⊔ W := by
    rw [htop]
    trivial
  rcases Submodule.mem_sup.mp hmem with ⟨k, hk, w, hw, hkw⟩
  have hk_eq : Module.End.swapProd R k = k := by
    rcases k with ⟨k1, k2⟩
    have hk12 : k1 = k2 := Module.End.mem_ker_swapProd_sub_one_iff.mp hk
    ext <;> simp [hk12]
  have hswap : Module.End.swapProd R (k + w) = (0, 1) := by
    rw [hkw]
    rfl
  rw [map_add, hk_eq] at hswap
  have hsum : (k + w) + (k + Module.End.swapProd R w) = ((1 : R), (1 : R)) := by
    rw [hkw, hswap]
    ext <;> simp
  have hkk : k + k = 0 := TauCeti.add_self_eq_zero_of_charTwo R k
  have hw_sum : w + Module.End.swapProd R w = ((1 : R), (1 : R)) := by
    calc
      w + Module.End.swapProd R w = (k + k) + (w + Module.End.swapProd R w) := by rw [hkk, zero_add]
      _ = (k + w) + (k + Module.End.swapProd R w) := by abel
      _ = ((1 : R), (1 : R)) := hsum
  have h11_W : ((1 : R), (1 : R)) ∈ W := by
    rw [← hw_sum]
    exact W.add_mem hw (hinv w hw)
  have h11_K : ((1 : R), (1 : R)) ∈ LinearMap.ker (Module.End.swapProd R - 1) :=
    Module.End.mem_ker_swapProd_sub_one_iff.mpr rfl
  have h11_bot : ((1 : R), (1 : R)) ∈ (⊥ : Submodule R (R × R)) :=
    hcompl.disjoint.le_bot ⟨h11_K, h11_W⟩
  rw [Submodule.mem_bot, Prod.mk_eq_zero] at h11_bot
  exact one_ne_zero h11_bot.1

end Involution

section Quadratics

/-- Purely inseparable quadratic root uniqueness in characteristic `2`: in a commutative semiring
of characteristic `2` without nonzero zero divisors, `a ^ 2 = s` and `b ^ 2 = s` imply `a = b`. -/
theorem eq_of_sq_eq_of_sq_eq {S : Type*} [CommSemiring S] [NoZeroDivisors S] [CharP S 2]
    {s a b : S} (ha : a ^ 2 = s) (hb : b ^ 2 = s) :
    a = b :=
  sq_injective (ha.trans hb.symm)

/-- In a nonassociative semiring of characteristic `2`, if `t ≠ 0`, then `a ≠ a + t`. -/
theorem ne_add_of_ne_zero {S : Type*} [NonAssocSemiring S] [CharP S 2] {t : S} (ht : t ≠ 0)
    (a : S) :
    a ≠ a + t := by
  intro h
  apply ht
  simpa using congrArg (a + ·) h.symm

/-- If `a` is a root of `x ^ 2 + t * x = s` in a commutative semiring of characteristic `2`, then
`a + t` is also a root. -/
theorem add_sq_add_mul_eq {S : Type*} [CommSemiring S] [CharP S 2] {t s a : S}
    (ha : a ^ 2 + t * a = s) :
    (a + t) ^ 2 + t * (a + t) = s := by
  rw [add_sq, mul_add, ← sq]
  calc
    a ^ 2 + t ^ 2 + (t * a + t ^ 2) = (a ^ 2 + t * a) + (t ^ 2 + t ^ 2) := by ring
    _ = s := by rw [ha, add_self_eq_zero, add_zero]

/-- In a commutative ring of characteristic `2` without nonzero zero divisors, if
`a ^ 2 + t * a = s`, then the solution set `{x | x ^ 2 + t * x = s}` is `{a, a + t}`. -/
theorem setOf_sq_add_mul_eq {S : Type*} [CommRing S] [NoZeroDivisors S] [CharP S 2] {t s a : S}
    (ha : a ^ 2 + t * a = s) :
    {x : S | x ^ 2 + t * x = s} = {a, a + t} := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact TauCeti.sq_add_mul_eq_iff_of_charTwo ha

end Quadratics

end CharTwo

namespace CommSemiring

/-- If `a` satisfies `a ^ 2 + t * a = s` in a commutative semiring, then `a * (a + t) = s`. -/
theorem mul_add_eq_of_sq_add_mul_eq {S : Type*} [CommSemiring S] {t s a : S}
    (ha : a ^ 2 + t * a = s) :
    a * (a + t) = s := by
  calc
    a * (a + t) = a ^ 2 + t * a := by ring
    _ = s := ha

end CommSemiring

namespace Field

/-- Over a field `K`, for any nonzero `t : K` and any `s : K`, the quadratic equation
`x ^ 2 + t * x = s` is solvable in `K` if and only if the normalized Artin–Schreier equation
`y ^ 2 + y = s / t ^ 2` is solvable in `K`. -/
theorem exists_sq_add_mul_eq_iff {K : Type*} [Field K] {t : K} (ht : t ≠ 0) (s : K) :
    (∃ x : K, x ^ 2 + t * x = s) ↔ ∃ y : K, y ^ 2 + y = s / t ^ 2 := by
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx⟩
    refine ⟨x / t, (eq_div_iff ht2).mpr ?_⟩
    calc
      ((x / t) ^ 2 + x / t) * t ^ 2 = (x / t * t) ^ 2 + t * (x / t * t) := by ring
      _ = x ^ 2 + t * x := by rw [div_mul_cancel₀ x ht]
      _ = s := hx
  · rintro ⟨y, hy⟩
    refine ⟨t * y, ?_⟩
    have hy' : (y ^ 2 + y) * t ^ 2 = s := (eq_div_iff ht2).mp hy
    calc
      (t * y) ^ 2 + t * (t * y) = (y ^ 2 + y) * t ^ 2 := by ring
      _ = s := hy'

end Field

end
