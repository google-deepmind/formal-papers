module

public import Mathlib.RingTheory.RootsOfUnity.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.Aut
public import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass

import Mathlib.Algebra.Field.ZMod
import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms

/-!
# Pure Scaling Transformations and Short Weierstrass Automorphisms at $j = 1728$ and $j = 0$

This module formalizes the pure scaling monoid homomorphism
$S : R^\times \to \mathrm{Var}(R)$ sending $u \mapsto (u, 0, 0, 0)$ over commutative rings and
classifies the pointed automorphism groups of short Weierstrass curves at the special modular
invariants $j = 1728$ ($W_{A,0} : y^2 = x^3 + A x$) and $j = 0$ ($W_{0,B} : y^2 = x^3 + B$) over
integral domains in which $2 \ne 0$ and $3 \ne 0$.

## Main declarations

- `WeierstrassCurve.VariableChange.scaleHom`: the injective group homomorphism
  $S : R^\times \to \mathrm{Var}(R)$ sending $u \mapsto (u, 0, 0, 0)$, with `@[simp]` coordinate
  projections and action on `WeierstrassCurve.shortCurve`.
- `WeierstrassCurve.unitOfSqEqNegOne`, `WeierstrassCurve.cubeRootUnityUnit`,
  `WeierstrassCurve.quad_roots_of_sq_add_self_add_one`: reusable unit constructors for roots of
  $i^2 = -1$ and $\zeta^2 + \zeta + 1 = 0$ and the quadratic root dichotomy over integral domains.
- `WeierstrassCurve.mem_autGroup_shortCurve_zero_right_iff`,
  `WeierstrassCurve.autGroupShortCurveZeroRightMulEquiv`,
  `WeierstrassCurve.autGroupShortCurveZeroRightZModFourEquiv`,
  `WeierstrassCurve.autGroupShortCurveZeroRightZModTwoEquiv`: characterization and cyclic group
  isomorphisms $\mathrm{Aut}_R(W_{A,0}) \simeq \mu_4(R)$ of order $4$ or $2$ at $j = 1728$.
- `WeierstrassCurve.mem_autGroup_shortCurve_zero_left_iff`,
  `WeierstrassCurve.autGroupShortCurveZeroLeftMulEquiv`,
  `WeierstrassCurve.autGroupShortCurveZeroLeftZModSixEquiv`,
  `WeierstrassCurve.autGroupShortCurveZeroLeftZModTwoEquiv`: characterization and cyclic group
  isomorphisms $\mathrm{Aut}_R(W_{0,B}) \simeq \mu_6(R)$ of order $6$ or $2$ at $j = 0$.
-/

public section

/-! ### Pure scaling changes of variables -/

namespace WeierstrassCurve.VariableChange

section Scale

variable {R : Type*} [CommRing R]

/-- The pure scaling monoid homomorphism $S : R^\times \to \mathrm{Var}(R)$ sending a unit $u$ to
the admissible change of variables $(u, 0, 0, 0)$. -/
def scaleHom : Rˣ →* VariableChange R where
  toFun u := ⟨u, 0, 0, 0⟩
  map_one' := (rfl)
  map_mul' u v := by simp [mul_def]

/-- Definitional unfolding of `scaleHom`. -/
theorem scaleHom_def (u : Rˣ) : scaleHom u = ⟨u, 0, 0, 0⟩ := (rfl)

/-- The scaling coordinate $u$ of `scaleHom u` is $u$. -/
@[simp] theorem scaleHom_u (u : Rˣ) : (scaleHom u).u = u := (rfl)

/-- The translation coordinate $r$ of `scaleHom u` is $0$. -/
@[simp] theorem scaleHom_r (u : Rˣ) : (scaleHom u).r = 0 := (rfl)

/-- The shear coordinate $s$ of `scaleHom u` is $0$. -/
@[simp] theorem scaleHom_s (u : Rˣ) : (scaleHom u).s = 0 := (rfl)

/-- The translation coordinate $t$ of `scaleHom u` is $0$. -/
@[simp] theorem scaleHom_t (u : Rˣ) : (scaleHom u).t = 0 := (rfl)

/-- The pure scaling homomorphism $S : R^\times \to \mathrm{Var}(R)$ is injective. -/
theorem scaleHom_injective : Function.Injective (scaleHom : Rˣ →* VariableChange R) :=
  fun _ _ h ↦ congrArg VariableChange.u h

/-- A pure scaling $S(u) = (u, 0, 0, 0)$ carries $y^2 = x^3 + A x + B$ to
$y^2 = x^3 + u^{-4} A x + u^{-6} B$. -/
@[simp]
theorem scaleHom_smul_shortCurve (u : Rˣ) (A B : R) :
    scaleHom u • shortCurve A B = shortCurve (u⁻¹ ^ 4 * A) (u⁻¹ ^ 6 * B) :=
  smul_shortCurve A B u

end Scale

end WeierstrassCurve.VariableChange

/-! ### Automorphism groups of short Weierstrass curves at $j = 1728$ and $j = 0$ -/

namespace WeierstrassCurve

section RootsOfUnityUnits

variable {R : Type*} [CommRing R]

/-- An element $i$ of a commutative ring $R$ with $i^2 = -1$ is a unit with inverse $-i$. -/
def unitOfSqEqNegOne {i : R} (hi : i ^ 2 = -1) : Rˣ :=
  ⟨i, -i, by linear_combination -hi, by linear_combination -hi⟩

/-- The underlying ring element of `unitOfSqEqNegOne hi` is $i$. -/
@[simp] theorem coe_unitOfSqEqNegOne {i : R} (hi : i ^ 2 = -1) :
    (unitOfSqEqNegOne hi : R) = i := (rfl)

/-- The inverse of `unitOfSqEqNegOne hi` has underlying ring element $-i$. -/
@[simp] theorem coe_unitOfSqEqNegOne_inv {i : R} (hi : i ^ 2 = -1) :
    (↑(unitOfSqEqNegOne hi)⁻¹ : R) = -i := (rfl)

/-- A root $\zeta$ of $\zeta^2 + \zeta + 1 = 0$ in a commutative ring $R$ is a unit with
inverse $\zeta^2$. -/
def cubeRootUnityUnit {ζ : R} (hζ : ζ ^ 2 + ζ + 1 = 0) : Rˣ :=
  ⟨ζ, ζ ^ 2, by linear_combination (ζ - 1) * hζ, by linear_combination (ζ - 1) * hζ⟩

/-- The underlying ring element of `cubeRootUnityUnit hζ` is $\zeta$. -/
@[simp] theorem coe_cubeRootUnityUnit {ζ : R} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (cubeRootUnityUnit hζ : R) = ζ := (rfl)

/-- The inverse of `cubeRootUnityUnit hζ` has underlying ring element $\zeta^2$. -/
@[simp] theorem coe_cubeRootUnityUnit_inv {ζ : R} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (↑(cubeRootUnityUnit hζ)⁻¹ : R) = ζ ^ 2 := (rfl)

end RootsOfUnityUnits

section RootsOfUnityHelpers

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over an integral domain $R$, if $\zeta^2 + \zeta + 1 = 0$ then every root $x \in R$ of
$x^2 + x + 1 = 0$ satisfies $x = \zeta$ or $x = \zeta^2$. -/
theorem quad_roots_of_sq_add_self_add_one {ζ x : R} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hx : x ^ 2 + x + 1 = 0) : x = ζ ∨ x = ζ ^ 2 := by
  have hfac : (x - ζ) * (x + ζ + 1) = 0 := by linear_combination hx - hζ
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact Or.inl (sub_eq_zero.mp h1)
  · exact Or.inr (by linear_combination h2 - hζ)

private lemma zpowers_rootsOfUnity_four_of_sq_eq_neg_one {i : R} (hi : i ^ 2 = -1) :
    let g : rootsOfUnity 4 R := ⟨unitOfSqEqNegOne hi, (mem_rootsOfUnity' 4 _).mpr
      (by change i ^ 4 = 1; linear_combination (i ^ 2 - 1) * hi)⟩
    ∀ x : rootsOfUnity 4 R, x ∈ Subgroup.zpowers g := by
  intro g x
  have hu4 : (x.val : R) ^ 4 = 1 := (mem_rootsOfUnity' 4 x.val).mp x.property
  have hfac : ((x.val : R) - 1) * (((x.val : R) + 1) * (((x.val : R) - i) * ((x.val : R) + i))) =
    0 := by
    linear_combination hu4 - ((x.val : R) ^ 2 - 1) * hi
  rcases mul_eq_zero.mp hfac with h1 | r1
  · exact ⟨0, Subtype.ext (Units.ext (by simpa using (sub_eq_zero.mp h1).symm))⟩
  rcases mul_eq_zero.mp r1 with h2' | r2
  · refine ⟨2, Subtype.ext (Units.ext ?_)⟩
    exact (show (g ^ (2 : ℤ) : rootsOfUnity 4 R).val.val = i ^ 2 from rfl).trans
      (hi.trans (eq_neg_of_add_eq_zero_left h2').symm)
  rcases mul_eq_zero.mp r2 with h3 | h4
  · exact ⟨1, Subtype.ext
      (Units.ext (by simpa [g] using (sub_eq_zero.mp h3).symm))⟩
  · refine ⟨3, Subtype.ext (Units.ext ?_)⟩
    have hi3 : i ^ 3 = -i := by linear_combination i * hi
    exact (show (g ^ (3 : ℤ) : rootsOfUnity 4 R).val.val = i ^ 3 from rfl).trans
      (hi3.trans (eq_neg_of_add_eq_zero_left h4).symm)

/-- Over an integral domain with $2 \ne 0$ and $i^2 = -1$, $\mu_4(R)$ is cyclic of order $4$,
isomorphic to `Multiplicative (ZMod 4)`. -/
noncomputable def rootsOfUnityFourZModFourEquiv {i : R} (h2 : (2 : R) ≠ 0)
    (hi : i ^ 2 = -1) : rootsOfUnity 4 R ≃* Multiplicative (ZMod 4) := by
  let g : rootsOfUnity 4 R := ⟨unitOfSqEqNegOne hi, (mem_rootsOfUnity' 4 _).mpr
    (by change i ^ 4 = 1; linear_combination (i ^ 2 - 1) * hi)⟩
  have hgen := zpowers_rootsOfUnity_four_of_sq_eq_neg_one hi
  have hord : orderOf g = 4 := by
    refine (orderOf_eq_iff (by decide : 0 < 4)).mpr ⟨Subtype.ext (Units.ext
      (by change i ^ 4 = 1; linear_combination (i ^ 2 - 1) * hi)), fun m hm4 hm1 hm_eq ↦ ?_⟩
    have hval : i ^ m = 1 := by
      simpa [g, Subgroup.coe_pow, Units.val_pow_eq_pow_val] using
        congrArg (fun z : rootsOfUnity 4 R ↦ (z.val : R)) hm_eq
    interval_cases m
    · rw [pow_one] at hval; exact h2 (by rw [hval] at hi; linear_combination hi)
    · exact h2 (by linear_combination hi - hval)
    · have hi_m1 : i = -1 := by linear_combination i * hi - hval
      exact h2 (by rw [hi_m1] at hi; linear_combination hi)
  have hcard : Nat.card (rootsOfUnity 4 R) = 4 := by
    rw [← orderOf_eq_card_of_forall_mem_zpowers hgen, hord]
  exact (zmodMulEquivOfGenerator hgen hcard).symm

private noncomputable def rootsOfUnityFourZModTwoEquiv (h2 : (2 : R) ≠ 0)
    (hni : ¬ IsSquare (-1 : R)) : rootsOfUnity 4 R ≃* Multiplicative (ZMod 2) := by
  let g : rootsOfUnity 4 R := ⟨-1, (mem_rootsOfUnity' 4 (-1 : Rˣ)).mpr (by norm_num)⟩
  have hgen : ∀ x : rootsOfUnity 4 R, x ∈ Subgroup.zpowers g := fun x ↦ by
    have hu4 : (x.val : R) ^ 4 = 1 := (mem_rootsOfUnity' 4 x.val).mp x.property
    have hfac : ((x.val : R) ^ 2 - 1) * ((x.val : R) ^ 2 + 1) = 0 := by linear_combination hu4
    have hu2 : (x.val : R) ^ 2 = 1 := sub_eq_zero.mp <| (mul_eq_zero.mp hfac).resolve_right
      fun h ↦ hni ⟨x.val, (eq_neg_of_add_eq_zero_left h).symm.trans (sq _)⟩
    rcases sq_eq_one_iff.mp hu2 with hx1 | hxm1
    · exact ⟨0, Subtype.ext (Units.ext (by simpa using hx1.symm))⟩
    · exact ⟨1, Subtype.ext (Units.ext (by simpa [g] using hxm1.symm))⟩
  have hg1 : g ≠ 1 := fun h ↦ h2 (by
    have hv := congrArg (fun z : rootsOfUnity 4 R ↦ (z.val : R)) h
    simp only [g, Units.val_neg, Units.val_one, OneMemClass.coe_one] at hv
    linear_combination -hv)
  have hg2 : g ^ 2 = 1 := Subtype.ext (Units.ext (by simp [g, sq]))
  have hcard : Nat.card (rootsOfUnity 4 R) = 2 := by
    rw [← orderOf_eq_card_of_forall_mem_zpowers hgen, orderOf_eq_prime hg2 hg1]
  exact (zmodMulEquivOfGenerator hgen hcard).symm

private lemma zpowers_rootsOfUnity_six_of_sq_add_self_add_one {ζ : R} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    let g : rootsOfUnity 6 R := ⟨-cubeRootUnityUnit hζ, (mem_rootsOfUnity' 6 _).mpr (by
      have hζ3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
      simp only [Units.val_neg, coe_cubeRootUnityUnit]
      calc (-ζ) ^ 6 = (ζ ^ 3) ^ 2 := by ring
        _ = 1 := by rw [hζ3, one_pow])⟩
    ∀ x : rootsOfUnity 6 R, x ∈ Subgroup.zpowers g := by
  intro g x
  have hu6 : (x.val : R) ^ 6 = 1 := (mem_rootsOfUnity' 6 x.val).mp x.property
  have hfac : ((x.val : R) ^ 2 - 1) *
      (((x.val : R) ^ 2 + (x.val : R) + 1) * ((x.val : R) ^ 2 - (x.val : R) + 1)) = 0 := by
    linear_combination hu6
  rcases mul_eq_zero.mp hfac with hpm | hrest
  · rcases sq_eq_one_iff.mp (sub_eq_zero.mp hpm) with hx1 | hxm1
    · exact ⟨0, Subtype.ext (Units.ext (by simpa using hx1.symm))⟩
    · refine ⟨3, Subtype.ext (Units.ext ?_)⟩
      simp only [g, zpow_ofNat, Subgroup.coe_pow, Units.val_pow_eq_pow_val, Units.val_neg,
        coe_cubeRootUnityUnit]
      exact (by linear_combination (-ζ + 1) * hζ : (-ζ) ^ 3 = -1).trans hxm1.symm
  rcases mul_eq_zero.mp hrest with hplus | hminus
  · rcases quad_roots_of_sq_add_self_add_one hζ hplus with hxζ | hxζ2
    · refine ⟨4, Subtype.ext (Units.ext ?_)⟩
      simp only [g, zpow_ofNat, Subgroup.coe_pow, Units.val_pow_eq_pow_val, Units.val_neg,
        coe_cubeRootUnityUnit]
      exact (by linear_combination ζ * (ζ - 1) * hζ : (-ζ) ^ 4 = ζ).trans hxζ.symm
    · refine ⟨2, Subtype.ext (Units.ext ?_)⟩
      simp only [g, zpow_ofNat, Subgroup.coe_pow, Units.val_pow_eq_pow_val, Units.val_neg,
        coe_cubeRootUnityUnit]
      exact (by ring : (-ζ) ^ 2 = ζ ^ 2).trans hxζ2.symm
  · have hplus' : (-(x.val : R)) ^ 2 + (-(x.val : R)) + 1 = 0 := by linear_combination hminus
    rcases quad_roots_of_sq_add_self_add_one hζ hplus' with hxζ | hxζ2
    · exact ⟨1, Subtype.ext
        (Units.ext (by simpa [g] using (neg_eq_iff_eq_neg.mp hxζ).symm))⟩
    · refine ⟨5, Subtype.ext (Units.ext ?_)⟩
      simp only [g, zpow_ofNat, Subgroup.coe_pow, Units.val_pow_eq_pow_val, Units.val_neg,
        coe_cubeRootUnityUnit]
      have hm5 : (-ζ) ^ 5 = -ζ ^ 2 := by linear_combination -ζ ^ 2 * (ζ - 1) * hζ
      linear_combination hm5 + hxζ2

private noncomputable def rootsOfUnitySixZModSixEquiv {ζ : R} (h2 : (2 : R) ≠ 0)
    (h3 : (3 : R) ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    rootsOfUnity 6 R ≃* Multiplicative (ZMod 6) := by
  have hζ3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  let g : rootsOfUnity 6 R := ⟨-cubeRootUnityUnit hζ, (mem_rootsOfUnity' 6 _).mpr (by
    simp only [Units.val_neg, coe_cubeRootUnityUnit]
    calc (-ζ) ^ 6 = (ζ ^ 3) ^ 2 := by ring
      _ = 1 := by rw [hζ3, one_pow])⟩
  have hgen := zpowers_rootsOfUnity_six_of_sq_add_self_add_one hζ
  have hord : orderOf g = 6 := by
    refine (orderOf_eq_iff (by decide : 0 < 6)).mpr ⟨Subtype.ext (Units.ext (by
      simp only [g, Subgroup.coe_pow, Units.val_pow_eq_pow_val, Units.val_neg,
        coe_cubeRootUnityUnit, OneMemClass.coe_one, Units.val_one]
      calc (-ζ) ^ 6 = (ζ ^ 3) ^ 2 := by ring
        _ = 1 := by rw [hζ3, one_pow])), fun m hm6 hm1 hm_eq ↦ ?_⟩
    have hval : (-ζ) ^ m = 1 := by
      simpa [g, Subgroup.coe_pow, Units.val_pow_eq_pow_val] using
        congrArg (fun z : rootsOfUnity 6 R ↦ (z.val : R)) hm_eq
    interval_cases m
    · have hζm1 : ζ = -1 := by linear_combination -hval
      exact one_ne_zero (α := R) (by rw [hζm1] at hζ; linear_combination hζ)
    · have hζ1 : ζ = 1 := by linear_combination hζ3 - ζ * hval
      exact h3 (by rw [hζ1] at hζ; linear_combination hζ)
    · exact h2 (by linear_combination -hζ3 - hval)
    · have hζ1 : ζ = 1 := by linear_combination hval - ζ * hζ3
      exact h3 (by rw [hζ1] at hζ; linear_combination hζ)
    · have hζ2_m1 : ζ ^ 2 = -1 := by linear_combination -hval - ζ ^ 2 * hζ3
      have hζ0 : ζ = 0 := by linear_combination hζ - hζ2_m1
      exact one_ne_zero (α := R) (by rw [hζ0] at hζ; linear_combination hζ)
  have hcard : Nat.card (rootsOfUnity 6 R) = 6 := by
    rw [← orderOf_eq_card_of_forall_mem_zpowers hgen, hord]
  exact (zmodMulEquivOfGenerator hgen hcard).symm

private noncomputable def rootsOfUnitySixZModTwoEquiv (h2 : (2 : R) ≠ 0)
    (hno : ∀ x : R, x ^ 2 + x + 1 ≠ 0) : rootsOfUnity 6 R ≃* Multiplicative (ZMod 2) := by
  let g : rootsOfUnity 6 R := ⟨-1, (mem_rootsOfUnity' 6 (-1 : Rˣ)).mpr (by norm_num)⟩
  have hgen : ∀ x : rootsOfUnity 6 R, x ∈ Subgroup.zpowers g := fun x ↦ by
    have hu6 : (x.val : R) ^ 6 = 1 := (mem_rootsOfUnity' 6 x.val).mp x.property
    have hfac : ((x.val : R) ^ 2 - 1) *
        (((x.val : R) ^ 2 + (x.val : R) + 1) * ((x.val : R) ^ 2 - (x.val : R) + 1)) = 0 := by
      linear_combination hu6
    have hu2 : (x.val : R) ^ 2 = 1 := sub_eq_zero.mp <| (mul_eq_zero.mp hfac).resolve_right
      fun h ↦ (mul_eq_zero.mp h).elim (hno _)
        (fun hm ↦ hno (-(x.val : R)) (by linear_combination hm))
    rcases sq_eq_one_iff.mp hu2 with hx1 | hxm1
    · exact ⟨0, Subtype.ext (Units.ext (by simpa using hx1.symm))⟩
    · exact ⟨1, Subtype.ext (Units.ext (by simpa [g] using hxm1.symm))⟩
  have hg1 : g ≠ 1 := fun h ↦ h2 (by
    have hv := congrArg (fun z : rootsOfUnity 6 R ↦ (z.val : R)) h
    simp only [g, Units.val_neg, Units.val_one, OneMemClass.coe_one] at hv
    linear_combination -hv)
  have hg2 : g ^ 2 = 1 := Subtype.ext (Units.ext (by simp [g, sq]))
  have hcard : Nat.card (rootsOfUnity 6 R) = 2 := by
    rw [← orderOf_eq_card_of_forall_mem_zpowers hgen, orderOf_eq_prime hg2 hg1]
  exact (zmodMulEquivOfGenerator hgen hcard).symm

end RootsOfUnityHelpers

section SpecialShortAut

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over an integral domain with $2 \ne 0$ and $3 \ne 0$, an admissible change of variables
$C = (u, r, s, t)$ fixes $W_{A,0} : y^2 = x^3 + A x$ ($A \ne 0$) if and only if $r = s = t = 0$
and $u^4 = 1$. -/
theorem mem_autGroup_shortCurve_zero_right_iff (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0)
    {A : R} (hA : A ≠ 0) (C : VariableChange R) :
    C ∈ (shortCurve A 0).autGroup ↔ C.r = 0 ∧ C.s = 0 ∧ C.t = 0 ∧ (C.u : R) ^ 4 = 1 := by
  rw [MulAction.mem_stabilizer_iff]
  have h2reg : IsRegular (2 : R) := isRegular_iff_ne_zero.mpr h2
  have h3reg : IsRegular (3 : R) := isRegular_iff_ne_zero.mpr h3
  constructor
  · intro hC
    have : (C • shortCurve A 0).IsShortNF := by rw [hC]; infer_instance
    have ha4 := congrArg a₄ hC
    rw [variableChange_a₄_of_isShortNF (shortCurve A 0) C h2reg, shortCurve_a₄] at ha4
    have hu_inv : (↑C.u⁻¹ : R) ^ 4 = 1 := mul_right_cancel₀ hA (ha4.trans (one_mul A).symm)
    have hmul : (C.u : R) ^ 4 * (↑C.u⁻¹ : R) ^ 4 = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
    exact ⟨C.r_eq_zero_of_isShortNF (shortCurve A 0) h2reg h3reg,
      C.s_eq_zero_of_isCharNeTwoNF (shortCurve A 0) h2reg,
      C.t_eq_zero_of_isCharNeTwoNF (shortCurve A 0) h2reg,
      by linear_combination hmul - (C.u : R) ^ 4 * hu_inv⟩
  · rintro ⟨hr, hs, ht, hu4⟩
    have hmul : (C.u : R) ^ 4 * (↑C.u⁻¹ : R) ^ 4 = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
    have hu_inv : (↑C.u⁻¹ : R) ^ 4 = 1 := by linear_combination hmul - (↑C.u⁻¹ : R) ^ 4 * hu4
    rw [(VariableChange.ext rfl hr hs ht : C = VariableChange.scaleHom C.u),
      VariableChange.scaleHom_smul_shortCurve, hu_inv, one_mul, mul_zero]

/-- Projection $C \mapsto u$ identifies the pointed automorphism group of
$W_{A,0} : y^2 = x^3 + A x$ ($A \ne 0$) with the subgroup $\mu_4(R)$ of fourth roots of unity. -/
def autGroupShortCurveZeroRightMulEquiv (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0)
    {A : R} (hA : A ≠ 0) : (shortCurve A 0).autGroup ≃* rootsOfUnity 4 R where
  toFun C := ⟨C.val.u, (mem_rootsOfUnity' 4 C.val.u).mpr
    ((mem_autGroup_shortCurve_zero_right_iff h2 h3 hA C.val).mp C.property).2.2.2⟩
  invFun ζ := ⟨VariableChange.scaleHom ζ.val,
    (mem_autGroup_shortCurve_zero_right_iff h2 h3 hA _).mpr
      ⟨rfl, rfl, rfl, (mem_rootsOfUnity' 4 ζ.val).mp ζ.property⟩⟩
  left_inv C := by
    obtain ⟨hr, hs, ht, _⟩ := (mem_autGroup_shortCurve_zero_right_iff h2 h3 hA C.val).mp C.property
    exact Subtype.ext (VariableChange.ext rfl hr.symm hs.symm ht.symm)
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- The forward map of `autGroupShortCurveZeroRightMulEquiv` projects $C \mapsto C.u$. -/
@[simp]
theorem autGroupShortCurveZeroRightMulEquiv_apply (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0)
    {A : R} (hA : A ≠ 0) (C : (shortCurve A 0).autGroup) :
    (autGroupShortCurveZeroRightMulEquiv h2 h3 hA C : Rˣ) = C.val.u := (rfl)

/-- The inverse map of `autGroupShortCurveZeroRightMulEquiv` sends $\zeta \in \mu_4(R)$ to the
pure scaling $S(\zeta)$. -/
@[simp]
theorem autGroupShortCurveZeroRightMulEquiv_symm_apply (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0)
    {A : R} (hA : A ≠ 0) (ζ : rootsOfUnity 4 R) :
    ((autGroupShortCurveZeroRightMulEquiv h2 h3 hA).symm ζ : VariableChange R) =
      VariableChange.scaleHom ζ := (rfl)

/-- When $i \in R$ satisfies $i^2 = -1$, the automorphism group $\mathrm{Aut}_R(W_{A,0})$ is cyclic
of order $4$, isomorphic to `Multiplicative (ZMod 4)`. -/
noncomputable def autGroupShortCurveZeroRightZModFourEquiv (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0)
    {A : R} (hA : A ≠ 0) {i : R} (hi : i ^ 2 = -1) :
    (shortCurve A 0).autGroup ≃* Multiplicative (ZMod 4) :=
  (autGroupShortCurveZeroRightMulEquiv h2 h3 hA).trans (rootsOfUnityFourZModFourEquiv h2 hi)

/-- When $i \in R$ satisfies $i^2 = -1$, $\mathrm{Aut}_R(W_{A,0})$ has cardinality $4$ and is
generated by the pure scaling $S(i)$. -/
theorem natCard_autGroup_shortCurve_zero_right_of_sq_eq_neg_one (h2 : (2 : R) ≠ 0)
    (h3 : (3 : R) ≠ 0) {A : R} (hA : A ≠ 0) {i : R} (hi : i ^ 2 = -1) :
    Nat.card (shortCurve A 0).autGroup = 4 ∧
      ∃ ui : Rˣ, (ui : R) = i ∧
        ∃ hmem : VariableChange.scaleHom ui ∈ (shortCurve A 0).autGroup,
          ∀ C : (shortCurve A 0).autGroup,
            C ∈ Subgroup.zpowers
              (⟨VariableChange.scaleHom ui, hmem⟩ : (shortCurve A 0).autGroup) := by
  refine ⟨?_, unitOfSqEqNegOne hi, rfl, ?_⟩
  · rw [Nat.card_congr (autGroupShortCurveZeroRightZModFourEquiv h2 h3 hA hi).toEquiv,
      Nat.card_eq_fintype_card]; decide
  · have hmem : VariableChange.scaleHom (unitOfSqEqNegOne hi) ∈ (shortCurve A 0).autGroup :=
      (mem_autGroup_shortCurve_zero_right_iff h2 h3 hA _).mpr
        ⟨rfl, rfl, rfl, by change i ^ 4 = 1; linear_combination (i ^ 2 - 1) * hi⟩
    refine ⟨hmem, fun C ↦ ?_⟩
    obtain ⟨k, hk⟩ := zpowers_rootsOfUnity_four_of_sq_eq_neg_one hi
      (autGroupShortCurveZeroRightMulEquiv h2 h3 hA C)
    exact ⟨k, (autGroupShortCurveZeroRightMulEquiv h2 h3 hA).injective (by rw [map_zpow]; exact hk)⟩

/-- When $-1$ is not a square in $R$, the automorphism group $\mathrm{Aut}_R(W_{A,0})$ is cyclic
of order $2$, isomorphic to `Multiplicative (ZMod 2)`. -/
noncomputable def autGroupShortCurveZeroRightZModTwoEquiv (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0)
    {A : R} (hA : A ≠ 0) (hni : ¬ IsSquare (-1 : R)) :
    (shortCurve A 0).autGroup ≃* Multiplicative (ZMod 2) :=
  (autGroupShortCurveZeroRightMulEquiv h2 h3 hA).trans (rootsOfUnityFourZModTwoEquiv h2 hni)

/-- When $-1$ is not a square in $R$, $\mathrm{Aut}_R(W_{A,0})$ has cardinality $2$. -/
theorem natCard_autGroup_shortCurve_zero_right_of_not_isSquare (h2 : (2 : R) ≠ 0)
    (h3 : (3 : R) ≠ 0) {A : R} (hA : A ≠ 0) (hni : ¬ IsSquare (-1 : R)) :
    Nat.card (shortCurve A 0).autGroup = 2 := by
  rw [Nat.card_congr (autGroupShortCurveZeroRightZModTwoEquiv h2 h3 hA hni).toEquiv,
    Nat.card_eq_fintype_card]; decide

/-- Over an integral domain with $2 \ne 0$ and $3 \ne 0$, an admissible change of variables
$C = (u, r, s, t)$ fixes $W_{0,B} : y^2 = x^3 + B$ ($B \ne 0$) if and only if $r = s = t = 0$
and $u^6 = 1$. -/
theorem mem_autGroup_shortCurve_zero_left_iff (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0)
    {B : R} (hB : B ≠ 0) (C : VariableChange R) :
    C ∈ (shortCurve 0 B).autGroup ↔ C.r = 0 ∧ C.s = 0 ∧ C.t = 0 ∧ (C.u : R) ^ 6 = 1 := by
  rw [MulAction.mem_stabilizer_iff]
  have h2reg : IsRegular (2 : R) := isRegular_iff_ne_zero.mpr h2
  have h3reg : IsRegular (3 : R) := isRegular_iff_ne_zero.mpr h3
  constructor
  · intro hC
    have : (C • shortCurve 0 B).IsShortNF := by rw [hC]; infer_instance
    have ha6 := congrArg a₆ hC
    rw [variableChange_a₆_of_isShortNF (shortCurve 0 B) C h2reg h3reg, shortCurve_a₆] at ha6
    have hu_inv : (↑C.u⁻¹ : R) ^ 6 = 1 := mul_right_cancel₀ hB (ha6.trans (one_mul B).symm)
    have hmul : (C.u : R) ^ 6 * (↑C.u⁻¹ : R) ^ 6 = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
    exact ⟨C.r_eq_zero_of_isShortNF (shortCurve 0 B) h2reg h3reg,
      C.s_eq_zero_of_isCharNeTwoNF (shortCurve 0 B) h2reg,
      C.t_eq_zero_of_isCharNeTwoNF (shortCurve 0 B) h2reg,
      by linear_combination hmul - (C.u : R) ^ 6 * hu_inv⟩
  · rintro ⟨hr, hs, ht, hu6⟩
    have hmul : (C.u : R) ^ 6 * (↑C.u⁻¹ : R) ^ 6 = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
    have hu_inv : (↑C.u⁻¹ : R) ^ 6 = 1 := by linear_combination hmul - (↑C.u⁻¹ : R) ^ 6 * hu6
    rw [(VariableChange.ext rfl hr hs ht : C = VariableChange.scaleHom C.u),
      VariableChange.scaleHom_smul_shortCurve, hu_inv, one_mul, mul_zero]

/-- Projection $C \mapsto u$ identifies the pointed automorphism group of
$W_{0,B} : y^2 = x^3 + B$ ($B \ne 0$) with the subgroup $\mu_6(R)$ of sixth roots of unity. -/
def autGroupShortCurveZeroLeftMulEquiv (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0)
    {B : R} (hB : B ≠ 0) : (shortCurve 0 B).autGroup ≃* rootsOfUnity 6 R where
  toFun C := ⟨C.val.u, (mem_rootsOfUnity' 6 C.val.u).mpr
    ((mem_autGroup_shortCurve_zero_left_iff h2 h3 hB C.val).mp C.property).2.2.2⟩
  invFun ζ := ⟨VariableChange.scaleHom ζ.val,
    (mem_autGroup_shortCurve_zero_left_iff h2 h3 hB _).mpr
      ⟨rfl, rfl, rfl, (mem_rootsOfUnity' 6 ζ.val).mp ζ.property⟩⟩
  left_inv C := by
    obtain ⟨hr, hs, ht, _⟩ := (mem_autGroup_shortCurve_zero_left_iff h2 h3 hB C.val).mp C.property
    exact Subtype.ext (VariableChange.ext rfl hr.symm hs.symm ht.symm)
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl

/-- The forward map of `autGroupShortCurveZeroLeftMulEquiv` projects $C \mapsto C.u$. -/
@[simp]
theorem autGroupShortCurveZeroLeftMulEquiv_apply (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0)
    {B : R} (hB : B ≠ 0) (C : (shortCurve 0 B).autGroup) :
    (autGroupShortCurveZeroLeftMulEquiv h2 h3 hB C : Rˣ) = C.val.u := (rfl)

/-- The inverse map of `autGroupShortCurveZeroLeftMulEquiv` sends $\zeta \in \mu_6(R)$ to the
pure scaling $S(\zeta)$. -/
@[simp]
theorem autGroupShortCurveZeroLeftMulEquiv_symm_apply (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0)
    {B : R} (hB : B ≠ 0) (ζ : rootsOfUnity 6 R) :
    ((autGroupShortCurveZeroLeftMulEquiv h2 h3 hB).symm ζ : VariableChange R) =
      VariableChange.scaleHom ζ := (rfl)

/-- When $\zeta \in R$ satisfies $\zeta^2 + \zeta + 1 = 0$, the automorphism group
$\mathrm{Aut}_R(W_{0,B})$ is cyclic of order $6$, isomorphic to `Multiplicative (ZMod 6)`. -/
noncomputable def autGroupShortCurveZeroLeftZModSixEquiv (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0)
    {B : R} (hB : B ≠ 0) {ζ : R} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    (shortCurve 0 B).autGroup ≃* Multiplicative (ZMod 6) :=
  (autGroupShortCurveZeroLeftMulEquiv h2 h3 hB).trans (rootsOfUnitySixZModSixEquiv h2 h3 hζ)

/-- When $\zeta \in R$ satisfies $\zeta^2 + \zeta + 1 = 0$, $\mathrm{Aut}_R(W_{0,B})$ has
cardinality $6$ and is generated by the pure scaling $S(-\zeta)$. -/
theorem natCard_autGroup_shortCurve_zero_left_of_sq_add_self_add_one (h2 : (2 : R) ≠ 0)
    (h3 : (3 : R) ≠ 0) {B : R} (hB : B ≠ 0) {ζ : R} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    Nat.card (shortCurve 0 B).autGroup = 6 ∧
      ∃ u : Rˣ, (u : R) = -ζ ∧
        ∃ hmem : VariableChange.scaleHom u ∈ (shortCurve 0 B).autGroup,
          ∀ C : (shortCurve 0 B).autGroup,
            C ∈ Subgroup.zpowers
              (⟨VariableChange.scaleHom u, hmem⟩ : (shortCurve 0 B).autGroup) := by
  refine ⟨?_, -cubeRootUnityUnit hζ, by simp, ?_⟩
  · rw [Nat.card_congr (autGroupShortCurveZeroLeftZModSixEquiv h2 h3 hB hζ).toEquiv,
      Nat.card_eq_fintype_card]; decide
  · have hζ3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
    have hmem :
        VariableChange.scaleHom (-cubeRootUnityUnit hζ) ∈ (shortCurve 0 B).autGroup :=
      (mem_autGroup_shortCurve_zero_left_iff h2 h3 hB _).mpr
        ⟨rfl, rfl, rfl, by
          simp only [VariableChange.scaleHom_u, Units.val_neg, coe_cubeRootUnityUnit]
          calc (-ζ) ^ 6 = (ζ ^ 3) ^ 2 := by ring
            _ = 1 := by rw [hζ3, one_pow]⟩
    refine ⟨hmem, fun C ↦ ?_⟩
    obtain ⟨k, hk⟩ := zpowers_rootsOfUnity_six_of_sq_add_self_add_one hζ
      (autGroupShortCurveZeroLeftMulEquiv h2 h3 hB C)
    exact ⟨k, (autGroupShortCurveZeroLeftMulEquiv h2 h3 hB).injective (by rw [map_zpow]; exact hk)⟩

/-- When $X^2 + X + 1$ has no root in $R$, the automorphism group $\mathrm{Aut}_R(W_{0,B})$ is
cyclic of order $2$, isomorphic to `Multiplicative (ZMod 2)`. -/
noncomputable def autGroupShortCurveZeroLeftZModTwoEquiv (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0)
    {B : R} (hB : B ≠ 0) (hno : ∀ x : R, x ^ 2 + x + 1 ≠ 0) :
    (shortCurve 0 B).autGroup ≃* Multiplicative (ZMod 2) :=
  (autGroupShortCurveZeroLeftMulEquiv h2 h3 hB).trans (rootsOfUnitySixZModTwoEquiv h2 hno)

/-- When $X^2 + X + 1$ has no root in $R$, $\mathrm{Aut}_R(W_{0,B})$ has cardinality $2$. -/
theorem natCard_autGroup_shortCurve_zero_left_of_forall_ne_zero (h2 : (2 : R) ≠ 0)
    (h3 : (3 : R) ≠ 0) {B : R} (hB : B ≠ 0) (hno : ∀ x : R, x ^ 2 + x + 1 ≠ 0) :
    Nat.card (shortCurve 0 B).autGroup = 2 := by
  rw [Nat.card_congr (autGroupShortCurveZeroLeftZModTwoEquiv h2 h3 hB hno).toEquiv,
    Nat.card_eq_fintype_card]; decide

end SpecialShortAut

section ShortAutWitnesses

/-- Over $\mathbb{Z}$, the short Weierstrass curve $y^2 = x^3 + x$ has pointed automorphism group
of order $2$, while over $\mathbb{F}_5$ ($2^2 = -1$) it has pointed automorphism group of order
$4$. -/
theorem natCard_autGroup_shortCurve_one_zero_int_and_zmod_five :
    Nat.card (shortCurve (1 : ℤ) 0).autGroup = 2 ∧
      Nat.card (shortCurve (1 : ZMod 5) 0).autGroup = 4 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨natCard_autGroup_shortCurve_zero_right_of_not_isSquare (by decide) (by decide)
    one_ne_zero (fun ⟨r, hr⟩ ↦ by nlinarith [sq_nonneg r]),
    (natCard_autGroup_shortCurve_zero_right_of_sq_eq_neg_one (by decide) (by decide)
      one_ne_zero (i := (2 : ZMod 5)) (show (2 : ZMod 5) ^ 2 = -1 by decide)).1⟩

/-- Over $\mathbb{Z}$, the short Weierstrass curve $y^2 = x^3 + 1$ has pointed automorphism group
of order $2$, while over $\mathbb{F}_7$ ($2^2 + 2 + 1 = 0$) it has pointed automorphism group of
order $6$. -/
theorem natCard_autGroup_shortCurve_zero_one_int_and_zmod_seven :
    Nat.card (shortCurve (0 : ℤ) 1).autGroup = 2 ∧
      Nat.card (shortCurve (0 : ZMod 7) 1).autGroup = 6 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨natCard_autGroup_shortCurve_zero_left_of_forall_ne_zero (by decide) (by decide)
    one_ne_zero (fun x hx ↦ by nlinarith [sq_nonneg (2 * x + 1)]),
    (natCard_autGroup_shortCurve_zero_left_of_sq_add_self_add_one (by decide) (by decide)
      one_ne_zero (ζ := (2 : ZMod 7)) (show (2 : ZMod 7) ^ 2 + 2 + 1 = 0 by decide)).1⟩

end ShortAutWitnesses

end WeierstrassCurve

end
