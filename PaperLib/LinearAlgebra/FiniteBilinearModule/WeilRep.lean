module

public import PaperLib.LinearAlgebra.FiniteBilinearModule.WeilOperator
public import PaperLib.NumberTheory.Modular.Metaplectic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RepresentationTheory.Basic

import PaperLib.LinearAlgebra.FiniteBilinearModule.Adjoint
import PaperLib.LinearAlgebra.FiniteBilinearModule.Witt.Group
import TauCeti.LinearAlgebra.FiniteBilinearModule.Orthogonal.GaussSum

/-!
# The Metaplectic Weil Representation

This module constructs the unitary metaplectic Weil representation `weilRep` of
`ModularGroup.Mp2Z` on `A → ℂ` for any nondegenerate finite quadratic module `A`, its standard
orthonormal basis `{weilE A γ}`, its compatibility with orthogonal-group actions, isometries,
isotropic subquotient induction/restriction, and tensor products over orthogonal direct sums, and
its factorization `weilRepSL2Z` through `SL(2, ℤ)` whenever `4 • A.gaussSign = 0` (including
all odd-order nondegenerate modules).

## Main declarations

* `TauCeti.FiniteQuadraticModule.weilE`, `TauCeti.FiniteQuadraticModule.weilBasis`:
  standard orthonormal basis `{e_γ}_{γ ∈ A}` of `A → ℂ` and dimension formula
  `finrank_fun_eq_natCard`.
* `TauCeti.FiniteQuadraticModule.weilSEquiv`, `TauCeti.FiniteQuadraticModule.weilRepEquiv`,
  `TauCeti.FiniteQuadraticModule.weilRep`: unitary metaplectic Weil representation
  `ModularGroup.Mp2Z →* (A → ℂ) →ₗ[ℂ] (A → ℂ)`, generator formulas (`weilRep_mpT`,
  `weilRep_mpS`, `weilRep_mpZ`, `weilRep_mpJ`, `weilRep_weilE_mpT`, `weilRep_weilE_mpS`),
  unitarity (`weilInner_weilRep`), `O(A)`-equivariance (`weilRep_comp_orthogonalAction`),
  subquotient intertwining (`weilRep_comp_isotropicInd`, `isotropicRes_comp_weilRep`),
  isometry functoriality (`weilRep_comp_isometryLinearEquiv`), and tensor-product decomposition
  (`prodTensorEquiv`, `weilRep_prod_intertwine`).
* `TauCeti.FiniteQuadraticModule.four_nsmul_gaussSign_eq_zero_of_odd`,
  `TauCeti.FiniteQuadraticModule.weilRepSL2Z`: descent to `SL(2, ℤ)` when `4 • A.gaussSign = 0`.

## References

* Shaul Zemel, *Integral Bases and Invariant Vectors for Weil Representations*, arXiv:2106.03247
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Complex ComplexConjugate ModularGroup
open scoped Real TensorProduct MatrixGroups

namespace TauCeti.FiniteQuadraticModule

/-! ## 1. Standard basis of `A → ℂ` -/

section StandardBasis

variable (A : FiniteQuadraticModule)

/-- The standard basis vector `e_γ : A → ℂ` supported at `γ ∈ A` with value `1`. -/
noncomputable def weilE (γ : A) : A → ℂ :=
  fun x ↦ @ite ℂ (x = γ) (Classical.propDecidable _) 1 0

/-- Definitional equation for `weilE`. -/
theorem weilE_def (γ : A) :
    A.weilE γ = fun x ↦ @ite ℂ (x = γ) (Classical.propDecidable _) 1 0 := by rfl

/-- Pointwise evaluation of `weilE`. -/
@[simp, grind =]
theorem weilE_apply [DecidableEq A] (γ x : A) :
    A.weilE γ x = if x = γ then (1 : ℂ) else 0 := by
  dsimp [weilE]
  by_cases h : x = γ
  · simp [h]
  · simp [h]

/-- Evaluation of `weilE γ` at `γ` is `1`. -/
@[simp]
theorem weilE_self (γ : A) : A.weilE γ γ = 1 := by
  classical simp [weilE_apply]

/-- Evaluation of `weilE γ` at `x ≠ γ` is `0`. -/
theorem weilE_ne {γ x : A} (h : x ≠ γ) : A.weilE γ x = 0 := by
  classical simp [weilE_apply, h]

/-- Every function `f : A → ℂ` expands as a finite linear combination of `weilE`. -/
theorem fun_eq_sum_weilE [Fintype A] (f : A → ℂ) :
    f = ∑ γ : A, f γ • A.weilE γ := by
  classical
  ext x
  simp [weilE_apply]

/-- Hermitian inner product of two standard basis vectors `weilE`. -/
@[simp]
theorem weilInner_weilE [DecidableEq A] (γ δ : A) :
    A.weilInner (A.weilE γ) (A.weilE δ) = if γ = δ then 1 else 0 := by
  cases nonempty_fintype A
  rw [weilInner_eq_sum]
  simp only [weilE_apply]
  split_ifs with h
  · subst h
    simp
  · refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hx : x = γ
    · subst hx; simp [h]
    · simp [hx]

/-- The standard `ℂ`-linear basis `{weilE γ}_{γ ∈ A}` of `A → ℂ`. -/
noncomputable def weilBasis : Module.Basis A ℂ (A → ℂ) :=
  let := Classical.decEq A
  Pi.basisFun ℂ A

/-- Evaluation of `weilBasis` at `γ : A`. -/
@[simp]
theorem weilBasis_apply (γ : A) : A.weilBasis γ = A.weilE γ := by
  classical
  ext x
  change (Pi.basisFun ℂ A γ) x = A.weilE γ x
  rw [Pi.basisFun_apply, Pi.single_apply, weilE_apply]

/-- The `ℂ`-dimension of `A → ℂ` equals `Nat.card A`. -/
theorem finrank_fun_eq_natCard : Module.finrank ℂ (A → ℂ) = Nat.card A := by
  classical
  cases nonempty_fintype A
  rw [Module.finrank_eq_card_basis A.weilBasis, Nat.card_eq_fintype_card]

/-- Action of `chargeConj` on `weilE`. -/
@[simp]
theorem chargeConj_weilE (γ : A) : A.chargeConj (A.weilE γ) = A.weilE (-γ) := by
  classical
  ext x
  simp [chargeConj_apply, weilE_apply, neg_eq_iff_eq_neg]

/-- Action of `weilT` on `weilE`. -/
@[simp]
theorem weilT_weilE (γ : A) : A.weilT (A.weilE γ) = expCircle (A.quadratic γ) • A.weilE γ := by
  classical
  ext x
  simp only [weilT_apply, Pi.smul_apply, smul_eq_mul, weilE_apply]
  split_ifs with h
  · subst h; ring
  · ring

/-- Action of `weilFourier` on `weilE`. -/
theorem weilFourier_weilE [Fintype A] (γ : A) :
    A.weilFourier (A.weilE γ) =
      ∑ δ : A, expCircle (-A.toFiniteBilinearModule.pairing γ δ) • A.weilE δ := by
  ext x
  simp only [weilFourier_apply_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single γ (fun y _ hy ↦ by simp [A.weilE_ne hy])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single x (fun δ _ hδ ↦ by simp [A.weilE_ne hδ.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [A.toFiniteBilinearModule.pairing_comm]

/-- Action of `weilS` on `weilE`. -/
theorem weilS_weilE [Fintype A] (γ : A) :
    A.weilS (A.weilE γ) =
      (√(Nat.card A) : ℂ)⁻¹ •
        ∑ δ : A, expCircle (-A.toFiniteBilinearModule.pairing γ δ) • A.weilE δ := by
  rw [weilS_def, LinearMap.smul_apply, weilFourier_weilE]

end StandardBasis

/-! ## 2. Metaplectic Weil representation `weilRep` -/

section MetaplecticWeilRep

variable {A : FiniteQuadraticModule}

/-- The normalized Weil `S`-operator packaged as a `ℂ`-linear self-equivalence of `A → ℂ`
when `A` is nondegenerate. -/
noncomputable def weilSEquiv (hA : A.IsNondegenerate) : (A → ℂ) ≃ₗ[ℂ] (A → ℂ) :=
  LinearEquiv.ofLinearMap A.weilS (A.chargeConj ∘ₗ A.weilS)
    (by rw [A.chargeConj_comp_weilS, ← LinearMap.comp_assoc, hA.weilS_comp_weilS,
      A.chargeConj_comp_chargeConj])
    (by rw [LinearMap.comp_assoc, hA.weilS_comp_weilS, A.chargeConj_comp_chargeConj])

/-- The underlying linear map of `weilSEquiv hA` is `A.weilS`. -/
@[simp]
theorem weilSEquiv_toLinearMap (hA : A.IsNondegenerate) :
    (weilSEquiv hA).toLinearMap = A.weilS :=
  LinearEquiv.toLinearMap_ofLinearMap _ _ _ _

/-- Pointwise evaluation of `weilSEquiv hA`. -/
@[simp]
theorem weilSEquiv_apply (hA : A.IsNondegenerate) (f : A → ℂ) :
    weilSEquiv hA f = A.weilS f := by
  rw [← LinearEquiv.coe_toLinearMap, weilSEquiv_toLinearMap]

private lemma expCircle_ne_zero (x : AddCircle (1 : ℚ)) : expCircle x ≠ 0 := by
  intro hz
  have h := TauCeti.norm_expCircle x
  rw [hz, norm_zero] at h
  exact zero_ne_one h

private noncomputable def weilSUnit (hA : A.IsNondegenerate) : (A → ℂ) ≃ₗ[ℂ] (A → ℂ) :=
  LinearEquiv.ofLinearMap
    (expCircle (-ZMod.toRatAddCircle 8 A.gaussSign) • A.weilS)
    ((expCircle (-ZMod.toRatAddCircle 8 A.gaussSign))⁻¹ • (A.chargeConj ∘ₗ A.weilS))
    (by
      have hζ : expCircle (-ZMod.toRatAddCircle 8 A.gaussSign) ≠ 0 := expCircle_ne_zero _
      rw [LinearMap.comp_smul, LinearMap.smul_comp, smul_smul, inv_mul_cancel₀ hζ, one_smul,
        A.chargeConj_comp_weilS, ← LinearMap.comp_assoc, hA.weilS_comp_weilS,
        A.chargeConj_comp_chargeConj])
    (by
      have hζ : expCircle (-ZMod.toRatAddCircle 8 A.gaussSign) ≠ 0 := expCircle_ne_zero _
      rw [LinearMap.comp_smul, LinearMap.smul_comp, smul_smul, mul_inv_cancel₀ hζ, one_smul,
        LinearMap.comp_assoc, hA.weilS_comp_weilS, A.chargeConj_comp_chargeConj])

private lemma weilSUnit_toLinearMap (hA : A.IsNondegenerate) :
    (weilSUnit hA).toLinearMap =
      expCircle (-ZMod.toRatAddCircle 8 A.gaussSign) • A.weilS :=
  LinearEquiv.toLinearMap_ofLinearMap _ _ _ _

private lemma linearEquiv_pow_toLinearMap {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : V ≃ₗ[ℂ] V) (n : ℕ) : (e ^ n).toLinearMap = e.toLinearMap ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, pow_succ, LinearEquiv.coe_toLinearMap_mul, ih]

private lemma linearEquiv_mul_toLinearMap {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e₁ e₂ : V ≃ₗ[ℂ] V) : (e₁ * e₂).toLinearMap = e₁.toLinearMap * e₂.toLinearMap := rfl

private lemma weilSUnit_sq_eq_cube (hA : A.IsNondegenerate) :
    weilSUnit hA ^ 2 = (weilSUnit hA * A.weilTEquiv) ^ 3 := by
  let ζ : ℂ := expCircle (-ZMod.toRatAddCircle 8 A.gaussSign)
  have hζ : ζ ≠ 0 := expCircle_ne_zero _
  ext f x
  have h1 : (weilSUnit hA ^ 2).toLinearMap = (ζ ^ 2) • A.chargeConj := by
    rw [linearEquiv_pow_toLinearMap, weilSUnit_toLinearMap, sq, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul, ← sq, Module.End.mul_eq_comp, hA.weilS_comp_weilS]
  have h2 : ((weilSUnit hA * A.weilTEquiv) ^ 3).toLinearMap = (ζ ^ 2) • A.chargeConj := by
    rw [linearEquiv_pow_toLinearMap, linearEquiv_mul_toLinearMap, weilSUnit_toLinearMap,
      A.weilTEquiv_toLinearMap, smul_mul_assoc, smul_pow, hA.weilS_mul_weilT_pow_three, smul_smul]
    have hζinv : expCircle (ZMod.toRatAddCircle 8 A.gaussSign) = ζ⁻¹ := by
      simp [ζ, AddChar.map_neg_eq_inv]
    rw [hζinv]
    have hmul : ζ ^ 3 * ζ⁻¹ = ζ ^ 2 := by
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hζ, mul_one]
    change (ζ ^ 3 * ζ⁻¹) • A.chargeConj = ζ ^ 2 • A.chargeConj
    rw [hmul]
  exact congrArg (fun L : (A → ℂ) →ₗ[ℂ] (A → ℂ) ↦ L f x) (h1.trans h2.symm)

private lemma weilSUnit_pow_eight (hA : A.IsNondegenerate) :
    weilSUnit hA ^ 8 = 1 := by
  let ζ : ℂ := expCircle (-ZMod.toRatAddCircle 8 A.gaussSign)
  have hζ8 : ζ ^ 8 = 1 := by
    change (expCircle (-ZMod.toRatAddCircle 8 A.gaussSign)) ^ 8 = 1
    rw [← AddChar.map_nsmul_eq_pow, smul_neg, ← map_nsmul,
      show (8 : ℕ) • A.gaussSign = 0 from by
        rw [nsmul_eq_mul, CharP.cast_eq_zero, zero_mul],
      map_zero, neg_zero, AddChar.map_zero_eq_one]
  ext f x
  have h : (weilSUnit hA ^ 8).toLinearMap = (1 : (A → ℂ) →ₗ[ℂ] (A → ℂ)) := by
    rw [linearEquiv_pow_toLinearMap, weilSUnit_toLinearMap, smul_pow, hζ8, one_smul,
      show (8 : ℕ) = 4 * 2 from rfl, pow_mul, hA.weilS_pow_four, one_pow]
  exact congrArg (fun L : (A → ℂ) →ₗ[ℂ] (A → ℂ) ↦ L f x) h

/-- The unitary metaplectic Weil representation of `ModularGroup.Mp2Z` on `A → ℂ` taking values in
`ℂ`-linear automorphisms `(A → ℂ) ≃ₗ[ℂ] (A → ℂ)`. -/
noncomputable def weilRepEquiv (hA : A.IsNondegenerate) :
    Mp2Z →* ((A → ℂ) ≃ₗ[ℂ] (A → ℂ)) :=
  Mp2Z.lift (weilSUnit hA) A.weilTEquiv (weilSUnit_sq_eq_cube hA) (weilSUnit_pow_eight hA)

/-- The metaplectic Weil representation `ρ_A : Representation ℂ Mp2Z (A → ℂ)` of a nondegenerate
finite quadratic module `A`. -/
noncomputable def weilRep (hA : A.IsNondegenerate) : Representation ℂ Mp2Z (A → ℂ) :=
  (LinearEquiv.automorphismGroup.toLinearMapMonoidHom).comp (weilRepEquiv hA)

/-- Definitional equation linking `weilRep` and `weilRepEquiv`. -/
theorem weilRep_apply_eq (hA : A.IsNondegenerate) (ξ : Mp2Z) :
    weilRep hA ξ = (weilRepEquiv hA ξ).toLinearMap := by rfl

/-- Action of `mpT` under `weilRep`: `ρ_A(T) = T_A`. -/
@[simp]
theorem weilRep_mpT (hA : A.IsNondegenerate) :
    weilRep hA mpT = A.weilT := by
  rw [weilRep_apply_eq, weilRepEquiv, Mp2Z.lift_mpT, A.weilTEquiv_toLinearMap]

/-- Action of `mpS` under `weilRep`: `ρ_A(S) = e(-sgn(A)/8) • S_A`. -/
@[simp]
theorem weilRep_mpS (hA : A.IsNondegenerate) :
    weilRep hA mpS = expCircle (-ZMod.toRatAddCircle 8 A.gaussSign) • A.weilS := by
  rw [weilRep_apply_eq, weilRepEquiv, Mp2Z.lift_mpS, weilSUnit_toLinearMap]

/-- Alternative formula `ρ_A(S) = (A.gaussSum)⁻¹ • 𝓕_A` without square roots. -/
theorem weilRep_mpS_eq_inv_gaussSum_smul_weilFourier (hA : A.IsNondegenerate) :
    weilRep hA mpS = (A.gaussSum)⁻¹ • A.weilFourier := by
  rw [weilRep_mpS, A.weilS_def, smul_smul, hA.gaussSum_eq, mul_inv,
    ← AddChar.map_neg_eq_inv, mul_comm (√(Nat.card A) : ℂ)⁻¹]

/-- Action of `mpZ = mpS ^ 2` under `weilRep`: `ρ_A(Z) = e(-sgn(A)/4) • C_A`. -/
@[simp]
theorem weilRep_mpZ (hA : A.IsNondegenerate) :
    weilRep hA mpZ =
      expCircle (-((2 : ℕ) • ZMod.toRatAddCircle 8 A.gaussSign)) • A.chargeConj := by
  rw [mpZ_def, map_pow, weilRep_mpS, sq, smul_mul_assoc, mul_smul_comm, smul_smul,
    Module.End.mul_eq_comp, hA.weilS_comp_weilS, ← sq, ← AddChar.map_nsmul_eq_pow,
    smul_neg]

/-- Action of `mpJ = mpS ^ 4` under `weilRep`: `ρ_A(Z²) = (-1)^{sgn(A)} • id`. -/
@[simp]
theorem weilRep_mpJ (hA : A.IsNondegenerate) :
    weilRep hA mpJ =
      expCircle (-((4 : ℕ) • ZMod.toRatAddCircle 8 A.gaussSign)) • LinearMap.id := by
  rw [mpJ_def, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ← mpZ_def, map_pow, weilRep_mpZ, sq,
    smul_mul_assoc, mul_smul_comm, smul_smul, Module.End.mul_eq_comp, A.chargeConj_comp_chargeConj,
    ← AddChar.map_add_eq_mul, ← neg_add, ← two_nsmul, ← mul_nsmul]

/-- Explicit formula for `ρ_A(T) e_γ`. -/
theorem weilRep_weilE_mpT (hA : A.IsNondegenerate) (γ : A) :
    weilRep hA mpT (A.weilE γ) = expCircle (A.quadratic γ) • A.weilE γ := by
  rw [weilRep_mpT, A.weilT_weilE]

/-- Explicit formula for `ρ_A(T ^ l) e_γ` for any integer `l`. -/
@[simp]
theorem weilRep_weilE_mpT_zpow (hA : A.IsNondegenerate) (l : ℤ) (γ : A) :
    weilRep hA (mpT ^ l) (A.weilE γ) = expCircle (l • A.quadratic γ) • A.weilE γ := by
  rw [weilRep_apply_eq]
  induction l using Int.induction_on with
  | zero => simp [weilRepEquiv]
  | succ n ih =>
    rw [zpow_add, zpow_one, map_mul, LinearEquiv.coe_toLinearMap_mul, mul_apply_eq_comp]
    change (weilRepEquiv hA (mpT ^ (n : ℤ))).toLinearMap (weilRep hA mpT (A.weilE γ)) = _
    rw [weilRep_weilE_mpT, map_smul, ih, smul_smul, ← AddChar.map_add_eq_mul,
      add_comm (n : ℤ) 1, add_zsmul, one_zsmul]
  | pred n ih =>
    rw [zpow_sub, zpow_one, map_mul, map_inv, LinearEquiv.coe_toLinearMap_mul, mul_apply_eq_comp]
    have hinv : ((weilRepEquiv hA mpT)⁻¹ : (A → ℂ) ≃ₗ[ℂ] (A → ℂ)) (A.weilE γ) =
        expCircle (-A.quadratic γ) • A.weilE γ := by
      apply (weilRepEquiv hA mpT).injective
      change (weilRepEquiv hA mpT) ((weilRepEquiv hA mpT).symm (A.weilE γ)) = _
      rw [LinearEquiv.apply_symm_apply, map_smul]
      change A.weilE γ = expCircle (-A.quadratic γ) • weilRep hA mpT (A.weilE γ)
      rw [weilRep_weilE_mpT, smul_smul, ← AddChar.map_add_eq_mul, neg_add_cancel,
        AddChar.map_zero_eq_one, one_smul]
    change (weilRepEquiv hA (mpT ^ (-n : ℤ))).toLinearMap
        (((weilRepEquiv hA mpT)⁻¹ : (A → ℂ) ≃ₗ[ℂ] (A → ℂ)) (A.weilE γ)) = _
    rw [hinv, map_smul, ih, smul_smul, ← AddChar.map_add_eq_mul,
      show (-n - 1 : ℤ) = -1 + -n by ring, add_zsmul, neg_one_zsmul]

/-- Explicit formula for `ρ_A(S) e_γ` matching `e(-sgn(A)/8) / √|A| ∑_δ e(-(γ, δ)) e_δ`. -/
theorem weilRep_weilE_mpS [Fintype A] (hA : A.IsNondegenerate) (γ : A) :
    weilRep hA mpS (A.weilE γ) =
      (expCircle (-ZMod.toRatAddCircle 8 A.gaussSign) * (√(Nat.card A) : ℂ)⁻¹) •
        ∑ δ : A, expCircle (-A.toFiniteBilinearModule.pairing γ δ) • A.weilE δ := by
  rw [weilRep_mpS, LinearMap.smul_apply, A.weilS_weilE, smul_smul]

/-- Every operator `weilRep hA ξ` is unitary with respect to `A.weilInner`. -/
@[simp]
theorem weilInner_weilRep (hA : A.IsNondegenerate) (ξ : Mp2Z) (f g : A → ℂ) :
    A.weilInner (weilRep hA ξ f) (weilRep hA ξ g) = A.weilInner f g := by
  have hclosed : ∀ η ∈ Subgroup.closure ({mpS, mpT} : Set Mp2Z),
      ∀ u v : A → ℂ, A.weilInner (weilRep hA η u) (weilRep hA η v) = A.weilInner u v := by
    intro η hη
    induction hη using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · intro u v
        rw [weilRep_mpS, LinearMap.smul_apply, LinearMap.smul_apply, weilInner_smul_left,
          weilInner_smul_right, mul_left_comm, ← mul_assoc, Complex.mul_conj',
          TauCeti.norm_expCircle]
        norm_num
        exact hA.weilInner_weilS u v
      · intro u v
        rw [weilRep_mpT, A.weilInner_weilT]
    | one => intro u v; simp
    | mul x y _ _ ihx ihy => intro u v; simp [map_mul, ihx, ihy]
    | inv x _ ihx =>
      intro u v
      have h := ihx (weilRep hA x⁻¹ u) (weilRep hA x⁻¹ v)
      rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul,
        mul_inv_cancel, map_one, Module.End.one_eq_id, LinearMap.id_apply] at h
      exact h.symm
  exact hclosed ξ (closure_mpS_mpT ▸ Subgroup.mem_top ξ) f g

private lemma weilRep_comp_inv_of_comm {W V : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V] [Module ℂ V] (ρ₁ : Representation ℂ Mp2Z W)
    (ρ₂ : Representation ℂ Mp2Z V) (T : W →ₗ[ℂ] V) (x : Mp2Z)
    (hx : ρ₂ x ∘ₗ T = T ∘ₗ ρ₁ x) :
    ρ₂ x⁻¹ ∘ₗ T = T ∘ₗ ρ₁ x⁻¹ := by
  calc ρ₂ x⁻¹ ∘ₗ T
      = (ρ₂ x⁻¹ ∘ₗ T) ∘ₗ (ρ₁ x ∘ₗ ρ₁ x⁻¹) := by
        rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one,
          Module.End.one_eq_id, LinearMap.comp_id]
    _ = ρ₂ x⁻¹ ∘ₗ (T ∘ₗ ρ₁ x) ∘ₗ ρ₁ x⁻¹ := by simp only [LinearMap.comp_assoc]
    _ = (ρ₂ x⁻¹ ∘ₗ ρ₂ x) ∘ₗ T ∘ₗ ρ₁ x⁻¹ := by rw [← hx]; simp only [LinearMap.comp_assoc]
    _ = T ∘ₗ ρ₁ x⁻¹ := by
        rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one,
          Module.End.one_eq_id, LinearMap.id_comp]

/-- `weilRep` commutes with the permutation action `A.orthogonalAction` of `O(A)`. -/
theorem weilRep_comp_orthogonalAction (hA : A.IsNondegenerate) (g : orthogonalGroup A)
    (ξ : Mp2Z) :
    weilRep hA ξ ∘ₗ A.orthogonalAction g = A.orthogonalAction g ∘ₗ weilRep hA ξ := by
  have hclosed : ∀ η ∈ Subgroup.closure ({mpS, mpT} : Set Mp2Z),
      weilRep hA η ∘ₗ A.orthogonalAction g = A.orthogonalAction g ∘ₗ weilRep hA η := by
    intro η hη
    induction hη using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · rw [weilRep_mpS, LinearMap.smul_comp, LinearMap.comp_smul,
          (A.orthogonalAction_comp_weilS g).symm]
      · rw [weilRep_mpT, (A.orthogonalAction_comp_weilT g).symm]
    | one => rw [map_one, Module.End.one_eq_id, LinearMap.id_comp, LinearMap.comp_id]
    | mul x y _ _ ihx ihy =>
      rw [map_mul, Module.End.mul_eq_comp, LinearMap.comp_assoc, ihy, ← LinearMap.comp_assoc, ihx,
        LinearMap.comp_assoc]
    | inv x _ ihx =>
      exact weilRep_comp_inv_of_comm (weilRep hA) (weilRep hA) (A.orthogonalAction g) x ihx
  exact hclosed ξ (closure_mpS_mpT ▸ Subgroup.mem_top ξ)

/-- Isotropic subquotient induction `A.isotropicInd hH` intertwines `weilRep` for every
`ξ : Mp2Z`. -/
theorem weilRep_comp_isotropicInd (hA : A.IsNondegenerate) {H : AddSubgroup A}
    (hH : A.IsIsotropic H) (ξ : Mp2Z) :
    weilRep hA ξ ∘ₗ A.isotropicInd hH =
      A.isotropicInd hH ∘ₗ weilRep (hA.isNondegenerate_orthogonalQuotient hH) ξ := by
  let hQ := hA.isNondegenerate_orthogonalQuotient hH
  have hsgn : (A.orthogonalQuotient H hH).gaussSign = A.gaussSign :=
    A.gaussSign_orthogonalQuotient hA hH
  have hclosed : ∀ η ∈ Subgroup.closure ({mpS, mpT} : Set Mp2Z),
      weilRep hA η ∘ₗ A.isotropicInd hH = A.isotropicInd hH ∘ₗ weilRep hQ η := by
    intro η hη
    induction hη using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · rw [weilRep_mpS, weilRep_mpS, hsgn, LinearMap.smul_comp, LinearMap.comp_smul,
          hA.weilS_comp_isotropicInd hH]
      · rw [weilRep_mpT, weilRep_mpT, A.weilT_comp_isotropicInd hH]
    | one =>
      rw [map_one, map_one, Module.End.one_eq_id, Module.End.one_eq_id,
        LinearMap.id_comp, LinearMap.comp_id]
    | mul x y _ _ ihx ihy =>
      rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc,
        ihy, ← LinearMap.comp_assoc, ihx, LinearMap.comp_assoc]
    | inv x _ ihx =>
      exact weilRep_comp_inv_of_comm (weilRep hQ) (weilRep hA) (A.isotropicInd hH) x ihx
  exact hclosed ξ (closure_mpS_mpT ▸ Subgroup.mem_top ξ)

/-- Isotropic coset averaging `A.isotropicRes hH` intertwines `weilRep` for every `ξ : Mp2Z`. -/
theorem isotropicRes_comp_weilRep (hA : A.IsNondegenerate) {H : AddSubgroup A}
    (hH : A.IsIsotropic H) (ξ : Mp2Z) :
    A.isotropicRes hH ∘ₗ weilRep hA ξ =
      weilRep (hA.isNondegenerate_orthogonalQuotient hH) ξ ∘ₗ A.isotropicRes hH := by
  let Q := A.orthogonalQuotient H hH
  let hQ := hA.isNondegenerate_orthogonalQuotient hH
  refine LinearMap.ext fun f ↦ eq_of_forall_weilInner_left_eq fun φ ↦ ?_
  calc Q.weilInner φ (A.isotropicRes hH (weilRep hA ξ f))
      = A.weilInner (A.isotropicInd hH φ) (weilRep hA ξ f) := (A.weilInner_isotropicInd hH _ _).symm
    _ = A.weilInner (weilRep hA ξ⁻¹ (A.isotropicInd hH φ)) (weilRep hA ξ⁻¹ (weilRep hA ξ f)) :=
        (weilInner_weilRep hA ξ⁻¹ _ _).symm
    _ = A.weilInner (A.isotropicInd hH (weilRep hQ ξ⁻¹ φ)) f := by
        rw [← LinearMap.comp_apply, weilRep_comp_isotropicInd hA hH ξ⁻¹, LinearMap.comp_apply]
        congr 1
        rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one,
          Module.End.one_eq_id, LinearMap.id_apply]
    _ = Q.weilInner (weilRep hQ ξ⁻¹ φ) (A.isotropicRes hH f) := A.weilInner_isotropicInd hH _ _
    _ = Q.weilInner (weilRep hQ ξ (weilRep hQ ξ⁻¹ φ)) (weilRep hQ ξ (A.isotropicRes hH f)) :=
        (weilInner_weilRep hQ ξ _ _).symm
    _ = Q.weilInner φ (weilRep hQ ξ (A.isotropicRes hH f)) := by
        congr 1
        rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one,
          Module.End.one_eq_id, LinearMap.id_apply]

/-- Transport of complex function spaces along an isometry `e : Isometry A B`. -/
def isometryLinearEquiv {B : FiniteQuadraticModule} (e : Isometry A B) :
    (A → ℂ) ≃ₗ[ℂ] (B → ℂ) where
  toFun f y := f (e.symm y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g x := g (e x)
  left_inv f := funext fun x ↦ by simp
  right_inv g := funext fun y ↦ by simp

/-- Pointwise evaluation of `isometryLinearEquiv`. -/
@[simp]
theorem isometryLinearEquiv_apply {B : FiniteQuadraticModule} (e : Isometry A B)
    (f : A → ℂ) (y : B) : isometryLinearEquiv e f y = f (e.symm y) := by rfl

/-- `isometryLinearEquiv e` sends `weilE A γ` to `weilE B (e γ)`. -/
@[simp]
theorem isometryLinearEquiv_weilE {B : FiniteQuadraticModule} (e : Isometry A B) (γ : A) :
    isometryLinearEquiv e (A.weilE γ) = B.weilE (e γ) := by
  classical
  ext y
  simp [isometryLinearEquiv_apply, weilE_apply, e.symm_apply_eq]

/-- An isometry `e : Isometry A B` intertwines `weilRep hA` and `weilRep hB`. -/
theorem weilRep_comp_isometryLinearEquiv {B : FiniteQuadraticModule} (hA : A.IsNondegenerate)
    (e : Isometry A B) (ξ : Mp2Z) :
    weilRep (e.isNondegenerate hA) ξ ∘ₗ (isometryLinearEquiv e).toLinearMap =
      (isometryLinearEquiv e).toLinearMap ∘ₗ weilRep hA ξ := by
  let hB := e.isNondegenerate hA
  have hcard : Nat.card A = Nat.card B := Nat.card_congr e.toLinearEquiv.toEquiv
  have hsgn : B.gaussSign = A.gaussSign := by
    rw [B.gaussSign_eq_of_gaussSum_eq (by rw [e.gaussSum_eq.symm, hA.gaussSum_eq, hcard])]
  have hclosed : ∀ η ∈ Subgroup.closure ({mpS, mpT} : Set Mp2Z),
      weilRep hB η ∘ₗ (isometryLinearEquiv e).toLinearMap =
        (isometryLinearEquiv e).toLinearMap ∘ₗ weilRep hA η := by
    intro η hη
    induction hη using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · ext f y
        cases nonempty_fintype A
        cases nonempty_fintype B
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, weilRep_mpS,
            LinearMap.smul_apply,
          Pi.smul_apply, smul_eq_mul, hsgn, isometryLinearEquiv_apply]
        rw [B.weilS_def, A.weilS_def, LinearMap.smul_apply, LinearMap.smul_apply, Pi.smul_apply,
          Pi.smul_apply, smul_eq_mul, smul_eq_mul, weilFourier_apply_eq_sum,
          weilFourier_apply_eq_sum, hcard]
        congr 2
        refine (Fintype.sum_equiv e.toLinearEquiv.toEquiv _ _ fun a ↦ ?_).symm
        have ha : e.toLinearEquiv.toEquiv a = e a := rfl
        rw [ha, isometryLinearEquiv_apply, e.symm_apply_apply]
        congr 3
        rw [show A.toFiniteBilinearModule.pairing (e.symm y) a =
          B.toFiniteBilinearModule.pairing y (e a) from by
            conv_rhs => rw [← e.apply_symm_apply y]
            rw [← A.polar_eq_pairing, ← B.polar_eq_pairing]
            simp only [QuadraticMap.polar, ← map_add, e.map_app]]
      · ext f y
        simp [weilRep_mpT, isometryLinearEquiv_apply]
    | one =>
      rw [map_one, map_one, Module.End.one_eq_id, Module.End.one_eq_id,
        LinearMap.id_comp, LinearMap.comp_id]
    | mul x y _ _ ihx ihy =>
      rw [map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc,
        ihy, ← LinearMap.comp_assoc, ihx, LinearMap.comp_assoc]
    | inv x _ ihx =>
      exact weilRep_comp_inv_of_comm (weilRep hA) (weilRep hB)
        (isometryLinearEquiv e).toLinearMap x ihx
  exact hclosed ξ (closure_mpS_mpT ▸ Subgroup.mem_top ξ)

/-- Canonical `ℂ`-linear isomorphism `(A → ℂ) ⊗[ℂ] (B → ℂ) ≃ₗ[ℂ] (A.prod B → ℂ)`
sending `f ⊗ₜ g` to `fun (x, y) ↦ f x * g y`. -/
noncomputable def prodTensorEquiv (A B : FiniteQuadraticModule) :
    ((A → ℂ) ⊗[ℂ] (B → ℂ)) ≃ₗ[ℂ] (A.prod B → ℂ) := by
  let : Fintype A := Fintype.ofFinite A
  let : Fintype B := Fintype.ofFinite B
  let b := A.weilBasis.tensorProduct B.weilBasis
  have e : A × B ≃ A.prod B := Equiv.refl (A × B)
  exact b.equiv (A.prod B).weilBasis e

/-- Action of `prodTensorEquiv` on pure tensors `f ⊗ₜ g`. -/
@[simp]
theorem prodTensorEquiv_tmul (A B : FiniteQuadraticModule) (f : A → ℂ) (g : B → ℂ) (x : A)
    (y : B) :
    prodTensorEquiv A B (f ⊗ₜ[ℂ] g) (x, y) = f x * g y := by
  classical
  cases nonempty_fintype A
  cases nonempty_fintype B
  conv_lhs => rw [fun_eq_sum_weilE A f, fun_eq_sum_weilE B g, TensorProduct.sum_tmul]
  simp only [TensorProduct.tmul_sum, map_sum, Finset.sum_apply]
  have hterm (a : A) (b : B) :
      prodTensorEquiv A B ((f a • A.weilE a) ⊗ₜ[ℂ] (g b • B.weilE b)) =
        (f a * g b) • (A.prod B).weilE (a, b) := by
    rw [TensorProduct.smul_tmul_smul, map_smul]
    congr 1
    dsimp [prodTensorEquiv]
    rw [← A.weilBasis_apply a, ← B.weilBasis_apply b, ← Module.Basis.tensorProduct_apply,
      Module.Basis.equiv_apply, Equiv.refl_apply, weilBasis_apply]
  simp_rw [hterm, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single x
    (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by
      rw [(A.prod B).weilE_ne (fun h ↦ ha (congrArg Prod.fst h).symm), mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single y
    (fun b _ hb ↦ by
      rw [(A.prod B).weilE_ne (fun h ↦ hb (congrArg Prod.snd h).symm), mul_zero])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rw [(A.prod B).weilE_self, mul_one]

/-- `prodTensorEquiv A B` intertwines `weilRep hA ⊗ weilRep hB` with `weilRep (hA ⊥ hB)`. -/
theorem weilRep_prod_intertwine {B : FiniteQuadraticModule} (hA : A.IsNondegenerate)
    (hB : B.IsNondegenerate) (ξ : Mp2Z) :
    weilRep ((A.isNondegenerate_prod B).mpr ⟨hA, hB⟩) ξ ∘ₗ (prodTensorEquiv A B).toLinearMap =
      (prodTensorEquiv A B).toLinearMap ∘ₗ TensorProduct.map (weilRep hA ξ) (weilRep hB ξ) := by
  let hAB := (A.isNondegenerate_prod B).mpr ⟨hA, hB⟩
  have hcard : Nat.card (A.prod B) = Nat.card A * Nat.card B := Nat.card_prod A B
  have hsqrt : (√(Nat.card (A.prod B)) : ℂ) = √(Nat.card A) * √(Nat.card B) := by
    rw [hcard, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), ofReal_mul]
  have hsgn : (A.prod B).gaussSign = A.gaussSign + B.gaussSign := gaussSign_prod hA hB
  have hclosed : ∀ η ∈ Subgroup.closure ({mpS, mpT} : Set Mp2Z),
      weilRep hAB η ∘ₗ (prodTensorEquiv A B).toLinearMap =
        (prodTensorEquiv A B).toLinearMap ∘ₗ TensorProduct.map (weilRep hA η) (weilRep hB η) := by
    intro η hη
    induction hη using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · apply LinearMap.ext; intro z
        induction z using TensorProduct.inductionOn with
        | tmul f g =>
          ext ⟨a, b⟩
          cases nonempty_fintype A
          cases nonempty_fintype B
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul]
          rw [weilRep_mpS hAB, weilRep_mpS hA, weilRep_mpS hB, prodTensorEquiv_tmul,
            A.weilS_def, B.weilS_def, (A.prod B).weilS_def, LinearMap.smul_apply,
            LinearMap.smul_apply, LinearMap.smul_apply, Pi.smul_apply, Pi.smul_apply,
            Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
            LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.smul_apply,
            Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
            weilFourier_apply_eq_sum, weilFourier_apply_eq_sum, weilFourier_apply_eq_sum,
            hsqrt, mul_inv, hsgn, map_add, neg_add, AddChar.map_add_eq_mul]
          have hsum :
              ∑ xy : A × B, expCircle (-((A.prod B).toFiniteBilinearModule.pairing (a, b) xy)) *
                  ((A.prodTensorEquiv B) (f ⊗ₜ[ℂ] g) xy) =
                (∑ u : A, expCircle (-A.toFiniteBilinearModule.pairing a u) * f u) *
                  (∑ v : B, expCircle (-B.toFiniteBilinearModule.pairing b v) * g v) := by
            rw [Fintype.sum_prod_type, Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [prodTensorEquiv_tmul, prod_pairing, neg_add, AddChar.map_add_eq_mul]; ring
          rw [hsum]; ring
        | add u v hu hv => simp [map_add, hu, hv]
      · apply LinearMap.ext; intro z
        induction z using TensorProduct.inductionOn with
        | tmul f g =>
          ext ⟨a, b⟩
          simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.map_tmul]
          rw [weilRep_mpT hAB, weilRep_mpT hA, weilRep_mpT hB, prodTensorEquiv_tmul,
            (A.prod B).weilT_apply, prodTensorEquiv_tmul, A.weilT_apply, B.weilT_apply,
            prod_quadratic, AddChar.map_add_eq_mul]
          ring
        | add u v hu hv => simp [map_add, hu, hv]
    | one =>
      rw [map_one, map_one, map_one, Module.End.one_eq_id, Module.End.one_eq_id,
        Module.End.one_eq_id, TensorProduct.map_id, LinearMap.id_comp, LinearMap.comp_id]
    | mul x y _ _ ihx ihy =>
      rw [map_mul, map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
        Module.End.mul_eq_comp, TensorProduct.map_comp, LinearMap.comp_assoc, ihy,
        ← LinearMap.comp_assoc, ihx, LinearMap.comp_assoc]
    | inv x _ ihx =>
      calc weilRep hAB x⁻¹ ∘ₗ (prodTensorEquiv A B).toLinearMap
          = (weilRep hAB x⁻¹ ∘ₗ (prodTensorEquiv A B).toLinearMap) ∘ₗ
              (TensorProduct.map (weilRep hA x) (weilRep hB x) ∘ₗ
                TensorProduct.map (weilRep hA x⁻¹) (weilRep hB x⁻¹)) := by
            rw [← TensorProduct.map_comp, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
              ← map_mul (weilRep hA), ← map_mul (weilRep hB), mul_inv_cancel, map_one, map_one,
              Module.End.one_eq_id, Module.End.one_eq_id, TensorProduct.map_id, LinearMap.comp_id]
        _ = weilRep hAB x⁻¹ ∘ₗ ((prodTensorEquiv A B).toLinearMap ∘ₗ
              TensorProduct.map (weilRep hA x) (weilRep hB x)) ∘ₗ
              TensorProduct.map (weilRep hA x⁻¹) (weilRep hB x⁻¹) := by
            simp only [LinearMap.comp_assoc]
        _ = (weilRep hAB x⁻¹ ∘ₗ weilRep hAB x) ∘ₗ (prodTensorEquiv A B).toLinearMap ∘ₗ
              TensorProduct.map (weilRep hA x⁻¹) (weilRep hB x⁻¹) := by
            rw [← ihx]; simp only [LinearMap.comp_assoc]
        _ = (prodTensorEquiv A B).toLinearMap ∘ₗ
              TensorProduct.map (weilRep hA x⁻¹) (weilRep hB x⁻¹) := by
            rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one,
              Module.End.one_eq_id, LinearMap.id_comp]
  exact hclosed ξ (closure_mpS_mpT ▸ Subgroup.mem_top ξ)

end MetaplecticWeilRep

/-! ## 3. Descent to `SL(2, ℤ)` -/

section SL2ZWeilRep

variable {A : FiniteQuadraticModule}

/-- Every nondegenerate finite quadratic module of odd order satisfies `4 • A.gaussSign = 0`. -/
theorem four_nsmul_gaussSign_eq_zero_of_odd (hA : A.IsNondegenerate) (hodd : Odd (Nat.card A)) :
    4 • A.gaussSign = 0 := by
  let e := smallModelIsometry A
  let A₀ := smallModel A
  have hA₀ : A₀.IsNondegenerate := e.isNondegenerate_iff.mpr hA
  have hodd₀ : Odd (Nat.card A₀) := by rwa [Nat.card_congr e.toLinearEquiv.toEquiv]
  have hw := four_nsmul_wittClass_eq_zero_of_odd hA₀ hodd₀
  have hsgn := congrArg gaussSignHom hw
  rw [map_nsmul, map_zero, gaussSignHom_wittClass] at hsgn
  have hcard : Nat.card A = Nat.card A₀ := (Nat.card_congr e.toLinearEquiv.toEquiv).symm
  have hgs : A₀.gaussSign = A.gaussSign :=
    A₀.gaussSign_eq_of_gaussSum_eq (by rw [e.gaussSum_eq, hA.gaussSum_eq, hcard])
  rwa [← hgs]

/-- When `4 • A.gaussSign = 0` (i.e. `A.gaussSign` is even in `ℤ/8ℤ`), `weilRep hA` descends
along `toSL2Z : Mp2Z →* SL(2, ℤ)` to a representation of `SL(2, ℤ)` on `A → ℂ`. -/
noncomputable def weilRepSL2Z (hA : A.IsNondegenerate) (heven : 4 • A.gaussSign = 0) :
    Representation ℂ SL(2, ℤ) (A → ℂ) :=
  let φ := QuotientGroup.lift toSL2Z.ker (weilRepEquiv hA) (by
    rw [ker_toSL2Z_eq_zpowers_mpJ, Subgroup.zpowers_le, MonoidHom.mem_ker]
    ext f x
    have hj := DFunLike.congr_fun (weilRep_mpJ hA) f
    rw [← map_nsmul, heven, map_zero, neg_zero, AddChar.map_zero_eq_one, one_smul,
      LinearMap.id_apply] at hj
    exact congrFun hj x)
  (LinearEquiv.automorphismGroup.toLinearMapMonoidHom).comp
    (φ.comp (QuotientGroup.quotientKerEquivOfSurjective toSL2Z toSL2Z_surjective).symm.toMonoidHom)

/-- Compatibility of `weilRepSL2Z` with `weilRep` via `toSL2Z`. -/
@[simp]
theorem weilRepSL2Z_toSL2Z (hA : A.IsNondegenerate) (heven : 4 • A.gaussSign = 0) (ξ : Mp2Z) :
    weilRepSL2Z hA heven (toSL2Z ξ) = weilRep hA ξ := by
  rw [weilRepSL2Z, MonoidHom.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have hq : (QuotientGroup.quotientKerEquivOfSurjective toSL2Z toSL2Z_surjective).symm
      (toSL2Z ξ) = QuotientGroup.mk ξ :=
    (QuotientGroup.quotientKerEquivOfSurjective toSL2Z toSL2Z_surjective).symm_apply_eq.mpr rfl
  rw [hq, QuotientGroup.lift_mk]
  rfl

/-- Action of `ModularGroup.T` under `weilRepSL2Z`. -/
@[simp]
theorem weilRepSL2Z_T (hA : A.IsNondegenerate) (heven : 4 • A.gaussSign = 0) :
    weilRepSL2Z hA heven ModularGroup.T = A.weilT := by
  rw [← toSL2Z_mpT, weilRepSL2Z_toSL2Z, weilRep_mpT]

/-- Action of `ModularGroup.S` under `weilRepSL2Z`. -/
@[simp]
theorem weilRepSL2Z_S (hA : A.IsNondegenerate) (heven : 4 • A.gaussSign = 0) :
    weilRepSL2Z hA heven ModularGroup.S =
      expCircle (-ZMod.toRatAddCircle 8 A.gaussSign) • A.weilS := by
  rw [← toSL2Z_mpS, weilRepSL2Z_toSL2Z, weilRep_mpS]

/-- Action of `ModularGroup.S ^ 2 = -1` under `weilRepSL2Z`. -/
@[simp]
theorem weilRepSL2Z_neg_one (hA : A.IsNondegenerate) (heven : 4 • A.gaussSign = 0) :
    weilRepSL2Z hA heven (-1 : SL(2, ℤ)) =
      expCircle (-((2 : ℕ) • ZMod.toRatAddCircle 8 A.gaussSign)) • A.chargeConj := by
  rw [← toSL2Z_mpZ, weilRepSL2Z_toSL2Z, weilRep_mpZ]

/-- Every operator `weilRepSL2Z hA heven M` is unitary with respect to `A.weilInner`. -/
@[simp]
theorem weilInner_weilRepSL2Z (hA : A.IsNondegenerate) (heven : 4 • A.gaussSign = 0)
    (M : SL(2, ℤ)) (f g : A → ℂ) :
    A.weilInner (weilRepSL2Z hA heven M f) (weilRepSL2Z hA heven M g) = A.weilInner f g := by
  obtain ⟨ξ, rfl⟩ := toSL2Z_surjective M
  rw [weilRepSL2Z_toSL2Z]
  exact weilInner_weilRep hA ξ f g

end SL2ZWeilRep

end TauCeti.FiniteQuadraticModule
