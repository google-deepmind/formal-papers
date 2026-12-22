module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Algebra.Quaternion.Basic
public import TauCeti.Analysis.Quaternion.Basic

import Mathlib.Data.LawfulXor.Basic
import Mathlib.Data.List.Rotate

/-!
# Dyson Division Algebras and Noncommutative Wishart Trace Algebra

This module develops the unified star-`ℝ`-algebraic framework over the three real normed division
algebras `ℝ` (`β = 1`), `ℂ` (`β = 2`), and Hamilton's quaternions `ℍ := Quaternion ℝ` (`β = 4`),
together with the noncommutative matrix trace expansion, paired-edge tree collapse identities, and
exact cycle basis weight identities needed for stochastic Wishart fluctuations.

## Main declarations

- `ProbabilityTheory.DysonDivisionAlgebra`: real normed star-division algebras (`ℝ`, `ℂ`, `ℍ`)
  with orthonormal basis `(e_u)`, `e_0 = 1`, `e_u^* = -e_u` (`u ≠ 0`), XOR-closed signed
  multiplication, and `star x * x = ‖x‖ ^ 2 • 1`, with canonical instances
  `instDysonDivisionAlgebraReal`, `instDysonDivisionAlgebraComplex`,
  `instDysonDivisionAlgebraQuaternion`.
- `ProbabilityTheory.dysonDim`, `ProbabilityTheory.dysonBasis`, `ProbabilityTheory.dysonRe`,
  `ProbabilityTheory.dysonReCLM`: dimension `β ∈ {1, 2, 4}`, basis, real-part functional
  `x ↦ ⟪1, x⟫_ℝ`, `dysonRe_mul_comm`, `star_mul_self_eq_algebraMap`, `mul_star_self_eq_algebraMap`,
  `dysonRe_mul_star`, and `abs_dysonRe_le_norm`.
- `ProbabilityTheory.orderedProd`, `ProbabilityTheory.star_list_prod`,
  `ProbabilityTheory.norm_list_prod`, `ProbabilityTheory.list_prod_append_star_mul_self`,
  `ProbabilityTheory.list_prod_append_mul_star_self`, `ProbabilityTheory.dysonRe_prod_rotate`,
  `ProbabilityTheory.dysonRe_ofFn_prod_shift`, `ProbabilityTheory.dysonRe_prod_reverse_star`,
  `ProbabilityTheory.dysonRe_prod_erase_star_self`,
  `ProbabilityTheory.dysonRe_prod_erase_self_star`,
  `ProbabilityTheory.dysonRe_prod_cons_append_star`,
  `ProbabilityTheory.dysonRe_prod_star_cons_append`,
  `ProbabilityTheory.dysonRe_alternating_reverse`,
  `ProbabilityTheory.dysonRe_signed_ofFn_prod_eq_sum`: ordered product calculus, cyclic
  invariance under `dysonRe`, paired-edge tree collapse, and basis multilinearity.
- `ProbabilityTheory.wishartMatrix`, `ProbabilityTheory.wishartMatrix_pow_trace`,
  `ProbabilityTheory.list_ofFn_prod_sum`, `ProbabilityTheory.trace_pow_eq_sum_list_prod`,
  `ProbabilityTheory.trace_conjTranspose_mul_self_pow`,
  `ProbabilityTheory.dysonRe_trace_conjTranspose_mul_self_pow`,
  `ProbabilityTheory.list_ofFn_prod_pair_eq_alternating`,
  `ProbabilityTheory.dysonRe_trace_conjTranspose_mul_self_pow_walk`: Wishart matrices and bipartite
  closed-walk trace expansions.
- `ProbabilityTheory.dysonChar`, `ProbabilityTheory.psiReal`, `ProbabilityTheory.psiComplex`,
  `ProbabilityTheory.psiQuaternion`, `ProbabilityTheory.psiDyson`,
  `ProbabilityTheory.psiDyson_const`, `ProbabilityTheory.sum_dysonBasis_signed_prod_sq`,
  `ProbabilityTheory.sum_dysonBasis_cycle_sq`,
  `ProbabilityTheory.sum_dysonBasis_cycle_mul_reverse`: Dyson cycle weights `ψ_β(ρ; r)` and exact
  cycle basis expectation identities.

## References

* Jeffrey Kuan, Zhengye Zhou, *Three-dimensional Gaussian fluctuations of spectra of overlapping
  stochastic Wishart matrices*, arXiv:2112.13728 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix Quaternion RealInnerProductSpace

namespace ProbabilityTheory

section DysonDivisionAlgebra

/-- Unified structure on the Dyson real normed division algebras `ℝ` (`β = 1`), `ℂ` (`β = 2`),
and `ℍ := Quaternion ℝ` (`β = 4`), carrying their canonical real orthonormal basis
`(e_u)_{u = 0}^{β - 1}` with `e_0 = 1`, `e_u^* = -e_u` for `u ≠ 0`, XOR-closed basis
multiplication up to sign, and `star x * x = ‖x‖ ^ 2 • 1`. -/
class DysonDivisionAlgebra (𝔽 : Type*) extends
    NormedDivisionRing 𝔽, StarRing 𝔽, Algebra ℝ 𝔽, StarModule ℝ 𝔽, InnerProductSpace ℝ 𝔽 where
  /-- Real dimension `β ∈ {1, 2, 4}` of the Dyson division algebra. -/
  dim : ℕ
  /-- The real dimension is `1`, `2`, or `4`. -/
  dim_cases : dim = 1 ∨ dim = 2 ∨ dim = 4
  /-- Canonical real orthonormal basis `(e_u)_{u = 0}^{β - 1}` of `𝔽`. -/
  basis : OrthonormalBasis (Fin dim) ℝ 𝔽
  /-- The zeroth basis element is `1`. -/
  basis_zero : basis ⟨0, by rcases dim_cases with h | h | h <;> omega⟩ = 1
  /-- Involution on the canonical basis: `e_0^* = 1` and `e_u^* = -e_u` for `u ≠ 0`. -/
  star_basis (u : Fin dim) : star (basis u) = if u.val = 0 then 1 else -basis u
  /-- Basis multiplication closes up to sign under bitwise XOR of indices. -/
  basis_mul (u v : Fin dim) :
    ∃ (huv : u.val ^^^ v.val < dim),
      basis u * basis v = basis ⟨u.val ^^^ v.val, huv⟩ ∨
        basis u * basis v = -basis ⟨u.val ^^^ v.val, huv⟩
  /-- `star x * x = ‖x‖ ^ 2 • 1` for all `x : 𝔽`. -/
  star_mul_self_eq_smul (x : 𝔽) : star x * x = (‖x‖ ^ 2) • (1 : 𝔽)

private lemma real_singleton_apply (i : Fin 1) :
    (OrthonormalBasis.singleton (Fin 1) ℝ) i = 1 :=
  OrthonormalBasis.singleton_apply i

/-- Canonical `DysonDivisionAlgebra` structure on `ℝ` (`β = 1`). -/
noncomputable instance instDysonDivisionAlgebraReal : DysonDivisionAlgebra ℝ where
  __ := (inferInstance : NormedDivisionRing ℝ)
  __ := (inferInstance : StarRing ℝ)
  __ := (inferInstance : Algebra ℝ ℝ)
  __ := (inferInstance : StarModule ℝ ℝ)
  __ := (inferInstance : InnerProductSpace ℝ ℝ)
  dim := 1
  dim_cases := Or.inl rfl
  basis := OrthonormalBasis.singleton (Fin 1) ℝ
  basis_zero := OrthonormalBasis.singleton_apply (0 : Fin 1)
  star_basis u := by
    fin_cases u
    change star ((OrthonormalBasis.singleton (Fin 1) ℝ) 0) = 1
    rw [real_singleton_apply, star_one]
  basis_mul u v := by
    fin_cases u; fin_cases v
    refine ⟨by decide, Or.inl ?_⟩
    change (OrthonormalBasis.singleton (Fin 1) ℝ) 0 *
        (OrthonormalBasis.singleton (Fin 1) ℝ) 0 =
      (OrthonormalBasis.singleton (Fin 1) ℝ) 0
    rw [real_singleton_apply, mul_one]
  star_mul_self_eq_smul x := by simp [sq]

/-- Canonical `DysonDivisionAlgebra` structure on `ℂ` (`β = 2`). -/
noncomputable instance instDysonDivisionAlgebraComplex : DysonDivisionAlgebra ℂ where
  __ := (inferInstance : NormedDivisionRing ℂ)
  __ := (inferInstance : StarRing ℂ)
  __ := (inferInstance : Algebra ℝ ℂ)
  __ := (inferInstance : StarModule ℝ ℂ)
  __ := (inferInstance : InnerProductSpace ℝ ℂ)
  dim := 2
  dim_cases := Or.inr (Or.inl rfl)
  basis := Complex.orthonormalBasisOneI
  basis_zero := by simp
  star_basis u := by fin_cases u <;> simp
  basis_mul u v := by
    fin_cases u <;> fin_cases v <;> refine ⟨by decide, ?_⟩ <;>
      solve | (left; simp) | (right; simp)
  star_mul_self_eq_smul z := by
    simpa [Algebra.smul_def] using Complex.conj_mul' z

/-- Canonical `DysonDivisionAlgebra` structure on Hamilton's quaternions `ℍ` (`β = 4`). -/
noncomputable instance instDysonDivisionAlgebraQuaternion : DysonDivisionAlgebra ℍ where
  __ := (inferInstance : NormedDivisionRing ℍ)
  __ := (inferInstance : StarRing ℍ)
  __ := (inferInstance : Algebra ℝ ℍ)
  __ := (inferInstance : StarModule ℝ ℍ)
  __ := (inferInstance : InnerProductSpace ℝ ℍ)
  dim := 4
  dim_cases := Or.inr (Or.inr rfl)
  basis := Quaternion.orthonormalBasisOneIJK
  basis_zero := by simp
  star_basis u := by fin_cases u <;> ext <;> simp
  basis_mul u v := by
    fin_cases u <;> fin_cases v <;> refine ⟨by decide, ?_⟩ <;>
      solve | (left; ext <;> simp) | (right; ext <;> simp)
  star_mul_self_eq_smul q := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, sq,
      ← Quaternion.coe_mul_eq_smul, mul_one]

/-- The real dimension `β ∈ {1, 2, 4}` of a Dyson division algebra `𝔽`. -/
def dysonDim (𝔽 : Type*) [DysonDivisionAlgebra 𝔽] : ℕ := DysonDivisionAlgebra.dim (𝔽 := 𝔽)

theorem dysonDim_def (𝔽 : Type*) [DysonDivisionAlgebra 𝔽] :
    dysonDim 𝔽 = DysonDivisionAlgebra.dim (𝔽 := 𝔽) := rfl

@[simp, grind =] theorem dysonDim_real : dysonDim ℝ = 1 := rfl

@[simp, grind =] theorem dysonDim_complex : dysonDim ℂ = 2 := rfl

@[simp, grind =] theorem dysonDim_quaternion : dysonDim ℍ = 4 := rfl

/-- The real dimension of a Dyson division algebra is `1`, `2`, or `4`. -/
theorem dysonDim_cases (𝔽 : Type*) [DysonDivisionAlgebra 𝔽] :
    dysonDim 𝔽 = 1 ∨ dysonDim 𝔽 = 2 ∨ dysonDim 𝔽 = 4 := DysonDivisionAlgebra.dim_cases

/-- The real dimension of a Dyson division algebra is strictly positive. -/
theorem dysonDim_pos (𝔽 : Type*) [DysonDivisionAlgebra 𝔽] : 0 < dysonDim 𝔽 := by
  rcases dysonDim_cases 𝔽 with h | h | h <;> omega

/-- `dysonDim 𝔽` is nonzero, enabling `0 : Fin (dysonDim 𝔽)`. -/
instance instNeZeroDysonDim (𝔽 : Type*) [DysonDivisionAlgebra 𝔽] : NeZero (dysonDim 𝔽) :=
  ⟨(dysonDim_pos 𝔽).ne'⟩

/-- The canonical real orthonormal basis `(e_u)_{u = 0}^{β - 1}` of `𝔽`. -/
noncomputable def dysonBasis {𝔽 : Type*} [DysonDivisionAlgebra 𝔽] :
    OrthonormalBasis (Fin (dysonDim 𝔽)) ℝ 𝔽 := DysonDivisionAlgebra.basis

theorem dysonBasis_def {𝔽 : Type*} [DysonDivisionAlgebra 𝔽] :
    (dysonBasis : OrthonormalBasis (Fin (dysonDim 𝔽)) ℝ 𝔽) = DysonDivisionAlgebra.basis := rfl

@[simp] theorem dysonBasis_zero {𝔽 : Type*} [DysonDivisionAlgebra 𝔽] :
    dysonBasis (0 : Fin (dysonDim 𝔽)) = 1 := DysonDivisionAlgebra.basis_zero

/-- Involution on the canonical basis: `star (dysonBasis u) = 1` if `u = 0`, else
`-dysonBasis u`. -/
theorem star_dysonBasis {𝔽 : Type*} [DysonDivisionAlgebra 𝔽] (u : Fin (dysonDim 𝔽)) :
    star (dysonBasis u) = if u = 0 then 1 else -dysonBasis u := by
  have h : star (DysonDivisionAlgebra.basis (𝔽 := 𝔽) u) =
      if u.val = 0 then 1 else -DysonDivisionAlgebra.basis (𝔽 := 𝔽) u :=
    DysonDivisionAlgebra.star_basis (𝔽 := 𝔽) u
  change star (DysonDivisionAlgebra.basis (𝔽 := 𝔽) u) =
    if u = 0 then 1 else -DysonDivisionAlgebra.basis (𝔽 := 𝔽) u
  rw [h]
  by_cases hu : u = 0
  · simp [hu]
  · simp [hu]

/-- Multiplication of canonical basis vectors closes up to sign under bitwise XOR. -/
theorem dysonBasis_mul {𝔽 : Type*} [DysonDivisionAlgebra 𝔽] (u v : Fin (dysonDim 𝔽)) :
    ∃ (huv : u.val ^^^ v.val < dysonDim 𝔽),
      dysonBasis u * dysonBasis v = dysonBasis ⟨u.val ^^^ v.val, huv⟩ ∨
        dysonBasis u * dysonBasis v = -dysonBasis ⟨u.val ^^^ v.val, huv⟩ :=
  DysonDivisionAlgebra.basis_mul (𝔽 := 𝔽) u v

theorem dysonBasis_real_apply (u : Fin 1) : dysonBasis (𝔽 := ℝ) u = 1 :=
  OrthonormalBasis.singleton_apply u

theorem dysonBasis_complex_apply (u : Fin 2) :
    dysonBasis (𝔽 := ℂ) u = Complex.orthonormalBasisOneI u := rfl

theorem dysonBasis_quaternion_apply (u : Fin 4) :
    dysonBasis (𝔽 := ℍ) u = Quaternion.orthonormalBasisOneIJK u := rfl

end DysonDivisionAlgebra

section RealPart

variable {𝔽 : Type*} [DysonDivisionAlgebra 𝔽]

/-- The real-part continuous `ℝ`-linear functional `x ↦ ⟪(1 : 𝔽), x⟫_ℝ` on a Dyson division
algebra. -/
noncomputable def dysonReCLM : 𝔽 →L[ℝ] ℝ := innerSL ℝ (1 : 𝔽)

/-- The real-part `ℝ`-linear functional `x ↦ ⟪(1 : 𝔽), x⟫_ℝ` on a Dyson division algebra. -/
noncomputable def dysonRe : 𝔽 →ₗ[ℝ] ℝ := dysonReCLM.toLinearMap

theorem dysonRe_def (x : 𝔽) : dysonRe x = ⟪(1 : 𝔽), x⟫_ℝ := rfl

@[simp, grind =] theorem dysonReCLM_apply (x : 𝔽) : dysonReCLM x = dysonRe x := rfl

@[continuity, fun_prop]
theorem continuous_dysonRe : Continuous (dysonRe : 𝔽 → ℝ) := dysonReCLM.continuous

theorem dysonRe_eq_inner_right (x : 𝔽) : dysonRe x = ⟪x, (1 : 𝔽)⟫_ℝ :=
  (real_inner_comm (1 : 𝔽) x).symm ▸ rfl

@[simp, grind =] theorem dysonRe_real (x : ℝ) : dysonRe x = x := by simp [dysonRe_def]

@[simp, grind =] theorem dysonRe_complex (z : ℂ) : dysonRe z = z.re := by
  simp [dysonRe_def, Complex.inner]

@[simp, grind =] theorem dysonRe_quaternion (q : ℍ) : dysonRe q = q.re := by
  rw [dysonRe_eq_inner_right, Quaternion.inner_def, star_one, mul_one]

/-- The real part coincides with the zeroth coordinate in the canonical orthonormal basis. -/
theorem dysonRe_eq_repr_zero (x : 𝔽) : dysonRe x = dysonBasis.repr x 0 := by
  rw [dysonBasis.repr_apply_apply, dysonBasis_zero, dysonRe_def]

@[simp]
theorem dysonRe_dysonBasis (u : Fin (dysonDim 𝔽)) :
    dysonRe (dysonBasis u) = if u = 0 then 1 else 0 := by
  rw [dysonRe_eq_repr_zero, dysonBasis.repr_self]
  by_cases hu : u = 0
  · subst hu; simp
  · simp [hu, Ne.symm hu]

@[simp]
theorem dysonRe_one : dysonRe (1 : 𝔽) = 1 := by
  rw [dysonRe_def, real_inner_self_eq_norm_sq, norm_one, one_pow]

@[simp]
theorem dysonRe_algebraMap (r : ℝ) : dysonRe (algebraMap ℝ 𝔽 r) = r := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, dysonRe_one, smul_eq_mul, mul_one]

/-- Cauchy-Schwarz norm bound `|dysonRe x| ≤ ‖x‖`. -/
theorem abs_dysonRe_le_norm (x : 𝔽) : |dysonRe x| ≤ ‖x‖ := by
  simpa [dysonRe_def, norm_one, one_mul] using abs_real_inner_le_norm (1 : 𝔽) x

/-- Basis expansion of an element of `𝔽` in `dysonBasis`. -/
theorem eq_sum_repr_smul_dysonBasis (x : 𝔽) :
    x = ∑ u : Fin (dysonDim 𝔽), dysonBasis.repr x u • dysonBasis u :=
  (dysonBasis.sum_repr x).symm

/-- `star` preserves `dysonRe`. -/
@[simp]
theorem dysonRe_star (x : 𝔽) : dysonRe (star x) = dysonRe x := by
  have hx := eq_sum_repr_smul_dysonBasis x
  calc
    dysonRe (star x)
        = dysonRe (star (∑ u, dysonBasis.repr x u • dysonBasis u)) := by nth_rw 1 [hx]
    _ = ∑ u, dysonBasis.repr x u * dysonRe (star (dysonBasis u)) := by
          simp [star_sum, star_smul, map_sum, map_smul, smul_eq_mul]
    _ = ∑ u, dysonBasis.repr x u * dysonRe (dysonBasis u) := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [star_dysonBasis]
          split_ifs with hu <;> simp [hu]
    _ = dysonRe x := by
          nth_rw 2 [hx]
          simp [map_sum, map_smul, smul_eq_mul]

private lemma dysonRe_dysonBasis_mul_of_ne {u v : Fin (dysonDim 𝔽)} (huv : u ≠ v) :
    dysonRe (dysonBasis u * dysonBasis v) = 0 := by
  have hne : u.val ^^^ v.val ≠ 0 := fun h0 ↦ huv (Fin.ext (xor_eq_zero_iff.mp h0))
  obtain ⟨hlt, hmul⟩ := dysonBasis_mul u v
  have hd : dysonRe (dysonBasis ⟨u.val ^^^ v.val, hlt⟩) = 0 := by
    rw [dysonRe_dysonBasis]; simp [Fin.ext_iff, hne]
  rcases hmul with hmul | hmul <;> simp [hmul, hd]

/-- The real-part functional is tracial: `dysonRe (x * y) = dysonRe (y * x)`. -/
theorem dysonRe_mul_comm (x y : 𝔽) : dysonRe (x * y) = dysonRe (y * x) := by
  have hx := eq_sum_repr_smul_dysonBasis x
  have hy := eq_sum_repr_smul_dysonBasis y
  have hbasis (u v : Fin (dysonDim 𝔽)) :
      dysonRe (dysonBasis u * dysonBasis v) = dysonRe (dysonBasis v * dysonBasis u) := by
    by_cases huv : u = v
    · subst huv; rfl
    · rw [dysonRe_dysonBasis_mul_of_ne huv, dysonRe_dysonBasis_mul_of_ne (Ne.symm huv)]
  conv_lhs => rw [hx, hy]
  conv_rhs => rw [hx, hy]
  simp only [Finset.sum_mul, Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  rw [hbasis u v]; ring

/-- Involution is isometric on any Dyson division algebra. -/
@[simp]
theorem norm_star_eq (x : 𝔽) : ‖star x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hnorm_smul : ‖(‖x‖ ^ 2) • (1 : 𝔽)‖ = ‖x‖ ^ 2 := by
    rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg (sq_nonneg _)]
  have hmul : ‖star x‖ * ‖x‖ = ‖x‖ * ‖x‖ := by
    rw [← norm_mul, DysonDivisionAlgebra.star_mul_self_eq_smul, hnorm_smul, sq]
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hx) hmul

/-- `star x * x` equals the real scalar `‖x‖ ^ 2` embedded into `𝔽`. -/
theorem star_mul_self_eq_algebraMap (x : 𝔽) : star x * x = algebraMap ℝ 𝔽 (‖x‖ ^ 2) := by
  rw [DysonDivisionAlgebra.star_mul_self_eq_smul, Algebra.algebraMap_eq_smul_one]

/-- `x * star x` equals the real scalar `‖x‖ ^ 2` embedded into `𝔽`. -/
theorem mul_star_self_eq_algebraMap (x : 𝔽) : x * star x = algebraMap ℝ 𝔽 (‖x‖ ^ 2) := by
  have h := star_mul_self_eq_algebraMap (star x)
  rwa [star_star, norm_star_eq] at h

/-- Parseval's identity for the squared norm in `dysonBasis`. -/
theorem norm_sq_eq_sum_sq_repr (x : 𝔽) :
    ‖x‖ ^ 2 = ∑ u : Fin (dysonDim 𝔽), dysonBasis.repr x u ^ 2 := by
  have h := (dysonBasis.repr.inner_map_map x x).symm
  rw [real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct] at h
  rw [h]; simp [dotProduct, sq]

/-- Parseval's identity for the real inner product in `dysonBasis`. -/
theorem inner_eq_sum_repr_mul_repr (x y : 𝔽) :
    ⟪x, y⟫_ℝ = ∑ u : Fin (dysonDim 𝔽), dysonBasis.repr x u * dysonBasis.repr y u := by
  have h := (dysonBasis.repr.inner_map_map x y).symm
  rw [h, EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]

/-- The real part of `x * star y` equals the real inner product `⟪x, y⟫_ℝ`. -/
theorem dysonRe_mul_star (x y : 𝔽) : dysonRe (x * star y) = ⟪x, y⟫_ℝ := by
  have hx := eq_sum_repr_smul_dysonBasis x
  have hy := eq_sum_repr_smul_dysonBasis y
  have hbasis (u v : Fin (dysonDim 𝔽)) :
      dysonRe (dysonBasis u * star (dysonBasis v)) = if u = v then 1 else 0 := by
    by_cases huv : u = v
    · subst huv
      rw [dysonRe_mul_comm, star_mul_self_eq_algebraMap, dysonRe_algebraMap,
        dysonBasis.orthonormal.1 u, one_pow]; simp
    · rw [star_dysonBasis]
      split_ifs with hv
      · subst hv; rw [mul_one, dysonRe_dysonBasis]; simp [huv]
      · simp [mul_neg, dysonRe_dysonBasis_mul_of_ne huv]
  conv_lhs => rw [hx, hy]
  simp only [star_sum, star_smul, star_trivial, Finset.sum_mul, Finset.mul_sum,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_sum, map_smul, smul_eq_mul]
  simp [hbasis, mul_comm, inner_eq_sum_repr_mul_repr]

/-- Real part of `star x * x` equals `‖x‖ ^ 2`. -/
theorem dysonRe_star_mul_self (x : 𝔽) : dysonRe (star x * x) = ‖x‖ ^ 2 := by
  rw [star_mul_self_eq_algebraMap, dysonRe_algebraMap]

/-- Real part of `x * star x` equals `‖x‖ ^ 2`. -/
theorem dysonRe_mul_star_self (x : 𝔽) : dysonRe (x * star x) = ‖x‖ ^ 2 := by
  rw [mul_star_self_eq_algebraMap, dysonRe_algebraMap]

end RealPart

section OrderedProducts

/-- Noncommutative ordered product of a list in a monoid. -/
def orderedProd {R : Type*} [Monoid R] (l : List R) : R := l.prod

theorem orderedProd_def {R : Type*} [Monoid R] (l : List R) : orderedProd l = l.prod := rfl

@[simp, grind =] theorem orderedProd_nil {R : Type*} [Monoid R] :
    orderedProd ([] : List R) = 1 := List.prod_nil

@[simp, grind =] theorem orderedProd_cons {R : Type*} [Monoid R] (x : R) (l : List R) :
    orderedProd (x :: l) = x * orderedProd l := List.prod_cons

@[simp, grind =] theorem orderedProd_append {R : Type*} [Monoid R] (l₁ l₂ : List R) :
    orderedProd (l₁ ++ l₂) = orderedProd l₁ * orderedProd l₂ := List.prod_append

@[grind =] theorem orderedProd_singleton {R : Type*} [Monoid R] (x : R) :
    orderedProd [x] = x := List.prod_singleton

/-- Reversing the star-product of a list reverses the list and conjugates each entry. -/
theorem star_list_prod {R : Type*} [Monoid R] [StarMul R] (l : List R) :
    star l.prod = (l.reverse.map star).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.reverse_cons, star_mul, ih]

/-- Multiplicativity of the norm on ordered list products in a normed division ring. -/
theorem norm_list_prod {R : Type*} [NormedDivisionRing R] (l : List R) :
    ‖l.prod‖ = (l.map norm).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [norm_mul, ih]

variable {𝔽 : Type*} [DysonDivisionAlgebra 𝔽]

/-- Norm bound on `dysonRe` of an ordered list product. -/
theorem abs_dysonRe_list_prod_le (l : List 𝔽) : |dysonRe l.prod| ≤ (l.map norm).prod := by
  simpa [norm_list_prod] using abs_dysonRe_le_norm l.prod

/-- Central real norm-squared factor `star z * z` pulls out of an associative product. -/
theorem mul_star_mul_self_mul (a z b : 𝔽) : a * (star z * z) * b = ‖z‖ ^ 2 • (a * b) := by
  rw [star_mul_self_eq_algebraMap, Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm,
    mul_one, Algebra.smul_mul_assoc]

/-- Central real norm-squared factor `z * star z` pulls out of an associative product. -/
theorem mul_mul_star_self_mul (a z b : 𝔽) : a * (z * star z) * b = ‖z‖ ^ 2 • (a * b) := by
  rw [mul_star_self_eq_algebraMap, Algebra.algebraMap_eq_smul_one, Algebra.mul_smul_comm,
    mul_one, Algebra.smul_mul_assoc]

/-- A real scalar embedded via `algebraMap ℝ 𝔽` pulls out of an ordered list product. -/
theorem list_prod_append_algebraMap (l₁ l₂ : List 𝔽) (c : ℝ) :
    (l₁ ++ algebraMap ℝ 𝔽 c :: l₂).prod = c • (l₁ ++ l₂).prod := by
  rw [List.prod_append, List.prod_cons, List.prod_append, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, Algebra.mul_smul_comm]

/-- Any sublist whose ordered product is a real scalar pulls out of the surrounding product. -/
theorem list_prod_append_sublist_algebraMap (l₁ t l₂ : List 𝔽) {c : ℝ}
    (ht : t.prod = algebraMap ℝ 𝔽 c) :
    (l₁ ++ t ++ l₂).prod = c • (l₁ ++ l₂).prod := by
  rw [List.append_assoc, List.prod_append, List.prod_append, ht, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, Algebra.mul_smul_comm, ← List.prod_append]

/-- Adjacent pair `star z, z` inside an ordered product collapses to `‖z‖ ^ 2`. -/
theorem list_prod_append_star_mul_self (l₁ l₂ : List 𝔽) (z : 𝔽) :
    (l₁ ++ star z :: z :: l₂).prod = ‖z‖ ^ 2 • (l₁ ++ l₂).prod := by
  have h : ([star z, z] : List 𝔽).prod = algebraMap ℝ 𝔽 (‖z‖ ^ 2) := by
    simp [star_mul_self_eq_algebraMap]
  simpa [List.append_assoc] using list_prod_append_sublist_algebraMap l₁ [star z, z] l₂ h

/-- Adjacent pair `z, star z` inside an ordered product collapses to `‖z‖ ^ 2`. -/
theorem list_prod_append_mul_star_self (l₁ l₂ : List 𝔽) (z : 𝔽) :
    (l₁ ++ z :: star z :: l₂).prod = ‖z‖ ^ 2 • (l₁ ++ l₂).prod := by
  have h : ([z, star z] : List 𝔽).prod = algebraMap ℝ 𝔽 (‖z‖ ^ 2) := by
    simp [mul_star_self_eq_algebraMap]
  simpa [List.append_assoc] using list_prod_append_sublist_algebraMap l₁ [z, star z] l₂ h

/-- Cyclic invariance of `dysonRe` under splitting and swapping a list product. -/
theorem dysonRe_prod_rotate (l₁ l₂ : List 𝔽) :
    dysonRe (l₁ ++ l₂).prod = dysonRe (l₂ ++ l₁).prod := by
  rw [List.prod_append, List.prod_append, dysonRe_mul_comm]

/-- Cyclic invariance of `dysonRe` under moving the head element to the end. -/
theorem dysonRe_prod_rotate_cons (x : 𝔽) (l : List 𝔽) :
    dysonRe (x :: l).prod = dysonRe (l ++ [x]).prod := dysonRe_prod_rotate [x] l

/-- `dysonRe` of an ordered product is invariant under `List.rotate`. -/
theorem dysonRe_list_rotate (l : List 𝔽) (k : ℕ) :
    dysonRe (l.rotate k).prod = dysonRe l.prod := by
  rw [List.rotate_eq_drop_append_take_mod, dysonRe_prod_rotate, List.take_append_drop]

/-- `dysonRe` of an `ofFn` product is invariant under cyclic index shifts. -/
theorem dysonRe_ofFn_prod_shift {n : ℕ} (hn : 0 < n) (f : Fin n → 𝔽) (s : ℕ) :
    dysonRe (List.ofFn fun k : Fin n ↦ f ⟨(k.val + s) % n, Nat.mod_lt _ hn⟩).prod =
      dysonRe (List.ofFn f).prod := by
  have hrot : (List.ofFn f).rotate s =
      List.ofFn fun k : Fin n ↦ f ⟨(k.val + s) % n, Nat.mod_lt _ hn⟩ := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      rw [List.getElem_rotate, List.getElem_ofFn, List.getElem_ofFn]
      simp [List.length_ofFn]
  rw [← hrot, dysonRe_list_rotate]

/-- Reversing a list and conjugating its factors leaves `dysonRe` of its product unchanged. -/
theorem dysonRe_prod_reverse_star (l : List 𝔽) :
    dysonRe (l.reverse.map star).prod = dysonRe l.prod := by
  rw [← star_list_prod, dysonRe_star]

/-- Real-part collapse of an adjacent `star z, z` pair inside an ordered product. -/
theorem dysonRe_prod_erase_star_self (l₁ l₂ : List 𝔽) (z : 𝔽) :
    dysonRe (l₁ ++ star z :: z :: l₂).prod = ‖z‖ ^ 2 * dysonRe (l₁ ++ l₂).prod := by
  rw [list_prod_append_star_mul_self, map_smul, smul_eq_mul]

/-- Real-part collapse of an adjacent `z, star z` pair inside an ordered product. -/
theorem dysonRe_prod_erase_self_star (l₁ l₂ : List 𝔽) (z : 𝔽) :
    dysonRe (l₁ ++ z :: star z :: l₂).prod = ‖z‖ ^ 2 * dysonRe (l₁ ++ l₂).prod := by
  rw [list_prod_append_mul_star_self, map_smul, smul_eq_mul]

/-- Cyclic-boundary collapse of `z` at the start and `star z` at the end under `dysonRe`. -/
theorem dysonRe_prod_cons_append_star (z : 𝔽) (mid : List 𝔽) :
    dysonRe (z :: (mid ++ [star z])).prod = ‖z‖ ^ 2 * dysonRe mid.prod := by
  have hrot : dysonRe (z :: (mid ++ [star z])).prod = dysonRe (mid ++ [star z, z]).prod := by
    simpa [List.append_assoc] using dysonRe_prod_rotate [z] (mid ++ [star z])
  rw [hrot]; simpa using dysonRe_prod_erase_star_self mid [] z

/-- Cyclic-boundary collapse of `star z` at the start and `z` at the end under `dysonRe`. -/
theorem dysonRe_prod_star_cons_append (z : 𝔽) (mid : List 𝔽) :
    dysonRe (star z :: (mid ++ [z])).prod = ‖z‖ ^ 2 * dysonRe mid.prod := by
  have hrot : dysonRe (star z :: (mid ++ [z])).prod = dysonRe (mid ++ [z, star z]).prod := by
    simpa [List.append_assoc] using dysonRe_prod_rotate [star z] (mid ++ [z])
  rw [hrot]; simpa using dysonRe_prod_erase_self_star mid [] z

/-- Reversing the edge traversal of an alternating `2 * r`-cycle preserves `dysonRe`. -/
theorem dysonRe_alternating_reverse (r : ℕ) (z : Fin (2 * r) → 𝔽) :
    dysonRe (List.ofFn fun k : Fin (2 * r) ↦
      if k.val % 2 = 0 then star (z ⟨2 * r - 1 - k.val, by omega⟩)
      else z ⟨2 * r - 1 - k.val, by omega⟩).prod =
    dysonRe (List.ofFn fun k : Fin (2 * r) ↦
      if k.val % 2 = 0 then star (z k) else z k).prod := by
  let l : List 𝔽 := List.ofFn fun k : Fin (2 * r) ↦ if k.val % 2 = 0 then star (z k) else z k
  have hlist :
      (List.ofFn fun k : Fin (2 * r) ↦
        if k.val % 2 = 0 then star (z ⟨2 * r - 1 - k.val, by omega⟩)
        else z ⟨2 * r - 1 - k.val, by omega⟩) = l.reverse.map star := by
    apply List.ext_getElem
    · simp [l]
    · intro k hk1 hk2
      rw [List.getElem_ofFn, List.getElem_map, List.getElem_reverse]
      have hlen : l.length = 2 * r := by simp [l]
      have hk : k < 2 * r := by simpa using hk1
      have hidx : l.length - 1 - k = 2 * r - 1 - k := by omega
      simp_rw [hidx]
      rw [List.getElem_ofFn]
      by_cases hkpar : k % 2 = 0
      · have hrevpar : (2 * r - 1 - k) % 2 ≠ 0 := by omega
        simp [hkpar, hrevpar]
      · have hrevpar : (2 * r - 1 - k) % 2 = 0 := by omega
        simp [hkpar, hrevpar, star_star]
  rw [hlist]; exact dysonRe_prod_reverse_star l

end OrderedProducts

section TraceWalkExpansion

/-- Normalized Wishart matrix `L⁻¹ • (Bᴴ * B)` over a star-`ℝ`-algebra. -/
noncomputable def wishartMatrix {m n 𝔽 : Type*} [Fintype m] [Ring 𝔽] [StarRing 𝔽] [Algebra ℝ 𝔽]
    (L : ℝ) (B : Matrix m n 𝔽) : Matrix n n 𝔽 := L⁻¹ • (Bᴴ * B)

theorem wishartMatrix_def {m n 𝔽 : Type*} [Fintype m] [Ring 𝔽] [StarRing 𝔽] [Algebra ℝ 𝔽]
    (L : ℝ) (B : Matrix m n 𝔽) : wishartMatrix L B = L⁻¹ • (Bᴴ * B) := rfl

@[simp, grind =]
theorem wishartMatrix_apply {m n 𝔽 : Type*} [Fintype m] [Ring 𝔽] [StarRing 𝔽] [Algebra ℝ 𝔽]
    (L : ℝ) (B : Matrix m n 𝔽) (i j : n) :
    wishartMatrix L B i j = L⁻¹ • ∑ a : m, star (B a i) * B a j := by
  simp [wishartMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- Scaling extraction for the trace of the `p`-th power of a normalized Wishart matrix. -/
theorem wishartMatrix_pow_trace {m n 𝔽 : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Ring 𝔽] [StarRing 𝔽] [Algebra ℝ 𝔽] (L : ℝ) (B : Matrix m n 𝔽) (p : ℕ) :
    (wishartMatrix L B ^ p).trace = L⁻¹ ^ p • ((Bᴴ * B) ^ p).trace := by
  rw [wishartMatrix_def, smul_pow, Matrix.trace_smul]

/-- Scaling extraction for `dysonRe` of the `p`-th power trace of a normalized Wishart matrix. -/
theorem dysonRe_wishartMatrix_pow_trace {m n 𝔽 : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [DysonDivisionAlgebra 𝔽] (L : ℝ) (B : Matrix m n 𝔽) (p : ℕ) :
    dysonRe (wishartMatrix L B ^ p).trace = L⁻¹ ^ p * dysonRe ((Bᴴ * B) ^ p).trace := by
  rw [wishartMatrix_pow_trace, map_smul, smul_eq_mul]

/-- Distributivity of noncommutative ordered products over finite sums. -/
theorem list_ofFn_prod_sum {p : ℕ} {m R : Type*} [Fintype m] [Semiring R]
    (F : Fin p → m → R) :
    (List.ofFn fun t : Fin p ↦ ∑ a : m, F t a).prod =
      ∑ a : Fin p → m, (List.ofFn fun t : Fin p ↦ F t (a t)).prod := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, Finset.sum_mul_sum,
      ← (Fin.consEquiv (fun _ : Fin (p + 1) ↦ m)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₀ _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [List.ofFn_succ, List.prod_cons]
    simp [Fin.consEquiv]

private lemma list_ofFn_prod_smul {n : ℕ} {𝔽 : Type*} [DysonDivisionAlgebra 𝔽]
    (c : Fin n → ℝ) (x : Fin n → 𝔽) :
    (List.ofFn fun k : Fin n ↦ c k • x k).prod =
      (∏ k : Fin n, c k) • (List.ofFn x).prod := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, ih, Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons,
      smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]

/-- Expanding `dysonRe` of a signed `ofFn` product in `dysonBasis`. -/
theorem dysonRe_signed_ofFn_prod_eq_sum {𝔽 : Type*} [DysonDivisionAlgebra 𝔽] {n : ℕ}
    (z : Fin n → 𝔽) (s : Fin n → Bool) :
    dysonRe (List.ofFn fun k : Fin n ↦ if s k then star (z k) else z k).prod =
      ∑ u : Fin n → Fin (dysonDim 𝔽),
        (∏ k : Fin n, dysonBasis.repr (z k) (u k)) *
          dysonRe (List.ofFn fun k : Fin n ↦
            if s k then star (dysonBasis (u k)) else dysonBasis (u k)).prod := by
  have hexp (k : Fin n) :
      (if s k then star (z k) else z k) =
        ∑ v : Fin (dysonDim 𝔽), dysonBasis.repr (z k) v •
          (if s k then star (dysonBasis v) else dysonBasis v) := by
    have hz := eq_sum_repr_smul_dysonBasis (z k)
    by_cases hs : s k
    · simp only [hs, ↓reduceIte]
      conv_lhs => rw [hz]
      simp [star_sum, star_smul]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]; exact hz
  simp_rw [hexp, list_ofFn_prod_sum, list_ofFn_prod_smul, map_sum, map_smul, smul_eq_mul]

private theorem matrix_pow_succ_apply {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (A : Matrix n n R) (k : ℕ) (i j : n) :
    (A ^ (k + 1)) i j =
      ∑ c : Fin k → n,
        (List.ofFn fun t : Fin (k + 1) ↦
          A (Fin.cons (α := fun _ ↦ n) i c t) (Fin.snoc (α := fun _ ↦ n) c j t)).prod := by
  induction k generalizing j with
  | zero => simp [pow_one, Fin.snoc]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, Finset.sum_mul]
    trans ∑ p : n × (Fin k → n),
        (List.ofFn fun t : Fin (k + 1) ↦
          A (Fin.cons (α := fun _ ↦ n) i p.2 t)
            (Fin.snoc (α := fun _ ↦ n) p.2 p.1 t)).prod * A p.1 j
    · rw [Fintype.sum_prod_type]
    apply Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (k + 1) ↦ n))
    intro ⟨m, c⟩
    conv_rhs => rw [List.ofFn_succ', List.prod_concat]
    congr 1
    · congr 1
      apply List.ofFn_inj.mpr
      ext t
      refine Fin.cases (motive := fun t : Fin (k + 1) ↦
          A (Fin.cons (α := fun _ ↦ n) i c t) (Fin.snoc (α := fun _ ↦ n) c m t) =
            A (Fin.cons (α := fun _ ↦ n) i ((Fin.snocEquiv (fun _ ↦ n)) (m, c)) t.castSucc)
              (Fin.snoc (α := fun _ ↦ n) ((Fin.snocEquiv (fun _ ↦ n)) (m, c)) j t.castSucc))
        (by simp [Fin.snocEquiv])
        (fun s ↦ by
          rw [Fin.snoc_castSucc]
          simp [Fin.snocEquiv, Fin.castSucc_succ]) t
    · simp [Fin.snocEquiv, Fin.cons_last]

/-- Noncommutative walk expansion for the trace of a positive matrix power `A ^ p`. -/
theorem trace_pow_eq_sum_list_prod {n R : Type*} [Fintype n] [DecidableEq n] [Ring R]
    (A : Matrix n n R) {p : ℕ} (hp : 0 < p) :
    (A ^ p).trace =
      ∑ b : Fin p → n,
        (List.ofFn fun t : Fin p ↦
          A (b t) (b ⟨(t.val + 1) % p, Nat.mod_lt _ hp⟩)).prod := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  have hdiag (i : n) : (A ^ k.succ).diag i =
      ∑ c : Fin k → n,
        (List.ofFn fun t : Fin (k + 1) ↦
          A (Fin.cons (α := fun _ ↦ n) i c t) (Fin.snoc (α := fun _ ↦ n) c i t)).prod :=
    matrix_pow_succ_apply A k i i
  simp_rw [Matrix.trace, hdiag]
  rw [← (Fin.consEquiv (fun _ : Fin (k + 1) ↦ n)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  congr 1
  apply List.ofFn_inj.mpr
  ext t
  simp only [Fin.consEquiv_apply]
  congr 1
  refine Fin.lastCases (motive := fun t : Fin (k + 1) ↦
      Fin.snoc (α := fun _ ↦ n) c i t =
        Fin.cons (α := fun _ ↦ n) i c ⟨(t.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩)
    (by simp [Fin.snoc_last])
    (fun s ↦ by
      have hmod : (s.val + 1) % (k + 1) = s.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hidx : (⟨(s.castSucc.val + 1) % (k + 1), Nat.mod_lt _ (Nat.succ_pos k)⟩ :
          Fin (k + 1)) = s.succ := by ext; simp [hmod]
      rw [hidx]
      simp [Fin.snoc_castSucc, Fin.cons_succ]) t

/-- Noncommutative bipartite walk expansion of `((Bᴴ * B) ^ p).trace` over any star-ring. -/
theorem trace_conjTranspose_mul_self_pow {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Ring R] [StarRing R] (B : Matrix m n R) {p : ℕ} (hp : 0 < p) :
    ((Bᴴ * B) ^ p).trace =
      ∑ a : Fin p → m, ∑ b : Fin p → n,
        (List.ofFn fun t : Fin p ↦
          star (B (a t) (b t)) * B (a t) (b ⟨(t.val + 1) % p, Nat.mod_lt _ hp⟩)).prod := by
  rw [trace_pow_eq_sum_list_prod (Bᴴ * B) hp]
  have hexp (b : Fin p → n) :
      (List.ofFn fun t : Fin p ↦
        (Bᴴ * B) (b t) (b ⟨(t.val + 1) % p, Nat.mod_lt _ hp⟩)).prod =
      ∑ a : Fin p → m,
        (List.ofFn fun t : Fin p ↦
          star (B (a t) (b t)) * B (a t) (b ⟨(t.val + 1) % p, Nat.mod_lt _ hp⟩)).prod := by
    simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact list_ofFn_prod_sum fun t a ↦
      star (B a (b t)) * B a (b ⟨(t.val + 1) % p, Nat.mod_lt _ hp⟩)
  simp_rw [hexp]
  exact Finset.sum_comm

/-- Noncommutative bipartite walk expansion of `dysonRe ((Bᴴ * B) ^ p).trace`. -/
theorem dysonRe_trace_conjTranspose_mul_self_pow {m n 𝔽 : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [DysonDivisionAlgebra 𝔽] (B : Matrix m n 𝔽) {p : ℕ} (hp : 0 < p) :
    dysonRe ((Bᴴ * B) ^ p).trace =
      ∑ a : Fin p → m, ∑ b : Fin p → n,
        dysonRe (List.ofFn fun t : Fin p ↦
          star (B (a t) (b t)) * B (a t) (b ⟨(t.val + 1) % p, Nat.mod_lt _ hp⟩)).prod := by
  rw [trace_conjTranspose_mul_self_pow B hp]
  simp only [map_sum]

/-- Splitting a `p`-fold product of binary factors `u t * v t` into the alternating `2 * p`-fold
ordered product. -/
theorem list_ofFn_prod_pair_eq_alternating {p : ℕ} {R : Type*} [Monoid R] (u v : Fin p → R) :
    (List.ofFn fun t : Fin p ↦ u t * v t).prod =
      (List.ofFn fun k : Fin (2 * p) ↦
        if k.val % 2 = 0 then u ⟨k.val / 2, by omega⟩ else v ⟨k.val / 2, by omega⟩).prod := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun t ↦ u t.succ) (fun t ↦ v t.succ)]
    let g : Fin (2 * (p + 1)) → R := fun k ↦
      if k.val % 2 = 0 then u ⟨k.val / 2, by omega⟩ else v ⟨k.val / 2, by omega⟩
    have hstep :
        (List.ofFn fun k : Fin (2 * (p + 1)) ↦ g k).prod =
          u 0 * (v 0 * (List.ofFn fun k : Fin (2 * p) ↦ g ⟨k.val + 2, by omega⟩).prod) := by
      rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
      have hg0 : g 0 = u 0 := by simp [g]
      have hg1 : g ⟨(0 : Fin (2 * p + 1)).succ.val, by omega⟩ = v 0 := by
        simp only [g, Fin.val_succ, Fin.val_zero, Nat.zero_add, Nat.one_mod, one_ne_zero,
          ↓reduceIte]
        rfl
      rw [hg0, hg1]
      rfl
    change u 0 * v 0 * _ = (List.ofFn fun k : Fin (2 * (p + 1)) ↦ g k).prod
    rw [hstep, ← mul_assoc]
    congr 1
    apply congrArg List.prod
    apply List.ofFn_inj.mpr
    ext k
    by_cases hk : k.val % 2 = 0
    · have hk2 : (k.val + 2) % 2 = 0 := by omega
      have hdiv : (k.val + 2) / 2 = k.val / 2 + 1 := by omega
      simp [g, hk, hk2, hdiv]
    · have hk2 : (k.val + 2) % 2 ≠ 0 := by omega
      have hdiv : (k.val + 2) / 2 = k.val / 2 + 1 := by omega
      simp [g, hk, hdiv]

/-- Full `2 * p`-step alternating walk expansion of `dysonRe ((Bᴴ * B) ^ p).trace`. -/
theorem dysonRe_trace_conjTranspose_mul_self_pow_walk {m n 𝔽 : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [DysonDivisionAlgebra 𝔽] (B : Matrix m n 𝔽) {p : ℕ} (hp : 0 < p) :
    dysonRe ((Bᴴ * B) ^ p).trace =
      ∑ a : Fin p → m, ∑ b : Fin p → n,
        dysonRe (List.ofFn fun k : Fin (2 * p) ↦
          if k.val % 2 = 0 then star (B (a ⟨k.val / 2, by omega⟩) (b ⟨k.val / 2, by omega⟩))
          else B (a ⟨k.val / 2, by omega⟩)
            (b ⟨(k.val / 2 + 1) % p, Nat.mod_lt _ hp⟩)).prod := by
  rw [dysonRe_trace_conjTranspose_mul_self_pow B hp]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [list_ofFn_prod_pair_eq_alternating
    (fun t : Fin p ↦ star (B (a t) (b t)))
    (fun t : Fin p ↦ B (a t) (b ⟨(t.val + 1) % p, Nat.mod_lt _ hp⟩))]

/-- Full `2 * p`-step alternating walk expansion of `dysonRe (wishartMatrix L B ^ p).trace`. -/
theorem dysonRe_trace_wishartMatrix_pow_walk {m n 𝔽 : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [DysonDivisionAlgebra 𝔽] (L : ℝ) (B : Matrix m n 𝔽) {p : ℕ}
    (hp : 0 < p) :
    dysonRe (wishartMatrix L B ^ p).trace =
      L⁻¹ ^ p * ∑ a : Fin p → m, ∑ b : Fin p → n,
        dysonRe (List.ofFn fun k : Fin (2 * p) ↦
          if k.val % 2 = 0 then star (B (a ⟨k.val / 2, by omega⟩) (b ⟨k.val / 2, by omega⟩))
          else B (a ⟨k.val / 2, by omega⟩)
            (b ⟨(k.val / 2 + 1) % p, Nat.mod_lt _ hp⟩)).prod := by
  rw [dysonRe_wishartMatrix_pow_trace, dysonRe_trace_conjTranspose_mul_self_pow_walk B hp]

end TraceWalkExpansion

section CycleBasisIdentity

/-- Boolean inner-product parity `(σ_0 u_0) ⊕ (σ_1 u_1)` on `ℕ × ℕ`. -/
def dysonCharBit (σ u : ℕ) : Bool :=
  (σ.testBit 0 && u.testBit 0) != (σ.testBit 1 && u.testBit 1)

/-- Signed binary character `(σ, u) ↦ (-1)^{σ_0 u_0 + σ_1 u_1}` on `ℕ × ℕ`, restricting to the
Pontryagin characters of `ℤ/2ℤ` (`β = 2`) and `ℤ/2ℤ × ℤ/2ℤ` (`β = 4`). -/
noncomputable def dysonChar (σ u : ℕ) : ℝ :=
  if dysonCharBit σ u then -1 else 1

private lemma dysonCharBit_xor (σ u v : ℕ) :
    dysonCharBit σ (u ^^^ v) = xor (dysonCharBit σ u) (dysonCharBit σ v) := by
  simp only [dysonCharBit, Nat.testBit_xor]
  cases σ.testBit 0 <;> cases σ.testBit 1 <;>
    cases u.testBit 0 <;> cases u.testBit 1 <;>
    cases v.testBit 0 <;> cases v.testBit 1 <;> rfl

private lemma dysonChar_xor (σ u v : ℕ) :
    dysonChar σ (u ^^^ v) = dysonChar σ u * dysonChar σ v := by
  simp only [dysonChar, dysonCharBit_xor]
  cases dysonCharBit σ u <;> cases dysonCharBit σ v <;> norm_num

private lemma dysonCharBit_eq_arith {σ u : ℕ} (hσ : σ < 4) (hu : u < 4) :
    dysonCharBit σ u =
      decide (((σ % 2) * (u % 2) + (σ / 2 % 2) * (u / 2 % 2)) % 2 = 1) := by
  interval_cases σ <;> interval_cases u <;> decide

private lemma dysonChar_val_eq {σ u : ℕ} (hσ : σ < 4) (hu : u < 4) :
    dysonChar σ u =
      if ((σ % 2) * (u % 2) + (σ / 2 % 2) * (u / 2 % 2)) % 2 = 1 then -1 else 1 := by
  rw [dysonChar, dysonCharBit_eq_arith hσ hu]
  simp

private lemma sum_dysonChar_eq_ite {n : ℕ} (hn : n = 1 ∨ n = 2 ∨ n = 4) (w : Fin n) :
    ∑ σ : Fin n, dysonChar σ.val w.val = if w.val = 0 then (n : ℝ) else 0 := by
  rcases hn with rfl | rfl | rfl
  · fin_cases w; simp (disch := omega) [dysonChar_val_eq]
  · fin_cases w <;> simp (disch := omega) [Fin.sum_univ_two, dysonChar_val_eq]
  · fin_cases w <;> simp (disch := omega) [Fin.sum_univ_four, dysonChar_val_eq]

private lemma sum_dysonChar_right_eq_ite {n : ℕ} (hn : n = 1 ∨ n = 2 ∨ n = 4) (σ : Fin n) :
    ∑ u : Fin n, dysonChar σ.val u.val = if σ.val = 0 then (n : ℝ) else 0 := by
  rcases hn with rfl | rfl | rfl
  · fin_cases σ; simp (disch := omega) [dysonChar_val_eq]
  · fin_cases σ <;> simp (disch := omega) [Fin.sum_univ_two, dysonChar_val_eq]
  · fin_cases σ <;> simp (disch := omega) [Fin.sum_univ_four, dysonChar_val_eq]

/-- Real Dyson cycle weight `ψ_1(ρ; r) = ρ_0^{2r}`. -/
noncomputable def psiReal (ρ : Fin 1 → ℝ) (r : ℕ) : ℝ :=
  (ρ 0) ^ (2 * r)

/-- Complex Dyson cycle weight `ψ_2(ρ; r) = ((ρ_0 + ρ_1)/2)^{2r} + ((ρ_0 - ρ_1)/2)^{2r}`. -/
noncomputable def psiComplex (ρ : Fin 2 → ℝ) (r : ℕ) : ℝ :=
  ((ρ 0 + ρ 1) / 2) ^ (2 * r) + ((ρ 0 - ρ 1) / 2) ^ (2 * r)

/-- Quaternionic Dyson cycle weight `ψ_4(ρ; r) = ∑_{σ ∈ {0, 1}²} s_σ^{2r}`. -/
noncomputable def psiQuaternion (ρ : Fin 4 → ℝ) (r : ℕ) : ℝ :=
  ((ρ 0 + ρ 1 + ρ 2 + ρ 3) / 4) ^ (2 * r) +
    ((ρ 0 + ρ 1 - ρ 2 - ρ 3) / 4) ^ (2 * r) +
    ((ρ 0 - ρ 1 + ρ 2 - ρ 3) / 4) ^ (2 * r) +
    ((ρ 0 - ρ 1 - ρ 2 + ρ 3) / 4) ^ (2 * r)

/-- Unified Dyson cycle weight `ψ_β(ρ; r)` over a Dyson division algebra `𝔽` of real dimension
`β = dysonDim 𝔽`. -/
noncomputable def psiDyson {𝔽 : Type*} [DysonDivisionAlgebra 𝔽]
    (ρ : Fin (dysonDim 𝔽) → ℝ) (r : ℕ) : ℝ :=
  ∑ σ : Fin (dysonDim 𝔽),
    (∑ u : Fin (dysonDim 𝔽), dysonChar σ.val u.val * ρ u / (dysonDim 𝔽 : ℝ)) ^ (2 * r)

/-- Evaluation of `psiDyson` on `ℝ`. -/
@[simp, grind =]
theorem psiDyson_real (ρ : Fin 1 → ℝ) (r : ℕ) : psiDyson (𝔽 := ℝ) ρ r = psiReal ρ r := by
  change ∑ σ : Fin 1, (∑ u : Fin 1, dysonChar σ.val u.val * ρ u / ((1 : ℕ) : ℝ)) ^ (2 * r) =
    psiReal ρ r
  simp (disch := omega) [psiReal, dysonChar_val_eq]

/-- Evaluation of `psiDyson` on `ℂ`. -/
@[simp, grind =]
theorem psiDyson_complex (ρ : Fin 2 → ℝ) (r : ℕ) : psiDyson (𝔽 := ℂ) ρ r = psiComplex ρ r := by
  change ∑ σ : Fin 2, (∑ u : Fin 2, dysonChar σ.val u.val * ρ u / ((2 : ℕ) : ℝ)) ^ (2 * r) =
    psiComplex ρ r
  simp (disch := omega) [psiComplex, Fin.sum_univ_two, dysonChar_val_eq]
  ring

/-- Evaluation of `psiDyson` on `ℍ`. -/
@[simp, grind =]
theorem psiDyson_quaternion (ρ : Fin 4 → ℝ) (r : ℕ) :
    psiDyson (𝔽 := ℍ) ρ r = psiQuaternion ρ r := by
  change ∑ σ : Fin 4, (∑ u : Fin 4, dysonChar σ.val u.val * ρ u / ((4 : ℕ) : ℝ)) ^ (2 * r) =
    psiQuaternion ρ r
  simp (disch := omega) [psiQuaternion, Fin.sum_univ_four, dysonChar_val_eq]
  ring

/-- `psiDyson ρ r` is always nonnegative. -/
theorem psiDyson_nonneg {𝔽 : Type*} [DysonDivisionAlgebra 𝔽]
    (ρ : Fin (dysonDim 𝔽) → ℝ) (r : ℕ) : 0 ≤ psiDyson ρ r := by
  refine Finset.sum_nonneg fun σ _ ↦ ?_
  rw [pow_mul]
  positivity

/-- In the isotropic regime `ρ u = c` for all `u` with `1 ≤ r`, `psiDyson ρ r = c ^ (2 * r)`. -/
theorem psiDyson_const {𝔽 : Type*} [DysonDivisionAlgebra 𝔽] (c : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    psiDyson (𝔽 := 𝔽) (fun _ ↦ c) r = c ^ (2 * r) := by
  have hdim_ne : (dysonDim 𝔽 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (dysonDim_pos 𝔽).ne'
  have h2r : 2 * r ≠ 0 := by omega
  simp only [psiDyson, ← Finset.sum_div, ← Finset.sum_mul]
  have hterm (σ : Fin (dysonDim 𝔽)) :
      ((∑ u : Fin (dysonDim 𝔽), dysonChar σ.val u.val) * c / (dysonDim 𝔽 : ℝ)) ^ (2 * r) =
        if σ = 0 then c ^ (2 * r) else 0 := by
    rw [sum_dysonChar_right_eq_ite (dysonDim_cases 𝔽) σ]
    by_cases hσ : σ = 0
    · simp only [hσ, ↓reduceIte, Fin.val_zero]
      field_simp [hdim_ne]
    · have hσ1 : σ.val ≠ 0 := fun h0 ↦ hσ (Fin.ext h0)
      simp [hσ, hσ1, h2r]
  simp_rw [hterm]
  simp

private lemma dysonBasis_signed_list_prod {𝔽 : Type*} [DysonDivisionAlgebra 𝔽]
    (l : List (Fin (dysonDim 𝔽) × Bool)) :
    ∃ (hxor : (l.foldr (fun x acc ↦ x.1.val ^^^ acc) 0) < dysonDim 𝔽),
      (l.map fun x ↦ if x.2 then -dysonBasis x.1 else dysonBasis x.1).prod =
        dysonBasis ⟨l.foldr (fun x acc ↦ x.1.val ^^^ acc) 0, hxor⟩ ∨
      (l.map fun x ↦ if x.2 then -dysonBasis x.1 else dysonBasis x.1).prod =
        -dysonBasis ⟨l.foldr (fun x acc ↦ x.1.val ^^^ acc) 0, hxor⟩ := by
  induction l with
  | nil => exact ⟨dysonDim_pos 𝔽, Or.inl (by simp)⟩
  | cons x l ih =>
    obtain ⟨hl, hprod⟩ := ih
    let w : Fin (dysonDim 𝔽) := ⟨l.foldr (fun y acc ↦ y.1.val ^^^ acc) 0, hl⟩
    obtain ⟨hnew, hmul⟩ := dysonBasis_mul x.1 w
    refine ⟨hnew, ?_⟩
    simp only [List.map_cons, List.prod_cons, List.foldr_cons]
    cases hx : x.2 <;> rcases hprod with hprod | hprod <;> rcases hmul with hmul | hmul
    · exact Or.inl (by simpa [hprod, w] using hmul)
    · exact Or.inr (by simpa [hprod, w] using hmul)
    · exact Or.inr (by simpa [hprod, w, mul_neg] using congrArg Neg.neg hmul)
    · exact Or.inl (by simpa [hprod, w, mul_neg] using congrArg Neg.neg hmul)
    · exact Or.inr (by simpa [hprod, w, neg_mul] using congrArg Neg.neg hmul)
    · exact Or.inl (by simpa [hprod, w, neg_mul] using congrArg Neg.neg hmul)
    · exact Or.inl (by simpa [hprod, w, neg_mul_neg] using hmul)
    · exact Or.inr (by simpa [hprod, w, neg_mul_neg] using hmul)

private lemma dysonRe_signed_ofFn_sq {𝔽 : Type*} [DysonDivisionAlgebra 𝔽] {n : ℕ}
    (u : Fin n → Fin (dysonDim 𝔽)) (s : Fin n → Bool) :
    (dysonRe (List.ofFn fun k : Fin n ↦
        if s k then star (dysonBasis (u k)) else dysonBasis (u k)).prod) ^ 2 =
      if (List.ofFn fun k : Fin n ↦ (u k).val).foldr (· ^^^ ·) 0 = 0 then 1 else 0 := by
  let l : List (Fin (dysonDim 𝔽) × Bool) :=
    List.ofFn fun k : Fin n ↦ (u k, s k && decide (u k ≠ 0))
  have hmap : (l.map fun x ↦ if x.2 then -dysonBasis x.1 else dysonBasis x.1) =
      List.ofFn fun k : Fin n ↦ if s k then star (dysonBasis (u k)) else dysonBasis (u k) := by
    apply List.ext_getElem
    · simp [l]
    · intro k hk1 _
      have hk : k < n := by simpa [l] using hk1
      simp only [l, List.getElem_map, List.getElem_ofFn]
      by_cases hs : s ⟨k, hk⟩
      · simp only [hs, ↓reduceIte, Bool.true_and, star_dysonBasis]
        by_cases hu : u ⟨k, hk⟩ = 0 <;> simp [hu]
      · simp [hs]
  obtain ⟨hxor, hprod⟩ := dysonBasis_signed_list_prod l
  have hfold : l.foldr (fun x acc ↦ x.1.val ^^^ acc) 0 =
      (List.ofFn fun k : Fin n ↦ (u k).val).foldr (· ^^^ ·) 0 := by
    have hml : l.map (fun x ↦ x.1.val) = List.ofFn fun k : Fin n ↦ (u k).val := by
      rw [List.map_ofFn]; rfl
    rw [← hml, List.foldr_map]
  rw [← hmap, ← hfold]
  have hre : (dysonRe (dysonBasis ⟨l.foldr (fun x acc ↦ x.1.val ^^^ acc) 0, hxor⟩)) ^ 2 =
      if l.foldr (fun x acc ↦ x.1.val ^^^ acc) 0 = 0 then 1 else 0 := by
    rw [dysonRe_dysonBasis]
    by_cases h0 : l.foldr (fun x acc ↦ x.1.val ^^^ acc) 0 = 0 <;> simp [h0]
  rcases hprod with hprod | hprod
  · rw [hprod, hre]
  · rw [hprod, map_neg, neg_sq, hre]

private lemma dysonChar_foldr_xor (σ : ℕ) (l : List ℕ) :
    dysonChar σ (l.foldr (· ^^^ ·) 0) = (l.map (dysonChar σ)).prod := by
  induction l with
  | nil =>
    have hb : dysonCharBit σ 0 = false := by simp [dysonCharBit]
    simp [dysonChar, hb]
  | cons a l ih =>
    simp only [List.foldr_cons, List.map_cons, List.prod_cons, dysonChar_xor, ih]

/-- General signed-basis cycle expectation identity for any star-selection pattern `s` along a
`2 * r`-cycle over any Dyson division algebra `𝔽`. -/
theorem sum_dysonBasis_signed_prod_sq {𝔽 : Type*} [DysonDivisionAlgebra 𝔽]
    (ρ : Fin (dysonDim 𝔽) → ℝ) (r : ℕ) (s : Fin (2 * r) → Bool) :
    ∑ u : Fin (2 * r) → Fin (dysonDim 𝔽),
      (∏ k : Fin (2 * r), ρ (u k) / (dysonDim 𝔽 : ℝ)) *
        (dysonRe (List.ofFn fun k : Fin (2 * r) ↦
          if s k then star (dysonBasis (u k)) else dysonBasis (u k)).prod) ^ 2 =
      (1 / (dysonDim 𝔽 : ℝ)) * psiDyson ρ r := by
  have hdim_ne : (dysonDim 𝔽 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (dysonDim_pos 𝔽).ne'
  have hre (u : Fin (2 * r) → Fin (dysonDim 𝔽)) :
      (dysonRe (List.ofFn fun k : Fin (2 * r) ↦
        if s k then star (dysonBasis (u k)) else dysonBasis (u k)).prod) ^ 2 =
      (1 / (dysonDim 𝔽 : ℝ)) *
        ∑ σ : Fin (dysonDim 𝔽), ∏ k : Fin (2 * r), dysonChar σ.val (u k).val := by
    rw [dysonRe_signed_ofFn_sq]
    let l : List ℕ := List.ofFn fun k : Fin (2 * r) ↦ (u k).val
    have hlt : l.foldr (· ^^^ ·) 0 < dysonDim 𝔽 := by
      obtain ⟨hxor, _⟩ := dysonBasis_signed_list_prod
        (List.ofFn fun k : Fin (2 * r) ↦ (u k, false))
      have hml : (List.ofFn fun k : Fin (2 * r) ↦ (u k, false)).map (fun x ↦ x.1.val) = l := by
        rw [List.map_ofFn]; rfl
      rwa [← hml, List.foldr_map]
    have hsum := sum_dysonChar_eq_ite (dysonDim_cases 𝔽)
      (⟨l.foldr (· ^^^ ·) 0, hlt⟩ : Fin (dysonDim 𝔽))
    have hprod_char (σ : Fin (dysonDim 𝔽)) :
        dysonChar σ.val (l.foldr (· ^^^ ·) 0) = ∏ k : Fin (2 * r), dysonChar σ.val (u k).val := by
      rw [dysonChar_foldr_xor]; simp [l, List.prod_ofFn]
    simp_rw [← hprod_char]; rw [hsum]
    change (if l.foldr (· ^^^ ·) 0 = 0 then (1 : ℝ) else 0) =
      (1 / (dysonDim 𝔽 : ℝ)) * if l.foldr (· ^^^ ·) 0 = 0 then (dysonDim 𝔽 : ℝ) else 0
    by_cases h0 : l.foldr (· ^^^ ·) 0 = 0 <;> simp [h0, hdim_ne]
  simp_rw [hre, mul_left_comm, ← Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hprod_split (u : Fin (2 * r) → Fin (dysonDim 𝔽)) :
      (∏ k : Fin (2 * r), ρ (u k) / (dysonDim 𝔽 : ℝ)) *
          (∏ k : Fin (2 * r), dysonChar σ.val (u k).val) =
        ∏ k : Fin (2 * r), dysonChar σ.val (u k).val * ρ (u k) / (dysonDim 𝔽 : ℝ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    ring
  simp_rw [hprod_split]
  rw [← Fintype.prod_sum (fun (_ : Fin (2 * r)) (u : Fin (dysonDim 𝔽)) ↦
    dysonChar σ.val u.val * ρ u / (dysonDim 𝔽 : ℝ))]
  simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact alternating cycle basis expectation identity for a `2 * r`-cycle over a Dyson division
algebra `𝔽`. -/
theorem sum_dysonBasis_cycle_sq {𝔽 : Type*} [DysonDivisionAlgebra 𝔽]
    (ρ : Fin (dysonDim 𝔽) → ℝ) (r : ℕ) :
    ∑ u : Fin (2 * r) → Fin (dysonDim 𝔽),
      (∏ k : Fin (2 * r), ρ (u k) / (dysonDim 𝔽 : ℝ)) *
        (dysonRe (List.ofFn fun k : Fin (2 * r) ↦
          if k.val % 2 = 0 then star (dysonBasis (u k)) else dysonBasis (u k)).prod) ^ 2 =
      (1 / (dysonDim 𝔽 : ℝ)) * psiDyson ρ r := by
  convert sum_dysonBasis_signed_prod_sq ρ r (fun k ↦ decide (k.val % 2 = 0)) using 4
  simp

/-- Reversed-orientation variant of `sum_dysonBasis_cycle_sq`. -/
theorem sum_dysonBasis_cycle_mul_reverse {𝔽 : Type*} [DysonDivisionAlgebra 𝔽]
    (ρ : Fin (dysonDim 𝔽) → ℝ) (r : ℕ) :
    ∑ u : Fin (2 * r) → Fin (dysonDim 𝔽),
      (∏ k : Fin (2 * r), ρ (u k) / (dysonDim 𝔽 : ℝ)) *
        (dysonRe (List.ofFn fun k : Fin (2 * r) ↦
          if k.val % 2 = 0 then star (dysonBasis (u k)) else dysonBasis (u k)).prod *
         dysonRe ((List.ofFn fun k : Fin (2 * r) ↦
          if k.val % 2 = 0 then star (dysonBasis (u k)) else dysonBasis (u k)).reverse.map
            star).prod) =
      (1 / (dysonDim 𝔽 : ℝ)) * psiDyson ρ r := by
  simp_rw [dysonRe_prod_reverse_star, ← sq]
  exact sum_dysonBasis_cycle_sq ρ r

end CycleBasisIdentity

end ProbabilityTheory
