/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Analysis-Suitable $G^1$ Two-Patch Parametrizations

This module develops the planar differential-geometric framework of analysis-suitable $G^1$
(AS-$G^1$) two-patch parametrizations following A. Collin, G. Sangalli, and T. Takacs,
*Analysis-suitable $G^1$ multi-patch parametrizations for $C^1$ isogeometric spaces*,
Comput. Aided Geom. Design 47 (2016), 93–113. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Planar determinant and dual basis decomposition**: `Isoparametric.det2`, algebraic laws,
   Cramer identity, dual basis expansion, and unit-determinant complement existence.
2. **AS-$G^1$ gluing and two-patch parametrizations**: `Isoparametric.leftParamDomain`,
   `Isoparametric.rightParamDomain`, `Isoparametric.SatisfiesASG1Gluing`, derivative and 1-jet
   invariance bridges, and `Isoparametric.IsAnalysisSuitableG1`.
3. **Bilinear patches and the Collin–Sangalli–Takacs theorem**: `Isoparametric.bilinearPatch`,
   smoothness and partial derivatives, the affine-tangent interface criterion, and the bilinear
   AS-$G^1$ theorems.
4. **Scalar $C^1$-coupling on AS-$G^1$ interfaces**: determinant compatibility, forward $C^1$
   coupling (`Isoparametric.c1_gluing_of_hasFDerivAt`, `Isoparametric.c1_gluing_of_asg1`), and
   converse (`Isoparametric.eq_of_c1_gluing`).
5. **Non-vacuity and sharpness witnesses**: non-rectangular trapezoidal bilinear AS-$G^1$ witness,
   folded opposite-orientation counterexample, and consistently oriented nonlinear counterexample.

## Main definitions

* `Isoparametric.det2`: planar $2 \times 2$ determinant $\det_2(u, v) = u_0 v_1 - u_1 v_0$ on
  `EuclideanSpace ℝ (Fin 2)`.
* `Isoparametric.leftParamDomain`, `Isoparametric.rightParamDomain`: left and right two-patch
  parametric domains $[-1, 0] \times [0, 1]$ and $[0, 1] \times [0, 1]$.
* `Isoparametric.SatisfiesASG1Gluing`: degree-$\le 1$ linear-polynomial AS-$G^1$ gluing
  condition along $\{0\} \times [0, 1]$.
* `Isoparametric.IsAnalysisSuitableG1`: planar AS-$G^1$ two-patch parametrization condition
  combining interface matching, $C^1$ regularity, per-patch injectivity, nondegenerate interface
  Jacobian determinants along `{0} × [0, 1]`, and AS-$G^1$ gluing.
* `Isoparametric.bilinearPatch`: bilinear planar patch interpolating four corner points on
  $[0, 1]^2$.

## Main results

* `Isoparametric.det2_cramer_identity`, `Isoparametric.eq_det2_smul_add_det2_smul`,
  `Isoparametric.det2_eq_of_det2_eq_one`, `Isoparametric.exists_det2_eq_one`: planar Cramer
  identity, dual basis decomposition, and unit-determinant complement existence.
* `Isoparametric.satisfiesASG1Gluing_iff_of_hasDerivWithinAt`,
  `Isoparametric.satisfiesASG1Gluing_of_hasDerivWithinAt`,
  `Isoparametric.satisfiesASG1Gluing_iff_deriv`, `Isoparametric.satisfiesASG1Gluing_of_jet_eq`:
  one-sided and two-sided derivative bridges and $1$-jet invariance.
* `Isoparametric.contDiff_bilinearPatch`, `Isoparametric.hasDerivAt_bilinearPatch_fst`,
  `Isoparametric.hasDerivAt_bilinearPatch_snd`: smoothness and exact partial derivatives of
  bilinear patches.
* `Isoparametric.satisfiesASG1Gluing_of_affine_tangents`,
  `Isoparametric.satisfiesASG1Gluing_bilinear`, `Isoparametric.isAnalysisSuitableG1_bilinear`:
  affine-tangent interface criterion and Collin–Sangalli–Takacs bilinear AS-$G^1$ theorems.
* `Isoparametric.det2_gluing_eq`, `Isoparametric.det2_mul_det2_nonneg_of_satisfiesASG1Gluing`,
  `Isoparametric.det2_mul_det2_pos_of_isAnalysisSuitableG1`,
  `Isoparametric.c1_gluing_of_hasFDerivAt`, `Isoparametric.c1_gluing_of_asg1`,
  `Isoparametric.eq_of_c1_gluing`: determinant compatibility, forward scalar $C^1$-coupling,
  and converse $C^1$ sufficiency.
* `Isoparametric.exists_trapezoidal_isAnalysisSuitableG1`,
  `Isoparametric.exists_not_satisfiesASG1Gluing_opposite_orientation`,
  `Isoparametric.exists_not_satisfiesASG1Gluing_nonlinear`,
  `Isoparametric.exists_discontinuous_not_satisfiesASG1Gluing`,
  `Isoparametric.exists_folded_cubic_not_isAnalysisSuitableG1`: non-vacuity and sharpness
  witnesses.

## References

* A. Collin, G. Sangalli, and T. Takacs, *Analysis-suitable $G^1$ multi-patch parametrizations
  for $C^1$ isogeometric spaces*, Comput. Aided Geom. Design 47 (2016), 93–113.
* Mathias Reichle, Jeremias Arf, Bernd Simeon, Sven Klinkel, *Smooth multi-patch scaled boundary
  isogeometric analysis for Kirchhoff-Love shells*, arXiv:2304.05857 (2023) (source licensed
  under CC BY 4.0).

## Tags

isogeometric analysis, analysis-suitable G1, two-patch parametrization, bilinear patch,
C1 coupling
-/

public section

namespace Isoparametric

/-! ### 1. Planar Determinant and Dual Basis Decomposition -/

/-- The planar $2 \times 2$ determinant $\det(u, v) = u_0 v_1 - u_1 v_0$ on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose]
noncomputable def det2 (u v : EuclideanSpace ℝ (Fin 2)) : ℝ := u 0 * v 1 - u 1 * v 0

/-- Definitional formula for `det2`. -/
theorem det2_def : det2 = fun u v : EuclideanSpace ℝ (Fin 2) ↦ u 0 * v 1 - u 1 * v 0 := rfl

/-- Coordinate evaluation of `det2`. -/
theorem det2_apply (u v : EuclideanSpace ℝ (Fin 2)) : det2 u v = u 0 * v 1 - u 1 * v 0 := rfl

section Det2API

variable (u u₁ u₂ v v₁ v₂ : EuclideanSpace ℝ (Fin 2))

@[simp, grind =]
theorem det2_self : det2 u u = 0 := by simp only [det2_apply]; ring

/-- Antisymmetry of the planar determinant under argument swap. -/
theorem det2_swap : det2 u v = -det2 v u := by simp only [det2_apply]; ring

@[simp, grind =]
theorem det2_add_left : det2 (u₁ + u₂) v = det2 u₁ v + det2 u₂ v := by
  simp only [det2_apply, PiLp.add_apply]; ring

@[simp, grind =]
theorem det2_add_right : det2 u (v₁ + v₂) = det2 u v₁ + det2 u v₂ := by
  simp only [det2_apply, PiLp.add_apply]; ring

@[simp, grind =]
theorem det2_sub_left : det2 (u₁ - u₂) v = det2 u₁ v - det2 u₂ v := by
  simp only [det2_apply, PiLp.sub_apply]; ring

@[simp, grind =]
theorem det2_sub_right : det2 u (v₁ - v₂) = det2 u v₁ - det2 u v₂ := by
  simp only [det2_apply, PiLp.sub_apply]; ring

@[simp, grind =]
theorem det2_neg_left : det2 (-u) v = -det2 u v := by simp only [det2_apply, PiLp.neg_apply]; ring

@[simp, grind =]
theorem det2_neg_right : det2 u (-v) = -det2 u v := by simp only [det2_apply, PiLp.neg_apply]; ring

@[simp, grind =]
theorem det2_zero_left : det2 0 v = 0 := by simp [det2_apply]

@[simp, grind =]
theorem det2_zero_right : det2 u 0 = 0 := by simp [det2_apply]

end Det2API

@[simp, grind =]
theorem det2_smul_left (a : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    det2 (a • u) v = a * det2 u v := by
  simp only [det2_apply, PiLp.smul_apply, smul_eq_mul]; ring

@[simp, grind =]
theorem det2_smul_right (a : ℝ) (u v : EuclideanSpace ℝ (Fin 2)) :
    det2 u (a • v) = a * det2 u v := by
  simp only [det2_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Planar Cramer / exterior identity: any three vectors in `ℝ²` satisfy
`det2 v w • u - det2 u w • v + det2 u v • w = 0`. -/
theorem det2_cramer_identity (u v w : EuclideanSpace ℝ (Fin 2)) :
    det2 v w • u - det2 u w • v + det2 u v • w = 0 := by
  ext i; fin_cases i <;> simp [det2_apply] <;> ring

/-- Dual basis decomposition: if `det2 n d = 1`, every planar vector `u` decomposes uniquely in
the basis `(n, d)` as `u = det2 u d • n + det2 n u • d`. -/
theorem eq_det2_smul_add_det2_smul {n d : EuclideanSpace ℝ (Fin 2)} (hnd : det2 n d = 1)
    (u : EuclideanSpace ℝ (Fin 2)) : u = det2 u d • n + det2 n u • d := by
  have h := det2_cramer_identity n d u
  rw [hnd, one_smul, det2_swap d u, neg_smul] at h
  exact sub_eq_zero.mp (by calc
    u - (det2 u d • n + det2 n u • d) = -(det2 u d • n) - det2 n u • d + u := by abel
    _ = 0 := h)

/-- Determinant expansion in a unit-determinant basis `(n, d)`: if `det2 n d = 1`, then
`det2 u v = det2 u d * det2 n v - det2 v d * det2 n u`. -/
theorem det2_eq_of_det2_eq_one {n d : EuclideanSpace ℝ (Fin 2)} (hnd : det2 n d = 1)
    (u v : EuclideanSpace ℝ (Fin 2)) :
    det2 u v = det2 u d * det2 n v - det2 v d * det2 n u := by
  conv_lhs => rw [eq_det2_smul_add_det2_smul hnd u, eq_det2_smul_add_det2_smul hnd v]
  simp only [det2_add_left, det2_add_right, det2_smul_left, det2_smul_right, det2_self, mul_zero,
    add_zero, zero_add, hnd, mul_one]
  rw [det2_swap d n, hnd]; ring

/-- Every nonzero planar vector `d` admits a complementary vector `n` with `det2 n d = 1`. -/
theorem exists_det2_eq_one {d : EuclideanSpace ℝ (Fin 2)} (hd : d ≠ 0) :
    ∃ n : EuclideanSpace ℝ (Fin 2), det2 n d = 1 := by
  refine ⟨(‖d‖ ^ 2)⁻¹ • WithLp.toLp 2 ![d 1, -d 0], ?_⟩
  have hnorm : ‖d‖ ^ 2 = d 0 ^ 2 + d 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
  rw [det2_smul_left, det2_apply]
  have hval : (WithLp.toLp 2 ![d 1, -d 0]) 0 * d 1 - (WithLp.toLp 2 ![d 1, -d 0]) 1 * d 0 =
      ‖d‖ ^ 2 := by
    rw [hnorm]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
  rw [hval, inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hd))]

/-! ### 2. Analysis-Suitable $G^1$ Two-Patch Parametrizations -/

/-- Left parametric domain $[-1, 0] \times [0, 1]$ of a two-patch parametrization meeting along
$\{0\} \times [0, 1]$. -/
@[expose]
def leftParamDomain : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 0 ×ˢ Set.Icc (0 : ℝ) 1

/-- Definitional formula for `leftParamDomain`. -/
theorem leftParamDomain_def : leftParamDomain = Set.Icc (-1 : ℝ) 0 ×ˢ Set.Icc (0 : ℝ) 1 := rfl

@[simp]
theorem mem_leftParamDomain_iff (p : ℝ × ℝ) :
    p ∈ leftParamDomain ↔ (-1 ≤ p.1 ∧ p.1 ≤ 0) ∧ (0 ≤ p.2 ∧ p.2 ≤ 1) := by
  simp only [leftParamDomain_def, Set.mem_prod, Set.mem_Icc]

/-- Right parametric domain $[0, 1] \times [0, 1]$ of a two-patch parametrization meeting along
$\{0\} \times [0, 1]$. -/
@[expose]
def rightParamDomain : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

/-- Definitional formula for `rightParamDomain`. -/
theorem rightParamDomain_def : rightParamDomain = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := rfl

@[simp]
theorem mem_rightParamDomain_iff (p : ℝ × ℝ) :
    p ∈ rightParamDomain ↔ (0 ≤ p.1 ∧ p.1 ≤ 1) ∧ (0 ≤ p.2 ∧ p.2 ≤ 1) := by
  simp only [rightParamDomain_def, Set.mem_prod, Set.mem_Icc]

/-- A pair of planar patch maps `(F_L, F_R)` satisfies the analysis-suitable $G^1$ (AS-$G^1$)
gluing condition along $\{0\} \times [0, 1]$ if the cross-interface and tangential one-sided
derivatives exist everywhere on $[0, 1]$ and there exist linear polynomials
$\alpha_L, \alpha_R, \beta_L, \beta_R \in \mathbb{R}[\xi]$ of degree at most $1$ satisfying
$\alpha_L(\xi)\alpha_R(\xi) > 0$ and
$\alpha_R(\xi)\,\partial_\zeta F_L(0^-, \xi) - \alpha_L(\xi)\,\partial_\zeta F_R(0^+, \xi) +
(\alpha_L(\xi)\beta_R(\xi) - \alpha_R(\xi)\beta_L(\xi))\,\partial_\xi F_L(0, \xi) = 0$
for all $\xi \in [0, 1]$. -/
@[expose]
def SatisfiesASG1Gluing (F_L F_R : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ ξ ∈ Set.Icc (0 : ℝ) 1,
    DifferentiableWithinAt ℝ (fun ζ ↦ F_L (ζ, ξ)) (Set.Iic 0) 0 ∧
    DifferentiableWithinAt ℝ (fun ζ ↦ F_R (ζ, ξ)) (Set.Ici 0) 0 ∧
    DifferentiableWithinAt ℝ (fun ξ' ↦ F_L (0, ξ')) (Set.Icc 0 1) ξ) ∧
  ∃ (αL αR βL βR : Polynomial ℝ),
    αL.natDegree ≤ 1 ∧ αR.natDegree ≤ 1 ∧ βL.natDegree ≤ 1 ∧ βR.natDegree ≤ 1 ∧
    (∀ ξ ∈ Set.Icc (0 : ℝ) 1, 0 < αL.eval ξ * αR.eval ξ) ∧
    ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      (αR.eval ξ) • derivWithin (fun ζ ↦ F_L (ζ, ξ)) (Set.Iic 0) 0 -
      (αL.eval ξ) • derivWithin (fun ζ ↦ F_R (ζ, ξ)) (Set.Ici 0) 0 +
      (αL.eval ξ * βR.eval ξ - αR.eval ξ * βL.eval ξ) •
        derivWithin (fun ξ' ↦ F_L (0, ξ')) (Set.Icc 0 1) ξ = 0

/-- Definitional formula for `SatisfiesASG1Gluing`. -/
theorem satisfiesASG1Gluing_def :
    SatisfiesASG1Gluing = fun F_L F_R : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) ↦
      (∀ ξ ∈ Set.Icc (0 : ℝ) 1,
        DifferentiableWithinAt ℝ (fun ζ ↦ F_L (ζ, ξ)) (Set.Iic 0) 0 ∧
        DifferentiableWithinAt ℝ (fun ζ ↦ F_R (ζ, ξ)) (Set.Ici 0) 0 ∧
        DifferentiableWithinAt ℝ (fun ξ' ↦ F_L (0, ξ')) (Set.Icc 0 1) ξ) ∧
      ∃ (αL αR βL βR : Polynomial ℝ),
        αL.natDegree ≤ 1 ∧ αR.natDegree ≤ 1 ∧ βL.natDegree ≤ 1 ∧ βR.natDegree ≤ 1 ∧
        (∀ ξ ∈ Set.Icc (0 : ℝ) 1, 0 < αL.eval ξ * αR.eval ξ) ∧
        ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
          (αR.eval ξ) • derivWithin (fun ζ ↦ F_L (ζ, ξ)) (Set.Iic 0) 0 -
          (αL.eval ξ) • derivWithin (fun ζ ↦ F_R (ζ, ξ)) (Set.Ici 0) 0 +
          (αL.eval ξ * βR.eval ξ - αR.eval ξ * βL.eval ξ) •
            derivWithin (fun ξ' ↦ F_L (0, ξ')) (Set.Icc 0 1) ξ = 0 := rfl

/-- Characterization of `SatisfiesASG1Gluing`. -/
theorem satisfiesASG1Gluing_iff (F_L F_R : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2)) :
    SatisfiesASG1Gluing F_L F_R ↔
      (∀ ξ ∈ Set.Icc (0 : ℝ) 1,
        DifferentiableWithinAt ℝ (fun ζ ↦ F_L (ζ, ξ)) (Set.Iic 0) 0 ∧
        DifferentiableWithinAt ℝ (fun ζ ↦ F_R (ζ, ξ)) (Set.Ici 0) 0 ∧
        DifferentiableWithinAt ℝ (fun ξ' ↦ F_L (0, ξ')) (Set.Icc 0 1) ξ) ∧
      ∃ (αL αR βL βR : Polynomial ℝ),
        αL.natDegree ≤ 1 ∧ αR.natDegree ≤ 1 ∧ βL.natDegree ≤ 1 ∧ βR.natDegree ≤ 1 ∧
        (∀ ξ ∈ Set.Icc (0 : ℝ) 1, 0 < αL.eval ξ * αR.eval ξ) ∧
        ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
          (αR.eval ξ) • derivWithin (fun ζ ↦ F_L (ζ, ξ)) (Set.Iic 0) 0 -
          (αL.eval ξ) • derivWithin (fun ζ ↦ F_R (ζ, ξ)) (Set.Ici 0) 0 +
          (αL.eval ξ * βR.eval ξ - αR.eval ξ * βL.eval ξ) •
            derivWithin (fun ξ' ↦ F_L (0, ξ')) (Set.Icc 0 1) ξ = 0 := Iff.rfl

section GluingAPI

variable {F_L F_R : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2)}

/-- Equivalence expressing `SatisfiesASG1Gluing` via explicit one-sided derivatives. -/
theorem satisfiesASG1Gluing_iff_of_hasDerivWithinAt {vL vR w : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hL : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun ζ ↦ F_L (ζ, ξ)) (vL ξ) (Set.Iic 0) 0)
    (hR : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun ζ ↦ F_R (ζ, ξ)) (vR ξ) (Set.Ici 0) 0)
    (hI : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun ξ' ↦ F_L (0, ξ')) (w ξ) (Set.Icc 0 1) ξ) :
    SatisfiesASG1Gluing F_L F_R ↔
      ∃ (αL αR βL βR : Polynomial ℝ),
        αL.natDegree ≤ 1 ∧ αR.natDegree ≤ 1 ∧ βL.natDegree ≤ 1 ∧ βR.natDegree ≤ 1 ∧
        (∀ ξ ∈ Set.Icc (0 : ℝ) 1, 0 < αL.eval ξ * αR.eval ξ) ∧
        ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
          (αR.eval ξ) • vL ξ - (αL.eval ξ) • vR ξ +
          (αL.eval ξ * βR.eval ξ - αR.eval ξ * βL.eval ξ) • w ξ = 0 := by
  have hdiff : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ (fun ζ ↦ F_L (ζ, ξ)) (Set.Iic 0) 0 ∧
      DifferentiableWithinAt ℝ (fun ζ ↦ F_R (ζ, ξ)) (Set.Ici 0) 0 ∧
      DifferentiableWithinAt ℝ (fun ξ' ↦ F_L (0, ξ')) (Set.Icc 0 1) ξ :=
    fun ξ hξ ↦ ⟨(hL ξ hξ).differentiableWithinAt, (hR ξ hξ).differentiableWithinAt,
      (hI ξ hξ).differentiableWithinAt⟩
  rw [satisfiesASG1Gluing_iff, and_iff_right hdiff]
  refine exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun ξ hξ ↦ ?_
  rw [(hL ξ hξ).derivWithin (uniqueDiffWithinAt_Iic 0),
    (hR ξ hξ).derivWithin (uniqueDiffWithinAt_Ici 0),
    (hI ξ hξ).derivWithin (uniqueDiffOn_Icc zero_lt_one ξ hξ)]

/-- Sufficient condition for `SatisfiesASG1Gluing` from explicit one-sided derivatives. -/
theorem satisfiesASG1Gluing_of_hasDerivWithinAt {vL vR w : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hL : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun ζ ↦ F_L (ζ, ξ)) (vL ξ) (Set.Iic 0) 0)
    (hR : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun ζ ↦ F_R (ζ, ξ)) (vR ξ) (Set.Ici 0) 0)
    (hI : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (fun ξ' ↦ F_L (0, ξ')) (w ξ) (Set.Icc 0 1) ξ)
    {αL αR βL βR : Polynomial ℝ}
    (hαL : αL.natDegree ≤ 1) (hαR : αR.natDegree ≤ 1)
    (hβL : βL.natDegree ≤ 1) (hβR : βR.natDegree ≤ 1)
    (hpos : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, 0 < αL.eval ξ * αR.eval ξ)
    (hglue : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      (αR.eval ξ) • vL ξ - (αL.eval ξ) • vR ξ +
      (αL.eval ξ * βR.eval ξ - αR.eval ξ * βL.eval ξ) • w ξ = 0) :
    SatisfiesASG1Gluing F_L F_R :=
  (satisfiesASG1Gluing_iff_of_hasDerivWithinAt hL hR hI).mpr
    ⟨αL, αR, βL, βR, hαL, hαR, hβL, hβR, hpos, hglue⟩

/-- When the patch maps are two-sided differentiable along `{0} × [0, 1]`, `SatisfiesASG1Gluing`
is equivalent to the gluing equation written with ordinary `deriv`. -/
theorem satisfiesASG1Gluing_iff_deriv
    (hL : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun ζ ↦ F_L (ζ, ξ)) 0)
    (hR : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun ζ ↦ F_R (ζ, ξ)) 0)
    (hI : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ (fun ξ' ↦ F_L (0, ξ')) ξ) :
    SatisfiesASG1Gluing F_L F_R ↔
      ∃ (αL αR βL βR : Polynomial ℝ),
        αL.natDegree ≤ 1 ∧ αR.natDegree ≤ 1 ∧ βL.natDegree ≤ 1 ∧ βR.natDegree ≤ 1 ∧
        (∀ ξ ∈ Set.Icc (0 : ℝ) 1, 0 < αL.eval ξ * αR.eval ξ) ∧
        ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
          (αR.eval ξ) • deriv (fun ζ ↦ F_L (ζ, ξ)) 0 -
          (αL.eval ξ) • deriv (fun ζ ↦ F_R (ζ, ξ)) 0 +
          (αL.eval ξ * βR.eval ξ - αR.eval ξ * βL.eval ξ) •
            deriv (fun ξ' ↦ F_L (0, ξ')) ξ = 0 :=
  satisfiesASG1Gluing_iff_of_hasDerivWithinAt
    (fun ξ hξ ↦ (hL ξ hξ).hasDerivAt.hasDerivWithinAt)
    (fun ξ hξ ↦ (hR ξ hξ).hasDerivAt.hasDerivWithinAt)
    (fun ξ hξ ↦ (hI ξ hξ).hasDerivAt.hasDerivWithinAt)

/-- 1-jet invariance of `SatisfiesASG1Gluing`: one-sided differentiable patch maps with equal
cross-interface and tangential derivatives along `{0} × [0, 1]` preserve AS-$G^1$ gluing. -/
theorem satisfiesASG1Gluing_of_jet_eq {G_L G_R : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2)}
    (hdL : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ (fun ζ ↦ F_L (ζ, ξ)) (Set.Iic 0) 0)
    (hdR : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ (fun ζ ↦ F_R (ζ, ξ)) (Set.Ici 0) 0)
    (hdI : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ (fun ξ' ↦ F_L (0, ξ')) (Set.Icc 0 1) ξ)
    (hL : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      derivWithin (fun ζ ↦ F_L (ζ, ξ)) (Set.Iic 0) 0 =
        derivWithin (fun ζ ↦ G_L (ζ, ξ)) (Set.Iic 0) 0)
    (hR : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      derivWithin (fun ζ ↦ F_R (ζ, ξ)) (Set.Ici 0) 0 =
        derivWithin (fun ζ ↦ G_R (ζ, ξ)) (Set.Ici 0) 0)
    (hI : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      derivWithin (fun ξ' ↦ F_L (0, ξ')) (Set.Icc 0 1) ξ =
        derivWithin (fun ξ' ↦ G_L (0, ξ')) (Set.Icc 0 1) ξ)
    (hG : SatisfiesASG1Gluing G_L G_R) : SatisfiesASG1Gluing F_L F_R := by
  rcases hG with ⟨_, αL, αR, βL, βR, hαL, hαR, hβL, hβR, hpos, hglue⟩
  exact ⟨fun ξ hξ ↦ ⟨hdL ξ hξ, hdR ξ hξ, hdI ξ hξ⟩,
    αL, αR, βL, βR, hαL, hαR, hβL, hβR, hpos, fun ξ hξ ↦ by
      rw [hL ξ hξ, hR ξ hξ, hI ξ hξ]; exact hglue ξ hξ⟩

end GluingAPI

/-- A planar analysis-suitable $G^1$ (AS-$G^1$) two-patch parametrization consists of two injective
$C^1$ patch maps on `leftParamDomain` and `rightParamDomain` agreeing pointwise along
`{0} × [0, 1]`, with nondegenerate interface Jacobian determinants on both sides, and satisfying
`SatisfiesASG1Gluing`.

Note that Jacobian nondegeneracy is imposed along the shared interface `{0} × [0, 1]`, which
suffices for the interface $C^1$-coupling and non-folding results below; interior Jacobian
nondegeneracy and disjointness of the open patch interiors are not separately asserted by this
predicate. -/
@[expose]
def IsAnalysisSuitableG1 (F_L F_R : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ ξ ∈ Set.Icc (0 : ℝ) 1, F_L (0, ξ) = F_R (0, ξ)) ∧
  ContDiffOn ℝ 1 F_L leftParamDomain ∧ ContDiffOn ℝ 1 F_R rightParamDomain ∧
  Set.InjOn F_L leftParamDomain ∧ Set.InjOn F_R rightParamDomain ∧
  (∀ ξ ∈ Set.Icc (0 : ℝ) 1,
    det2 (derivWithin (fun ζ ↦ F_L (ζ, ξ)) (Set.Iic 0) 0)
      (derivWithin (fun ξ' ↦ F_L (0, ξ')) (Set.Icc 0 1) ξ) ≠ 0 ∧
    det2 (derivWithin (fun ζ ↦ F_R (ζ, ξ)) (Set.Ici 0) 0)
      (derivWithin (fun ξ' ↦ F_L (0, ξ')) (Set.Icc 0 1) ξ) ≠ 0) ∧
  SatisfiesASG1Gluing F_L F_R

/-- Definitional formula for `IsAnalysisSuitableG1`. -/
theorem isAnalysisSuitableG1_def :
    IsAnalysisSuitableG1 = fun F_L F_R : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) ↦
      (∀ ξ ∈ Set.Icc (0 : ℝ) 1, F_L (0, ξ) = F_R (0, ξ)) ∧
      ContDiffOn ℝ 1 F_L leftParamDomain ∧ ContDiffOn ℝ 1 F_R rightParamDomain ∧
      Set.InjOn F_L leftParamDomain ∧ Set.InjOn F_R rightParamDomain ∧
      (∀ ξ ∈ Set.Icc (0 : ℝ) 1,
        det2 (derivWithin (fun ζ ↦ F_L (ζ, ξ)) (Set.Iic 0) 0)
          (derivWithin (fun ξ' ↦ F_L (0, ξ')) (Set.Icc 0 1) ξ) ≠ 0 ∧
        det2 (derivWithin (fun ζ ↦ F_R (ζ, ξ)) (Set.Ici 0) 0)
          (derivWithin (fun ξ' ↦ F_L (0, ξ')) (Set.Icc 0 1) ξ) ≠ 0) ∧
      SatisfiesASG1Gluing F_L F_R := rfl

/-- Characterization of `IsAnalysisSuitableG1`. -/
theorem isAnalysisSuitableG1_iff (F_L F_R : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2)) :
    IsAnalysisSuitableG1 F_L F_R ↔
      (∀ ξ ∈ Set.Icc (0 : ℝ) 1, F_L (0, ξ) = F_R (0, ξ)) ∧
      ContDiffOn ℝ 1 F_L leftParamDomain ∧ ContDiffOn ℝ 1 F_R rightParamDomain ∧
      Set.InjOn F_L leftParamDomain ∧ Set.InjOn F_R rightParamDomain ∧
      (∀ ξ ∈ Set.Icc (0 : ℝ) 1,
        det2 (derivWithin (fun ζ ↦ F_L (ζ, ξ)) (Set.Iic 0) 0)
          (derivWithin (fun ξ' ↦ F_L (0, ξ')) (Set.Icc 0 1) ξ) ≠ 0 ∧
        det2 (derivWithin (fun ζ ↦ F_R (ζ, ξ)) (Set.Ici 0) 0)
          (derivWithin (fun ξ' ↦ F_L (0, ξ')) (Set.Icc 0 1) ξ) ≠ 0) ∧
      SatisfiesASG1Gluing F_L F_R := Iff.rfl

section Projections

variable {F_L F_R : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2)}

/-- Interface agreement projection for `IsAnalysisSuitableG1`. -/
theorem IsAnalysisSuitableG1.interface_eq (h : IsAnalysisSuitableG1 F_L F_R) {ξ : ℝ}
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) : F_L (0, ξ) = F_R (0, ξ) := h.1 ξ hξ

/-- Left-patch $C^1$ regularity projection for `IsAnalysisSuitableG1`. -/
theorem IsAnalysisSuitableG1.contDiffOn_left (h : IsAnalysisSuitableG1 F_L F_R) :
    ContDiffOn ℝ 1 F_L leftParamDomain := h.2.1

/-- Right-patch $C^1$ regularity projection for `IsAnalysisSuitableG1`. -/
theorem IsAnalysisSuitableG1.contDiffOn_right (h : IsAnalysisSuitableG1 F_L F_R) :
    ContDiffOn ℝ 1 F_R rightParamDomain := h.2.2.1

/-- Left-patch injectivity projection for `IsAnalysisSuitableG1`. -/
theorem IsAnalysisSuitableG1.injOn_left (h : IsAnalysisSuitableG1 F_L F_R) :
    Set.InjOn F_L leftParamDomain := h.2.2.2.1

/-- Right-patch injectivity projection for `IsAnalysisSuitableG1`. -/
theorem IsAnalysisSuitableG1.injOn_right (h : IsAnalysisSuitableG1 F_L F_R) :
    Set.InjOn F_R rightParamDomain := h.2.2.2.2.1

/-- Non-vanishing left interface Jacobian determinant projection for `IsAnalysisSuitableG1`. -/
theorem IsAnalysisSuitableG1.det2_left_ne_zero (h : IsAnalysisSuitableG1 F_L F_R) {ξ : ℝ}
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    det2 (derivWithin (fun ζ ↦ F_L (ζ, ξ)) (Set.Iic 0) 0)
      (derivWithin (fun ξ' ↦ F_L (0, ξ')) (Set.Icc 0 1) ξ) ≠ 0 := (h.2.2.2.2.2.1 ξ hξ).1

/-- Non-vanishing right interface Jacobian determinant projection for `IsAnalysisSuitableG1`. -/
theorem IsAnalysisSuitableG1.det2_right_ne_zero (h : IsAnalysisSuitableG1 F_L F_R) {ξ : ℝ}
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    det2 (derivWithin (fun ζ ↦ F_R (ζ, ξ)) (Set.Ici 0) 0)
      (derivWithin (fun ξ' ↦ F_L (0, ξ')) (Set.Icc 0 1) ξ) ≠ 0 := (h.2.2.2.2.2.1 ξ hξ).2

/-- AS-$G^1$ gluing projection for `IsAnalysisSuitableG1`. -/
theorem IsAnalysisSuitableG1.satisfiesASG1Gluing (h : IsAnalysisSuitableG1 F_L F_R) :
    SatisfiesASG1Gluing F_L F_R := h.2.2.2.2.2.2

end Projections

/-! ### 3. Bilinear Patches and the Collin–Sangalli–Takacs Theorem -/

/-- Bilinear planar patch interpolating the four corner points `p₀₀`, `p₁₀`, `p₀₁`, `p₁₁` on
$[0, 1]^2$. -/
@[expose]
noncomputable def bilinearPatch (p₀₀ p₁₀ p₀₁ p₁₁ : EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 - p.1) • ((1 - p.2) • p₀₀ + p.2 • p₀₁) + p.1 • ((1 - p.2) • p₁₀ + p.2 • p₁₁)

section BilinearAPI

variable (p₀₀ p₁₀ p₀₁ p₁₁ : EuclideanSpace ℝ (Fin 2))

/-- Definitional formula for `bilinearPatch`. -/
theorem bilinearPatch_def : bilinearPatch p₀₀ p₁₀ p₀₁ p₁₁ = fun p : ℝ × ℝ ↦
    (1 - p.1) • ((1 - p.2) • p₀₀ + p.2 • p₀₁) + p.1 • ((1 - p.2) • p₁₀ + p.2 • p₁₁) := rfl

/-- Pointwise evaluation of `bilinearPatch`. -/
theorem bilinearPatch_apply (p : ℝ × ℝ) : bilinearPatch p₀₀ p₁₀ p₀₁ p₁₁ p =
    (1 - p.1) • ((1 - p.2) • p₀₀ + p.2 • p₀₁) + p.1 • ((1 - p.2) • p₁₀ + p.2 • p₁₁) := rfl

@[simp, grind =]
theorem bilinearPatch_zero_zero : bilinearPatch p₀₀ p₁₀ p₀₁ p₁₁ (0, 0) = p₀₀ := by
  simp [bilinearPatch_apply]

@[simp, grind =]
theorem bilinearPatch_one_zero : bilinearPatch p₀₀ p₁₀ p₀₁ p₁₁ (1, 0) = p₁₀ := by
  simp [bilinearPatch_apply]

@[simp, grind =]
theorem bilinearPatch_zero_one : bilinearPatch p₀₀ p₁₀ p₀₁ p₁₁ (0, 1) = p₀₁ := by
  simp [bilinearPatch_apply]

@[simp, grind =]
theorem bilinearPatch_one_one : bilinearPatch p₀₀ p₁₀ p₀₁ p₁₁ (1, 1) = p₁₁ := by
  simp [bilinearPatch_apply]

/-- Evaluation of `bilinearPatch` along the left edge `p.1 = 0`. -/
theorem bilinearPatch_zero_left (ξ : ℝ) :
    bilinearPatch p₀₀ p₁₀ p₀₁ p₁₁ (0, ξ) = (1 - ξ) • p₀₀ + ξ • p₀₁ := by
  simp [bilinearPatch_apply]

/-- Evaluation of `bilinearPatch` along the right edge `p.1 = 1`. -/
theorem bilinearPatch_one_left (ξ : ℝ) :
    bilinearPatch p₀₀ p₁₀ p₀₁ p₁₁ (1, ξ) = (1 - ξ) • p₁₀ + ξ • p₁₁ := by
  simp [bilinearPatch_apply]

/-- Every bilinear patch is smooth (`ContDiff ℝ n` for all `n : WithTop ℕ∞`, including `⊤`). -/
theorem contDiff_bilinearPatch (n : WithTop ℕ∞) :
    ContDiff ℝ n (bilinearPatch p₀₀ p₁₀ p₀₁ p₁₁) := by
  unfold bilinearPatch
  have h0 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ (1 - p.2) • p₀₀ + p.2 • p₀₁) :=
    ((contDiff_const.sub contDiff_snd).smul contDiff_const).add (contDiff_snd.smul contDiff_const)
  have h1 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ (1 - p.2) • p₁₀ + p.2 • p₁₁) :=
    ((contDiff_const.sub contDiff_snd).smul contDiff_const).add (contDiff_snd.smul contDiff_const)
  exact ((contDiff_const.sub contDiff_fst).smul h0).add (contDiff_fst.smul h1)

private theorem hasDerivAt_seg (a b : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - s) • a + s • b) (b - a) t := by
  have ha : HasDerivAt (fun s : ℝ ↦ (1 - s) • a) ((-1 : ℝ) • a) t := by
    simpa using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const a
  have hb : HasDerivAt (fun s : ℝ ↦ s • b) ((1 : ℝ) • b) t := (hasDerivAt_id t).smul_const b
  have hd : (-1 : ℝ) • a + (1 : ℝ) • b = b - a := by module
  simpa only [hd] using ha.fun_add hb

/-- Exact partial derivative of `bilinearPatch` with respect to its first parameter `ζ`. -/
theorem hasDerivAt_bilinearPatch_fst (ζ ξ : ℝ) :
    HasDerivAt (fun s ↦ bilinearPatch p₀₀ p₁₀ p₀₁ p₁₁ (s, ξ))
      ((1 - ξ) • (p₁₀ - p₀₀) + ξ • (p₁₁ - p₀₁)) ζ := by
  have h := hasDerivAt_seg ((1 - ξ) • p₀₀ + ξ • p₀₁) ((1 - ξ) • p₁₀ + ξ • p₁₁) ζ
  have hd : ((1 - ξ) • p₁₀ + ξ • p₁₁) - ((1 - ξ) • p₀₀ + ξ • p₀₁) =
      (1 - ξ) • (p₁₀ - p₀₀) + ξ • (p₁₁ - p₀₁) := by module
  rwa [hd] at h

/-- Exact partial derivative of `bilinearPatch` with respect to its second parameter `ξ`. -/
theorem hasDerivAt_bilinearPatch_snd (ζ ξ : ℝ) :
    HasDerivAt (fun t ↦ bilinearPatch p₀₀ p₁₀ p₀₁ p₁₁ (ζ, t))
      ((1 - ζ) • (p₀₁ - p₀₀) + ζ • (p₁₁ - p₁₀)) ξ :=
  ((hasDerivAt_seg p₀₀ p₀₁ ξ).const_smul (1 - ζ)).fun_add ((hasDerivAt_seg p₁₀ p₁₁ ξ).const_smul ζ)

end BilinearAPI

private theorem natDegree_affinePoly_le_one (a b : ℝ) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X).natDegree ≤ 1 :=
  Polynomial.natDegree_add_le_of_degree_le (by simp)
    (Polynomial.natDegree_mul_le.trans (by simp))

private theorem eval_affinePoly (a b x : ℝ) :
    (Polynomial.C a + Polynomial.C b * Polynomial.X).eval x = a + x * b := by
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring

private theorem hasDerivWithinAt_shiftedBilinear_fst
    (p₀₀ p₁₀ p₀₁ p₁₁ : EuclideanSpace ℝ (Fin 2)) (ξ : ℝ) :
    HasDerivWithinAt (fun ζ ↦ bilinearPatch p₀₀ p₁₀ p₀₁ p₁₁ (ζ + 1, ξ))
      ((1 - ξ) • (p₁₀ - p₀₀) + ξ • (p₁₁ - p₀₁)) (Set.Iic 0) 0 := by
  have hshift : HasDerivAt (fun s : ℝ ↦ s + 1) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).add_const (1 : ℝ)
  have hc := (hasDerivAt_bilinearPatch_fst p₀₀ p₁₀ p₀₁ p₁₁ (0 + 1) ξ).scomp 0 hshift
  rw [one_smul] at hc
  exact hc.hasDerivWithinAt

private theorem derivWithin_shiftedBilinear_fst
    (p₀₀ p₁₀ p₀₁ p₁₁ : EuclideanSpace ℝ (Fin 2)) (ξ : ℝ) :
    derivWithin (fun ζ ↦ bilinearPatch p₀₀ p₁₀ p₀₁ p₁₁ (ζ + 1, ξ)) (Set.Iic 0) 0 =
      (1 - ξ) • (p₁₀ - p₀₀) + ξ • (p₁₁ - p₀₁) :=
  (hasDerivWithinAt_shiftedBilinear_fst p₀₀ p₁₀ p₀₁ p₁₁ ξ).derivWithin (uniqueDiffWithinAt_Iic 0)

/-- Affine-tangent interface criterion for AS-$G^1$ gluing: any pair `(F_L, F_R)` whose interface
curve has constant nonzero one-sided velocity `d` and whose cross-interface one-sided derivatives
are affine in `ξ` with consistent orientation (`0 < det2 uL(ξ) d * det2 uR(ξ) d` on `[0, 1]`)
satisfies `SatisfiesASG1Gluing F_L F_R`. -/
theorem satisfiesASG1Gluing_of_affine_tangents
    {F_L F_R : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2)}
    {d uL₀ uL₁ uR₀ uR₁ : EuclideanSpace ℝ (Fin 2)} (hd : d ≠ 0)
    (hL : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun ζ ↦ F_L (ζ, ξ)) (uL₀ + ξ • uL₁) (Set.Iic 0) 0)
    (hR : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun ζ ↦ F_R (ζ, ξ)) (uR₀ + ξ • uR₁) (Set.Ici 0) 0)
    (hI : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun ξ' ↦ F_L (0, ξ')) d (Set.Icc 0 1) ξ)
    (hpos : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      0 < det2 (uL₀ + ξ • uL₁) d * det2 (uR₀ + ξ • uR₁) d) :
    SatisfiesASG1Gluing F_L F_R := by
  obtain ⟨n, hnd⟩ := exists_det2_eq_one hd
  let αL := Polynomial.C (det2 uL₀ d) + Polynomial.C (det2 uL₁ d) * Polynomial.X
  let αR := Polynomial.C (det2 uR₀ d) + Polynomial.C (det2 uR₁ d) * Polynomial.X
  let βL := Polynomial.C (det2 n uL₀) + Polynomial.C (det2 n uL₁) * Polynomial.X
  let βR := Polynomial.C (det2 n uR₀) + Polynomial.C (det2 n uR₁) * Polynomial.X
  have hαL : ∀ ξ, αL.eval ξ = det2 (uL₀ + ξ • uL₁) d := fun ξ ↦ by
    dsimp only [αL]; rw [eval_affinePoly]; simp only [det2_add_left, det2_smul_left]
  have hαR : ∀ ξ, αR.eval ξ = det2 (uR₀ + ξ • uR₁) d := fun ξ ↦ by
    dsimp only [αR]; rw [eval_affinePoly]; simp only [det2_add_left, det2_smul_left]
  have hβL : ∀ ξ, βL.eval ξ = det2 n (uL₀ + ξ • uL₁) := fun ξ ↦ by
    dsimp only [βL]; rw [eval_affinePoly]; simp only [det2_add_right, det2_smul_right]
  have hβR : ∀ ξ, βR.eval ξ = det2 n (uR₀ + ξ • uR₁) := fun ξ ↦ by
    dsimp only [βR]; rw [eval_affinePoly]; simp only [det2_add_right, det2_smul_right]
  refine satisfiesASG1Gluing_of_hasDerivWithinAt hL hR hI
    (αL := αL) (αR := αR) (βL := βL) (βR := βR)
    (natDegree_affinePoly_le_one _ _) (natDegree_affinePoly_le_one _ _)
    (natDegree_affinePoly_le_one _ _) (natDegree_affinePoly_le_one _ _)
    (fun ξ hξ ↦ by rw [hαL ξ, hαR ξ]; exact hpos ξ hξ) fun ξ _ ↦ ?_
  have hvL : uL₀ + ξ • uL₁ = αL.eval ξ • n + βL.eval ξ • d := by
    rw [hαL ξ, hβL ξ]; exact eq_det2_smul_add_det2_smul hnd _
  have hvR : uR₀ + ξ • uR₁ = αR.eval ξ • n + βR.eval ξ • d := by
    rw [hαR ξ, hβR ξ]; exact eq_det2_smul_add_det2_smul hnd _
  rw [hvL, hvR]; module

/-- Collin–Sangalli–Takacs (2016) bilinear gluing theorem: any pair of matching bilinear patches
sharing a nondegenerate interface segment `[q₀, q₁]` (`q₁ - q₀ ≠ 0`) with consistent cross-
interface orientation satisfies `SatisfiesASG1Gluing`. -/
theorem satisfiesASG1Gluing_bilinear
    (pL00 q₀ pL01 q₁ pR10 pR11 : EuclideanSpace ℝ (Fin 2)) (hd : q₁ - q₀ ≠ 0)
    (hpos : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      0 < det2 ((1 - ξ) • (q₀ - pL00) + ξ • (q₁ - pL01)) (q₁ - q₀) *
          det2 ((1 - ξ) • (pR10 - q₀) + ξ • (pR11 - q₁)) (q₁ - q₀)) :
    SatisfiesASG1Gluing
      (fun p : ℝ × ℝ ↦ bilinearPatch pL00 q₀ pL01 q₁ (p.1 + 1, p.2))
      (bilinearPatch q₀ pR10 q₁ pR11) := by
  have haffL : ∀ ξ : ℝ, (1 - ξ) • (q₀ - pL00) + ξ • (q₁ - pL01) =
      (q₀ - pL00) + ξ • ((q₁ - pL01) - (q₀ - pL00)) := fun _ ↦ by module
  have haffR : ∀ ξ : ℝ, (1 - ξ) • (pR10 - q₀) + ξ • (pR11 - q₁) =
      (pR10 - q₀) + ξ • ((pR11 - q₁) - (pR10 - q₀)) := fun _ ↦ by module
  refine satisfiesASG1Gluing_of_affine_tangents (d := q₁ - q₀)
    (uL₀ := q₀ - pL00) (uL₁ := (q₁ - pL01) - (q₀ - pL00))
    (uR₀ := pR10 - q₀) (uR₁ := (pR11 - q₁) - (pR10 - q₀)) hd
    (fun ξ _ ↦ haffL ξ ▸ hasDerivWithinAt_shiftedBilinear_fst pL00 q₀ pL01 q₁ ξ)
    (fun ξ _ ↦ haffR ξ ▸ (hasDerivAt_bilinearPatch_fst q₀ pR10 q₁ pR11 0 ξ).hasDerivWithinAt)
    (fun ξ _ ↦ by
      simpa using (hasDerivAt_bilinearPatch_snd pL00 q₀ pL01 q₁ (0 + 1) ξ).hasDerivWithinAt)
    (fun ξ hξ ↦ by rw [← haffL ξ, ← haffR ξ]; exact hpos ξ hξ)

/-- Collin–Sangalli–Takacs (2016) full bilinear AS-$G^1$ theorem: two matching injective bilinear
patches sharing a nondegenerate interface segment with consistent orientation form an
`IsAnalysisSuitableG1` two-patch parametrization. -/
theorem isAnalysisSuitableG1_bilinear
    (pL00 q₀ pL01 q₁ pR10 pR11 : EuclideanSpace ℝ (Fin 2)) (hd : q₁ - q₀ ≠ 0)
    (hpos : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      0 < det2 ((1 - ξ) • (q₀ - pL00) + ξ • (q₁ - pL01)) (q₁ - q₀) *
          det2 ((1 - ξ) • (pR10 - q₀) + ξ • (pR11 - q₁)) (q₁ - q₀))
    (hinjL : Set.InjOn (fun p : ℝ × ℝ ↦ bilinearPatch pL00 q₀ pL01 q₁ (p.1 + 1, p.2))
      leftParamDomain)
    (hinjR : Set.InjOn (bilinearPatch q₀ pR10 q₁ pR11) rightParamDomain) :
    IsAnalysisSuitableG1
      (fun p : ℝ × ℝ ↦ bilinearPatch pL00 q₀ pL01 q₁ (p.1 + 1, p.2))
      (bilinearPatch q₀ pR10 q₁ pR11) := by
  refine ⟨fun ξ _ ↦ by simp [bilinearPatch_apply],
    ((contDiff_bilinearPatch pL00 q₀ pL01 q₁ 1).comp
      ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)).contDiffOn,
    (contDiff_bilinearPatch q₀ pR10 q₁ pR11 1).contDiffOn,
    hinjL, hinjR, fun ξ hξ ↦ ?_,
    satisfiesASG1Gluing_bilinear pL00 q₀ pL01 q₁ pR10 pR11 hd hpos⟩
  have hdL := derivWithin_shiftedBilinear_fst pL00 q₀ pL01 q₁ ξ
  have hdR : derivWithin (fun ζ ↦ bilinearPatch q₀ pR10 q₁ pR11 (ζ, ξ)) (Set.Ici 0) 0 =
      (1 - ξ) • (pR10 - q₀) + ξ • (pR11 - q₁) :=
    (hasDerivAt_bilinearPatch_fst q₀ pR10 q₁ pR11 0 ξ).hasDerivWithinAt.derivWithin
      (uniqueDiffWithinAt_Ici 0)
  have hdI : derivWithin (fun ξ' ↦ bilinearPatch pL00 q₀ pL01 q₁ (0 + 1, ξ')) (Set.Icc 0 1) ξ =
      q₁ - q₀ := by
    simpa using (hasDerivAt_bilinearPatch_snd pL00 q₀ pL01 q₁ (0 + 1) ξ).hasDerivWithinAt
      |>.derivWithin (uniqueDiffOn_Icc zero_lt_one ξ hξ)
  rw [hdL, hdR, hdI]
  exact ⟨left_ne_zero_of_mul (ne_of_gt (hpos ξ hξ)), right_ne_zero_of_mul (ne_of_gt (hpos ξ hξ))⟩

/-! ### 4. Scalar $C^1$-Coupling Identity on AS-$G^1$ Interfaces -/

/-- Determinant compatibility law implied by `αR • vL - αL • vR + β • w = 0`. -/
theorem det2_gluing_eq {αL αR β : ℝ} {vL vR w : EuclideanSpace ℝ (Fin 2)}
    (hglue : αR • vL - αL • vR + β • w = 0) : αR * det2 vL w = αL * det2 vR w := by
  have h := congrArg (fun u ↦ det2 u w) hglue
  simp only [det2_add_left, det2_sub_left, det2_smul_left, det2_self, mul_zero, add_zero,
    det2_zero_left] at h
  linarith

/-- Necessary orientation condition for `SatisfiesASG1Gluing`: the product of cross-interface
Jacobian determinants along `{0} × [0, 1]` is everywhere nonnegative. -/
theorem det2_mul_det2_nonneg_of_satisfiesASG1Gluing
    {F_L F_R : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2)}
    (h : SatisfiesASG1Gluing F_L F_R) {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ det2 (derivWithin (fun ζ ↦ F_L (ζ, ξ)) (Set.Iic 0) 0)
          (derivWithin (fun ξ' ↦ F_L (0, ξ')) (Set.Icc 0 1) ξ) *
        det2 (derivWithin (fun ζ ↦ F_R (ζ, ξ)) (Set.Ici 0) 0)
          (derivWithin (fun ξ' ↦ F_L (0, ξ')) (Set.Icc 0 1) ξ) := by
  rcases h with ⟨_, αL, αR, _, _, _, _, _, _, hpos, hglue⟩
  have hdet := det2_gluing_eq (hglue ξ hξ)
  have hαpos := hpos ξ hξ
  have hsq : 0 < αR.eval ξ ^ 2 := sq_pos_of_ne_zero (fun h0 ↦ by simp [h0] at hαpos)
  set dL := det2 (derivWithin (fun ζ ↦ F_L (ζ, ξ)) (Set.Iic 0) 0)
    (derivWithin (fun ξ' ↦ F_L (0, ξ')) (Set.Icc 0 1) ξ)
  set dR := det2 (derivWithin (fun ζ ↦ F_R (ζ, ξ)) (Set.Ici 0) 0)
    (derivWithin (fun ξ' ↦ F_L (0, ξ')) (Set.Icc 0 1) ξ)
  have hid : αR.eval ξ ^ 2 * (dL * dR) = (αL.eval ξ * αR.eval ξ) * dR ^ 2 := by
    calc αR.eval ξ ^ 2 * (dL * dR) = (αR.eval ξ * dL) * (αR.eval ξ * dR) := by ring
      _ = (αL.eval ξ * dR) * (αR.eval ξ * dR) := by rw [hdet]
      _ = (αL.eval ξ * αR.eval ξ) * dR ^ 2 := by ring
  exact nonneg_of_mul_nonneg_right (by rw [hid]; exact mul_nonneg hαpos.le (sq_nonneg dR)) hsq

/-- Strict orientation consistency for `IsAnalysisSuitableG1`: the product of cross-interface
Jacobian determinants along `{0} × [0, 1]` is everywhere strictly positive (local non-folding). -/
theorem det2_mul_det2_pos_of_isAnalysisSuitableG1
    {F_L F_R : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2)}
    (h : IsAnalysisSuitableG1 F_L F_R) {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    0 < det2 (derivWithin (fun ζ ↦ F_L (ζ, ξ)) (Set.Iic 0) 0)
          (derivWithin (fun ξ' ↦ F_L (0, ξ')) (Set.Icc 0 1) ξ) *
        det2 (derivWithin (fun ζ ↦ F_R (ζ, ξ)) (Set.Ici 0) 0)
          (derivWithin (fun ξ' ↦ F_L (0, ξ')) (Set.Icc 0 1) ξ) :=
  lt_of_le_of_ne (det2_mul_det2_nonneg_of_satisfiesASG1Gluing h.satisfiesASG1Gluing hξ)
    (Ne.symm (mul_ne_zero (h.det2_left_ne_zero hξ) (h.det2_right_ne_zero hξ)))

/-- Pointwise scalar $C^1$-coupling identity: any continuous linear functional `L` applied to
`αR • vL - αL • vR + β • w = 0` satisfies `αR * L vL - αL * L vR + β * L w = 0`. -/
theorem c1_gluing_of_hasFDerivAt
    {αL αR β : ℝ} {vL vR w : EuclideanSpace ℝ (Fin 2)}
    (hglue : αR • vL - αL • vR + β • w = 0)
    (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) : αR * L vL - αL * L vR + β * L w = 0 := by
  simpa [map_add, map_sub, map_smul, smul_eq_mul] using congrArg L hglue

/-- Global scalar $C^1$-coupling along an AS-$G^1$ interface: the geometry's degree-`≤ 1` gluing
polynomials `(αL, αR, βL, βR)` uniformly couple the parametric directional derivatives of every
physical function `φ : ℝ² → ℝ` differentiable along the interface curve `F_L(0, ·)`. -/
theorem c1_gluing_of_asg1
    {F_L F_R : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2)}
    (hEq : ∀ ξ ∈ Set.Icc (0 : ℝ) 1, F_L (0, ξ) = F_R (0, ξ))
    (hasg1 : SatisfiesASG1Gluing F_L F_R) :
    ∃ (αL αR βL βR : Polynomial ℝ),
      αL.natDegree ≤ 1 ∧ αR.natDegree ≤ 1 ∧ βL.natDegree ≤ 1 ∧ βR.natDegree ≤ 1 ∧
      (∀ ξ ∈ Set.Icc (0 : ℝ) 1, 0 < αL.eval ξ * αR.eval ξ) ∧
      ∀ (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
        (∀ ξ ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ φ (F_L (0, ξ))) →
        ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
          (αR.eval ξ) * derivWithin (fun ζ ↦ φ (F_L (ζ, ξ))) (Set.Iic 0) 0 -
          (αL.eval ξ) * derivWithin (fun ζ ↦ φ (F_R (ζ, ξ))) (Set.Ici 0) 0 +
          (αL.eval ξ * βR.eval ξ - αR.eval ξ * βL.eval ξ) *
            derivWithin (fun ξ' ↦ φ (F_L (0, ξ'))) (Set.Icc 0 1) ξ = 0 := by
  rcases hasg1 with ⟨hdiff, αL, αR, βL, βR, hαL, hαR, hβL, hβR, hpos, hglue⟩
  refine ⟨αL, αR, βL, βR, hαL, hαR, hβL, hβR, hpos, fun φ hφ ξ hξ ↦ ?_⟩
  obtain ⟨hL, hR, hI⟩ := hdiff ξ hξ
  have hfL := (hφ ξ hξ).hasFDerivAt
  have hfR : HasFDerivAt φ (fderiv ℝ φ (F_L (0, ξ))) (F_R (0, ξ)) := hEq ξ hξ ▸ hfL
  have hcL : derivWithin (fun ζ ↦ φ (F_L (ζ, ξ))) (Set.Iic 0) 0 =
      fderiv ℝ φ (F_L (0, ξ)) (derivWithin (fun ζ ↦ F_L (ζ, ξ)) (Set.Iic 0) 0) :=
    (hfL.comp_hasDerivWithinAt 0 hL.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Iic 0)
  have hcR : derivWithin (fun ζ ↦ φ (F_R (ζ, ξ))) (Set.Ici 0) 0 =
      fderiv ℝ φ (F_L (0, ξ)) (derivWithin (fun ζ ↦ F_R (ζ, ξ)) (Set.Ici 0) 0) :=
    (hfR.comp_hasDerivWithinAt 0 hR.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Ici 0)
  have hcI : derivWithin (fun ξ' ↦ φ (F_L (0, ξ'))) (Set.Icc 0 1) ξ =
      fderiv ℝ φ (F_L (0, ξ)) (derivWithin (fun ξ' ↦ F_L (0, ξ')) (Set.Icc 0 1) ξ) :=
    (hfL.comp_hasDerivWithinAt ξ hI.hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Icc zero_lt_one ξ hξ)
  rw [hcL, hcR, hcI]
  exact c1_gluing_of_hasFDerivAt (hglue ξ hξ) (fderiv ℝ φ (F_L (0, ξ)))

/-- Converse $C^1$-coupling theorem: if `αR • vL - αL • vR + β • w = 0` with `αR ≠ 0` and
nondegenerate Jacobian `det2 vL w ≠ 0`, then any two functionals `L_L, L_R : ℝ² →L[ℝ] ℝ` agreeing
along `w` and satisfying `αR * L_L vL - αL * L_R vR + β * L_L w = 0` must coincide. -/
theorem eq_of_c1_gluing
    {αL αR β : ℝ} {vL vR w : EuclideanSpace ℝ (Fin 2)}
    (hglue : αR • vL - αL • vR + β • w = 0)
    (hαR : αR ≠ 0) (hdet : det2 vL w ≠ 0)
    {L_L L_R : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hw : L_L w = L_R w) (hscalar : αR * L_L vL - αL * L_R vR + β * L_L w = 0) :
    L_L = L_R := by
  have hR : αR * L_R vL - αL * L_R vR + β * L_R w = 0 := c1_gluing_of_hasFDerivAt hglue L_R
  rw [hw] at hscalar
  have hvL : L_L vL = L_R vL :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by rw [mul_sub]; linarith)).resolve_left hαR)
  ext x
  have hx : det2 vL w • x = det2 vL x • w - det2 w x • vL := sub_eq_zero.mp (by calc
    det2 vL w • x - (det2 vL x • w - det2 w x • vL)
        = det2 w x • vL - det2 vL x • w + det2 vL w • x := by abel
    _ = 0 := det2_cramer_identity vL w x)
  have hLx : det2 vL w * L_L x = det2 vL x * L_L w - det2 w x * L_L vL := by
    simpa [map_sub, map_smul, smul_eq_mul] using congrArg L_L hx
  have hRx : det2 vL w * L_R x = det2 vL x * L_R w - det2 w x * L_R vL := by
    simpa [map_sub, map_smul, smul_eq_mul] using congrArg L_R hx
  exact mul_left_cancel₀ hdet (by rw [hLx, hRx, hw, hvL])

/-! ### 5. Positive and Negative Sharpness Witnesses -/

/-- Non-vacuity witness: there exists a genuinely non-rectangular trapezoidal bilinear AS-$G^1$
two-patch parametrization whose left and right corner angles are both non-orthogonal. -/
theorem exists_trapezoidal_isAnalysisSuitableG1 :
    ∃ F_L F_R : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2),
      IsAnalysisSuitableG1 F_L F_R ∧
      inner ℝ (F_L (-1, 1) - F_L (-1, 0)) (F_L (0, 0) - F_L (-1, 0)) ≠ 0 ∧
      inner ℝ (F_R (1, 0) - F_R (0, 0)) (F_R (0, 1) - F_R (0, 0)) ≠ 0 := by
  let q₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let q₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let pL00 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  let pL01 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, 1]
  let pR10 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  let pR11 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let F_L := fun p : ℝ × ℝ ↦ bilinearPatch pL00 q₀ pL01 q₁ (p.1 + 1, p.2)
  let F_R := bilinearPatch q₀ pR10 q₁ pR11
  have hFL0 : ∀ p, F_L p 0 = p.1 * (1 + p.2) := fun p ↦ by
    simp [F_L, bilinearPatch_apply, pL00, q₀, pL01, q₁]; ring
  have hFL1 : ∀ p, F_L p 1 = p.2 := fun p ↦ by
    simp [F_L, bilinearPatch_apply, pL00, q₀, pL01, q₁]; ring
  have hFR0 : ∀ p, F_R p 0 = p.1 * (2 - p.2) := fun p ↦ by
    simp [F_R, bilinearPatch_apply, q₀, pR10, q₁, pR11]; ring
  have hFR1 : ∀ p, F_R p 1 = p.1 + p.2 := fun p ↦ by
    simp [F_R, bilinearPatch_apply, q₀, pR10, q₁, pR11]; ring
  refine ⟨F_L, F_R, isAnalysisSuitableG1_bilinear pL00 q₀ pL01 q₁ pR10 pR11 ?_ ?_ ?_ ?_, ?_, ?_⟩
  · intro h; have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simp [q₀, q₁] at h1
  · intro ξ hξ
    have hL : det2 ((1 - ξ) • (q₀ - pL00) + ξ • (q₁ - pL01)) (q₁ - q₀) = 1 + ξ := by
      simp [det2_apply, pL00, q₀, pL01, q₁]; ring
    have hR : det2 ((1 - ξ) • (pR10 - q₀) + ξ • (pR11 - q₁)) (q₁ - q₀) = 2 - ξ := by
      simp [det2_apply, q₀, pR10, q₁, pR11]; ring
    rw [hL, hR]; nlinarith [hξ.1, hξ.2]
  · intro p hp q _ hpq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hpq
    rw [hFL0 p, hFL0 q] at h0; rw [hFL1 p, hFL1 q] at h1
    have hpos : 0 < 1 + p.2 := by linarith [(mem_leftParamDomain_iff p).mp hp |>.2.1]
    exact Prod.ext (mul_right_cancel₀ hpos.ne' (h1 ▸ h0)) h1
  · intro p hp q hq hpq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hpq
    rw [hFR0 p, hFR0 q] at h0; rw [hFR1 p, hFR1 q] at h1
    have hp2 : p.2 ≤ 1 := (mem_rightParamDomain_iff p).mp hp |>.2.2
    have hq1 : 0 ≤ q.1 := (mem_rightParamDomain_iff q).mp hq |>.1.1
    have hfac : (p.1 - q.1) * (2 - p.2 + q.1) = 0 := by nlinarith
    have hfst : p.1 = q.1 := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (by linarith))
    exact Prod.ext hfst (by linarith)
  · simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      PiLp.sub_apply, hFL0, hFL1, star_trivial]; norm_num
  · simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      PiLp.sub_apply, hFR0, hFR1, star_trivial]; norm_num

/-- Negative orientation sharpness witness: a folded pair of matching injective bilinear patches
mapping to the same side of the interface satisfies all regularity and injectivity axioms of
`IsAnalysisSuitableG1` yet fails `SatisfiesASG1Gluing`. -/
theorem exists_not_satisfiesASG1Gluing_opposite_orientation :
    ∃ F_L F_R : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2),
      (∀ ξ ∈ Set.Icc (0 : ℝ) 1, F_L (0, ξ) = F_R (0, ξ)) ∧
      ContDiffOn ℝ 1 F_L leftParamDomain ∧ ContDiffOn ℝ 1 F_R rightParamDomain ∧
      Set.InjOn F_L leftParamDomain ∧ Set.InjOn F_R rightParamDomain ∧
      ¬ SatisfiesASG1Gluing F_L F_R := by
  let q₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
  let q₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let p0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  let p1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
  let F_L := fun p : ℝ × ℝ ↦ bilinearPatch p0 q₀ p1 q₁ (p.1 + 1, p.2)
  let F_R := bilinearPatch q₀ p0 q₁ p1
  have hFL0 : ∀ p, F_L p 0 = p.1 := fun p ↦ by simp [F_L, bilinearPatch_apply, p0, q₀, p1, q₁]; ring
  have hFL1 : ∀ p, F_L p 1 = p.2 := fun p ↦ by simp [F_L, bilinearPatch_apply, p0, q₀, p1, q₁]; ring
  have hFR0 : ∀ p, F_R p 0 = -p.1 := fun p ↦ by
    simp [F_R, bilinearPatch_apply, p0, q₀, p1, q₁]; ring
  have hFR1 : ∀ p, F_R p 1 = p.2 := fun p ↦ by simp [F_R, bilinearPatch_apply, p0, q₀, p1, q₁]; ring
  refine ⟨F_L, F_R, fun ξ _ ↦ by simp [F_L, F_R, bilinearPatch_apply],
    ((contDiff_bilinearPatch p0 q₀ p1 q₁ 1).comp
      ((contDiff_fst.add contDiff_const).prodMk contDiff_snd)).contDiffOn,
    (contDiff_bilinearPatch q₀ p0 q₁ p1 1).contDiffOn, ?_, ?_, ?_⟩
  · intro p _ q _ hpq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hpq
    rw [hFL0 p, hFL0 q] at h0; rw [hFL1 p, hFL1 q] at h1; exact Prod.ext h0 h1
  · intro p _ q _ hpq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hpq
    rw [hFR0 p, hFR0 q] at h0; rw [hFR1 p, hFR1 q] at h1; exact Prod.ext (by linarith) h1
  · intro hasg1
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hnonneg := det2_mul_det2_nonneg_of_satisfiesASG1Gluing hasg1 h0mem
    have hdL : derivWithin (fun ζ ↦ F_L (ζ, 0)) (Set.Iic 0) 0 = q₀ - p0 := by
      simpa [F_L] using derivWithin_shiftedBilinear_fst p0 q₀ p1 q₁ 0
    have hdR : derivWithin (fun ζ ↦ F_R (ζ, 0)) (Set.Ici 0) 0 = p0 - q₀ := by
      simpa [F_R] using (hasDerivAt_bilinearPatch_fst q₀ p0 q₁ p1 0 0).hasDerivWithinAt.derivWithin
        (uniqueDiffWithinAt_Ici 0)
    have hdI : derivWithin (fun ξ' ↦ F_L (0, ξ')) (Set.Icc 0 1) 0 = q₁ - q₀ := by
      simpa [F_L] using (hasDerivAt_bilinearPatch_snd p0 q₀ p1 q₁ (0 + 1) 0).hasDerivWithinAt
        |>.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 h0mem)
    rw [hdL, hdR, hdI] at hnonneg
    have hval : det2 (q₀ - p0) (q₁ - q₀) * det2 (p0 - q₀) (q₁ - q₀) = -1 := by
      simp [det2_apply, q₀, q₁, p0]
    linarith

private theorem eval_eq_linear_of_natDegree_le_one {p : Polynomial ℝ} (hp : p.natDegree ≤ 1)
    (x : ℝ) : p.eval x = p.coeff 0 + p.coeff 1 * x := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]; simp [Finset.sum_range_succ]

/-- Negative degree sharpness witness: there exist two consistently oriented injective $C^1$
patches sharing $\{0\} \times [0, 1]$ whose cross-interface Jacobian ratio is $1 + \xi^2$, for
which no degree-`≤ 1` gluing polynomials with `0 < αL * αR` on `[0, 1]` exist. -/
theorem exists_not_satisfiesASG1Gluing_nonlinear :
    ∃ F_L F_R : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2),
      (∀ ξ ∈ Set.Icc (0 : ℝ) 1, F_L (0, ξ) = F_R (0, ξ)) ∧
      ContDiffOn ℝ 1 F_L leftParamDomain ∧ ContDiffOn ℝ 1 F_R rightParamDomain ∧
      Set.InjOn F_L leftParamDomain ∧ Set.InjOn F_R rightParamDomain ∧
      (∀ ξ ∈ Set.Icc (0 : ℝ) 1,
        0 < det2 (derivWithin (fun ζ ↦ F_L (ζ, ξ)) (Set.Iic 0) 0)
              (derivWithin (fun ξ' ↦ F_L (0, ξ')) (Set.Icc 0 1) ξ) *
            det2 (derivWithin (fun ζ ↦ F_R (ζ, ξ)) (Set.Ici 0) 0)
              (derivWithin (fun ξ' ↦ F_L (0, ξ')) (Set.Icc 0 1) ξ)) ∧
      ¬ SatisfiesASG1Gluing F_L F_R := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let F_L := fun p : ℝ × ℝ ↦ p.1 • e₀ + p.2 • e₁
  let F_R := fun p : ℝ × ℝ ↦ ((1 + p.2 ^ 2) * p.1) • e₀ + p.2 • e₁
  have hdL : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun ζ ↦ F_L (ζ, ξ)) e₀ (Set.Iic 0) 0 := fun ξ _ ↦ by
    simpa [F_L] using (((hasDerivAt_id (0 : ℝ)).smul_const e₀).add_const (ξ • e₁)).hasDerivWithinAt
  have hdR : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun ζ ↦ F_R (ζ, ξ)) ((1 + ξ ^ 2) • e₀) (Set.Ici 0) 0 := fun ξ _ ↦ by
    have h1 : HasDerivAt (fun ζ : ℝ ↦ (1 + ξ ^ 2) * ζ) (1 + ξ ^ 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (1 + ξ ^ 2)
    simpa [F_R] using ((h1.smul_const e₀).add_const (ξ • e₁)).hasDerivWithinAt
  have hdI : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun ξ' ↦ F_L (0, ξ')) e₁ (Set.Icc 0 1) ξ := fun ξ _ ↦ by
    simpa [F_L] using ((hasDerivAt_id ξ).smul_const e₁).hasDerivWithinAt
  have hdet01 : det2 e₀ e₁ = 1 := by simp [det2_apply, e₀, e₁]
  refine ⟨F_L, F_R, fun ξ _ ↦ by simp [F_L, F_R],
    ((contDiff_fst.smul contDiff_const).add (contDiff_snd.smul contDiff_const)).contDiffOn,
    ((((contDiff_const.add (contDiff_snd.pow 2)).mul contDiff_fst).smul contDiff_const).add
      (contDiff_snd.smul contDiff_const)).contDiffOn, ?_, ?_, ?_, ?_⟩
  · intro p _ q _ hpq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hpq
    simp only [F_L, e₀, e₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, zero_add] at h0 h1
    exact Prod.ext h0 h1
  · intro p _ q _ hpq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hpq
    simp only [F_R, e₀, e₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, zero_add] at h0 h1
    have hpos : 0 < 1 + p.2 ^ 2 := by positivity
    exact Prod.ext (mul_left_cancel₀ hpos.ne' (h1 ▸ h0)) h1
  · intro ξ hξ
    rw [(hdL ξ hξ).derivWithin (uniqueDiffWithinAt_Iic 0),
      (hdR ξ hξ).derivWithin (uniqueDiffWithinAt_Ici 0),
      (hdI ξ hξ).derivWithin (uniqueDiffOn_Icc zero_lt_one ξ hξ), det2_smul_left, hdet01]
    positivity
  · intro hasg1
    rcases (satisfiesASG1Gluing_iff_of_hasDerivWithinAt hdL hdR hdI).mp hasg1 with
      ⟨αL, αR, βL, βR, hαL, hαR, _, _, hpos, hglue⟩
    have heq : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
        αR.coeff 0 + αR.coeff 1 * ξ = (αL.coeff 0 + αL.coeff 1 * ξ) * (1 + ξ ^ 2) := fun ξ hξ ↦ by
      have hdet := det2_gluing_eq (hglue ξ hξ)
      rw [det2_smul_left, hdet01, mul_one, eval_eq_linear_of_natDegree_le_one hαR ξ,
        eval_eq_linear_of_natDegree_le_one hαL ξ] at hdet
      linarith
    have h0 := heq 0 ⟨le_rfl, zero_le_one⟩
    have h1 := heq (1 / 3) ⟨by norm_num, by norm_num⟩
    have h2 := heq (2 / 3) ⟨by norm_num, by norm_num⟩
    have h3 := heq 1 ⟨zero_le_one, le_rfl⟩
    have ha0 : αL.coeff 0 = 0 := by linarith
    have hpos0 := hpos 0 ⟨le_rfl, zero_le_one⟩
    rw [eval_eq_linear_of_natDegree_le_one hαL 0, eval_eq_linear_of_natDegree_le_one hαR 0,
      ha0] at hpos0
    simp only [mul_zero, zero_add, zero_mul, lt_self_iff_false] at hpos0

/-- Differentiability sharpness witness: a step map discontinuous across `ζ = 0` cannot satisfy
`SatisfiesASG1Gluing` despite having totalized `derivWithin = 0`. -/
theorem exists_discontinuous_not_satisfiesASG1Gluing :
    ∃ F : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2), ¬ SatisfiesASG1Gluing F F := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let F : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) := fun p ↦ if p.1 = 0 then 0 else e₀
  refine ⟨F, fun h ↦ ?_⟩
  have hcont : ContinuousWithinAt (fun ζ ↦ F (ζ, 0)) (Set.Ici 0) 0 :=
    (h.1 0 ⟨le_rfl, zero_le_one⟩).2.1.continuousWithinAt
  have htend : Filter.Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop
      (nhdsWithin 0 (Set.Ici 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat
      (Filter.Eventually.of_forall fun n ↦ show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity)
  have hlim : Filter.Tendsto (fun n : ℕ ↦ F (1 / ((n : ℝ) + 1), 0)) Filter.atTop
      (nhds (F (0, 0))) := hcont.tendsto.comp htend
  have hconst : (fun n : ℕ ↦ F (1 / ((n : ℝ) + 1), 0)) = fun _ ↦ e₀ :=
    funext fun n ↦ ite_eq_right (div_ne_zero one_ne_zero (by positivity))
  rw [hconst] at hlim
  have heq : e₀ = (0 : EuclideanSpace ℝ (Fin 2)) := by
    have h1 := tendsto_nhds_unique tendsto_const_nhds hlim
    simpa [F] using h1
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  simp [e₀] at h0

/-- Non-folding Jacobian sharpness witness: the smooth injective folded cubic pair
`F_L(ζ, ξ) = (ζ³, ξ)` and `F_R(ζ, ξ) = (-ζ³, ξ)` satisfies interface agreement, `C¹` regularity,
injectivity, and `SatisfiesASG1Gluing`, yet fails `IsAnalysisSuitableG1` because its interface
Jacobian determinant vanishes. -/
theorem exists_folded_cubic_not_isAnalysisSuitableG1 :
    ∃ F_L F_R : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2),
      (∀ ξ ∈ Set.Icc (0 : ℝ) 1, F_L (0, ξ) = F_R (0, ξ)) ∧
      ContDiffOn ℝ 1 F_L leftParamDomain ∧ ContDiffOn ℝ 1 F_R rightParamDomain ∧
      Set.InjOn F_L leftParamDomain ∧ Set.InjOn F_R rightParamDomain ∧
      SatisfiesASG1Gluing F_L F_R ∧ ¬ IsAnalysisSuitableG1 F_L F_R := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let F_L : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) := fun p ↦ (p.1 * p.1 * p.1) • e₀ + p.2 • e₁
  let F_R : (ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) := fun p ↦ (-(p.1 * p.1 * p.1)) • e₀ + p.2 • e₁
  have hc3 : HasDerivAt (fun ζ : ℝ ↦ ζ * ζ * ζ) 0 0 := by
    have hid : HasDerivAt (fun ζ : ℝ ↦ ζ) 1 (0 : ℝ) := hasDerivAt_id 0
    have h2 : HasDerivAt (fun ζ : ℝ ↦ ζ * ζ) (1 * 0 + 0 * 1) 0 := hid.mul hid
    have h3 : HasDerivAt (fun ζ : ℝ ↦ ζ * ζ * ζ) ((1 * 0 + 0 * 1) * 0 + (0 * 0) * 1) 0 :=
      h2.mul hid
    simpa using h3
  have hdL : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun ζ ↦ F_L (ζ, ξ)) 0 (Set.Iic 0) 0 := fun ξ _ ↦ by
    simpa [F_L] using ((hc3.smul_const e₀).add_const (ξ • e₁)).hasDerivWithinAt
  have hdR : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun ζ ↦ F_R (ζ, ξ)) 0 (Set.Ici 0) 0 := fun ξ _ ↦ by
    simpa [F_R] using ((hc3.neg.smul_const e₀).add_const (ξ • e₁)).hasDerivWithinAt
  have hdI : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun ξ' ↦ F_L (0, ξ')) e₁ (Set.Icc 0 1) ξ := fun ξ _ ↦ by
    simpa [F_L] using ((hasDerivAt_id ξ).smul_const e₁).hasDerivWithinAt
  have hcube_inj : ∀ a b : ℝ, a * a * a = b * b * b → a = b := fun a b h ↦ by
    have hfac : (a - b) * ((a + b / 2) ^ 2 + 3 / 4 * b ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hab | hsq
    · linarith
    · have hb : b = 0 := by nlinarith [sq_nonneg (a + b / 2), sq_nonneg b]
      subst hb; nlinarith [sq_nonneg a]
  refine ⟨F_L, F_R, fun ξ _ ↦ by simp [F_L, F_R],
    ((((contDiff_fst.mul contDiff_fst).mul contDiff_fst).smul contDiff_const).add
      (contDiff_snd.smul contDiff_const)).contDiffOn,
    (((((contDiff_fst.mul contDiff_fst).mul contDiff_fst).neg).smul contDiff_const).add
      (contDiff_snd.smul contDiff_const)).contDiffOn, ?_, ?_, ?_, ?_⟩
  · intro p _ q _ hpq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hpq
    simp only [F_L, e₀, e₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, zero_add] at h0 h1
    exact Prod.ext (hcube_inj p.1 q.1 h0) h1
  · intro p _ q _ hpq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hpq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hpq
    simp only [F_R, e₀, e₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero, zero_add] at h0 h1
    exact Prod.ext (hcube_inj p.1 q.1 (neg_inj.mp h0)) h1
  · exact satisfiesASG1Gluing_of_hasDerivWithinAt hdL hdR hdI (αL := 1) (αR := 1) (βL := 0)
      (βR := 0) (by simp) (by simp) (by simp) (by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  · intro h
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hne := h.det2_left_ne_zero h0mem
    rw [(hdL 0 h0mem).derivWithin (uniqueDiffWithinAt_Iic 0), det2_zero_left] at hne
    exact hne rfl

end Isoparametric
