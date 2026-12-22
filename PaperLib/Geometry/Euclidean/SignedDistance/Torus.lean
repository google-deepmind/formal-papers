/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Signed Distance and Differential Geometry of the 3D Revolution Torus

Intrinsic and extrinsic differential geometry of the 3D revolution torus
$T_{R, r} \subset \mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`) with major radius $R > 0$ and minor
radius $r > 0$ ($r < R$), centered at the origin with symmetry axis $e_2$, proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.EuclideanGeometry.torusCylRadius`, `PaperLib.EuclideanGeometry.torusTubeRadius`,
  `PaperLib.EuclideanGeometry.torusSignedDist`, `PaperLib.EuclideanGeometry.torusParam`,
  `PaperLib.EuclideanGeometry.torusPoint`, `PaperLib.EuclideanGeometry.torusSubfocalDomain`.
* `PaperLib.EuclideanGeometry.torusUnitNormal`, `PaperLib.EuclideanGeometry.torusUnitToroidal`,
  `PaperLib.EuclideanGeometry.torusUnitPoloidal`.
* `PaperLib.EuclideanGeometry.torusPoloidalCurv`, `PaperLib.EuclideanGeometry.torusToroidalCurv`,
  `PaperLib.EuclideanGeometry.torusWeingartenRetract`, `PaperLib.EuclideanGeometry.torusTubeJac`.

## Main results

* `PaperLib.EuclideanGeometry.openTube_subset_torusSubfocalDomain`,
  `PaperLib.EuclideanGeometry.image_torusParam_Icc_pi_eq_zeroLevel`,
  `PaperLib.EuclideanGeometry.image_torusParam_eq_zeroLevel`,
  `PaperLib.EuclideanGeometry.isCompact_torusZeroLevel`,
  `PaperLib.EuclideanGeometry.torusZeroLevel_subset_torusSubfocalDomain`.
* `PaperLib.EuclideanGeometry.contDiffOn_torusSignedDist`,
  `PaperLib.EuclideanGeometry.hasGradientAt_torusSignedDist`,
  `PaperLib.EuclideanGeometry.gradient_torusSignedDist_eq_torusUnitNormal`,
  `PaperLib.EuclideanGeometry.norm_torusUnitNormal_eq_one`,
  `PaperLib.EuclideanGeometry.orthonormal_torusFrame`,
  `PaperLib.EuclideanGeometry.torusClosestPoint_torusPoint`.
* `PaperLib.EuclideanGeometry.fderiv_torusUnitNormal_apply_normal`,
  `PaperLib.EuclideanGeometry.fderiv_torusUnitNormal_apply_poloidal`,
  `PaperLib.EuclideanGeometry.fderiv_torusUnitNormal_apply_toroidal`,
  `PaperLib.EuclideanGeometry.torusTubeJac_eq_mul`,
  `PaperLib.EuclideanGeometry.fderiv_torusTubeJac_apply_poloidal`,
  `PaperLib.EuclideanGeometry.fderiv_torusTubeJac_apply_poloidal_ne_zero`,
  `PaperLib.EuclideanGeometry.exists_offSurface_fderiv_torusTubeJac_apply_poloidal_ne_zero`,
  `PaperLib.EuclideanGeometry.trace_fderiv_torusUnitToroidal`,
  `PaperLib.EuclideanGeometry.trace_fderiv_torusUnitPoloidal`,
  `PaperLib.EuclideanGeometry.trace_fderiv_torusUnitNormal`,
  `PaperLib.EuclideanGeometry.torusPoloidalCurv_of_torusSignedDist_eq_zero`,
  `PaperLib.EuclideanGeometry.torusToroidalCurv_lt_torusPoloidalCurv_on_zeroLevel`,
  `PaperLib.EuclideanGeometry.zero_notMem_torusSubfocalDomain`,
  `PaperLib.EuclideanGeometry.coreCircle_notMem_torusSubfocalDomain`.

## References

* M. C. Delfour and J.-P. Zolésio, *Shapes and Geometries*, 2nd ed., SIAM, 2011
  (`doi:10.1137/1.9780898719826`).
* H. Federer, *Curvature Measures*, Trans. Amer. Math. Soc. 93 (1959), 418–491
  (`doi:10.1090/s0002-9947-1959-0110078-1`).
* R. L. Foote, *Regularity of the distance function*, Proc. Amer. Math. Soc. 92 (1984), 153–155
  (`doi:10.1090/s0002-9939-1984-0749908-9`).
* G. Huisken, *Flow by mean curvature of convex surfaces into spheres*, J. Differential Geom. 20
  (1984), 237–266 (`doi:10.4310/jdg/1214438998`).
* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2012
  (`doi:10.1007/978-1-4419-9982-5`).
* Yanyan Shi, *Drift approximation by the modified Boris algorithm of charged-particle dynamics
  in toroidal geometry*, arXiv:2211.01462 (2022) (source licensed under CC0 1.0).
-/

public section

open Set
open scoped RealInnerProductSpace

namespace PaperLib.EuclideanGeometry

local notation "E3" => EuclideanSpace ℝ (Fin 3)

private lemma inner_fin3 (u v : E3) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma norm_eq_one_of_sq_sum_eq_one {u : E3} (h : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
    ‖u‖ = 1 := by
  have hsq : ‖u‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simpa [Real.norm_eq_abs, sq_abs] using h
  nlinarith [norm_nonneg u]

private lemma ext_fin3 {u v : E3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i; exacts [h0, h1, h2]

private lemma exists_angle_mem_Icc_pi {a b L : ℝ} (hL : 0 ≤ L) (hab : a ^ 2 + b ^ 2 = L ^ 2) :
    ∃ α ∈ Icc (-Real.pi) Real.pi, L * Real.cos α = a ∧ L * Real.sin α = b := by
  by_cases hL0 : L = 0
  · subst hL0; exact ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩,
      by simp [show a = 0 by nlinarith [sq_nonneg a, sq_nonneg b]],
      by simp [show b = 0 by nlinarith [sq_nonneg a, sq_nonneg b]]⟩
  · let z : ℂ := ⟨a, b⟩
    have hzn : ‖z‖ = L := by
      rw [Complex.norm_def, Complex.normSq_apply]; change Real.sqrt (a * a + b * b) = L
      rw [show a * a + b * b = L ^ 2 by nlinarith, Real.sqrt_sq hL]
    have hzne : z ≠ 0 := fun hz ↦ hL0 (by rw [← hzn, hz, norm_zero])
    exact ⟨z.arg, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩,
      by rw [Complex.cos_arg hzne, hzn, mul_div_cancel₀ _ hL0],
      by rw [Complex.sin_arg, hzn, mul_div_cancel₀ _ hL0]⟩

private noncomputable def clmFin3 (L0 L1 L2 : E3 →L[ℝ] ℝ) : E3 →L[ℝ] E3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![L0, L1, L2])

private lemma clmFin3_apply (L0 L1 L2 : E3 →L[ℝ] ℝ) (v : E3) (i : Fin 3) :
    clmFin3 L0 L1 L2 v i = ![L0, L1, L2] i v := rfl

private lemma hasFDerivAt_fin3 {f : E3 → E3} {L0 L1 L2 : E3 →L[ℝ] ℝ} {x : E3}
    (h0 : HasFDerivAt (fun z ↦ f z 0) L0 x) (h1 : HasFDerivAt (fun z ↦ f z 1) L1 x)
    (h2 : HasFDerivAt (fun z ↦ f z 2) L2 x) : HasFDerivAt f (clmFin3 L0 L1 L2) x := by
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp 2]; intro i
  rw [hasFDerivWithinAt_univ, show PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L clmFin3 L0 L1 L2 =
    ![L0, L1, L2] i from by ext v; fin_cases i <;> rfl]
  fin_cases i; exacts [h0, h1, h2]

private lemma hasFDerivAt_div {f g : E3 → ℝ} {f' g' : E3 →L[ℝ] ℝ} {x : E3}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) (hx : g x ≠ 0) :
    HasFDerivAt (fun z ↦ f z / g z) ((g x)⁻¹ • f' - (f x / g x ^ 2) • g') x := by
  convert hf.mul ((hasDerivAt_inv hx).comp_hasFDerivAt x hg) using 1
  · ext z; exact div_eq_mul_inv (f z) (g z)
  · ext v; simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, Function.comp_apply]
    field_simp [hx]; ring

private lemma trace_fin3 (A : E3 →L[ℝ] E3) :
    LinearMap.trace ℝ E3 A.toLinearMap = A (EuclideanSpace.single 0 1) 0 +
      A (EuclideanSpace.single 1 1) 1 + A (EuclideanSpace.single 2 1) 2 := by
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  rw [LinearMap.trace_eq_matrix_trace ℝ b, Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, b,
    OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]

private lemma single_apply_fin3 (i j : Fin 3) :
    (EuclideanSpace.single i (1 : ℝ)) j = if j = i then 1 else 0 := by simp [EuclideanSpace.single]

private lemma det_and_trace_of_orthonormal_eigenvectors (T : E3 →ₗ[ℝ] E3) (v : Fin 3 → E3)
    (μ : Fin 3 → ℝ) (hv : Orthonormal ℝ v) (hT : ∀ i, T (v i) = μ i • v i) :
    LinearMap.det T = μ 0 * μ 1 * μ 2 ∧ LinearMap.trace ℝ E3 T = μ 0 + μ 1 + μ 2 := by
  let b : Module.Basis (Fin 3) ℝ E3 :=
    basisOfLinearIndependentOfCardEqFinrank hv.linearIndependent (by simp)
  have hb : ∀ i, b i = v i := fun i ↦ by simp [b, coe_basisOfLinearIndependentOfCardEqFinrank]
  have hmat : LinearMap.toMatrix b b T = Matrix.diagonal μ := by
    ext i j; rw [LinearMap.toMatrix_apply, hb, hT, ← hb, map_smul, b.repr_self, smul_apply,
      Finsupp.single_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hij : i = j; · subst hij; simp
    · simp [hij]
  exact ⟨by rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal, Fin.prod_univ_three],
    by rw [LinearMap.trace_eq_matrix_trace ℝ b, hmat, Matrix.trace_diagonal, Fin.sum_univ_three]⟩

/-! ### 1. Cylindrical Radius, Parametrization, and Signed Distance -/

section TorusSignedDist

/-- Cylindrical distance $\rho(x) = \sqrt{x_0^2 + x_1^2}$ from the $e_2$-axis in $\mathbb{R}^3$. -/
noncomputable def torusCylRadius (x : E3) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

lemma torusCylRadius_def (x : E3) : torusCylRadius x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by rfl

@[simp] lemma torusCylRadius_nonneg (x : E3) : 0 ≤ torusCylRadius x := Real.sqrt_nonneg _

@[simp, grind =] lemma torusCylRadius_zero : torusCylRadius 0 = 0 := by simp [torusCylRadius_def]

@[simp, grind =] lemma torusCylRadius_sq (x : E3) :
    torusCylRadius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := Real.sq_sqrt (by positivity)

lemma torusCylRadius_pos_iff (x : E3) : 0 < torusCylRadius x ↔ 0 < x 0 ^ 2 + x 1 ^ 2 :=
  Real.sqrt_pos

/-- Distance $s_R(x) = \sqrt{(\rho(x) - R)^2 + x_2^2}$ from the core circle of radius $R$. -/
noncomputable def torusTubeRadius (R : ℝ) (x : E3) : ℝ :=
  Real.sqrt ((torusCylRadius x - R) ^ 2 + x 2 ^ 2)

lemma torusTubeRadius_def (R : ℝ) (x : E3) :
    torusTubeRadius R x = Real.sqrt ((torusCylRadius x - R) ^ 2 + x 2 ^ 2) := by rfl

@[simp] lemma torusTubeRadius_nonneg (R : ℝ) (x : E3) :
    0 ≤ torusTubeRadius R x := Real.sqrt_nonneg _

@[simp, grind =] lemma torusTubeRadius_sq (R : ℝ) (x : E3) :
    torusTubeRadius R x ^ 2 = (torusCylRadius x - R) ^ 2 + x 2 ^ 2 := Real.sq_sqrt (by positivity)

lemma torusTubeRadius_pos_iff (R : ℝ) (x : E3) :
    0 < torusTubeRadius R x ↔ 0 < (torusCylRadius x - R) ^ 2 + x 2 ^ 2 := Real.sqrt_pos

/-- Signed distance $\phi_{R, r}(x) = \sqrt{(\rho(x) - R)^2 + x_2^2} - r$ to $T_{R, r}$. -/
noncomputable def torusSignedDist (R r : ℝ) (x : E3) : ℝ := torusTubeRadius R x - r

lemma torusSignedDist_def (R r : ℝ) (x : E3) :
    torusSignedDist R r x = torusTubeRadius R x - r := by rfl

@[simp, grind =] lemma torusSignedDist_add_minor (R r : ℝ) (x : E3) :
    torusSignedDist R r x + r = torusTubeRadius R x := by rw [torusSignedDist_def, sub_add_cancel]

lemma torusSignedDist_eq_zero_iff (R r : ℝ) (x : E3) :
    torusSignedDist R r x = 0 ↔ torusTubeRadius R x = r := sub_eq_zero

/-- Angular parametrization of $T_{R, r}$ sending $(\theta, \eta)$ to
$((R + r\cos\eta)\cos\theta,\; (R + r\cos\eta)\sin\theta,\; r\sin\eta)$. -/
noncomputable def torusParam (R r θ η : ℝ) : E3 := WithLp.toLp 2
  ![(R + r * Real.cos η) * Real.cos θ, (R + r * Real.cos η) * Real.sin θ, r * Real.sin η]

lemma torusParam_def (R r θ η : ℝ) : torusParam R r θ η = WithLp.toLp 2
    ![(R + r * Real.cos η) * Real.cos θ, (R + r * Real.cos η) * Real.sin θ, r * Real.sin η] := by
  rfl

@[simp, grind =] lemma torusParam_apply_zero (R r θ η : ℝ) :
    torusParam R r θ η 0 = (R + r * Real.cos η) * Real.cos θ := by rfl

@[simp, grind =] lemma torusParam_apply_one (R r θ η : ℝ) :
    torusParam R r θ η 1 = (R + r * Real.cos η) * Real.sin θ := by rfl

@[simp, grind =] lemma torusParam_apply_two (R r θ η : ℝ) :
    torusParam R r θ η 2 = r * Real.sin η := by rfl

/-- Cylindrical radius along `torusParam R r θ η` whenever $R + r\cos\eta \ge 0$. -/
theorem torusCylRadius_torusParam {R r θ η : ℝ} (hρ : 0 ≤ R + r * Real.cos η) :
    torusCylRadius (torusParam R r θ η) = R + r * Real.cos η := by
  rw [torusCylRadius_def, torusParam_apply_zero, torusParam_apply_one,
    show ((R + r * Real.cos η) * Real.cos θ) ^ 2 + ((R + r * Real.cos η) * Real.sin θ) ^ 2 =
      (R + r * Real.cos η) ^ 2 by nlinarith [Real.cos_sq_add_sin_sq θ], Real.sqrt_sq hρ]

/-- Tube radius along `torusParam R r θ η` whenever $r \ge 0$ and $R + r\cos\eta \ge 0$. -/
theorem torusTubeRadius_torusParam {R r θ η : ℝ} (hr : 0 ≤ r) (hρ : 0 ≤ R + r * Real.cos η) :
    torusTubeRadius R (torusParam R r θ η) = r := by
  rw [torusTubeRadius_def, torusCylRadius_torusParam hρ, torusParam_apply_two, add_sub_cancel_left,
    show (r * Real.cos η) ^ 2 + (r * Real.sin η) ^ 2 = r ^ 2 by
      nlinarith [Real.cos_sq_add_sin_sq η], Real.sqrt_sq hr]

/-- Signed distance along the parallel torus `torusParam R (r + h) θ η`. -/
theorem torusSignedDist_torusParam {R r h θ η : ℝ} (hrh : 0 ≤ r + h)
    (hρ : 0 ≤ R + (r + h) * Real.cos η) :
    torusSignedDist R r (torusParam R (r + h) θ η) = h := by
  rw [torusSignedDist_def, torusTubeRadius_torusParam hrh hρ]; ring

/-- Every point of `torusParam R r θ η` lies on $\{\phi_{R, r} = 0\}$ whenever $0 \le r \le R$. -/
theorem torusSignedDist_torusParam_zero {R r θ η : ℝ} (hr : 0 ≤ r) (hR : r ≤ R) :
    torusSignedDist R r (torusParam R r θ η) = 0 := by
  rw [torusSignedDist_def, torusTubeRadius_torusParam hr (by nlinarith [Real.neg_one_le_cos η]),
    sub_self]

/-- Point on the parallel torus at signed offset $h$: `torusParam R (r + h) θ η`. -/
noncomputable def torusPoint (R r h θ η : ℝ) : E3 := torusParam R (r + h) θ η

lemma torusPoint_def (R r h θ η : ℝ) :
    torusPoint R r h θ η = torusParam R (r + h) θ η := by rfl

@[simp, grind =] lemma torusPoint_zero (R r θ η : ℝ) :
    torusPoint R r 0 θ η = torusParam R r θ η := by rw [torusPoint_def, add_zero]

@[simp, grind =] lemma torusPoint_apply_zero (R r h θ η : ℝ) :
    torusPoint R r h θ η 0 = (R + (r + h) * Real.cos η) * Real.cos θ := by rfl

@[simp, grind =] lemma torusPoint_apply_one (R r h θ η : ℝ) :
    torusPoint R r h θ η 1 = (R + (r + h) * Real.cos η) * Real.sin θ := by rfl

@[simp, grind =] lemma torusPoint_apply_two (R r h θ η : ℝ) :
    torusPoint R r h θ η 2 = (r + h) * Real.sin η := by rfl

/-- Open sub-focal domain of $T_{R, r}$, complementing $\{\rho = 0\}$ and $\{s_R = 0\}$. -/
def torusSubfocalDomain (R r : ℝ) : Set E3 :=
  {x | 0 < torusCylRadius x ∧ -r < torusSignedDist R r x}

lemma torusSubfocalDomain_def (R r : ℝ) :
    torusSubfocalDomain R r = {x | 0 < torusCylRadius x ∧ -r < torusSignedDist R r x} := by rfl

@[grind =] lemma mem_torusSubfocalDomain_iff {R r : ℝ} {x : E3} :
    x ∈ torusSubfocalDomain R r ↔ 0 < torusCylRadius x ∧ 0 < torusTubeRadius R x := by
  rw [torusSubfocalDomain_def, Set.mem_ofPred_eq, torusSignedDist_def]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩

private lemma torusParam_mem_subfocal {R r s θ η : ℝ} (hs : 0 < s)
    (hρ : 0 < R + s * Real.cos η) : torusParam R s θ η ∈ torusSubfocalDomain R r := by
  rw [mem_torusSubfocalDomain_iff, torusCylRadius_torusParam hρ.le,
    torusTubeRadius_torusParam hs.le hρ.le]; exact ⟨hρ, hs⟩

/-- The sub-focal domain `torusSubfocalDomain R r` is open in $\mathbb{R}^3$. -/
theorem isOpen_torusSubfocalDomain (R r : ℝ) : IsOpen (torusSubfocalDomain R r) := by
  have hρc : Continuous torusCylRadius :=
    (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0).continuous.pow 2).add
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1).continuous.pow 2)).sqrt
  have hsc : Continuous (torusTubeRadius R) := (((hρc.sub continuous_const).pow 2).add
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).continuous.pow 2)).sqrt
  rw [show torusSubfocalDomain R r = (torusCylRadius ⁻¹' Ioi 0) ∩ (torusTubeRadius R ⁻¹' Ioi 0)
    from by ext x; simp [mem_torusSubfocalDomain_iff]]
  exact (isOpen_Ioi.preimage hρc).inter (isOpen_Ioi.preimage hsc)

/-- Every open tube $\{x \mid |\phi_{R, r}(x)| < r_0\}$ with $r_0 \le r$ and $r + r_0 \le R$ is
contained in `torusSubfocalDomain R r`. -/
theorem openTube_subset_torusSubfocalDomain {R r r₀ : ℝ} (hr₀ : r₀ ≤ r) (hR : r + r₀ ≤ R) :
    {x | |torusSignedDist R r x| < r₀} ⊆ torusSubfocalDomain R r := by
  intro x hx; rw [Set.mem_ofPred_eq, abs_lt, torusSignedDist_def] at hx
  have hdiff : |torusCylRadius x - R| ≤ torusTubeRadius R x := by
    rw [← sq_le_sq₀ (abs_nonneg _) (torusTubeRadius_nonneg R x), sq_abs, torusTubeRadius_sq]
    linarith [sq_nonneg (x 2)]
  exact mem_torusSubfocalDomain_iff.mpr ⟨by linarith [(abs_le.mp hdiff).1], by linarith⟩

/-- Every parallel-torus point `torusPoint R r h θ η` with $|h| < r$ and $r + |h| < R$ lies in
`torusSubfocalDomain R r` with signed distance $h$. -/
theorem torusPoint_mem_torusSubfocalDomain {R r h : ℝ} (hh : |h| < r) (hR : r + |h| < R)
    (θ η : ℝ) : torusPoint R r h θ η ∈ torusSubfocalDomain R r ∧
      torusSignedDist R r (torusPoint R r h θ η) = h := by
  have hrh : 0 < r + h := by linarith [(abs_lt.mp hh).1]
  have hρ : 0 < R + (r + h) * Real.cos η := by nlinarith [Real.neg_one_le_cos η, le_abs_self h]
  exact ⟨torusParam_mem_subfocal hrh hρ, torusSignedDist_torusParam hrh.le hρ.le⟩

/-- The zero level set $\{\phi_{R, r} = 0\}$ is the image of $[-\pi, \pi]^2$ under
`torusParam R r` whenever $0 \le r \le R$. -/
theorem image_torusParam_Icc_pi_eq_zeroLevel {R r : ℝ} (hr : 0 ≤ r) (hR : r ≤ R) :
    {x | torusSignedDist R r x = 0} = (Function.uncurry (torusParam R r)) ''
      (Icc (-Real.pi) Real.pi ×ˢ Icc (-Real.pi) Real.pi) := by
  ext x; constructor
  · intro hx; rw [Set.mem_ofPred_eq, torusSignedDist_eq_zero_iff] at hx
    obtain ⟨η, hη, hcosη, hsinη⟩ :=
      exists_angle_mem_Icc_pi hr (by rw [← torusTubeRadius_sq R x, hx])
    have hρ_eq : R + r * Real.cos η = torusCylRadius x := by linarith
    obtain ⟨θ, hθ, hcosθ, hsinθ⟩ :=
      exists_angle_mem_Icc_pi (torusCylRadius_nonneg x) (torusCylRadius_sq x).symm
    exact ⟨(θ, η), ⟨hθ, hη⟩, ext_fin3 (by simp [hρ_eq, hcosθ]) (by simp [hρ_eq, hsinθ]) hsinη⟩
  · rintro ⟨⟨θ, η⟩, -, rfl⟩; exact torusSignedDist_torusParam_zero hr hR

/-- The zero level set $\{\phi_{R, r} = 0\}$ equals `range (Function.uncurry (torusParam R r))`
whenever $0 \le r \le R$. -/
theorem image_torusParam_eq_zeroLevel {R r : ℝ} (hr : 0 ≤ r) (hR : r ≤ R) :
    {x | torusSignedDist R r x = 0} = range (Function.uncurry (torusParam R r)) := by
  refine Subset.antisymm ?_ (by rintro _ ⟨⟨θ, η⟩, rfl⟩; exact torusSignedDist_torusParam_zero hr hR)
  rw [image_torusParam_Icc_pi_eq_zeroLevel hr hR]; exact image_subset_range _ _

/-- The revolution torus $\{\phi_{R, r} = 0\}$ is compact whenever $0 \le r \le R$. -/
theorem isCompact_torusZeroLevel {R r : ℝ} (hr : 0 ≤ r) (hR : r ≤ R) :
    IsCompact {x | torusSignedDist R r x = 0} := by
  rw [image_torusParam_Icc_pi_eq_zeroLevel hr hR]
  refine (isCompact_Icc.prod isCompact_Icc).image
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_))
  have hrad : Continuous fun p : ℝ × ℝ ↦ R + r * Real.cos p.2 :=
    continuous_const.add (continuous_const.mul (Real.continuous_cos.comp continuous_snd))
  fin_cases i
  · exact hrad.mul (Real.continuous_cos.comp continuous_fst)
  · exact hrad.mul (Real.continuous_sin.comp continuous_fst)
  · exact continuous_const.mul (Real.continuous_sin.comp continuous_snd)

/-- The revolution torus $\{\phi_{R, r} = 0\}$ is nonempty whenever $0 \le r \le R$. -/
theorem nonempty_torusZeroLevel {R r : ℝ} (hr : 0 ≤ r) (hR : r ≤ R) :
    {x | torusSignedDist R r x = 0}.Nonempty :=
  ⟨torusParam R r 0 0, torusSignedDist_torusParam_zero hr hR⟩

end TorusSignedDist

/-! ### 2. Moving Frame, Smoothness, Eikonal Gradient, and Closest-Point Map -/

section TorusMovingFrame

/-- Outward unit normal vector field $\mathbf{n}(x) = s_R(x)^{-1}((\rho(x) - R)\rho(x)^{-1} x_0,\;
(\rho(x) - R)\rho(x)^{-1} x_1,\; x_2)$. -/
noncomputable def torusUnitNormal (R : ℝ) (x : E3) : E3 :=
  WithLp.toLp 2 ![(torusCylRadius x - R) * x 0 / (torusCylRadius x * torusTubeRadius R x),
    (torusCylRadius x - R) * x 1 / (torusCylRadius x * torusTubeRadius R x),
    x 2 / torusTubeRadius R x]

lemma torusUnitNormal_def (R : ℝ) (x : E3) : torusUnitNormal R x =
    WithLp.toLp 2 ![(torusCylRadius x - R) * x 0 / (torusCylRadius x * torusTubeRadius R x),
      (torusCylRadius x - R) * x 1 / (torusCylRadius x * torusTubeRadius R x),
      x 2 / torusTubeRadius R x] := by rfl

@[simp, grind =] lemma torusUnitNormal_apply_zero (R : ℝ) (x : E3) : torusUnitNormal R x 0 =
    (torusCylRadius x - R) * x 0 / (torusCylRadius x * torusTubeRadius R x) := by rfl

@[simp, grind =] lemma torusUnitNormal_apply_one (R : ℝ) (x : E3) : torusUnitNormal R x 1 =
    (torusCylRadius x - R) * x 1 / (torusCylRadius x * torusTubeRadius R x) := by rfl

@[simp, grind =] lemma torusUnitNormal_apply_two (R : ℝ) (x : E3) :
    torusUnitNormal R x 2 = x 2 / torusTubeRadius R x := by rfl

/-- Unit toroidal tangent vector field
$\hat{\boldsymbol{\theta}}(x) = \rho(x)^{-1}(-x_1, x_0, 0)$. -/
noncomputable def torusUnitToroidal (x : E3) : E3 :=
  WithLp.toLp 2 ![-x 1 / torusCylRadius x, x 0 / torusCylRadius x, 0]

lemma torusUnitToroidal_def (x : E3) :
    torusUnitToroidal x =
      WithLp.toLp 2 ![-x 1 / torusCylRadius x, x 0 / torusCylRadius x, 0] := by rfl

@[simp, grind =] lemma torusUnitToroidal_apply_zero (x : E3) :
    torusUnitToroidal x 0 = -x 1 / torusCylRadius x := by rfl

@[simp, grind =] lemma torusUnitToroidal_apply_one (x : E3) :
    torusUnitToroidal x 1 = x 0 / torusCylRadius x := by rfl

@[simp, grind =] lemma torusUnitToroidal_apply_two (x : E3) :
    torusUnitToroidal x 2 = 0 := by rfl

/-- Unit poloidal tangent vector field $\hat{\boldsymbol{\eta}}(x) =
s_R(x)^{-1}(-x_2 \rho(x)^{-1} x_0,\; -x_2 \rho(x)^{-1} x_1,\; \rho(x) - R)$. -/
noncomputable def torusUnitPoloidal (R : ℝ) (x : E3) : E3 :=
  WithLp.toLp 2 ![-(x 2 * x 0) / (torusCylRadius x * torusTubeRadius R x),
    -(x 2 * x 1) / (torusCylRadius x * torusTubeRadius R x),
    (torusCylRadius x - R) / torusTubeRadius R x]

lemma torusUnitPoloidal_def (R : ℝ) (x : E3) : torusUnitPoloidal R x =
    WithLp.toLp 2 ![-(x 2 * x 0) / (torusCylRadius x * torusTubeRadius R x),
      -(x 2 * x 1) / (torusCylRadius x * torusTubeRadius R x),
      (torusCylRadius x - R) / torusTubeRadius R x] := by rfl

@[simp, grind =] lemma torusUnitPoloidal_apply_zero (R : ℝ) (x : E3) :
    torusUnitPoloidal R x 0 = -(x 2 * x 0) / (torusCylRadius x * torusTubeRadius R x) := by rfl

@[simp, grind =] lemma torusUnitPoloidal_apply_one (R : ℝ) (x : E3) :
    torusUnitPoloidal R x 1 = -(x 2 * x 1) / (torusCylRadius x * torusTubeRadius R x) := by rfl

@[simp, grind =] lemma torusUnitPoloidal_apply_two (R : ℝ) (x : E3) :
    torusUnitPoloidal R x 2 = (torusCylRadius x - R) / torusTubeRadius R x := by rfl

private lemma contDiffAt_torusCylRadius {x : E3} (hρ : 0 < torusCylRadius x) :
    ContDiffAt ℝ ⊤ torusCylRadius x :=
  (((contDiffAt_piLp_apply (𝕜 := ℝ) (n := ⊤) 2 (i := 0)).pow 2).add
    ((contDiffAt_piLp_apply (𝕜 := ℝ) (n := ⊤) 2 (i := 1)).pow 2)).sqrt
      ((torusCylRadius_pos_iff x).mp hρ).ne'

private lemma contDiffAt_torusTubeRadius {R : ℝ} {x : E3} (hρ : 0 < torusCylRadius x)
    (hs : 0 < torusTubeRadius R x) : ContDiffAt ℝ ⊤ (torusTubeRadius R) x :=
  ((((contDiffAt_torusCylRadius hρ).sub contDiffAt_const).pow 2).add
    ((contDiffAt_piLp_apply (𝕜 := ℝ) (n := ⊤) 2 (i := 2)).pow 2)).sqrt
      ((torusTubeRadius_pos_iff R x).mp hs).ne'

/-- `torusCylRadius` is real-analytic (`ContDiffOn ℝ ⊤`) on `torusSubfocalDomain R r`. -/
theorem contDiffOn_torusCylRadius (R r : ℝ) :
    ContDiffOn ℝ ⊤ torusCylRadius (torusSubfocalDomain R r) := fun _ hx ↦
  (contDiffAt_torusCylRadius (mem_torusSubfocalDomain_iff.mp hx).1).contDiffWithinAt

/-- `torusTubeRadius R` is real-analytic (`ContDiffOn ℝ ⊤`) on `torusSubfocalDomain R r`. -/
theorem contDiffOn_torusTubeRadius (R r : ℝ) :
    ContDiffOn ℝ ⊤ (torusTubeRadius R) (torusSubfocalDomain R r) := fun _ hx ↦
  let ⟨hρ, hs⟩ := mem_torusSubfocalDomain_iff.mp hx
  (contDiffAt_torusTubeRadius hρ hs).contDiffWithinAt

/-- `torusSignedDist R r` is real-analytic (`ContDiffOn ℝ ⊤`) on `torusSubfocalDomain R r`. -/
theorem contDiffOn_torusSignedDist (R r : ℝ) :
    ContDiffOn ℝ ⊤ (torusSignedDist R r) (torusSubfocalDomain R r) :=
  (contDiffOn_torusTubeRadius R r).sub contDiffOn_const

private lemma contDiffWithinAt_div_ρs {R r : ℝ} {x : E3} {f : E3 → ℝ}
    (hx : x ∈ torusSubfocalDomain R r) (hf : ContDiffAt ℝ ⊤ f x) :
    ContDiffWithinAt ℝ ⊤ (fun z ↦ f z / (torusCylRadius z * torusTubeRadius R z))
      (torusSubfocalDomain R r) x := by
  have ⟨hρ, hs⟩ := mem_torusSubfocalDomain_iff.mp hx
  exact (hf.div ((contDiffAt_torusCylRadius hρ).mul (contDiffAt_torusTubeRadius hρ hs))
    (mul_ne_zero hρ.ne' hs.ne')).contDiffWithinAt

/-- `torusUnitNormal R` is real-analytic (`ContDiffOn ℝ ⊤`) on `torusSubfocalDomain R r`. -/
theorem contDiffOn_torusUnitNormal (R r : ℝ) :
    ContDiffOn ℝ ⊤ (torusUnitNormal R) (torusSubfocalDomain R r) := by
  refine contDiffOn_piLp' 2 fun i x hx ↦ ?_
  have ⟨hρ, hs⟩ := mem_torusSubfocalDomain_iff.mp hx
  fin_cases i
  · exact contDiffWithinAt_div_ρs hx
      (((contDiffAt_torusCylRadius hρ).sub contDiffAt_const).mul (contDiffAt_piLp_apply 2))
  · exact contDiffWithinAt_div_ρs hx
      (((contDiffAt_torusCylRadius hρ).sub contDiffAt_const).mul (contDiffAt_piLp_apply 2))
  · exact ((contDiffAt_piLp_apply 2).div (contDiffAt_torusTubeRadius hρ hs) hs.ne').contDiffWithinAt

/-- `torusUnitToroidal` is real-analytic (`ContDiffOn ℝ ⊤`) on `torusSubfocalDomain R r`. -/
theorem contDiffOn_torusUnitToroidal (R r : ℝ) :
    ContDiffOn ℝ ⊤ torusUnitToroidal (torusSubfocalDomain R r) := by
  refine contDiffOn_piLp' 2 fun i x hx ↦ ?_
  have hρ := (mem_torusSubfocalDomain_iff.mp hx).1
  fin_cases i
  · exact ((contDiffAt_piLp_apply 2).neg.div (contDiffAt_torusCylRadius hρ) hρ.ne').contDiffWithinAt
  · exact ((contDiffAt_piLp_apply 2).div (contDiffAt_torusCylRadius hρ) hρ.ne').contDiffWithinAt
  · exact contDiffWithinAt_const

/-- `torusUnitPoloidal R` is real-analytic (`ContDiffOn ℝ ⊤`) on `torusSubfocalDomain R r`. -/
theorem contDiffOn_torusUnitPoloidal (R r : ℝ) :
    ContDiffOn ℝ ⊤ (torusUnitPoloidal R) (torusSubfocalDomain R r) := by
  refine contDiffOn_piLp' 2 fun i x hx ↦ ?_
  have ⟨hρ, hs⟩ := mem_torusSubfocalDomain_iff.mp hx
  fin_cases i
  · exact contDiffWithinAt_div_ρs hx ((contDiffAt_piLp_apply 2).mul (contDiffAt_piLp_apply 2)).neg
  · exact contDiffWithinAt_div_ρs hx ((contDiffAt_piLp_apply 2).mul (contDiffAt_piLp_apply 2)).neg
  · exact (((contDiffAt_torusCylRadius hρ).sub contDiffAt_const).div
      (contDiffAt_torusTubeRadius hρ hs) hs.ne').contDiffWithinAt

private lemma hasFDerivAt_torusCylRadius {x : E3} (hρ : 0 < torusCylRadius x) :
    HasFDerivAt torusCylRadius
      ((torusCylRadius x)⁻¹ • (x 0 • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0 +
        x 1 • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1)) x := by
  have hsum := ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 0).pow 2).add
    ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 1).pow 2)
  convert (Real.hasDerivAt_sqrt ((torusCylRadius_pos_iff x).mp hρ).ne').comp_hasFDerivAt x hsum
    using 1
  · ext z; rfl
  · ext v; simp only [PiLp.proj_apply, add_apply, smul_apply, smul_eq_mul, ← torusCylRadius_def]
    field_simp [hρ.ne']; ring

private lemma hasFDerivAt_torusTubeRadius {R : ℝ} {x : E3} (hρ : 0 < torusCylRadius x)
    (hs : 0 < torusTubeRadius R x) :
    HasFDerivAt (torusTubeRadius R) (InnerProductSpace.toDual ℝ _ (torusUnitNormal R x)) x := by
  have hsum := (((hasFDerivAt_torusCylRadius hρ).sub_const R).pow 2).add
    ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 2).pow 2)
  convert (Real.hasDerivAt_sqrt ((torusTubeRadius_pos_iff R x).mp hs).ne').comp_hasFDerivAt x hsum
    using 1
  · ext z; rfl
  · ext v; rw [InnerProductSpace.toDual_apply_apply, inner_fin3]
    simp only [PiLp.proj_apply, add_apply, smul_apply, smul_eq_mul, torusUnitNormal_apply_zero,
      torusUnitNormal_apply_one, torusUnitNormal_apply_two, ← torusTubeRadius_def]
    field_simp [hρ.ne', hs.ne']; ring

/-- Exact gradient of `torusSignedDist R r` on `torusSubfocalDomain R r`:
$\nabla \phi_{R, r}(x) = \mathbf{n}(x)$. -/
theorem hasGradientAt_torusSignedDist {R r : ℝ} {x : E3} (hx : x ∈ torusSubfocalDomain R r) :
    HasGradientAt (torusSignedDist R r) (torusUnitNormal R x) x :=
  let ⟨hρ, hs⟩ := mem_torusSubfocalDomain_iff.mp hx
  (hasGradientAt_iff_hasFDerivAt).mpr ((hasFDerivAt_torusTubeRadius hρ hs).sub_const r)

/-- On `torusSubfocalDomain R r`, `gradient (torusSignedDist R r) x = torusUnitNormal R x`. -/
theorem gradient_torusSignedDist_eq_torusUnitNormal {R r : ℝ} {x : E3}
    (hx : x ∈ torusSubfocalDomain R r) : gradient (torusSignedDist R r) x = torusUnitNormal R x :=
  (hasGradientAt_torusSignedDist hx).gradient

/-- Unit norm of `torusUnitNormal R x` on `torusSubfocalDomain R r`. -/
theorem norm_torusUnitNormal_eq_one {R r : ℝ} {x : E3} (hx : x ∈ torusSubfocalDomain R r) :
    ‖torusUnitNormal R x‖ = 1 := by
  have ⟨hρ, hs⟩ := mem_torusSubfocalDomain_iff.mp hx; apply norm_eq_one_of_sq_sum_eq_one
  rw [torusUnitNormal_apply_zero, torusUnitNormal_apply_one, torusUnitNormal_apply_two]
  have hρ2 := torusCylRadius_sq x; have hs2 := torusTubeRadius_sq R x
  field_simp [hρ.ne', hs.ne']; nlinarith

/-- Eikonal identity $\|\nabla \phi_{R, r}(x)\| = 1$ on `torusSubfocalDomain R r`. -/
theorem norm_gradient_torusSignedDist_eq_one {R r : ℝ} {x : E3}
    (hx : x ∈ torusSubfocalDomain R r) : ‖gradient (torusSignedDist R r) x‖ = 1 := by
  rw [gradient_torusSignedDist_eq_torusUnitNormal hx, norm_torusUnitNormal_eq_one hx]

/-- Unit norm of `torusUnitToroidal x` whenever `0 < torusCylRadius x`. -/
theorem norm_torusUnitToroidal_eq_one {x : E3} (hρ : 0 < torusCylRadius x) :
    ‖torusUnitToroidal x‖ = 1 := by
  apply norm_eq_one_of_sq_sum_eq_one
  rw [torusUnitToroidal_apply_zero, torusUnitToroidal_apply_one, torusUnitToroidal_apply_two]
  have hρ2 := torusCylRadius_sq x; field_simp [hρ.ne']; linarith

/-- Unit norm of `torusUnitPoloidal R x` on `torusSubfocalDomain R r`. -/
theorem norm_torusUnitPoloidal_eq_one {R r : ℝ} {x : E3} (hx : x ∈ torusSubfocalDomain R r) :
    ‖torusUnitPoloidal R x‖ = 1 := by
  have ⟨hρ, hs⟩ := mem_torusSubfocalDomain_iff.mp hx; apply norm_eq_one_of_sq_sum_eq_one
  rw [torusUnitPoloidal_apply_zero, torusUnitPoloidal_apply_one, torusUnitPoloidal_apply_two]
  have hρ2 := torusCylRadius_sq x; have hs2 := torusTubeRadius_sq R x
  field_simp [hρ.ne', hs.ne']; nlinarith

/-- Orthogonality of `torusUnitToroidal` and `torusUnitPoloidal`. -/
theorem inner_torusUnitToroidal_torusUnitPoloidal_eq_zero (R : ℝ) (x : E3) :
    ⟪torusUnitToroidal x, torusUnitPoloidal R x⟫ = 0 := by
  rw [inner_fin3, torusUnitToroidal_apply_zero, torusUnitToroidal_apply_one,
    torusUnitToroidal_apply_two, torusUnitPoloidal_apply_zero, torusUnitPoloidal_apply_one,
    torusUnitPoloidal_apply_two]; ring

/-- Orthogonality of `torusUnitToroidal` and `torusUnitNormal`. -/
theorem inner_torusUnitToroidal_torusUnitNormal_eq_zero (R : ℝ) (x : E3) :
    ⟪torusUnitToroidal x, torusUnitNormal R x⟫ = 0 := by
  rw [inner_fin3, torusUnitToroidal_apply_zero, torusUnitToroidal_apply_one,
    torusUnitToroidal_apply_two, torusUnitNormal_apply_zero, torusUnitNormal_apply_one,
    torusUnitNormal_apply_two]; ring

/-- Orthogonality of `torusUnitPoloidal` and `torusUnitNormal` on `torusSubfocalDomain R r`. -/
theorem inner_torusUnitPoloidal_torusUnitNormal_eq_zero {R r : ℝ} {x : E3}
    (hx : x ∈ torusSubfocalDomain R r) : ⟪torusUnitPoloidal R x, torusUnitNormal R x⟫ = 0 := by
  have ⟨hρ, hs⟩ := mem_torusSubfocalDomain_iff.mp hx
  rw [inner_fin3, torusUnitPoloidal_apply_zero, torusUnitPoloidal_apply_one,
    torusUnitPoloidal_apply_two, torusUnitNormal_apply_zero, torusUnitNormal_apply_one,
    torusUnitNormal_apply_two]; field_simp [hρ.ne', hs.ne']
  linear_combination (x 2 * (torusCylRadius x - R)) * torusCylRadius_sq x

/-- The moving frame `{torusUnitToroidal x, torusUnitPoloidal R x, torusUnitNormal R x}` is
orthonormal on `torusSubfocalDomain R r`. -/
theorem orthonormal_torusFrame {R r : ℝ} {x : E3} (hx : x ∈ torusSubfocalDomain R r) :
    Orthonormal ℝ ![torusUnitToroidal x, torusUnitPoloidal R x, torusUnitNormal R x] := by
  have hρ := (mem_torusSubfocalDomain_iff.mp hx).1
  rw [orthonormal_iff_ite]; intro i j; fin_cases i <;> fin_cases j <;> dsimp
  · rw [real_inner_self_eq_norm_sq, norm_torusUnitToroidal_eq_one hρ, one_pow]
  · exact inner_torusUnitToroidal_torusUnitPoloidal_eq_zero R x
  · exact inner_torusUnitToroidal_torusUnitNormal_eq_zero R x
  · rw [real_inner_comm]; exact inner_torusUnitToroidal_torusUnitPoloidal_eq_zero R x
  · rw [real_inner_self_eq_norm_sq, norm_torusUnitPoloidal_eq_one hx, one_pow]
  · exact inner_torusUnitPoloidal_torusUnitNormal_eq_zero hx
  · rw [real_inner_comm]; exact inner_torusUnitToroidal_torusUnitNormal_eq_zero R x
  · rw [real_inner_comm]; exact inner_torusUnitPoloidal_torusUnitNormal_eq_zero hx
  · rw [real_inner_self_eq_norm_sq, norm_torusUnitNormal_eq_one hx, one_pow]

/-- Angular formula for `torusUnitToroidal` along `torusParam R s θ η`. -/
theorem torusUnitToroidal_torusParam {R s θ η : ℝ} (hρ : 0 < R + s * Real.cos η) :
    torusUnitToroidal (torusParam R s θ η) = WithLp.toLp 2 ![-Real.sin θ, Real.cos θ, 0] := by
  refine ext_fin3 ?_ ?_ rfl <;>
    simp only [torusUnitToroidal_apply_zero, torusUnitToroidal_apply_one, torusParam_apply_zero,
      torusParam_apply_one, torusCylRadius_torusParam hρ.le] <;> dsimp <;> field_simp [hρ.ne']

/-- Angular formula for `torusUnitPoloidal` along `torusParam R s θ η`. -/
theorem torusUnitPoloidal_torusParam {R s θ η : ℝ} (hs : 0 < s) (hρ : 0 < R + s * Real.cos η) :
    torusUnitPoloidal R (torusParam R s θ η) =
      WithLp.toLp 2 ![-Real.sin η * Real.cos θ, -Real.sin η * Real.sin θ, Real.cos η] := by
  refine ext_fin3 ?_ ?_ ?_ <;>
    simp only [torusUnitPoloidal_apply_zero, torusUnitPoloidal_apply_one,
      torusUnitPoloidal_apply_two, torusParam_apply_zero, torusParam_apply_one,
      torusParam_apply_two, torusCylRadius_torusParam hρ.le,
      torusTubeRadius_torusParam hs.le hρ.le] <;> dsimp <;> field_simp [hs.ne', hρ.ne']
  ring

/-- Angular formula for `torusUnitNormal` along `torusParam R s θ η`. -/
theorem torusUnitNormal_torusParam {R s θ η : ℝ} (hs : 0 < s) (hρ : 0 < R + s * Real.cos η) :
    torusUnitNormal R (torusParam R s θ η) =
      WithLp.toLp 2 ![Real.cos η * Real.cos θ, Real.cos η * Real.sin θ, Real.sin η] := by
  refine ext_fin3 ?_ ?_ ?_ <;>
    simp only [torusUnitNormal_apply_zero, torusUnitNormal_apply_one, torusUnitNormal_apply_two,
      torusParam_apply_zero, torusParam_apply_one, torusParam_apply_two,
      torusCylRadius_torusParam hρ.le, torusTubeRadius_torusParam hs.le hρ.le] <;>
    dsimp <;> field_simp [hs.ne', hρ.ne'] <;> ring

/-- Closest-point retraction sends `torusParam R (r + h) θ η` back to `torusParam R r θ η`. -/
theorem torusClosestPoint_torusPoint {R r h θ η : ℝ} (hrh : 0 < r + h)
    (hρ : 0 < R + (r + h) * Real.cos η) :
    torusParam R (r + h) θ η - torusSignedDist R r (torusParam R (r + h) θ η) •
      torusUnitNormal R (torusParam R (r + h) θ η) = torusParam R r θ η := by
  rw [torusSignedDist_torusParam hrh.le hρ.le, torusUnitNormal_torusParam hrh hρ]
  refine ext_fin3 ?_ ?_ ?_ <;>
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, torusParam_apply_zero,
      torusParam_apply_one, torusParam_apply_two] <;> dsimp <;> ring

end TorusMovingFrame

/-! ### 3. Principal Curvatures, Weingarten Identities, Tube Jacobian, and Divergences -/

section TorusCurvatureAndWeingarten

/-- Poloidal principal curvature $\kappa_\eta(x) = s_R(x)^{-1}$. -/
noncomputable def torusPoloidalCurv (R : ℝ) (x : E3) : ℝ := (torusTubeRadius R x)⁻¹

lemma torusPoloidalCurv_def (R : ℝ) (x : E3) :
    torusPoloidalCurv R x = (torusTubeRadius R x)⁻¹ := by rfl

@[simp] lemma torusPoloidalCurv_nonneg (R : ℝ) (x : E3) :
    0 ≤ torusPoloidalCurv R x := inv_nonneg.mpr (torusTubeRadius_nonneg R x)

/-- Poloidal principal curvature along `torusParam R s θ η` equals $s^{-1}$. -/
theorem torusPoloidalCurv_torusParam {R s θ η : ℝ} (hs : 0 ≤ s) (hρ : 0 ≤ R + s * Real.cos η) :
    torusPoloidalCurv R (torusParam R s θ η) = s⁻¹ := by
  rw [torusPoloidalCurv_def, torusTubeRadius_torusParam hs hρ]

/-- Toroidal principal curvature $\kappa_\theta(x) = (\rho(x) - R) / (\rho(x) s_R(x))$. -/
noncomputable def torusToroidalCurv (R : ℝ) (x : E3) : ℝ :=
  (torusCylRadius x - R) / (torusCylRadius x * torusTubeRadius R x)

lemma torusToroidalCurv_def (R : ℝ) (x : E3) :
    torusToroidalCurv R x =
      (torusCylRadius x - R) / (torusCylRadius x * torusTubeRadius R x) := by rfl

/-- Difference $\kappa_\eta(x) - \kappa_\theta(x) = R / (\rho(x) s_R(x))$ on
`torusSubfocalDomain R r`. -/
theorem torusPoloidalCurv_sub_torusToroidalCurv {R r : ℝ} {x : E3}
    (hx : x ∈ torusSubfocalDomain R r) : torusPoloidalCurv R x - torusToroidalCurv R x =
      R / (torusCylRadius x * torusTubeRadius R x) := by
  have ⟨hρ, hs⟩ := mem_torusSubfocalDomain_iff.mp hx
  rw [torusPoloidalCurv_def, torusToroidalCurv_def]; field_simp [hρ.ne', hs.ne']; ring

/-- Toroidal principal curvature along `torusParam R s θ η`: $\cos\eta / (R + s\cos\eta)$. -/
theorem torusToroidalCurv_torusParam {R s θ η : ℝ} (hs : 0 < s) (hρ : 0 < R + s * Real.cos η) :
    torusToroidalCurv R (torusParam R s θ η) = Real.cos η / (R + s * Real.cos η) := by
  rw [torusToroidalCurv_def, torusCylRadius_torusParam hρ.le,
    torusTubeRadius_torusParam hs.le hρ.le]; field_simp [hs.ne', hρ.ne']; ring

/-- Strict curvature separation $\kappa_\theta(x) < \kappa_\eta(x)$ on `torusSubfocalDomain R r`
whenever $R > 0$. -/
theorem torusToroidalCurv_lt_torusPoloidalCurv {R r : ℝ} (hR : 0 < R) {x : E3}
    (hx : x ∈ torusSubfocalDomain R r) : torusToroidalCurv R x < torusPoloidalCurv R x := by
  have ⟨hρ, hs⟩ := mem_torusSubfocalDomain_iff.mp hx
  have hpos : 0 < R / (torusCylRadius x * torusTubeRadius R x) := by positivity
  linarith [torusPoloidalCurv_sub_torusToroidalCurv hx]

/-- Sharp magnitude bound $|\kappa_\theta(x)| \le (R - r)^{-1}$ on $\{\phi_{R, r} = 0\}$
whenever $0 < r < R$. -/
theorem abs_torusToroidalCurv_le_on_zeroLevel {R r : ℝ} (hr : 0 < r) (hR : r < R) {x : E3}
    (hx : torusSignedDist R r x = 0) : |torusToroidalCurv R x| ≤ (R - r)⁻¹ := by
  have hs : torusTubeRadius R x = r := (torusSignedDist_eq_zero_iff R r x).mp hx
  have hdiff : |torusCylRadius x - R| ≤ r := by
    rw [← sq_le_sq₀ (abs_nonneg _) hr.le, sq_abs, ← hs, torusTubeRadius_sq]
    linarith [sq_nonneg (x 2)]
  have hρ_ge : R - r ≤ torusCylRadius x := by linarith [(abs_le.mp hdiff).1]
  have hρ_pos : 0 < torusCylRadius x := by linarith
  rw [torusToroidalCurv_def, hs, abs_div, abs_of_pos (mul_pos hρ_pos hr),
    div_le_iff₀ (mul_pos hρ_pos hr)]
  have h1 : r ≤ (R - r)⁻¹ * (torusCylRadius x * r) := by
    rw [inv_mul_eq_div, le_div_iff₀ (sub_pos.mpr hR)]; nlinarith
  linarith

private lemma fderiv_torusUnitNormal_coord {R : ℝ} {x : E3} (hρ : 0 < torusCylRadius x)
    (hs : 0 < torusTubeRadius R x) (v : E3) :
    let dρ := (x 0 * v 0 + x 1 * v 1) / torusCylRadius x; let ds := ⟪torusUnitNormal R x, v⟫
    let da := R * dρ / (torusCylRadius x ^ 2 * torusTubeRadius R x) -
      (torusCylRadius x - R) * ds / (torusCylRadius x * torusTubeRadius R x ^ 2)
    let a := (torusCylRadius x - R) / (torusCylRadius x * torusTubeRadius R x)
    fderiv ℝ (torusUnitNormal R) x v 0 = x 0 * da + a * v 0 ∧
      fderiv ℝ (torusUnitNormal R) x v 1 = x 1 * da + a * v 1 ∧
      fderiv ℝ (torusUnitNormal R) x v 2 =
        (v 2 - x 2 * ds / torusTubeRadius R x) / torusTubeRadius R x := by
  have hρ_fd := hasFDerivAt_torusCylRadius hρ; have hs_fd := hasFDerivAt_torusTubeRadius hρ hs
  have ha_fd := hasFDerivAt_div (hρ_fd.sub_const R) (hρ_fd.mul hs_fd) (mul_ne_zero hρ.ne' hs.ne')
  have hfd := hasFDerivAt_fin3 (f := torusUnitNormal R)
    (by convert ha_fd.mul (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 0) using 1
        ext z; simp [torusUnitNormal_apply_zero]; ring)
    (by convert ha_fd.mul (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 1) using 1
        ext z; simp [torusUnitNormal_apply_one]; ring)
    (hasFDerivAt_div (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 2) hs_fd hs.ne')
  rw [hfd.fderiv]; refine ⟨?_, ?_, ?_⟩ <;> rw [clmFin3_apply] <;> dsimp <;>
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul, PiLp.proj_apply,
      InnerProductSpace.toDual_apply_apply] <;> field_simp [hρ.ne', hs.ne']
  · ring
  · ring

/-- Normal eigenvector identity $D\mathbf{n}(x)(\mathbf{n}(x)) = 0$ on `torusSubfocalDomain`. -/
theorem fderiv_torusUnitNormal_apply_normal {R r : ℝ} {x : E3} (hx : x ∈ torusSubfocalDomain R r) :
    fderiv ℝ (torusUnitNormal R) x (torusUnitNormal R x) = 0 := by
  have ⟨hρ, hs⟩ := mem_torusSubfocalDomain_iff.mp hx
  have ⟨h0, h1, h2⟩ := fderiv_torusUnitNormal_coord hρ hs (torusUnitNormal R x)
  have hnn : ⟪torusUnitNormal R x, torusUnitNormal R x⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_torusUnitNormal_eq_one hx, one_pow]
  refine ext_fin3 ?_ ?_ ?_
  · rw [h0, hnn, torusUnitNormal_apply_zero, torusUnitNormal_apply_one, PiLp.zero_apply]
    field_simp [hρ.ne', hs.ne']
    linear_combination -(x 0 * R * (torusCylRadius x - R)) * torusCylRadius_sq x
  · rw [h1, hnn, torusUnitNormal_apply_zero, torusUnitNormal_apply_one, PiLp.zero_apply]
    field_simp [hρ.ne', hs.ne']
    linear_combination -(x 1 * R * (torusCylRadius x - R)) * torusCylRadius_sq x
  · rw [h2, hnn, torusUnitNormal_apply_two, PiLp.zero_apply]; field_simp [hs.ne']; ring

/-- Poloidal eigenvector identity
$D\mathbf{n}(x)(\hat{\boldsymbol{\eta}}(x)) = \kappa_\eta(x)\,\hat{\boldsymbol{\eta}}(x)$. -/
theorem fderiv_torusUnitNormal_apply_poloidal {R r : ℝ} {x : E3}
    (hx : x ∈ torusSubfocalDomain R r) : fderiv ℝ (torusUnitNormal R) x (torusUnitPoloidal R x) =
      torusPoloidalCurv R x • torusUnitPoloidal R x := by
  have ⟨hρ, hs⟩ := mem_torusSubfocalDomain_iff.mp hx
  have ⟨h0, h1, h2⟩ := fderiv_torusUnitNormal_coord hρ hs (torusUnitPoloidal R x)
  have hnη : ⟪torusUnitNormal R x, torusUnitPoloidal R x⟫ = 0 := by
    rw [real_inner_comm]; exact inner_torusUnitPoloidal_torusUnitNormal_eq_zero hx
  refine ext_fin3 ?_ ?_ ?_
  · rw [h0, hnη, PiLp.smul_apply, smul_eq_mul, torusUnitPoloidal_apply_zero,
      torusUnitPoloidal_apply_one, torusPoloidalCurv_def]
    field_simp [hρ.ne', hs.ne']; linear_combination (x 0 * x 2 * R) * torusCylRadius_sq x
  · rw [h1, hnη, PiLp.smul_apply, smul_eq_mul, torusUnitPoloidal_apply_zero,
      torusUnitPoloidal_apply_one, torusPoloidalCurv_def]
    field_simp [hρ.ne', hs.ne']; linear_combination (x 1 * x 2 * R) * torusCylRadius_sq x
  · rw [h2, hnη, PiLp.smul_apply, smul_eq_mul, torusUnitPoloidal_apply_two, torusPoloidalCurv_def]
    field_simp [hs.ne']; ring

/-- Toroidal eigenvector identity
$D\mathbf{n}(x)(\hat{\boldsymbol{\theta}}(x)) = \kappa_\theta(x)\,\hat{\boldsymbol{\theta}}(x)$. -/
theorem fderiv_torusUnitNormal_apply_toroidal {R r : ℝ} {x : E3}
    (hx : x ∈ torusSubfocalDomain R r) : fderiv ℝ (torusUnitNormal R) x (torusUnitToroidal x) =
      torusToroidalCurv R x • torusUnitToroidal x := by
  have ⟨hρ, hs⟩ := mem_torusSubfocalDomain_iff.mp hx
  have ⟨h0, h1, h2⟩ := fderiv_torusUnitNormal_coord hρ hs (torusUnitToroidal x)
  have hnθ : ⟪torusUnitNormal R x, torusUnitToroidal x⟫ = 0 := by
    rw [real_inner_comm]; exact inner_torusUnitToroidal_torusUnitNormal_eq_zero R x
  refine ext_fin3 ?_ ?_ ?_
  · rw [h0, hnθ, PiLp.smul_apply, smul_eq_mul, torusUnitToroidal_apply_zero,
      torusUnitToroidal_apply_one, torusToroidalCurv_def]; field_simp [hρ.ne', hs.ne']; ring
  · rw [h1, hnθ, PiLp.smul_apply, smul_eq_mul, torusUnitToroidal_apply_zero,
      torusUnitToroidal_apply_one, torusToroidalCurv_def]; field_simp [hρ.ne', hs.ne']; ring
  · rw [h2, hnθ, PiLp.smul_apply, smul_eq_mul, torusUnitToroidal_apply_two, torusToroidalCurv_def]
    ring

/-- Weingarten retraction linear map $I - \phi_{R, r}(x)\, D\mathbf{n}(x)$ on $\mathbb{R}^3$. -/
noncomputable def torusWeingartenRetract (R r : ℝ) (x : E3) : E3 →L[ℝ] E3 :=
  ContinuousLinearMap.id ℝ E3 - torusSignedDist R r x • fderiv ℝ (torusUnitNormal R) x

lemma torusWeingartenRetract_def (R r : ℝ) (x : E3) :
    torusWeingartenRetract R r x = ContinuousLinearMap.id ℝ E3 -
      torusSignedDist R r x • fderiv ℝ (torusUnitNormal R) x := by rfl

@[simp, grind =] lemma torusWeingartenRetract_apply (R r : ℝ) (x v : E3) :
    torusWeingartenRetract R r x v =
      v - torusSignedDist R r x • fderiv ℝ (torusUnitNormal R) x v := by rfl

/-- Tube Jacobian determinant $J_{R, r}(x) = \det(I - \phi_{R, r}(x)\, D\mathbf{n}(x))$. -/
noncomputable def torusTubeJac (R r : ℝ) (x : E3) : ℝ :=
  LinearMap.det (torusWeingartenRetract R r x).toLinearMap

lemma torusTubeJac_def (R r : ℝ) (x : E3) :
    torusTubeJac R r x = LinearMap.det (torusWeingartenRetract R r x).toLinearMap := by rfl

/-- Principal-curvature factorization of `torusTubeJac` on `torusSubfocalDomain R r`:
$J_{R, r}(x) = (1 - \phi_{R, r}(x)\kappa_\theta(x))(1 - \phi_{R, r}(x)\kappa_\eta(x))$. -/
theorem torusTubeJac_eq_mul {R r : ℝ} {x : E3} (hx : x ∈ torusSubfocalDomain R r) :
    torusTubeJac R r x = (1 - torusSignedDist R r x * torusToroidalCurv R x) *
      (1 - torusSignedDist R r x * torusPoloidalCurv R x) := by
  rw [torusTubeJac_def]
  have hdet := (det_and_trace_of_orthonormal_eigenvectors
    (torusWeingartenRetract R r x).toLinearMap
    ![torusUnitToroidal x, torusUnitPoloidal R x, torusUnitNormal R x]
    ![1 - torusSignedDist R r x * torusToroidalCurv R x,
      1 - torusSignedDist R r x * torusPoloidalCurv R x, 1]
    (orthonormal_torusFrame hx) fun i ↦ by
      fin_cases i <;> dsimp <;> rw [torusWeingartenRetract_apply]
      · rw [fderiv_torusUnitNormal_apply_toroidal hx, smul_smul, sub_smul, one_smul]
      · rw [fderiv_torusUnitNormal_apply_poloidal hx, smul_smul, sub_smul, one_smul]
      · rw [fderiv_torusUnitNormal_apply_normal hx, smul_zero, sub_zero, one_smul]).1
  simpa using hdet

/-- Closed-form expression of the tube Jacobian determinant on `torusSubfocalDomain R r`. -/
theorem torusTubeJac_eq_div {R r : ℝ} {x : E3} (hx : x ∈ torusSubfocalDomain R r) :
    torusTubeJac R r x = r * (R * torusTubeRadius R x + r * (torusCylRadius x - R)) /
      (torusCylRadius x * torusTubeRadius R x ^ 2) := by
  have ⟨hρ, hs⟩ := mem_torusSubfocalDomain_iff.mp hx
  rw [torusTubeJac_eq_mul hx, torusSignedDist_def, torusToroidalCurv_def, torusPoloidalCurv_def]
  field_simp [hρ.ne', hs.ne']; ring

/-- Tube Jacobian determinant along a parallel torus `torusParam R (r + h) θ η`. -/
theorem torusTubeJac_torusParam {R r h θ η : ℝ} (hrh : 0 < r + h)
    (hρ : 0 < R + (r + h) * Real.cos η) : torusTubeJac R r (torusParam R (r + h) θ η) =
      (r / (r + h)) * ((R + r * Real.cos η) / (R + (r + h) * Real.cos η)) := by
  rw [torusTubeJac_eq_div (torusParam_mem_subfocal hrh hρ), torusCylRadius_torusParam hρ.le,
    torusTubeRadius_torusParam hrh.le hρ.le]; field_simp [hrh.ne', hρ.ne']; ring

/-- Positivity of `torusTubeJac R r` on every sub-focal tube $\{|\phi_{R, r}| < r_0\}$
($0 < r$, $r_0 \le r$, $r + r_0 \le R$). -/
theorem torusTubeJac_pos_of_mem_openTube {R r r₀ : ℝ} (hr : 0 < r) (hr₀ : r₀ ≤ r)
    (hR : r + r₀ ≤ R) {x : E3} (hx : |torusSignedDist R r x| < r₀) : 0 < torusTubeJac R r x := by
  have hsub := openTube_subset_torusSubfocalDomain hr₀ hR hx
  have ⟨hρ, hs⟩ := mem_torusSubfocalDomain_iff.mp hsub; rw [torusTubeJac_eq_div hsub]
  have hdiff : |torusCylRadius x - R| ≤ torusTubeRadius R x := by
    rw [← sq_le_sq₀ (abs_nonneg _) hs.le, sq_abs, torusTubeRadius_sq]; linarith [sq_nonneg (x 2)]
  have hnum : 0 < R * torusTubeRadius R x + r * (torusCylRadius x - R) := by
    nlinarith [(abs_le.mp hdiff).1, lt_of_le_of_lt (abs_nonneg _) hx]
  positivity

/-- Poloidal directional derivative of `torusTubeJac R r` on `torusSubfocalDomain R r`:
$D J_{R, r}(x)(\hat{\boldsymbol{\eta}}(x)) = r R \phi_{R, r}(x) x_2 / (\rho(x)^2 s_R(x)^3)$. -/
theorem fderiv_torusTubeJac_apply_poloidal {R r : ℝ} {x : E3} (hx : x ∈ torusSubfocalDomain R r) :
    fderiv ℝ (torusTubeJac R r) x (torusUnitPoloidal R x) =
      r * R * torusSignedDist R r x * x 2 / (torusCylRadius x ^ 2 * torusTubeRadius R x ^ 3) := by
  have ⟨hρ, hs⟩ := mem_torusSubfocalDomain_iff.mp hx
  have heq : torusTubeJac R r =ᶠ[nhds x] fun z ↦ r ^ 2 / torusTubeRadius R z ^ 2 +
      r * R * (torusTubeRadius R z - r) / (torusCylRadius z * torusTubeRadius R z ^ 2) := by
    filter_upwards [(isOpen_torusSubfocalDomain R r).mem_nhds hx] with z hz
    have ⟨hρz, hsz⟩ := mem_torusSubfocalDomain_iff.mp hz
    rw [torusTubeJac_eq_div hz]; field_simp [hρz.ne', hsz.ne']; ring
  have hρ_fd := hasFDerivAt_torusCylRadius hρ; have hs_fd := hasFDerivAt_torusTubeRadius hρ hs
  have hs2_ne : torusTubeRadius R x ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
  have hg_fd := (hasFDerivAt_div (hasFDerivAt_const (r ^ 2) x) (hs_fd.pow 2) hs2_ne).add
    (hasFDerivAt_div ((hs_fd.sub_const r).const_mul (r * R))
      (hρ_fd.mul (hs_fd.pow 2)) (mul_ne_zero hρ.ne' hs2_ne))
  rw [(hg_fd.congr_of_eventuallyEq heq).fderiv]
  have hnη : InnerProductSpace.toDual ℝ _ (torusUnitNormal R x) (torusUnitPoloidal R x) = 0 := by
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm,
      inner_torusUnitPoloidal_torusUnitNormal_eq_zero hx]
  simp only [add_apply, sub_apply, smul_apply, zero_apply, smul_eq_mul, Pi.mul_apply,
    PiLp.proj_apply, hnη, torusUnitPoloidal_apply_zero, torusUnitPoloidal_apply_one,
    torusSignedDist_def]; field_simp [hρ.ne', hs.ne']
  linear_combination -(torusTubeRadius R x * r * R * (torusTubeRadius R x - r) * x 2) *
    torusCylRadius_sq x

/-- Poloidal directional derivative of `torusTubeJac R r` along `torusParam R (r + h) θ η`. -/
theorem fderiv_torusTubeJac_apply_poloidal_torusParam {R r h θ η : ℝ} (hrh : 0 < r + h)
    (hρ : 0 < R + (r + h) * Real.cos η) :
    fderiv ℝ (torusTubeJac R r) (torusParam R (r + h) θ η)
        (torusUnitPoloidal R (torusParam R (r + h) θ η)) =
      r * R * h * Real.sin η / ((r + h) ^ 2 * (R + (r + h) * Real.cos η) ^ 2) := by
  rw [fderiv_torusTubeJac_apply_poloidal (torusParam_mem_subfocal hrh hρ),
    torusSignedDist_torusParam hrh.le hρ.le, torusParam_apply_two,
    torusCylRadius_torusParam hρ.le, torusTubeRadius_torusParam hrh.le hρ.le]
  field_simp [hrh.ne', hρ.ne']

/-- Nonvanishing of the poloidal directional derivative of `torusTubeJac R r` off the torus
whenever $R > 0$, $r > 0$, $h \ne 0$, and $\sin\eta \ne 0$. -/
theorem fderiv_torusTubeJac_apply_poloidal_ne_zero {R r h θ η : ℝ} (hR : 0 < R) (hr : 0 < r)
    (hrh : 0 < r + h) (hρ : 0 < R + (r + h) * Real.cos η) (hh : h ≠ 0) (hsin : Real.sin η ≠ 0) :
    fderiv ℝ (torusTubeJac R r) (torusParam R (r + h) θ η)
        (torusUnitPoloidal R (torusParam R (r + h) θ η)) ≠ 0 := by
  rw [fderiv_torusTubeJac_apply_poloidal_torusParam hrh hρ]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hr.ne' hR.ne') hh) hsin)
    (mul_ne_zero (pow_ne_zero 2 hrh.ne') (pow_ne_zero 2 hρ.ne'))

/-- Euclidean divergence of `torusUnitNormal R` equals $\kappa_\theta(x) + \kappa_\eta(x)$ on
`torusSubfocalDomain R r`. -/
theorem trace_fderiv_torusUnitNormal {R r : ℝ} {x : E3} (hx : x ∈ torusSubfocalDomain R r) :
    LinearMap.trace ℝ E3 (fderiv ℝ (torusUnitNormal R) x).toLinearMap =
      torusToroidalCurv R x + torusPoloidalCurv R x := by
  have htr := (det_and_trace_of_orthonormal_eigenvectors
    (fderiv ℝ (torusUnitNormal R) x).toLinearMap
    ![torusUnitToroidal x, torusUnitPoloidal R x, torusUnitNormal R x]
    ![torusToroidalCurv R x, torusPoloidalCurv R x, 0] (orthonormal_torusFrame hx) fun i ↦ by
      fin_cases i
      · exact fderiv_torusUnitNormal_apply_toroidal hx
      · exact fderiv_torusUnitNormal_apply_poloidal hx
      · simpa using fderiv_torusUnitNormal_apply_normal hx).2
  simpa using htr

/-- The toroidal unit vector field `torusUnitToroidal` is divergence-free wherever $\rho(x) > 0$. -/
theorem trace_fderiv_torusUnitToroidal {x : E3} (hρ : 0 < torusCylRadius x) :
    LinearMap.trace ℝ E3 (fderiv ℝ torusUnitToroidal x).toLinearMap = 0 := by
  have hρ_fd := hasFDerivAt_torusCylRadius hρ
  have hfd := hasFDerivAt_fin3 (f := torusUnitToroidal)
    (hasFDerivAt_div (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 1).neg hρ_fd hρ.ne')
    (hasFDerivAt_div (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 0) hρ_fd hρ.ne')
    (hasFDerivAt_const (0 : ℝ) x)
  rw [hfd.fderiv, trace_fin3, clmFin3_apply, clmFin3_apply, clmFin3_apply]; dsimp
  simp only [sub_apply, add_apply, smul_apply, neg_apply, zero_apply,
    smul_eq_mul, PiLp.proj_apply, single_apply_fin3, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  field_simp [hρ.ne']; ring

/-- Euclidean divergence of `torusUnitPoloidal R` on `torusSubfocalDomain R r`:
$\nabla \cdot \hat{\boldsymbol{\eta}}(x) = -x_2 / (\rho(x) s_R(x))$. -/
theorem trace_fderiv_torusUnitPoloidal {R r : ℝ} {x : E3} (hx : x ∈ torusSubfocalDomain R r) :
    LinearMap.trace ℝ E3 (fderiv ℝ (torusUnitPoloidal R) x).toLinearMap =
      -x 2 / (torusCylRadius x * torusTubeRadius R x) := by
  have ⟨hρ, hs⟩ := mem_torusSubfocalDomain_iff.mp hx
  have hρ_fd := hasFDerivAt_torusCylRadius hρ; have hs_fd := hasFDerivAt_torusTubeRadius hρ hs
  have hden_ne : torusCylRadius x * torusTubeRadius R x ≠ 0 := mul_ne_zero hρ.ne' hs.ne'
  have hfd := hasFDerivAt_fin3 (f := torusUnitPoloidal R)
    (hasFDerivAt_div ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 2).mul
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 0)).neg (hρ_fd.mul hs_fd) hden_ne)
    (hasFDerivAt_div ((PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 2).mul
      (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 1)).neg (hρ_fd.mul hs_fd) hden_ne)
    (hasFDerivAt_div (hρ_fd.sub_const R) hs_fd hs.ne')
  rw [hfd.fderiv, trace_fin3, clmFin3_apply, clmFin3_apply, clmFin3_apply]; dsimp
  have hdu : ∀ i : Fin 3,
      InnerProductSpace.toDual ℝ _ (torusUnitNormal R x) (EuclideanSpace.single i 1) =
        torusUnitNormal R x i := fun i ↦ by
    rw [InnerProductSpace.toDual_apply_apply, inner_fin3]; fin_cases i <;> simp
  simp only [sub_apply, add_apply, smul_apply, neg_apply, smul_eq_mul, PiLp.proj_apply, hdu,
    torusUnitNormal_apply_zero, torusUnitNormal_apply_one, torusUnitNormal_apply_two,
    single_apply_fin3, Fin.isValue, Fin.reduceEq, ↓reduceIte]; field_simp [hρ.ne', hs.ne']
  linear_combination -(x 2 * (torusTubeRadius R x ^ 2 +
    torusCylRadius x * (torusCylRadius x - R))) * torusCylRadius_sq x

/-- Explicit angular divergence of `torusUnitPoloidal R` along `torusParam R (r + h) θ η`:
$\nabla \cdot \hat{\boldsymbol{\eta}} = -\sin\eta / (R + (r + h)\cos\eta)$. -/
theorem trace_fderiv_torusUnitPoloidal_torusParam {R r h θ η : ℝ} (hrh : 0 < r + h)
    (hρ : 0 < R + (r + h) * Real.cos η) :
    LinearMap.trace ℝ E3
        (fderiv ℝ (torusUnitPoloidal R) (torusParam R (r + h) θ η)).toLinearMap =
      -Real.sin η / (R + (r + h) * Real.cos η) := by
  rw [trace_fderiv_torusUnitPoloidal (r := r) (torusParam_mem_subfocal hrh hρ),
    torusParam_apply_two, torusCylRadius_torusParam hρ.le, torusTubeRadius_torusParam hrh.le hρ.le]
  field_simp [hrh.ne', hρ.ne']

end TorusCurvatureAndWeingarten

/-! ### 4. Zero-Level Curvature Bounds and Boundary Non-Membership -/

section TorusZeroLevelAndBoundary

/-- When $0 < r < R$, the zero level set $\{\phi_{R, r} = 0\}$ is contained in
`torusSubfocalDomain R r`. -/
theorem torusZeroLevel_subset_torusSubfocalDomain {R r : ℝ} (hr : 0 < r) (hR : r < R) :
    {x | torusSignedDist R r x = 0} ⊆ torusSubfocalDomain R r := by
  intro x hx
  have hr₀ : 0 < min r (R - r) := lt_min hr (sub_pos.mpr hR)
  exact openTube_subset_torusSubfocalDomain (min_le_left r (R - r))
    (by linarith [min_le_right r (R - r)])
    (by rw [Set.mem_ofPred_eq, hx, abs_zero]; exact hr₀)

/-- On $\{\phi_{R, r} = 0\}$, the poloidal principal curvature equals $r^{-1}$. -/
theorem torusPoloidalCurv_of_torusSignedDist_eq_zero {R r : ℝ} {x : E3}
    (hx : torusSignedDist R r x = 0) : torusPoloidalCurv R x = r⁻¹ := by
  rw [torusPoloidalCurv_def, (torusSignedDist_eq_zero_iff R r x).mp hx]

/-- When $0 < r < R$, every point of $\{\phi_{R, r} = 0\}$ satisfies strict curvature separation
$\kappa_\theta(x) < \kappa_\eta(x)$. -/
theorem torusToroidalCurv_lt_torusPoloidalCurv_on_zeroLevel {R r : ℝ} (hr : 0 < r) (hR : r < R)
    {x : E3} (hx : torusSignedDist R r x = 0) :
    torusToroidalCurv R x < torusPoloidalCurv R x :=
  torusToroidalCurv_lt_torusPoloidalCurv (hr.trans hR)
    (torusZeroLevel_subset_torusSubfocalDomain hr hR hx)

/-- On any sub-focal parallel level $h \ne 0$ ($|h| < r$, $r + |h| < R$) of a torus with
$0 < r < R$, there exists a point in `torusSubfocalDomain R r` at signed distance $h$ where the
poloidal directional derivative of `torusTubeJac R r` does not vanish. -/
theorem exists_offSurface_fderiv_torusTubeJac_apply_poloidal_ne_zero {R r h : ℝ}
    (hr : 0 < r) (hR : r < R) (hh0 : h ≠ 0) (hh : |h| < r) (hRh : r + |h| < R) :
    ∃ x ∈ torusSubfocalDomain R r, torusSignedDist R r x = h ∧
      fderiv ℝ (torusTubeJac R r) x (torusUnitPoloidal R x) ≠ 0 := by
  have hmem := torusPoint_mem_torusSubfocalDomain hh hRh 0 (Real.pi / 2)
  have hrh : 0 < r + h := by linarith [(abs_lt.mp hh).1]
  have hρ : 0 < R + (r + h) * Real.cos (Real.pi / 2) := by
    rw [Real.cos_pi_div_two, mul_zero, add_zero]; exact hr.trans hR
  refine ⟨torusPoint R r h 0 (Real.pi / 2), hmem.1, hmem.2, ?_⟩
  rw [torusPoint_def]
  exact fderiv_torusTubeJac_apply_poloidal_ne_zero (hr.trans hR) hr hrh hρ hh0 (by simp)

/-- Negative witness: the origin on the symmetry axis is not in `torusSubfocalDomain`. -/
theorem zero_notMem_torusSubfocalDomain (R r : ℝ) : (0 : E3) ∉ torusSubfocalDomain R r := by
  simp [mem_torusSubfocalDomain_iff]

/-- Negative witness: the core-circle point $(R, 0, 0)$ ($R \ge 0$) is not in
`torusSubfocalDomain R r`. -/
theorem coreCircle_notMem_torusSubfocalDomain {R : ℝ} (hR : 0 ≤ R) (r : ℝ) :
    WithLp.toLp 2 ![R, 0, 0] ∉ torusSubfocalDomain R r := by
  rw [mem_torusSubfocalDomain_iff]; rintro ⟨-, hs⟩
  rw [torusTubeRadius_def, torusCylRadius_def] at hs
  change 0 < Real.sqrt ((Real.sqrt (R ^ 2 + 0 ^ 2) - R) ^ 2 + 0 ^ 2) at hs
  simp [Real.sqrt_sq hR] at hs

example :
    let p := torusParam 1 (1 / 2) 0 (Real.pi / 2)
    p = WithLp.toLp 2 ![1, 0, 1 / 2] ∧ p ∈ torusSubfocalDomain 1 (1 / 2) ∧
      torusSignedDist 1 (1 / 2) p = 0 ∧ torusUnitToroidal p = WithLp.toLp 2 ![0, 1, 0] ∧
      torusUnitPoloidal 1 p = WithLp.toLp 2 ![-1, 0, 0] ∧
      torusUnitNormal 1 p = WithLp.toLp 2 ![0, 0, 1] ∧
      torusPoloidalCurv 1 p = 2 ∧ torusToroidalCurv 1 p = 0 := by
  have hρ : 0 < (1 : ℝ) + (1 / 2) * Real.cos (Real.pi / 2) := by simp
  have hs : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨ext_fin3 (by simp) (by simp) (by simp), torusParam_mem_subfocal hs hρ,
    torusSignedDist_torusParam_zero hs.le (by norm_num), ?_, ?_, ?_, ?_, ?_⟩
  · rw [torusUnitToroidal_torusParam hρ]; exact ext_fin3 (by simp) (by simp) (by simp)
  · rw [torusUnitPoloidal_torusParam hs hρ]; exact ext_fin3 (by simp) (by simp) (by simp)
  · rw [torusUnitNormal_torusParam hs hρ]; exact ext_fin3 (by simp) (by simp) (by simp)
  · rw [torusPoloidalCurv_torusParam hs.le hρ.le]; norm_num
  · rw [torusToroidalCurv_torusParam hs hρ]; simp

example :
    let p := torusPoint 1 (1 / 2) (1 / 10) 0 (Real.pi / 2)
    p = WithLp.toLp 2 ![1, 0, 3 / 5] ∧ p ∈ torusSubfocalDomain 1 (1 / 2) ∧
      torusSignedDist 1 (1 / 2) p = 1 / 10 ∧
      fderiv ℝ (torusTubeJac 1 (1 / 2)) p (torusUnitPoloidal 1 p) = 5 / 36 ∧
      fderiv ℝ (torusTubeJac 1 (1 / 2)) p (torusUnitPoloidal 1 p) ≠ 0 := by
  have hmem := torusPoint_mem_torusSubfocalDomain (R := 1) (r := 1 / 2) (h := 1 / 10)
    (by norm_num) (by norm_num) 0 (Real.pi / 2)
  have hderiv : fderiv ℝ (torusTubeJac 1 (1 / 2)) (torusPoint 1 (1 / 2) (1 / 10) 0 (Real.pi / 2))
      (torusUnitPoloidal 1 (torusPoint 1 (1 / 2) (1 / 10) 0 (Real.pi / 2))) = 5 / 36 := by
    rw [torusPoint_def, fderiv_torusTubeJac_apply_poloidal_torusParam (by norm_num) (by simp)]
    simp only [Real.sin_pi_div_two, Real.cos_pi_div_two]; norm_num
  exact ⟨ext_fin3 (by simp) (by simp) (by simp; norm_num), hmem.1, hmem.2, hderiv,
    by rw [hderiv]; norm_num⟩

end TorusZeroLevelAndBoundary

end PaperLib.EuclideanGeometry
