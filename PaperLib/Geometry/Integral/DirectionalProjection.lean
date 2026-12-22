module

public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.Geometry.Euclidean.Circle

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Planar Directional Projections, Needle Lines, Cones, and Metric Thickenings

Planar bridge between $\mathbb{C}$ and `EuclideanSpace ℝ (Fin 2)` (`complexEuclideanEquiv`), polar
frames (`polarUnitVec`, `polarOrthVec`), directional projections (`lineProjCoord`,
`lineProjCoordCLM`, `lineProj`), orthogonal needle lines (`orthNeedleLine`), open planar cones and
sectors (`planarDoubleCone`, `planarTruncatedCone`, `planarUpperSector`) with the $\pi s$ angular
measure bound (`volume_setOf_mem_planarDoubleCone_Icc_le`), disk projections, compact intersections,
joint $(\theta, t)$-incidence measurability, and metric thickening commutation.

## Main declarations

- `complexEuclideanEquiv`, `polarUnitVec`, `polarOrthVec`, `polarCoordProjUnit`,
  `polarCoordProjOrth`: $\mathbb{C} \simeq_{\mathrm{li}} \mathbb{R}^2$ bridge and polar frame.
- `unitDir`, `unitDirLinearIsometryEquiv`, `lineProjCoord`, `lineProjCoordCLM`, `lineProj`,
  `orthNeedleLine`: directional projections, Parseval identity, and orthogonal needle slices.
- `planarDoubleCone`, `planarTruncatedCone`, `planarUpperSector`,
  `volume_setOf_mem_planarDoubleCone_Icc_le`: open planar cones/sectors and angular measure bound.
- `image_lineProjCoord_iInter_of_antitone_isCompact`, `isSigmaCompact_cthickening`,
  `isSigmaCompact_thickening`, `image_lineProjCoord_thickening`,
  `image_lineProjCoord_cthickening_of_isBounded`, `cthickening_iUnion_closedBall`: compact
  intersections, joint incidence measurability, and metric thickenings.

## References

* Mohammad Taha Shah, Gourab Ghatak, Shobha Sundar Ram, *Fine Grained Analysis and Optimization
  of Large Scale Automotive Radar Networks*, arXiv:2412.00441 (2024) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

section PlanarEuclideanBridge

open MeasureTheory
open scoped RealInnerProductSpace

/-- Canonical $\mathbb{R}$-linear isometric equivalence $\mathbb{C} \simeq_{\mathrm{li}}
\mathbb{R}^2$ via $\{1, i\}$. -/
noncomputable def complexEuclideanEquiv : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr

lemma complexEuclideanEquiv_def : complexEuclideanEquiv = Complex.orthonormalBasisOneI.repr := rfl

@[simp, grind =] theorem complexEuclideanEquiv_apply (z : ℂ) :
    complexEuclideanEquiv z = !₂[z.re, z.im] := by
  ext i; fin_cases i <;> simp [complexEuclideanEquiv_def]

@[simp, grind =] theorem complexEuclideanEquiv_symm_apply (x : EuclideanSpace ℝ (Fin 2)) :
    complexEuclideanEquiv.symm x = (x 0 : ℂ) + (x 1 : ℂ) * Complex.I :=
  Complex.orthonormalBasisOneI_repr_symm_apply x

/-- `complexEuclideanEquiv` preserves Lebesgue volume between $\mathbb{C}$ and $\mathbb{R}^2$. -/
theorem measurePreserving_complexEuclideanEquiv :
    MeasurePreserving complexEuclideanEquiv volume volume := complexEuclideanEquiv.measurePreserving

/-- The planar unit vector $(\cos\theta, \sin\theta)$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def polarUnitVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos θ, Real.sin θ]

lemma polarUnitVec_def (θ : ℝ) : polarUnitVec θ = !₂[Real.cos θ, Real.sin θ] := rfl

@[simp, grind =] theorem polarUnitVec_apply_zero (θ : ℝ) : polarUnitVec θ 0 = Real.cos θ := rfl

@[simp, grind =] theorem polarUnitVec_apply_one (θ : ℝ) : polarUnitVec θ 1 = Real.sin θ := rfl

/-- `polarUnitVec` agrees with `TauCeti.circleSphereHomeomorph` on `AddCircle (2 * π)`. -/
theorem polarUnitVec_eq_circleSphereHomeomorph (θ : ℝ) :
    polarUnitVec θ = (TauCeti.circleSphereHomeomorph θ : EuclideanSpace ℝ (Fin 2)) := by
  rw [TauCeti.circleSphereHomeomorph_coe, polarUnitVec_def]

/-- Every `polarUnitVec` lies on `Metric.sphere 0 1` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem polarUnitVec_mem_sphere (θ : ℝ) :
    polarUnitVec θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [polarUnitVec_eq_circleSphereHomeomorph]; exact (TauCeti.circleSphereHomeomorph θ).property

/-- Every `polarUnitVec` has Euclidean $L^2$ norm $1$. -/
@[simp, grind =] theorem norm_polarUnitVec (θ : ℝ) : ‖polarUnitVec θ‖ = 1 :=
  norm_eq_of_mem_sphere ⟨polarUnitVec θ, polarUnitVec_mem_sphere θ⟩

/-- `polarUnitVec` is continuous on $\mathbb{R}$. -/
@[continuity, fun_prop] theorem continuous_polarUnitVec : Continuous polarUnitVec := by
  rw [show polarUnitVec = fun θ : ℝ ↦
      (TauCeti.circleSphereHomeomorph (θ : AddCircle (2 * Real.pi)) : EuclideanSpace ℝ (Fin 2)) from
    funext polarUnitVec_eq_circleSphereHomeomorph]
  exact continuous_subtypeVal.comp
    (TauCeti.circleSphereHomeomorph.continuous.comp continuous_quotient_mk')

/-- The orthogonal unit vector $(-\sin\theta, \cos\theta)$ in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def polarOrthVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[-Real.sin θ, Real.cos θ]

lemma polarOrthVec_def (θ : ℝ) : polarOrthVec θ = !₂[-Real.sin θ, Real.cos θ] := rfl

@[simp, grind =] theorem polarOrthVec_apply_zero (θ : ℝ) : polarOrthVec θ 0 = -Real.sin θ := rfl

@[simp, grind =] theorem polarOrthVec_apply_one (θ : ℝ) : polarOrthVec θ 1 = Real.cos θ := rfl

/-- `polarOrthVec` equals `polarUnitVec` shifted by $\pi / 2$. -/
theorem polarOrthVec_eq_polarUnitVec (θ : ℝ) : polarOrthVec θ = polarUnitVec (θ + Real.pi / 2) := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

/-- Every `polarOrthVec` lies on `Metric.sphere 0 1` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem polarOrthVec_mem_sphere (θ : ℝ) :
    polarOrthVec θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [polarOrthVec_eq_polarUnitVec]; exact polarUnitVec_mem_sphere (θ + Real.pi / 2)

/-- Every `polarOrthVec` has Euclidean $L^2$ norm $1$. -/
@[simp, grind =] theorem norm_polarOrthVec (θ : ℝ) : ‖polarOrthVec θ‖ = 1 :=
  norm_eq_of_mem_sphere ⟨polarOrthVec θ, polarOrthVec_mem_sphere θ⟩

/-- `polarOrthVec` is continuous on $\mathbb{R}$. -/
@[continuity, fun_prop] theorem continuous_polarOrthVec : Continuous polarOrthVec := by
  rw [show polarOrthVec = fun θ : ℝ ↦ polarUnitVec (θ + Real.pi / 2) from
    funext polarOrthVec_eq_polarUnitVec]
  exact continuous_polarUnitVec.comp (continuous_id.add continuous_const)

/-- Scalar inner-product coordinate of $z \in \mathbb{R}^2$ along `polarUnitVec`. -/
noncomputable def polarCoordProjUnit (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪polarUnitVec θ, z⟫

lemma polarCoordProjUnit_def (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    polarCoordProjUnit θ z = ⟪polarUnitVec θ, z⟫ := rfl

/-- Coordinate expansion of `polarCoordProjUnit` as $z_0 \cos\theta + z_1 \sin\theta$. -/
theorem polarCoordProjUnit_eq (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    polarCoordProjUnit θ z = z 0 * Real.cos θ + z 1 * Real.sin θ := by
  simp only [polarCoordProjUnit_def, polarUnitVec_def, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one]

/-- Commuted inner product with `polarUnitVec`. -/
theorem inner_polarUnitVec_right (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪z, polarUnitVec θ⟫ = polarCoordProjUnit θ z := real_inner_comm (polarUnitVec θ) z

/-- Scalar inner-product coordinate of $z \in \mathbb{R}^2$ along `polarOrthVec`. -/
noncomputable def polarCoordProjOrth (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪polarOrthVec θ, z⟫

lemma polarCoordProjOrth_def (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    polarCoordProjOrth θ z = ⟪polarOrthVec θ, z⟫ := rfl

/-- Coordinate expansion of `polarCoordProjOrth` as $-z_0 \sin\theta + z_1 \cos\theta$. -/
theorem polarCoordProjOrth_eq (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    polarCoordProjOrth θ z = -z 0 * Real.sin θ + z 1 * Real.cos θ := by
  simp only [polarCoordProjOrth_def, polarOrthVec_def, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one]; ring

/-- Commuted inner product with `polarOrthVec`. -/
theorem inner_polarOrthVec_right (θ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ⟪z, polarOrthVec θ⟫ = polarCoordProjOrth θ z := real_inner_comm (polarOrthVec θ) z

/-- `polarCoordProjOrth` vanishes on `polarUnitVec`. -/
@[simp, grind =] theorem polarCoordProjOrth_polarUnitVec (θ : ℝ) :
    polarCoordProjOrth θ (polarUnitVec θ) = 0 := by
  rw [polarCoordProjOrth_eq, polarUnitVec_apply_zero, polarUnitVec_apply_one]; ring

/-- `polarOrthVec` and `polarUnitVec` are orthogonal at every angle. -/
theorem inner_polarOrthVec_polarUnitVec (θ : ℝ) : ⟪polarOrthVec θ, polarUnitVec θ⟫ = 0 :=
  polarCoordProjOrth_polarUnitVec θ

/-- Orthonormal basis expansion of $z \in \mathbb{R}^2$ along `polarUnitVec` and `polarOrthVec`. -/
theorem polarCoordProjUnit_smul_add_polarCoordProjOrth_smul (θ : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    polarCoordProjUnit θ z • polarUnitVec θ + polarCoordProjOrth θ z • polarOrthVec θ = z := by
  ext i; fin_cases i
  · change polarCoordProjUnit θ z * polarUnitVec θ 0 +
        polarCoordProjOrth θ z * polarOrthVec θ 0 = z 0
    rw [polarCoordProjUnit_eq, polarCoordProjOrth_eq, polarUnitVec_apply_zero,
      polarOrthVec_apply_zero]; linear_combination z 0 * Real.cos_sq_add_sin_sq θ
  · change polarCoordProjUnit θ z * polarUnitVec θ 1 +
        polarCoordProjOrth θ z * polarOrthVec θ 1 = z 1
    rw [polarCoordProjUnit_eq, polarCoordProjOrth_eq, polarUnitVec_apply_one,
      polarOrthVec_apply_one]; linear_combination z 1 * Real.cos_sq_add_sin_sq θ

end PlanarEuclideanBridge

section DirectionalProjections

open MeasureTheory
open scoped RealInnerProductSpace

/-- The unit direction $e^{i\theta} \in \mathbb{C}$ at angle $\theta \in \mathbb{R}$. -/
noncomputable def unitDir (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

lemma unitDir_def (θ : ℝ) : unitDir θ = Complex.exp (θ * Complex.I) := rfl

@[simp, grind =] lemma re_unitDir (θ : ℝ) : (unitDir θ).re = Real.cos θ :=
  Complex.exp_ofReal_mul_I_re θ

@[simp, grind =] lemma im_unitDir (θ : ℝ) : (unitDir θ).im = Real.sin θ :=
  Complex.exp_ofReal_mul_I_im θ

/-- Every unit direction $e^{i\theta}$ has complex norm $1$. -/
@[simp, grind =] theorem norm_unitDir (θ : ℝ) : ‖unitDir θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

/-- Under `complexEuclideanEquiv`, $e^{i\theta}$ maps to `polarUnitVec` at $\theta$. -/
theorem complexEuclideanEquiv_unitDir (θ : ℝ) :
    complexEuclideanEquiv (unitDir θ) = polarUnitVec θ := by ext i; fin_cases i <;> simp

/-- Under `complexEuclideanEquiv`, $i e^{i\theta}$ maps to `polarOrthVec` at $\theta$. -/
theorem complexEuclideanEquiv_I_mul_unitDir (θ : ℝ) :
    complexEuclideanEquiv (Complex.I * unitDir θ) = polarOrthVec θ := by ext i; fin_cases i <;> simp

/-- Real linear isometric equivalence of $\mathbb{C}$ given by multiplication by $e^{i\theta}$. -/
noncomputable def unitDirLinearIsometryEquiv (θ : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ := rotation (Circle.exp θ)

lemma unitDirLinearIsometryEquiv_def (θ : ℝ) :
    unitDirLinearIsometryEquiv θ = rotation (Circle.exp θ) := rfl

@[simp, grind =] theorem unitDirLinearIsometryEquiv_apply (θ : ℝ) (z : ℂ) :
    unitDirLinearIsometryEquiv θ z = unitDir θ * z := by
  rw [unitDirLinearIsometryEquiv_def, rotation_apply, Circle.coe_exp, unitDir_def]

@[simp, grind =] theorem unitDirLinearIsometryEquiv_symm_apply (θ : ℝ) (z : ℂ) :
    (unitDirLinearIsometryEquiv θ).symm z = unitDir (-θ) * z := by
  rw [unitDirLinearIsometryEquiv_def, rotation_symm, ← Circle.exp_neg, rotation_apply,
    Circle.coe_exp, unitDir_def]

/-- Signed scalar orthogonal projection coordinate $\mathrm{Re}\,z \cos\theta +
\mathrm{Im}\,z \sin\theta$ onto $l_\theta = \mathbb{R} e^{i\theta}$. -/
noncomputable def lineProjCoord (θ : ℝ) (z : ℂ) : ℝ := z.re * Real.cos θ + z.im * Real.sin θ

lemma lineProjCoord_def (θ : ℝ) (z : ℂ) :
    lineProjCoord θ z = z.re * Real.cos θ + z.im * Real.sin θ := rfl

@[simp, grind =] theorem lineProjCoord_zero_right (θ : ℝ) : lineProjCoord θ 0 = 0 := by
  simp [lineProjCoord_def]

@[simp, grind =] theorem lineProjCoord_zero (z : ℂ) : lineProjCoord 0 z = z.re := by
  simp [lineProjCoord_def]

@[simp, grind =] theorem lineProjCoord_pi_div_two (z : ℂ) :
    lineProjCoord (Real.pi / 2) z = z.im := by simp [lineProjCoord_def]

lemma lineProjCoord_ofReal (θ x : ℝ) : lineProjCoord θ (x : ℂ) = x * Real.cos θ := by
  simp [lineProjCoord_def]

/-- `lineProjCoord` is additive in $z \in \mathbb{C}$. -/
theorem lineProjCoord_add (θ : ℝ) (z w : ℂ) :
    lineProjCoord θ (z + w) = lineProjCoord θ z + lineProjCoord θ w := by
  simp only [lineProjCoord_def, Complex.add_re, Complex.add_im]; ring

/-- `lineProjCoord` preserves subtraction in $z \in \mathbb{C}$. -/
theorem lineProjCoord_sub (θ : ℝ) (z w : ℂ) :
    lineProjCoord θ (z - w) = lineProjCoord θ z - lineProjCoord θ w := by
  simp only [lineProjCoord_def, Complex.sub_re, Complex.sub_im]; ring

/-- `lineProjCoord` is $\mathbb{R}$-homogeneous. -/
theorem lineProjCoord_smul (θ r : ℝ) (z : ℂ) :
    lineProjCoord θ (r • z) = r * lineProjCoord θ z := by
  simp only [lineProjCoord_def, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]; ring

/-- `lineProjCoord` commutes with real complex multiplication. -/
theorem lineProjCoord_ofReal_mul (θ r : ℝ) (z : ℂ) :
    lineProjCoord θ ((r : ℂ) * z) = r * lineProjCoord θ z := by
  rw [← Complex.real_smul]; exact lineProjCoord_smul θ r z

/-- Rotating $z$ by $e^{i\varphi}$ shifts the projection angle to $\theta - \varphi$. -/
theorem lineProjCoord_exp_mul (θ φ : ℝ) (z : ℂ) :
    lineProjCoord θ (Complex.exp (φ * Complex.I) * z) = lineProjCoord (θ - φ) z := by
  simp only [lineProjCoord_def, Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im, Real.cos_sub, Real.sin_sub]; ring

/-- Complex conjugation reflects the projection angle $\theta \mapsto -\theta$. -/
theorem lineProjCoord_conj (θ : ℝ) (z : ℂ) :
    lineProjCoord θ (starRingEnd ℂ z) = lineProjCoord (-θ) z := by simp [lineProjCoord_def]

/-- Shifting the projection angle by $\pi$ negates `lineProjCoord`. -/
theorem lineProjCoord_add_pi (θ : ℝ) (z : ℂ) :
    lineProjCoord (θ + Real.pi) z = -lineProjCoord θ z := by
  simp only [lineProjCoord_def, Real.cos_add_pi, Real.sin_add_pi]; ring

@[simp, grind =] lemma lineProjCoord_unitDir_self (θ : ℝ) : lineProjCoord θ (unitDir θ) = 1 := by
  simp only [lineProjCoord_def, re_unitDir, im_unitDir]; linear_combination Real.cos_sq_add_sin_sq θ

lemma lineProjCoord_ofReal_mul_exp (θ t : ℝ) :
    lineProjCoord θ ((t : ℂ) * Complex.exp (θ * Complex.I)) = t := by
  rw [lineProjCoord_ofReal_mul, ← unitDir_def, lineProjCoord_unitDir_self, mul_one]

@[simp, grind =] lemma lineProjCoord_I_mul_unitDir (θ : ℝ) :
    lineProjCoord θ (Complex.I * unitDir θ) = 0 := by
  simp only [lineProjCoord_def, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    re_unitDir, im_unitDir]; ring

/-- `lineProjCoord` equals the real inner product $\langle e^{i\theta}, z \rangle_{\mathbb{R}}$. -/
theorem lineProjCoord_eq_inner (θ : ℝ) (z : ℂ) : lineProjCoord θ z = ⟪unitDir θ, z⟫ := by
  simp only [lineProjCoord_def, Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im,
    re_unitDir, im_unitDir]; ring

/-- Under `complexEuclideanEquiv`, `lineProjCoord` equals
$\langle (\cos\theta, \sin\theta), \Phi(z) \rangle$. -/
theorem lineProjCoord_eq_inner_polarUnitVec (θ : ℝ) (z : ℂ) :
    lineProjCoord θ z = ⟪polarUnitVec θ, complexEuclideanEquiv z⟫ := by
  rw [lineProjCoord_eq_inner, ← complexEuclideanEquiv.inner_map_map, complexEuclideanEquiv_unitDir]

/-- Orthogonal basis expansion of $z \in \mathbb{C}$ along $e^{i\theta}$ and $i e^{i\theta}$. -/
theorem eq_lineProjCoord_unitDir_add_orth (θ : ℝ) (z : ℂ) :
    (lineProjCoord θ z : ℂ) * unitDir θ +
      (lineProjCoord (θ + Real.pi / 2) z : ℂ) * (Complex.I * unitDir θ) = z := by
  apply Complex.ext <;>
    simp only [lineProjCoord_def, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Complex.add_re,
      Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, re_unitDir, im_unitDir]
  · linear_combination z.re * Real.cos_sq_add_sin_sq θ
  · linear_combination z.im * Real.cos_sq_add_sin_sq θ

/-- **Orthogonal Parseval identity**: the squares of `lineProjCoord` at $\theta$ and
$\theta + \pi / 2$ sum to $\|z\|^2$. -/
theorem lineProjCoord_sq_add_orth_sq (θ : ℝ) (z : ℂ) :
    lineProjCoord θ z ^ 2 + lineProjCoord (θ + Real.pi / 2) z ^ 2 = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [lineProjCoord_def, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  linear_combination (z.re ^ 2 + z.im ^ 2) * Real.cos_sq_add_sin_sq θ

/-- Cauchy--Schwarz bound $|\mathrm{lineProjCoord}_\theta(z)| \le \|z\|$. -/
theorem abs_lineProjCoord_le_norm (θ : ℝ) (z : ℂ) : |lineProjCoord θ z| ≤ ‖z‖ := by
  rw [lineProjCoord_eq_inner]
  exact (abs_real_inner_le_norm (unitDir θ) z).trans_eq (by rw [norm_unitDir, one_mul])

/-- `lineProjCoord` at $\theta$ is $1$-Lipschitz in $z$. -/
theorem abs_lineProjCoord_sub_le (θ : ℝ) (z w : ℂ) :
    |lineProjCoord θ z - lineProjCoord θ w| ≤ ‖z - w‖ := by
  rw [← lineProjCoord_sub]; exact abs_lineProjCoord_le_norm θ (z - w)

/-- For each angle $\theta \in \mathbb{R}$, `lineProjCoord` at $\theta$ is $1$-Lipschitz. -/
theorem lipschitzWith_lineProjCoord (θ : ℝ) : LipschitzWith 1 (lineProjCoord θ) :=
  LipschitzWith.of_dist_le_mul fun z w ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using abs_lineProjCoord_sub_le θ z w

/-- Joint continuity of $(\theta, z) \mapsto \mathrm{lineProjCoord}_\theta(z)$. -/
@[continuity, fun_prop]
theorem continuous_lineProjCoord_uncurry : Continuous (fun p : ℝ × ℂ ↦ lineProjCoord p.1 p.2) := by
  simp_rw [lineProjCoord_def]; fun_prop

/-- `lineProjCoord` at $\theta$ is continuous. -/
@[continuity, fun_prop] theorem continuous_lineProjCoord (θ : ℝ) : Continuous (lineProjCoord θ) :=
  (lipschitzWith_lineProjCoord θ).continuous

/-- `lineProjCoord` at $\theta$ is Borel measurable. -/
@[fun_prop] theorem measurable_lineProjCoord (θ : ℝ) : Measurable (lineProjCoord θ) :=
  (continuous_lineProjCoord θ).measurable

/-- Bundled continuous $\mathbb{R}$-linear functional on $\mathbb{C}$ given by `lineProjCoord`. -/
noncomputable def lineProjCoordCLM (θ : ℝ) : ℂ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := lineProjCoord θ, map_add' := lineProjCoord_add θ,
      map_smul' := fun r z ↦ by rw [RingHom.id_apply, lineProjCoord_smul, smul_eq_mul] }
    1 fun z ↦ by rw [one_mul, Real.norm_eq_abs]; exact abs_lineProjCoord_le_norm θ z

lemma lineProjCoordCLM_def (θ : ℝ) : (lineProjCoordCLM θ : ℂ → ℝ) = lineProjCoord θ := rfl

@[simp, grind =] theorem lineProjCoordCLM_apply (θ : ℝ) (z : ℂ) :
    lineProjCoordCLM θ z = lineProjCoord θ z := rfl

/-- Orthogonal geometric projection $\mathrm{lineProjCoord}_\theta(z)\,e^{i\theta}$ onto
$l_\theta = \mathbb{R} e^{i\theta} \subseteq \mathbb{C}$. -/
noncomputable def lineProj (θ : ℝ) (z : ℂ) : ℂ :=
  (lineProjCoord θ z : ℂ) * Complex.exp (θ * Complex.I)

@[simp, grind =] theorem lineProj_apply (θ : ℝ) (z : ℂ) :
    lineProj θ z = (lineProjCoord θ z : ℂ) * Complex.exp (θ * Complex.I) := rfl

private lemma lipschitzWith_lineProj (θ : ℝ) : LipschitzWith 1 (lineProj θ) :=
  LipschitzWith.of_dist_le_mul fun z w ↦ by
    simp only [lineProj_apply, dist_eq_norm, ← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
      mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, NNReal.coe_one, one_mul]
    exact abs_lineProjCoord_sub_le θ z w

/-- $\mu_H^1(\mathrm{lineProj}_\theta(E)) = \mathrm{volume}(\mathrm{lineProjCoord}_\theta(E))$. -/
theorem hausdorffMeasure_one_image_lineProj (θ : ℝ) (E : Set ℂ) :
    μH[1] (lineProj θ '' E) = volume (lineProjCoord θ '' E) := by
  rw [show lineProj θ '' E =
      ((rotation (Circle.exp θ)) ∘ Complex.ofReal) '' (lineProjCoord θ '' E) by
    rw [← Set.image_comp]; congr 1; ext z
    simp only [Function.comp_apply, lineProj_apply, rotation_apply, Circle.coe_exp, mul_comm],
    ((rotation (Circle.exp θ)).isometry.comp Complex.isometry_ofReal).hausdorffMeasure_image
      (Or.inl zero_le_one),
    hausdorffMeasure_real]

/-- The Lebesgue length of $\mathrm{lineProjCoord}_\theta(E)$ never exceeds $\mu_H^1(E)$. -/
theorem volume_image_lineProjCoord_le_hausdorffMeasure_one (θ : ℝ) (E : Set ℂ) :
    volume (lineProjCoord θ '' E) ≤ μH[1] E := by
  rw [← hausdorffMeasure_one_image_lineProj]
  simpa using (lipschitzWith_lineProj θ).hausdorffMeasure_image_le zero_le_one E

end DirectionalProjections

section PlanarConesAndSectors

open MeasureTheory Set
open scoped ENNReal

/-- Open planar double cone $\{w \in \mathbb{C} \mid |\mathrm{lineProjCoord}_\theta(w - z)| <
s \|w - z\|\}$ around $i e^{i\theta}$ at apex $z$ with aperture parameter $s$. -/
def planarDoubleCone (θ s : ℝ) (z : ℂ) : Set ℂ :=
  {w : ℂ | |lineProjCoord θ (w - z)| < s * ‖w - z‖}

lemma planarDoubleCone_def (θ s : ℝ) (z : ℂ) :
    planarDoubleCone θ s z = {w : ℂ | |lineProjCoord θ (w - z)| < s * ‖w - z‖} := rfl

@[simp, grind =] theorem mem_planarDoubleCone_iff {θ s : ℝ} {z w : ℂ} :
    w ∈ planarDoubleCone θ s z ↔ |lineProjCoord θ (w - z)| < s * ‖w - z‖ := Iff.rfl

/-- Every `planarDoubleCone` is open in $\mathbb{C}$. -/
theorem isOpen_planarDoubleCone (θ s : ℝ) (z : ℂ) : IsOpen (planarDoubleCone θ s z) :=
  isOpen_lt ((continuous_lineProjCoord θ).comp (continuous_id.sub continuous_const)).abs
    (continuous_const.mul (continuous_id.sub continuous_const).norm)

/-- Radius-$R$ truncated open double cone $\{w \in C(\theta, s, z) \mid \mathrm{dist}(w, z) <
R\}$. -/
def planarTruncatedCone (θ s R : ℝ) (z : ℂ) : Set ℂ :=
  {w : ℂ | w ∈ planarDoubleCone θ s z ∧ dist w z < R}

lemma planarTruncatedCone_def (θ s R : ℝ) (z : ℂ) :
    planarTruncatedCone θ s R z = {w : ℂ | w ∈ planarDoubleCone θ s z ∧ dist w z < R} := rfl

@[grind =] theorem mem_planarTruncatedCone_iff {θ s R : ℝ} {z w : ℂ} :
    w ∈ planarTruncatedCone θ s R z ↔ w ∈ planarDoubleCone θ s z ∧ dist w z < R := Iff.rfl

/-- Every `planarTruncatedCone` is open in $\mathbb{C}$. -/
theorem isOpen_planarTruncatedCone (θ s R : ℝ) (z : ℂ) : IsOpen (planarTruncatedCone θ s R z) :=
  (isOpen_planarDoubleCone θ s z).inter
    (isOpen_lt (continuous_id.dist continuous_const) continuous_const)

/-- Open upper sector $\{w \in C(\theta, s, R, z) \mid
\mathrm{lineProjCoord}_{\theta + \pi/2}(w - z) > 0\}$. -/
def planarUpperSector (θ s R : ℝ) (z : ℂ) : Set ℂ :=
  {w : ℂ | w ∈ planarTruncatedCone θ s R z ∧ 0 < lineProjCoord (θ + Real.pi / 2) (w - z)}

lemma planarUpperSector_def (θ s R : ℝ) (z : ℂ) :
    planarUpperSector θ s R z =
      {w : ℂ | w ∈ planarTruncatedCone θ s R z ∧ 0 < lineProjCoord (θ + Real.pi / 2) (w - z)} := rfl

@[grind =] theorem mem_planarUpperSector_iff {θ s R : ℝ} {z w : ℂ} :
    w ∈ planarUpperSector θ s R z ↔
      w ∈ planarTruncatedCone θ s R z ∧ 0 < lineProjCoord (θ + Real.pi / 2) (w - z) := Iff.rfl

/-- Every `planarUpperSector` is open in $\mathbb{C}$. -/
theorem isOpen_planarUpperSector (θ s R : ℝ) (z : ℂ) : IsOpen (planarUpperSector θ s R z) :=
  (isOpen_planarTruncatedCone θ s R z).inter (isOpen_lt continuous_const
    ((continuous_lineProjCoord (θ + Real.pi / 2)).comp (continuous_id.sub continuous_const)))

private lemma abs_sin_lt_iff_mem_Ioo_arcsin {t s : ℝ} (hs : 0 < s) (hs1 : s < 1)
    (ht : t ∈ Set.Ioc (-(Real.pi / 2)) (Real.pi / 2)) :
    |Real.sin t| < s ↔ t ∈ Set.Ioo (-Real.arcsin s) (Real.arcsin s) := by
  have hs_Icc : s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, hs1.le⟩
  have hns_Icc : -s ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have ht_Icc : t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := ⟨ht.1.le, ht.2⟩
  rw [abs_lt, mem_Ioo]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨?_, (Real.lt_arcsin_iff_sin_lt ht_Icc hs_Icc).mpr h2⟩,
    fun ⟨hlo, hhi⟩ ↦ ⟨?_, (Real.lt_arcsin_iff_sin_lt ht_Icc hs_Icc).mp hhi⟩⟩
  · rw [← Real.arcsin_neg]; exact (Real.arcsin_lt_iff_lt_sin hns_Icc ht_Icc).mpr h1
  · refine (Real.arcsin_lt_iff_lt_sin hns_Icc ht_Icc).mp ?_; rwa [Real.arcsin_neg]

private lemma volume_abs_sin_sub_lt_Icc_eq {s : ℝ} (hs : 0 < s) (hs1 : s < 1) (c : ℝ) :
    volume ({θ : ℝ | |Real.sin (θ - c)| < s} ∩ Set.Icc 0 Real.pi) =
      ENNReal.ofReal (2 * Real.arcsin s) := by
  let S : Set ℝ := {t : ℝ | |Real.sin t| < s}
  have hS_open : IsOpen S := isOpen_lt Real.continuous_sin.abs continuous_const
  let f : ℝ → ℝ≥0∞ := S.indicator (1 : ℝ → ℝ≥0∞)
  have hf_per : Function.Periodic f Real.pi := fun t ↦ by
    by_cases h : t ∈ S
    · have h' : t + Real.pi ∈ S := by simpa [S, Real.sin_add_pi, abs_neg] using h
      simp only [f, indicator_of_mem h, indicator_of_mem h', Pi.one_apply]
    · have h' : t + Real.pi ∉ S := by simpa [S, Real.sin_add_pi, abs_neg] using h
      simp only [f, indicator_of_notMem h, indicator_of_notMem h']
  have hopen_shift : IsOpen {θ : ℝ | |Real.sin (θ - c)| < s} :=
    hS_open.preimage (continuous_id.sub continuous_const)
  have hind_shift : ∀ θ : ℝ,
      ({θ' : ℝ | |Real.sin (θ' - c)| < s}).indicator (1 : ℝ → ℝ≥0∞) θ = f (θ + -c) := fun θ ↦ by
    by_cases h : θ ∈ {θ' : ℝ | |Real.sin (θ' - c)| < s}
    · have h2 : θ + -c ∈ S := by simpa [S, sub_eq_add_neg] using h
      simp only [f, indicator_of_mem h, indicator_of_mem h2, Pi.one_apply]
    · have h2 : θ + -c ∉ S := by simpa [S, sub_eq_add_neg] using h
      simp only [f, indicator_of_notMem h, indicator_of_notMem h2]
  have hIoo : S ∩ Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) =
      Set.Ioo (-Real.arcsin s) (Real.arcsin s) := by
    ext t; simp only [S, mem_inter_iff, mem_ofPred_eq]
    refine ⟨fun ⟨htS, ht⟩ ↦ (abs_sin_lt_iff_mem_Ioo_arcsin hs hs1 ht).mp htS, fun hmem ↦ ?_⟩
    have harcsin_lt : Real.arcsin s < Real.pi / 2 :=
      Real.arcsin_one ▸ Real.arcsin_lt_arcsin (by linarith) hs1 le_rfl
    have ht : t ∈ Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    exact ⟨(abs_sin_lt_iff_mem_Ioo_arcsin hs hs1 ht).mpr hmem, ht⟩
  calc volume ({θ : ℝ | |Real.sin (θ - c)| < s} ∩ Set.Icc 0 Real.pi)
    _ = volume.restrict (Set.Ioc 0 Real.pi) {θ : ℝ | |Real.sin (θ - c)| < s} := by
        rw [← Measure.restrict_apply hopen_shift.measurableSet,
          Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    _ = ∫⁻ θ in Set.Ioc 0 Real.pi, f (θ + -c) :=
        (lintegral_indicator_one hopen_shift.measurableSet).symm.trans (lintegral_congr hind_shift)
    _ = ∫⁻ u in Set.Ioc (-c) (-c + Real.pi), f u := by
        rw [(measurePreserving_add_right volume (-c)).setLIntegral_comp_emb
          (measurableEmbedding_addRight (-c)) f (Set.Ioc 0 Real.pi),
          Set.image_add_const_Ioc, zero_add, add_comm Real.pi (-c)]
    _ = ∫⁻ u in Set.Ioc (-(Real.pi / 2)) (Real.pi / 2), S.indicator (1 : ℝ → ℝ≥0∞) u := by
        rw [show Set.Ioc (-(Real.pi / 2)) (Real.pi / 2) =
            Set.Ioc (-(Real.pi / 2)) (-(Real.pi / 2) + Real.pi) by ring_nf]
        exact (isAddFundamentalDomain_Ioc Real.pi_pos (-c)).setLIntegral_eq
          (isAddFundamentalDomain_Ioc Real.pi_pos (-(Real.pi / 2))) f hf_per.map_vadd_zmultiples
    _ = ENNReal.ofReal (2 * Real.arcsin s) := by
        rw [lintegral_indicator_one hS_open.measurableSet,
          Measure.restrict_apply hS_open.measurableSet, hIoo, Real.volume_Ioo]; ring_nf

/-- **Angular Lebesgue measure bound for planar double cones**: for all $z, w \in \mathbb{C}$ and
$s \in \mathbb{R}$, $\lambda_1(\{\theta \in [0, \pi] \mid w \in C(\theta, s, z)\}) \le
\max(\pi s, 0)$. -/
theorem volume_setOf_mem_planarDoubleCone_Icc_le (z w : ℂ) (s : ℝ) :
    volume {θ : ℝ | θ ∈ Set.Icc 0 Real.pi ∧ w ∈ planarDoubleCone θ s z} ≤
      ENNReal.ofReal (Real.pi * s) := by
  rcases le_or_gt s 0 with hs | hs
  · have hemp : {θ : ℝ | θ ∈ Set.Icc 0 Real.pi ∧ w ∈ planarDoubleCone θ s z} = ∅ := by
      ext θ; simp only [mem_ofPred_eq, mem_planarDoubleCone_iff, mem_empty_iff_false, iff_false,
        not_and]
      exact fun _ hlt ↦ (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hs (norm_nonneg _)))
        ((abs_nonneg _).trans_lt hlt)
    rw [hemp, measure_empty]; exact bot_le
  rcases eq_or_ne w z with rfl | hwz
  · have hemp : {θ : ℝ | θ ∈ Set.Icc 0 Real.pi ∧ w ∈ planarDoubleCone θ s w} = ∅ := by
      ext θ; simp [planarDoubleCone_def]
    rw [hemp, measure_empty]; exact bot_le
  rcases le_or_gt 1 s with hs1 | hs1
  · refine (measure_mono (show {θ : ℝ | θ ∈ Set.Icc 0 Real.pi ∧ w ∈ planarDoubleCone θ s z} ⊆
        Set.Icc 0 Real.pi from fun _ hθ ↦ hθ.1)).trans ?_
    rw [Real.volume_Icc, sub_zero]
    exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right Real.pi_pos.le hs1)
  · have hnorm_pos : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hwz)
    set φ : ℝ := Complex.arg (w - z)
    have hcond : ∀ θ : ℝ, w ∈ planarDoubleCone θ s z ↔
        |Real.sin (θ - (φ + Real.pi / 2))| < s := fun θ ↦ by
      have hpolar : w - z = Complex.exp (φ * Complex.I) * (‖w - z‖ : ℂ) := by
        rw [mul_comm]; exact (Complex.norm_mul_exp_arg_mul_I (w - z)).symm
      have hlhs : |lineProjCoord θ (w - z)| = ‖w - z‖ * |Real.cos (θ - φ)| := by
        nth_rw 1 [hpolar]; rw [lineProjCoord_exp_mul, lineProjCoord_ofReal, abs_mul,
          abs_of_pos hnorm_pos]
      rw [mem_planarDoubleCone_iff, hlhs, mul_comm s ‖w - z‖, mul_lt_mul_iff_right₀ hnorm_pos]
      have hsc : Real.sin (θ - (φ + Real.pi / 2)) = -Real.cos (θ - φ) := by
        rw [show θ - (φ + Real.pi / 2) = (θ - φ) + (-Real.pi / 2) by ring, Real.sin_add, neg_div,
          Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
      rw [hsc, abs_neg]
    have hset : {θ : ℝ | θ ∈ Set.Icc 0 Real.pi ∧ w ∈ planarDoubleCone θ s z} =
        {θ : ℝ | |Real.sin (θ - (φ + Real.pi / 2))| < s} ∩ Set.Icc 0 Real.pi := by
      ext θ; simp only [mem_ofPred_eq, mem_inter_iff, hcond, and_comm]
    rw [hset, volume_abs_sin_sub_lt_Icc_eq hs hs1 (φ + Real.pi / 2)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hjordan := Real.mul_le_sin (Real.arcsin_zero ▸ Real.arcsin_le_arcsin hs.le)
      (Real.arcsin_le_pi_div_two s)
    rw [Real.sin_arcsin (by linarith) hs1.le] at hjordan
    have hmul := mul_le_mul_of_nonneg_left hjordan Real.pi_pos.le
    have hcancel : Real.pi * (2 / Real.pi * Real.arcsin s) = 2 * Real.arcsin s := by
      field_simp [Real.pi_pos.ne']
    linarith

/-- Positive witness for `planarDoubleCone`: $i \in C(0, 1/2, 0)$. -/
theorem I_mem_planarDoubleCone_zero_half : Complex.I ∈ planarDoubleCone 0 (1 / 2) 0 := by
  simp only [mem_planarDoubleCone_iff, sub_zero, lineProjCoord_zero, Complex.I_re, abs_zero,
    Complex.norm_I]; norm_num

/-- Negative witness for `planarDoubleCone`: $1 \notin C(0, 1/2, 0)$. -/
theorem one_notMem_planarDoubleCone_zero_half : (1 : ℂ) ∉ planarDoubleCone 0 (1 / 2) 0 := by
  simp only [mem_planarDoubleCone_iff, sub_zero, lineProjCoord_zero, Complex.one_re, norm_one]
  norm_num

/-- Nontrivial separation witness on $\mathbb{C}$ for `planarDoubleCone`. -/
theorem exists_mem_and_notMem_planarDoubleCone :
    (∃ w : ℂ, w ∈ planarDoubleCone 0 (1 / 2) 0) ∧ (∃ w : ℂ, w ∉ planarDoubleCone 0 (1 / 2) 0) :=
  ⟨⟨Complex.I, I_mem_planarDoubleCone_zero_half⟩, ⟨1, one_notMem_planarDoubleCone_zero_half⟩⟩

/-- Positive witness for `planarUpperSector`: $\frac{1}{2} i \in C^+(0, 1/2, 1, 0)$. -/
theorem half_I_mem_planarUpperSector_zero_half_one :
    ((1 / 2 : ℂ) * Complex.I) ∈ planarUpperSector 0 (1 / 2) 1 0 := by
  simp only [mem_planarUpperSector_iff, mem_planarTruncatedCone_iff, mem_planarDoubleCone_iff,
    sub_zero, zero_add, lineProjCoord_zero, lineProjCoord_pi_div_two, dist_zero_right]; norm_num

/-- Negative witness for `planarUpperSector`: $-\frac{1}{2} i \notin C^+(0, 1/2, 1, 0)$. -/
theorem neg_half_I_notMem_planarUpperSector_zero_half_one :
    (-(1 / 2 : ℂ) * Complex.I) ∉ planarUpperSector 0 (1 / 2) 1 0 := by
  simp only [mem_planarUpperSector_iff, sub_zero, zero_add, lineProjCoord_pi_div_two]; norm_num

/-- Nontrivial separation witness on $\mathbb{C}$ for `planarUpperSector`. -/
theorem exists_mem_and_notMem_planarUpperSector :
    (∃ w : ℂ, w ∈ planarUpperSector 0 (1 / 2) 1 0) ∧
      (∃ w : ℂ, w ∉ planarUpperSector 0 (1 / 2) 1 0) :=
  ⟨⟨(1 / 2 : ℂ) * Complex.I, half_I_mem_planarUpperSector_zero_half_one⟩,
    ⟨-(1 / 2 : ℂ) * Complex.I, neg_half_I_notMem_planarUpperSector_zero_half_one⟩⟩

end PlanarConesAndSectors

section OrthogonalNeedleSlices

open MeasureTheory
open scoped ENNReal

/-- The orthogonal needle line $\{z \in \mathbb{C} \mid \mathrm{lineProjCoord}_\theta(z) = t\}$. -/
def orthNeedleLine (θ t : ℝ) : Set ℂ := {z : ℂ | lineProjCoord θ z = t}

lemma orthNeedleLine_def (θ t : ℝ) : orthNeedleLine θ t = {z : ℂ | lineProjCoord θ z = t} := rfl

@[simp, grind =] theorem mem_orthNeedleLine_iff {θ t : ℝ} {z : ℂ} :
    z ∈ orthNeedleLine θ t ↔ lineProjCoord θ z = t := Iff.rfl

/-- At angle $\theta = 0$, `orthNeedleLine` is $\{z \in \mathbb{C} \mid \mathrm{Re}\,z = t\}$. -/
theorem orthNeedleLine_zero (t : ℝ) : orthNeedleLine 0 t = {z : ℂ | z.re = t} := by
  rw [orthNeedleLine_def]; ext z; simp

/-- `orthNeedleLine (θ + π) t` coincides with `orthNeedleLine θ (-t)`. -/
theorem orthNeedleLine_add_pi (θ t : ℝ) :
    orthNeedleLine (θ + Real.pi) t = orthNeedleLine θ (-t) := by
  ext z; simp only [mem_orthNeedleLine_iff, lineProjCoord_add_pi, neg_eq_iff_eq_neg]

/-- Every `orthNeedleLine` is closed in $\mathbb{C}$. -/
theorem isClosed_orthNeedleLine (θ t : ℝ) : IsClosed (orthNeedleLine θ t) :=
  isClosed_eq (continuous_lineProjCoord θ) continuous_const

/-- Parametric description of `orthNeedleLine` as $\{t e^{i\theta} + s i e^{i\theta} \mid
s \in \mathbb{R}\}$. -/
theorem orthNeedleLine_eq_range (θ t : ℝ) :
    orthNeedleLine θ t = Set.range (fun s : ℝ ↦
      (t : ℂ) * Complex.exp (θ * Complex.I) +
        (s : ℂ) * (Complex.I * Complex.exp (θ * Complex.I))) := by
  ext z; simp only [mem_orthNeedleLine_iff, Set.mem_range]
  refine ⟨fun hz ↦ ⟨lineProjCoord (θ + Real.pi / 2) z, ?_⟩, fun ⟨s, hs⟩ ↦ ?_⟩
  · simpa only [unitDir_def, hz] using eq_lineProjCoord_unitDir_add_orth θ z
  · rw [← hs, lineProjCoord_add, lineProjCoord_ofReal_mul_exp, lineProjCoord_ofReal_mul,
      ← unitDir_def, lineProjCoord_I_mul_unitDir, mul_zero, add_zero]

/-- Positive witness for `orthNeedleLine`: $0 \in L_0^\perp(0)$. -/
theorem zero_mem_orthNeedleLine_zero_zero : (0 : ℂ) ∈ orthNeedleLine 0 0 := by simp

/-- Negative witness for `orthNeedleLine`: $1 \notin L_0^\perp(0)$. -/
theorem one_notMem_orthNeedleLine_zero_zero : (1 : ℂ) ∉ orthNeedleLine 0 0 := by simp

/-- Nontrivial separation witness on $\mathbb{C}$ for `orthNeedleLine`. -/
theorem exists_mem_and_notMem_orthNeedleLine :
    (∃ z : ℂ, z ∈ orthNeedleLine 0 0) ∧ (∃ z : ℂ, z ∉ orthNeedleLine 0 0) :=
  ⟨⟨0, zero_mem_orthNeedleLine_zero_zero⟩, ⟨1, one_notMem_orthNeedleLine_zero_zero⟩⟩

/-- **Slice-hit identity**: $\{t \in \mathbb{R} \mid L_\theta^\perp(t) \cap E \neq \emptyset\} =
\mathrm{lineProjCoord}_\theta(E)$. -/
theorem setOf_orthNeedleLine_inter_nonempty (θ : ℝ) (E : Set ℂ) :
    {t : ℝ | (orthNeedleLine θ t ∩ E).Nonempty} = lineProjCoord θ '' E := by
  ext t; simp only [Set.mem_ofPred_eq, Set.Nonempty, Set.mem_inter_iff, mem_orthNeedleLine_iff,
    Set.mem_image, and_comm]

/-- Lebesgue measure of needle offsets hitting $E$ at angle $\theta$ equals
$\mathrm{volume}(\mathrm{lineProjCoord}_\theta(E))$. -/
theorem volume_setOf_orthNeedleLine_inter_nonempty (θ : ℝ) (E : Set ℂ) :
    volume {t : ℝ | (orthNeedleLine θ t ∩ E).Nonempty} = volume (lineProjCoord θ '' E) := by
  rw [setOf_orthNeedleLine_inter_nonempty]

/-- Integrating the slice-hit indicator when $\mathrm{lineProjCoord}_\theta(E)$ is measurable. -/
theorem lintegral_indicator_orthNeedleLine_inter_nonempty {θ : ℝ} {E : Set ℂ}
    (hE : MeasurableSet (lineProjCoord θ '' E)) :
    (∫⁻ t : ℝ, Set.indicator {t : ℝ | (orthNeedleLine θ t ∩ E).Nonempty}
      (fun _ ↦ (1 : ℝ≥0∞)) t) = volume (lineProjCoord θ '' E) := by
  rw [setOf_orthNeedleLine_inter_nonempty]; exact lintegral_indicator_one hE

/-- Integrating the slice-hit indicator for compact $K \subseteq \mathbb{C}$. -/
theorem lintegral_indicator_orthNeedleLine_inter_nonempty_of_isCompact {θ : ℝ} {K : Set ℂ}
    (hK : IsCompact K) :
    (∫⁻ t : ℝ, Set.indicator {t : ℝ | (orthNeedleLine θ t ∩ K).Nonempty}
      (fun _ ↦ (1 : ℝ≥0∞)) t) = volume (lineProjCoord θ '' K) :=
  lintegral_indicator_orthNeedleLine_inter_nonempty
    (hK.image (continuous_lineProjCoord θ)).measurableSet

/-- Integrating the slice-hit indicator for $\sigma$-compact $E \subseteq \mathbb{C}$. -/
theorem lintegral_indicator_orthNeedleLine_inter_nonempty_of_isSigmaCompact {θ : ℝ} {E : Set ℂ}
    (hE : IsSigmaCompact E) :
    (∫⁻ t : ℝ, Set.indicator {t : ℝ | (orthNeedleLine θ t ∩ E).Nonempty}
      (fun _ ↦ (1 : ℝ≥0∞)) t) = volume (lineProjCoord θ '' E) := by
  obtain ⟨K, hK, hKE⟩ := hE.image (continuous_lineProjCoord θ)
  exact lintegral_indicator_orthNeedleLine_inter_nonempty
    (hKE ▸ MeasurableSet.iUnion fun n ↦ (hK n).measurableSet)

/-- Directional projection of a closed disk $\overline{B}(c, r) \subseteq \mathbb{C}$. -/
theorem image_lineProjCoord_closedBall (θ : ℝ) (c : ℂ) (r : ℝ) :
    lineProjCoord θ '' Metric.closedBall c r =
      Set.Icc (lineProjCoord θ c - r) (lineProjCoord θ c + r) := by
  ext t; simp only [Set.mem_image, Metric.mem_closedBall, dist_eq_norm, Set.mem_Icc]
  refine ⟨fun ⟨z, hz, hzt⟩ ↦ ?_, fun ht ↦ ?_⟩
  · subst hzt; have hsub := abs_le.mp ((abs_lineProjCoord_sub_le θ z c).trans hz)
    exact ⟨by linarith [hsub.1], by linarith [hsub.2]⟩
  · refine ⟨c + ((t - lineProjCoord θ c : ℝ) : ℂ) * Complex.exp (θ * Complex.I), ?_, ?_⟩
    · rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_le]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [lineProjCoord_add, lineProjCoord_ofReal_mul_exp, add_sub_cancel]

/-- Extended Lebesgue length of $\mathrm{lineProjCoord}_\theta(\overline{B}(c, r))$. -/
theorem volume_image_lineProjCoord_closedBall (θ : ℝ) (c : ℂ) (r : ℝ) :
    volume (lineProjCoord θ '' Metric.closedBall c r) = ENNReal.ofReal (2 * r) := by
  rw [image_lineProjCoord_closedBall θ c r, Real.volume_Icc]; ring_nf

/-- For $r \ge 0$, the real projection length of $\overline{B}(c, r)$ at $\theta$ equals $2 r$. -/
theorem toReal_volume_image_lineProjCoord_closedBall (θ : ℝ) (c : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    (volume (lineProjCoord θ '' Metric.closedBall c r)).toReal = 2 * r := by
  rw [volume_image_lineProjCoord_closedBall θ c r,
    ENNReal.toReal_ofReal (mul_nonneg zero_le_two hr)]

/-- Directional projection of an open disk $B(c, r) \subseteq \mathbb{C}$. -/
theorem image_lineProjCoord_ball (θ : ℝ) (c : ℂ) (r : ℝ) :
    lineProjCoord θ '' Metric.ball c r =
      Set.Ioo (lineProjCoord θ c - r) (lineProjCoord θ c + r) := by
  ext t; simp only [Set.mem_image, Metric.mem_ball, dist_eq_norm, Set.mem_Ioo]
  refine ⟨fun ⟨z, hz, hzt⟩ ↦ ?_, fun ht ↦ ?_⟩
  · subst hzt; have hsub := abs_lt.mp ((abs_lineProjCoord_sub_le θ z c).trans_lt hz)
    exact ⟨by linarith [hsub.1], by linarith [hsub.2]⟩
  · refine ⟨c + ((t - lineProjCoord θ c : ℝ) : ℂ) * Complex.exp (θ * Complex.I), ?_, ?_⟩
    · rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_lt]; exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [lineProjCoord_add, lineProjCoord_ofReal_mul_exp, add_sub_cancel]

/-- Extended Lebesgue length of $\mathrm{lineProjCoord}_\theta(B(c, r))$. -/
theorem volume_image_lineProjCoord_ball (θ : ℝ) (c : ℂ) (r : ℝ) :
    volume (lineProjCoord θ '' Metric.ball c r) = ENNReal.ofReal (2 * r) := by
  rw [image_lineProjCoord_ball θ c r, Real.volume_Ioo]; ring_nf

end OrthogonalNeedleSlices

section CompactIntersectionsAndThickening

open MeasureTheory Metric Set

/-- Directional projection commutes with decreasing countable intersections of compact sets. -/
theorem image_lineProjCoord_iInter_of_antitone_isCompact {K : ℕ → Set ℂ} (hanti : Antitone K)
    (hK : ∀ n, IsCompact (K n)) (θ : ℝ) :
    lineProjCoord θ '' (⋂ n, K n) = ⋂ n, lineProjCoord θ '' K n := by
  refine Subset.antisymm (image_iInter_subset _ _) fun y hy ↦ ?_; rw [mem_iInter] at hy
  let F : ℕ → Set ℂ := fun n ↦ K n ∩ orthNeedleLine θ y
  have hF_anti : ∀ n, F (n + 1) ⊆ F n := fun n ↦ inter_subset_inter_left _ (hanti (Nat.le_succ n))
  have hF_ne : ∀ n, (F n).Nonempty := fun n ↦ let ⟨z, hz, hzy⟩ := hy n; ⟨z, hz, hzy⟩
  have hF_closed : ∀ n, IsClosed (F n) :=
    fun n ↦ (hK n).isClosed.inter (isClosed_orthNeedleLine θ y)
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    F hF_anti hF_ne ((hK 0).inter_right (isClosed_orthNeedleLine θ y)) hF_closed
  rw [mem_iInter] at hz; exact ⟨z, mem_iInter.mpr fun n ↦ (hz n).1, (hz 0).2⟩

/-- For compact $K \subseteq \mathbb{C}$, $\{(\theta, t) \in \mathbb{R}^2 \mid
t \in \mathrm{lineProjCoord}_\theta(K)\}$ is closed. -/
theorem isClosed_mem_image_lineProjCoord_prod {K : Set ℂ} (hK : IsCompact K) :
    IsClosed {p : ℝ × ℝ | p.2 ∈ lineProjCoord p.1 '' K} := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let C : Set ((ℝ × ℝ) × K) := {q | lineProjCoord q.1.1 q.2.val = q.1.2}
  have hC : IsClosed C := isClosed_eq
    (continuous_lineProjCoord_uncurry.comp
      ((continuous_fst.comp continuous_fst).prodMk (continuous_subtypeVal.comp continuous_snd)))
    (continuous_snd.comp continuous_fst)
  have heq : {p : ℝ × ℝ | p.2 ∈ lineProjCoord p.1 '' K} = Prod.fst '' C := by
    ext ⟨θ, t⟩; simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, Subtype.exists, C]
    exact ⟨fun ⟨z, hz, htz⟩ ↦ ⟨θ, t, z, hz, htz, rfl⟩,
      fun ⟨_, _, z, hz, htz, hp⟩ ↦ by cases hp; exact ⟨z, hz, htz⟩⟩
  rw [heq]; exact isClosedMap_fst_of_compactSpace C hC

/-- For compact $K \subseteq \mathbb{C}$, the joint needle-incidence locus is closed. -/
theorem isClosed_orthNeedleLine_inter_nonempty_prod {K : Set ℂ} (hK : IsCompact K) :
    IsClosed {p : ℝ × ℝ | (orthNeedleLine p.1 p.2 ∩ K).Nonempty} := by
  rw [show {p : ℝ × ℝ | (orthNeedleLine p.1 p.2 ∩ K).Nonempty} =
      {p : ℝ × ℝ | p.2 ∈ lineProjCoord p.1 '' K} by
    ext ⟨θ, t⟩; simp only [Set.mem_ofPred_eq, ← setOf_orthNeedleLine_inter_nonempty]]
  exact isClosed_mem_image_lineProjCoord_prod hK

/-- For compact $K \subseteq \mathbb{C}$, the joint needle-incidence locus is Borel measurable. -/
theorem measurableSet_orthNeedleLine_inter_nonempty_prod {K : Set ℂ} (hK : IsCompact K) :
    MeasurableSet {p : ℝ × ℝ | (orthNeedleLine p.1 p.2 ∩ K).Nonempty} :=
  (isClosed_orthNeedleLine_inter_nonempty_prod hK).measurableSet

/-- For $\sigma$-compact $E \subseteq \mathbb{C}$, the joint needle-incidence locus is Borel
measurable in $\mathbb{R} \times \mathbb{R}$. -/
theorem measurableSet_orthNeedleLine_inter_nonempty_prod_of_isSigmaCompact {E : Set ℂ}
    (hE : IsSigmaCompact E) :
    MeasurableSet {p : ℝ × ℝ | (orthNeedleLine p.1 p.2 ∩ E).Nonempty} := by
  obtain ⟨K, hK, rfl⟩ := hE
  rw [show {p : ℝ × ℝ | (orthNeedleLine p.1 p.2 ∩ ⋃ n, K n).Nonempty} =
      ⋃ n, {p : ℝ × ℝ | (orthNeedleLine p.1 p.2 ∩ K n).Nonempty} by
    ext ⟨θ, t⟩; simp [Set.inter_iUnion]]
  exact MeasurableSet.iUnion fun n ↦ measurableSet_orthNeedleLine_inter_nonempty_prod (hK n)

/-- For bounded $E$ in a proper pseudometric space, `Metric.cthickening ε E` is compact. -/
theorem isCompact_cthickening_of_isBounded {X : Type*} [PseudoMetricSpace X] [ProperSpace X]
    {E : Set X} (hE : Bornology.IsBounded E) (ε : ℝ) :
    IsCompact (Metric.cthickening ε E) :=
  Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening hE.cthickening

/-- Every closed $\varepsilon$-neighborhood `Metric.cthickening` in a $\sigma$-compact pseudometric
space is $\sigma$-compact. -/
theorem isSigmaCompact_cthickening {X : Type*} [PseudoMetricSpace X] [SigmaCompactSpace X]
    (E : Set X) (ε : ℝ) : IsSigmaCompact (Metric.cthickening ε E) :=
  isSigmaCompact_univ.of_isClosed_subset Metric.isClosed_cthickening (Set.subset_univ _)

/-- Every open $\varepsilon$-neighborhood `Metric.thickening` in a $\sigma$-compact pseudometric
space is $\sigma$-compact. -/
theorem isSigmaCompact_thickening {X : Type*} [PseudoMetricSpace X] [SigmaCompactSpace X]
    (E : Set X) (ε : ℝ) : IsSigmaCompact (Metric.thickening ε E) := by
  rcases le_or_gt ε 0 with hε | hε
  · rw [Metric.thickening_of_nonpos hε]; exact isSigmaCompact_empty
  · have heq : Metric.thickening ε E =
        ⋃ n : ℕ, Metric.cthickening (ε * ((n : ℝ) / ((n : ℝ) + 1))) E := by
      ext x
      simp only [Set.mem_iUnion, Metric.mem_thickening_iff_infEDist_lt, Metric.mem_cthickening_iff]
      refine ⟨fun hx ↦ ?_, fun ⟨n, hx_ct⟩ ↦ ?_⟩
      · have hfin : Metric.infEDist x E ≠ ⊤ := (hx.trans_le le_top).ne
        set d : ℝ := (Metric.infEDist x E).toReal
        have hd_lt : d < ε := (ENNReal.lt_ofReal_iff_toReal_lt hfin).mp hx
        obtain ⟨n, hn⟩ := exists_nat_gt (d / (ε - d))
        have hmul : d < (n : ℝ) * (ε - d) := (div_lt_iff₀ (sub_pos.mpr hd_lt)).mp hn
        have hd_le : d ≤ ε * ((n : ℝ) / ((n : ℝ) + 1)) := by
          rw [mul_div_assoc', le_div_iff₀ (by positivity)]; linarith
        exact ⟨n, ENNReal.ofReal_toReal hfin ▸ ENNReal.ofReal_le_ofReal hd_le⟩
      · have hfrac : (n : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
        exact hx_ct.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (by nlinarith))
    rw [heq]; exact isSigmaCompact_iUnion _ fun n ↦ isSigmaCompact_cthickening E _

/-- Closed $\varepsilon$-thickening ($\varepsilon \ge 0$) commutes with decreasing compact
intersections in a Hausdorff pseudometric space. -/
theorem iInter_cthickening_of_antitone_isCompact {X : Type*} [PseudoMetricSpace X] [T2Space X]
    {K : ℕ → Set X} (hanti : Antitone K) (hK : ∀ n, IsCompact (K n)) {ε : ℝ} (hε : 0 ≤ ε) :
    (⋂ n : ℕ, Metric.cthickening ε (K n)) = Metric.cthickening ε (⋂ n : ℕ, K n) := by
  refine Set.Subset.antisymm ?_
    (Set.subset_iInter fun n ↦ Metric.cthickening_subset_of_subset ε (Set.iInter_subset K n))
  intro z hz
  let F : ℕ → Set X := fun n ↦ K n ∩ Metric.closedBall z ε
  have hF_anti : ∀ n, F (n + 1) ⊆ F n :=
    fun n ↦ Set.inter_subset_inter_left _ (hanti (Nat.le_succ n))
  have hF_ne : ∀ n, (F n).Nonempty := fun n ↦ by
    have hzn := Set.mem_iInter.mp hz n; rw [(hK n).cthickening_eq_biUnion_closedBall hε] at hzn
    rcases Set.mem_iUnion₂.mp hzn with ⟨w, hw, hzw⟩
    rw [Metric.mem_closedBall, dist_comm] at hzw; exact ⟨w, hw, Metric.mem_closedBall.mpr hzw⟩
  have hF_closed : ∀ n, IsClosed (F n) := fun n ↦ (hK n).isClosed.inter Metric.isClosed_closedBall
  obtain ⟨w, hw⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F hF_anti
    hF_ne ((hK 0).of_isClosed_subset (hF_closed 0) Set.inter_subset_left) hF_closed
  have hw0 := (Set.mem_iInter.mp hw 0).2; rw [Metric.mem_closedBall, dist_comm] at hw0
  exact Metric.mem_cthickening_of_dist_le z w ε (⋂ n : ℕ, K n)
    (Set.mem_iInter.mpr fun n ↦ (Set.mem_iInter.mp hw n).1) hw0

/-- **Exact commutation of directional projection with open metric thickening**. -/
theorem image_lineProjCoord_thickening (θ : ℝ) (E : Set ℂ) (ε : ℝ) :
    lineProjCoord θ '' Metric.thickening ε E = Metric.thickening ε (lineProjCoord θ '' E) := by
  rw [Metric.thickening_eq_biUnion_ball, Metric.thickening_eq_biUnion_ball,
    Set.image_iUnion₂, Set.biUnion_image]
  exact Set.iUnion₂_congr fun z _ ↦ by rw [image_lineProjCoord_ball, Real.ball_eq_Ioo]

/-- Directional projection of `Metric.cthickening ε E` lies inside the closed thickening of the
projection. -/
theorem image_lineProjCoord_cthickening_subset (θ : ℝ) (E : Set ℂ) (ε : ℝ) :
    lineProjCoord θ '' Metric.cthickening ε E ⊆
      Metric.cthickening ε (lineProjCoord θ '' E) := by
  rintro _ ⟨z, hz, rfl⟩; rw [Metric.mem_cthickening_iff] at hz ⊢
  refine (le_infEDist.mpr fun w hw ↦ ?_).trans hz
  have hmem : lineProjCoord θ w ∈ lineProjCoord θ '' E := ⟨w, hw, rfl⟩
  refine (infEDist_le_edist_of_mem hmem).trans ?_
  simpa only [NNReal.coe_one, ENNReal.coe_one, one_mul] using
    (lipschitzWith_lineProjCoord θ).edist_le_mul z w

/-- Open $\varepsilon$-thickening of $\mathrm{lineProjCoord}_\theta(E)$ lies inside the directional
projection of `Metric.cthickening ε E`. -/
theorem thickening_image_lineProjCoord_subset_image_cthickening (θ : ℝ) (E : Set ℂ) (ε : ℝ) :
    Metric.thickening ε (lineProjCoord θ '' E) ⊆ lineProjCoord θ '' Metric.cthickening ε E :=
  image_lineProjCoord_thickening θ E ε ▸ Set.image_mono (Metric.thickening_subset_cthickening ε E)

/-- **Exact commutation of directional projection with closed metric thickening on bounded
sets**. -/
theorem image_lineProjCoord_cthickening_of_isBounded {E : Set ℂ} (hE : Bornology.IsBounded E)
    (θ ε : ℝ) :
    lineProjCoord θ '' Metric.cthickening ε E =
      Metric.cthickening ε (lineProjCoord θ '' E) := by
  refine Set.Subset.antisymm (image_lineProjCoord_cthickening_subset θ E ε) ?_
  have hK : IsCompact (closure E) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure hE.closure
  have hK_img : IsCompact (lineProjCoord θ '' closure E) := hK.image (continuous_lineProjCoord θ)
  have hcl_img : closure (lineProjCoord θ '' E) = lineProjCoord θ '' closure E :=
    Set.Subset.antisymm (closure_minimal (Set.image_mono subset_closure) hK_img.isClosed)
      (image_closure_subset_closure_image (continuous_lineProjCoord θ))
  rw [← Metric.cthickening_closure (δ := ε) (s := E),
    ← Metric.cthickening_closure (δ := ε) (s := lineProjCoord θ '' E), hcl_img]
  rcases le_or_gt ε 0 with hε | hε
  · rw [Metric.cthickening_of_nonpos hε, Metric.cthickening_of_nonpos hε,
      hK.isClosed.closure_eq, hK_img.isClosed.closure_eq]
  · rw [hK_img.cthickening_eq_biUnion_closedBall hε.le,
      hK.cthickening_eq_biUnion_closedBall hε.le, Set.image_iUnion₂, Set.biUnion_image]
    exact le_of_eq (Set.iUnion₂_congr fun z _ ↦ by
      rw [Real.closedBall_eq_Icc, image_lineProjCoord_closedBall])

/-- Directional projection commutes with closed $\varepsilon$-thickening on compact sets. -/
theorem image_lineProjCoord_cthickening_of_isCompact {K : Set ℂ} (hK : IsCompact K) (θ ε : ℝ) :
    lineProjCoord θ '' Metric.cthickening ε K =
      Metric.cthickening ε (lineProjCoord θ '' K) :=
  image_lineProjCoord_cthickening_of_isBounded hK.isBounded θ ε

/-- Closed $\varepsilon$-thickening of a finite union of closed balls of radius $r \ge 0$ in a real
normed space equals the union of closed balls of radius $r + \varepsilon$. -/
theorem cthickening_iUnion_closedBall {ι E : Type*} [Finite ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ι → E) {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε) :
    Metric.cthickening ε (⋃ i : ι, Metric.closedBall (c i) r) =
      ⋃ i : ι, Metric.closedBall (c i) (r + ε) := by
  have := Fintype.ofFinite ι
  have hfin : ∀ s : Finset ι,
      Metric.cthickening ε (⋃ i ∈ s, Metric.closedBall (c i) r) =
        ⋃ i ∈ s, Metric.closedBall (c i) (r + ε) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp [Metric.cthickening_empty]
    | insert a s _ ih =>
      simp only [Finset.set_biUnion_insert, Metric.cthickening_union, cthickening_closedBall hε hr,
        add_comm ε r, ih]
  simpa using hfin Finset.univ

end CompactIntersectionsAndThickening
