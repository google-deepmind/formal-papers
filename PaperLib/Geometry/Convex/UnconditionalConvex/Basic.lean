module

public import PaperLib.Geometry.Convex.DifferenceBody
public import PaperLib.Geometry.IsotropicConvex.LogConcaveIsotropic

/-!
# Unconditional ($1$-Symmetric) Convex Bodies, Sign Reflections, and Diagonal Isotropic Rescaling

This module develops the coordinate-reflection and diagonal-scaling geometry of unconditional
($1$-symmetric) subsets and convex bodies in `EuclideanSpace ℝ (Fin n)`:

- **Coordinate sign reflections (`PaperLib.EuclideanSpace.signFlip`)**: orthogonal coordinate
  reflections $x \mapsto ((-1)^{\varepsilon_i} x_i)_{i=1}^n$ bundled as linear isometry
  equivalences, with involution, coordinate-modulus preservation, and Haar volume preservation.
- **Diagonal linear maps and equivalences (`PaperLib.EuclideanSpace.diagLinearMap`,
  `PaperLib.EuclideanSpace.diagLinearEquiv`)**: general diagonal linear transformations
  $x \mapsto (c_i x_i)_{i=1}^n$ for $c \in \mathbb{R}^n$ and invertible diagonal scaling
  equivalences for $c_i \neq 0$, with determinant $\prod_i c_i$, Jacobian identities for Lebesgue
  volume and set integrals, and pushforward invariance of `Convex.uniformBodyMeasure`.
- **Unconditional ($1$-symmetric) bodies (`PaperLib.Convex.IsUnconditional`)**: invariance under
  all coordinate sign reflections, coordinatewise absolute-value equality characterization, origin
  symmetry, vanishing barycenter, solidness (`PaperLib.Convex.IsUnconditional.mem_of_abs_le`) for
  convex unconditional sets, preservation under arbitrary diagonal linear images and preimages, and
  invariance of `Convex.uniformBodyMeasure` under coordinate sign reflections.
- **Coordinate orthogonality and diagonal isotropic position**: pairwise orthogonality of distinct
  coordinates on any unconditional set, diagonal second-moment characterization of
  `Convex.IsIsotropic` for compact unconditional sets
  (`PaperLib.Convex.IsUnconditional.isIsotropic_iff_coord_sq`), explicit positive diagonal
  isotropization scale (`PaperLib.Convex.isotropicDiagScale`,
  `PaperLib.Convex.IsUnconditional.isotropicDiagScale_spec`), closed-form isotropic constant
  identity (`PaperLib.Convex.IsUnconditional.isotropicConstant_eq_prod_coord_sq`), and uniqueness
  (`PaperLib.Convex.IsUnconditional.eq_isotropicDiagScale_of_isIsotropic`,
  `PaperLib.Convex.IsUnconditional.existsUnique_diagLinearEquiv_isIsotropic`).
- **Benchmark witnesses**: the unit-volume hypercube $[-1/2, 1/2]^n$ is an unconditional isotropic
  convex body for every $n$.

## Main declarations

- **Sign reflections & diagonal transformations**: `PaperLib.EuclideanSpace.signFlip`,
  `PaperLib.EuclideanSpace.signFlip_def`, `PaperLib.EuclideanSpace.signFlip_apply`,
  `PaperLib.EuclideanSpace.signFlip_symm`, `PaperLib.EuclideanSpace.signFlip_self_apply`,
  `PaperLib.EuclideanSpace.signFlip_signFlip`, `PaperLib.EuclideanSpace.signFlip_trans`,
  `PaperLib.EuclideanSpace.adjoint_signFlip`, `PaperLib.EuclideanSpace.abs_det_signFlip`,
  `PaperLib.EuclideanSpace.signFlip_false`, `PaperLib.EuclideanSpace.signFlip_true_eq_neg`,
  `PaperLib.EuclideanSpace.abs_signFlip_apply`,
  `PaperLib.EuclideanSpace.measurePreserving_signFlip`,
  `PaperLib.EuclideanSpace.volume_real_image_signFlip`, `PaperLib.EuclideanSpace.diagLinearMap`,
  `PaperLib.EuclideanSpace.diagLinearMap_def`, `PaperLib.EuclideanSpace.diagLinearMap_apply`,
  `PaperLib.EuclideanSpace.diagLinearEquiv`, `PaperLib.EuclideanSpace.diagLinearEquiv_def`,
  `PaperLib.EuclideanSpace.diagLinearEquiv_apply`,
  `PaperLib.EuclideanSpace.diagLinearEquiv_symm_apply`,
  `PaperLib.EuclideanSpace.diagLinearEquiv_toLinearMap`,
  `PaperLib.EuclideanSpace.det_diagLinearEquiv`,
  `PaperLib.EuclideanSpace.volume_real_image_diagLinearEquiv`,
  `PaperLib.EuclideanSpace.setIntegral_image_diagLinearEquiv`,
  `PaperLib.EuclideanSpace.measurePreserving_diagLinearEquiv_uniformBodyMeasure`.
- **Unconditional sets, convex bodies & solidness**: `PaperLib.Convex.IsUnconditional`,
  `PaperLib.Convex.isUnconditional_def`, `PaperLib.Convex.isUnconditional_iff`,
  `PaperLib.Convex.IsUnconditional.image_signFlip_eq`,
  `PaperLib.Convex.IsUnconditional.preimage_signFlip_eq`,
  `PaperLib.Convex.isUnconditional_iff_abs_eq`, `PaperLib.Convex.IsUnconditional.neg_mem`,
  `PaperLib.Convex.IsUnconditional.neg_eq_self`,
  `PaperLib.Convex.IsUnconditional.barycenter_eq_zero`,
  `PaperLib.Convex.IsUnconditional.image_diagLinearMap`,
  `PaperLib.Convex.IsUnconditional.preimage_diagLinearMap`,
  `PaperLib.Convex.IsUnconditional.image_diagLinearEquiv`,
  `PaperLib.Convex.IsConvexBody.image_diagLinearEquiv`,
  `PaperLib.Convex.IsUnconditional.measurePreserving_signFlip_uniformBodyMeasure`,
  `PaperLib.Convex.IsUnconditional.isCenteredSymmetricConvexBody`,
  `PaperLib.Convex.IsUnconditional.mem_of_abs_le`.
- **Coordinate moments, uniform measure & isotropic rescaling**:
  `PaperLib.Convex.isFiniteMeasure_uniformBodyMeasure_of_volume_ne_top`,
  `PaperLib.Convex.isFiniteMeasure_uniformBodyMeasure_of_isBounded`,
  `PaperLib.Convex.IsUnconditional.setIntegral_coord_eq_zero`,
  `PaperLib.Convex.IsUnconditional.setIntegral_coord_mul_eq_zero`,
  `PaperLib.Convex.IsUnconditional.integral_uniformBodyMeasure_coord_eq_zero`,
  `PaperLib.Convex.IsUnconditional.integral_uniformBodyMeasure_coord_mul_eq_zero`,
  `PaperLib.Convex.IsUnconditional.isIsotropic_iff_coord_sq`,
  `PaperLib.Convex.IsUnconditional.setIntegral_coord_sq_pos`,
  `PaperLib.Convex.isotropicDiagScale`, `PaperLib.Convex.isotropicDiagScale_def`,
  `PaperLib.Convex.IsUnconditional.isotropicDiagScale_pos`,
  `PaperLib.Convex.IsUnconditional.isotropicDiagScale_spec`,
  `PaperLib.Convex.IsUnconditional.isotropicConstant_diagLinearEquiv_isotropicDiagScale`,
  `PaperLib.Convex.IsUnconditional.isotropicConstant_eq_prod_coord_sq`,
  `PaperLib.Convex.IsUnconditional.eq_isotropicDiagScale_of_isIsotropic`,
  `PaperLib.Convex.IsUnconditional.existsUnique_diagLinearEquiv_isIsotropic`,
  `PaperLib.Convex.IsUnconditional.exists_diagLinearEquiv_isIsotropic`,
  `PaperLib.Convex.IsIsotropic.setIntegral_coord_sq_eq_isotropicConstant_sq`,
  `PaperLib.Convex.IsIsotropic.integral_uniformBodyMeasure_coord_sq_eq_isotropicConstant_sq`,
  `PaperLib.Convex.IsIsotropic.setIntegral_norm_sq`,
  `PaperLib.Convex.IsIsotropic.integral_uniformBodyMeasure_norm_sq`.
- **Witnesses**: `PaperLib.Convex.isUnconditional_symmUnitCube`,
  `PaperLib.Convex.isUnconditional_unitHypercube`,
  `PaperLib.Convex.isConvexBody_unitHypercube`, `PaperLib.Convex.isIsotropic_unitHypercube`.

## References

* Jakub Onufry Wojtaszczyk, *The square negative correlation property for generalized Orlicz
  balls*, arXiv:0803.0433 (2008) (source licensed under CC BY 3.0).
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Pointwise RealInnerProductSpace

/-! ### 1. Coordinate Sign Reflections and Diagonal Linear Equivalences -/

namespace PaperLib.EuclideanSpace

/-- Coordinate sign reflection on `EuclideanSpace ℝ (Fin n)` negating the coordinates `i` with
`ε i = true` and fixing those with `ε i = false`. -/
def signFlip {n : ℕ} (ε : Fin n → Bool) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun i ↦ if ε i then -x i else x i
  invFun x := WithLp.toLp 2 fun i ↦ if ε i then -x i else x i
  left_inv x := by ext i; by_cases h : ε i <;> simp [h]
  right_inv x := by ext i; by_cases h : ε i <;> simp [h]
  map_add' x y := by ext i; by_cases h : ε i <;> simp [h]; ring
  map_smul' r x := by ext i; by_cases h : ε i <;> simp [h]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : ε i <;> simp [h]

/-- Definitional evaluation of `PaperLib.EuclideanSpace.signFlip` in
`EuclideanSpace ℝ (Fin n)`. -/
theorem signFlip_def {n : ℕ} (ε : Fin n → Bool) (x : EuclideanSpace ℝ (Fin n)) :
    signFlip ε x = WithLp.toLp 2 fun i ↦ if ε i then -x i else x i := by rfl

@[simp, grind =]
theorem signFlip_apply {n : ℕ} (ε : Fin n → Bool) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    signFlip ε x i = if ε i then -x i else x i := by rfl

@[simp]
theorem signFlip_symm {n : ℕ} (ε : Fin n → Bool) : (signFlip ε).symm = signFlip ε := by rfl

@[simp]
theorem signFlip_self_apply {n : ℕ} (ε : Fin n → Bool) (x : EuclideanSpace ℝ (Fin n)) :
    signFlip ε (signFlip ε x) = x := by ext i; by_cases h : ε i <;> simp [h]

/-- Composing two coordinate sign reflections corresponds to coordinatewise `xor` of their sign
vectors. -/
theorem signFlip_signFlip {n : ℕ} (ε ε' : Fin n → Bool) (x : EuclideanSpace ℝ (Fin n)) :
    signFlip ε (signFlip ε' x) = signFlip (fun i ↦ xor (ε i) (ε' i)) x := by
  ext i; cases h : ε i <;> cases h' : ε' i <;> simp [h, h']

/-- Bundled composition of coordinate sign reflections as linear isometry equivalences. -/
theorem signFlip_trans {n : ℕ} (ε ε' : Fin n → Bool) :
    (signFlip ε').trans (signFlip ε) = signFlip (fun i ↦ xor (ε i) (ε' i)) :=
  LinearIsometryEquiv.ext fun x ↦ signFlip_signFlip ε ε' x

/-- Every coordinate sign reflection is self-adjoint on `EuclideanSpace ℝ (Fin n)`. -/
theorem adjoint_signFlip {n : ℕ} (ε : Fin n → Bool) :
    LinearMap.adjoint (signFlip ε).toLinearMap = (signFlip ε).toLinearMap := by
  refine LinearMap.ext fun x ↦ ext_inner_left ℝ fun y ↦ ?_
  rw [LinearMap.adjoint_inner_right]; change ⟪signFlip ε y, x⟫ = ⟪y, signFlip ε x⟫
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ by cases h : ε i <;> simp [h]

@[simp]
theorem signFlip_false {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    signFlip (fun _ ↦ false) x = x := by ext i; simp

/-- Flipping every coordinate (`ε = fun _ ↦ true`) acts as negation `-x`. -/
theorem signFlip_true_eq_neg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    signFlip (fun _ ↦ true) x = -x := by ext i; simp

/-- Coordinate sign reflections preserve the absolute value of every coordinate. -/
@[grind =]
theorem abs_signFlip_apply {n : ℕ} (ε : Fin n → Bool) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |signFlip ε x i| = |x i| := by cases h : ε i <;> simp [h]

/-- Coordinate sign reflections preserve Lebesgue measure on `EuclideanSpace ℝ (Fin n)`. -/
theorem measurePreserving_signFlip {n : ℕ} (ε : Fin n → Bool) :
    MeasurePreserving (signFlip ε) volume volume :=
  (signFlip ε).measurePreserving

/-- Diagonal linear transformation on `EuclideanSpace ℝ (Fin n)` multiplying each coordinate `i` by
`c i` for arbitrary `c : Fin n → ℝ`. -/
def diagLinearMap {n : ℕ} (c : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun i ↦ c i * x i
  map_add' x y := by ext i; simp [mul_add]
  map_smul' r x := by ext i; simp [mul_left_comm]

theorem diagLinearMap_def {n : ℕ} (c : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    diagLinearMap c x = WithLp.toLp 2 fun i ↦ c i * x i := by rfl

@[simp, grind =]
theorem diagLinearMap_apply {n : ℕ} (c : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    diagLinearMap c x i = c i * x i := by rfl

/-- Coordinate sign reflections commute with arbitrary diagonal linear transformations. -/
theorem signFlip_diagLinearMap {n : ℕ} (ε : Fin n → Bool) (c : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    signFlip ε (diagLinearMap c x) = diagLinearMap c (signFlip ε x) := by
  ext i; cases h : ε i <;> simp [h]

/-- Diagonal linear equivalence on `EuclideanSpace ℝ (Fin n)` multiplying each coordinate `i` by
`c i ≠ 0`, with inverse multiplying coordinate `i` by `(c i)⁻¹`. -/
def diagLinearEquiv {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun i ↦ c i * x i
  invFun x := WithLp.toLp 2 fun i ↦ (c i)⁻¹ * x i
  left_inv x := by ext i; simp [← mul_assoc, inv_mul_cancel₀ (hc i)]
  right_inv x := by ext i; simp [← mul_assoc, mul_inv_cancel₀ (hc i)]
  map_add' x y := by ext i; simp [mul_add]
  map_smul' r x := by ext i; simp [mul_left_comm]

theorem diagLinearEquiv_def {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    diagLinearEquiv c hc x = WithLp.toLp 2 fun i ↦ c i * x i := by rfl

@[simp, grind =]
theorem diagLinearEquiv_apply {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    diagLinearEquiv c hc x i = c i * x i := by rfl

@[simp, grind =]
theorem diagLinearEquiv_symm_apply {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (diagLinearEquiv c hc).symm x i = (c i)⁻¹ * x i := by rfl

/-- The underlying linear map of `PaperLib.EuclideanSpace.diagLinearEquiv c hc` is
`PaperLib.EuclideanSpace.diagLinearMap c`. -/
@[simp]
theorem diagLinearEquiv_toLinearMap {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0) :
    (diagLinearEquiv c hc).toLinearMap = diagLinearMap c := by rfl

/-- Coordinate sign reflections commute with diagonal linear equivalences. -/
theorem signFlip_diagLinearEquiv {n : ℕ} (ε : Fin n → Bool) (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    signFlip ε (diagLinearEquiv c hc x) = diagLinearEquiv c hc (signFlip ε x) :=
  signFlip_diagLinearMap ε c x

/-- The determinant of `EuclideanSpace.diagLinearEquiv c hc` equals `∏ i, c i`. -/
theorem det_diagLinearEquiv {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0) :
    LinearMap.det (diagLinearEquiv c hc).toLinearMap = ∏ i, c i := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hmat : LinearMap.toMatrix b b (diagLinearEquiv c hc).toLinearMap = Matrix.diagonal c := by
    ext i j
    simp [b, LinearMap.toMatrix_apply, Matrix.diagonal_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.basisFun_repr, PiLp.single_apply]
  rw [← LinearMap.det_toMatrix b, hmat, Matrix.det_diagonal]

private lemma signFlip_eq_diagLinearEquiv {n : ℕ} (ε : Fin n → Bool) :
    ∃ (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0),
      (∀ i, |c i| = 1) ∧ (signFlip ε).toLinearMap = (diagLinearEquiv c hc).toLinearMap :=
  ⟨fun i ↦ if ε i then -1 else 1, fun i ↦ by cases h : ε i <;> simp [h],
    fun i ↦ by cases h : ε i <;> simp [h],
    LinearMap.ext fun x ↦ by ext i; cases h : ε i <;> simp [h]⟩

/-- Every coordinate sign reflection has unit Jacobian determinant (`|det (signFlip ε)| = 1`). -/
theorem abs_det_signFlip {n : ℕ} (ε : Fin n → Bool) :
    |LinearMap.det (signFlip ε).toLinearMap| = 1 := by
  obtain ⟨c, hc, habs, heq⟩ := signFlip_eq_diagLinearEquiv ε
  rw [heq, det_diagLinearEquiv, Finset.abs_prod]; simp [habs]

private lemma volume_image_diagLinearEquiv {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0)
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    volume (diagLinearEquiv c hc '' K) = ENNReal.ofReal (∏ i, |c i|) * volume K := by
  change volume ((diagLinearEquiv c hc).toLinearMap '' K) = _
  rw [Measure.addHaar_image_linearMap volume (diagLinearEquiv c hc).toLinearMap K,
    det_diagLinearEquiv, Finset.abs_prod]

private lemma map_restrict_diagLinearEquiv {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0)
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    Measure.map (diagLinearEquiv c hc) (volume.restrict K) =
      ENNReal.ofReal (∏ i, |c i|)⁻¹ • volume.restrict (diagLinearEquiv c hc '' K) := by
  let T := diagLinearEquiv c hc
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    T.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hdet : LinearMap.det T.toLinearMap ≠ 0 :=
    det_diagLinearEquiv c hc ▸ Finset.prod_ne_zero_iff.mpr fun i _ ↦ hc i
  have hmap_eq : Measure.map e (volume.restrict K) =
      (Measure.map e volume).restrict (e '' K) := by
    ext s hs
    rw [e.map_apply, Measure.restrict_apply (e.measurable hs), Measure.restrict_apply hs,
      show e ⁻¹' s ∩ K = e ⁻¹' (s ∩ e '' K) by ext; simp, ← e.map_apply]
  rw [show (T : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = e from rfl, hmap_eq,
    show (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = T.toLinearMap from rfl,
    Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure _)) hdet,
    Measure.restrict_smul, det_diagLinearEquiv, abs_inv, Finset.abs_prod]

/-- Real Lebesgue volume of the image of `K` under `EuclideanSpace.diagLinearEquiv c hc`. -/
theorem volume_real_image_diagLinearEquiv {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0)
    (K : Set (EuclideanSpace ℝ (Fin n))) :
    volume.real (diagLinearEquiv c hc '' K) = (∏ i, |c i|) * volume.real K := by
  rw [measureReal_def, measureReal_def, volume_image_diagLinearEquiv, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)]

/-- Coordinate sign reflections preserve real Lebesgue volume on `EuclideanSpace ℝ (Fin n)`. -/
theorem volume_real_image_signFlip {n : ℕ} (ε : Fin n → Bool)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    volume.real (signFlip ε '' A) = volume.real A := by
  obtain ⟨c, hc, habs, heq⟩ := signFlip_eq_diagLinearEquiv ε
  have hfun : (signFlip ε : EuclideanSpace ℝ (Fin n) → _) = diagLinearEquiv c hc :=
    funext fun x ↦ DFunLike.congr_fun heq x
  rw [hfun, volume_real_image_diagLinearEquiv]; simp [habs]

/-- Change-of-variables formula for set integrals under `EuclideanSpace.diagLinearEquiv c hc`. -/
theorem setIntegral_image_diagLinearEquiv {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0)
    (K : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → F) :
    ∫ x in diagLinearEquiv c hc '' K, f x =
      (∏ i, |c i|) • ∫ x in K, f (diagLinearEquiv c hc x) := by
  let T := diagLinearEquiv c hc
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n) :=
    T.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have hprod_pos : 0 < ∏ i, |c i| := Finset.prod_pos fun i _ ↦ abs_pos.mpr (hc i)
  have h1 := e.measurableEmbedding.integral_map (μ := volume.restrict K) f
  rw [show (e : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = T from rfl,
    map_restrict_diagLinearEquiv, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hprod_pos.le)] at h1
  simpa [T, smul_smul, mul_inv_cancel₀ hprod_pos.ne'] using congrArg ((∏ i, |c i|) • ·) h1

/-- `EuclideanSpace.diagLinearEquiv c hc` pushes `Convex.uniformBodyMeasure K` forward to
`Convex.uniformBodyMeasure (diagLinearEquiv c hc '' K)` whenever `0 < volume.real K` and
`volume K ≠ ⊤`. -/
theorem measurePreserving_diagLinearEquiv_uniformBodyMeasure {n : ℕ}
    (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hvol : 0 < volume.real K) (hfin : volume K ≠ ⊤) :
    MeasurePreserving (diagLinearEquiv c hc)
      (Convex.uniformBodyMeasure K)
      (Convex.uniformBodyMeasure (diagLinearEquiv c hc '' K)) := by
  have hK0 : volume K ≠ 0 := (ENNReal.toReal_pos_iff.mp hvol).1.ne'
  have hprod_pos : 0 < ∏ i, |c i| := Finset.prod_pos fun i _ ↦ abs_pos.mpr (hc i)
  have hmeas : Measurable (diagLinearEquiv c hc) :=
    (diagLinearEquiv c hc).toContinuousLinearEquiv.continuous.measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Convex.uniformBodyMeasure_def, Convex.uniformBodyMeasure_def, Measure.map_apply hmeas hs,
    smul_apply, ← Measure.map_apply hmeas hs, map_restrict_diagLinearEquiv, smul_apply, smul_apply,
    smul_smul, volume_image_diagLinearEquiv, ENNReal.mul_inv (Or.inr hfin) (Or.inr hK0),
    ENNReal.ofReal_inv_of_pos hprod_pos, mul_comm]

end PaperLib.EuclideanSpace

/-! ### 2. Unconditional ($1$-Symmetric) Bodies -/

namespace PaperLib.Convex

open _root_.Convex PaperLib

/-- A subset `K ⊆ EuclideanSpace ℝ (Fin n)` is **unconditional** ($1$-symmetric) if it is
invariant under every coordinate sign reflection `PaperLib.EuclideanSpace.signFlip ε`. -/
def IsUnconditional {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ (ε : Fin n → Bool) ⦃x : EuclideanSpace ℝ (Fin n)⦄, x ∈ K → EuclideanSpace.signFlip ε x ∈ K

/-- Definitional unfolding of `PaperLib.Convex.IsUnconditional`. -/
theorem isUnconditional_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    IsUnconditional K =
      (∀ (ε : Fin n → Bool) ⦃x : EuclideanSpace ℝ (Fin n)⦄,
        x ∈ K → EuclideanSpace.signFlip ε x ∈ K) := by rfl

@[grind =]
theorem isUnconditional_iff {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} :
    IsUnconditional K ↔
      ∀ (ε : Fin n → Bool) ⦃x : EuclideanSpace ℝ (Fin n)⦄,
        x ∈ K → EuclideanSpace.signFlip ε x ∈ K := Iff.rfl

/-- Membership in an unconditional set is preserved by `EuclideanSpace.signFlip ε`. -/
theorem IsUnconditional.signFlip_mem {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hunc : IsUnconditional K) (ε : Fin n → Bool) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) :
    EuclideanSpace.signFlip ε x ∈ K := hunc ε hx

/-- Membership invariance equivalence for `EuclideanSpace.signFlip ε` on an unconditional set. -/
theorem IsUnconditional.signFlip_mem_iff {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hunc : IsUnconditional K) (ε : Fin n → Bool) {x : EuclideanSpace ℝ (Fin n)} :
    EuclideanSpace.signFlip ε x ∈ K ↔ x ∈ K :=
  ⟨fun h ↦ by simpa using hunc ε h, fun h ↦ hunc ε h⟩

/-- Every coordinate sign reflection maps an unconditional set onto itself. -/
theorem IsUnconditional.image_signFlip_eq {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hunc : IsUnconditional K) (ε : Fin n → Bool) :
    EuclideanSpace.signFlip ε '' K = K := by
  ext x
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ hxy ▸ hunc ε hy,
    fun hx ↦ ⟨EuclideanSpace.signFlip ε x, hunc ε hx, EuclideanSpace.signFlip_self_apply ε x⟩⟩

/-- Preimage of an unconditional set under any coordinate sign reflection equals itself. -/
theorem IsUnconditional.preimage_signFlip_eq {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hunc : IsUnconditional K) (ε : Fin n → Bool) :
    EuclideanSpace.signFlip ε ⁻¹' K = K := Set.ext fun _ ↦ hunc.signFlip_mem_iff ε

/-- Coordinate-modulus characterization: `K` is unconditional if and only if membership in `K`
depends solely on the vector of coordinate absolute values `i ↦ |x i|`. -/
theorem isUnconditional_iff_abs_eq {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} :
    IsUnconditional K ↔
      ∀ ⦃x y : EuclideanSpace ℝ (Fin n)⦄, x ∈ K → (∀ i, |y i| = |x i|) → y ∈ K := by
  refine ⟨fun hunc x y hx habs ↦ ?_, fun h ε x hx ↦
    h hx fun i ↦ EuclideanSpace.abs_signFlip_apply ε x i⟩
  let ε : Fin n → Bool := fun i ↦ decide (y i = -x i)
  have hy : y = EuclideanSpace.signFlip ε x := by
    ext i
    rcases abs_eq_abs.mp (habs i) with hi | hi
    · by_cases hneg : y i = -x i
      · simp [ε, hneg]
      · simp only [EuclideanSpace.signFlip_apply, ε, hneg, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        exact hi
    · simp [ε, hi]
  exact hy ▸ hunc ε hx

/-- Every unconditional set is closed under central negation `x ↦ -x`. -/
theorem IsUnconditional.neg_mem {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hunc : IsUnconditional K) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) : -x ∈ K :=
  EuclideanSpace.signFlip_true_eq_neg x ▸ hunc (fun _ ↦ true) hx

/-- Every unconditional set is centrally symmetric around the origin (`-K = K`). -/
theorem IsUnconditional.neg_eq_self {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hunc : IsUnconditional K) : -K = K :=
  Set.ext fun _ ↦ ⟨fun hx ↦ by simpa using hunc.neg_mem hx, fun hx ↦ by simpa using hunc.neg_mem hx⟩

/-- Every unconditional set has barycenter `0`. -/
theorem IsUnconditional.barycenter_eq_zero {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hunc : IsUnconditional K) : barycenter K = 0 :=
  barycenter_eq_zero_of_neg_eq hunc.neg_eq_self

/-- Arbitrary diagonal linear transformations preserve `Convex.IsUnconditional` on images. -/
theorem IsUnconditional.image_diagLinearMap {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hunc : IsUnconditional K) (c : Fin n → ℝ) :
    IsUnconditional (EuclideanSpace.diagLinearMap c '' K) := by
  rintro ε _ ⟨x, hx, rfl⟩
  exact EuclideanSpace.signFlip_diagLinearMap ε c x ▸
    ⟨EuclideanSpace.signFlip ε x, hunc ε hx, rfl⟩

/-- Arbitrary diagonal linear transformations preserve `Convex.IsUnconditional` on preimages. -/
theorem IsUnconditional.preimage_diagLinearMap {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hunc : IsUnconditional K) (c : Fin n → ℝ) :
    IsUnconditional (EuclideanSpace.diagLinearMap c ⁻¹' K) := by
  intro ε x hx
  change EuclideanSpace.diagLinearMap c (EuclideanSpace.signFlip ε x) ∈ K
  rw [← EuclideanSpace.signFlip_diagLinearMap]
  exact hunc ε hx

/-- Diagonal linear equivalences preserve `Convex.IsUnconditional`. -/
theorem IsUnconditional.image_diagLinearEquiv {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hunc : IsUnconditional K) (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0) :
    IsUnconditional (EuclideanSpace.diagLinearEquiv c hc '' K) :=
  hunc.image_diagLinearMap c

/-- Invertible diagonal linear equivalences preserve `Convex.IsConvexBody`. -/
theorem IsConvexBody.image_diagLinearEquiv {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsConvexBody K) (c : Fin n → ℝ) (hc : ∀ i, c i ≠ 0) :
    IsConvexBody (EuclideanSpace.diagLinearEquiv c hc '' K) := by
  simpa using hK.image_affineEquiv (EuclideanSpace.diagLinearEquiv c hc).toAffineEquiv

/-- Every unconditional full-dimensional convex body is a centered symmetric convex body
(`0 ∈ interior K` and `-K ⊆ K`). -/
theorem IsUnconditional.isCenteredSymmetricConvexBody {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) (hunc : IsUnconditional K) :
    IsCenteredSymmetricConvexBody K :=
  (isCenteredSymmetricConvexBody_iff K).mpr
    ⟨hK.convex, hK.isClosed, hK.isBounded,
      zero_mem_interior_of_barycenter_eq_zero hK.convex hK.isCompact hK.nonempty_interior
        hunc.barycenter_eq_zero, fun _ hx ↦ hunc.neg_mem hx⟩

private lemma measurePreserving_signFlip_restrict {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hunc : IsUnconditional K) (ε : Fin n → Bool) :
    MeasurePreserving (EuclideanSpace.signFlip ε) (volume.restrict K) (volume.restrict K) := by
  refine ⟨(EuclideanSpace.signFlip ε).continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (EuclideanSpace.signFlip ε).continuous.measurable hs,
    Measure.restrict_apply ((EuclideanSpace.signFlip ε).continuous.measurable hs),
    Measure.restrict_apply hs]
  conv_lhs => rw [← hunc.preimage_signFlip_eq ε]
  rw [← Set.preimage_inter]
  exact (EuclideanSpace.measurePreserving_signFlip ε).measure_preimage_emb
    (EuclideanSpace.signFlip ε).toHomeomorph.measurableEmbedding (s ∩ K)

/-- Coordinate sign reflections preserve `Convex.uniformBodyMeasure K` for any unconditional set
`K`. -/
theorem IsUnconditional.measurePreserving_signFlip_uniformBodyMeasure {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hunc : IsUnconditional K) (ε : Fin n → Bool) :
    MeasurePreserving (EuclideanSpace.signFlip ε)
      (uniformBodyMeasure K) (uniformBodyMeasure K) := by
  have hmeas := (EuclideanSpace.signFlip ε).continuous.measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [uniformBodyMeasure_def, Measure.map_apply hmeas hs, smul_apply,
    ← Measure.map_apply hmeas hs, (measurePreserving_signFlip_restrict hunc ε).map_eq, smul_apply]

/-! ### 3. Solidness of Convex Unconditional Sets -/

private lemma update_coord_mem_of_abs_le {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ K) (hunc : IsUnconditional K) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ K)
    (i : Fin n) {r : ℝ} (hr : |r| ≤ |z i|) :
    (WithLp.toLp 2 (Function.update z i r) : EuclideanSpace ℝ (Fin n)) ∈ K := by
  by_cases hzi : z i = 0
  · have hr0 : r = 0 := abs_nonpos_iff.mp (by simpa [hzi] using hr)
    convert hz using 1; ext j
    by_cases hji : j = i
    · subst hji; simp [hzi, hr0]
    · simp [hji]
  · let t : ℝ := r / z i
    obtain ⟨ht_lo, ht_hi⟩ := abs_le.mp (show |t| ≤ 1 from by
      rw [abs_div]; exact (div_le_one (abs_pos.mpr hzi)).mpr hr)
    let ε : Fin n → Bool := fun j ↦ decide (j = i)
    convert hconv hz (hunc ε hz) (by linarith : 0 ≤ (1 + t) / 2)
      (by linarith : 0 ≤ (1 - t) / 2) (by ring) using 1
    ext j
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.signFlip_apply, ε, decide_true, ↓reduceIte]
      rw [show ((1 + t) / 2) * z j + ((1 - t) / 2) * (-z j) = t * z j by ring]
      exact (div_mul_cancel₀ r hzi).symm
    · simp only [Function.update_of_ne hji, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanSpace.signFlip_apply, ε, decide_eq_true_eq, hji, ↓reduceIte]
      ring

/-- **Solidness of convex unconditional sets**: if `K` is convex and unconditional, `x ∈ K`, and
`|y i| ≤ |x i|` for every coordinate `i`, then `y ∈ K`. -/
theorem IsUnconditional.mem_of_abs_le {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hconv : Convex ℝ K) (hunc : IsUnconditional K) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ K) (hle : ∀ i, |y i| ≤ |x i|) : y ∈ K := by
  suffices ∀ s : Finset (Fin n),
      (WithLp.toLp 2 (fun j ↦ if j ∈ s then y j else x j) : EuclideanSpace ℝ (Fin n)) ∈ K by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | @insert i s his ih =>
    let z : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ if j ∈ s then y j else x j
    convert update_coord_mem_of_abs_le hconv hunc ih i (by simpa [z, his] using hle i) using 1
    ext j; by_cases hji : j = i
    · subst hji; simp
    · simp [hji]

/-! ### 4. Coordinate Orthogonality and Diagonal Isotropic Rescaling -/

/-- Set integrals on an unconditional set are invariant under precomposition by any coordinate sign
reflection. -/
theorem IsUnconditional.setIntegral_comp_signFlip {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set (EuclideanSpace ℝ (Fin n))}
    (hunc : IsUnconditional K) (ε : Fin n → Bool) (f : EuclideanSpace ℝ (Fin n) → F) :
    ∫ x in K, f (EuclideanSpace.signFlip ε x) = ∫ x in K, f x :=
  (measurePreserving_signFlip_restrict hunc ε).integral_comp
    (EuclideanSpace.signFlip ε).toHomeomorph.measurableEmbedding f

/-- Each coordinate has vanishing set integral over any unconditional set `K`. -/
theorem IsUnconditional.setIntegral_coord_eq_zero {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hunc : IsUnconditional K) (i : Fin n) : ∫ x in K, x i = 0 := by
  have h1 := hunc.setIntegral_comp_signFlip (fun k ↦ decide (k = i)) (fun x ↦ x i)
  simp only [EuclideanSpace.signFlip_apply, decide_true, ↓reduceIte, integral_neg] at h1
  linarith

/-- Distinct coordinates are orthogonal (`∫ x in K, x i * x j = 0` for `i ≠ j`) over any
unconditional set `K`. -/
theorem IsUnconditional.setIntegral_coord_mul_eq_zero {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hunc : IsUnconditional K) {i j : Fin n} (hij : i ≠ j) : ∫ x in K, x i * x j = 0 := by
  let ε : Fin n → Bool := fun k ↦ decide (k = i)
  have h1 := hunc.setIntegral_comp_signFlip ε (fun x ↦ x i * x j)
  simp_rw [show ∀ x : EuclideanSpace ℝ (Fin n),
    EuclideanSpace.signFlip ε x i * EuclideanSpace.signFlip ε x j = -(x i * x j) from
    fun x ↦ by simp [EuclideanSpace.signFlip_apply, ε, hij.symm]] at h1
  rw [integral_neg] at h1
  linarith

/-- Each coordinate has expectation `0` under `Convex.uniformBodyMeasure K` for any unconditional
set `K`. -/
theorem IsUnconditional.integral_uniformBodyMeasure_coord_eq_zero {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hunc : IsUnconditional K) (i : Fin n) :
    ∫ x, x i ∂(uniformBodyMeasure K) = 0 := by
  rw [integral_uniformBodyMeasure_eq, hunc.setIntegral_coord_eq_zero i, smul_zero]

/-- Distinct coordinates are uncorrelated (`∫ x, x i * x j ∂(uniformBodyMeasure K) = 0` for
`i ≠ j`) under `Convex.uniformBodyMeasure K` for any unconditional set `K`. -/
theorem IsUnconditional.integral_uniformBodyMeasure_coord_mul_eq_zero {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hunc : IsUnconditional K) {i j : Fin n} (hij : i ≠ j) :
    ∫ x, x i * x j ∂(uniformBodyMeasure K) = 0 := by
  rw [integral_uniformBodyMeasure_eq, hunc.setIntegral_coord_mul_eq_zero hij, smul_zero]

private lemma inner_basisFun_eq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    ⟪x, EuclideanSpace.basisFun (Fin n) ℝ i⟫ = x i := by
  simpa [real_inner_comm] using ((EuclideanSpace.basisFun (Fin n) ℝ).repr_apply_apply x i).symm

/-- For any compact isotropic set `K ⊆ EuclideanSpace ℝ (Fin n)`, every coordinate second moment
equals `(isotropicConstant K) ^ 2`. -/
theorem IsIsotropic.setIntegral_coord_sq_eq_isotropicConstant_sq {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hiso : IsIsotropic K) (i : Fin n) :
    ∫ x in K, (x i) ^ 2 = (isotropicConstant K) ^ 2 := by
  have hn : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]; exact Nat.zero_lt_of_lt i.isLt
  have hsq : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) K :=
    (continuous_norm.pow 2).continuousOn.integrableOn_compact hK
  simp_rw [← inner_basisFun_eq]
  exact hiso.setIntegral_inner_sq_eq_isotropicConstant_sq hn hK.measure_lt_top.ne hsq
    ((EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i)

/-- `Convex.uniformBodyMeasure K` is a finite measure whenever `volume K ≠ ⊤`. -/
theorem isFiniteMeasure_uniformBodyMeasure_of_volume_ne_top {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {K : Set E} (hfin : volume K ≠ ⊤) :
    IsFiniteMeasure (uniformBodyMeasure K) := by
  refine ⟨?_⟩
  rw [uniformBodyMeasure_def, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  rcases eq_or_ne (volume K) 0 with h0 | hne
  · simp [h0]
  · rw [ENNReal.inv_mul_cancel hne hfin]; exact ENNReal.one_lt_top

/-- `Convex.uniformBodyMeasure K` is a finite measure for every bounded set `K`. -/
theorem isFiniteMeasure_uniformBodyMeasure_of_isBounded {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {K : Set E} (hbdd : Bornology.IsBounded K) :
    IsFiniteMeasure (uniformBodyMeasure K) :=
  isFiniteMeasure_uniformBodyMeasure_of_volume_ne_top hbdd.measure_lt_top.ne

/-- Under `Convex.uniformBodyMeasure K` on a compact isotropic set `K`, every coordinate has second
moment `(isotropicConstant K) ^ 2`. -/
theorem IsIsotropic.integral_uniformBodyMeasure_coord_sq_eq_isotropicConstant_sq {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hiso : IsIsotropic K) (i : Fin n) :
    ∫ x, (x i) ^ 2 ∂(uniformBodyMeasure K) = (isotropicConstant K) ^ 2 := by
  rw [integral_uniformBodyMeasure_eq, (isIsotropic_iff.mp hiso).1, inv_one, one_smul,
    IsIsotropic.setIntegral_coord_sq_eq_isotropicConstant_sq hK hiso i]

/-- For a compact isotropic set `K ⊆ EuclideanSpace ℝ (Fin n)`,
`∫ x in K, ‖x‖ ^ 2 = n * (isotropicConstant K) ^ 2`. -/
theorem IsIsotropic.setIntegral_norm_sq {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hiso : IsIsotropic K) :
    ∫ x in K, ‖x‖ ^ 2 = (n : ℝ) * (isotropicConstant K) ^ 2 := by
  have hnorm_eq : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ 2 = ∑ i : Fin n, (x i) ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm_eq]
  rw [integral_finsetSum Finset.univ fun i _ ↦
    (show Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ (x i) ^ 2 from
      (EuclideanSpace.proj i).continuous.pow 2).continuousOn.integrableOn_compact hK]
  simp_rw [IsIsotropic.setIntegral_coord_sq_eq_isotropicConstant_sq hK hiso]; simp

/-- Under `Convex.uniformBodyMeasure K` on a compact isotropic set `K ⊆ EuclideanSpace ℝ (Fin n)`,
`∫ x, ‖x‖ ^ 2 ∂(uniformBodyMeasure K) = n * (isotropicConstant K) ^ 2`. -/
theorem IsIsotropic.integral_uniformBodyMeasure_norm_sq {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hiso : IsIsotropic K) :
    ∫ x, ‖x‖ ^ 2 ∂(uniformBodyMeasure K) = (n : ℝ) * (isotropicConstant K) ^ 2 := by
  rw [integral_uniformBodyMeasure_eq, (isIsotropic_iff.mp hiso).1, inv_one, one_smul,
    IsIsotropic.setIntegral_norm_sq hK hiso]

/-- **Coordinate second-moment characterization of isotropy for unconditional sets**: a compact
unconditional set `K ⊆ EuclideanSpace ℝ (Fin n)` is isotropic if and only if `volume.real K = 1`
and there exists `L > 0` such that `∫ x in K, (x i) ^ 2 = L ^ 2` for every coordinate `i`. -/
theorem IsUnconditional.isIsotropic_iff_coord_sq {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) (hunc : IsUnconditional K) :
    IsIsotropic K ↔
      volume.real K = 1 ∧ ∃ L : ℝ, 0 < L ∧ ∀ i : Fin n, ∫ x in K, (x i) ^ 2 = L ^ 2 := by
  rw [isIsotropic_iff]
  refine ⟨fun ⟨hvol, _, L, hL, hθ⟩ ↦ ⟨hvol, L, hL, fun i ↦ ?_⟩,
    fun ⟨hvol, L, hL, hcoord⟩ ↦ ⟨hvol, hunc.barycenter_eq_zero, L, hL, fun θ hθ ↦ ?_⟩⟩
  · simp_rw [← inner_basisFun_eq]
    exact hθ (EuclideanSpace.basisFun (Fin n) ℝ i)
      ((EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i)
  · have hint_ij (i j : Fin n) :
        IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ (θ i * θ j) * (x i * x j)) K :=
      (continuous_const.mul ((EuclideanSpace.proj i).continuous.mul
        (EuclideanSpace.proj j).continuous)).continuousOn.integrableOn_compact hK
    simp_rw [show ∀ x : EuclideanSpace ℝ (Fin n),
        ⟪x, θ⟫ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (θ i * θ j) * (x i * x j) from fun x ↦ by
      rw [PiLp.inner_apply, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial]; ring]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    have hrow (i : Fin n) :
        ∫ x in K, ∑ j : Fin n, (θ i * θ j) * (x i * x j) = (θ i) ^ 2 * L ^ 2 := by
      rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
      simp_rw [integral_const_mul]
      rw [Finset.sum_eq_single i]
      · simp_rw [← sq]; rw [hcoord i]
      · intro j _ hji; rw [hunc.setIntegral_coord_mul_eq_zero hji.symm, mul_zero]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    simp_rw [hrow, ← Finset.sum_mul]
    have hsum_θ : ∑ i : Fin n, (θ i) ^ 2 = 1 := by
      have h1 : ‖θ‖ ^ 2 = 1 := by rw [hθ, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at h1
      simpa [Real.norm_eq_abs, sq_abs] using h1
    rw [hsum_θ, one_mul]

/-- Every coordinate second moment `∫ x in K, (x i) ^ 2` of an unconditional full-dimensional
convex body `K ⊆ EuclideanSpace ℝ (Fin n)` is strictly positive. -/
theorem IsUnconditional.setIntegral_coord_sq_pos {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) (hunc : IsUnconditional K)
    (i : Fin n) : 0 < ∫ x in K, (x i) ^ 2 := by
  have hsq : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2) K :=
    (continuous_norm.pow 2).continuousOn.integrableOn_compact hK.isCompact
  let e := EuclideanSpace.basisFun (Fin n) ℝ i
  have he_ne : e ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have h1 : ‖e‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 i
    rwa [h0, norm_zero] at h1
  have hcov_pos := inner_covarianceOp_self_pos hK.volume_ne_top hsq hK.nonempty_interior he_ne
  rw [inner_covarianceOp_self hK.volume_ne_top hsq e, hunc.barycenter_eq_zero] at hcov_pos
  have hinner (x : EuclideanSpace ℝ (Fin n)) : ⟪x - 0, e⟫ = x i := by
    rw [sub_zero]; exact inner_basisFun_eq x i
  simp_rw [hinner] at hcov_pos
  exact (mul_pos_iff_of_pos_left (inv_pos.mpr hK.volumeReal_pos)).mp hcov_pos

/-- Canonical positive diagonal scaling vector placing an unconditional convex body
`K ⊆ EuclideanSpace ℝ (Fin n)` into isotropic position:
`c_i = (∏ k, ∫_K x_k^2)^{1/(2n)} / (|K|^{1/n} * √(∫_K x_i^2))`. -/
noncomputable def isotropicDiagScale {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (i : Fin n) : ℝ :=
  (∏ k : Fin n, ∫ x in K, (x k) ^ 2) ^ (1 / (2 * (n : ℝ))) /
    ((MeasureTheory.volume.real K) ^ (1 / (n : ℝ)) * √(∫ x in K, (x i) ^ 2))

/-- Definitional evaluation of `PaperLib.Convex.isotropicDiagScale`. -/
theorem isotropicDiagScale_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    isotropicDiagScale K i = (∏ k : Fin n, ∫ x in K, (x k) ^ 2) ^ (1 / (2 * (n : ℝ))) /
      ((MeasureTheory.volume.real K) ^ (1 / (n : ℝ)) * √(∫ x in K, (x i) ^ 2)) := by rfl

/-- Every coordinate of `Convex.isotropicDiagScale K` is strictly positive for an unconditional
full-dimensional convex body `K`. -/
theorem IsUnconditional.isotropicDiagScale_pos {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) (hunc : IsUnconditional K)
    (i : Fin n) : 0 < isotropicDiagScale K i :=
  div_pos (Real.rpow_pos_of_pos (Finset.prod_pos fun k _ ↦ hunc.setIntegral_coord_sq_pos hK k) _)
    (mul_pos (Real.rpow_pos_of_pos hK.volumeReal_pos _)
      (Real.sqrt_pos.mpr (hunc.setIntegral_coord_sq_pos hK i)))

/-- Rescaling an unconditional full-dimensional convex body `K ⊆ EuclideanSpace ℝ (Fin n)` (`n ≥ 1`)
by `Convex.isotropicDiagScale K` yields an unconditional isotropic convex body. -/
theorem IsUnconditional.isotropicDiagScale_spec {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) (hunc : IsUnconditional K) :
    IsUnconditional (EuclideanSpace.diagLinearEquiv (isotropicDiagScale K)
        (fun i ↦ (hunc.isotropicDiagScale_pos hK i).ne') '' K) ∧
      IsConvexBody (EuclideanSpace.diagLinearEquiv (isotropicDiagScale K)
        (fun i ↦ (hunc.isotropicDiagScale_pos hK i).ne') '' K) ∧
      IsIsotropic (EuclideanSpace.diagLinearEquiv (isotropicDiagScale K)
        (fun i ↦ (hunc.isotropicDiagScale_pos hK i).ne') '' K) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set V : ℝ := volume.real K; have hV_pos : 0 < V := hK.volumeReal_pos
  have hI_pos (i : Fin n) : 0 < ∫ x in K, (x i) ^ 2 := hunc.setIntegral_coord_sq_pos hK i
  let s : Fin n → ℝ := fun i ↦ √(∫ x in K, (x i) ^ 2)
  have hs_pos (i : Fin n) : 0 < s i := Real.sqrt_pos.mpr (hI_pos i)
  have hs_sq (i : Fin n) : (s i) ^ 2 = ∫ x in K, (x i) ^ 2 := Real.sq_sqrt (hI_pos i).le
  set Q : ℝ := ∏ k : Fin n, ∫ x in K, (x k) ^ 2
  have hQ_pos : 0 < Q := Finset.prod_pos fun k _ ↦ hI_pos k
  set P : ℝ := ∏ j : Fin n, s j; have hP_pos : 0 < P := Finset.prod_pos fun j _ ↦ hs_pos j
  have hP_eq : P = Q ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, show P = √(P ^ 2) from (Real.sqrt_sq hP_pos.le).symm]; congr 1
    rw [show P = ∏ j : Fin n, s j from rfl, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ hs_sq i
  set α : ℝ := (P / V) ^ (1 / (n : ℝ))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos (div_pos hP_pos hV_pos) _
  have hα_eq : α = Q ^ (1 / (2 * (n : ℝ))) / V ^ (1 / (n : ℝ)) := by
    rw [show α = (P / V) ^ (1 / (n : ℝ)) from rfl, Real.div_rpow hP_pos.le hV_pos.le, hP_eq,
      ← Real.rpow_mul hQ_pos.le, show (1 / 2 : ℝ) * (1 / (n : ℝ)) = 1 / (2 * (n : ℝ)) by ring]
  have hc_eq (i : Fin n) : isotropicDiagScale K i = α / s i := by
    rw [isotropicDiagScale_def, hα_eq, div_div]
  have hα_pow : α ^ n = P / V := by
    rw [← Real.rpow_natCast α n, ← Real.rpow_mul (div_pos hP_pos hV_pos).le,
      show 1 / (n : ℝ) * (n : ℝ) = 1 by field_simp [hn_pos.ne'], Real.rpow_one]
  let hc_ne : ∀ i, isotropicDiagScale K i ≠ 0 := fun i ↦ (hunc.isotropicDiagScale_pos hK i).ne'
  let T := EuclideanSpace.diagLinearEquiv (isotropicDiagScale K) hc_ne
  have hunc' : IsUnconditional (T '' K) := hunc.image_diagLinearEquiv _ hc_ne
  have hbody' : IsConvexBody (T '' K) := by simpa using hK.image_affineEquiv T.toAffineEquiv
  have hprod_abs : ∏ j : Fin n, |isotropicDiagScale K j| = V⁻¹ := by
    calc ∏ j : Fin n, |isotropicDiagScale K j|
        = ∏ j : Fin n, (α / s j) := Finset.prod_congr rfl fun j _ ↦
          (abs_of_pos (hunc.isotropicDiagScale_pos hK j)).trans (hc_eq j)
      _ = (∏ _j : Fin n, α) / ∏ j : Fin n, s j := by rw [Finset.prod_div_distrib]
      _ = (P / V) / P := by simp [P, hα_pow]
      _ = V⁻¹ := by field_simp [hP_pos.ne', hV_pos.ne']
  refine ⟨hunc', hbody', (hunc'.isIsotropic_iff_coord_sq hbody'.isCompact).mpr
    ⟨?_, α / √V, div_pos hα_pos (Real.sqrt_pos.mpr hV_pos), fun i ↦ ?_⟩⟩
  · rw [EuclideanSpace.volume_real_image_diagLinearEquiv, hprod_abs, inv_mul_cancel₀ hV_pos.ne']
  · rw [EuclideanSpace.setIntegral_image_diagLinearEquiv, smul_eq_mul, hprod_abs]
    have hpull : ∫ x in K, (T x i) ^ 2 = (isotropicDiagScale K i) ^ 2 * ∫ x in K, (x i) ^ 2 := by
      simp_rw [T, EuclideanSpace.diagLinearEquiv_apply, mul_pow]; exact integral_const_mul _ _
    rw [hpull, hc_eq i, ← hs_sq i, show (α / s i) ^ 2 * (s i) ^ 2 = α ^ 2 by
      field_simp [(hs_pos i).ne'], div_pow, Real.sq_sqrt hV_pos.le, div_eq_inv_mul]

private lemma sq_mul_coord_sq_of_isIsotropic {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsConvexBody K) {c : Fin n → ℝ} (hc : ∀ i, 0 < c i)
    (hiso : IsIsotropic (EuclideanSpace.diagLinearEquiv c (fun i ↦ (hc i).ne') '' K))
    (i : Fin n) :
    (volume.real K)⁻¹ * ((c i) ^ 2 * ∫ x in K, (x i) ^ 2) = (isotropicConstant K) ^ 2 := by
  let T := EuclideanSpace.diagLinearEquiv c (fun i ↦ (hc i).ne')
  have hbody' : IsConvexBody (T '' K) := by simpa using hK.image_affineEquiv T.toAffineEquiv
  have hvol_img : volume.real (T '' K) = 1 := (isIsotropic_iff.mp hiso).1
  rw [EuclideanSpace.volume_real_image_diagLinearEquiv] at hvol_img
  have hmom := IsIsotropic.setIntegral_coord_sq_eq_isotropicConstant_sq hbody'.isCompact hiso i
  rw [isotropicConstant_image_linearEquiv T K, EuclideanSpace.setIntegral_image_diagLinearEquiv,
    smul_eq_mul, eq_inv_of_mul_eq_one_left hvol_img] at hmom
  have hpull : ∫ x in K, (T x i) ^ 2 = (c i) ^ 2 * ∫ x in K, (x i) ^ 2 := by
    simp_rw [T, EuclideanSpace.diagLinearEquiv_apply, mul_pow]; exact integral_const_mul _ _
  rwa [hpull] at hmom

/-- Rescaling `K` by `Convex.isotropicDiagScale K` preserves `Convex.isotropicConstant`. -/
theorem IsUnconditional.isotropicConstant_diagLinearEquiv_isotropicDiagScale {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) (hunc : IsUnconditional K) :
    isotropicConstant (EuclideanSpace.diagLinearEquiv (isotropicDiagScale K)
        (fun i ↦ (hunc.isotropicDiagScale_pos hK i).ne') '' K) = isotropicConstant K :=
  isotropicConstant_image_linearEquiv _ K

/-- **Explicit isotropic constant formula for unconditional convex bodies**: for `n ≥ 1` and any
unconditional full-dimensional convex body `K ⊆ EuclideanSpace ℝ (Fin n)`,
`isotropicConstant K = |K|^{-(1/2 + 1/n)} * (∏ k, ∫_K x_k^2)^{1/(2n)}`. -/
theorem IsUnconditional.isotropicConstant_eq_prod_coord_sq {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) (hunc : IsUnconditional K) :
    isotropicConstant K = (MeasureTheory.volume.real K) ^ (-(1 / 2 + 1 / (n : ℝ))) *
      (∏ k : Fin n, ∫ x in K, (x k) ^ 2) ^ (1 / (2 * (n : ℝ))) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  set V : ℝ := volume.real K; have hV_pos : 0 < V := hK.volumeReal_pos
  have hI_pos (k : Fin n) : 0 < ∫ x in K, (x k) ^ 2 := hunc.setIntegral_coord_sq_pos hK k
  set Q : ℝ := ∏ k : Fin n, ∫ x in K, (x k) ^ 2
  have hQ_pos : 0 < Q := Finset.prod_pos fun k _ ↦ hI_pos k
  set R : ℝ := V ^ (-(1 / 2 + 1 / (n : ℝ))) * Q ^ (1 / (2 * (n : ℝ)))
  have hsq_eq : (isotropicConstant K) ^ 2 = R ^ 2 := by
    rw [← sq_mul_coord_sq_of_isIsotropic hK (hunc.isotropicDiagScale_pos hK)
      (hunc.isotropicDiagScale_spec hn hK).2.2 i₀, isotropicDiagScale_def]
    have hcancel : (Q ^ (1 / (2 * (n : ℝ))) / (V ^ (1 / (n : ℝ)) * √(∫ x in K, (x i₀) ^ 2))) ^ 2 *
        ∫ x in K, (x i₀) ^ 2 = (Q ^ (1 / (2 * (n : ℝ)))) ^ 2 / (V ^ (1 / (n : ℝ))) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (hI_pos i₀).le]
      field_simp [(hI_pos i₀).ne', (Real.rpow_pos_of_pos hV_pos (1 / (n : ℝ))).ne']
    have hV_rpow : (V ^ (-(1 / 2 + 1 / (n : ℝ)))) ^ 2 = V⁻¹ / (V ^ (1 / (n : ℝ))) ^ 2 := by
      rw [← Real.rpow_natCast (V ^ (-(1 / 2 + 1 / (n : ℝ)))) 2, ← Real.rpow_mul hV_pos.le,
        ← Real.rpow_natCast (V ^ (1 / (n : ℝ))) 2, ← Real.rpow_mul hV_pos.le,
        show -(1 / 2 + 1 / (n : ℝ)) * ((2 : ℕ) : ℝ) = -(1 + (1 / (n : ℝ)) * ((2 : ℕ) : ℝ)) by
          push_cast; ring,
        Real.rpow_neg hV_pos.le, Real.rpow_add hV_pos, Real.rpow_one, mul_inv, ← div_eq_mul_inv]
    change V⁻¹ * ((Q ^ (1 / (2 * (n : ℝ))) /
      (V ^ (1 / (n : ℝ)) * √(∫ x in K, (x i₀) ^ 2))) ^ 2 * ∫ x in K, (x i₀) ^ 2) = R ^ 2
    rw [hcancel, show R = V ^ (-(1 / 2 + 1 / (n : ℝ))) * Q ^ (1 / (2 * (n : ℝ))) from rfl,
      mul_pow, hV_rpow]
    ring
  have hR_nn : 0 ≤ R := mul_nonneg (Real.rpow_nonneg hV_pos.le _) (Real.rpow_nonneg hQ_pos.le _)
  nlinarith [isotropicConstant_nonneg K, sq_nonneg (isotropicConstant K - R)]

/-- **Uniqueness characterization of positive diagonal isotropization**: for `n ≥ 1`, an
unconditional full-dimensional convex body `K ⊆ EuclideanSpace ℝ (Fin n)`, and any positive
diagonal vector `c : Fin n → ℝ`, the diagonal image `diagLinearEquiv c _ '' K` is isotropic if and
only if `c = isotropicDiagScale K`. -/
theorem IsUnconditional.eq_isotropicDiagScale_of_isIsotropic {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) (hunc : IsUnconditional K)
    (c : Fin n → ℝ) (hc : ∀ i, 0 < c i) :
    IsIsotropic (EuclideanSpace.diagLinearEquiv c (fun i ↦ (hc i).ne') '' K) ↔
      c = isotropicDiagScale K := by
  refine ⟨fun hiso ↦ funext fun i ↦ ?_, ?_⟩
  · have heq := (sq_mul_coord_sq_of_isIsotropic hK hc hiso i).trans
      (sq_mul_coord_sq_of_isIsotropic hK (hunc.isotropicDiagScale_pos hK)
        (hunc.isotropicDiagScale_spec hn hK).2.2 i).symm
    have hsq : (c i) ^ 2 = (isotropicDiagScale K i) ^ 2 :=
      mul_right_cancel₀ (hunc.setIntegral_coord_sq_pos hK i).ne'
        (mul_left_cancel₀ (inv_pos.mpr hK.volumeReal_pos).ne' heq)
    nlinarith [hc i, hunc.isotropicDiagScale_pos hK i, sq_nonneg (c i - isotropicDiagScale K i)]
  · rintro rfl; exact (hunc.isotropicDiagScale_spec hn hK).2.2

/-- **Existence and uniqueness of positive diagonal isotropization**: for `n ≥ 1`, every
unconditional full-dimensional convex body `K ⊆ EuclideanSpace ℝ (Fin n)` admits a unique strictly
positive diagonal scaling vector `c : Fin n → ℝ` placing `K` into isotropic position. -/
theorem IsUnconditional.existsUnique_diagLinearEquiv_isIsotropic {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) (hunc : IsUnconditional K) :
    ∃! c : Fin n → ℝ, ∃ hc : ∀ i, 0 < c i,
      IsIsotropic (EuclideanSpace.diagLinearEquiv c (fun i ↦ (hc i).ne') '' K) :=
  ⟨isotropicDiagScale K,
    ⟨hunc.isotropicDiagScale_pos hK, (hunc.isotropicDiagScale_spec hn hK).2.2⟩,
    fun c ⟨hc, hiso⟩ ↦ (hunc.eq_isotropicDiagScale_of_isIsotropic hn hK c hc).mp hiso⟩

/-- **Positive diagonal rescaling into isotropic position**: for `n ≥ 1`, every unconditional
full-dimensional convex body `K ⊆ EuclideanSpace ℝ (Fin n)` admits a strictly positive diagonal
scaling vector `c : Fin n → ℝ` whose diagonal linear image is an unconditional isotropic convex
body. -/
theorem IsUnconditional.exists_diagLinearEquiv_isIsotropic {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsConvexBody K) (hunc : IsUnconditional K) :
    ∃ (c : Fin n → ℝ) (hc : ∀ i, 0 < c i),
      IsUnconditional (EuclideanSpace.diagLinearEquiv c (fun i ↦ (hc i).ne') '' K) ∧
      IsConvexBody (EuclideanSpace.diagLinearEquiv c (fun i ↦ (hc i).ne') '' K) ∧
      IsIsotropic (EuclideanSpace.diagLinearEquiv c (fun i ↦ (hc i).ne') '' K) :=
  ⟨isotropicDiagScale K, hunc.isotropicDiagScale_pos hK, hunc.isotropicDiagScale_spec hn hK⟩

/-! ### 5. Positive and Negative Benchmark Witnesses -/

/-- The symmetric unit cube `[-1, 1]^n` (`Convex.symmUnitCube n`) is unconditional for every `n`. -/
theorem isUnconditional_symmUnitCube (n : ℕ) : IsUnconditional (symmUnitCube n) := by
  intro ε x hx; rw [mem_symmUnitCube_iff] at hx ⊢
  intro i; rw [EuclideanSpace.abs_signFlip_apply]; exact hx i

/-- The unit-volume hypercube `[-1/2, 1/2]^n` in `EuclideanSpace ℝ (Fin n)`. -/
def unitHypercube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1 / 2}

/-- Definitional unfolding of `PaperLib.Convex.unitHypercube`. -/
theorem unitHypercube_def (n : ℕ) :
    unitHypercube n = {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1 / 2} := by rfl

@[grind =]
theorem mem_unitHypercube_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitHypercube n ↔ ∀ i, |x i| ≤ 1 / 2 := Iff.rfl

private lemma unitHypercube_eq_half_smul_symmUnitCube (n : ℕ) :
    unitHypercube n = (1 / 2 : ℝ) • symmUnitCube n := by
  ext x; simp only [mem_unitHypercube_iff, mem_smul_set, mem_symmUnitCube_iff]
  refine ⟨fun hx ↦ ⟨(2 : ℝ) • x, fun i ↦ ?_, by ext i; simp⟩, fun ⟨y, hy, hxy⟩ i ↦ ?_⟩
  · rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hx i]
  · rw [← hxy, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [hy i]

/-- Positive witness: `{x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1 / 2}` is unconditional. -/
theorem isUnconditional_unitHypercube (n : ℕ) :
    IsUnconditional {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1 / 2} :=
  fun ε x hx i ↦ (EuclideanSpace.abs_signFlip_apply ε x i).trans_le (hx i)

/-- Positive witness: `{x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1 / 2}` is a full-dimensional
convex body for every `n`. -/
theorem isConvexBody_unitHypercube (n : ℕ) :
    IsConvexBody {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1 / 2} := by
  rw [← unitHypercube_def, unitHypercube_eq_half_smul_symmUnitCube]
  exact (isConvexBody_symmUnitCube n).smul (by norm_num)

private lemma setIntegral_unitHypercube_coord_sq {n : ℕ} (i : Fin n) :
    ∫ x in {x : EuclideanSpace ℝ (Fin n) | ∀ j, |x j| ≤ 1 / 2}, (x i) ^ 2 = 1 / 12 := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {x | ∀ j, |x j| ≤ 1 / 2}
  have hSm : MeasurableSet S := (isConvexBody_unitHypercube n).measurableSet
  rw [← integral_indicator hSm,
    ← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
      (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding]
  let g : Fin n → ℝ → ℝ := fun j t ↦
    (Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun u ↦ if j = i then u ^ 2 else 1) t
  have hcomp (y : Fin n → ℝ) :
      S.indicator (fun x : EuclideanSpace ℝ (Fin n) ↦ (x i) ^ 2) (WithLp.toLp 2 y) =
        ∏ j : Fin n, g j (y j) := by
    by_cases hy : ∀ j : Fin n, |y j| ≤ 1 / 2
    · rw [indicator_of_mem (show WithLp.toLp 2 y ∈ S from fun j ↦ hy j)]
      have hg_mem (j : Fin n) : g j (y j) = if j = i then (y j) ^ 2 else 1 :=
        let ⟨hlo, hhi⟩ := abs_le.mp (hy j)
        indicator_of_mem (Set.mem_Icc.mpr ⟨by linarith, hhi⟩) _
      simp_rw [hg_mem]; simp
    · rw [indicator_of_notMem (show WithLp.toLp 2 y ∉ S from hy)]
      push Not at hy; obtain ⟨j₀, hj₀⟩ := hy
      have hj₀_not : y j₀ ∉ Icc (-1 / 2 : ℝ) (1 / 2) := fun hmem ↦
        let ⟨hlo, hhi⟩ := Set.mem_Icc.mp hmem; hj₀.not_ge (abs_le.mpr ⟨by linarith, hhi⟩)
      exact (Finset.prod_eq_zero (Finset.mem_univ j₀) (indicator_of_notMem hj₀_not _)).symm
  simp_rw [hcomp]; rw [integral_fintype_prod_volume_eq_prod]
  have hfac_ne (j : Fin n) (hji : j ≠ i) : ∫ t : ℝ, g j t = 1 := by
    rw [show g j = (Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ)) by ext t; simp [g, hji],
      integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Real.volume_real_Icc_of_le (by norm_num)]; norm_num
  have hfac_eq : ∫ t : ℝ, g i t = 1 / 12 := by
    rw [show g i = (Icc (-1 / 2 : ℝ) (1 / 2)).indicator (fun u : ℝ ↦ u ^ 2) by ext t; simp [g],
      integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2), integral_pow]
    norm_num
  rw [Finset.prod_eq_single i (fun j _ hji ↦ hfac_ne j hji)
    (fun hi ↦ (hi (Finset.mem_univ i)).elim), hfac_eq]

/-- Positive witness: `{x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1 / 2}` is isotropic for every
`n` (with isotropic constant `1 / (2 * √3)` when `n ≥ 1`). -/
theorem isIsotropic_unitHypercube (n : ℕ) :
    IsIsotropic {x : EuclideanSpace ℝ (Fin n) | ∀ i, |x i| ≤ 1 / 2} := by
  rw [(isUnconditional_unitHypercube n).isIsotropic_iff_coord_sq
    (isConvexBody_unitHypercube n).isCompact]
  refine ⟨?_, 1 / (2 * Real.sqrt 3), by positivity, fun i ↦ ?_⟩
  · rw [← unitHypercube_def, unitHypercube_eq_half_smul_symmUnitCube,
      volumeReal_smul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), volumeReal_symmUnitCube,
      finrank_euclideanSpace_fin, ← mul_pow]; norm_num
  · rw [setIntegral_unitHypercube_coord_sq i, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num

end PaperLib.Convex

end
