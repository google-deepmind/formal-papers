module

public import PaperLib.Dynamics.Billiard.CollisionDifferential

/-!
# Planar Orthogonal Reflection, Angle Bisector Laws, and Unified Complex Reflection Law

This module develops explicit polynomial and normalized planar orthogonal reflections on
`ℝ × ℝ`, exterior and interior angle bisector reflection laws, unoriented real line symmetry,
their algebraic unification under complexification `ℝ × ℝ → ℂ × ℂ`, terminal-vertex closing of
exterior reflections into interior reflections, and horizontal mirror reflection witnesses,
following Glutsyuk and Plakhov:

- **Planar orthogonal reflections**:
  unnormalized polynomial reflection `Dynamics.planarReflVec` ($R_\tau(v) =
  2\langle v, \tau\rangle \tau - \|\tau\|^2 v$) and normalized orthogonal reflection
  `Dynamics.planarNormRefl` ($\sigma_\tau(v) = \|\tau\|^{-2} R_\tau(v)$), bundled linear maps and
  involutive linear equivalences (`Dynamics.planarReflLinearMap`,
  `Dynamics.planarNormReflLinearMap`, `Dynamics.planarNormReflLinearEquiv`), norm-scaling and
  involution identities (`Dynamics.planarNormSq_planarReflVec`,
  `Dynamics.planarReflVec_planarReflVec`, `Dynamics.planarNormSq_planarNormRefl`,
  `Dynamics.planarNorm_planarNormRefl`, `Dynamics.planarNormRefl_planarNormRefl`).
- **Exterior vs. interior angle bisectors and unoriented line symmetry
**: `Dynamics.SatisfiesExteriorBisector`,
  `Dynamics.SatisfiesInteriorBisector`, and `Dynamics.SatisfiesUnorientedLineSymmetry`, mutual
  exclusivity `Dynamics.not_satisfiesExteriorBisector_and_satisfiesInteriorBisector`, and exact
  equivalence `Dynamics.satisfiesUnorientedLineSymmetry_iff_exterior_or_interior`.
- **Complexification identity**: real-to-complex
  embedding `Dynamics.planarComplexify`, complex quadratic form `Dynamics.complexQuadForm`,
  complex $2 \times 2$ determinant `Dynamics.complexDet2`, complex polynomial reflection
  `Dynamics.complexReflVec`, complex non-isotropic line symmetry
  `Dynamics.SatisfiesComplexLineSymmetry`, and exact equivalence
  `Dynamics.satisfiesUnorientedLineSymmetry_iff_complexLineSymmetry`.
- **Terminal-vertex closing**: conversion of
  exterior angle bisector reflection into interior angle bisector reflection upon reversing an
  incoming or outgoing ray direction by $-c v$ ($c > 0$)
  (`Dynamics.satisfiesInteriorBisector_of_exterior_left_neg_smul`,
  `Dynamics.satisfiesInteriorBisector_of_exterior_right_neg_smul`).
- **Horizontal mirror reflection witnesses
**: explicit separation of exterior,
  interior, unoriented real, and complex line symmetry on `ℝ × ℝ` and `ℂ × ℂ`.

## Main declarations

- `Dynamics.planarReflVec`, `Dynamics.planarReflLinearMap`, `Dynamics.planarNormRefl`,
  `Dynamics.planarNormReflLinearMap`, `Dynamics.planarNormReflLinearEquiv`: unnormalized and
  normalized planar orthogonal reflections across $\tau \in \mathbb{R}^2$.
- `Dynamics.planarNormSq_planarReflVec`, `Dynamics.planarReflVec_planarReflVec`,
  `Dynamics.planarNormSq_planarNormRefl`, `Dynamics.planarNorm_planarNormRefl`,
  `Dynamics.planarNormRefl_planarNormRefl`: norm-preservation and involutive identities.
- `Dynamics.SatisfiesExteriorBisector`, `Dynamics.SatisfiesInteriorBisector`,
  `Dynamics.SatisfiesUnorientedLineSymmetry`,
  `Dynamics.not_satisfiesExteriorBisector_and_satisfiesInteriorBisector`,
  `Dynamics.satisfiesUnorientedLineSymmetry_iff_exterior_or_interior`: exterior and interior angle
  bisector laws, mutual exclusivity, and unification via vanishing determinant.
- `Dynamics.planarComplexify`, `Dynamics.complexQuadForm`, `Dynamics.complexDet2`,
  `Dynamics.complexReflVec`, `Dynamics.SatisfiesComplexLineSymmetry`,
  `Dynamics.satisfiesUnorientedLineSymmetry_iff_complexLineSymmetry`: complexified planar
  reflection primitives and equivalence between unoriented real and complex non-isotropic line
  symmetry.
- `Dynamics.satisfiesInteriorBisector_of_exterior_left_neg_smul`,
  `Dynamics.satisfiesInteriorBisector_of_exterior_right_neg_smul`: terminal-vertex closing laws.

## References

* Grigoriy Yakovlev, *Mathematical Billiards*, arXiv:2608.07603 (2026) (source licensed under
  CC0 1.0).
-/

@[expose] public section

namespace Dynamics

/-! ### Planar orthogonal reflection -/

section PlanarOrthogonalReflection

/-- Unnormalized polynomial planar reflection $R_\tau(v) = 2\langle v, \tau \rangle \tau -
\|\tau\|^2 v$ of $v \in \mathbb{R}^2$ across the line spanned by $\tau \in \mathbb{R}^2$. -/
def planarReflVec (τ v : ℝ × ℝ) : ℝ × ℝ :=
  (2 * planarDot v τ) • τ - planarNormSq τ • v

/-- Definitional formula for `Dynamics.planarReflVec`. -/
lemma planarReflVec_def (τ v : ℝ × ℝ) :
    planarReflVec τ v = (2 * planarDot v τ) • τ - planarNormSq τ • v := rfl

/-- First coordinate of `Dynamics.planarReflVec`. -/
@[simp, grind =]
lemma planarReflVec_fst (τ v : ℝ × ℝ) :
    (planarReflVec τ v).1 = 2 * planarDot v τ * τ.1 - planarNormSq τ * v.1 := rfl

/-- Second coordinate of `Dynamics.planarReflVec`. -/
@[simp, grind =]
lemma planarReflVec_snd (τ v : ℝ × ℝ) :
    (planarReflVec τ v).2 = 2 * planarDot v τ * τ.2 - planarNormSq τ * v.2 := rfl

/-- Unnormalized reflection across the zero vector vanishes. -/
@[simp, grind =]
lemma planarReflVec_zero_left (v : ℝ × ℝ) : planarReflVec 0 v = 0 := by
  ext <;> simp

/-- Unnormalized reflection maps the zero vector to zero. -/
@[simp, grind =]
lemma planarReflVec_zero_right (τ : ℝ × ℝ) : planarReflVec τ 0 = 0 := by
  ext <;> simp

/-- Additivity of `Dynamics.planarReflVec` in its second argument. -/
lemma planarReflVec_add (τ u v : ℝ × ℝ) :
    planarReflVec τ (u + v) = planarReflVec τ u + planarReflVec τ v := by
  ext <;> simp only [planarReflVec_fst, planarReflVec_snd, Prod.fst_add, Prod.snd_add,
    planarDot_apply, planarNormSq_apply] <;> ring

/-- Scalar homogeneity of `Dynamics.planarReflVec` in its second argument. -/
lemma planarReflVec_smul (τ : ℝ × ℝ) (c : ℝ) (v : ℝ × ℝ) :
    planarReflVec τ (c • v) = c • planarReflVec τ v := by
  ext <;> simp only [planarReflVec_fst, planarReflVec_snd, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, planarDot_apply, planarNormSq_apply] <;> ring

/-- Negation equivariance of `Dynamics.planarReflVec` in its second argument. -/
lemma planarReflVec_neg (τ v : ℝ × ℝ) :
    planarReflVec τ (-v) = -planarReflVec τ v := by
  ext <;> simp only [planarReflVec_fst, planarReflVec_snd, Prod.fst_neg, Prod.snd_neg,
    planarDot_apply, planarNormSq_apply] <;> ring

/-- `Dynamics.planarReflVec` is invariant under negating the spanning tangent vector $\tau$. -/
lemma planarReflVec_neg_left (τ v : ℝ × ℝ) :
    planarReflVec (-τ) v = planarReflVec τ v := by
  ext <;> simp only [planarReflVec_fst, planarReflVec_snd, Prod.fst_neg, Prod.snd_neg,
    planarDot_apply, planarNormSq_apply] <;> ring

/-- Action of `Dynamics.planarReflVec` on its own spanning vector:
$R_\tau(\tau) = \|\tau\|^2\tau$. -/
lemma planarReflVec_self (τ : ℝ × ℝ) :
    planarReflVec τ τ = planarNormSq τ • τ := by
  ext <;> simp only [planarReflVec_fst, planarReflVec_snd, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, planarDot_apply, planarNormSq_apply] <;> ring

/-- Unnormalized planar reflection `Dynamics.planarReflVec` bundled as an $\mathbb{R}$-linear
endomorphism of $\mathbb{R} \times \mathbb{R}$. -/
def planarReflLinearMap (τ : ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ where
  toFun := planarReflVec τ
  map_add' := planarReflVec_add τ
  map_smul' := planarReflVec_smul τ

/-- Evaluation formula for `Dynamics.planarReflLinearMap`. -/
@[simp, grind =]
lemma planarReflLinearMap_apply (τ v : ℝ × ℝ) :
    planarReflLinearMap τ v = planarReflVec τ v := rfl

/-- Inner-product scaling identity for `Dynamics.planarReflVec`:
$\langle R_\tau(u), R_\tau(v) \rangle = \|\tau\|^4 \langle u, v \rangle$. -/
theorem planarDot_planarReflVec (τ u v : ℝ × ℝ) :
    planarDot (planarReflVec τ u) (planarReflVec τ v) =
      planarNormSq τ ^ 2 * planarDot u v := by
  simp only [planarDot_apply, planarReflVec_fst, planarReflVec_snd, planarNormSq_apply]
  ring

/-- Squared Euclidean norm scaling identity for `Dynamics.planarReflVec`:
$\|R_\tau(v)\|^2 = \|\tau\|^4 \|v\|^2$. -/
theorem planarNormSq_planarReflVec (τ v : ℝ × ℝ) :
    planarNormSq (planarReflVec τ v) = planarNormSq τ ^ 2 * planarNormSq v := by
  simp only [planarNormSq_apply, planarReflVec_fst, planarReflVec_snd, planarDot_apply]
  ring

/-- Euclidean norm scaling identity for `Dynamics.planarReflVec`:
$\|R_\tau(v)\|_2 = \|\tau\|^2 \|v\|_2$. -/
theorem planarNorm_planarReflVec (τ v : ℝ × ℝ) :
    planarNorm (planarReflVec τ v) = planarNormSq τ * planarNorm v := by
  rw [planarNorm_apply, ← planarNormSq_apply, planarNormSq_planarReflVec,
    Real.sqrt_mul (sq_nonneg (planarNormSq τ)),
    Real.sqrt_sq (planarNormSq_nonneg τ), planarNorm_apply, planarNormSq_apply v]

/-- Orientation-reversing determinant scaling identity for `Dynamics.planarReflVec`:
$\det_2(R_\tau(u), R_\tau(v)) = -\|\tau\|^4 \det_2(u, v)$. -/
theorem planarDet_planarReflVec (τ u v : ℝ × ℝ) :
    planarDet (planarReflVec τ u) (planarReflVec τ v) =
      -planarNormSq τ ^ 2 * planarDet u v := by
  simp only [planarDet_apply, planarReflVec_fst, planarReflVec_snd, planarDot_apply,
    planarNormSq_apply]
  ring

/-- Involutive scaling identity for `Dynamics.planarReflVec`:
$R_\tau(R_\tau(v)) = \|\tau\|^4 v$. -/
theorem planarReflVec_planarReflVec (τ v : ℝ × ℝ) :
    planarReflVec τ (planarReflVec τ v) = (planarNormSq τ ^ 2) • v := by
  ext <;> simp only [planarReflVec_fst, planarReflVec_snd, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, planarDot_apply, planarNormSq_apply] <;> ring

/-- For nonzero $\tau$, `Dynamics.planarReflVec` vanishes if and only if its input vector is
zero. -/
lemma planarReflVec_eq_zero_iff {τ v : ℝ × ℝ} (hτ : τ ≠ 0) :
    planarReflVec τ v = 0 ↔ v = 0 := by
  rw [← planarNormSq_eq_zero_iff, planarNormSq_planarReflVec, mul_eq_zero, sq_eq_zero_iff,
    planarNormSq_eq_zero_iff, planarNormSq_eq_zero_iff, or_iff_right hτ]

/-- For nonzero $\tau$ and $v$, `Dynamics.planarReflVec` is nonzero. -/
lemma planarReflVec_ne_zero {τ v : ℝ × ℝ} (hτ : τ ≠ 0) (hv : v ≠ 0) :
    planarReflVec τ v ≠ 0 :=
  (planarReflVec_eq_zero_iff hτ).not.mpr hv

/-- Normalized orthogonal planar reflection $\sigma_\tau(v) = \|\tau\|^{-2} R_\tau(v)$ across the
line spanned by $\tau \in \mathbb{R}^2$. -/
noncomputable def planarNormRefl (τ v : ℝ × ℝ) : ℝ × ℝ :=
  (planarNormSq τ)⁻¹ • planarReflVec τ v

/-- Definitional formula for `Dynamics.planarNormRefl`. -/
lemma planarNormRefl_def (τ v : ℝ × ℝ) :
    planarNormRefl τ v = (planarNormSq τ)⁻¹ • planarReflVec τ v := rfl

/-- First coordinate of `Dynamics.planarNormRefl`. -/
@[simp, grind =]
lemma planarNormRefl_fst (τ v : ℝ × ℝ) :
    (planarNormRefl τ v).1 = (planarNormSq τ)⁻¹ * (planarReflVec τ v).1 := rfl

/-- Second coordinate of `Dynamics.planarNormRefl`. -/
@[simp, grind =]
lemma planarNormRefl_snd (τ v : ℝ × ℝ) :
    (planarNormRefl τ v).2 = (planarNormSq τ)⁻¹ * (planarReflVec τ v).2 := rfl

/-- Normalized reflection across the zero vector vanishes. -/
@[simp, grind =]
lemma planarNormRefl_zero_left (v : ℝ × ℝ) : planarNormRefl 0 v = 0 := by
  ext <;> simp

/-- Normalized reflection maps the zero vector to zero. -/
@[simp, grind =]
lemma planarNormRefl_zero_right (τ : ℝ × ℝ) : planarNormRefl τ 0 = 0 := by
  ext <;> simp

/-- Additivity of `Dynamics.planarNormRefl` in its second argument. -/
lemma planarNormRefl_add (τ u v : ℝ × ℝ) :
    planarNormRefl τ (u + v) = planarNormRefl τ u + planarNormRefl τ v := by
  rw [planarNormRefl_def, planarNormRefl_def, planarNormRefl_def, planarReflVec_add, smul_add]

/-- Scalar homogeneity of `Dynamics.planarNormRefl` in its second argument. -/
lemma planarNormRefl_smul (τ : ℝ × ℝ) (c : ℝ) (v : ℝ × ℝ) :
    planarNormRefl τ (c • v) = c • planarNormRefl τ v := by
  rw [planarNormRefl_def, planarNormRefl_def, planarReflVec_smul, smul_comm]

/-- Negation equivariance of `Dynamics.planarNormRefl` in its second argument. -/
lemma planarNormRefl_neg (τ v : ℝ × ℝ) :
    planarNormRefl τ (-v) = -planarNormRefl τ v := by
  rw [planarNormRefl_def, planarNormRefl_def, planarReflVec_neg, smul_neg]

/-- `Dynamics.planarNormRefl` is invariant under negating the spanning tangent vector $\tau$. -/
lemma planarNormRefl_neg_left (τ v : ℝ × ℝ) :
    planarNormRefl (-τ) v = planarNormRefl τ v := by
  rw [planarNormRefl_def, planarNormRefl_def, planarNormSq_neg, planarReflVec_neg_left]

/-- Normalized planar reflection fixes its nonzero spanning tangent vector $\tau \ne 0$. -/
theorem planarNormRefl_self {τ : ℝ × ℝ} (hτ : τ ≠ 0) :
    planarNormRefl τ τ = τ := by
  have hsq : planarNormSq τ ≠ 0 := planarNormSq_eq_zero_iff.not.mpr hτ
  rw [planarNormRefl_def, planarReflVec_self, smul_smul, inv_mul_cancel₀ hsq, one_smul]

/-- For every nonzero $\tau \in \mathbb{R}^2$, `Dynamics.planarNormRefl` preserves the squared
Euclidean norm: $\|\sigma_\tau(v)\|^2 = \|v\|^2$. -/
theorem planarNormSq_planarNormRefl {τ : ℝ × ℝ} (hτ : τ ≠ 0) (v : ℝ × ℝ) :
    planarNormSq (planarNormRefl τ v) = planarNormSq v := by
  have hsq : planarNormSq τ ≠ 0 := planarNormSq_eq_zero_iff.not.mpr hτ
  have hsmul : ∀ (a : ℝ) (w : ℝ × ℝ), planarNormSq (a • w) = a ^ 2 * planarNormSq w := by
    intro a w
    simp only [planarNormSq_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [planarNormRefl_def, hsmul, planarNormSq_planarReflVec, ← mul_assoc, inv_pow,
    inv_mul_cancel₀ (pow_ne_zero 2 hsq), one_mul]

/-- For every nonzero $\tau \in \mathbb{R}^2$, `Dynamics.planarNormRefl` preserves the Euclidean
norm: $\|\sigma_\tau(v)\|_2 = \|v\|_2$. -/
theorem planarNorm_planarNormRefl {τ : ℝ × ℝ} (hτ : τ ≠ 0) (v : ℝ × ℝ) :
    planarNorm (planarNormRefl τ v) = planarNorm v := by
  have h := planarNormSq_planarNormRefl hτ v
  rw [planarNorm_apply, planarNorm_apply, ← planarNormSq_apply, ← planarNormSq_apply, h]

/-- For every nonzero $\tau \in \mathbb{R}^2$, `Dynamics.planarNormRefl` is an involution:
$\sigma_\tau(\sigma_\tau(v)) = v$. -/
@[simp]
theorem planarNormRefl_planarNormRefl {τ : ℝ × ℝ} (hτ : τ ≠ 0) (v : ℝ × ℝ) :
    planarNormRefl τ (planarNormRefl τ v) = v := by
  have hsq : planarNormSq τ ≠ 0 := planarNormSq_eq_zero_iff.not.mpr hτ
  rw [planarNormRefl_def τ v, planarNormRefl_smul, planarNormRefl_def,
    planarReflVec_planarReflVec, smul_smul, smul_smul]
  have hmul : (planarNormSq τ)⁻¹ * (planarNormSq τ)⁻¹ * planarNormSq τ ^ 2 = 1 := by
    field_simp [hsq]
  rw [hmul, one_smul]

/-- Normalized planar reflection `Dynamics.planarNormRefl` bundled as an $\mathbb{R}$-linear
endomorphism of $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def planarNormReflLinearMap (τ : ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ where
  toFun := planarNormRefl τ
  map_add' := planarNormRefl_add τ
  map_smul' := planarNormRefl_smul τ

/-- Evaluation formula for `Dynamics.planarNormReflLinearMap`. -/
@[simp, grind =]
lemma planarNormReflLinearMap_apply (τ v : ℝ × ℝ) :
    planarNormReflLinearMap τ v = planarNormRefl τ v := rfl

/-- Normalized planar reflection bundled as a self-inverse $\mathbb{R}$-linear equivalence on
$\mathbb{R} \times \mathbb{R}$ whenever $\tau \ne 0$. -/
noncomputable def planarNormReflLinearEquiv {τ : ℝ × ℝ} (hτ : τ ≠ 0) :
    (ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ where
  toLinearMap := planarNormReflLinearMap τ
  invFun := planarNormRefl τ
  left_inv := planarNormRefl_planarNormRefl hτ
  right_inv := planarNormRefl_planarNormRefl hτ

/-- Forward evaluation formula for `Dynamics.planarNormReflLinearEquiv`. -/
@[simp, grind =]
lemma planarNormReflLinearEquiv_apply {τ : ℝ × ℝ} (hτ : τ ≠ 0) (v : ℝ × ℝ) :
    planarNormReflLinearEquiv hτ v = planarNormRefl τ v := rfl

/-- Inverse evaluation formula for `Dynamics.planarNormReflLinearEquiv`. -/
@[simp, grind =]
lemma planarNormReflLinearEquiv_symm_apply {τ : ℝ × ℝ} (hτ : τ ≠ 0) (v : ℝ × ℝ) :
    (planarNormReflLinearEquiv hτ).symm v = planarNormRefl τ v := rfl

end PlanarOrthogonalReflection

/-! ### Exterior and interior angle bisector laws and unoriented real line symmetry -/

section AngleBisectorUnification

/-- Exterior angle bisector reflection law across $\tau \in \mathbb{R}^2$: $\tau, u_1, u_2 \ne 0$
and $\|u_2\|_2 R_\tau(u_1) = (\|\tau\|^2 \|u_1\|_2) u_2$, i.e. the normalized reflected direction
$\sigma_\tau(u_1) / \|u_1\|_2$ coincides with $+u_2 / \|u_2\|_2$. -/
def SatisfiesExteriorBisector (τ u₁ u₂ : ℝ × ℝ) : Prop :=
  τ ≠ 0 ∧ u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
    planarNorm u₂ • planarReflVec τ u₁ = (planarNormSq τ * planarNorm u₁) • u₂

/-- Definitional expansion of `Dynamics.SatisfiesExteriorBisector`. -/
lemma satisfiesExteriorBisector_def (τ u₁ u₂ : ℝ × ℝ) :
    SatisfiesExteriorBisector τ u₁ u₂ =
      (τ ≠ 0 ∧ u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
        planarNorm u₂ • planarReflVec τ u₁ = (planarNormSq τ * planarNorm u₁) • u₂) := rfl

/-- Characterization of `Dynamics.SatisfiesExteriorBisector`. -/
@[simp, grind =]
lemma satisfiesExteriorBisector_iff {τ u₁ u₂ : ℝ × ℝ} :
    SatisfiesExteriorBisector τ u₁ u₂ ↔
      τ ≠ 0 ∧ u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
        planarNorm u₂ • planarReflVec τ u₁ = (planarNormSq τ * planarNorm u₁) • u₂ := Iff.rfl

/-- Characterization of `Dynamics.SatisfiesExteriorBisector` in terms of the normalized reflection
`Dynamics.planarNormRefl`. -/
lemma satisfiesExteriorBisector_iff_planarNormRefl {τ u₁ u₂ : ℝ × ℝ} :
    SatisfiesExteriorBisector τ u₁ u₂ ↔
      τ ≠ 0 ∧ u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
        planarNorm u₂ • planarNormRefl τ u₁ = planarNorm u₁ • u₂ := by
  rw [satisfiesExteriorBisector_iff]
  refine and_congr_right fun hτ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hsq : planarNormSq τ ≠ 0 := planarNormSq_eq_zero_iff.not.mpr hτ
  rw [planarNormRefl_def, smul_comm]
  constructor
  · intro h
    rw [h, smul_smul, inv_mul_cancel_left₀ hsq]
  · intro h
    have h' := congrArg (fun w : ℝ × ℝ ↦ planarNormSq τ • w) h
    rwa [smul_smul, mul_inv_cancel₀ hsq, one_smul, smul_smul] at h'

/-- Interior angle bisector reflection law across $\tau \in \mathbb{R}^2$: $\tau, u_1, u_2 \ne 0$
and $\|u_2\|_2 R_\tau(u_1) = -(\|\tau\|^2 \|u_1\|_2) u_2$, i.e. the normalized reflected direction
$\sigma_\tau(u_1) / \|u_1\|_2$ coincides with $-u_2 / \|u_2\|_2$. -/
def SatisfiesInteriorBisector (τ u₁ u₂ : ℝ × ℝ) : Prop :=
  τ ≠ 0 ∧ u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
    planarNorm u₂ • planarReflVec τ u₁ = -(planarNormSq τ * planarNorm u₁) • u₂

/-- Definitional expansion of `Dynamics.SatisfiesInteriorBisector`. -/
lemma satisfiesInteriorBisector_def (τ u₁ u₂ : ℝ × ℝ) :
    SatisfiesInteriorBisector τ u₁ u₂ =
      (τ ≠ 0 ∧ u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
        planarNorm u₂ • planarReflVec τ u₁ = -(planarNormSq τ * planarNorm u₁) • u₂) := rfl

/-- Characterization of `Dynamics.SatisfiesInteriorBisector`. -/
@[simp, grind =]
lemma satisfiesInteriorBisector_iff {τ u₁ u₂ : ℝ × ℝ} :
    SatisfiesInteriorBisector τ u₁ u₂ ↔
      τ ≠ 0 ∧ u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
        planarNorm u₂ • planarReflVec τ u₁ = -(planarNormSq τ * planarNorm u₁) • u₂ := Iff.rfl

/-- Characterization of `Dynamics.SatisfiesInteriorBisector` in terms of the normalized reflection
`Dynamics.planarNormRefl`. -/
lemma satisfiesInteriorBisector_iff_planarNormRefl {τ u₁ u₂ : ℝ × ℝ} :
    SatisfiesInteriorBisector τ u₁ u₂ ↔
      τ ≠ 0 ∧ u₁ ≠ 0 ∧ u₂ ≠ 0 ∧
        planarNorm u₂ • planarNormRefl τ u₁ = (-planarNorm u₁) • u₂ := by
  rw [satisfiesInteriorBisector_iff]
  refine and_congr_right fun hτ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hsq : planarNormSq τ ≠ 0 := planarNormSq_eq_zero_iff.not.mpr hτ
  rw [planarNormRefl_def, smul_comm]
  constructor
  · intro h
    rw [h, smul_smul]
    have hmul : (planarNormSq τ)⁻¹ * -(planarNormSq τ * planarNorm u₁) = -planarNorm u₁ := by
      field_simp [hsq]
    rw [hmul]
  · intro h
    have h' := congrArg (fun w : ℝ × ℝ ↦ planarNormSq τ • w) h
    rw [smul_smul, mul_inv_cancel₀ hsq, one_smul, smul_smul, mul_neg] at h'
    exact h'

/-- Reversing the outgoing vector $u_2 \mapsto -u_2$ interchanges the interior and exterior angle
bisector laws. -/
lemma satisfiesInteriorBisector_iff_exterior_neg_right {τ u₁ u₂ : ℝ × ℝ} :
    SatisfiesInteriorBisector τ u₁ u₂ ↔ SatisfiesExteriorBisector τ u₁ (-u₂) := by
  simp only [satisfiesInteriorBisector_iff, satisfiesExteriorBisector_iff, neg_ne_zero,
    planarNorm_neg, smul_neg, neg_smul]

/-- Reversing the incoming vector $u_1 \mapsto -u_1$ interchanges the interior and exterior angle
bisector laws. -/
lemma satisfiesInteriorBisector_iff_exterior_neg_left {τ u₁ u₂ : ℝ × ℝ} :
    SatisfiesInteriorBisector τ u₁ u₂ ↔ SatisfiesExteriorBisector τ (-u₁) u₂ := by
  simp only [satisfiesInteriorBisector_iff, satisfiesExteriorBisector_iff, neg_ne_zero,
    planarNorm_neg, planarReflVec_neg, smul_neg, neg_smul, neg_eq_iff_eq_neg]

/-- Unoriented real line symmetry across $\tau \in \mathbb{R}^2$: $\tau, u_1, u_2 \ne 0$ and the
reflected vector $R_\tau(u_1)$ is collinear with $u_2$ ($\det_2(R_\tau(u_1), u_2) = 0$). -/
def SatisfiesUnorientedLineSymmetry (τ u₁ u₂ : ℝ × ℝ) : Prop :=
  τ ≠ 0 ∧ u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ planarDet (planarReflVec τ u₁) u₂ = 0

/-- Definitional expansion of `Dynamics.SatisfiesUnorientedLineSymmetry`. -/
lemma satisfiesUnorientedLineSymmetry_def (τ u₁ u₂ : ℝ × ℝ) :
    SatisfiesUnorientedLineSymmetry τ u₁ u₂ =
      (τ ≠ 0 ∧ u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ planarDet (planarReflVec τ u₁) u₂ = 0) := rfl

/-- Characterization of `Dynamics.SatisfiesUnorientedLineSymmetry`. -/
@[simp, grind =]
lemma satisfiesUnorientedLineSymmetry_iff {τ u₁ u₂ : ℝ × ℝ} :
    SatisfiesUnorientedLineSymmetry τ u₁ u₂ ↔
      τ ≠ 0 ∧ u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ planarDet (planarReflVec τ u₁) u₂ = 0 := Iff.rfl

/-- Exterior and interior angle bisector reflection laws across $\tau$ are mutually exclusive. -/
theorem not_satisfiesExteriorBisector_and_satisfiesInteriorBisector (τ u₁ u₂ : ℝ × ℝ) :
    ¬ (SatisfiesExteriorBisector τ u₁ u₂ ∧ SatisfiesInteriorBisector τ u₁ u₂) := by
  rintro ⟨⟨hτ, hu₁, hu₂, hext⟩, ⟨_, _, _, hint⟩⟩
  have heq : (planarNormSq τ * planarNorm u₁) • u₂ = -(planarNormSq τ * planarNorm u₁) • u₂ :=
    hext.symm.trans hint
  have hpos_τ : 0 < planarNormSq τ :=
    lt_of_le_of_ne (planarNormSq_nonneg τ) (Ne.symm (planarNormSq_eq_zero_iff.not.mpr hτ))
  have hpos_u₁ : 0 < planarNorm u₁ := planarNorm_pos_of_ne_zero hu₁
  have hc : 2 * (planarNormSq τ * planarNorm u₁) ≠ 0 := by positivity
  have hzero : (2 * (planarNormSq τ * planarNorm u₁)) • u₂ = 0 := by
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero, Prod.snd_zero]
    · have h1 := congrArg Prod.fst heq
      simp only [Prod.smul_fst, smul_eq_mul] at h1
      linarith
    · have h2 := congrArg Prod.snd heq
      simp only [Prod.smul_snd, smul_eq_mul] at h2
      linarith
  exact hu₂ ((smul_eq_zero.mp hzero).resolve_left hc)

/-- Dot-notation exclusion: exterior bisector symmetry precludes interior bisector symmetry. -/
lemma SatisfiesExteriorBisector.not_satisfiesInteriorBisector {τ u₁ u₂ : ℝ × ℝ}
    (h : SatisfiesExteriorBisector τ u₁ u₂) : ¬ SatisfiesInteriorBisector τ u₁ u₂ :=
  fun hint ↦ not_satisfiesExteriorBisector_and_satisfiesInteriorBisector τ u₁ u₂ ⟨h, hint⟩

/-- Dot-notation exclusion: interior bisector symmetry precludes exterior bisector symmetry. -/
lemma SatisfiesInteriorBisector.not_satisfiesExteriorBisector {τ u₁ u₂ : ℝ × ℝ}
    (h : SatisfiesInteriorBisector τ u₁ u₂) : ¬ SatisfiesExteriorBisector τ u₁ u₂ :=
  fun hext ↦ not_satisfiesExteriorBisector_and_satisfiesInteriorBisector τ u₁ u₂ ⟨hext, h⟩

private lemma smul_eq_planarDot_smul_of_planarDet_eq_zero {w u : ℝ × ℝ}
    (hdet : planarDet w u = 0) :
    planarNormSq u • w = planarDot w u • u := by
  simp only [planarDet_apply] at hdet
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, planarNormSq_apply,
    planarDot_apply]
  · linear_combination u.2 * hdet
  · linear_combination -u.1 * hdet

/-- Exterior angle bisector reflection implies unoriented real line symmetry. -/
lemma SatisfiesExteriorBisector.satisfiesUnorientedLineSymmetry {τ u₁ u₂ : ℝ × ℝ}
    (h : SatisfiesExteriorBisector τ u₁ u₂) : SatisfiesUnorientedLineSymmetry τ u₁ u₂ := by
  rcases h with ⟨hτ, hu₁, hu₂, hext⟩
  refine ⟨hτ, hu₁, hu₂, ?_⟩
  have hdet_smul : planarNorm u₂ * planarDet (planarReflVec τ u₁) u₂ = 0 := by
    have h1 : planarDet (planarNorm u₂ • planarReflVec τ u₁) u₂ =
        planarNorm u₂ * planarDet (planarReflVec τ u₁) u₂ := by
      simp only [planarDet_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [← h1, hext]
    simp only [planarDet_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  exact (mul_eq_zero.mp hdet_smul).resolve_left (planarNorm_pos_of_ne_zero hu₂).ne'

/-- Interior angle bisector reflection implies unoriented real line symmetry. -/
lemma SatisfiesInteriorBisector.satisfiesUnorientedLineSymmetry {τ u₁ u₂ : ℝ × ℝ}
    (h : SatisfiesInteriorBisector τ u₁ u₂) : SatisfiesUnorientedLineSymmetry τ u₁ u₂ := by
  rcases h with ⟨hτ, hu₁, hu₂, hint⟩
  refine ⟨hτ, hu₁, hu₂, ?_⟩
  have hdet_smul : planarNorm u₂ * planarDet (planarReflVec τ u₁) u₂ = 0 := by
    have h1 : planarDet (planarNorm u₂ • planarReflVec τ u₁) u₂ =
        planarNorm u₂ * planarDet (planarReflVec τ u₁) u₂ := by
      simp only [planarDet_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [← h1, hint]
    simp only [planarDet_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  exact (mul_eq_zero.mp hdet_smul).resolve_left (planarNorm_pos_of_ne_zero hu₂).ne'

/-- Unification of exterior and interior angle bisector reflection laws: unoriented real line
symmetry holds for $(\tau, u_1, u_2)$ if and only if either the exterior or the interior angle
bisector law holds. -/
theorem satisfiesUnorientedLineSymmetry_iff_exterior_or_interior {τ u₁ u₂ : ℝ × ℝ} :
    SatisfiesUnorientedLineSymmetry τ u₁ u₂ ↔
      SatisfiesExteriorBisector τ u₁ u₂ ∨ SatisfiesInteriorBisector τ u₁ u₂ := by
  refine ⟨fun ⟨hτ, hu₁, hu₂, hdet⟩ ↦ ?_,
    fun h ↦ h.elim SatisfiesExteriorBisector.satisfiesUnorientedLineSymmetry
      SatisfiesInteriorBisector.satisfiesUnorientedLineSymmetry⟩
  have hcol := smul_eq_planarDot_smul_of_planarDet_eq_zero hdet
  have hlag := planarDot_sq_add_planarDet_sq (planarReflVec τ u₁) u₂
  rw [hdet, zero_pow two_ne_zero, add_zero, planarNormSq_planarReflVec] at hlag
  have hsq_u₁ : planarNormSq u₁ = planarNorm u₁ ^ 2 := by
    rw [planarNormSq_apply, sq_planarNorm]
  have hsq_u₂ : planarNormSq u₂ = planarNorm u₂ ^ 2 := by
    rw [planarNormSq_apply, sq_planarNorm]
  have hsq_dot : planarDot (planarReflVec τ u₁) u₂ ^ 2 =
      (planarNormSq τ * planarNorm u₁ * planarNorm u₂) ^ 2 := by
    rw [hlag, hsq_u₁, hsq_u₂]
    ring
  have hnorm_u₂_ne : planarNorm u₂ ≠ 0 := (planarNorm_pos_of_ne_zero hu₂).ne'
  rw [hsq_u₂] at hcol
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_dot with hpos | hneg
  · left
    refine ⟨hτ, hu₁, hu₂, ?_⟩
    rw [hpos] at hcol
    have hcancel : planarNorm u₂ • (planarNorm u₂ • planarReflVec τ u₁) =
        planarNorm u₂ • ((planarNormSq τ * planarNorm u₁) • u₂) := by
      rw [smul_smul, smul_smul, ← sq, hcol]
      exact congrArg (fun c : ℝ ↦ c • u₂) (by ring)
    exact smul_right_injective (ℝ × ℝ) hnorm_u₂_ne hcancel
  · right
    refine ⟨hτ, hu₁, hu₂, ?_⟩
    rw [hneg] at hcol
    have hcancel : planarNorm u₂ • (planarNorm u₂ • planarReflVec τ u₁) =
        planarNorm u₂ • (-(planarNormSq τ * planarNorm u₁) • u₂) := by
      rw [smul_smul, smul_smul, ← sq, hcol]
      exact congrArg (fun c : ℝ ↦ c • u₂) (by ring)
    exact smul_right_injective (ℝ × ℝ) hnorm_u₂_ne hcancel

end AngleBisectorUnification

/-! ### Complexified planar reflection and non-isotropic line symmetry -/

section ComplexReflectionLaw

/-- Canonical real-to-complex coordinate embedding $\iota_{\mathbb{C}} : \mathbb{R}^2 \to
\mathbb{C}^2$, $(x, y) \mapsto (x, y)$. -/
def planarComplexify (u : ℝ × ℝ) : ℂ × ℂ :=
  ((u.1 : ℂ), (u.2 : ℂ))

/-- Definitional formula for `Dynamics.planarComplexify`. -/
lemma planarComplexify_def (u : ℝ × ℝ) :
    planarComplexify u = ((u.1 : ℂ), (u.2 : ℂ)) := rfl

/-- First coordinate of `Dynamics.planarComplexify`. -/
@[simp, grind =]
lemma planarComplexify_fst (u : ℝ × ℝ) : (planarComplexify u).1 = (u.1 : ℂ) := rfl

/-- Second coordinate of `Dynamics.planarComplexify`. -/
@[simp, grind =]
lemma planarComplexify_snd (u : ℝ × ℝ) : (planarComplexify u).2 = (u.2 : ℂ) := rfl

/-- `Dynamics.planarComplexify` maps `0` to `0`. -/
@[simp, grind =]
lemma planarComplexify_zero : planarComplexify 0 = 0 := by
  ext <;> simp

/-- Additivity of `Dynamics.planarComplexify`. -/
lemma planarComplexify_add (u v : ℝ × ℝ) :
    planarComplexify (u + v) = planarComplexify u + planarComplexify v := by
  ext <;> simp

/-- Negation equivariance of `Dynamics.planarComplexify`. -/
lemma planarComplexify_neg (u : ℝ × ℝ) :
    planarComplexify (-u) = -planarComplexify u := by
  ext <;> simp

/-- Real scalar equivariance of `Dynamics.planarComplexify`. -/
lemma planarComplexify_smul (c : ℝ) (u : ℝ × ℝ) :
    planarComplexify (c • u) = (c : ℂ) • planarComplexify u := by
  ext <;> simp

/-- Injectivity of the real-to-complex embedding `Dynamics.planarComplexify`. -/
lemma planarComplexify_injective : Function.Injective planarComplexify := by
  intro u v h
  rw [Prod.ext_iff] at h ⊢
  exact ⟨Complex.ofReal_injective h.1, Complex.ofReal_injective h.2⟩

/-- `Dynamics.planarComplexify` vanishes if and only if its real input vector is zero. -/
@[simp, grind =]
lemma planarComplexify_eq_zero_iff {u : ℝ × ℝ} :
    planarComplexify u = 0 ↔ u = 0 :=
  ⟨fun h ↦ planarComplexify_injective (h.trans planarComplexify_zero.symm),
    fun h ↦ h.symm ▸ planarComplexify_zero⟩

/-- Real-to-complex coordinate embedding `Dynamics.planarComplexify` bundled as an
$\mathbb{R}$-linear map. -/
def planarComplexifyLinearMap : (ℝ × ℝ) →ₗ[ℝ] ℂ × ℂ where
  toFun := planarComplexify
  map_add' := planarComplexify_add
  map_smul' c u := by ext <;> simp [Complex.real_smul]

/-- Evaluation formula for `Dynamics.planarComplexifyLinearMap`. -/
@[simp, grind =]
lemma planarComplexifyLinearMap_apply (u : ℝ × ℝ) :
    planarComplexifyLinearMap u = planarComplexify u := rfl

/-- Complex Euclidean quadratic form $Q_{\mathbb{C}}(z) = z_1^2 + z_2^2$ on $\mathbb{C}^2$. -/
def complexQuadForm (z : ℂ × ℂ) : ℂ :=
  z.1 ^ 2 + z.2 ^ 2

/-- Evaluation formula for `Dynamics.complexQuadForm`. -/
@[simp, grind =]
lemma complexQuadForm_apply (z : ℂ × ℂ) :
    complexQuadForm z = z.1 ^ 2 + z.2 ^ 2 := rfl

/-- `Dynamics.complexQuadForm` vanishes at zero. -/
lemma complexQuadForm_zero : complexQuadForm 0 = 0 := by simp

/-- Evenness of `Dynamics.complexQuadForm` under negation. -/
lemma complexQuadForm_neg (z : ℂ × ℂ) : complexQuadForm (-z) = complexQuadForm z := by simp

/-- Quadratic homogeneity of `Dynamics.complexQuadForm` under complex scalar multiplication. -/
lemma complexQuadForm_smul (c : ℂ) (z : ℂ × ℂ) :
    complexQuadForm (c • z) = c ^ 2 * complexQuadForm z := by
  simp only [complexQuadForm_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- On complexified real vectors, `Dynamics.complexQuadForm` agrees with the real squared norm
`Dynamics.planarNormSq`. -/
lemma complexQuadForm_planarComplexify (u : ℝ × ℝ) :
    complexQuadForm (planarComplexify u) = (planarNormSq u : ℂ) := by
  simp [planarNormSq_apply]

/-- Complex $2 \times 2$ determinant $\det_2^{\mathbb{C}}(z, w) = z_1 w_2 - z_2 w_1$ on
$\mathbb{C}^2$. -/
def complexDet2 (z w : ℂ × ℂ) : ℂ :=
  z.1 * w.2 - z.2 * w.1

/-- Evaluation formula for `Dynamics.complexDet2`. -/
@[simp, grind =]
lemma complexDet2_apply (z w : ℂ × ℂ) :
    complexDet2 z w = z.1 * w.2 - z.2 * w.1 := rfl

/-- Alternating property of `Dynamics.complexDet2`: $\det_2^{\mathbb{C}}(z, z) = 0$. -/
lemma complexDet2_self (z : ℂ × ℂ) : complexDet2 z z = 0 := by
  simp only [complexDet2_apply]; ring

/-- `Dynamics.complexDet2` vanishes when its first argument is zero. -/
lemma complexDet2_zero_left (w : ℂ × ℂ) : complexDet2 0 w = 0 := by simp

/-- `Dynamics.complexDet2` vanishes when its second argument is zero. -/
lemma complexDet2_zero_right (z : ℂ × ℂ) : complexDet2 z 0 = 0 := by simp

/-- Skew-symmetry of `Dynamics.complexDet2` under swapping its arguments. -/
lemma complexDet2_swap (z w : ℂ × ℂ) : complexDet2 z w = -complexDet2 w z := by
  simp only [complexDet2_apply]; ring

/-- On complexified real vectors, `Dynamics.complexDet2` agrees with the real determinant
`Dynamics.planarDet`. -/
lemma complexDet2_planarComplexify (u v : ℝ × ℝ) :
    complexDet2 (planarComplexify u) (planarComplexify v) = (planarDet u v : ℂ) := by
  simp [planarDet_apply]

/-- Complex polynomial reflection $R_\tau^{\mathbb{C}}(v) = 2(v_1 \tau_1 + v_2 \tau_2)\tau -
Q_{\mathbb{C}}(\tau) v$ on $\mathbb{C}^2$. -/
def complexReflVec (zτ zv : ℂ × ℂ) : ℂ × ℂ :=
  (2 * (zv.1 * zτ.1 + zv.2 * zτ.2)) • zτ - complexQuadForm zτ • zv

/-- Definitional formula for `Dynamics.complexReflVec`. -/
lemma complexReflVec_def (zτ zv : ℂ × ℂ) :
    complexReflVec zτ zv =
      (2 * (zv.1 * zτ.1 + zv.2 * zτ.2)) • zτ - complexQuadForm zτ • zv := rfl

/-- First coordinate of `Dynamics.complexReflVec`. -/
@[simp, grind =]
lemma complexReflVec_fst (zτ zv : ℂ × ℂ) :
    (complexReflVec zτ zv).1 =
      2 * (zv.1 * zτ.1 + zv.2 * zτ.2) * zτ.1 - complexQuadForm zτ * zv.1 := rfl

/-- Second coordinate of `Dynamics.complexReflVec`. -/
@[simp, grind =]
lemma complexReflVec_snd (zτ zv : ℂ × ℂ) :
    (complexReflVec zτ zv).2 =
      2 * (zv.1 * zτ.1 + zv.2 * zτ.2) * zτ.2 - complexQuadForm zτ * zv.2 := rfl

/-- Complex reflection across the zero vector vanishes. -/
@[simp, grind =]
lemma complexReflVec_zero_left (zv : ℂ × ℂ) : complexReflVec 0 zv = 0 := by
  ext <;> simp

/-- Complex reflection maps the zero vector to zero. -/
@[simp, grind =]
lemma complexReflVec_zero_right (zτ : ℂ × ℂ) : complexReflVec zτ 0 = 0 := by
  ext <;> simp

/-- Additivity of `Dynamics.complexReflVec` in its second argument. -/
lemma complexReflVec_add (zτ zu zv : ℂ × ℂ) :
    complexReflVec zτ (zu + zv) = complexReflVec zτ zu + complexReflVec zτ zv := by
  ext <;> simp only [complexReflVec_fst, complexReflVec_snd, Prod.fst_add, Prod.snd_add,
    complexQuadForm_apply] <;> ring

/-- Complex scalar homogeneity of `Dynamics.complexReflVec` in its second argument. -/
lemma complexReflVec_smul (zτ : ℂ × ℂ) (c : ℂ) (zv : ℂ × ℂ) :
    complexReflVec zτ (c • zv) = c • complexReflVec zτ zv := by
  ext <;> simp only [complexReflVec_fst, complexReflVec_snd, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, complexQuadForm_apply] <;> ring

/-- Negation equivariance of `Dynamics.complexReflVec` in its second argument. -/
lemma complexReflVec_neg (zτ zv : ℂ × ℂ) :
    complexReflVec zτ (-zv) = -complexReflVec zτ zv := by
  ext <;> simp only [complexReflVec_fst, complexReflVec_snd, Prod.fst_neg, Prod.snd_neg,
    complexQuadForm_apply] <;> ring

/-- Quadratic-form scaling identity for `Dynamics.complexReflVec`:
$Q_{\mathbb{C}}(R_\tau^{\mathbb{C}}(v)) = Q_{\mathbb{C}}(\tau)^2 Q_{\mathbb{C}}(v)$. -/
theorem complexQuadForm_complexReflVec (zτ zv : ℂ × ℂ) :
    complexQuadForm (complexReflVec zτ zv) = complexQuadForm zτ ^ 2 * complexQuadForm zv := by
  simp only [complexQuadForm_apply, complexReflVec_fst, complexReflVec_snd]
  ring

/-- Involutive scaling identity for `Dynamics.complexReflVec`:
$R_\tau^{\mathbb{C}}(R_\tau^{\mathbb{C}}(v)) = Q_{\mathbb{C}}(\tau)^2 v$. -/
theorem complexReflVec_complexReflVec (zτ zv : ℂ × ℂ) :
    complexReflVec zτ (complexReflVec zτ zv) = (complexQuadForm zτ ^ 2) • zv := by
  ext <;> simp only [complexReflVec_fst, complexReflVec_snd, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, complexQuadForm_apply] <;> ring

/-- Equivariance of `Dynamics.planarComplexify` intertwining real and complex polynomial planar
reflections. -/
@[simp]
theorem planarComplexify_planarReflVec (τ v : ℝ × ℝ) :
    planarComplexify (planarReflVec τ v) =
      complexReflVec (planarComplexify τ) (planarComplexify v) := by
  ext <;> simp [planarDot_apply, planarNormSq_apply]

/-- Complex non-isotropic line symmetry across $z_\tau \in \mathbb{C}^2$: $z_\tau$ is
non-isotropic ($Q_{\mathbb{C}}(z_\tau) \ne 0$), $z_{u_1}, z_{u_2} \ne 0$, and
$\det_2^{\mathbb{C}}(R_{z_\tau}^{\mathbb{C}}(z_{u_1}), z_{u_2}) = 0$. -/
def SatisfiesComplexLineSymmetry (zτ zu₁ zu₂ : ℂ × ℂ) : Prop :=
  complexQuadForm zτ ≠ 0 ∧ zu₁ ≠ 0 ∧ zu₂ ≠ 0 ∧
    complexDet2 (complexReflVec zτ zu₁) zu₂ = 0

/-- Definitional expansion of `Dynamics.SatisfiesComplexLineSymmetry`. -/
lemma satisfiesComplexLineSymmetry_def (zτ zu₁ zu₂ : ℂ × ℂ) :
    SatisfiesComplexLineSymmetry zτ zu₁ zu₂ =
      (complexQuadForm zτ ≠ 0 ∧ zu₁ ≠ 0 ∧ zu₂ ≠ 0 ∧
        complexDet2 (complexReflVec zτ zu₁) zu₂ = 0) := rfl

/-- Characterization of `Dynamics.SatisfiesComplexLineSymmetry`. -/
@[simp, grind =]
lemma satisfiesComplexLineSymmetry_iff {zτ zu₁ zu₂ : ℂ × ℂ} :
    SatisfiesComplexLineSymmetry zτ zu₁ zu₂ ↔
      complexQuadForm zτ ≠ 0 ∧ zu₁ ≠ 0 ∧ zu₂ ≠ 0 ∧
        complexDet2 (complexReflVec zτ zu₁) zu₂ = 0 := Iff.rfl

/-- Complexification identity: for real vectors $\tau, u_1, u_2 \in \mathbb{R}^2$, unoriented real
line symmetry holds if and only if complex non-isotropic line symmetry holds for
$(\iota_{\mathbb{C}}\tau, \iota_{\mathbb{C}}u_1, \iota_{\mathbb{C}}u_2)$. -/
theorem satisfiesUnorientedLineSymmetry_iff_complexLineSymmetry {τ u₁ u₂ : ℝ × ℝ} :
    SatisfiesUnorientedLineSymmetry τ u₁ u₂ ↔
      SatisfiesComplexLineSymmetry (planarComplexify τ) (planarComplexify u₁)
        (planarComplexify u₂) := by
  simp only [satisfiesUnorientedLineSymmetry_iff, satisfiesComplexLineSymmetry_iff,
    complexQuadForm_planarComplexify, ← planarComplexify_planarReflVec,
    complexDet2_planarComplexify, ne_eq, Complex.ofReal_eq_zero, planarNormSq_eq_zero_iff,
    planarComplexify_eq_zero_iff]

/-- Combined algebraic unification: complex non-isotropic line symmetry of complexified real
vectors $(\iota_{\mathbb{C}}\tau, \iota_{\mathbb{C}}u_1, \iota_{\mathbb{C}}u_2)$ holds if and only
if either the exterior or the interior real angle bisector law holds. -/
theorem satisfiesComplexLineSymmetry_planarComplexify_iff_exterior_or_interior
    {τ u₁ u₂ : ℝ × ℝ} :
    SatisfiesComplexLineSymmetry (planarComplexify τ) (planarComplexify u₁)
      (planarComplexify u₂) ↔
      SatisfiesExteriorBisector τ u₁ u₂ ∨ SatisfiesInteriorBisector τ u₁ u₂ :=
  satisfiesUnorientedLineSymmetry_iff_complexLineSymmetry.symm.trans
    satisfiesUnorientedLineSymmetry_iff_exterior_or_interior

end ComplexReflectionLaw

/-! ### Closing an invisible trajectory at terminal vertices -/

section TerminalVertexClosing

/-- Replacing the incoming ray direction $v$ by $u_0 = (-c) v$ ($c > 0$) converts exterior angle
bisector reflection $(\tau_1, v, u_1)$ at the initial bounce into interior angle bisector
reflection $(\tau_1, (-c) v, u_1)$. -/
lemma SatisfiesExteriorBisector.satisfiesInteriorBisector_neg_smul_left
    {τ₁ v u₁ : ℝ × ℝ} (hext : SatisfiesExteriorBisector τ₁ v u₁) {c : ℝ} (hc : 0 < c) :
    SatisfiesInteriorBisector τ₁ ((-c) • v) u₁ := by
  rcases hext with ⟨hτ₁, hv, hu₁, heq⟩
  have hnc : -c ≠ 0 := neg_ne_zero.mpr hc.ne'
  refine ⟨hτ₁, smul_ne_zero hnc hv, hu₁, ?_⟩
  rw [planarReflVec_smul, smul_comm (planarNorm u₁) (-c), heq, planarNorm_neg_smul hc v]
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- Terminal-vertex closing at the first vertex: if $(\tau_1, v, u_1)$ satisfies the exterior
angle bisector law and $u_0 = (-c) v$ with $c > 0$, then $(\tau_1, u_0, u_1)$ satisfies the
interior angle bisector law. -/
theorem satisfiesInteriorBisector_of_exterior_left_neg_smul
    {τ₁ v u₁ u₀ : ℝ × ℝ} (hext : SatisfiesExteriorBisector τ₁ v u₁) {c : ℝ} (hc : 0 < c)
    (hu₀ : u₀ = (-c) • v) :
    SatisfiesInteriorBisector τ₁ u₀ u₁ := by
  rw [hu₀]
  exact hext.satisfiesInteriorBisector_neg_smul_left hc

/-- Replacing the outgoing ray direction $v$ by $u_0 = (-c) v$ ($c > 0$) converts exterior angle
bisector reflection $(\tau_k, u_{k-1}, v)$ at the final bounce into interior angle bisector
reflection $(\tau_k, u_{k-1}, (-c) v)$. -/
lemma SatisfiesExteriorBisector.satisfiesInteriorBisector_neg_smul_right
    {τₖ uPrev v : ℝ × ℝ} (hext : SatisfiesExteriorBisector τₖ uPrev v) {c : ℝ} (hc : 0 < c) :
    SatisfiesInteriorBisector τₖ uPrev ((-c) • v) := by
  rcases hext with ⟨hτₖ, huPrev, hv, heq⟩
  have hnc : -c ≠ 0 := neg_ne_zero.mpr hc.ne'
  refine ⟨hτₖ, huPrev, smul_ne_zero hnc hv, ?_⟩
  rw [planarNorm_neg_smul hc v, mul_smul, heq]
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- Terminal-vertex closing at the last vertex: if $(\tau_k, u_{k-1}, v)$ satisfies the exterior
angle bisector law and $u_0 = (-c) v$ with $c > 0$, then $(\tau_k, u_{k-1}, u_0)$ satisfies the
interior angle bisector law. -/
theorem satisfiesInteriorBisector_of_exterior_right_neg_smul
    {τₖ uPrev v u₀ : ℝ × ℝ} (hext : SatisfiesExteriorBisector τₖ uPrev v) {c : ℝ} (hc : 0 < c)
    (hu₀ : u₀ = (-c) • v) :
    SatisfiesInteriorBisector τₖ uPrev u₀ := by
  rw [hu₀]
  exact hext.satisfiesInteriorBisector_neg_smul_right hc

end TerminalVertexClosing

/-! ### Horizontal mirror reflection witnesses -/

section MirrorReflectionWitnesses

/-- Unnormalized planar reflection across the horizontal tangent $\tau = (1, 0)$ acts as the
vertical sign-flip $(v_1, v_2) \mapsto (v_1, -v_2)$. -/
@[simp]
lemma planarReflVec_one_zero (v : ℝ × ℝ) :
    planarReflVec (1, 0) v = (v.1, -v.2) := by
  ext <;> simp only [planarReflVec_fst, planarReflVec_snd, planarDot_apply, planarNormSq_apply] <;>
    ring

/-- Normalized planar reflection across the horizontal tangent $\tau = (1, 0)$ acts as
$(v_1, v_2) \mapsto (v_1, -v_2)$. -/
@[simp]
lemma planarNormRefl_one_zero (v : ℝ × ℝ) :
    planarNormRefl (1, 0) v = (v.1, -v.2) := by
  rw [planarNormRefl_def, planarReflVec_one_zero]
  ext <;> simp [planarNormSq_apply]

/-- For horizontal tangent $\tau = (1, 0)$ and incoming vector $u_1 = (1, -1)$, the reflected
vector $u_2 = (1, 1)$ satisfies the exterior angle bisector law. -/
theorem satisfiesExteriorBisector_horizontalMirror :
    SatisfiesExteriorBisector (1, 0) (1, -1) (1, 1) := by
  rw [satisfiesExteriorBisector_iff]
  refine ⟨by simp, by simp, by simp, ?_⟩
  rw [planarReflVec_one_zero]
  ext <;> simp [planarNorm_apply, planarNormSq_apply]

/-- For horizontal tangent $\tau = (1, 0)$ and incoming vector $u_1 = (1, -1)$, the reflected
vector $u_2 = (1, 1)$ does not satisfy the interior angle bisector law. -/
theorem not_satisfiesInteriorBisector_horizontalMirror :
    ¬ SatisfiesInteriorBisector (1, 0) (1, -1) (1, 1) :=
  satisfiesExteriorBisector_horizontalMirror.not_satisfiesInteriorBisector

/-- For horizontal tangent $\tau = (1, 0)$ and incoming vector $u_1 = (1, -1)$, the negated
reflected vector $-u_2 = (-1, -1)$ satisfies the interior angle bisector law. -/
theorem satisfiesInteriorBisector_horizontalMirror_neg :
    SatisfiesInteriorBisector (1, 0) (1, -1) (-1, -1) := by
  have heq : ((-1, -1) : ℝ × ℝ) = -((1, 1) : ℝ × ℝ) := by ext <;> norm_num
  rw [heq, satisfiesInteriorBisector_iff_exterior_neg_right, neg_neg]
  exact satisfiesExteriorBisector_horizontalMirror

/-- For horizontal tangent $\tau = (1, 0)$ and incoming vector $u_1 = (1, -1)$, the negated
reflected vector $-u_2 = (-1, -1)$ does not satisfy the exterior angle bisector law. -/
theorem not_satisfiesExteriorBisector_horizontalMirror_neg :
    ¬ SatisfiesExteriorBisector (1, 0) (1, -1) (-1, -1) :=
  satisfiesInteriorBisector_horizontalMirror_neg.not_satisfiesExteriorBisector

/-- Positive witness for unoriented real line symmetry at $u_2 = (1, 1)$ across $\tau = (1, 0)$. -/
theorem satisfiesUnorientedLineSymmetry_horizontalMirror_pos :
    SatisfiesUnorientedLineSymmetry (1, 0) (1, -1) (1, 1) :=
  satisfiesExteriorBisector_horizontalMirror.satisfiesUnorientedLineSymmetry

/-- Positive witness for unoriented real line symmetry at $-u_2 = (-1, -1)$ across
$\tau = (1, 0)$. -/
theorem satisfiesUnorientedLineSymmetry_horizontalMirror_neg :
    SatisfiesUnorientedLineSymmetry (1, 0) (1, -1) (-1, -1) :=
  satisfiesInteriorBisector_horizontalMirror_neg.satisfiesUnorientedLineSymmetry

/-- Positive witness for complex non-isotropic line symmetry at $\iota_{\mathbb{C}}(1, 1)$ across
$\iota_{\mathbb{C}}(1, 0)$. -/
theorem satisfiesComplexLineSymmetry_horizontalMirror_pos :
    SatisfiesComplexLineSymmetry (planarComplexify (1, 0)) (planarComplexify (1, -1))
      (planarComplexify (1, 1)) :=
  satisfiesUnorientedLineSymmetry_iff_complexLineSymmetry.mp
    satisfiesUnorientedLineSymmetry_horizontalMirror_pos

/-- Positive witness for complex non-isotropic line symmetry at $\iota_{\mathbb{C}}(-1, -1)$ across
$\iota_{\mathbb{C}}(1, 0)$. -/
theorem satisfiesComplexLineSymmetry_horizontalMirror_neg :
    SatisfiesComplexLineSymmetry (planarComplexify (1, 0)) (planarComplexify (1, -1))
      (planarComplexify (-1, -1)) :=
  satisfiesUnorientedLineSymmetry_iff_complexLineSymmetry.mp
    satisfiesUnorientedLineSymmetry_horizontalMirror_neg

/-- For $\tau = (1, 0)$ and $u_1 = (1, -1)$, the horizontal direction $(1, 0)$ does not satisfy
unoriented real line symmetry. -/
theorem not_satisfiesUnorientedLineSymmetry_horizontalMirror_axis :
    ¬ SatisfiesUnorientedLineSymmetry (1, 0) (1, -1) (1, 0) := by
  rw [satisfiesUnorientedLineSymmetry_iff, planarReflVec_one_zero]
  rintro ⟨_, _, _, hdet⟩
  simp only [planarDet_apply] at hdet
  norm_num at hdet

/-- For $\tau = (1, 0)$ and $u_1 = (1, -1)$, $\iota_{\mathbb{C}}(1, 0)$ does not satisfy complex
non-isotropic line symmetry. -/
theorem not_satisfiesComplexLineSymmetry_horizontalMirror_axis :
    ¬ SatisfiesComplexLineSymmetry (planarComplexify (1, 0)) (planarComplexify (1, -1))
      (planarComplexify (1, 0)) :=
  satisfiesUnorientedLineSymmetry_iff_complexLineSymmetry.not.mp
    not_satisfiesUnorientedLineSymmetry_horizontalMirror_axis

/-- For $\tau = (1, 0)$ and $u_1 = (1, -1)$, the horizontal direction $(1, 0)$ does not satisfy the
exterior angle bisector law. -/
theorem not_satisfiesExteriorBisector_horizontalMirror_axis :
    ¬ SatisfiesExteriorBisector (1, 0) (1, -1) (1, 0) :=
  fun h ↦
    not_satisfiesUnorientedLineSymmetry_horizontalMirror_axis h.satisfiesUnorientedLineSymmetry

/-- For $\tau = (1, 0)$ and $u_1 = (1, -1)$, the horizontal direction $(1, 0)$ does not satisfy the
interior angle bisector law. -/
theorem not_satisfiesInteriorBisector_horizontalMirror_axis :
    ¬ SatisfiesInteriorBisector (1, 0) (1, -1) (1, 0) :=
  fun h ↦
    not_satisfiesUnorientedLineSymmetry_horizontalMirror_axis h.satisfiesUnorientedLineSymmetry

/-- Non-vacuity of `Dynamics.SatisfiesExteriorBisector` on $\mathbb{R} \times \mathbb{R}$. -/
lemma exists_satisfiesExteriorBisector :
    ∃ τ u₁ u₂ : ℝ × ℝ, SatisfiesExteriorBisector τ u₁ u₂ :=
  ⟨(1, 0), (1, -1), (1, 1), satisfiesExteriorBisector_horizontalMirror⟩

/-- Non-tautology of `Dynamics.SatisfiesExteriorBisector` among nonzero planar vectors. -/
lemma exists_not_satisfiesExteriorBisector :
    ∃ τ u₁ u₂ : ℝ × ℝ, τ ≠ 0 ∧ u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ ¬ SatisfiesExteriorBisector τ u₁ u₂ :=
  ⟨(1, 0), (1, -1), (-1, -1), by simp, by simp, by simp,
    not_satisfiesExteriorBisector_horizontalMirror_neg⟩

/-- Non-vacuity of `Dynamics.SatisfiesInteriorBisector` on $\mathbb{R} \times \mathbb{R}$. -/
lemma exists_satisfiesInteriorBisector :
    ∃ τ u₁ u₂ : ℝ × ℝ, SatisfiesInteriorBisector τ u₁ u₂ :=
  ⟨(1, 0), (1, -1), (-1, -1), satisfiesInteriorBisector_horizontalMirror_neg⟩

/-- Non-tautology of `Dynamics.SatisfiesInteriorBisector` among nonzero planar vectors. -/
lemma exists_not_satisfiesInteriorBisector :
    ∃ τ u₁ u₂ : ℝ × ℝ, τ ≠ 0 ∧ u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ ¬ SatisfiesInteriorBisector τ u₁ u₂ :=
  ⟨(1, 0), (1, -1), (1, 1), by simp, by simp, by simp,
    not_satisfiesInteriorBisector_horizontalMirror⟩

/-- Non-vacuity of `Dynamics.SatisfiesUnorientedLineSymmetry` on $\mathbb{R} \times \mathbb{R}$. -/
lemma exists_satisfiesUnorientedLineSymmetry :
    ∃ τ u₁ u₂ : ℝ × ℝ, SatisfiesUnorientedLineSymmetry τ u₁ u₂ :=
  ⟨(1, 0), (1, -1), (1, 1), satisfiesUnorientedLineSymmetry_horizontalMirror_pos⟩

/-- Non-tautology of `Dynamics.SatisfiesUnorientedLineSymmetry` among nonzero planar vectors. -/
lemma exists_not_satisfiesUnorientedLineSymmetry :
    ∃ τ u₁ u₂ : ℝ × ℝ, τ ≠ 0 ∧ u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ ¬ SatisfiesUnorientedLineSymmetry τ u₁ u₂ :=
  ⟨(1, 0), (1, -1), (1, 0), by simp, by simp, by simp,
    not_satisfiesUnorientedLineSymmetry_horizontalMirror_axis⟩

/-- Non-vacuity of `Dynamics.SatisfiesComplexLineSymmetry` on $\mathbb{C} \times \mathbb{C}$. -/
lemma exists_satisfiesComplexLineSymmetry :
    ∃ zτ zu₁ zu₂ : ℂ × ℂ, SatisfiesComplexLineSymmetry zτ zu₁ zu₂ :=
  ⟨planarComplexify (1, 0), planarComplexify (1, -1), planarComplexify (1, 1),
    satisfiesComplexLineSymmetry_horizontalMirror_pos⟩

/-- Non-tautology of `Dynamics.SatisfiesComplexLineSymmetry` among non-isotropic complex planar
vectors. -/
lemma exists_not_satisfiesComplexLineSymmetry :
    ∃ zτ zu₁ zu₂ : ℂ × ℂ,
      complexQuadForm zτ ≠ 0 ∧ zu₁ ≠ 0 ∧ zu₂ ≠ 0 ∧ ¬ SatisfiesComplexLineSymmetry zτ zu₁ zu₂ :=
  ⟨planarComplexify (1, 0), planarComplexify (1, -1), planarComplexify (1, 0),
    by simp, by simp, by simp,
    not_satisfiesComplexLineSymmetry_horizontalMirror_axis⟩

end MirrorReflectionWitnesses

end Dynamics
