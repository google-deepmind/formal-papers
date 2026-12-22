module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Topology.MetricSpace.Holder

/-!
# Uniformly Elliptic Matrix Fields, Weak Divergence-Form Solutions, and Critical Sets

This module develops coefficient predicates, distributional $C^1$ weak-solution theory, and
critical-set calculus for divergence-form elliptic operators $\mathrm{div}(A \nabla u) = 0$:

1. **Uniformly elliptic symmetric matrix fields and entrywise Hölder bounds**:
   `IsUniformlyEllipticMatrixField`, its equivalence with `TauCeti.PDE.UniformlyEllipticOn` via
   symmetric polarization, two-constant normalization `ellipticityRatioConst`, and
   `HasHolderMatrixBound` bridged to `HolderOnWith` and `TauCeti.PDE.matrixBilinearForm`.
2. **Distributional $C^1$ weak divergence-form solutions**:
   `IsWeakDivFormSolutionOn` on open subsets of `EuclideanSpace ℝ (Fin d)`, coordinate-free gradient
   bilinear equivalence, explicit Bochner integrability guard, linearity, classical divergence and
   Laplacian bridges, constant-coefficient affine solutions, affine rescaling equivalence, and a
   smooth non-solution witness.
3. **Critical, singular, and boundary critical sets on real normed spaces**:
   `ellipticCriticalSet`, `ellipticSingularSet`, and `boundaryCriticalSet`, pointwise and open
   differentiable characterizations, Hilbert-space gradient characterization via
   `TauCeti.gradient_eq_zero_iff`, affine rescaling identities, and closedness up to the boundary.

## Main declarations

- `IsUniformlyEllipticMatrixField`, `isUniformlyEllipticMatrixField_iff_uniformlyEllipticOn`,
  `IsUniformlyEllipticMatrixField.uniformlyEllipticOn`, `ellipticityRatioConst`,
  `isUniformlyEllipticMatrixField_ellipticityRatioConst`.
- `HasHolderMatrixBound`, `hasHolderMatrixBound_coe_iff_holderOnWith`,
  `HasHolderMatrixBound.holderOnWith_matrixBilinearForm`,
  `HasHolderMatrixBound.continuousOn_entry`, `HasHolderMatrixBound.of_lipschitz_ball`.
- `IsWeakDivFormSolutionOn`, `sum_divForm_eq_matrixBilinearForm_gradient`,
  `isWeakDivFormSolutionOn_iff_matrixBilinearForm`, `integrableOn_divForm_of_continuousOn`,
  `isWeakDivFormSolutionOn_of_fderiv_flux_eq_zero`, `IsWeakDivFormSolutionOn.comp_add_smul`,
  `isWeakDivFormSolutionOn_one_of_laplacian_eq_zero`, `isWeakDivFormSolutionOn_comp_add_smul_iff`,
  `isWeakDivFormSolutionOn_const_matrix_inner_add_const`,
  `not_isWeakDivFormSolutionOn_one_sq_coord`.
- `ellipticCriticalSet`, `mem_ellipticCriticalSet_iff_hasFDerivAt_zero`, `ellipticSingularSet`,
  `ellipticCriticalSet_eq_of_differentiableOn`, `mem_ellipticCriticalSet_iff_gradient`,
  `fderiv_const_mul_comp_add_smul_add_const`, `image_add_smul_ellipticCriticalSet_inter_ball`,
  `boundaryCriticalSet`, `boundaryCriticalSet_inter_eq_ellipticCriticalSet_of_isOpen`,
  `boundaryCriticalSet_eq_of_hasFDerivWithinAt`, `isClosed_boundaryCriticalSet_of_continuousOn`.
-/

@[expose] public section

section EllipticAndHolderMatrixFields

open Matrix Metric Set Finset
open scoped NNReal

variable {d : ℕ}

/-- Uniform $(\lambda_0, \lambda_0^{-1})$-ellipticity and symmetry of a $d \times d$ real matrix
field $A$ on $U \subseteq \mathbb{R}^d$, requiring $0 < \lambda_0 \le 1$, $A(x)^T = A(x)$, and
$\lambda_0 \|\xi\|^2 \le \sum_{i, j} A_{ij}(x) \xi_i \xi_j \le \lambda_0^{-1} \|\xi\|^2$. -/
def IsUniformlyEllipticMatrixField (lam : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 < lam ∧ lam ≤ 1 ∧ (∀ x ∈ U, (A x).IsSymm) ∧
    ∀ x ∈ U, ∀ ξ : EuclideanSpace ℝ (Fin d),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A x i j * ξ i * ξ j ∧
        ∑ i, ∑ j, A x i j * ξ i * ξ j ≤ lam⁻¹ * ‖ξ‖ ^ 2

/-- Definitional equality for `IsUniformlyEllipticMatrixField`. -/
theorem isUniformlyEllipticMatrixField_def (lam : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) : IsUniformlyEllipticMatrixField lam A U =
      (0 < lam ∧ lam ≤ 1 ∧ (∀ x ∈ U, (A x).IsSymm) ∧
        ∀ x ∈ U, ∀ ξ : EuclideanSpace ℝ (Fin d),
          lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A x i j * ξ i * ξ j ∧
            ∑ i, ∑ j, A x i j * ξ i * ξ j ≤ lam⁻¹ * ‖ξ‖ ^ 2) := rfl

/-- Characterization of `IsUniformlyEllipticMatrixField` by $\lambda_0 \in (0, 1]$, symmetry,
and two-sided quadratic bounds on $U \subseteq \mathbb{R}^d$. -/
@[simp, grind =] theorem isUniformlyEllipticMatrixField_iff {lam : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} : IsUniformlyEllipticMatrixField lam A U ↔
      0 < lam ∧ lam ≤ 1 ∧ (∀ x ∈ U, (A x).IsSymm) ∧
        ∀ x ∈ U, ∀ ξ : EuclideanSpace ℝ (Fin d),
          lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A x i j * ξ i * ξ j ∧
            ∑ i, ∑ j, A x i j * ξ i * ξ j ≤ lam⁻¹ * ‖ξ‖ ^ 2 := Iff.rfl

private lemma sum_quad_eq_toQuadraticForm' (B : Matrix (Fin d) (Fin d) ℝ)
    (ξ : EuclideanSpace ℝ (Fin d)) : (∑ i, ∑ j, B i j * ξ i * ξ j) = B.toQuadraticForm' ξ := by
  rw [Matrix.toQuadraticForm'_apply]; simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma abs_dotProduct_mulVec_le_of_isSymm {B : Matrix (Fin d) (Fin d) ℝ} {M : ℝ}
    (hB : B.IsSymm) (hquad : ∀ ζ : EuclideanSpace ℝ (Fin d),
      |TauCeti.PDE.matrixBilinearForm B ζ ζ| ≤ M * ‖ζ‖ ^ 2)
    (η ξ : EuclideanSpace ℝ (Fin d)) : |η ⬝ᵥ (B *ᵥ ξ)| ≤ M * ‖η‖ * ‖ξ‖ := by
  let L := TauCeti.PDE.matrixBilinearForm B
  have hsymmL : ∀ u v : EuclideanSpace ℝ (Fin d), L v u = L u v := fun u v ↦ by
    rw [← TauCeti.PDE.matrixBilinearForm_transpose_apply, hB.eq]
  have hunit : ∀ u v : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 → ‖v‖ = 1 → |L u v| ≤ M := by
    intro u v hu hv
    have hpol : L (u + v) (u + v) - L (u - v) (u - v) = 4 * L u v := by
      simp only [map_add, map_sub, add_apply, sub_apply, hsymmL v u]; ring
    have hpar : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 4 := by
      have hp := parallelogram_law_with_norm ℝ u v; rw [hu, hv] at hp; nlinarith
    have hbd : 4 * |L u v| ≤ 4 * M :=
      calc 4 * |L u v| = |4 * L u v| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        _ = |L (u + v) (u + v) - L (u - v) (u - v)| := by rw [hpol]
        _ ≤ |L (u + v) (u + v)| + |L (u - v) (u - v)| := abs_sub _ _
        _ ≤ M * ‖u + v‖ ^ 2 + M * ‖u - v‖ ^ 2 := add_le_add (hquad (u + v)) (hquad (u - v))
        _ = 4 * M := by rw [← mul_add, hpar, mul_comm]
    linarith
  rw [← TauCeti.PDE.matrixBilinearForm_apply]
  rcases eq_or_ne η 0 with rfl | hη
  · simp
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp
  have hη_pos : 0 < ‖η‖ := norm_pos_iff.mpr hη
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hstep := hunit (‖η‖⁻¹ • η) (‖ξ‖⁻¹ • ξ)
    (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hη_pos.ne'])
    (by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hξ_pos.ne'])
  have hscale : L (‖η‖⁻¹ • η) (‖ξ‖⁻¹ • ξ) = ‖η‖⁻¹ * ‖ξ‖⁻¹ * L η ξ := by
    simp only [L, map_smul, smul_apply, smul_eq_mul]; ring
  rw [hscale, abs_mul, abs_mul, abs_inv, abs_inv, abs_norm, abs_norm] at hstep
  have hmul := mul_le_mul_of_nonneg_right hstep (mul_pos hη_pos hξ_pos).le
  rwa [show ‖η‖⁻¹ * ‖ξ‖⁻¹ * |L η ξ| * (‖η‖ * ‖ξ‖) = |L η ξ| by
    field_simp [hη_pos.ne', hξ_pos.ne'], ← mul_assoc] at hmul

/-- Exact equivalence between `IsUniformlyEllipticMatrixField lam A U` and symmetry on $U$,
$\lambda_0 \le 1$, and `TauCeti.PDE.UniformlyEllipticOn U A lam lam⁻¹`. -/
theorem isUniformlyEllipticMatrixField_iff_uniformlyEllipticOn {lam : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} : IsUniformlyEllipticMatrixField lam A U ↔
      lam ≤ 1 ∧ (∀ x ∈ U, (A x).IsSymm) ∧ TauCeti.PDE.UniformlyEllipticOn U A lam lam⁻¹ := by
  constructor
  · intro h
    refine ⟨h.2.1, h.2.2.1, TauCeti.PDE.UniformlyEllipticOn.of_bounds h.1
      (h.2.1.trans ((one_le_inv₀ h.1).mpr h.2.1)) (fun {x} hx ξ ↦ ?_) (fun {x} hx η ξ ↦ ?_)⟩
    · rw [← sum_quad_eq_toQuadraticForm']; exact (h.2.2.2 x hx ξ).1
    · refine abs_dotProduct_mulVec_le_of_isSymm (h.2.2.1 x hx) (fun ζ ↦ ?_) η ξ
      obtain ⟨hlow, hupp⟩ := h.2.2.2 x hx ζ
      rw [sum_quad_eq_toQuadraticForm', ← TauCeti.PDE.matrixBilinearForm_self] at hlow hupp
      rwa [abs_of_nonneg ((mul_nonneg h.1.le (sq_nonneg ‖ζ‖)).trans hlow)]
  · rintro ⟨hlam1, hsymm, hell⟩; refine ⟨hell.pos, hlam1, hsymm, fun x hx ξ ↦ ?_⟩
    rw [sum_quad_eq_toQuadraticForm']
    exact ⟨hell.lower_bound hx ξ, hell.toQuadraticForm'_le hx ξ⟩

/-- Every symmetric $(\lambda_0, \lambda_0^{-1})$-uniformly elliptic matrix field satisfies
`TauCeti.PDE.UniformlyEllipticOn U A lam lam⁻¹`. -/
theorem IsUniformlyEllipticMatrixField.uniformlyEllipticOn {lam : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (h : IsUniformlyEllipticMatrixField lam A U) :
    TauCeti.PDE.UniformlyEllipticOn U A lam lam⁻¹ :=
  (isUniformlyEllipticMatrixField_iff_uniformlyEllipticOn.mp h).2.2

/-- Domain restriction monotonicity of `IsUniformlyEllipticMatrixField`. -/
theorem IsUniformlyEllipticMatrixField.mono_set {lam : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {U V : Set (EuclideanSpace ℝ (Fin d))} (h : IsUniformlyEllipticMatrixField lam A U)
    (hsub : V ⊆ U) : IsUniformlyEllipticMatrixField lam A V :=
  ⟨h.1, h.2.1, fun x hx ↦ h.2.2.1 x (hsub hx), fun x hx ↦ h.2.2.2 x (hsub hx)⟩

/-- Ellipticity-constant relaxation of `IsUniformlyEllipticMatrixField`. -/
theorem IsUniformlyEllipticMatrixField.mono_ellipticity {lam lam₁ : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsUniformlyEllipticMatrixField lam A U) (hpos : 0 < lam₁) (hle : lam₁ ≤ lam) :
    IsUniformlyEllipticMatrixField lam₁ A U := by
  refine ⟨hpos, hle.trans h.2.1, h.2.2.1, fun x hx ξ ↦ ?_⟩
  obtain ⟨hlow, hupp⟩ := h.2.2.2 x hx ξ
  exact ⟨(mul_le_mul_of_nonneg_right hle (sq_nonneg ‖ξ‖)).trans hlow,
    hupp.trans (mul_le_mul_of_nonneg_right (inv_anti₀ hpos hle) (sq_nonneg ‖ξ‖))⟩

/-- Pullback invariance of `IsUniformlyEllipticMatrixField` under $z \mapsto x_0 + r_0 z$. -/
theorem IsUniformlyEllipticMatrixField.comp_add_smul {lam r₀ : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {U V : Set (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)}
    (h : IsUniformlyEllipticMatrixField lam A U) (hmaps : MapsTo (fun z ↦ x₀ + r₀ • z) V U) :
    IsUniformlyEllipticMatrixField lam (fun z ↦ A (x₀ + r₀ • z)) V :=
  ⟨h.1, h.2.1, fun _ hz ↦ h.2.2.1 _ (hmaps hz), fun _ hz ξ ↦ h.2.2.2 _ (hmaps hz) ξ⟩

private lemma sum_one_matrix_quad_eq_norm_sq (ξ : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin d, ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j * ξ i * ξ j) = ‖ξ‖ ^ 2 := by
  rw [sum_quad_eq_toQuadraticForm', TauCeti.PDE.toQuadraticForm'_one]

/-- The constant $d \times d$ identity matrix field is uniformly elliptic with $\lambda_0 = 1$. -/
theorem isUniformlyEllipticMatrixField_one (d : ℕ) (U : Set (EuclideanSpace ℝ (Fin d))) :
    IsUniformlyEllipticMatrixField 1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) U := by
  refine ⟨zero_lt_one, le_rfl, fun _ _ ↦ Matrix.isSymm_one, fun _ _ ξ ↦ ?_⟩
  rw [sum_one_matrix_quad_eq_norm_sq, one_mul, inv_one, one_mul]; exact ⟨le_rfl, le_rfl⟩

/-- Non-ellipticity of the zero matrix field on nonempty $U \subseteq \mathbb{R}^d$ ($d \ge 1$). -/
theorem not_isUniformlyEllipticMatrixField_zero (hd : 1 ≤ d)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : U.Nonempty) (lam : ℝ) :
    ¬ IsUniformlyEllipticMatrixField lam (fun _ ↦ (0 : Matrix (Fin d) (Fin d) ℝ)) U := by
  intro h; obtain ⟨x, hx⟩ := hU
  have he₀ : ‖(EuclideanSpace.single ⟨0, hd⟩ 1 : EuclideanSpace ℝ (Fin d))‖ = 1 := by simp
  have hlow := (h.2.2.2 x hx (EuclideanSpace.single ⟨0, hd⟩ 1)).1
  simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, he₀, one_pow, mul_one] at hlow
  linarith [h.1]

/-- Symmetric ellipticity-ratio constant $\min(1, \min(\lambda_*, \Lambda_*^{-1}))$ (lying in
$(0, 1]$ when $\lambda_*, \Lambda_* > 0$) converting two-sided bounds $0 < \lambda_* \le \Lambda_*$
into `IsUniformlyEllipticMatrixField`. -/
noncomputable def ellipticityRatioConst (lam_lo lam_hi : ℝ) : ℝ := min 1 (min lam_lo lam_hi⁻¹)

/-- Definitional equality for `ellipticityRatioConst`. -/
theorem ellipticityRatioConst_def (lam_lo lam_hi : ℝ) :
    ellipticityRatioConst lam_lo lam_hi = min 1 (min lam_lo lam_hi⁻¹) := rfl

/-- Upper bound `ellipticityRatioConst lam_lo lam_hi ≤ 1`. -/
@[simp] theorem ellipticityRatioConst_le_one (lam_lo lam_hi : ℝ) :
    ellipticityRatioConst lam_lo lam_hi ≤ 1 := min_le_left _ _

/-- Strict positivity characterization of `ellipticityRatioConst`. -/
@[simp] theorem ellipticityRatioConst_pos_iff {lam_lo lam_hi : ℝ} :
    0 < ellipticityRatioConst lam_lo lam_hi ↔ 0 < lam_lo ∧ 0 < lam_hi := by
  simp [ellipticityRatioConst, lt_min_iff, zero_lt_one, inv_pos]

/-- Normalization `ellipticityRatioConst 1 1 = 1` at unit ellipticity bounds. -/
@[simp] theorem ellipticityRatioConst_one_one : ellipticityRatioConst 1 1 = 1 := by
  simp [ellipticityRatioConst]

/-- Lower ellipticity bound `ellipticityRatioConst lam_lo lam_hi ≤ lam_lo`. -/
theorem ellipticityRatioConst_le_left (lam_lo lam_hi : ℝ) :
    ellipticityRatioConst lam_lo lam_hi ≤ lam_lo := (min_le_right _ _).trans (min_le_left _ _)

/-- Reciprocal bound `lam_hi ≤ (ellipticityRatioConst lam_lo lam_hi)⁻¹` for positive inputs. -/
theorem le_inv_ellipticityRatioConst {lam_lo lam_hi : ℝ} (hlo : 0 < lam_lo) (hhi : 0 < lam_hi) :
    lam_hi ≤ (ellipticityRatioConst lam_lo lam_hi)⁻¹ :=
  (le_inv_comm₀ hhi (ellipticityRatioConst_pos_iff.mpr ⟨hlo, hhi⟩)).mpr
    ((min_le_right _ _).trans (min_le_right _ _))

/-- Bridge from arbitrary two-sided quadratic ellipticity bounds
$\lambda_* \|\xi\|^2 \le \sum_{i,j} A_{ij}(x) \xi_i \xi_j \le \Lambda_* \|\xi\|^2$
($0 < \lambda_* \le \Lambda_*$) to `IsUniformlyEllipticMatrixField`. -/
theorem isUniformlyEllipticMatrixField_ellipticityRatioConst {lam_lo lam_hi : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hlo : 0 < lam_lo) (hle : lam_lo ≤ lam_hi) (hsymm : ∀ x ∈ U, (A x).IsSymm)
    (hquad : ∀ x ∈ U, ∀ ξ : EuclideanSpace ℝ (Fin d),
      lam_lo * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A x i j * ξ i * ξ j ∧
        ∑ i, ∑ j, A x i j * ξ i * ξ j ≤ lam_hi * ‖ξ‖ ^ 2) :
    IsUniformlyEllipticMatrixField (ellipticityRatioConst lam_lo lam_hi) A U := by
  have hhi : 0 < lam_hi := hlo.trans_le hle
  refine ⟨ellipticityRatioConst_pos_iff.mpr ⟨hlo, hhi⟩,
    ellipticityRatioConst_le_one lam_lo lam_hi, hsymm, fun x hx ξ ↦ ?_⟩
  obtain ⟨hq1, hq2⟩ := hquad x hx ξ
  exact ⟨(mul_le_mul_of_nonneg_right (ellipticityRatioConst_le_left lam_lo lam_hi)
      (sq_nonneg ‖ξ‖)).trans hq1,
    hq2.trans (mul_le_mul_of_nonneg_right (le_inv_ellipticityRatioConst hlo hhi) (sq_nonneg ‖ξ‖))⟩

/-- Entrywise $\alpha$-Hölder seminorm bound with $\alpha \in (0, 1]$ and $M \ge 0$ for a
$d \times d$ real matrix field $A$ on $U \subseteq \mathbb{R}^d$. -/
def HasHolderMatrixBound (α M : ℝ) (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  0 < α ∧ α ≤ 1 ∧ 0 ≤ M ∧ ∀ x ∈ U, ∀ y ∈ U, ∀ i j, |A x i j - A y i j| ≤ M * dist x y ^ α

/-- Definitional equality for `HasHolderMatrixBound`. -/
theorem hasHolderMatrixBound_def (α M : ℝ)
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin d))) : HasHolderMatrixBound α M A U = (0 < α ∧ α ≤ 1 ∧ 0 ≤ M ∧
      ∀ x ∈ U, ∀ y ∈ U, ∀ i j, |A x i j - A y i j| ≤ M * dist x y ^ α) := rfl

/-- Characterization of `HasHolderMatrixBound` by $\alpha \in (0, 1]$, $M \ge 0$, and entrywise
$\alpha$-Hölder bounds on $U \subseteq \mathbb{R}^d$. -/
@[simp, grind =] theorem hasHolderMatrixBound_iff {α M : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} : HasHolderMatrixBound α M A U ↔ 0 < α ∧ α ≤ 1 ∧ 0 ≤ M ∧
      ∀ x ∈ U, ∀ y ∈ U, ∀ i j, |A x i j - A y i j| ≤ M * dist x y ^ α := Iff.rfl

/-- Equivalence between `HasHolderMatrixBound (α : ℝ) (M : ℝ) A U` for `α, M : ℝ≥0` and
$0 < \alpha \le 1$ together with entrywise `HolderOnWith M α (fun x ↦ A x i j) U`. -/
theorem hasHolderMatrixBound_coe_iff_holderOnWith {α M : ℝ≥0}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} : HasHolderMatrixBound (α : ℝ) (M : ℝ) A U ↔
      0 < α ∧ α ≤ 1 ∧ ∀ i j, HolderOnWith M α (fun x ↦ A x i j) U := by
  rw [hasHolderMatrixBound_iff]
  simp only [NNReal.coe_pos, NNReal.coe_le_one, NNReal.zero_le_coe, true_and,
    holderOnWith_iff_dist_le]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h i j x hx y hy ↦ h x hx y hy i j, fun h x hx y hy i j ↦ h i j x hx y hy⟩

/-- Entrywise $\alpha$-Hölder bound $M$ on $U$ implies `HolderOnWith (d ^ 2 * M) α` for
`TauCeti.PDE.matrixBilinearForm (A ·)` on $U$. -/
theorem HasHolderMatrixBound.holderOnWith_matrixBilinearForm {α M : ℝ≥0}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (h : HasHolderMatrixBound (α : ℝ) (M : ℝ) A U) :
    HolderOnWith ((d : ℝ≥0) ^ 2 * M) α (fun x ↦ TauCeti.PDE.matrixBilinearForm (A x)) U := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  rw [dist_eq_norm, ← TauCeti.PDE.matrixBilinearForm_sub]
  calc ‖TauCeti.PDE.matrixBilinearForm (A x - A y)‖
      ≤ ∑ i : Fin d, ∑ j : Fin d, |(A x - A y) i j| :=
        TauCeti.PDE.norm_matrixBilinearForm_le_sum_abs (A x - A y)
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, (M : ℝ) * dist x y ^ (α : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h.2.2.2 x hx y hy i j
    _ = (((d : ℝ≥0) ^ 2 * M : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by simp [sq, mul_assoc]

/-- Domain restriction monotonicity of `HasHolderMatrixBound`. -/
theorem HasHolderMatrixBound.mono_set {α M : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {U V : Set (EuclideanSpace ℝ (Fin d))}
    (h : HasHolderMatrixBound α M A U) (hsub : V ⊆ U) : HasHolderMatrixBound α M A V :=
  ⟨h.1, h.2.1, h.2.2.1, fun x hx y hy ↦ h.2.2.2 x (hsub hx) y (hsub hy)⟩

/-- Seminorm-constant monotonicity of `HasHolderMatrixBound`. -/
theorem HasHolderMatrixBound.mono_const {α M M' : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin d))} (h : HasHolderMatrixBound α M A U) (hle : M ≤ M') :
    HasHolderMatrixBound α M' A U :=
  ⟨h.1, h.2.1, h.2.2.1.trans hle, fun x hx y hy i j ↦
    (h.2.2.2 x hx y hy i j).trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg dist_nonneg α))⟩

/-- Constant matrix fields satisfy `HasHolderMatrixBound α 0` for all $\alpha \in (0, 1]$. -/
theorem hasHolderMatrixBound_const {α : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ 1)
    (A₀ : Matrix (Fin d) (Fin d) ℝ) (U : Set (EuclideanSpace ℝ (Fin d))) :
    HasHolderMatrixBound α 0 (fun _ ↦ A₀) U :=
  ⟨hα_pos, hα_le, le_rfl, fun _ _ _ _ _ _ ↦ by simp⟩

/-- Entrywise continuity on $U$ of any matrix field satisfying `HasHolderMatrixBound α M A U`. -/
theorem HasHolderMatrixBound.continuousOn_entry {α M : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (h : HasHolderMatrixBound α M A U) (i j : Fin d) : ContinuousOn (fun x ↦ A x i j) U := by
  have h' : HasHolderMatrixBound ((⟨α, h.1.le⟩ : ℝ≥0) : ℝ) ((⟨M, h.2.2.1⟩ : ℝ≥0) : ℝ) A U := h
  exact ((hasHolderMatrixBound_coe_iff_holderOnWith.mp h').2.2 i j).continuousOn
    (NNReal.coe_pos.mp h.1)

/-- Entrywise Lipschitz matrix fields on a ball $B_R(x_0)$ ($R > 0$) are $\alpha$-Hölder for
every $\alpha \in (0, 1]$ with constant $L (2 R)^{1 - \alpha}$. -/
theorem HasHolderMatrixBound.of_lipschitz_ball {α L R : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hLip : HasHolderMatrixBound 1 L A (ball x₀ R))
    (hα_pos : 0 < α) (hα_le : α ≤ 1) (hR : 0 < R) :
    HasHolderMatrixBound α (L * (2 * R) ^ (1 - α)) A (ball x₀ R) := by
  refine ⟨hα_pos, hα_le, mul_nonneg hLip.2.2.1 (Real.rpow_nonneg (by positivity) (1 - α)),
    fun x hx y hy i j ↦ ?_⟩
  have h1 := hLip.2.2.2 x hx y hy i j; rw [Real.rpow_one] at h1
  by_cases hxy : dist x y = 0
  · rw [hxy, mul_zero] at h1; rwa [hxy, Real.zero_rpow hα_pos.ne', mul_zero]
  · have hd_pos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hxy)
    have hd_le : dist x y ≤ 2 * R := by
      have hy' : dist x₀ y < R := by rw [dist_comm]; exact mem_ball.mp hy
      linarith [dist_triangle x x₀ y, mem_ball.mp hx]
    have hsplit : dist x y = dist x y ^ (1 - α) * dist x y ^ α := by
      rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
    have hpow := Real.rpow_le_rpow hd_pos.le hd_le (sub_nonneg.mpr hα_le)
    calc |A x i j - A y i j| ≤ L * (dist x y ^ (1 - α) * dist x y ^ α) := hsplit ▸ h1
      _ ≤ L * (2 * R) ^ (1 - α) * dist x y ^ α := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hd_pos.le α)) hLip.2.2.1

/-- Affine dilation scaling of `HasHolderMatrixBound` along $z \mapsto x_0 + r_0 z$
($r_0 \ge 0$) scales the Hölder constant $M$ to $M r_0^\alpha$. -/
theorem HasHolderMatrixBound.comp_add_smul {α M r₀ : ℝ}
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {U V : Set (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)}
    (h : HasHolderMatrixBound α M A U) (hr₀ : 0 ≤ r₀) (hmaps : MapsTo (fun z ↦ x₀ + r₀ • z) V U) :
    HasHolderMatrixBound α (M * r₀ ^ α) (fun z ↦ A (x₀ + r₀ • z)) V := by
  refine ⟨h.1, h.2.1, mul_nonneg h.2.2.1 (Real.rpow_nonneg hr₀ α), fun z hz w hw i j ↦ ?_⟩
  have hdist : dist (x₀ + r₀ • z) (x₀ + r₀ • w) = r₀ * dist z w := by
    rw [dist_add_left, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hr₀]
  calc |A (x₀ + r₀ • z) i j - A (x₀ + r₀ • w) i j|
      ≤ M * dist (x₀ + r₀ • z) (x₀ + r₀ • w) ^ α := h.2.2.2 _ (hmaps hz) _ (hmaps hw) i j
    _ = M * r₀ ^ α * dist z w ^ α := by rw [hdist, Real.mul_rpow hr₀ dist_nonneg, mul_assoc]

/-- The hyperplane step matrix field taking values $I_d$ on $\{x_0 \ge 0\}$ and $2 I_d$ on
$\{x_0 < 0\}$ is symmetric $(\frac{1}{2}, 2)$-uniformly elliptic on $B_1(0)$ ($d \ge 1$). -/
theorem isUniformlyEllipticMatrixField_step (hd : 1 ≤ d) : IsUniformlyEllipticMatrixField (1 / 2)
    (fun x : EuclideanSpace ℝ (Fin d) ↦
      if 0 ≤ x ⟨0, hd⟩ then (1 : Matrix (Fin d) (Fin d) ℝ) else (2 : ℝ) • 1) (ball 0 1) := by
  refine ⟨by norm_num, by norm_num, fun x _ ↦ ?_, fun x _ ξ ↦ ?_⟩
  · dsimp only; split_ifs <;> [exact Matrix.isSymm_one; exact Matrix.isSymm_one.smul 2]
  · dsimp only; split_ifs
    · rw [sum_one_matrix_quad_eq_norm_sq]
      exact ⟨by nlinarith [sq_nonneg ‖ξ‖], by nlinarith [sq_nonneg ‖ξ‖]⟩
    · have h2 : (∑ i : Fin d, ∑ j : Fin d,
          ((2 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ)) i j * ξ i * ξ j) = 2 * ‖ξ‖ ^ 2 := by
        simp_rw [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, ← mul_assoc,
          sum_one_matrix_quad_eq_norm_sq]
      rw [h2]; exact ⟨by nlinarith [sq_nonneg ‖ξ‖], by nlinarith [sq_nonneg ‖ξ‖]⟩

/-- Non-tautology witness: the $\{I_d, 2 I_d\}$ hyperplane step matrix field on $B_1(0)$ ($d \ge 1$)
satisfies `HasHolderMatrixBound` for no $\alpha, M \in \mathbb{R}$. -/
theorem not_hasHolderMatrixBound_step (hd : 1 ≤ d) (α M : ℝ) : ¬ HasHolderMatrixBound α M
    (fun x : EuclideanSpace ℝ (Fin d) ↦
      if 0 ≤ x ⟨0, hd⟩ then (1 : Matrix (Fin d) (Fin d) ℝ) else (2 : ℝ) • 1) (ball 0 1) := by
  intro h
  have hcont := (h.continuousOn_entry ⟨0, hd⟩ ⟨0, hd⟩).continuousAt
    (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont (1 / 2) (by norm_num)
  let t : ℝ := -(min (δ / 2) (1 / 2))
  have ht_neg : t < 0 := neg_lt_zero.mpr (lt_min (half_pos hδ) (by norm_num))
  let y : EuclideanSpace ℝ (Fin d) := t • EuclideanSpace.single ⟨0, hd⟩ 1
  have hy_δ : dist y 0 < δ := by
    rw [dist_zero_right, show ‖y‖ = |t| by simp [y, norm_smul], abs_of_neg ht_neg, neg_neg]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hlt := hclose hy_δ
  have hy_coord : y ⟨0, hd⟩ = t := by simp [y]
  have h0_coord : (0 : EuclideanSpace ℝ (Fin d)) ⟨0, hd⟩ = 0 := rfl
  simp only [hy_coord, not_le.mpr ht_neg, ite_false, Matrix.smul_apply, smul_eq_mul,
    h0_coord, le_refl, ite_true, Matrix.one_apply_eq, Real.dist_eq] at hlt
  norm_num at hlt

end EllipticAndHolderMatrixFields

section WeakDivFormSolutions

open MeasureTheory Metric Set Finset
open scoped ContDiff Gradient InnerProductSpace

variable {d : ℕ}

/-- Distributional $C^1$ weak solution of $\mathrm{div}(A \nabla u) = 0$ on an open subset
$U \subseteq \mathbb{R}^d$: $U$ is open, $u \in C^1(U)$, and
$\int_U \sum_{i, j} A_{ij}(x) \partial_j u(x) \partial_i \psi(x) \, dx = 0$ for every
$\psi \in C_c^\infty(\mathbb{R}^d)$ with $\mathrm{supp}(\psi) \subseteq U$. -/
def IsWeakDivFormSolutionOn (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (U : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ 1 u U ∧ ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      ∫ x in U, (∑ i, ∑ j, A x i j * (fderiv ℝ u x (EuclideanSpace.single j 1)) *
        (fderiv ℝ ψ x (EuclideanSpace.single i 1))) = 0

/-- Definitional equality for `IsWeakDivFormSolutionOn`. -/
theorem isWeakDivFormSolutionOn_def (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) (U : Set (EuclideanSpace ℝ (Fin d))) :
    IsWeakDivFormSolutionOn A u U = (IsOpen U ∧ ContDiffOn ℝ 1 u U ∧
      ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
          ∫ x in U, (∑ i, ∑ j, A x i j * (fderiv ℝ u x (EuclideanSpace.single j 1)) *
            (fderiv ℝ ψ x (EuclideanSpace.single i 1))) = 0) := rfl

/-- Characterization of `IsWeakDivFormSolutionOn` by openness of $U$, $C^1$ regularity on $U$,
and orthogonality against smooth compactly supported test functions in $U$. -/
@[simp, grind =] theorem isWeakDivFormSolutionOn_iff
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))} :
    IsWeakDivFormSolutionOn A u U ↔ IsOpen U ∧ ContDiffOn ℝ 1 u U ∧
      ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
          ∫ x in U, (∑ i, ∑ j, A x i j * (fderiv ℝ u x (EuclideanSpace.single j 1)) *
            (fderiv ℝ ψ x (EuclideanSpace.single i 1))) = 0 := Iff.rfl

private lemma gradient_apply_eq_fderiv_single (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    ∇ f x k = fderiv ℝ f x (EuclideanSpace.single k 1) := by
  have h : ⟪∇ f x, EuclideanSpace.single k (1 : ℝ)⟫_ℝ =
      fderiv ℝ f x (EuclideanSpace.single k 1) := inner_gradient_left
  rwa [EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul] at h

/-- Pointwise identity rewriting the divergence-form weak integrand via
`TauCeti.PDE.matrixBilinearForm (A x) (∇ ψ x) (∇ u x)`. -/
theorem sum_divForm_eq_matrixBilinearForm_gradient
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (u ψ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin d, ∑ j : Fin d, A x i j * (fderiv ℝ u x (EuclideanSpace.single j 1)) *
      (fderiv ℝ ψ x (EuclideanSpace.single i 1))) =
      TauCeti.PDE.matrixBilinearForm (A x) (∇ ψ x) (∇ u x) := by
  rw [TauCeti.PDE.matrixBilinearForm_apply]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← gradient_apply_eq_fderiv_single]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Equivalence between `IsWeakDivFormSolutionOn A u U` and orthogonality of
`TauCeti.PDE.matrixBilinearForm (A x) (∇ ψ x) (∇ u x)` against smooth test functions in $U$. -/
theorem isWeakDivFormSolutionOn_iff_matrixBilinearForm
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))} :
    IsWeakDivFormSolutionOn A u U ↔ IsOpen U ∧ ContDiffOn ℝ 1 u U ∧
      ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
          ∫ x in U, TauCeti.PDE.matrixBilinearForm (A x) (∇ ψ x) (∇ u x) = 0 := by
  rw [isWeakDivFormSolutionOn_iff]; simp_rw [sum_divForm_eq_matrixBilinearForm_gradient]

private lemma fderiv_apply_eq_zero_of_notMem_tsupport_local {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ tsupport ψ) (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ ψ x v = 0 := by rw [fderiv_of_notMem_tsupport ℝ hx, zero_apply]

private lemma hasCompactSupport_fderiv_apply {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsupp : HasCompactSupport ψ) (v : EuclideanSpace ℝ (Fin d)) :
    HasCompactSupport (fun x ↦ fderiv ℝ ψ x v) :=
  HasCompactSupport.of_support_subset_isCompact hsupp.isCompact fun _ hx ↦
    by_contra fun hnx ↦ hx (fderiv_apply_eq_zero_of_notMem_tsupport_local hnx v)

private lemma tsupport_fderiv_apply_subset_tsupport {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (v : EuclideanSpace ℝ (Fin d)) : tsupport (fun x ↦ fderiv ℝ ψ x v) ⊆ tsupport ψ :=
  closure_minimal (fun _ hx ↦ by_contra fun hnx ↦
    hx (fderiv_apply_eq_zero_of_notMem_tsupport_local hnx v)) (isClosed_tsupport ψ)

private lemma integrable_mul_of_continuousOn_tsupport_subset {U : Set (EuclideanSpace ℝ (Fin d))}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U) (hf : ContinuousOn f U)
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) (hg_sub : tsupport g ⊆ U) :
    Integrable (fun x ↦ f x * g x) volume :=
  ((hf.mul hg_cont.continuousOn).continuous_of_tsupport_subset hU
    (tsupport_mul_subset_right.trans hg_sub)).integrable_of_hasCompactSupport hg_supp.mul_left

private lemma setIntegral_divForm_eq_integral
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ) (u ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    {W : Set (EuclideanSpace ℝ (Fin d))} (hsub : tsupport ψ ⊆ W) :
    (∫ x in W, ∑ i, ∑ j, A x i j * (fderiv ℝ u x (EuclideanSpace.single j 1)) *
      (fderiv ℝ ψ x (EuclideanSpace.single i 1))) =
      ∫ x, ∑ i, ∑ j, A x i j * (fderiv ℝ u x (EuclideanSpace.single j 1)) *
        (fderiv ℝ ψ x (EuclideanSpace.single i 1)) :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx ↦ by
    simp [fderiv_apply_eq_zero_of_notMem_tsupport_local (fun hm ↦ hx (hsub hm))]

private lemma continuousOn_fderiv_apply_of_isOpen {U : Set (EuclideanSpace ℝ (Fin d))}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hU : IsOpen U)
    (hw : ∀ x ∈ U, ContDiffAt ℝ 1 w x) (v : EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (fun x ↦ fderiv ℝ w x v) U :=
  hU.continuousOn_iff.mpr fun x hx ↦
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousAt.comp
      (((hw x hx).fderiv_right (m := 0) le_rfl).continuousAt)

/-- Bochner integrability on open $U$ of the divergence-form weak integrand for $u \in C^1(U)$,
entrywise continuous $A$, and $\psi \in C_c^\infty(\mathbb{R}^d)$ supported in $U$. -/
theorem integrableOn_divForm_of_continuousOn
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u ψ : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u U) (hA : ∀ i j, ContinuousOn (fun x ↦ A x i j) U)
    (hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ) (hψ_cs : HasCompactSupport ψ) (hψ_sub : tsupport ψ ⊆ U) :
    IntegrableOn (fun x ↦ ∑ i, ∑ j, A x i j * (fderiv ℝ u x (EuclideanSpace.single j 1)) *
      (fderiv ℝ ψ x (EuclideanSpace.single i 1))) U volume := by
  have hψ_c1 : ContDiff ℝ 1 ψ := hψ_cd.of_le (by simp)
  refine integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_
  have hdu_cont := continuousOn_fderiv_apply_of_isOpen hU
    (fun x hx ↦ hu.contDiffAt (hU.mem_nhds hx)) (EuclideanSpace.single j 1)
  have hdψ_cont : Continuous (fun x ↦ fderiv ℝ ψ x (EuclideanSpace.single i 1)) :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
      (hψ_c1.continuous_fderiv one_ne_zero)
  exact (integrable_mul_of_continuousOn_tsupport_subset hU ((hA i j).mul hdu_cont)
    hdψ_cont (hasCompactSupport_fderiv_apply hψ_cs _)
    ((tsupport_fderiv_apply_subset_tsupport _).trans hψ_sub)).integrableOn

/-- Open-subset restriction of `IsWeakDivFormSolutionOn`. -/
theorem IsWeakDivFormSolutionOn.mono_open {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {U V : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsWeakDivFormSolutionOn A u U) (hV : IsOpen V) (hsub : V ⊆ U) :
    IsWeakDivFormSolutionOn A u V := by
  refine ⟨hV, h.2.1.mono hsub, fun ψ hψ_cd hψ_cs hψ_sub ↦ ?_⟩
  rw [setIntegral_divForm_eq_integral A u ψ hψ_sub,
    ← setIntegral_divForm_eq_integral A u ψ (hψ_sub.trans hsub)]
  exact h.2.2 ψ hψ_cd hψ_cs (hψ_sub.trans hsub)

/-- Every constant scalar function is a weak solution of $\mathrm{div}(A \nabla u) = 0$ on any
open subset $U \subseteq \mathbb{R}^d$. -/
theorem isWeakDivFormSolutionOn_const (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) :
    IsWeakDivFormSolutionOn A (fun _ ↦ c) U := ⟨hU, contDiffOn_const, fun _ _ _ _ ↦ by simp⟩

/-- Scalar-multiple linearity of `IsWeakDivFormSolutionOn`. -/
theorem IsWeakDivFormSolutionOn.const_mul {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsWeakDivFormSolutionOn A u U) (c : ℝ) :
    IsWeakDivFormSolutionOn A (fun x ↦ c * u x) U := by
  rw [isWeakDivFormSolutionOn_iff_matrixBilinearForm] at h ⊢
  refine ⟨h.1, contDiffOn_const.mul h.2.1, fun ψ hψ_cd hψ_cs hψ_sub ↦ ?_⟩
  have hcongr : EqOn (fun x ↦ TauCeti.PDE.matrixBilinearForm (A x) (∇ ψ x) (∇ (c • u) x))
      (fun x ↦ c * TauCeti.PDE.matrixBilinearForm (A x) (∇ ψ x) (∇ u x)) U := fun x _ ↦ by
    simp [TauCeti.gradient_const_smul]
  rw [show (fun x ↦ c * u x) = c • u from rfl, setIntegral_congr_fun h.1.measurableSet hcongr,
    integral_const_mul, h.2.2 ψ hψ_cd hψ_cs hψ_sub, mul_zero]

/-- Additive shift invariance $u \mapsto u + c_0$ of `IsWeakDivFormSolutionOn`. -/
theorem IsWeakDivFormSolutionOn.add_const {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsWeakDivFormSolutionOn A u U) (c₀ : ℝ) :
    IsWeakDivFormSolutionOn A (fun x ↦ u x + c₀) U := by
  refine ⟨h.1, h.2.1.add contDiffOn_const, fun ψ hψ_cd hψ_cs hψ_sub ↦ ?_⟩
  simp_rw [show ∀ x, fderiv ℝ (fun y ↦ u y + c₀) x = fderiv ℝ u x from fun _ ↦ by simp]
  exact h.2.2 ψ hψ_cd hψ_cs hψ_sub

/-- Additive superposition of `IsWeakDivFormSolutionOn` when $A$ has continuous entries on $U$. -/
theorem IsWeakDivFormSolutionOn.add {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u v : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hu : IsWeakDivFormSolutionOn A u U) (hv : IsWeakDivFormSolutionOn A v U)
    (hA : ∀ i j, ContinuousOn (fun x ↦ A x i j) U) :
    IsWeakDivFormSolutionOn A (fun x ↦ u x + v x) U := by
  rw [isWeakDivFormSolutionOn_iff_matrixBilinearForm] at hu hv ⊢
  refine ⟨hu.1, hu.2.1.add hv.2.1, fun ψ hψ_cd hψ_cs hψ_sub ↦ ?_⟩
  have hcongr : EqOn (fun x ↦ TauCeti.PDE.matrixBilinearForm (A x) (∇ ψ x) (∇ (u + v) x))
      (fun x ↦ TauCeti.PDE.matrixBilinearForm (A x) (∇ ψ x) (∇ u x) +
        TauCeti.PDE.matrixBilinearForm (A x) (∇ ψ x) (∇ v x)) U := fun x hx ↦ by
    have hdu := (hu.2.1.contDiffAt (hu.1.mem_nhds hx)).differentiableAt one_ne_zero
    have hdv := (hv.2.1.contDiffAt (hu.1.mem_nhds hx)).differentiableAt one_ne_zero
    dsimp only; rw [TauCeti.gradient_add hdu hdv, map_add]
  have hi_u := integrableOn_divForm_of_continuousOn hu.1 hu.2.1 hA hψ_cd hψ_cs hψ_sub
  have hi_v := integrableOn_divForm_of_continuousOn hu.1 hv.2.1 hA hψ_cd hψ_cs hψ_sub
  simp_rw [sum_divForm_eq_matrixBilinearForm_gradient] at hi_u hi_v
  rw [show (fun x ↦ u x + v x) = u + v from rfl, setIntegral_congr_fun hu.1.measurableSet hcongr,
    integral_add hi_u hi_v, hu.2.2 ψ hψ_cd hψ_cs hψ_sub, hv.2.2 ψ hψ_cd hψ_cs hψ_sub, add_zero]

/-- Variable-coefficient classical-to-weak bridge: on open $U \subseteq \mathbb{R}^d$,
$u \in C^2(U)$, $A_{ij} \in C^1(U)$, and $\sum_i \partial_i(\sum_j A_{ij} \partial_j u) = 0$ on $U$
imply `IsWeakDivFormSolutionOn A u U`. -/
theorem isWeakDivFormSolutionOn_of_fderiv_flux_eq_zero
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hA : ∀ i j, ContDiffOn ℝ 1 (fun x ↦ A x i j) U)
    (hdiv : ∀ x ∈ U, ∑ i : Fin d,
      fderiv ℝ (fun y ↦ ∑ j : Fin d, A y i j * fderiv ℝ u y (EuclideanSpace.single j 1)) x
        (EuclideanSpace.single i 1) = 0) :
    IsWeakDivFormSolutionOn A u U := by
  refine ⟨hU, hu.of_le (by norm_num), fun ψ hψ_cd hψ_cs hψ_sub ↦ ?_⟩
  have hψ_c1 : ContDiff ℝ 1 ψ := hψ_cd.of_le (by simp)
  let flux : Fin d → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun i y ↦ ∑ j : Fin d, A y i j * fderiv ℝ u y (EuclideanSpace.single j 1)
  have hflux_c1 : ∀ (i : Fin d), ∀ x ∈ U, ContDiffAt ℝ 1 (flux i) x := fun i x hx ↦ by
    refine ContDiffAt.sum fun j _ ↦ ((hA i j).contDiffAt (hU.mem_nhds hx)).mul ?_
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j 1)).contDiff.contDiffAt.comp x
      ((hu.contDiffAt (hU.mem_nhds hx)).fderiv_right (m := 1) (by norm_num))
  have hf_cont : ∀ i : Fin d, ContinuousOn (flux i) U := fun i ↦
    hU.continuousOn_iff.mpr fun x hx ↦ (hflux_c1 i x hx).continuousAt
  have hdf_cont : ∀ i, ContinuousOn (fun x ↦ fderiv ℝ (flux i) x (EuclideanSpace.single i 1)) U :=
    fun i ↦ continuousOn_fderiv_apply_of_isOpen hU (hflux_c1 i) (EuclideanSpace.single i 1)
  have hint_lhs : ∀ i : Fin d,
      Integrable (fun x ↦ flux i x * fderiv ℝ ψ x (EuclideanSpace.single i 1)) volume := fun i ↦
    integrable_mul_of_continuousOn_tsupport_subset hU (hf_cont i)
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i 1)).continuous.comp
        (hψ_c1.continuous_fderiv one_ne_zero))
      (hasCompactSupport_fderiv_apply hψ_cs _)
      ((tsupport_fderiv_apply_subset_tsupport _).trans hψ_sub)
  have hint_rhs : ∀ i : Fin d,
      Integrable (fun x ↦ fderiv ℝ (flux i) x (EuclideanSpace.single i 1) * ψ x) volume := fun i ↦
    integrable_mul_of_continuousOn_tsupport_subset hU (hdf_cont i) hψ_c1.continuous hψ_cs hψ_sub
  have hibp_i : ∀ i, ∫ x in U, flux i x * fderiv ℝ ψ x (EuclideanSpace.single i 1) =
      -∫ x in U, fderiv ℝ (flux i) x (EuclideanSpace.single i 1) * ψ x := fun i ↦ by
    let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
    have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := e)
      (hint_rhs i) (hint_lhs i)
      (integrable_mul_of_continuousOn_tsupport_subset hU (hf_cont i) hψ_c1.continuous hψ_cs hψ_sub)
      (fun x hx ↦ (hflux_c1 i x (hψ_sub hx)).differentiableAt one_ne_zero)
      (fun x _ ↦ hψ_c1.differentiable one_ne_zero x)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx ↦ by
          simp [fderiv_apply_eq_zero_of_notMem_tsupport_local fun hm ↦ hx (hψ_sub hm)],
        setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx ↦ by
          simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hψ_sub hm)], hibp]
  have hsum_eq : (fun x ↦ ∑ i : Fin d, ∑ j : Fin d, A x i j *
      (fderiv ℝ u x (EuclideanSpace.single j 1)) * (fderiv ℝ ψ x (EuclideanSpace.single i 1))) =
      fun x ↦ ∑ i : Fin d, flux i x * fderiv ℝ ψ x (EuclideanSpace.single i 1) := by
    ext x; exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hsum_eq, integral_finsetSum _ fun i _ ↦ (hint_lhs i).integrableOn]
  simp_rw [hibp_i, Finset.sum_neg_distrib,
    ← integral_finsetSum _ fun i _ ↦ (hint_rhs i).integrableOn]
  have hzero : EqOn (fun x ↦ ∑ i : Fin d, fderiv ℝ (flux i) x (EuclideanSpace.single i 1) * ψ x)
      (fun _ ↦ (0 : ℝ)) U := fun x hx ↦ by dsimp only; rw [← Finset.sum_mul, hdiv x hx, zero_mul]
  rw [setIntegral_congr_fun hU.measurableSet hzero, integral_zero, neg_zero]

/-- Classical-to-weak harmonic bridge: $u \in C^2(U)$ with $\sum_i \partial_i^2 u = 0$ on open $U$
satisfies `IsWeakDivFormSolutionOn (fun _ ↦ 1) u U`. -/
theorem isWeakDivFormSolutionOn_one_of_laplacian_eq_zero
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U) (hlap : ∀ x ∈ U, ∑ i : Fin d,
      fderiv ℝ (fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1)) x
        (EuclideanSpace.single i 1) = 0) :
    IsWeakDivFormSolutionOn (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) u U := by
  refine isWeakDivFormSolutionOn_of_fderiv_flux_eq_zero hU hu
    (fun _ _ ↦ contDiffOn_const) fun x hx ↦ ?_
  have hflux_eq : ∀ i : Fin d, (fun y ↦ ∑ j : Fin d, (1 : Matrix (Fin d) (Fin d) ℝ) i j *
      fderiv ℝ u y (EuclideanSpace.single j 1)) =
      fun y ↦ fderiv ℝ u y (EuclideanSpace.single i 1) := fun i ↦ by ext y; simp [Matrix.one_apply]
  simp_rw [hflux_eq]; exact hlap x hx

/-- Every affine function $x \mapsto \langle v, x \rangle + c_0$ satisfies
`IsWeakDivFormSolutionOn (fun _ ↦ A₀) · U` on any open $U \subseteq \mathbb{R}^d$. -/
theorem isWeakDivFormSolutionOn_const_matrix_inner_add_const
    (A₀ : Matrix (Fin d) (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)) (c₀ : ℝ)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) :
    IsWeakDivFormSolutionOn (fun _ ↦ A₀) (fun x ↦ ⟪v, x⟫_ℝ + c₀) U := by
  have hu_smooth : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪v, x⟫_ℝ + c₀) :=
    ((innerSL ℝ v).contDiff).add contDiff_const
  refine isWeakDivFormSolutionOn_of_fderiv_flux_eq_zero hU hu_smooth.contDiffOn
    (fun _ _ ↦ contDiffOn_const) fun x _ ↦ ?_
  have hconst : ∀ i : Fin d, (fun y : EuclideanSpace ℝ (Fin d) ↦
      ∑ j : Fin d, A₀ i j * fderiv ℝ (fun z ↦ ⟪v, z⟫_ℝ + c₀) y (EuclideanSpace.single j 1)) =
      fun _ ↦ ∑ j : Fin d, A₀ i j * ⟪v, EuclideanSpace.single j 1⟫_ℝ := fun i ↦ by
    ext y; have hfd : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪v, z⟫_ℝ + c₀)
      (innerSL ℝ v) y := ((innerSL ℝ v).hasFDerivAt).add_const c₀
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hfd.fderiv]; rfl
  simp_rw [hconst]; simp

/-- Affine translation and positive dilation invariance of `IsWeakDivFormSolutionOn` under
$z \mapsto x_0 + r_0 z$ ($r_0 > 0$). -/
theorem IsWeakDivFormSolutionOn.comp_add_smul
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {U V : Set (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ} (h : IsWeakDivFormSolutionOn A u U) (hr₀ : 0 < r₀)
    (hV : IsOpen V) (hmaps : MapsTo (fun z ↦ x₀ + r₀ • z) V U) :
    IsWeakDivFormSolutionOn (fun z ↦ A (x₀ + r₀ • z)) (fun z ↦ u (x₀ + r₀ • z)) V := by
  let T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun z ↦ x₀ + r₀ • z
  let Tinv : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ r₀⁻¹ • (y - x₀)
  have hT_cd : ContDiff ℝ (⊤ : ℕ∞) T :=
    (contDiff_const (c := x₀)).add ((contDiff_const (c := r₀)).smul contDiff_id)
  have hTinv_cd : ContDiff ℝ (⊤ : ℕ∞) Tinv :=
    (contDiff_const (c := r₀⁻¹)).smul (contDiff_id.sub (contDiff_const (c := x₀)))
  let hHomeo : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    { toFun := T, invFun := Tinv
      left_inv := fun z ↦ by simp [T, Tinv, inv_smul_smul₀ hr₀.ne']
      right_inv := fun y ↦ by simp [T, Tinv, smul_inv_smul₀ hr₀.ne']
      continuous_toFun := hT_cd.continuous, continuous_invFun := hTinv_cd.continuous }
  refine ⟨hV, h.2.1.comp (hT_cd.of_le (by simp)).contDiffOn hmaps, fun ψ hψ_cd hψ_cs hψ_sub ↦ ?_⟩
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := ψ ∘ Tinv
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) φ := hψ_cd.comp hTinv_cd
  have hφ_cs : HasCompactSupport φ := hψ_cs.comp_homeomorph hHomeo.symm
  have hpre : tsupport φ ⊆ hHomeo '' tsupport ψ :=
    closure_minimal (fun y hy ↦ ⟨Tinv y, subset_tsupport ψ hy, hHomeo.right_inv y⟩)
      (hHomeo.isClosedMap _ (isClosed_tsupport ψ))
  have hφ_tsupp : tsupport φ ⊆ U := hpre.trans ((image_mono hψ_sub).trans hmaps.image_subset)
  let G : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    ∑ i, ∑ j, A y i j * (fderiv ℝ u y (EuclideanSpace.single j 1)) *
      (fderiv ℝ φ y (EuclideanSpace.single i 1))
  have hV_eq : (∫ z in V, ∑ i, ∑ j, A (x₀ + r₀ • z) i j *
      (fderiv ℝ (fun w ↦ u (x₀ + r₀ • w)) z (EuclideanSpace.single j 1)) *
      (fderiv ℝ ψ z (EuclideanSpace.single i 1))) = ∫ z, r₀ ^ 2 * G (x₀ + r₀ • z) := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ tsupport ψ
      · have hdu := (h.2.1.contDiffAt (h.1.mem_nhds (hmaps (hψ_sub hz)))).differentiableAt
          one_ne_zero
        have hdT := ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul r₀).const_add x₀
        have hfdu : fderiv ℝ (fun w ↦ u (x₀ + r₀ • w)) z = r₀ • fderiv ℝ u (T z) := by
          have hc := (hdu.hasFDerivAt.comp z hdT).fderiv
          ext v; simpa [Function.comp_def, T, FunLike.coe_smul] using DFunLike.congr_fun hc v
        have hdTinv := ((hasFDerivAt_id (𝕜 := ℝ) (T z)).sub_const x₀).const_smul r₀⁻¹
        have hTinvT : Tinv (T z) = z := hHomeo.left_inv z
        have hdψ_Tz : HasFDerivAt ψ (fderiv ℝ ψ z) (Tinv (T z)) :=
          hTinvT.symm ▸ ((hψ_cd.differentiable (by simp)) z).hasFDerivAt
        have hfdψ_eq : fderiv ℝ ψ z = r₀ • fderiv ℝ φ (T z) := by
          have hc := (hdψ_Tz.comp (T z) hdTinv).fderiv
          have hfdφ : fderiv ℝ φ (T z) = r₀⁻¹ • fderiv ℝ ψ z := by
            ext v; simpa [FunLike.coe_smul] using DFunLike.congr_fun hc v
          rw [hfdφ, smul_inv_smul₀ hr₀.ne']
        dsimp only [G, T] at hfdu hfdψ_eq ⊢; rw [hfdu, hfdψ_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
      · have hTz : x₀ + r₀ • z ∉ tsupport φ := fun hm ↦ by
          obtain ⟨w, hw, hw_eq⟩ := hpre hm; exact hz (hHomeo.injective hw_eq ▸ hw)
        simp [G, fderiv_apply_eq_zero_of_notMem_tsupport_local hz,
          fderiv_apply_eq_zero_of_notMem_tsupport_local hTz]
    · intro z hzV; simp [fderiv_apply_eq_zero_of_notMem_tsupport_local fun hm ↦ hzV (hψ_sub hm)]
  rw [hV_eq, integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume (fun w ↦ G (x₀ + w)) r₀ (hR := hr₀.le),
    smul_eq_mul, integral_add_left_eq_self (fun y ↦ G y) x₀,
    ← setIntegral_divForm_eq_integral A u φ hφ_tsupp,
    h.2.2 φ hφ_cd hφ_cs hφ_tsupp, mul_zero, mul_zero]

/-- Equivalence of `IsWeakDivFormSolutionOn` under $z \mapsto x_0 + r_0 z$ ($r_0 > 0$) between
$V$ and its affine image $(z \mapsto x_0 + r_0 z) '' V$. -/
theorem isWeakDivFormSolutionOn_comp_add_smul_iff
    {A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u : EuclideanSpace ℝ (Fin d) → ℝ} {V : Set (EuclideanSpace ℝ (Fin d))}
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ : ℝ} (hr₀ : 0 < r₀) :
    IsWeakDivFormSolutionOn (fun z ↦ A (x₀ + r₀ • z)) (fun z ↦ u (x₀ + r₀ • z)) V ↔
      IsWeakDivFormSolutionOn A u ((fun z ↦ x₀ + r₀ • z) '' V) := by
  let Φ : EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    { toFun := fun z ↦ x₀ + r₀ • z, invFun := fun y ↦ -(r₀⁻¹ • x₀) + r₀⁻¹ • y
      left_inv := fun z ↦ by simp [smul_add, inv_smul_smul₀ hr₀.ne']
      right_inv := fun y ↦ by simp [smul_add, smul_inv_smul₀ hr₀.ne']
      continuous_toFun := (continuous_id'.const_smul r₀).const_add x₀
      continuous_invFun := (continuous_id'.const_smul r₀⁻¹).const_add (-(r₀⁻¹ • x₀)) }
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_add_smul hr₀
    (Φ.injective.preimage_image V ▸ h.1.preimage Φ.continuous) (mapsTo_image Φ V)⟩
  have hmaps : MapsTo (fun y ↦ -(r₀⁻¹ • x₀) + r₀⁻¹ • y) ((fun z ↦ x₀ + r₀ • z) '' V) V := by
    rintro _ ⟨z, hz, rfl⟩; simpa [smul_add, inv_smul_smul₀ hr₀.ne'] using hz
  have hc := h.comp_add_smul (inv_pos.mpr hr₀) (Φ.isOpenMap V h.1) hmaps
  have hA : (fun y ↦ A (x₀ + r₀ • (-(r₀⁻¹ • x₀) + r₀⁻¹ • y))) = A :=
    funext fun y ↦ congrArg A (Φ.right_inv y)
  have hu : (fun y ↦ u (x₀ + r₀ • (-(r₀⁻¹ • x₀) + r₀⁻¹ • y))) = u :=
    funext fun y ↦ congrArg u (Φ.right_inv y)
  rwa [hA, hu] at hc

/-- Non-tautology witness: for $d \ge 1$, the smooth quadratic function $u(x) = x_0^2$ is not a
weak solution of $\mathrm{div}(I_d \nabla u) = 0$ on $B_1(0) \subseteq \mathbb{R}^d$. -/
theorem not_isWeakDivFormSolutionOn_one_sq_coord (hd : 1 ≤ d) :
    ¬ IsWeakDivFormSolutionOn (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
        (fun x : EuclideanSpace ℝ (Fin d) ↦ (x ⟨0, hd⟩) ^ 2) (ball 0 1) := by
  intro hsol
  let i₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  let B : ContDiffBump (0 : EuclideanSpace ℝ (Fin d)) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := B
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := B.contDiff
  have hψ_c1 : ContDiff ℝ 1 ψ := hψ_cd.of_le (by simp)
  have hψ_cs : HasCompactSupport ψ := B.hasCompactSupport
  have hψ_sub : tsupport ψ ⊆ ball (0 : EuclideanSpace ℝ (Fin d)) 1 := by
    rw [B.tsupport_eq]; exact closedBall_subset_ball (by norm_num)
  have hweak := hsol.2.2 ψ hψ_cd hψ_cs hψ_sub
  rw [setIntegral_divForm_eq_integral _ _ _ hψ_sub] at hweak
  have hdu : ∀ x : EuclideanSpace ℝ (Fin d),
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ (y i₀) ^ 2) x =
        (2 * x i₀) • EuclideanSpace.proj (𝕜 := ℝ) i₀ := fun x ↦ by
    have hp := (EuclideanSpace.proj (𝕜 := ℝ) i₀).hasFDerivAt (x := x)
    have hmul := (hp.mul hp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ sq (y i₀))
    have hL : x i₀ • EuclideanSpace.proj (𝕜 := ℝ) i₀ + x i₀ • EuclideanSpace.proj (𝕜 := ℝ) i₀ =
        (2 * x i₀) • EuclideanSpace.proj (𝕜 := ℝ) i₀ := by ext v; simp; ring
    exact (hL ▸ hmul).fderiv
  have hint_eq : (fun x : EuclideanSpace ℝ (Fin d) ↦ ∑ i, ∑ j,
      (1 : Matrix (Fin d) (Fin d) ℝ) i j *
        (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ (y i₀) ^ 2) x (EuclideanSpace.single j 1)) *
        (fderiv ℝ ψ x (EuclideanSpace.single i 1))) =
      fun x ↦ (2 * x i₀) * fderiv ℝ ψ x e₀ := by
    ext x; simp [hdu, Matrix.one_apply, e₀]
  rw [hint_eq] at hweak
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ 2 * x i₀
  have hf_fderiv : ∀ x, HasFDerivAt f ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) i₀) x := fun x ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i₀).hasFDerivAt (x := x)).const_mul 2
  have hdf_e₀ : ∀ x, fderiv ℝ f x e₀ = 2 := fun x ↦ by
    rw [(hf_fderiv x).fderiv]; simp [e₀]
  have hf_cont : Continuous f := continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i₀).continuous
  have hdψ_cont : Continuous (fun x ↦ fderiv ℝ ψ x e₀) :=
    (ContinuousLinearMap.apply ℝ ℝ e₀).continuous.comp (hψ_c1.continuous_fderiv one_ne_zero)
  have h1 : Integrable (fun x ↦ fderiv ℝ f x e₀ * ψ x) volume := by
    simp_rw [hdf_e₀]
    exact (B.continuous.integrable_of_hasCompactSupport hψ_cs).const_mul 2
  have h2 : Integrable (fun x ↦ f x * fderiv ℝ ψ x e₀) volume :=
    (hf_cont.mul hdψ_cont).integrable_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hψ_cs e₀).mul_left
  have h3 : Integrable (fun x ↦ f x * ψ x) volume :=
    (hf_cont.mul B.continuous).integrable_of_hasCompactSupport hψ_cs.mul_left
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := e₀) h1 h2 h3
    (fun x _ ↦ (hf_fderiv x).differentiableAt) (fun x _ ↦ hψ_c1.differentiable one_ne_zero x)
  simp_rw [hdf_e₀, integral_const_mul] at hibp
  have hzero : ∫ x, ψ x = 0 := by linarith [hweak.symm.trans hibp]
  have hpos : 0 < ∫ x, ψ x := by
    rw [integral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall B.nonneg')
      (B.continuous.integrable_of_hasCompactSupport hψ_cs)]
    have hV_open : IsOpen {x : EuclideanSpace ℝ (Fin d) | 0 < ψ x} :=
      isOpen_lt continuous_const B.continuous
    have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ {x | 0 < ψ x} := by
      change 0 < B 0
      rw [B.one_of_mem_closedBall (mem_closedBall_self (by norm_num))]
      exact zero_lt_one
    exact lt_of_lt_of_le (hV_open.measure_pos volume ⟨0, h0_mem⟩)
      (measure_mono fun _ hx ↦ hx.ne')
  linarith

end WeakDivFormSolutions

section CriticalAndSingularSets

open Metric Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Interior critical set $\mathcal{C}(u, U) = \{x \in U : Du(x) = 0\}$ of a real-valued
function $u : E \to \mathbb{R}$ on a subset $U$ of a real normed space $E$. -/
def ellipticCriticalSet (u : E → ℝ) (U : Set E) : Set E := {x : E | x ∈ U ∧ fderiv ℝ u x = 0}

/-- Definitional equality for `ellipticCriticalSet`. -/
theorem ellipticCriticalSet_def (u : E → ℝ) (U : Set E) :
    ellipticCriticalSet u U = {x : E | x ∈ U ∧ fderiv ℝ u x = 0} := rfl

/-- Membership in `ellipticCriticalSet u U` holds iff $x \in U$ and $Du(x) = 0$. -/
@[simp, grind =] theorem mem_ellipticCriticalSet_iff {u : E → ℝ} {U : Set E} {x : E} :
    x ∈ ellipticCriticalSet u U ↔ x ∈ U ∧ fderiv ℝ u x = 0 := Iff.rfl

/-- At any point $x$ where $u : E \to \mathbb{R}$ is Fréchet differentiable,
$x \in \mathcal{C}(u, U)$ iff $x \in U$ and $u$ has classical Fréchet derivative $0$ at $x$. -/
theorem mem_ellipticCriticalSet_iff_hasFDerivAt_zero {u : E → ℝ} {U : Set E} {x : E}
    (hu : DifferentiableAt ℝ u x) :
    x ∈ ellipticCriticalSet u U ↔ x ∈ U ∧ HasFDerivAt (𝕜 := ℝ) u 0 x :=
  ⟨fun ⟨hxU, hf0⟩ ↦ ⟨hxU, hf0 ▸ hu.hasFDerivAt⟩, fun ⟨hxU, h0⟩ ↦ ⟨hxU, h0.fderiv⟩⟩

/-- On an open set $U \subseteq E$ where $u : E \to \mathbb{R}$ is differentiable,
`ellipticCriticalSet u U` agrees with the set of genuinely differentiable critical points. -/
theorem ellipticCriticalSet_eq_of_differentiableOn {u : E → ℝ} {U : Set E}
    (hU : IsOpen U) (hu : DifferentiableOn ℝ u U) : ellipticCriticalSet u U =
      {x : E | x ∈ U ∧ DifferentiableAt ℝ u x ∧ fderiv ℝ u x = 0} := by
  ext x; simp only [mem_ellipticCriticalSet_iff, Set.mem_ofPred_eq]
  exact ⟨fun ⟨hxU, hfd⟩ ↦ ⟨hxU, (hu x hxU).differentiableAt (hU.mem_nhds hxU), hfd⟩,
    fun ⟨hxU, _, hfd⟩ ↦ ⟨hxU, hfd⟩⟩

/-- Every critical point in `ellipticCriticalSet u U` belongs to $U$. -/
theorem ellipticCriticalSet_subset (u : E → ℝ) (U : Set E) :
    ellipticCriticalSet u U ⊆ U := fun _ hx ↦ hx.1

/-- Monotonicity of `ellipticCriticalSet u` with respect to domain inclusion $U \subseteq V$. -/
theorem ellipticCriticalSet_mono {u : E → ℝ} {U V : Set E} (hUV : U ⊆ V) :
    ellipticCriticalSet u U ⊆ ellipticCriticalSet u V := fun _ hx ↦ ⟨hUV hx.1, hx.2⟩

/-- Critical-set restriction identity $\mathcal{C}(u, U \cap V) = \mathcal{C}(u, U) \cap V$. -/
@[simp] theorem ellipticCriticalSet_inter_left (u : E → ℝ) (U V : Set E) :
    ellipticCriticalSet u (U ∩ V) = ellipticCriticalSet u U ∩ V := by ext x; simp [and_right_comm]

/-- Affine-value and domain-rescaling formula for the Fréchet derivative of
$w \mapsto c \, u(x_0 + r_0 w) + c_0$ on a real normed space $E$. -/
theorem fderiv_const_mul_comp_add_smul_add_const (u : E → ℝ) (x₀ z : E) (r₀ c c₀ : ℝ) :
    fderiv ℝ (fun w ↦ c * u (x₀ + r₀ • w) + c₀) z = (c * r₀) • fderiv ℝ u (x₀ + r₀ • z) := by
  rcases eq_or_ne r₀ 0 with rfl | hr₀
  · simp
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  let T : E → E := fun w ↦ x₀ + r₀ • w
  let Tinv : E → E := fun y ↦ r₀⁻¹ • (y - x₀)
  let g : E → ℝ := fun w ↦ c * u (T w) + c₀
  have hdT : HasFDerivAt T (r₀ • ContinuousLinearMap.id ℝ E) z :=
    ((hasFDerivAt_id z).const_smul r₀).const_add x₀
  by_cases hdu : DifferentiableAt ℝ u (T z)
  · have hg : HasFDerivAt g
        (c • ((fderiv ℝ u (T z)).comp (r₀ • ContinuousLinearMap.id ℝ E))) z := by
      simpa [g, Function.comp_def] using ((hdu.hasFDerivAt.comp z hdT).const_mul c).add_const c₀
    ext v
    simpa [g, T, FunLike.coe_smul, smul_eq_mul, mul_assoc] using DFunLike.congr_fun hg.fderiv v
  · have hng : ¬ DifferentiableAt ℝ g z := fun hdg ↦ hdu <| by
      have hdTinv : HasFDerivAt Tinv (r₀⁻¹ • ContinuousLinearMap.id ℝ E) (T z) :=
        ((hasFDerivAt_id (T z)).sub_const x₀).const_smul r₀⁻¹
      have hTinvT : Tinv (T z) = z := by simp [T, Tinv, inv_smul_smul₀ hr₀]
      have hdg' : DifferentiableAt ℝ g (Tinv (T z)) := hTinvT.symm ▸ hdg
      have hcomp : DifferentiableAt ℝ (fun y ↦ c⁻¹ * (g (Tinv y) - c₀)) (T z) :=
        ((DifferentiableAt.comp (T z) hdg' hdTinv.differentiableAt).sub_const c₀).const_mul c⁻¹
      rwa [show (fun y ↦ c⁻¹ * (g (Tinv y) - c₀)) = u by
        ext y; simp [g, T, Tinv, smul_inv_smul₀ hr₀, inv_mul_cancel_left₀ hc]] at hcomp
    rw [fderiv_zero_of_not_differentiableAt hng, fderiv_zero_of_not_differentiableAt hdu, smul_zero]

/-- Invariance of `ellipticCriticalSet` on a real normed space $E$ under
$w \mapsto c \, u(x_0 + r_0 w) + c_0$ when $r_0 \ne 0$ and $c \ne 0$. -/
theorem mem_ellipticCriticalSet_comp_add_smul_iff (u : E → ℝ) (V : Set E) (x₀ z : E)
    {r₀ c : ℝ} (hr₀ : r₀ ≠ 0) (hc : c ≠ 0) (c₀ : ℝ) :
    z ∈ ellipticCriticalSet (fun w ↦ c * u (x₀ + r₀ • w) + c₀) V ↔
      z ∈ V ∧ fderiv ℝ u (x₀ + r₀ • z) = 0 := by
  rw [mem_ellipticCriticalSet_iff, fderiv_const_mul_comp_add_smul_add_const u x₀ z r₀ c c₀]
  simp [mul_ne_zero hc hr₀]

private lemma mem_ball_add_smul_iff {x₀ z : E} {r₀ ρ : ℝ} (hr₀ : 0 < r₀) :
    x₀ + r₀ • z ∈ ball x₀ (ρ * r₀) ↔ z ∈ ball 0 ρ := by
  rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr₀, mem_ball_zero_iff]
  exact ⟨fun h ↦ lt_of_mul_lt_mul_left (by linarith) hr₀.le,
    fun h ↦ by linarith [mul_lt_mul_of_pos_left h hr₀]⟩

/-- Pushing forward the rescaled critical set in $B_R(0) \cap B_r(0)$ on a real normed space $E$
by $z \mapsto x_0 + r_0 z$ ($r_0 > 0$, $c \ne 0$) yields the critical set in
$B_{R r_0}(x_0) \cap B_{r r_0}(x_0)$. -/
theorem image_add_smul_ellipticCriticalSet_inter_ball (u : E → ℝ) (x₀ : E)
    {r₀ c R r : ℝ} (hr₀ : 0 < r₀) (hc : c ≠ 0) (c₀ : ℝ) : (fun z ↦ x₀ + r₀ • z) ''
      (ellipticCriticalSet (fun z ↦ c * u (x₀ + r₀ • z) + c₀) (ball 0 R) ∩ ball 0 r) =
      ellipticCriticalSet u (ball x₀ (R * r₀)) ∩ ball x₀ (r * r₀) := by
  ext y; constructor
  · rintro ⟨z, ⟨hzC, hzr⟩, rfl⟩
    rw [mem_ellipticCriticalSet_comp_add_smul_iff u (ball 0 R) x₀ z hr₀.ne' hc c₀] at hzC
    exact ⟨⟨(mem_ball_add_smul_iff hr₀).mpr hzC.1, hzC.2⟩, (mem_ball_add_smul_iff hr₀).mpr hzr⟩
  · rintro ⟨⟨hyR, hy0⟩, hyr⟩
    have hy_eq : x₀ + r₀ • (r₀⁻¹ • (y - x₀)) = y := by simp [smul_inv_smul₀ hr₀.ne']
    refine ⟨r₀⁻¹ • (y - x₀), ⟨?_, (mem_ball_add_smul_iff hr₀).mp (hy_eq.symm ▸ hyr)⟩, hy_eq⟩
    rw [mem_ellipticCriticalSet_comp_add_smul_iff u (ball 0 R) x₀ _ hr₀.ne' hc c₀, hy_eq]
    exact ⟨(mem_ball_add_smul_iff hr₀).mp (hy_eq.symm ▸ hyR), hy0⟩

/-- Interior singular set $\mathcal{S}(u, U) = \{x \in U : u(x) = 0 \text{ and } Du(x) = 0\}$ of
a real-valued function $u : E \to \mathbb{R}$ on a subset $U$ of a real normed space $E$. -/
def ellipticSingularSet (u : E → ℝ) (U : Set E) : Set E :=
  {x : E | x ∈ U ∧ u x = 0 ∧ fderiv ℝ u x = 0}

/-- Definitional equality for `ellipticSingularSet`. -/
theorem ellipticSingularSet_def (u : E → ℝ) (U : Set E) :
    ellipticSingularSet u U = {x : E | x ∈ U ∧ u x = 0 ∧ fderiv ℝ u x = 0} := rfl

/-- Membership in `ellipticSingularSet u U` holds iff $x \in U$, $u(x) = 0$, and $Du(x) = 0$. -/
@[simp, grind =] theorem mem_ellipticSingularSet_iff {u : E → ℝ} {U : Set E} {x : E} :
    x ∈ ellipticSingularSet u U ↔ x ∈ U ∧ u x = 0 ∧ fderiv ℝ u x = 0 := Iff.rfl

/-- Every singular point of $u$ in $U$ belongs to the critical set of $u$ in $U$. -/
theorem ellipticSingularSet_subset_ellipticCriticalSet (u : E → ℝ) (U : Set E) :
    ellipticSingularSet u U ⊆ ellipticCriticalSet u U := fun _ hx ↦ ⟨hx.1, hx.2.2⟩

/-- Closure-relative critical set $\mathcal{C}_{\overline{D}}(u) = \{x \in \overline{D} :
D_{\overline{D}} u(x) = 0\}$ of $u : E \to \mathbb{R}$ on a real normed space $E$. -/
def boundaryCriticalSet (u : E → ℝ) (D : Set E) : Set E :=
  {x : E | x ∈ closure D ∧ fderivWithin ℝ u (closure D) x = 0}

/-- Definitional equality for `boundaryCriticalSet`. -/
theorem boundaryCriticalSet_def (u : E → ℝ) (D : Set E) :
    boundaryCriticalSet u D = {x : E | x ∈ closure D ∧ fderivWithin ℝ u (closure D) x = 0} := rfl

/-- A point $x \in E$ belongs to `boundaryCriticalSet u D` if and only if $x \in \overline{D}$
and $D_{\overline{D}} u(x) = 0$. -/
@[simp, grind =] theorem mem_boundaryCriticalSet_iff {u : E → ℝ} {D : Set E} {x : E} :
    x ∈ boundaryCriticalSet u D ↔ x ∈ closure D ∧ fderivWithin ℝ u (closure D) x = 0 := Iff.rfl

/-- On an open set $D \subseteq E$, the intersection of `boundaryCriticalSet u D` with $D$
coincides with `ellipticCriticalSet u D`. -/
theorem boundaryCriticalSet_inter_eq_ellipticCriticalSet_of_isOpen
    {u : E → ℝ} {D : Set E} (hD : IsOpen D) :
    boundaryCriticalSet u D ∩ D = ellipticCriticalSet u D := by
  ext x; refine ⟨fun ⟨⟨_, hfw⟩, hxD⟩ ↦ ⟨hxD, ?_⟩, fun ⟨hxD, hf⟩ ↦ ⟨⟨subset_closure hxD, ?_⟩, hxD⟩⟩
  · rwa [fderivWithin_of_mem_nhds (Filter.mem_of_superset (hD.mem_nhds hxD) subset_closure)] at hfw
  · rw [fderivWithin_of_mem_nhds (Filter.mem_of_superset (hD.mem_nhds hxD) subset_closure), hf]

/-- Characterization of `boundaryCriticalSet u D` given `HasFDerivWithinAt u (g x) (closure D) x`
and `UniqueDiffWithinAt ℝ (closure D) x` on $\overline{D}$. -/
theorem boundaryCriticalSet_eq_of_hasFDerivWithinAt {u : E → ℝ} {D : Set E} {g : E → (E →L[ℝ] ℝ)}
    (huniq : ∀ x ∈ closure D, UniqueDiffWithinAt ℝ (closure D) x)
    (hg : ∀ x ∈ closure D, HasFDerivWithinAt u (g x) (closure D) x) :
    boundaryCriticalSet u D = {x : E | x ∈ closure D ∧ g x = 0} := by
  ext x; exact ⟨fun ⟨hx, hfw⟩ ↦ ⟨hx, by rwa [(hg x hx).fderivWithin (huniq x hx)] at hfw⟩,
    fun ⟨hx, hgx⟩ ↦ ⟨hx, by rw [(hg x hx).fderivWithin (huniq x hx), hgx]⟩⟩

/-- Closedness of `boundaryCriticalSet u D` when $u$ admits a continuous derivative field $g$ up
to $\overline{D}$ with `UniqueDiffWithinAt ℝ (closure D)`. -/
theorem isClosed_boundaryCriticalSet_of_continuousOn {u : E → ℝ} {D : Set E} {g : E → (E →L[ℝ] ℝ)}
    (huniq : ∀ x ∈ closure D, UniqueDiffWithinAt ℝ (closure D) x)
    (hg : ∀ x ∈ closure D, HasFDerivWithinAt u (g x) (closure D) x)
    (hcont : ContinuousOn g (closure D)) : IsClosed (boundaryCriticalSet u D) := by
  rw [boundaryCriticalSet_eq_of_hasFDerivWithinAt huniq hg]
  exact hcont.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton

end CriticalAndSingularSets

section CriticalSetHilbertGradient

open scoped Gradient

/-- On a real Hilbert space $F$, $x \in \mathcal{C}(u, U)$ iff $x \in U$ and $\nabla u(x) = 0$. -/
theorem mem_ellipticCriticalSet_iff_gradient {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {u : F → ℝ} {U : Set F} {x : F} :
    x ∈ ellipticCriticalSet u U ↔ x ∈ U ∧ ∇ u x = 0 := by
  rw [mem_ellipticCriticalSet_iff, TauCeti.gradient_eq_zero_iff]

end CriticalSetHilbertGradient
