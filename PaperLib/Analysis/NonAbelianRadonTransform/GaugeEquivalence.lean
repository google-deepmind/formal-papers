module

public import PaperLib.Analysis.NonAbelianRadonTransform.RayTransport

import PaperLib.Analysis.RadonTransform.AttenuatedSlice
import TauCeti.Analysis.Calculus.ContDiff.Matrix
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Fourier.Decay

/-!
# Planar Gauge Equivalence, Rigidity, and Abelian Uniqueness for Non-Abelian Radon Transforms

Develops smooth compactly trivialized $\mathrm{GL}_n(\mathbb{R})$ planar gauge transformations
`MeasureTheory.IsIntertwiningPlanarGauge` and planar gauge equivalence
`MeasureTheory.IsPlanarGaugeEquivalent` on connection-plus-Higgs triples $(A_1, A_2, A_0)$ on
$\mathbb{R}^2$. Establishes equivalence-relation laws, directional gauge covariance, incoming ray
intertwining $\Sigma_B(x, \xi) = g(x)\,\Sigma_A(x, \xi)$, scattering invariance
$S(B)(x, \xi) = S(A)(x, \xi)$, uniqueness of intertwining gauge transformations, exterior support
shrinking to the connection support, pure-Higgs rigidity $A_0 = B_0$, and unconditional planar
gauge uniqueness in ranks $n = 0$ and $n = 1$ ($n \le 1$) via $\xi \leftrightarrow -\xi$ parity
separation, Fourier-slice inversion, and horizontal Poincaré line integration.

## Main declarations

- `MeasureTheory.IsIntertwiningPlanarGauge`, `MeasureTheory.IsPlanarGaugeEquivalent`,
  `MeasureTheory.IsIntertwiningPlanarGauge.planarConnectionHiggsPotential_eq`,
  `MeasureTheory.IsIntertwiningPlanarGauge.planarConnectionHiggsPotential_mul_eq`.
- `MeasureTheory.isIntertwiningPlanarGauge_one`, `MeasureTheory.IsPlanarGaugeEquivalent.refl`,
  `MeasureTheory.IsIntertwiningPlanarGauge.symm`, `MeasureTheory.IsPlanarGaugeEquivalent.symm`,
  `MeasureTheory.IsIntertwiningPlanarGauge.trans`, `MeasureTheory.IsPlanarGaugeEquivalent.trans`,
  `MeasureTheory.IsIntertwiningPlanarGauge.contDiff_of_contDiff`,
  `MeasureTheory.IsIntertwiningPlanarGauge.continuous_of_continuous`,
  `MeasureTheory.IsIntertwiningPlanarGauge.hasCompactSupport_of_hasCompactSupport`.
- `MeasureTheory.IsIntertwiningPlanarGauge.planarRayFundamentalMatrix_eq`,
  `MeasureTheory.IsIntertwiningPlanarGauge.planarNonAbelianRadonTransform_eq`,
  `MeasureTheory.IsPlanarGaugeEquivalent.planarNonAbelianRadonTransform_eq`,
  `MeasureTheory.IsIntertwiningPlanarGauge.eq_planarRayFundamentalMatrix_mul_inv`,
  `MeasureTheory.IsIntertwiningPlanarGauge.eq_of_continuous_of_hasCompactSupport`.
- `MeasureTheory.IsIntertwiningPlanarGauge.eq_one_of_norm_ge`,
  `MeasureTheory.IsIntertwiningPlanarGauge.fderiv_eq_zero_of_zero_zero`,
  `MeasureTheory.IsIntertwiningPlanarGauge.eq_one_of_zero_zero`,
  `MeasureTheory.IsIntertwiningPlanarGauge.higgs_eq_of_zero_zero`,
  `MeasureTheory.isPlanarGaugeEquivalent_zero_zero_iff`.
- `MeasureTheory.isPlanarGaugeEquivalent_zero`,
  `MeasureTheory.isPlanarGaugeEquivalent_one_of_planarNonAbelianRadonTransform_eq`,
  `MeasureTheory.isPlanarGaugeEquivalent_of_le_one`,
  `MeasureTheory.isPlanarGaugeEquivalent_iff_of_le_one`.

## References

* Naeem M. Desai, William R. B. Lionheart, Morten Sales, Markus Strobl, Søren Schmidt,
  *Polarimetric Neutron Tomography of Magnetic Fields: Uniqueness of Solution and
  Reconstruction*, arXiv:1903.10884 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory

open Set Filter
open scoped Matrix Matrix.Norms.L2Operator Topology FourierTransform RealInnerProductSpace

/-! ### 1. Planar Gauge Equivalence and Directional Intertwining -/

section Definitions
variable {n : ℕ}

/-- Predicate that $g \in C^\infty(\mathbb{R}^2; M_n(\mathbb{R}))$ is an intertwining planar gauge
transformation from $(A_1, A_2, A_0)$ to $(B_1, B_2, B_0)$, taking values in
$\mathrm{GL}_n(\mathbb{R})$, equaling $I_n$ outside a Euclidean ball of positive radius, and
satisfying $B_j = g A_j g^{-1} + (\partial_j g) g^{-1}$ ($j = 1, 2$) and $B_0 = g A_0 g^{-1}$. -/
def IsIntertwiningPlanarGauge
    (A₁ A₂ A₀ B₁ B₂ B₀ g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ x, IsUnit (g x)) ∧ (∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ ‖x‖ → g x = 1) ∧
    (∀ x, B₁ x = g x * A₁ x * (g x)⁻¹ + fderiv ℝ g x (EuclideanSpace.single 0 1) * (g x)⁻¹) ∧
    (∀ x, B₂ x = g x * A₂ x * (g x)⁻¹ + fderiv ℝ g x (EuclideanSpace.single 1 1) * (g x)⁻¹) ∧
    (∀ x, B₀ x = g x * A₀ x * (g x)⁻¹)

/-- Definitional unfolding of `MeasureTheory.IsIntertwiningPlanarGauge`. -/
lemma isIntertwiningPlanarGauge_def
    (A₁ A₂ A₀ B₁ B₂ B₀ g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ) :
    IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g =
      (ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ x, IsUnit (g x)) ∧ (∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ ‖x‖ → g x = 1) ∧
        (∀ x, B₁ x = g x * A₁ x * (g x)⁻¹ + fderiv ℝ g x (EuclideanSpace.single 0 1) * (g x)⁻¹) ∧
        (∀ x, B₂ x = g x * A₂ x * (g x)⁻¹ + fderiv ℝ g x (EuclideanSpace.single 1 1) * (g x)⁻¹) ∧
        (∀ x, B₀ x = g x * A₀ x * (g x)⁻¹)) := rfl

@[simp] theorem isIntertwiningPlanarGauge_iff
    {A₁ A₂ A₀ B₁ B₂ B₀ g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ} :
    IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g ↔
      ContDiff ℝ (⊤ : ℕ∞) g ∧ (∀ x, IsUnit (g x)) ∧ (∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ ‖x‖ → g x = 1) ∧
        (∀ x, B₁ x = g x * A₁ x * (g x)⁻¹ + fderiv ℝ g x (EuclideanSpace.single 0 1) * (g x)⁻¹) ∧
        (∀ x, B₂ x = g x * A₂ x * (g x)⁻¹ + fderiv ℝ g x (EuclideanSpace.single 1 1) * (g x)⁻¹) ∧
        (∀ x, B₀ x = g x * A₀ x * (g x)⁻¹) := Iff.rfl

/-- Two planar connection-plus-Higgs triples $(A_1, A_2, A_0)$ and $(B_1, B_2, B_0)$ on
$\mathbb{R}^2$ are planar gauge equivalent if there exists an intertwining planar gauge
transformation $g$ between them. -/
def IsPlanarGaugeEquivalent
    (A₁ A₂ A₀ B₁ B₂ B₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ g, IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g

/-- Definitional unfolding of `MeasureTheory.IsPlanarGaugeEquivalent`. -/
lemma isPlanarGaugeEquivalent_def
    (A₁ A₂ A₀ B₁ B₂ B₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ) :
    IsPlanarGaugeEquivalent A₁ A₂ A₀ B₁ B₂ B₀ =
      ∃ g, IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g := rfl

@[simp] theorem isPlanarGaugeEquivalent_iff
    {A₁ A₂ A₀ B₁ B₂ B₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ} :
    IsPlanarGaugeEquivalent A₁ A₂ A₀ B₁ B₂ B₀ ↔
      ∃ g, IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g := Iff.rfl

end Definitions

section PrivateHelpers

private lemma matrix_inv_eq_of_mul_eq_one {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (hMN : M * N = 1) (hNM : N * M = 1) : M⁻¹ = N :=
  (Matrix.coe_units_inv ⟨M, N, hMN, hNM⟩).symm

private lemma matrix_mul_inv_of_isUnit {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) :
    M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private lemma matrix_inv_mul_of_isUnit {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) :
    M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private lemma isUnit_matrix_inv {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) :
    IsUnit M⁻¹ := ⟨⟨M⁻¹, M, matrix_inv_mul_of_isUnit hM, matrix_mul_inv_of_isUnit hM⟩, rfl⟩

private lemma matrix_inv_inv_of_isUnit {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} (hM : IsUnit M) :
    (M⁻¹)⁻¹ = M :=
  matrix_inv_eq_of_mul_eq_one (matrix_inv_mul_of_isUnit hM) (matrix_mul_inv_of_isUnit hM)

private noncomputable def matrixEntryCLE (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] (Fin n → Fin n → ℝ) :=
  ({ toFun := fun M i j ↦ M i j, invFun := Matrix.of, left_inv := fun _ ↦ rfl,
     right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] (Fin n → Fin n → ℝ)).toContinuousLinearEquiv

private lemma contDiff_matrix_elem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {N : ℕ∞} {M : E → Matrix (Fin n) (Fin n) ℝ} (hM : ContDiff ℝ N M) (i j : Fin n) :
    ContDiff ℝ N (fun x ↦ M x i j) :=
  ((ContinuousLinearMap.proj j).comp
    ((ContinuousLinearMap.proj i).comp (matrixEntryCLE n).toContinuousLinearMap)).contDiff.comp hM

private lemma contDiff_matrix_of_elem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {N : ℕ∞} {M : E → Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j : Fin n, ContDiff ℝ N (fun x ↦ M x i j)) : ContDiff ℝ N M := by
  have hfun : M = (matrixEntryCLE n).symm ∘ fun x i j ↦ M x i j := by ext; rfl
  rw [hfun]
  exact (matrixEntryCLE n).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ hM i j)

private lemma contDiff_matrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {g : E → Matrix (Fin n) (Fin n) ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hu : ∀ x, IsUnit (g x)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (g x)⁻¹) := by
  have hg_el := contDiff_matrix_elem hg
  have hdet : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (g x).det) := ContDiff.matrix_det hg_el
  have hne : ∀ x, (g x).det ≠ 0 := fun x ↦ ((Matrix.isUnit_iff_isUnit_det _).mp (hu x)).ne_zero
  refine contDiff_matrix_of_elem fun i j ↦ ?_
  have hadj : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ (g x).adjugate i j) := by
    simp_rw [Matrix.adjugate_apply]; refine ContDiff.matrix_det fun r c ↦ ?_
    by_cases hrj : r = j
    · subst hrj; simp only [Matrix.updateRow_self]; exact contDiff_const
    · simp only [Matrix.updateRow_ne hrj]; exact hg_el r c
  have hinv : (fun x ↦ (g x)⁻¹ i j) = fun x ↦ ((g x).det)⁻¹ * (g x).adjugate i j := by
    ext x; rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [hinv]; exact (hdet.inv hne).mul hadj

private lemma fderiv_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {P Q : E → Matrix (Fin n) (Fin n) ℝ} {x v : E}
    (hP : DifferentiableAt ℝ P x) (hQ : DifferentiableAt ℝ Q x) :
    fderiv ℝ (fun y ↦ P y * Q y) x v = P x * fderiv ℝ Q x v + fderiv ℝ P x v * Q x := by
  have hd := (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).hasFDerivAt_of_bilinear
    hP.hasFDerivAt hQ.hasFDerivAt
  simpa [ContinuousLinearMap.mul_apply'] using DFunLike.congr_fun hd.fderiv v

private lemma euclidean2_eq_sum_single (ξ : EuclideanSpace ℝ (Fin 2)) :
    ξ = ξ 0 • EuclideanSpace.single 0 1 + ξ 1 • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp

private lemma norm_ray_ge_of_abs_ge {x ξ : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hξ : ‖ξ‖ = 1)
    {τ : ℝ} (hτ : ‖x‖ + R ≤ |τ|) : R ≤ ‖x + τ • ξ‖ := by
  have htri : ‖τ • ξ‖ ≤ ‖x + τ • ξ‖ + ‖x‖ := by
    simpa [norm_neg] using norm_add_le (x + τ • ξ) (-x)
  rw [norm_smul, Real.norm_eq_abs, hξ, mul_one] at htri; linarith

private lemma hasCompactSupport_of_abs_ge_zero {F : Type*} [Zero F] {g : ℝ → F} (L : ℝ)
    (hg : ∀ τ : ℝ, L ≤ |τ| → g τ = 0) : HasCompactSupport g := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -L) (b := L)) ?_
  intro τ hτ; rw [Function.mem_support] at hτ; by_contra hm; apply hτ; apply hg
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hm; rcases hm with h | h <;>
    [exact (by linarith : L ≤ -τ).trans (neg_le_abs τ); exact h.le.trans (le_abs_self τ)]

private lemma hasCompactSupport_of_norm_ge_eq_zero {F : Type*} [Zero F]
    {f : EuclideanSpace ℝ (Fin 2) → F} (R : ℝ) (hf : ∀ x, R ≤ ‖x‖ → f x = 0) :
    HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : _) R) ?_
  intro x hx; rw [Function.mem_support] at hx; rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hle; exact hx (hf x (le_of_lt (not_le.mp hle)))

private lemma exists_planarPotential_norm_ge {n : ℕ}
    {A₁ A₂ A₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}
    (h₁ : HasCompactSupport A₁) (h₂ : HasCompactSupport A₂) (h₀ : HasCompactSupport A₀) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ y ξ, R ≤ ‖y‖ → planarConnectionHiggsPotential A₁ A₂ A₀ (y, ξ) = 0 := by
  obtain ⟨R₁, hR₁_nn, hR₁⟩ := exists_norm_ge_eq_zero_of_hasCompactSupport h₁
  obtain ⟨R₂, _, hR₂⟩ := exists_norm_ge_eq_zero_of_hasCompactSupport h₂
  obtain ⟨R₀, _, hR₀⟩ := exists_norm_ge_eq_zero_of_hasCompactSupport h₀
  refine ⟨max (max R₁ R₂) R₀, hR₁_nn.trans ((le_max_left _ _).trans (le_max_left _ _)),
    fun y ξ hy ↦ ?_⟩
  simp [planarConnectionHiggsPotential_apply,
    hR₁ y (((le_max_left _ _).trans (le_max_left _ _)).trans hy),
    hR₂ y (((le_max_right _ _).trans (le_max_left _ _)).trans hy),
    hR₀ y ((le_max_right _ _).trans hy)]

private lemma continuous_planarPotential_ray {n : ℕ}
    {A₁ A₂ A₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}
    (h₁ : Continuous A₁) (h₂ : Continuous A₂) (h₀ : Continuous A₀)
    (x ξ : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun τ : ℝ ↦ planarConnectionHiggsPotential A₁ A₂ A₀ (x + τ • ξ, ξ)) := by
  simp only [planarConnectionHiggsPotential_apply]; fun_prop

end PrivateHelpers

section BasicIntertwiningAPI
variable {n : ℕ} {A₁ A₂ A₀ B₁ B₂ B₀ g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}

/-- Smoothness projection $g \in C^\infty(\mathbb{R}^2; M_n(\mathbb{R}))$. -/
theorem IsIntertwiningPlanarGauge.contDiff (hg : IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g) :
    ContDiff ℝ (⊤ : ℕ∞) g := hg.1

/-- Pointwise invertibility $g(x) \in \mathrm{GL}_n(\mathbb{R})$. -/
theorem IsIntertwiningPlanarGauge.isUnit (hg : IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g)
    (x : EuclideanSpace ℝ (Fin 2)) : IsUnit (g x) := hg.2.1 x

/-- Exterior trivialization radius witness from `IsIntertwiningPlanarGauge`. -/
theorem IsIntertwiningPlanarGauge.exists_radius
    (hg : IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ ‖x‖ → g x = 1 := hg.2.2.1

/-- First connection transformation law $B_1 = g A_1 g^{-1} + (\partial_1 g) g^{-1}$. -/
theorem IsIntertwiningPlanarGauge.eq_one (hg : IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g)
    (x : EuclideanSpace ℝ (Fin 2)) :
    B₁ x = g x * A₁ x * (g x)⁻¹ + fderiv ℝ g x (EuclideanSpace.single 0 1) * (g x)⁻¹ :=
  hg.2.2.2.1 x

/-- Second connection transformation law $B_2 = g A_2 g^{-1} + (\partial_2 g) g^{-1}$. -/
theorem IsIntertwiningPlanarGauge.eq_two (hg : IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g)
    (x : EuclideanSpace ℝ (Fin 2)) :
    B₂ x = g x * A₂ x * (g x)⁻¹ + fderiv ℝ g x (EuclideanSpace.single 1 1) * (g x)⁻¹ :=
  hg.2.2.2.2.1 x

/-- Higgs conjugation law $B_0 = g A_0 g^{-1}$. -/
theorem IsIntertwiningPlanarGauge.eq_zero (hg : IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g)
    (x : EuclideanSpace ℝ (Fin 2)) : B₀ x = g x * A₀ x * (g x)⁻¹ := hg.2.2.2.2.2 x

/-- Existential projection from `IsIntertwiningPlanarGauge` to `IsPlanarGaugeEquivalent`. -/
theorem IsIntertwiningPlanarGauge.isPlanarGaugeEquivalent
    (hg : IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g) :
    IsPlanarGaugeEquivalent A₁ A₂ A₀ B₁ B₂ B₀ := ⟨g, hg⟩

/-- Right-multiplied first connection gauge identity
$B_1(x) g(x) = g(x) A_1(x) + \partial_1 g(x)$. -/
theorem IsIntertwiningPlanarGauge.mul_eq_one (hg : IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g)
    (x : EuclideanSpace ℝ (Fin 2)) :
    B₁ x * g x = g x * A₁ x + fderiv ℝ g x (EuclideanSpace.single 0 1) := by
  rw [hg.eq_one x, add_mul, mul_assoc (g x * A₁ x), mul_assoc (fderiv ℝ g x _),
    matrix_inv_mul_of_isUnit (hg.isUnit x), mul_one, mul_one]

/-- Right-multiplied second connection gauge identity
$B_2(x) g(x) = g(x) A_2(x) + \partial_2 g(x)$. -/
theorem IsIntertwiningPlanarGauge.mul_eq_two (hg : IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g)
    (x : EuclideanSpace ℝ (Fin 2)) :
    B₂ x * g x = g x * A₂ x + fderiv ℝ g x (EuclideanSpace.single 1 1) := by
  rw [hg.eq_two x, add_mul, mul_assoc (g x * A₂ x), mul_assoc (fderiv ℝ g x _),
    matrix_inv_mul_of_isUnit (hg.isUnit x), mul_one, mul_one]

/-- Right-multiplied Higgs gauge identity $B_0(x) g(x) = g(x) A_0(x)$. -/
theorem IsIntertwiningPlanarGauge.mul_eq_zero (hg : IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g)
    (x : EuclideanSpace ℝ (Fin 2)) : B₀ x * g x = g x * A₀ x := by
  rw [hg.eq_zero x, mul_assoc, matrix_inv_mul_of_isUnit (hg.isUnit x), mul_one]

/-- Directional affine potential gauge identity
$B(x, \xi) = g(x) A(x, \xi) g(x)^{-1} + ((\xi \cdot \nabla_x) g(x)) g(x)^{-1}$. -/
theorem IsIntertwiningPlanarGauge.planarConnectionHiggsPotential_eq
    (hg : IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g) (x ξ : EuclideanSpace ℝ (Fin 2)) :
    planarConnectionHiggsPotential B₁ B₂ B₀ (x, ξ) =
      g x * planarConnectionHiggsPotential A₁ A₂ A₀ (x, ξ) * (g x)⁻¹ +
        fderiv ℝ g x ξ * (g x)⁻¹ := by
  have hf : fderiv ℝ g x ξ = ξ 0 • fderiv ℝ g x (EuclideanSpace.single 0 1) +
      ξ 1 • fderiv ℝ g x (EuclideanSpace.single 1 1) := by
    conv_lhs => rw [euclidean2_eq_sum_single ξ]
    rw [map_add, map_smul, map_smul]
  simp only [planarConnectionHiggsPotential_apply, hg.eq_one x, hg.eq_two x, hg.eq_zero x, hf,
    smul_add, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  abel

/-- Right-multiplied directional affine potential gauge identity
$B(x, \xi) g(x) = g(x) A(x, \xi) + (\xi \cdot \nabla_x) g(x)$. -/
theorem IsIntertwiningPlanarGauge.planarConnectionHiggsPotential_mul_eq
    (hg : IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g) (x ξ : EuclideanSpace ℝ (Fin 2)) :
    planarConnectionHiggsPotential B₁ B₂ B₀ (x, ξ) * g x =
      g x * planarConnectionHiggsPotential A₁ A₂ A₀ (x, ξ) + fderiv ℝ g x ξ := by
  rw [hg.planarConnectionHiggsPotential_eq x ξ, add_mul, mul_assoc (g x * _),
    mul_assoc (fderiv ℝ g x ξ), matrix_inv_mul_of_isUnit (hg.isUnit x), mul_one, mul_one]

end BasicIntertwiningAPI

/-! ### 2. Equivalence Relation, Scattering Invariance, Uniqueness, and Higgs Rigidity -/

section EquivalenceAndRigidity
variable {n : ℕ}

/-- The constant identity matrix field $g \equiv I_n$ intertwines any planar triple with itself. -/
theorem isIntertwiningPlanarGauge_one
    (A₁ A₂ A₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ) :
    IsIntertwiningPlanarGauge A₁ A₂ A₀ A₁ A₂ A₀ 1 := by
  have h1 : (1 : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ) = fun _ ↦ 1 := rfl
  refine ⟨contDiff_const, fun _ ↦ isUnit_one, ⟨1, one_pos, fun _ _ ↦ rfl⟩,
    fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> simp [h1]

/-- Reflexivity of planar gauge equivalence. -/
theorem IsPlanarGaugeEquivalent.refl
    (A₁ A₂ A₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ) :
    IsPlanarGaugeEquivalent A₁ A₂ A₀ A₁ A₂ A₀ :=
  ⟨1, isIntertwiningPlanarGauge_one A₁ A₂ A₀⟩

/-- Symmetry of intertwining planar gauge transformations via $x \mapsto g(x)^{-1}$. -/
theorem IsIntertwiningPlanarGauge.symm
    {A₁ A₂ A₀ B₁ B₂ B₀ g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}
    (hg : IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g) :
    IsIntertwiningPlanarGauge B₁ B₂ B₀ A₁ A₂ A₀ (fun x ↦ (g x)⁻¹) := by
  set h : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ := fun x ↦ (g x)⁻¹
  have hh_cd : ContDiff ℝ (⊤ : ℕ∞) h := contDiff_matrix_inv hg.contDiff hg.isUnit
  have hg_d : ∀ x, DifferentiableAt ℝ g x := fun x ↦ hg.contDiff.differentiable (by decide) x
  have hh_d : ∀ x, DifferentiableAt ℝ h x := fun x ↦ hh_cd.differentiable (by decide) x
  have h_fd : ∀ x v, fderiv ℝ h x v = -(g x)⁻¹ * fderiv ℝ g x v * (g x)⁻¹ := fun x v ↦ by
    have hp : (fun y ↦ g y * h y) = fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext y i j; simp [h, matrix_mul_inv_of_isUnit (hg.isUnit y)]
    have h0 : fderiv ℝ (fun y ↦ g y * h y) x v = 0 := by rw [hp]; simp
    rw [fderiv_matrix_mul (hg_d x) (hh_d x)] at h0
    have hm := congrArg ((g x)⁻¹ * ·) h0; dsimp only [h] at hm ⊢
    rw [mul_add, ← mul_assoc, matrix_inv_mul_of_isUnit (hg.isUnit x), one_mul, mul_zero] at hm
    rw [eq_neg_of_add_eq_zero_left hm]; noncomm_ring
  have hconn : ∀ x (M : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      M = h x * (g x * M * (g x)⁻¹ + fderiv ℝ g x v * (g x)⁻¹) * (h x)⁻¹ +
        fderiv ℝ h x v * (h x)⁻¹ := fun x M v ↦ by
    have hgi := matrix_inv_mul_of_isUnit (hg.isUnit x)
    rw [h_fd, show (h x)⁻¹ = g x from matrix_inv_inv_of_isUnit (hg.isUnit x)]; dsimp only [h]
    calc M = (g x)⁻¹ * g x * M * ((g x)⁻¹ * g x) +
            ((g x)⁻¹ * fderiv ℝ g x v * ((g x)⁻¹ * g x) -
              (g x)⁻¹ * fderiv ℝ g x v * ((g x)⁻¹ * g x)) := by
          rw [hgi, one_mul, mul_one, sub_self, add_zero]
      _ = _ := by noncomm_ring
  obtain ⟨R, hR_pos, hR⟩ := hg.exists_radius
  refine ⟨hh_cd, fun x ↦ isUnit_matrix_inv (hg.isUnit x),
    ⟨R, hR_pos, fun x hx ↦ by simp [h, hR x hx]⟩,
    fun x ↦ by rw [hg.eq_one x]; exact hconn x (A₁ x) _,
    fun x ↦ by rw [hg.eq_two x]; exact hconn x (A₂ x) _, fun x ↦ ?_⟩
  have hgi := matrix_inv_mul_of_isUnit (hg.isUnit x)
  rw [show (h x)⁻¹ = g x from matrix_inv_inv_of_isUnit (hg.isUnit x), hg.eq_zero x]; dsimp only [h]
  calc A₀ x = ((g x)⁻¹ * g x) * A₀ x * ((g x)⁻¹ * g x) := by rw [hgi, one_mul, mul_one]
    _ = (g x)⁻¹ * (g x * A₀ x * (g x)⁻¹) * g x := by noncomm_ring

/-- Symmetry of planar gauge equivalence. -/
theorem IsPlanarGaugeEquivalent.symm
    {A₁ A₂ A₀ B₁ B₂ B₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}
    (h : IsPlanarGaugeEquivalent A₁ A₂ A₀ B₁ B₂ B₀) : IsPlanarGaugeEquivalent B₁ B₂ B₀ A₁ A₂ A₀ :=
  let ⟨_, hg⟩ := h; ⟨_, hg.symm⟩

/-- Transitivity of intertwining planar gauge transformations via $x \mapsto g_2(x) g_1(x)$. -/
theorem IsIntertwiningPlanarGauge.trans
    {A₁ A₂ A₀ B₁ B₂ B₀ C₁ C₂ C₀ g₁ g₂ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}
    (hg₁ : IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g₁)
    (hg₂ : IsIntertwiningPlanarGauge B₁ B₂ B₀ C₁ C₂ C₀ g₂) :
    IsIntertwiningPlanarGauge A₁ A₂ A₀ C₁ C₂ C₀ (fun x ↦ g₂ x * g₁ x) := by
  obtain ⟨R₁, hR₁_pos, hR₁⟩ := hg₁.exists_radius; obtain ⟨R₂, _, hR₂⟩ := hg₂.exists_radius
  have hg₁_d : ∀ x, DifferentiableAt ℝ g₁ x := fun x ↦ hg₁.contDiff.differentiable (by decide) x
  have hg₂_d : ∀ x, DifferentiableAt ℝ g₂ x := fun x ↦ hg₂.contDiff.differentiable (by decide) x
  have hinv : ∀ x, (g₂ x * g₁ x)⁻¹ = (g₁ x)⁻¹ * (g₂ x)⁻¹ := fun x ↦
    matrix_inv_eq_of_mul_eq_one
      (by calc (g₂ x * g₁ x) * ((g₁ x)⁻¹ * (g₂ x)⁻¹)
            = g₂ x * (g₁ x * (g₁ x)⁻¹) * (g₂ x)⁻¹ := by noncomm_ring
          _ = 1 := by rw [matrix_mul_inv_of_isUnit (hg₁.isUnit x), mul_one,
              matrix_mul_inv_of_isUnit (hg₂.isUnit x)])
      (by calc ((g₁ x)⁻¹ * (g₂ x)⁻¹) * (g₂ x * g₁ x)
            = (g₁ x)⁻¹ * ((g₂ x)⁻¹ * g₂ x) * g₁ x := by noncomm_ring
          _ = 1 := by rw [matrix_inv_mul_of_isUnit (hg₂.isUnit x), mul_one,
              matrix_inv_mul_of_isUnit (hg₁.isUnit x)])
  have hconn : ∀ x (M : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      g₂ x * (g₁ x * M * (g₁ x)⁻¹ + fderiv ℝ g₁ x v * (g₁ x)⁻¹) * (g₂ x)⁻¹ +
          fderiv ℝ g₂ x v * (g₂ x)⁻¹ =
        g₂ x * g₁ x * M * (g₂ x * g₁ x)⁻¹ +
          fderiv ℝ (fun y ↦ g₂ y * g₁ y) x v * (g₂ x * g₁ x)⁻¹ := fun x M v ↦ by
    rw [fderiv_matrix_mul (hg₂_d x) (hg₁_d x), hinv x]
    calc g₂ x * (g₁ x * M * (g₁ x)⁻¹ + fderiv ℝ g₁ x v * (g₁ x)⁻¹) * (g₂ x)⁻¹ +
            fderiv ℝ g₂ x v * (g₂ x)⁻¹
        = g₂ x * (g₁ x * M * (g₁ x)⁻¹ + fderiv ℝ g₁ x v * (g₁ x)⁻¹) * (g₂ x)⁻¹ +
            fderiv ℝ g₂ x v * ((g₁ x * (g₁ x)⁻¹) * (g₂ x)⁻¹) := by
          rw [matrix_mul_inv_of_isUnit (hg₁.isUnit x), one_mul]
      _ = _ := by noncomm_ring
  refine ⟨hg₂.contDiff.mul hg₁.contDiff, fun x ↦ (hg₂.isUnit x).mul (hg₁.isUnit x),
    ⟨max R₁ R₂, lt_max_of_lt_left hR₁_pos, fun x hx ↦ by
      dsimp only
      rw [hR₂ x ((le_max_right R₁ R₂).trans hx), hR₁ x ((le_max_left R₁ R₂).trans hx), mul_one]⟩,
    fun x ↦ by rw [hg₂.eq_one x, hg₁.eq_one x]; exact hconn x (A₁ x) _,
    fun x ↦ by rw [hg₂.eq_two x, hg₁.eq_two x]; exact hconn x (A₂ x) _,
    fun x ↦ by rw [hinv x, hg₂.eq_zero x, hg₁.eq_zero x]; noncomm_ring⟩

/-- Transitivity of planar gauge equivalence. -/
theorem IsPlanarGaugeEquivalent.trans
    {A₁ A₂ A₀ B₁ B₂ B₀ C₁ C₂ C₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}
    (h₁ : IsPlanarGaugeEquivalent A₁ A₂ A₀ B₁ B₂ B₀)
    (h₂ : IsPlanarGaugeEquivalent B₁ B₂ B₀ C₁ C₂ C₀) :
    IsPlanarGaugeEquivalent A₁ A₂ A₀ C₁ C₂ C₀ :=
  let ⟨_, hg₁⟩ := h₁; let ⟨_, hg₂⟩ := h₂; ⟨_, hg₁.trans hg₂⟩

private lemma fderiv_eq_zero_of_eq_one_outside
    {g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ} {R : ℝ}
    (hR : ∀ y, R ≤ ‖y‖ → g y = 1) {x : EuclideanSpace ℝ (Fin 2)} (hx : R + 1 ≤ ‖x‖) :
    fderiv ℝ g x = 0 := by
  have hev : g =ᶠ[nhds x] fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hy
    have htri : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by simpa [sub_add_cancel] using norm_add_le y (x - y)
    exact hR y (by linarith)
  rw [hev.fderiv_eq]; simp

/-- An intertwining planar gauge transformation preserves $C^\infty$ smoothness of the
connection-plus-Higgs fields. -/
theorem IsIntertwiningPlanarGauge.contDiff_of_contDiff
    {A₁ A₂ A₀ B₁ B₂ B₀ g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}
    (hg : IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g)
    (hA₁ : ContDiff ℝ (⊤ : ℕ∞) A₁) (hA₂ : ContDiff ℝ (⊤ : ℕ∞) A₂)
    (hA₀ : ContDiff ℝ (⊤ : ℕ∞) A₀) :
    ContDiff ℝ (⊤ : ℕ∞) B₁ ∧ ContDiff ℝ (⊤ : ℕ∞) B₂ ∧ ContDiff ℝ (⊤ : ℕ∞) B₀ := by
  have hg_cd := hg.contDiff; have hgi_cd := contDiff_matrix_inv hg.contDiff hg.isUnit
  have hfd_cd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) :=
    contDiff_iff_forall_nat_le.mpr fun m _ ↦
      (hg_cd.of_le (by exact_mod_cast le_top : ((m + 1 : ℕ) : WithTop ℕ∞) ≤ (⊤ : ℕ∞))).fderiv_right
        le_rfl
  refine ⟨by rw [funext hg.eq_one]; fun_prop, by rw [funext hg.eq_two]; fun_prop,
    by rw [funext hg.eq_zero]; fun_prop⟩

/-- An intertwining planar gauge transformation preserves continuity of the connection-plus-Higgs
fields. -/
theorem IsIntertwiningPlanarGauge.continuous_of_continuous
    {A₁ A₂ A₀ B₁ B₂ B₀ g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}
    (hg : IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g)
    (hA₁ : Continuous A₁) (hA₂ : Continuous A₂) (hA₀ : Continuous A₀) :
    Continuous B₁ ∧ Continuous B₂ ∧ Continuous B₀ := by
  have hg_c : Continuous g := hg.contDiff.continuous
  have hgi_c : Continuous (fun x ↦ (g x)⁻¹) :=
    (contDiff_matrix_inv hg.contDiff hg.isUnit).continuous
  have hfd_c : Continuous (fderiv ℝ g) := hg.contDiff.continuous_fderiv (by decide)
  refine ⟨by rw [funext hg.eq_one]; fun_prop, by rw [funext hg.eq_two]; fun_prop,
    by rw [funext hg.eq_zero]; fun_prop⟩

/-- An intertwining planar gauge transformation preserves compact support of the
connection-plus-Higgs fields. -/
theorem IsIntertwiningPlanarGauge.hasCompactSupport_of_hasCompactSupport
    {A₁ A₂ A₀ B₁ B₂ B₀ g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}
    (hg : IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g)
    (hA₁ : HasCompactSupport A₁) (hA₂ : HasCompactSupport A₂) (hA₀ : HasCompactSupport A₀) :
    HasCompactSupport B₁ ∧ HasCompactSupport B₂ ∧ HasCompactSupport B₀ := by
  obtain ⟨R₁, _, hR₁⟩ := exists_norm_ge_eq_zero_of_hasCompactSupport hA₁
  obtain ⟨R₂, _, hR₂⟩ := exists_norm_ge_eq_zero_of_hasCompactSupport hA₂
  obtain ⟨R₀, _, hR₀⟩ := exists_norm_ge_eq_zero_of_hasCompactSupport hA₀
  obtain ⟨Rg, _, hRg⟩ := hg.exists_radius
  refine ⟨hasCompactSupport_of_norm_ge_eq_zero (max R₁ (Rg + 1)) fun x hx ↦ ?_,
    hasCompactSupport_of_norm_ge_eq_zero (max R₂ (Rg + 1)) fun x hx ↦ ?_,
    hasCompactSupport_of_norm_ge_eq_zero R₀ fun x hx ↦ ?_⟩
  · rw [hg.eq_one x, hR₁ x ((le_max_left _ _).trans hx),
      fderiv_eq_zero_of_eq_one_outside hRg ((le_max_right _ _).trans hx)]; simp
  · rw [hg.eq_two x, hR₂ x ((le_max_left _ _).trans hx),
      fderiv_eq_zero_of_eq_one_outside hRg ((le_max_right _ _).trans hx)]; simp
  · rw [hg.eq_zero x, hR₀ x hx]; simp

section RayIntertwining
variable {A₁ A₂ A₀ B₁ B₂ B₀ g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}

/-- Shifted incoming ray fundamental matrix intertwining
$\Sigma_B(x + s\xi, \xi) = g(x + s\xi)\,\Sigma_A(x + s\xi, \xi)$ along unit $\|\xi\| = 1$. -/
theorem IsIntertwiningPlanarGauge.planarRayFundamentalMatrix_shift_eq
    (hg : IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g)
    (hA₁ : Continuous A₁) (hA₂ : Continuous A₂) (hA₀ : Continuous A₀)
    (hA₁_supp : HasCompactSupport A₁) (hA₂_supp : HasCompactSupport A₂)
    (hA₀_supp : HasCompactSupport A₀)
    (x : EuclideanSpace ℝ (Fin 2)) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) (s : ℝ) :
    planarRayFundamentalMatrix B₁ B₂ B₀ (x + s • ξ) ξ =
      g (x + s • ξ) * planarRayFundamentalMatrix A₁ A₂ A₀ (x + s • ξ) ξ := by
  obtain ⟨hB₁, hB₂, hB₀⟩ := hg.continuous_of_continuous hA₁ hA₂ hA₀
  obtain ⟨hB₁_supp, hB₂_supp, hB₀_supp⟩ :=
    hg.hasCompactSupport_of_hasCompactSupport hA₁_supp hA₂_supp hA₀_supp
  set A := planarConnectionHiggsPotential A₁ A₂ A₀
  set B := planarConnectionHiggsPotential B₁ B₂ B₀
  obtain ⟨RA, _, hRA⟩ := exists_planarPotential_norm_ge hA₁_supp hA₂_supp hA₀_supp
  obtain ⟨RB, _, hRB⟩ := exists_planarPotential_norm_ge hB₁_supp hB₂_supp hB₀_supp
  obtain ⟨Rg, _, hRg⟩ := hg.exists_radius
  set L := ‖x‖ + max (max RA RB) Rg
  have hA_c := continuous_planarPotential_ray hA₁ hA₂ hA₀ x ξ
  have hB_c := continuous_planarPotential_ray hB₁ hB₂ hB₀ x ξ
  have hA_supp : ∀ τ : ℝ, L ≤ |τ| → A (x + τ • ξ, ξ) = 0 := fun τ hτ ↦
    hRA _ ξ (((le_max_left RA RB).trans (le_max_left _ _)).trans (norm_ray_ge_of_abs_ge hξ hτ))
  have hB_supp : ∀ τ : ℝ, L ≤ |τ| → B (x + τ • ξ, ξ) = 0 := fun τ hτ ↦
    hRB _ ξ (((le_max_right RA RB).trans (le_max_left _ _)).trans (norm_ray_ge_of_abs_ge hξ hτ))
  have hg_one : ∀ τ : ℝ, L ≤ |τ| → g (x + τ • ξ) = 1 := fun τ hτ ↦
    hRg _ ((le_max_right _ _).trans (norm_ray_ge_of_abs_ge hξ hτ))
  set V : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun u ↦ g (x + u • ξ) * rayFundamentalMatrix A (x + u • ξ) ξ
  have hV_d : ∀ u : ℝ, HasDerivAt V (B (x + u • ξ, ξ) * V u) u := fun u ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ x + t • ξ) ξ u := by
      simpa using ((hasDerivAt_id u).smul_const ξ).const_add x
    have hg_d : HasDerivAt (fun t : ℝ ↦ g (x + t • ξ)) (fderiv ℝ g (x + u • ξ) ξ) u :=
      (hg.contDiff.differentiable (by decide) (x + u • ξ)).hasFDerivAt.comp_hasDerivAt u hlin
    have hU_d := hasDerivAt_rayFundamentalMatrix_shift_of_ray_support hA_c hA_supp u
    refine ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).hasDerivAt_of_bilinear
      (fun _ ↦ hg_d) (fun _ ↦ hU_d)).congr_deriv ?_
    change g (x + u • ξ) * (A (x + u • ξ, ξ) * rayFundamentalMatrix A (x + u • ξ) ξ) +
        fderiv ℝ g (x + u • ξ) ξ * rayFundamentalMatrix A (x + u • ξ) ξ =
      B (x + u • ξ, ξ) * (g (x + u • ξ) * rayFundamentalMatrix A (x + u • ξ) ξ)
    calc g (x + u • ξ) * (A (x + u • ξ, ξ) * rayFundamentalMatrix A (x + u • ξ) ξ) +
            fderiv ℝ g (x + u • ξ) ξ * rayFundamentalMatrix A (x + u • ξ) ξ
        = (g (x + u • ξ) * A (x + u • ξ, ξ) + fderiv ℝ g (x + u • ξ) ξ) *
            rayFundamentalMatrix A (x + u • ξ) ξ := by noncomm_ring
      _ = (B (x + u • ξ, ξ) * g (x + u • ξ)) * rayFundamentalMatrix A (x + u • ξ) ξ := by
          rw [← hg.planarConnectionHiggsPotential_mul_eq (x + u • ξ) ξ]
      _ = _ := by noncomm_ring
  have hV_bot : Filter.Tendsto V Filter.atBot (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_le_atBot (-L)] with u hu
    dsimp only [V]
    rw [hg_one u ((by linarith : L ≤ -u).trans (neg_le_abs u)),
      rayFundamentalMatrix_shift_eq_one_of_le_neg hA_c hA_supp hu, mul_one]
  exact (eq_rayFundamentalMatrix_of_ode_tendsto_atBot hB_c hB_supp hV_d hV_bot s).symm

/-- Incoming ray fundamental matrix intertwining $\Sigma_B(x, \xi) = g(x)\,\Sigma_A(x, \xi)$ for
continuous compactly supported triples and unit directions $\|\xi\| = 1$. -/
theorem IsIntertwiningPlanarGauge.planarRayFundamentalMatrix_eq
    (hg : IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g)
    (hA₁ : Continuous A₁) (hA₂ : Continuous A₂) (hA₀ : Continuous A₀)
    (hA₁_supp : HasCompactSupport A₁) (hA₂_supp : HasCompactSupport A₂)
    (hA₀_supp : HasCompactSupport A₀)
    (x : EuclideanSpace ℝ (Fin 2)) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) :
    planarRayFundamentalMatrix B₁ B₂ B₀ x ξ =
      g x * planarRayFundamentalMatrix A₁ A₂ A₀ x ξ := by
  simpa using hg.planarRayFundamentalMatrix_shift_eq hA₁ hA₂ hA₀ hA₁_supp hA₂_supp hA₀_supp x hξ 0

/-- Scattering invariance $S(B)(x, \xi) = S(A)(x, \xi)$ under an intertwining planar gauge
transformation on continuous compactly supported triples along unit directions $\|\xi\| = 1$. -/
theorem IsIntertwiningPlanarGauge.planarNonAbelianRadonTransform_eq
    (hg : IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g)
    (hA₁ : Continuous A₁) (hA₂ : Continuous A₂) (hA₀ : Continuous A₀)
    (hA₁_supp : HasCompactSupport A₁) (hA₂_supp : HasCompactSupport A₂)
    (hA₀_supp : HasCompactSupport A₀)
    (x : EuclideanSpace ℝ (Fin 2)) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) :
    planarNonAbelianRadonTransform B₁ B₂ B₀ x ξ =
      planarNonAbelianRadonTransform A₁ A₂ A₀ x ξ := by
  obtain ⟨hB₁, hB₂, hB₀⟩ := hg.continuous_of_continuous hA₁ hA₂ hA₀
  obtain ⟨hB₁_supp, hB₂_supp, hB₀_supp⟩ :=
    hg.hasCompactSupport_of_hasCompactSupport hA₁_supp hA₂_supp hA₀_supp
  obtain ⟨RA, _, hRA⟩ := exists_planarPotential_norm_ge hA₁_supp hA₂_supp hA₀_supp
  obtain ⟨RB, _, hRB⟩ := exists_planarPotential_norm_ge hB₁_supp hB₂_supp hB₀_supp
  obtain ⟨Rg, _, hRg⟩ := hg.exists_radius
  set L := ‖x‖ + max (max RA RB) Rg
  have hA_c := continuous_planarPotential_ray hA₁ hA₂ hA₀ x ξ
  have hB_c := continuous_planarPotential_ray hB₁ hB₂ hB₀ x ξ
  have hA_supp : ∀ τ : ℝ, L ≤ |τ| → planarConnectionHiggsPotential A₁ A₂ A₀ (x + τ • ξ, ξ) = 0 :=
    fun τ hτ ↦ hRA _ ξ (((le_max_left RA RB).trans (le_max_left _ _)).trans
      (norm_ray_ge_of_abs_ge hξ hτ))
  have hB_supp : ∀ τ : ℝ, L ≤ |τ| → planarConnectionHiggsPotential B₁ B₂ B₀ (x + τ • ξ, ξ) = 0 :=
    fun τ hτ ↦ hRB _ ξ (((le_max_right RA RB).trans (le_max_left _ _)).trans
      (norm_ray_ge_of_abs_ge hξ hτ))
  have hgL : g (x + L • ξ) = 1 :=
    hRg _ ((le_max_right _ _).trans (norm_ray_ge_of_abs_ge hξ (le_abs_self L)))
  rw [planarNonAbelianRadonTransform_apply, planarNonAbelianRadonTransform_apply,
    ← rayFundamentalMatrix_shift_eq_nonAbelianRadonTransform_of_ge hB_c hB_supp le_rfl,
    ← rayFundamentalMatrix_shift_eq_nonAbelianRadonTransform_of_ge hA_c hA_supp le_rfl,
    ← planarRayFundamentalMatrix_apply, ← planarRayFundamentalMatrix_apply,
    hg.planarRayFundamentalMatrix_shift_eq hA₁ hA₂ hA₀ hA₁_supp hA₂_supp hA₀_supp x hξ L,
    hgL, one_mul]

/-- Scattering invariance $S(B)(x, \xi) = S(A)(x, \xi)$ under planar gauge equivalence of
continuous compactly supported triples along unit directions $\|\xi\| = 1$. -/
theorem IsPlanarGaugeEquivalent.planarNonAbelianRadonTransform_eq
    (h : IsPlanarGaugeEquivalent A₁ A₂ A₀ B₁ B₂ B₀)
    (hA₁ : Continuous A₁) (hA₂ : Continuous A₂) (hA₀ : Continuous A₀)
    (hA₁_supp : HasCompactSupport A₁) (hA₂_supp : HasCompactSupport A₂)
    (hA₀_supp : HasCompactSupport A₀)
    (x : EuclideanSpace ℝ (Fin 2)) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) :
    planarNonAbelianRadonTransform B₁ B₂ B₀ x ξ =
      planarNonAbelianRadonTransform A₁ A₂ A₀ x ξ :=
  let ⟨_, hg⟩ := h
  hg.planarNonAbelianRadonTransform_eq hA₁ hA₂ hA₀ hA₁_supp hA₂_supp hA₀_supp x hξ

/-- Reconstruction formula $g(x) = \Sigma_B(x, \xi)\,\Sigma_A(x, \xi)^{-1}$ for an intertwining
planar gauge transformation along any unit direction $\|\xi\| = 1$. -/
theorem IsIntertwiningPlanarGauge.eq_planarRayFundamentalMatrix_mul_inv
    (hg : IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g)
    (hA₁ : Continuous A₁) (hA₂ : Continuous A₂) (hA₀ : Continuous A₀)
    (hA₁_supp : HasCompactSupport A₁) (hA₂_supp : HasCompactSupport A₂)
    (hA₀_supp : HasCompactSupport A₀)
    (x : EuclideanSpace ℝ (Fin 2)) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) :
    g x = planarRayFundamentalMatrix B₁ B₂ B₀ x ξ *
      (planarRayFundamentalMatrix A₁ A₂ A₀ x ξ)⁻¹ := by
  obtain ⟨RA, _, hRA⟩ := exists_planarPotential_norm_ge hA₁_supp hA₂_supp hA₀_supp
  have hA_c := continuous_planarPotential_ray hA₁ hA₂ hA₀ x ξ
  have hA_supp : ∀ τ : ℝ, ‖x‖ + RA ≤ |τ| →
      planarConnectionHiggsPotential A₁ A₂ A₀ (x + τ • ξ, ξ) = 0 :=
    fun τ hτ ↦ hRA _ ξ (norm_ray_ge_of_abs_ge hξ hτ)
  have hu : IsUnit (planarRayFundamentalMatrix A₁ A₂ A₀ x ξ) := by
    simpa [planarRayFundamentalMatrix_apply] using
      isUnit_rayFundamentalMatrix_shift_of_ray_support hA_c hA_supp 0
  rw [hg.planarRayFundamentalMatrix_eq hA₁ hA₂ hA₀ hA₁_supp hA₂_supp hA₀_supp x hξ,
    mul_assoc, matrix_mul_inv_of_isUnit hu, mul_one]

/-- Uniqueness of the intertwining planar gauge transformation between continuous compactly
supported planar triples. -/
theorem IsIntertwiningPlanarGauge.eq_of_continuous_of_hasCompactSupport
    {g₁ g₂ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}
    (hg₁ : IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g₁)
    (hg₂ : IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g₂)
    (hA₁ : Continuous A₁) (hA₂ : Continuous A₂) (hA₀ : Continuous A₀)
    (hA₁_supp : HasCompactSupport A₁) (hA₂_supp : HasCompactSupport A₂)
    (hA₀_supp : HasCompactSupport A₀) : g₁ = g₂ := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  ext x i j
  rw [hg₁.eq_planarRayFundamentalMatrix_mul_inv hA₁ hA₂ hA₀ hA₁_supp hA₂_supp hA₀_supp x he₀,
    hg₂.eq_planarRayFundamentalMatrix_mul_inv hA₁ hA₂ hA₀ hA₁_supp hA₂_supp hA₀_supp x he₀]

end RayIntertwining

section SupportShrinkingAndHiggsRigidity
variable {A₁ A₂ A₀ B₁ B₂ B₀ g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}

/-- Exterior support shrinking: if $g$ intertwines $(A_1, A_2, A_0)$ and $(B_1, B_2, B_0)$ and the
connection components $A_1, A_2, B_1, B_2$ vanish on $\{x \in \mathbb{R}^2 : \|x\| \ge R_0\}$,
then $g(x) = I_n$ for all $\|x\| \ge R_0$. -/
theorem IsIntertwiningPlanarGauge.eq_one_of_norm_ge
    (hg : IsIntertwiningPlanarGauge A₁ A₂ A₀ B₁ B₂ B₀ g) {R₀ : ℝ}
    (hA₁ : ∀ x, R₀ ≤ ‖x‖ → A₁ x = 0) (hA₂ : ∀ x, R₀ ≤ ‖x‖ → A₂ x = 0)
    (hB₁ : ∀ x, R₀ ≤ ‖x‖ → B₁ x = 0) (hB₂ : ∀ x, R₀ ≤ ‖x‖ → B₂ x = 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : R₀ ≤ ‖x‖) : g x = 1 := by
  have hfd_zero : ∀ y : EuclideanSpace ℝ (Fin 2), R₀ ≤ ‖y‖ → fderiv ℝ g y = 0 := fun y hy ↦ by
    have h0 := hg.mul_eq_one y; rw [hA₁ y hy, hB₁ y hy, zero_mul, mul_zero, zero_add] at h0
    have h1 := hg.mul_eq_two y; rw [hA₂ y hy, hB₂ y hy, zero_mul, mul_zero, zero_add] at h1
    ext v i j; conv_lhs => rw [euclidean2_eq_sum_single v]
    rw [map_add, map_smul, map_smul, ← h0, ← h1]; simp
  obtain ⟨R, hR_pos, hR⟩ := hg.exists_radius
  let u : EuclideanSpace ℝ (Fin 2) := if x = 0 then EuclideanSpace.single 0 1 else ‖x‖⁻¹ • x
  have hnorm_ray : ∀ t : ℝ, 0 ≤ t → ‖x + t • u‖ = ‖x‖ + t := fun t ht ↦ by
    dsimp only [u]; split_ifs with hx0
    · subst hx0
      rw [zero_add, norm_zero, zero_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]; simp
    · have hcomb : x + t • (‖x‖⁻¹ • x) = (1 + t * ‖x‖⁻¹) • x := by
        rw [add_smul, one_smul, mul_smul]
      rw [hcomb, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), add_mul, one_mul,
        mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0), mul_one]
  set γ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ g (x + t • u)
  have hγ_d : ∀ t ∈ Set.uIcc 0 R, HasDerivAt γ 0 t := fun t ht ↦ by
    rw [Set.uIcc_of_le hR_pos.le] at ht
    have hlin : HasDerivAt (fun s : ℝ ↦ x + s • u) u t := by
      simpa using ((hasDerivAt_id t).smul_const u).const_add x
    have hd := (hg.contDiff.differentiable (by decide) (x + t • u)).hasFDerivAt.comp_hasDerivAt
      t hlin
    rw [hfd_zero (x + t • u) (by rw [hnorm_ray t ht.1]; linarith [ht.1]), zero_apply] at hd
    exact hd
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ_d intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at hftc
  have hγR : γ R = 1 := hR (x + R • u) (by rw [hnorm_ray R hR_pos.le]; linarith [norm_nonneg x])
  simpa [γ, hγR] using (sub_eq_zero.mp hftc.symm).symm

/-- Pure-Higgs derivative rigidity: if $g$ intertwines $(0, 0, A_0)$ with $(0, 0, B_0)$, then
$Dg(x) = 0$ everywhere on $\mathbb{R}^2$. -/
theorem IsIntertwiningPlanarGauge.fderiv_eq_zero_of_zero_zero
    {A₀ B₀ g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}
    (hg : IsIntertwiningPlanarGauge 0 0 A₀ 0 0 B₀ g) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ g x = 0 := by
  have h0 : fderiv ℝ g x (EuclideanSpace.single 0 1) = 0 := by simpa using (hg.mul_eq_one x).symm
  have h1 : fderiv ℝ g x (EuclideanSpace.single 1 1) = 0 := by simpa using (hg.mul_eq_two x).symm
  ext v i j; conv_lhs => rw [euclidean2_eq_sum_single v]
  rw [map_add, map_smul, map_smul, h0, h1]; simp

/-- Pure-Higgs gauge triviality: if $g$ intertwines $(0, 0, A_0)$ with $(0, 0, B_0)$, then
$g(x) = I_n$ everywhere on $\mathbb{R}^2$. -/
theorem IsIntertwiningPlanarGauge.eq_one_of_zero_zero
    {A₀ B₀ g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}
    (hg : IsIntertwiningPlanarGauge 0 0 A₀ 0 0 B₀ g) (x : EuclideanSpace ℝ (Fin 2)) : g x = 1 :=
  hg.eq_one_of_norm_ge (R₀ := 0) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (norm_nonneg x)

/-- Pure-Higgs potential equality: if $g$ intertwines $(0, 0, A_0)$ with $(0, 0, B_0)$, then
$B_0 = A_0$. -/
theorem IsIntertwiningPlanarGauge.higgs_eq_of_zero_zero
    {A₀ B₀ g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}
    (hg : IsIntertwiningPlanarGauge 0 0 A₀ 0 0 B₀ g) : B₀ = A₀ := by
  ext x i j; rw [hg.eq_zero x, hg.eq_one_of_zero_zero x]; simp

/-- Pure-Higgs planar gauge equivalence collapses to pointwise equality $A_0 = B_0$. -/
@[simp high]
theorem isPlanarGaugeEquivalent_zero_zero_iff
    {A₀ B₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ} :
    IsPlanarGaugeEquivalent 0 0 A₀ 0 0 B₀ ↔ A₀ = B₀ :=
  ⟨fun ⟨_, hg⟩ ↦ hg.higgs_eq_of_zero_zero.symm, fun h ↦ h ▸ IsPlanarGaugeEquivalent.refl 0 0 A₀⟩

end SupportShrinkingAndHiggsRigidity

end EquivalenceAndRigidity

/-! ### 3. Unconditional Gauge Uniqueness in Ranks Zero and One -/

section AbelianUniqueness

/-- Any two planar connection-plus-Higgs triples in rank $n = 0$ are unconditionally planar gauge
equivalent via $g \equiv I_0$. -/
theorem isPlanarGaugeEquivalent_zero
    (A₁ A₂ A₀ B₁ B₂ B₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 0) (Fin 0) ℝ) :
    IsPlanarGaugeEquivalent A₁ A₂ A₀ B₁ B₂ B₀ := by
  rw [Subsingleton.elim B₁ A₁, Subsingleton.elim B₂ A₂, Subsingleton.elim B₀ A₀]
  exact IsPlanarGaugeEquivalent.refl A₁ A₂ A₀

section RankOneHelpers

private lemma matrix_fin_one_eq_smul_one (M : Matrix (Fin 1) (Fin 1) ℝ) :
    M = M 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; simp

private lemma matrix_fin_one_exp_smul_one_apply (c : ℝ) :
    NormedSpace.exp (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 = Real.exp c := by
  set W₁ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ NormedSpace.exp (t • 1)
  set W₂ : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun t ↦ Real.exp t • 1
  have hW₁ : ∀ t : ℝ, HasDerivAt W₁ ((1 : Matrix (Fin 1) (Fin 1) ℝ) * W₁ t) t := fun t ↦ by
    simpa using hasDerivAt_exp_smul_const' (1 : Matrix (Fin 1) (Fin 1) ℝ) t
  have hW₂ : ∀ t : ℝ, HasDerivAt W₂ ((1 : Matrix (Fin 1) (Fin 1) ℝ) * W₂ t) t := fun t ↦ by
    simpa using (Real.hasDerivAt_exp t).smul_const (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have heq := congrFun (eq_of_matrix_ode_ivp continuous_const hW₁ hW₂ (r := 0) (by simp [W₁, W₂])) c
  simpa [W₁, W₂] using congrFun (congrFun heq 0) 0

private lemma radon_rank_one_apply_zero_zero
    {A₁ A₂ A₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 1) (Fin 1) ℝ}
    (hA₁ : Continuous A₁) (hA₂ : Continuous A₂) (hA₀ : Continuous A₀) {R : ℝ} (hR_nn : 0 ≤ R)
    (hRA : ∀ y u, R ≤ ‖y‖ → planarConnectionHiggsPotential A₁ A₂ A₀ (y, u) = 0)
    (x : EuclideanSpace ℝ (Fin 2)) {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    planarNonAbelianRadonTransform A₁ A₂ A₀ x u 0 0 =
      Real.exp (∫ s : ℝ, planarConnectionHiggsPotential A₁ A₂ A₀ (x + s • u, u) 0 0) ∧
    Integrable (fun s : ℝ ↦ planarConnectionHiggsPotential A₁ A₂ A₀ (x + s • u, u) 0 0) := by
  set φ : ℝ → ℝ := fun s ↦ planarConnectionHiggsPotential A₁ A₂ A₀ (x + s • u, u) 0 0
  have hφ_c : Continuous φ := (continuous_planarPotential_ray hA₁ hA₂ hA₀ x u).matrix_elem 0 0
  have hφ_supp : ∀ τ : ℝ, ‖x‖ + R ≤ |τ| → φ τ = 0 := fun τ hτ ↦ by
    dsimp only [φ]; rw [hRA _ u (norm_ray_ge_of_abs_ge hu hτ)]; rfl
  have hS := nonAbelianRadonTransform_eq_exp_of_smul hφ_c (by positivity) hφ_supp fun τ ↦
    matrix_fin_one_eq_smul_one (planarConnectionHiggsPotential A₁ A₂ A₀ (x + τ • u, u))
  rw [planarNonAbelianRadonTransform_apply, hS, matrix_fin_one_exp_smul_one_apply]
  exact ⟨rfl, hφ_c.integrable_of_hasCompactSupport (hasCompactSupport_of_abs_ge_zero _ hφ_supp)⟩

private lemma parity_ray_integrals_eq_zero_of_radon_eq
    {A₁ A₂ A₀ B₁ B₂ B₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 1) (Fin 1) ℝ}
    (hA₁ : Continuous A₁) (hA₂ : Continuous A₂) (hA₀ : Continuous A₀)
    (hB₁ : Continuous B₁) (hB₂ : Continuous B₂) (hB₀ : Continuous B₀)
    (hA₁_supp : HasCompactSupport A₁) (hA₂_supp : HasCompactSupport A₂)
    (hA₀_supp : HasCompactSupport A₀)
    (hB₁_supp : HasCompactSupport B₁) (hB₂_supp : HasCompactSupport B₂)
    (hB₀_supp : HasCompactSupport B₀)
    (hS : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ = 1 →
      planarNonAbelianRadonTransform A₁ A₂ A₀ x ξ =
        planarNonAbelianRadonTransform B₁ B₂ B₀ x ξ)
    (x : EuclideanSpace ℝ (Fin 2)) {ξ : EuclideanSpace ℝ (Fin 2)} (hξ : ‖ξ‖ = 1) :
    (∫ s : ℝ, (B₀ (x + s • ξ) 0 0 - A₀ (x + s • ξ) 0 0)) = 0 ∧
      (∫ s : ℝ, (ξ 0 * (B₁ (x + s • ξ) 0 0 - A₁ (x + s • ξ) 0 0) +
        ξ 1 * (B₂ (x + s • ξ) 0 0 - A₂ (x + s • ξ) 0 0))) = 0 := by
  obtain ⟨RA, hRA_nn, hRA⟩ := exists_planarPotential_norm_ge hA₁_supp hA₂_supp hA₀_supp
  obtain ⟨RB, _, hRB⟩ := exists_planarPotential_norm_ge hB₁_supp hB₂_supp hB₀_supp
  obtain ⟨RA₀, _, hRA₀⟩ := exists_norm_ge_eq_zero_of_hasCompactSupport hA₀_supp
  obtain ⟨RB₀, _, hRB₀⟩ := exists_norm_ge_eq_zero_of_hasCompactSupport hB₀_supp
  set R := max (max RA RB) (max RA₀ RB₀)
  have hR_nn : 0 ≤ R := hRA_nn.trans ((le_max_left _ _).trans (le_max_left _ _))
  have hRA' : ∀ y u, R ≤ ‖y‖ → planarConnectionHiggsPotential A₁ A₂ A₀ (y, u) = 0 :=
    fun y u hy ↦ hRA y u (((le_max_left _ _).trans (le_max_left _ _)).trans hy)
  have hRB' : ∀ y u, R ≤ ‖y‖ → planarConnectionHiggsPotential B₁ B₂ B₀ (y, u) = 0 :=
    fun y u hy ↦ hRB y u (((le_max_right _ _).trans (le_max_left _ _)).trans hy)
  have hsum_zero : ∀ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 →
      (∫ s : ℝ, ((u 0 * (B₁ (x + s • u) 0 0 - A₁ (x + s • u) 0 0) +
          u 1 * (B₂ (x + s • u) 0 0 - A₂ (x + s • u) 0 0)) +
        (B₀ (x + s • u) 0 0 - A₀ (x + s • u) 0 0))) = 0 := fun u hu ↦ by
    obtain ⟨hSA, hIA⟩ := radon_rank_one_apply_zero_zero hA₁ hA₂ hA₀ hR_nn hRA' x hu
    obtain ⟨hSB, hIB⟩ := radon_rank_one_apply_zero_zero hB₁ hB₂ hB₀ hR_nn hRB' x hu
    have heq :=
      Real.exp_injective (hSA.symm.trans ((congrFun (congrFun (hS x u hu) 0) 0).trans hSB))
    have hsub : (∫ s : ℝ, (planarConnectionHiggsPotential B₁ B₂ B₀ (x + s • u, u) 0 0 -
        planarConnectionHiggsPotential A₁ A₂ A₀ (x + s • u, u) 0 0)) = 0 := by
      rw [integral_sub hIB hIA, heq, sub_self]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)).trans hsub
    simp only [planarConnectionHiggsPotential_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  set f₁ : ℝ → ℝ := fun s ↦ ξ 0 * (B₁ (x + s • ξ) 0 0 - A₁ (x + s • ξ) 0 0) +
    ξ 1 * (B₂ (x + s • ξ) 0 0 - A₂ (x + s • ξ) 0 0)
  set f₀ : ℝ → ℝ := fun s ↦ B₀ (x + s • ξ) 0 0 - A₀ (x + s • ξ) 0 0
  have hf₀_c : Continuous f₀ := by
    dsimp only [f₀]; have c1 := hA₀.matrix_elem 0 0; have c2 := hB₀.matrix_elem 0 0; fun_prop
  have hf₁_c : Continuous f₁ := by
    dsimp only [f₁]; have ca1 := hA₁.matrix_elem 0 0; have ca2 := hA₂.matrix_elem 0 0
    have cb1 := hB₁.matrix_elem 0 0; have cb2 := hB₂.matrix_elem 0 0; fun_prop
  have hf₀_supp : ∀ τ : ℝ, ‖x‖ + R ≤ |τ| → f₀ τ = 0 := fun τ hτ ↦ by
    have hr := (le_max_right _ _).trans (norm_ray_ge_of_abs_ge hξ hτ)
    simp [f₀, hRA₀ _ ((le_max_left _ _).trans hr), hRB₀ _ ((le_max_right _ _).trans hr)]
  have hf₁_supp : ∀ τ : ℝ, ‖x‖ + R ≤ |τ| → f₁ τ = 0 := fun τ hτ ↦ by
    have hr := norm_ray_ge_of_abs_ge hξ hτ
    have h1 := congrFun (congrFun (hRA' (x + τ • ξ) ξ hr) 0) 0
    have h2 := congrFun (congrFun (hRB' (x + τ • ξ) ξ hr) 0) 0
    have hA0' := hRA₀ (x + τ • ξ) ((le_max_left _ _).trans ((le_max_right _ _).trans hr))
    have hB0' := hRB₀ (x + τ • ξ) ((le_max_right _ _).trans ((le_max_right _ _).trans hr))
    simp only [planarConnectionHiggsPotential_apply, hA0', hB0', add_zero, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h1 h2
    dsimp only [f₁]; linear_combination h2 - h1
  have hf₁_int : Integrable f₁ :=
    hf₁_c.integrable_of_hasCompactSupport (hasCompactSupport_of_abs_ge_zero _ hf₁_supp)
  have hf₀_int : Integrable f₀ :=
    hf₀_c.integrable_of_hasCompactSupport (hasCompactSupport_of_abs_ge_zero _ hf₀_supp)
  have hpos : (∫ s : ℝ, f₁ s) + ∫ s : ℝ, f₀ s = 0 := by
    rw [← integral_add hf₁_int hf₀_int]; exact hsum_zero ξ hξ
  have hneg : -(∫ s : ℝ, f₁ s) + ∫ s : ℝ, f₀ s = 0 := by
    have hm := hsum_zero (-ξ) (by rw [norm_neg, hξ])
    rw [← integral_neg_eq_self] at hm
    have hcongr : (∫ s : ℝ, ((-ξ) 0 * (B₁ (x + (-s) • (-ξ)) 0 0 - A₁ (x + (-s) • (-ξ)) 0 0) +
          (-ξ) 1 * (B₂ (x + (-s) • (-ξ)) 0 0 - A₂ (x + (-s) • (-ξ)) 0 0) +
          (B₀ (x + (-s) • (-ξ)) 0 0 - A₀ (x + (-s) • (-ξ)) 0 0))) = ∫ s : ℝ, ((-f₁) s + f₀ s) :=
      integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by
        simp only [neg_smul_neg, PiLp.neg_apply, Pi.neg_apply, f₁, f₀]; ring)
    rw [hcongr, integral_add hf₁_int.neg hf₀_int,
      show (∫ a : ℝ, (-f₁) a) = ∫ a : ℝ, -f₁ a from rfl, integral_neg] at hm
    exact hm
  exact ⟨by linarith, by linarith⟩

private lemma scalar_eq_zero_of_ray_integrals_eq_zero
    {w₀ : EuclideanSpace ℝ (Fin 2) → ℝ} (hw₀ : Continuous w₀) (hw₀_supp : HasCompactSupport w₀)
    (hray : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ = 1 →
      (∫ s : ℝ, w₀ (x + s • ξ)) = 0) : ∀ x : EuclideanSpace ℝ (Fin 2), w₀ x = 0 := by
  set g₀ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (w₀ x : ℂ)
  have hg₀_c : Continuous g₀ := Complex.continuous_ofReal.comp hw₀
  have hg₀_int : Integrable g₀ volume :=
    hg₀_c.integrable_of_hasCompactSupport (hw₀_supp.comp_left Complex.ofReal_zero)
  obtain ⟨R, hR_nn, hR⟩ := exists_norm_ge_eq_zero_of_hasCompactSupport hw₀_supp
  have hg₀_ball : ∀ x, x ∉ Metric.closedBall 0 R → g₀ x = 0 := fun x hx ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx; simp [g₀, hR x hx.le]
  have hslice : ∀ v, ‖v‖ = 1 → ∀ y ∈ orthogonalHyperplane v,
      attenuatedRaySlice 0 g₀ 0 v y = 0 := fun v hv y _ ↦ by
    rw [attenuatedRaySlice_apply]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
      Pi.zero_apply, zero_apply, add_zero, g₀]
    exact (Complex.ofRealLI.integral_comp_comm (fun s : ℝ ↦ w₀ (y + s • v))).trans
      (by simp [hray y v hv])
  have hae := ae_eq_zero_of_attenuatedRaySlice_zero_eq_zero (le_rfl : 2 ≤ 2) hR_nn hg₀_int
    hg₀_ball hslice
  exact fun x ↦ Complex.ofReal_eq_zero.mp
    (congrFun ((hg₀_c.ae_eq_iff_eq volume continuous_zero).mp hae) x)

private lemma curl_eq_zero_of_oneForm_ray_integrals_eq_zero
    {w₁ w₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw₁ : ContDiff ℝ (⊤ : ℕ∞) w₁) (hw₂ : ContDiff ℝ (⊤ : ℕ∞) w₂)
    (hw₁_supp : HasCompactSupport w₁) (hw₂_supp : HasCompactSupport w₂)
    (hray : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ = 1 →
      (∫ s : ℝ, (ξ 0 * w₁ (x + s • ξ) + ξ 1 * w₂ (x + s • ξ))) = 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ w₂ x (EuclideanSpace.single 0 1) = fderiv ℝ w₁ x (EuclideanSpace.single 1 1) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) 0)
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) 1)
  set g₁ : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) :=
    fun y ↦ (w₁ y : ℂ) • L₀ + (w₂ y : ℂ) • L₁
  have hg₁_apply : ∀ y u : EuclideanSpace ℝ (Fin 2),
      g₁ y u = ((u 0 * w₁ y + u 1 * w₂ y : ℝ) : ℂ) := fun y u ↦ by
    simp only [g₁, L₀, L₁, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      EuclideanSpace.proj, PiLp.proj_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    push_cast; ring
  obtain ⟨R₁, hR₁_nn, hR₁⟩ := exists_norm_ge_eq_zero_of_hasCompactSupport hw₁_supp
  obtain ⟨R₂, _, hR₂⟩ := exists_norm_ge_eq_zero_of_hasCompactSupport hw₂_supp
  set R := max R₁ R₂
  have hR_nn : 0 ≤ R := hR₁_nn.trans (le_max_left R₁ R₂)
  have hg₁_norm : ∀ y, R ≤ ‖y‖ → g₁ y = 0 := fun y hy ↦ by
    simp [g₁, hR₁ y ((le_max_left _ _).trans hy), hR₂ y ((le_max_right _ _).trans hy)]
  have hg₁_ball : ∀ y, y ∉ Metric.closedBall 0 R → g₁ y = 0 := fun y hy ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy; exact hg₁_norm y hy.le
  have hg₁_c : Continuous g₁ := by
    dsimp only [g₁]; have c1 := hw₁.continuous; have c2 := hw₂.continuous; fun_prop
  have hg₁_int : Integrable g₁ volume :=
    hg₁_c.integrable_of_hasCompactSupport (hasCompactSupport_of_norm_ge_eq_zero R hg₁_norm)
  have hslice : ∀ v, ‖v‖ = 1 → ∀ y ∈ orthogonalHyperplane v,
      attenuatedRaySlice 0 0 g₁ v y = 0 := fun v hv y _ ↦ by
    rw [attenuatedRaySlice_apply]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul,
      Pi.zero_apply, zero_add, hg₁_apply]
    exact (Complex.ofRealLI.integral_comp_comm
      (fun s : ℝ ↦ v 0 * w₁ (y + s • v) + v 1 * w₂ (y + s • v))).trans (by simp [hray y v hv])
  set W₁ : EuclideanSpace ℝ (Fin 2) → ℂ := Complex.ofRealCLM ∘ w₁
  set W₂ : EuclideanSpace ℝ (Fin 2) → ℂ := Complex.ofRealCLM ∘ w₂
  have hW₁_cd : ContDiff ℝ (⊤ : ℕ∞) W₁ := Complex.ofRealCLM.contDiff.comp hw₁
  have hW₂_cd : ContDiff ℝ (⊤ : ℕ∞) W₂ := Complex.ofRealCLM.contDiff.comp hw₂
  have hW₁_cs : HasCompactSupport W₁ := hw₁_supp.comp_left Complex.ofReal_zero
  have hW₂_cs : HasCompactSupport W₂ := hw₂_supp.comp_left Complex.ofReal_zero
  have hW₁_int : Integrable W₁ := hW₁_cd.continuous.integrable_of_hasCompactSupport hW₁_cs
  have hW₂_int : Integrable W₂ := hW₂_cd.continuous.integrable_of_hasCompactSupport hW₂_cs
  have hW₁_fd_int : Integrable (fderiv ℝ W₁) :=
    (hW₁_cd.continuous_fderiv (by decide)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hW₁_cs.isCompact (support_fderiv_subset ℝ))
  have hW₂_fd_int : Integrable (fderiv ℝ W₂) :=
    (hW₂_cd.continuous_fderiv (by decide)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hW₂_cs.isCompact (support_fderiv_subset ℝ))
  set dW₂ : EuclideanSpace ℝ (Fin 2) → ℂ := fun y ↦ fderiv ℝ W₂ y e₀
  set dW₁ : EuclideanSpace ℝ (Fin 2) → ℂ := fun y ↦ fderiv ℝ W₁ y e₁
  have hdW₂_int : Integrable dW₂ := (ContinuousLinearMap.apply ℝ ℂ e₀).integrable_comp hW₂_fd_int
  have hdW₁_int : Integrable dW₁ := (ContinuousLinearMap.apply ℝ ℂ e₁).integrable_comp hW₁_fd_int
  have hfour_zero : ∀ ζ : EuclideanSpace ℝ (Fin 2), 𝓕 (fun y ↦ dW₂ y - dW₁ y) ζ = 0 := fun ζ ↦ by
    have hcurl := fourier_curl_of_attenuatedRaySlice_eq_zero hR_nn
      (integrable_zero _ _ _) hg₁_int hg₁_ball hslice ((2 * Real.pi) • ζ) e₀ e₁
    have hge₀ : (fun y ↦ g₁ y e₀) = W₁ := by ext y; simp [hg₁_apply, e₀, W₁]
    have hge₁ : (fun y ↦ g₁ y e₁) = W₂ := by ext y; simp [hg₁_apply, e₁, W₂]
    have hscale : (2 * Real.pi)⁻¹ • ((2 * Real.pi) • ζ) = ζ := by
      rw [smul_smul, inv_mul_cancel₀ Real.two_pi_pos.ne', one_smul]
    rw [angularVectorFourierEuclidean_clm_apply hg₁_int _ e₀,
      angularVectorFourierEuclidean_clm_apply hg₁_int _ e₁, hge₀, hge₁,
      angularFourierEuclidean_eq_fourier, angularFourierEuclidean_eq_fourier, hscale,
      inner_smul_right, inner_smul_right, real_inner_comm ζ e₁, real_inner_comm ζ e₀] at hcurl
    have hf₂ := TauCeti.fourier_fderiv_apply hW₂_int (hW₂_cd.differentiable (by decide))
      hW₂_fd_int e₀ ζ
    have hf₁ := TauCeti.fourier_fderiv_apply hW₁_int (hW₁_cd.differentiable (by decide))
      hW₁_fd_int e₁ ζ
    have hexp_int : ∀ {h : EuclideanSpace ℝ (Fin 2) → ℂ}, Integrable h →
        Integrable (fun v ↦ Complex.exp (↑(-2 * Real.pi * ⟪v, ζ⟫) * Complex.I) • h v) :=
      fun hh ↦ hh.norm.mono'
        ((by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin 2) ↦
          Complex.exp (↑(-2 * Real.pi * ⟪v, ζ⟫) * Complex.I)).aestronglyMeasurable.smul
            hh.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun v ↦ by
          rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul])
    have hsub_f : 𝓕 (fun y ↦ dW₂ y - dW₁ y) ζ = 𝓕 dW₂ ζ - 𝓕 dW₁ ζ := by
      simp only [Real.fourier_eq', smul_sub]
      exact integral_sub (hexp_int hdW₂_int) (hexp_int hdW₁_int)
    rw [hsub_f]; dsimp only [dW₂, dW₁]; rw [hf₂, hf₁]; simp only [smul_eq_mul]
    push_cast at hcurl ⊢; linear_combination Complex.I * hcurl.symm
  have hae := ae_eq_zero_of_integrable_of_fourier_eq_zero (hdW₂_int.sub hdW₁_int) hfour_zero
  have hcont_diff : Continuous (fun y ↦ dW₂ y - dW₁ y) := by
    dsimp only [dW₂, dW₁]
    have c2 := hW₂_cd.continuous_fderiv (by decide)
    have c1 := hW₁_cd.continuous_fderiv (by decide); fun_prop
  have hzero_pt := congrFun ((hcont_diff.ae_eq_iff_eq volume continuous_zero).mp hae) x
  dsimp only [dW₂, dW₁] at hzero_pt
  have hd2_eq : fderiv ℝ W₂ x e₀ = ((fderiv ℝ w₂ x e₀ : ℝ) : ℂ) :=
    DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x
      (hw₂.differentiable (by decide) x).hasFDerivAt).fderiv e₀
  have hd1_eq : fderiv ℝ W₁ x e₁ = ((fderiv ℝ w₁ x e₁ : ℝ) : ℂ) :=
    DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x
      (hw₁.differentiable (by decide) x).hasFDerivAt).fderiv e₁
  rw [hd2_eq, hd1_eq] at hzero_pt
  exact Complex.ofReal_injective (sub_eq_zero.mp hzero_pt)

private noncomputable def poincarePotential (w₁ : EuclideanSpace ℝ (Fin 2) → ℝ) (R : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ t in (-R)..(x 0), w₁ (t • EuclideanSpace.single 0 1 + x 1 • EuclideanSpace.single 1 1)

private lemma norm_sq_add_smul_single (t s : ℝ) :
    ‖t • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) +
      s • EuclideanSpace.single 1 1‖ ^ 2 = t ^ 2 + s ^ 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  have horth : ⟪t • e₀, s • e₁⟫ = 0 := by
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    simp [e₀, e₁, EuclideanSpace.inner_single_left]
  rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, norm_smul, he₀, he₁,
    mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

private lemma contDiff_poincarePotential {w₁ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw₁ : ContDiff ℝ (⊤ : ℕ∞) w₁) (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (poincarePotential w₁ R) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let α := Set.Icc (0 : ℝ) 1
  let μ : Measure α := Measure.comap Subtype.val volume
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    have himg : Subtype.val '' (Set.univ : Set α) = α := by ext z; simp
    rw [Measure.comap_apply _ Subtype.val_injective
      (fun _ hs ↦ measurableSet_Icc.subtype_image hs) _ MeasurableSet.univ, himg]
    exact measure_Icc_lt_top⟩
  set F : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ :=
    fun p ↦ w₁ (((p.1 0 + R) * p.2 + (-R)) • e₀ + p.1 1 • e₁)
  have hp0 : ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst
  have hp1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F := by dsimp only [F]; fun_prop
  have hint_cd : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ ∫ y : α, (1 : ℝ) • F (x, y.val) ∂μ) :=
    contDiffOn_univ.mp (TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := μ)
      (g := fun _ : α ↦ (1 : ℝ)) (integrable_const (1 : ℝ)) continuous_subtypeVal isOpen_univ
      hF_cd.contDiffOn (U := Set.univ) (fun _ _ _ ↦ Set.mem_univ _))
  have hψ_eq : poincarePotential w₁ R = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (x 0 + R) * ∫ y : α, (1 : ℝ) • F (x, y.val) ∂μ := by
    ext x; dsimp only [poincarePotential]
    have hsub := integral_subtype_comap (s := Set.Icc (0 : ℝ) 1) measurableSet_Icc
      (μ := volume) (fun u ↦ F (x, u))
    simp only [one_smul, α, μ]
    rw [hsub, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hsc := intervalIntegral.smul_integral_comp_mul_add (a := (0 : ℝ)) (b := 1)
      (f := fun t ↦ w₁ (t • e₀ + x 1 • e₁)) (x 0 + R) (-R)
    simp only [F, smul_eq_mul, mul_zero, zero_add, mul_one, add_neg_cancel_right] at hsc ⊢
    exact hsc.symm
  rw [hψ_eq]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.add contDiff_const).mul hint_cd

private lemma fderiv_poincarePotential {w₁ w₂ : EuclideanSpace ℝ (Fin 2) → ℝ} {R : ℝ}
    (hR_pos : 0 < R) (hw₁ : ContDiff ℝ (⊤ : ℕ∞) w₁) (hw₂ : ContDiff ℝ (⊤ : ℕ∞) w₂)
    (hw₂_R : ∀ y, R ≤ ‖y‖ → w₂ y = 0)
    (hcurl : ∀ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ w₂ x (EuclideanSpace.single 0 1) = fderiv ℝ w₁ x (EuclideanSpace.single 1 1))
    (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (poincarePotential w₁ R) x (EuclideanSpace.single 0 1) = w₁ x ∧
      fderiv ℝ (poincarePotential w₁ R) x (EuclideanSpace.single 1 1) = w₂ x := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  set ψ := poincarePotential w₁ R
  have hψ_diff : ∀ y, DifferentiableAt ℝ ψ y :=
    fun y ↦ (contDiff_poincarePotential hw₁ R).differentiable (by decide) y
  have hpt : x 0 • e₀ + x 1 • e₁ = x := (euclidean2_eq_sum_single x).symm
  refine ⟨?_, ?_⟩
  · have hlin : HasDerivAt (fun s : ℝ ↦ s • e₀ + x 1 • e₁) e₀ (x 0) := by
      simpa using ((hasDerivAt_id (x 0)).smul_const e₀).add_const (x 1 • e₁)
    have hd1 : HasDerivAt (fun s : ℝ ↦ ψ (s • e₀ + x 1 • e₁)) (fderiv ℝ ψ x e₀) (x 0) := by
      have h := (hψ_diff (x 0 • e₀ + x 1 • e₁)).hasFDerivAt.comp_hasDerivAt (x 0) hlin
      rwa [hpt] at h
    have hfun_eq : (fun s : ℝ ↦ ψ (s • e₀ + x 1 • e₁)) =
        fun s : ℝ ↦ ∫ t in (-R)..s, w₁ (t • e₀ + x 1 • e₁) := by
      ext s; simp [ψ, poincarePotential, e₀, e₁]
    have hc : Continuous (fun t : ℝ ↦ w₁ (t • e₀ + x 1 • e₁)) := by
      have cw1 := hw₁.continuous; fun_prop
    have hd2 : HasDerivAt (fun s : ℝ ↦ ψ (s • e₀ + x 1 • e₁)) (w₁ x) (x 0) := by
      rw [hfun_eq]; simpa [hpt] using (hc.integral_hasStrictDerivAt (-R) (x 0)).hasDerivAt
    exact hd1.unique hd2
  · have hlin : HasDerivAt (fun s : ℝ ↦ x 0 • e₀ + s • e₁) e₁ (x 1) := by
      simpa using ((hasDerivAt_id (x 1)).smul_const e₁).const_add (x 0 • e₀)
    have hd1 : HasDerivAt (fun s : ℝ ↦ ψ (x 0 • e₀ + s • e₁)) (fderiv ℝ ψ x e₁) (x 1) := by
      have h := (hψ_diff (x 0 • e₀ + x 1 • e₁)).hasFDerivAt.comp_hasDerivAt (x 1) hlin
      rwa [hpt] at h
    set G : ℝ × ℝ → ℝ := fun p ↦ w₁ (p.2 • e₀ + p.1 • e₁)
    have hG_cd : ContDiff ℝ (⊤ : ℕ∞) G := by dsimp only [G]; fun_prop
    have hleib := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ
      (hG_cd.contDiffOn.of_le (by decide)) (x₀ := x 1) (a := -R) (b := x 0)
      (fun _ _ ↦ Set.mem_univ _)).2
    have hfun_eq : (fun s : ℝ ↦ ψ (x 0 • e₀ + s • e₁)) =
        fun s : ℝ ↦ ∫ t in (-R)..(x 0), G (s, t) := by
      ext s; simp [ψ, poincarePotential, G, e₀, e₁]
    rw [hfun_eq] at hd1
    have hfdG : ∀ t : ℝ, fderiv ℝ G (x 1, t) (1, 0) = fderiv ℝ w₂ (t • e₀ + x 1 • e₁) e₀ :=
      fun t ↦ by
        have hd_in : HasDerivAt (fun s : ℝ ↦ t • e₀ + s • e₁) e₁ (x 1) := by
          simpa using ((hasDerivAt_id (x 1)).smul_const e₁).const_add (t • e₀)
        have hd_pt : HasDerivAt (fun s : ℝ ↦ (s, t)) (1, 0) (x 1) := by
          simpa using ((hasDerivAt_id (x 1)).hasFDerivAt.prodMk
            (hasDerivAt_const (x 1) t).hasFDerivAt).hasDerivAt
        have hd_G1 :=
          (hG_cd.differentiable (by decide) (x 1, t)).hasFDerivAt.comp_hasDerivAt (x 1) hd_pt
        have hd_G2 : HasDerivAt (G ∘ fun s ↦ (s, t))
            (fderiv ℝ w₁ (t • e₀ + x 1 • e₁) e₁) (x 1) :=
          (hw₁.differentiable (by decide) (t • e₀ + x 1 • e₁)).hasFDerivAt.comp_hasDerivAt
            (x 1) hd_in
        rw [hd_G1.unique hd_G2, ← hcurl (t • e₀ + x 1 • e₁)]
    have hw₂_d : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ w₂ (u • e₀ + x 1 • e₁))
        (fderiv ℝ w₂ (t • e₀ + x 1 • e₁) e₀) t := fun t ↦
      (hw₂.differentiable (by decide) (t • e₀ + x 1 • e₁)).hasFDerivAt.comp_hasDerivAt t
        (by simpa using ((hasDerivAt_id t).smul_const e₀).add_const (x 1 • e₁))
    have hw₂_d_c : Continuous (fun t : ℝ ↦ fderiv ℝ w₂ (t • e₀ + x 1 • e₁) e₀) := by
      have cf := hw₂.continuous_fderiv (by decide); fun_prop
    have hw₂_negR : w₂ ((-R) • e₀ + x 1 • e₁) = 0 := hw₂_R _ (by
      have hsq : R ^ 2 ≤ ‖(-R) • e₀ + x 1 • e₁‖ ^ 2 := by
        rw [norm_sq_add_smul_single]; nlinarith [sq_nonneg (x 1)]
      nlinarith [norm_nonneg ((-R) • e₀ + x 1 • e₁)])
    have hint_eq : (∫ t in (-R)..(x 0), fderiv ℝ G (x 1, t) (1, 0)) = w₂ x := by
      simp_rw [hfdG]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hw₂_d t)
        (hw₂_d_c.intervalIntegrable (-R) (x 0)), hw₂_negR, sub_zero, hpt]
    rw [hint_eq] at hleib; exact hd1.unique hleib

private lemma poincarePotential_eq_zero_of_norm_ge {w₁ : EuclideanSpace ℝ (Fin 2) → ℝ} {R : ℝ}
    (hR_pos : 0 < R) (hw₁_c : Continuous w₁) (hw₁_R : ∀ y, R ≤ ‖y‖ → w₁ y = 0)
    (hray₁ : ∀ x₂ : ℝ,
      (∫ t : ℝ, w₁ (t • EuclideanSpace.single 0 1 + x₂ • EuclideanSpace.single 1 1)) = 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : R ≤ ‖x‖) : poincarePotential w₁ R x = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hx_sq : R ^ 2 ≤ (x 0) ^ 2 + (x 1) ^ 2 := by
    have hpt : x 0 • e₀ + x 1 • e₁ = x := (euclidean2_eq_sum_single x).symm
    rw [← norm_sq_add_smul_single (x 0) (x 1), hpt]; exact pow_le_pow_left₀ hR_pos.le hx 2
  rcases le_or_gt (x 0) 0 with hx0 | hx0
  · refine intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
    have ht_le : t ≤ max (-R) (x 0) := (Set.uIoc_subset_uIcc ht).2
    have ht_nonpos : t ≤ 0 := ht_le.trans (max_le (by linarith) hx0)
    have ht_sq : R ^ 2 ≤ ‖t • e₀ + x 1 • e₁‖ ^ 2 := by
      rcases le_or_gt t (-R) with htR | htR
      · rw [norm_sq_add_smul_single]; nlinarith [sq_nonneg (x 1)]
      · have htx : t ≤ x 0 := by rcases max_choice (-R) (x 0) with hm | hm <;> linarith
        rw [norm_sq_add_smul_single]; nlinarith
    exact hw₁_R _ (by nlinarith [norm_nonneg (t • e₀ + x 1 • e₁)])
  · set M := max R (x 0)
    have hsupp_line : ∀ t : ℝ, M ≤ |t| → w₁ (t • e₀ + x 1 • e₁) = 0 := fun t ht ↦ by
      have h2 : R ^ 2 ≤ t ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ hR_pos.le ((le_max_left R (x 0)).trans ht) 2
      have hsq : R ^ 2 ≤ ‖t • e₀ + x 1 • e₁‖ ^ 2 := by
        rw [norm_sq_add_smul_single]; nlinarith [sq_nonneg (x 1)]
      exact hw₁_R _ (by nlinarith [norm_nonneg (t • e₀ + x 1 • e₁)])
    have hleft : ∫ t in (-M)..(-R), w₁ (t • e₀ + x 1 • e₁) = 0 :=
      intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun t ht ↦ by
        rw [Set.uIoc_of_le (by linarith [le_max_left R (x 0)])] at ht
        have hsq : R ^ 2 ≤ ‖t • e₀ + x 1 • e₁‖ ^ 2 := by
          rw [norm_sq_add_smul_single]; nlinarith [ht.2, sq_nonneg (x 1)]
        exact hw₁_R _ (by nlinarith [norm_nonneg (t • e₀ + x 1 • e₁)]))
    have hright : ∫ t in (x 0)..M, w₁ (t • e₀ + x 1 • e₁) = 0 :=
      intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun t ht ↦ by
        rw [Set.uIoc_of_le (le_max_right R (x 0))] at ht
        have hsq : R ^ 2 ≤ ‖t • e₀ + x 1 • e₁‖ ^ 2 := by
          rw [norm_sq_add_smul_single]; nlinarith [ht.1, sq_nonneg (x 1)]
        exact hw₁_R _ (by nlinarith [norm_nonneg (t • e₀ + x 1 • e₁)]))
    have hc : Continuous (fun t : ℝ ↦ w₁ (t • e₀ + x 1 • e₁)) := by fun_prop
    have hfull : ∫ t in (-M)..M, w₁ (t • e₀ + x 1 • e₁) = ∫ t : ℝ, w₁ (t • e₀ + x 1 • e₁) := by
      rw [intervalIntegral.integral_of_le (by linarith [le_max_left R (x 0)])]
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ hsupp_line t ?_
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht; rcases ht with h | h <;>
        [exact (by linarith : M ≤ -t).trans (neg_le_abs t); exact h.le.trans (le_abs_self t)]
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (-M) (-R))
      (hc.intervalIntegrable (μ := volume) (-R) (x 0))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) (-M) (x 0))
      (hc.intervalIntegrable (μ := volume) (x 0) M)
    rw [hleft, zero_add] at hsplit1
    rw [← hsplit1, hright, add_zero, hfull, hray₁ (x 1)] at hsplit2
    exact hsplit2

end RankOneHelpers

/-- Unconditional planar gauge uniqueness in rank $n = 1$: two smooth, compactly supported planar
connection-plus-Higgs triples in $C_c^\infty(\mathbb{R}^2; M_1(\mathbb{R}))$ with equal
non-Abelian Radon transforms on $\mathbb{R}^2 \times \mathbb{S}^1$ are planar gauge equivalent. -/
theorem isPlanarGaugeEquivalent_one_of_planarNonAbelianRadonTransform_eq
    {A₁ A₂ A₀ B₁ B₂ B₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 1) (Fin 1) ℝ}
    (hA₁ : ContDiff ℝ (⊤ : ℕ∞) A₁) (hA₂ : ContDiff ℝ (⊤ : ℕ∞) A₂)
    (hA₀ : ContDiff ℝ (⊤ : ℕ∞) A₀)
    (hB₁ : ContDiff ℝ (⊤ : ℕ∞) B₁) (hB₂ : ContDiff ℝ (⊤ : ℕ∞) B₂)
    (hB₀ : ContDiff ℝ (⊤ : ℕ∞) B₀)
    (hA₁_supp : HasCompactSupport A₁) (hA₂_supp : HasCompactSupport A₂)
    (hA₀_supp : HasCompactSupport A₀)
    (hB₁_supp : HasCompactSupport B₁) (hB₂_supp : HasCompactSupport B₂)
    (hB₀_supp : HasCompactSupport B₀)
    (hS : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ = 1 →
      planarNonAbelianRadonTransform A₁ A₂ A₀ x ξ =
        planarNonAbelianRadonTransform B₁ B₂ B₀ x ξ) :
    IsPlanarGaugeEquivalent A₁ A₂ A₀ B₁ B₂ B₀ := by
  set w₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ B₁ x 0 0 - A₁ x 0 0
  set w₂ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ B₂ x 0 0 - A₂ x 0 0
  set w₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ B₀ x 0 0 - A₀ x 0 0
  have hw₁_cd : ContDiff ℝ (⊤ : ℕ∞) w₁ :=
    (contDiff_matrix_elem hB₁ 0 0).sub (contDiff_matrix_elem hA₁ 0 0)
  have hw₂_cd : ContDiff ℝ (⊤ : ℕ∞) w₂ :=
    (contDiff_matrix_elem hB₂ 0 0).sub (contDiff_matrix_elem hA₂ 0 0)
  have hw₀_cd : ContDiff ℝ (⊤ : ℕ∞) w₀ :=
    (contDiff_matrix_elem hB₀ 0 0).sub (contDiff_matrix_elem hA₀ 0 0)
  have hcs_el : ∀ {M : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 1) (Fin 1) ℝ},
      HasCompactSupport M → HasCompactSupport (fun x ↦ M x 0 0) := fun hM ↦
    hM.comp_left (g := fun Q : Matrix (Fin 1) (Fin 1) ℝ ↦ Q 0 0) rfl
  have hw₁_supp : HasCompactSupport w₁ := (hcs_el hB₁_supp).sub (hcs_el hA₁_supp)
  have hw₂_supp : HasCompactSupport w₂ := (hcs_el hB₂_supp).sub (hcs_el hA₂_supp)
  have hw₀_supp : HasCompactSupport w₀ := (hcs_el hB₀_supp).sub (hcs_el hA₀_supp)
  have hpar := fun x {ξ} (hξ : ‖ξ‖ = 1) ↦ parity_ray_integrals_eq_zero_of_radon_eq
    hA₁.continuous hA₂.continuous hA₀.continuous hB₁.continuous hB₂.continuous hB₀.continuous
    hA₁_supp hA₂_supp hA₀_supp hB₁_supp hB₂_supp hB₀_supp hS x hξ
  have hw₀_zero : ∀ x, w₀ x = 0 := scalar_eq_zero_of_ray_integrals_eq_zero
    hw₀_cd.continuous hw₀_supp fun x _ hξ ↦ (hpar x hξ).1
  have hcurl := curl_eq_zero_of_oneForm_ray_integrals_eq_zero hw₁_cd hw₂_cd hw₁_supp hw₂_supp
    fun x _ hξ ↦ (hpar x hξ).2
  have hray₁ : ∀ x₂ : ℝ,
      (∫ t : ℝ, w₁ (t • EuclideanSpace.single 0 1 + x₂ • EuclideanSpace.single 1 1)) = 0 := by
    intro x₂
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have h := (hpar (x₂ • e₁) (by simp [e₀] : ‖e₀‖ = 1)).2
    refine (integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)).trans h
    simp [e₀, e₁, add_comm (t • e₀) (x₂ • e₁), w₁]
  obtain ⟨R₁, hR₁_nn, hR₁⟩ := exists_norm_ge_eq_zero_of_hasCompactSupport hw₁_supp
  obtain ⟨R₂, _, hR₂⟩ := exists_norm_ge_eq_zero_of_hasCompactSupport hw₂_supp
  set R : ℝ := max R₁ R₂ + 1
  have hR_pos : 0 < R := by linarith [le_max_left R₁ R₂]
  have hw₁_R : ∀ y, R ≤ ‖y‖ → w₁ y = 0 := fun y hy ↦
    hR₁ y (((le_max_left R₁ R₂).trans (by linarith)).trans hy)
  have hw₂_R : ∀ y, R ≤ ‖y‖ → w₂ y = 0 := fun y hy ↦
    hR₂ y (((le_max_right R₁ R₂).trans (by linarith)).trans hy)
  set ψ := poincarePotential w₁ R
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ := contDiff_poincarePotential hw₁_cd R
  have hψ_fd := fderiv_poincarePotential hR_pos hw₁_cd hw₂_cd hw₂_R hcurl
  set g : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 1) (Fin 1) ℝ := fun x ↦ Real.exp (ψ x) • 1
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_matrix_of_elem fun i j ↦ by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    dsimp only [g]; simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact Real.contDiff_exp.comp hψ_cd
  have hg_inv : ∀ x, (g x)⁻¹ = Real.exp (-ψ x) • 1 := fun x ↦
    matrix_inv_eq_of_mul_eq_one
      (by simp [g, smul_smul, ← Real.exp_add]) (by simp [g, smul_smul, ← Real.exp_add])
  have hg_unit : ∀ x, IsUnit (g x) := fun x ↦
    ⟨⟨g x, Real.exp (-ψ x) • 1, by simp [g, smul_smul, ← Real.exp_add],
      by simp [g, smul_smul, ← Real.exp_add]⟩, rfl⟩
  have hg_fd : ∀ x v, fderiv ℝ g x v = (Real.exp (ψ x) * fderiv ℝ ψ x v) • 1 := fun x v ↦ by
    let smulOne : ℝ →L[ℝ] Matrix (Fin 1) (Fin 1) ℝ :=
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) 1
    have hd_g : HasFDerivAt g _ x := smulOne.hasFDerivAt.comp x
      ((Real.hasDerivAt_exp (ψ x)).hasFDerivAt.comp x
        (hψ_cd.differentiable (by decide) x).hasFDerivAt)
    rw [hd_g.fderiv]; simp [smulOne, mul_comm]
  have hexp_conj : ∀ x (a b : ℝ),
      b • (1 : Matrix (Fin 1) (Fin 1) ℝ) =
        g x * (a • 1) * (g x)⁻¹ + (Real.exp (ψ x) * (b - a)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) *
          (g x)⁻¹ := fun x a b ↦ by
    have hexp : Real.exp (ψ x) * Real.exp (-ψ x) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hg_inv x]; ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [g, Matrix.add_apply, Matrix.mul_smul, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    calc b = a * (Real.exp (ψ x) * Real.exp (-ψ x)) +
            (b - a) * (Real.exp (ψ x) * Real.exp (-ψ x)) := by rw [hexp]; ring
      _ = _ := by ring
  refine ⟨g, hg_cd, hg_unit, ⟨R, hR_pos, fun x hx ↦ by
      simp [g, ψ, poincarePotential_eq_zero_of_norm_ge hR_pos hw₁_cd.continuous hw₁_R hray₁ hx]⟩,
    fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hg_fd x _, (hψ_fd x).1]
    nth_rw 1 [matrix_fin_one_eq_smul_one (B₁ x), matrix_fin_one_eq_smul_one (A₁ x)]
    exact hexp_conj x (A₁ x 0 0) (B₁ x 0 0)
  · rw [hg_fd x _, (hψ_fd x).2]
    nth_rw 1 [matrix_fin_one_eq_smul_one (B₂ x), matrix_fin_one_eq_smul_one (A₂ x)]
    exact hexp_conj x (A₂ x 0 0) (B₂ x 0 0)
  · have hb0 : B₀ x 0 0 = A₀ x 0 0 := sub_eq_zero.mp (hw₀_zero x)
    have h0 := hexp_conj x (A₀ x 0 0) (A₀ x 0 0)
    rw [sub_self, mul_zero, zero_smul, zero_mul, add_zero] at h0
    rw [matrix_fin_one_eq_smul_one (A₀ x), matrix_fin_one_eq_smul_one (B₀ x), hb0]
    exact h0

/-- Unconditional planar gauge uniqueness in ranks $n \le 1$: two smooth, compactly supported
planar connection-plus-Higgs triples in $C_c^\infty(\mathbb{R}^2; M_n(\mathbb{R}))$ ($n \le 1$)
with equal non-Abelian Radon transforms on $\mathbb{R}^2 \times \mathbb{S}^1$ are planar gauge
equivalent. -/
theorem isPlanarGaugeEquivalent_of_le_one {n : ℕ} (hn : n ≤ 1)
    {A₁ A₂ A₀ B₁ B₂ B₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}
    (hA₁ : ContDiff ℝ (⊤ : ℕ∞) A₁) (hA₂ : ContDiff ℝ (⊤ : ℕ∞) A₂)
    (hA₀ : ContDiff ℝ (⊤ : ℕ∞) A₀)
    (hB₁ : ContDiff ℝ (⊤ : ℕ∞) B₁) (hB₂ : ContDiff ℝ (⊤ : ℕ∞) B₂)
    (hB₀ : ContDiff ℝ (⊤ : ℕ∞) B₀)
    (hA₁_supp : HasCompactSupport A₁) (hA₂_supp : HasCompactSupport A₂)
    (hA₀_supp : HasCompactSupport A₀)
    (hB₁_supp : HasCompactSupport B₁) (hB₂_supp : HasCompactSupport B₂)
    (hB₀_supp : HasCompactSupport B₀)
    (hS : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ = 1 →
      planarNonAbelianRadonTransform A₁ A₂ A₀ x ξ =
        planarNonAbelianRadonTransform B₁ B₂ B₀ x ξ) :
    IsPlanarGaugeEquivalent A₁ A₂ A₀ B₁ B₂ B₀ := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
  · exact isPlanarGaugeEquivalent_zero A₁ A₂ A₀ B₁ B₂ B₀
  · exact isPlanarGaugeEquivalent_one_of_planarNonAbelianRadonTransform_eq
      hA₁ hA₂ hA₀ hB₁ hB₂ hB₀ hA₁_supp hA₂_supp hA₀_supp hB₁_supp hB₂_supp hB₀_supp hS

/-- Full scattering-data characterization of planar gauge equivalence in ranks $n \le 1$ for
smooth compactly supported triples. -/
theorem isPlanarGaugeEquivalent_iff_of_le_one {n : ℕ} (hn : n ≤ 1)
    {A₁ A₂ A₀ B₁ B₂ B₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ}
    (hA₁ : ContDiff ℝ (⊤ : ℕ∞) A₁) (hA₂ : ContDiff ℝ (⊤ : ℕ∞) A₂)
    (hA₀ : ContDiff ℝ (⊤ : ℕ∞) A₀)
    (hB₁ : ContDiff ℝ (⊤ : ℕ∞) B₁) (hB₂ : ContDiff ℝ (⊤ : ℕ∞) B₂)
    (hB₀ : ContDiff ℝ (⊤ : ℕ∞) B₀)
    (hA₁_supp : HasCompactSupport A₁) (hA₂_supp : HasCompactSupport A₂)
    (hA₀_supp : HasCompactSupport A₀)
    (hB₁_supp : HasCompactSupport B₁) (hB₂_supp : HasCompactSupport B₂)
    (hB₀_supp : HasCompactSupport B₀) :
    IsPlanarGaugeEquivalent A₁ A₂ A₀ B₁ B₂ B₀ ↔
      ∀ x : EuclideanSpace ℝ (Fin 2), ∀ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ = 1 →
        planarNonAbelianRadonTransform A₁ A₂ A₀ x ξ =
          planarNonAbelianRadonTransform B₁ B₂ B₀ x ξ :=
  ⟨fun h x _ hξ ↦ (h.planarNonAbelianRadonTransform_eq
      hA₁.continuous hA₂.continuous hA₀.continuous hA₁_supp hA₂_supp hA₀_supp x hξ).symm,
    isPlanarGaugeEquivalent_of_le_one hn
      hA₁ hA₂ hA₀ hB₁ hB₂ hB₀ hA₁_supp hA₂_supp hA₀_supp hB₁_supp hB₂_supp hB₀_supp⟩

end AbelianUniqueness

end MeasureTheory
