module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.ODE.DysonSeries

import Mathlib.Analysis.ODE.ExistUnique

/-!
# Matrix Ray Transport and the Non-Abelian Radon Transform

Develops the two-parameter matrix ray propagator `MeasureTheory.rayPropagator`, incoming ray
fundamental matrix `MeasureTheory.rayFundamentalMatrix`, and non-Abelian Radon transform
`MeasureTheory.nonAbelianRadonTransform` for real $n \times n$ matrix potentials along oriented
rays $s \mapsto x + s\xi$ in a real normed space $E$, with connection-plus-Higgs, planar,
pure-Higgs, and $(n + 1) \times (n + 1)$ block upper-triangular specializations.

## Main declarations

- `MeasureTheory.rayPropagator`, `MeasureTheory.HasRayFundamentalMatrix`,
  `MeasureTheory.rayFundamentalMatrix`, `MeasureTheory.HasNonAbelianRadonTransform`,
  `MeasureTheory.nonAbelianRadonTransform`, `MeasureTheory.connectionHiggsPotential`,
  `MeasureTheory.planarConnectionHiggsPotential`, `MeasureTheory.planarRayFundamentalMatrix`,
  `MeasureTheory.planarNonAbelianRadonTransform`, `MeasureTheory.pureHiggsPotential`.
- `MeasureTheory.hasDerivAt_rayPropagator`, `MeasureTheory.rayPropagator_eq_one_add_integral`,
  `MeasureTheory.norm_rayPropagator_le_exp`, `MeasureTheory.eq_of_matrix_ode_ivp`,
  `MeasureTheory.eqOn_Icc_of_matrix_ode_ivp`, `MeasureTheory.rayPropagator_mul`,
  `MeasureTheory.rayPropagator_inv`, `MeasureTheory.rayPropagator_shift`,
  `MeasureTheory.rayPropagator_eq_exp_of_smul_on_uIcc`,
  `MeasureTheory.rayFundamentalMatrix_shift_eq_rayPropagator`,
  `MeasureTheory.nonAbelianRadonTransform_eq_rayPropagator`,
  `MeasureTheory.eq_rayFundamentalMatrix_of_ode_tendsto_atBot`,
  `MeasureTheory.hasNonAbelianRadonTransform_shift_and_eq`,
  `MeasureTheory.nonAbelianRadonTransform_duhamel`,
  `MeasureTheory.norm_nonAbelianRadonTransform_duhamel_remainder_le`.
- `MeasureTheory.rayPropagator_mem_specialOrthogonalGroup`,
  `MeasureTheory.rayFundamentalMatrix_mem_specialOrthogonalGroup`,
  `MeasureTheory.nonAbelianRadonTransform_mem_specialOrthogonalGroup`,
  `MeasureTheory.blockUpperTriangularMatrix`, `MeasureTheory.blockUpperPotential`,
  `MeasureTheory.matrixAttenuatedRayIntegral`, `MeasureTheory.planarMatrixAttenuatedRayIntegral`,
  `MeasureTheory.rayFundamentalMatrix_blockUpperPotential_shift`,
  `MeasureTheory.nonAbelianRadonTransform_blockUpperPotential`.

## References

* Naeem M. Desai, William R. B. Lionheart, Morten Sales, Markus Strobl, Søren Schmidt,
  *Polarimetric Neutron Tomography of Magnetic Fields: Uniqueness of Solution and
  Reconstruction*, arXiv:1903.10884 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace MeasureTheory

open Set Filter intervalIntegral
open scoped Matrix Matrix.Norms.L2Operator Topology

/-! ### 1. Matrix Ray Propagator, Fundamental Matrix, Radon Transform, and Potentials -/

section Definitions
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
variable (A : E × E → Matrix (Fin n) (Fin n) ℝ) (x ξ : E)

/-- Two-parameter matrix ray propagator $T_{A,x,\xi}(t, s) \in M_n(\mathbb{R})$ along
$\tau \mapsto x + \tau\xi$, defined via `TauCeti.dysonSeriesLeft`. -/
noncomputable def rayPropagator (t s : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  TauCeti.dysonSeriesLeft (fun u ↦ A (x + (s + u) • ξ, ξ)) (t - s)

lemma rayPropagator_def (t s : ℝ) : rayPropagator A x ξ t s =
    TauCeti.dysonSeriesLeft (fun u ↦ A (x + (s + u) • ξ, ξ)) (t - s) := rfl

@[simp, grind =] theorem rayPropagator_same (s : ℝ) : rayPropagator A x ξ s s = 1 := by
  rw [rayPropagator_def, sub_self, TauCeti.dysonSeriesLeft_zero]

/-- Convergence predicate for $\lim_{s_0 \to -\infty} T_{A,x,\xi}(0, s_0)$ in $M_n(\mathbb{R})$. -/
def HasRayFundamentalMatrix : Prop := ∃ M : Matrix (Fin n) (Fin n) ℝ,
  Filter.Tendsto (fun s₀ : ℝ ↦ rayPropagator A x ξ 0 s₀) Filter.atBot (nhds M)

lemma hasRayFundamentalMatrix_def : HasRayFundamentalMatrix A x ξ =
    ∃ M : Matrix (Fin n) (Fin n) ℝ,
      Filter.Tendsto (fun s₀ : ℝ ↦ rayPropagator A x ξ 0 s₀) Filter.atBot (nhds M) := rfl

@[simp, grind =]
theorem hasRayFundamentalMatrix_iff {A : E × E → Matrix (Fin n) (Fin n) ℝ} {x ξ : E} :
    HasRayFundamentalMatrix A x ξ ↔ ∃ M : Matrix (Fin n) (Fin n) ℝ,
      Filter.Tendsto (fun s₀ : ℝ ↦ rayPropagator A x ξ 0 s₀) Filter.atBot (nhds M) := Iff.rfl

/-- Incoming ray fundamental matrix
$\Sigma_A(x, \xi) := \lim_{s_0 \to -\infty} T_{A,x,\xi}(0, s_0)$. -/
noncomputable def rayFundamentalMatrix : Matrix (Fin n) (Fin n) ℝ :=
  limUnder Filter.atBot (fun s₀ : ℝ ↦ rayPropagator A x ξ 0 s₀)

lemma rayFundamentalMatrix_def : rayFundamentalMatrix A x ξ =
    limUnder Filter.atBot (fun s₀ : ℝ ↦ rayPropagator A x ξ 0 s₀) := rfl

/-- Convergence of $s_0 \mapsto T_{A,x,\xi}(0, s_0)$ to `rayFundamentalMatrix A x ξ`. -/
theorem tendsto_rayPropagator_atBot_of_hasRayFundamentalMatrix
    {A : E × E → Matrix (Fin n) (Fin n) ℝ} {x ξ : E} (h : HasRayFundamentalMatrix A x ξ) :
    Filter.Tendsto (fun s₀ : ℝ ↦ rayPropagator A x ξ 0 s₀) Filter.atBot
      (nhds (rayFundamentalMatrix A x ξ)) := tendsto_nhds_limUnder h

/-- Evaluation of `rayFundamentalMatrix` from a limit witness. -/
theorem rayFundamentalMatrix_eq_of_tendsto {A : E × E → Matrix (Fin n) (Fin n) ℝ} {x ξ : E}
    {M : Matrix (Fin n) (Fin n) ℝ} (h : Filter.Tendsto
      (fun s₀ : ℝ ↦ rayPropagator A x ξ 0 s₀) Filter.atBot (nhds M)) :
    rayFundamentalMatrix A x ξ = M := h.limUnder_eq

/-- Convergence predicate for eventual incoming fundamental matrices and
$\lim_{s \to +\infty} \Sigma_A(x + s\xi, \xi)$. -/
def HasNonAbelianRadonTransform : Prop :=
  (∀ᶠ s : ℝ in Filter.atTop, HasRayFundamentalMatrix A (x + s • ξ) ξ) ∧
    ∃ S : Matrix (Fin n) (Fin n) ℝ,
      Filter.Tendsto (fun s : ℝ ↦ rayFundamentalMatrix A (x + s • ξ) ξ) Filter.atTop (nhds S)

lemma hasNonAbelianRadonTransform_def : HasNonAbelianRadonTransform A x ξ =
    ((∀ᶠ s : ℝ in Filter.atTop, HasRayFundamentalMatrix A (x + s • ξ) ξ) ∧
      ∃ S : Matrix (Fin n) (Fin n) ℝ, Filter.Tendsto
        (fun s : ℝ ↦ rayFundamentalMatrix A (x + s • ξ) ξ) Filter.atTop (nhds S)) := rfl

@[simp, grind =]
theorem hasNonAbelianRadonTransform_iff {A : E × E → Matrix (Fin n) (Fin n) ℝ} {x ξ : E} :
    HasNonAbelianRadonTransform A x ξ ↔
      (∀ᶠ s : ℝ in Filter.atTop, HasRayFundamentalMatrix A (x + s • ξ) ξ) ∧
        ∃ S : Matrix (Fin n) (Fin n) ℝ, Filter.Tendsto
          (fun s : ℝ ↦ rayFundamentalMatrix A (x + s • ξ) ξ) Filter.atTop (nhds S) := Iff.rfl

/-- Non-Abelian Radon transform $S(A)(x, \xi) := \lim_{s \to +\infty} \Sigma_A(x + s\xi, \xi)$. -/
noncomputable def nonAbelianRadonTransform : Matrix (Fin n) (Fin n) ℝ :=
  limUnder Filter.atTop (fun s : ℝ ↦ rayFundamentalMatrix A (x + s • ξ) ξ)

lemma nonAbelianRadonTransform_def : nonAbelianRadonTransform A x ξ =
    limUnder Filter.atTop (fun s : ℝ ↦ rayFundamentalMatrix A (x + s • ξ) ξ) := rfl

/-- Convergence of $s \mapsto \Sigma_A(x + s\xi, \xi)$ to `nonAbelianRadonTransform A x ξ`. -/
theorem tendsto_rayFundamentalMatrix_atTop_of_hasNonAbelianRadonTransform
    {A : E × E → Matrix (Fin n) (Fin n) ℝ} {x ξ : E} (h : HasNonAbelianRadonTransform A x ξ) :
    Filter.Tendsto (fun s : ℝ ↦ rayFundamentalMatrix A (x + s • ξ) ξ) Filter.atTop
      (nhds (nonAbelianRadonTransform A x ξ)) := tendsto_nhds_limUnder h.2

/-- Evaluation of `nonAbelianRadonTransform` from a limit witness. -/
theorem nonAbelianRadonTransform_eq_of_tendsto {A : E × E → Matrix (Fin n) (Fin n) ℝ} {x ξ : E}
    {S : Matrix (Fin n) (Fin n) ℝ} (h : Filter.Tendsto
      (fun s : ℝ ↦ rayFundamentalMatrix A (x + s • ξ) ξ) Filter.atTop (nhds S)) :
    nonAbelianRadonTransform A x ξ = S := h.limUnder_eq
end Definitions

section PotentialConstructors
section GeneralDim
variable {d n : ℕ} (A_conn : Fin d → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
  (A₀ : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)

/-- Affine connection-plus-Higgs potential $\sum_{j=1}^d \xi_j A_j(x) + A_0(x)$ on
$\mathbb{R}^d$. -/
noncomputable def connectionHiggsPotential :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ :=
  fun p ↦ (∑ j : Fin d, p.2 j • A_conn j p.1) + A₀ p.1

lemma connectionHiggsPotential_def : connectionHiggsPotential A_conn A₀ =
    fun p ↦ (∑ j : Fin d, p.2 j • A_conn j p.1) + A₀ p.1 := rfl

@[simp, grind =] theorem connectionHiggsPotential_apply (p) :
    connectionHiggsPotential A_conn A₀ p = (∑ j : Fin d, p.2 j • A_conn j p.1) + A₀ p.1 := rfl
end GeneralDim

section Planar
variable {n : ℕ} (A₁ A₂ A₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ)

/-- Planar connection-plus-Higgs potential $\xi_1 A_1(x) + \xi_2 A_2(x) + A_0(x)$. -/
noncomputable def planarConnectionHiggsPotential :
    EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ :=
  fun p ↦ p.2 0 • A₁ p.1 + p.2 1 • A₂ p.1 + A₀ p.1

lemma planarConnectionHiggsPotential_def : planarConnectionHiggsPotential A₁ A₂ A₀ =
    fun p ↦ p.2 0 • A₁ p.1 + p.2 1 • A₂ p.1 + A₀ p.1 := rfl

@[simp, grind =] theorem planarConnectionHiggsPotential_apply (p) :
    planarConnectionHiggsPotential A₁ A₂ A₀ p = p.2 0 • A₁ p.1 + p.2 1 • A₂ p.1 + A₀ p.1 := rfl

/-- Incoming ray fundamental matrix $\Sigma_{(A_1, A_2, A_0)}(x, \xi)$ of a planar triple. -/
noncomputable def planarRayFundamentalMatrix (x ξ : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin n) (Fin n) ℝ :=
  rayFundamentalMatrix (planarConnectionHiggsPotential A₁ A₂ A₀) x ξ

lemma planarRayFundamentalMatrix_def : planarRayFundamentalMatrix A₁ A₂ A₀ =
    rayFundamentalMatrix (planarConnectionHiggsPotential A₁ A₂ A₀) := rfl

@[simp, grind =] theorem planarRayFundamentalMatrix_apply (x ξ : EuclideanSpace ℝ (Fin 2)) :
    planarRayFundamentalMatrix A₁ A₂ A₀ x ξ =
      rayFundamentalMatrix (planarConnectionHiggsPotential A₁ A₂ A₀) x ξ := rfl

/-- Planar non-Abelian Radon transform $S(A_1, A_2, A_0)(x, \xi)$. -/
noncomputable def planarNonAbelianRadonTransform (x ξ : EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin n) (Fin n) ℝ :=
  nonAbelianRadonTransform (planarConnectionHiggsPotential A₁ A₂ A₀) x ξ

lemma planarNonAbelianRadonTransform_def : planarNonAbelianRadonTransform A₁ A₂ A₀ =
    nonAbelianRadonTransform (planarConnectionHiggsPotential A₁ A₂ A₀) := rfl

@[simp, grind =] theorem planarNonAbelianRadonTransform_apply (x ξ : EuclideanSpace ℝ (Fin 2)) :
    planarNonAbelianRadonTransform A₁ A₂ A₀ x ξ =
      nonAbelianRadonTransform (planarConnectionHiggsPotential A₁ A₂ A₀) x ξ := rfl
end Planar

/-- Direction-independent (pure-Higgs) matrix potential $A(x, \xi) = A_0(x)$. -/
def pureHiggsPotential {E : Type*} {n : ℕ} (A₀ : E → Matrix (Fin n) (Fin n) ℝ) :
    E × E → Matrix (Fin n) (Fin n) ℝ := fun p ↦ A₀ p.1

lemma pureHiggsPotential_def {E : Type*} {n : ℕ} (A₀ : E → Matrix (Fin n) (Fin n) ℝ) :
    pureHiggsPotential A₀ = fun p ↦ A₀ p.1 := rfl

@[simp, grind =] theorem pureHiggsPotential_apply {E : Type*} {n : ℕ}
    (A₀ : E → Matrix (Fin n) (Fin n) ℝ) (p : E × E) : pureHiggsPotential A₀ p = A₀ p.1 := rfl

@[simp, grind =] theorem pureHiggsPotential_zero {E : Type*} {n : ℕ} :
    pureHiggsPotential (0 : E → Matrix (Fin n) (Fin n) ℝ) = 0 := rfl

@[simp] theorem connectionHiggsPotential_zero {d n : ℕ}
    (A₀ : EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ) :
    connectionHiggsPotential 0 A₀ = pureHiggsPotential A₀ := by ext p i j; simp

@[simp] theorem planarConnectionHiggsPotential_zero_zero {n : ℕ}
    (A₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ) :
    planarConnectionHiggsPotential 0 0 A₀ = pureHiggsPotential A₀ := by ext p i j; simp

/-- Compatibility of `planarConnectionHiggsPotential` with `connectionHiggsPotential` at $d = 2$. -/
theorem planarConnectionHiggsPotential_eq_connectionHiggsPotential {n : ℕ}
    (A₁ A₂ A₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ) :
    planarConnectionHiggsPotential A₁ A₂ A₀ = connectionHiggsPotential ![A₁, A₂] A₀ := by
  ext p i j; simp [Fin.sum_univ_two]
end PotentialConstructors

/-! ### 2. Ray Transport Calculus, Compact-Support Truncation, Shift Invariance, and Duhamel -/

section PrivateHelpers
private lemma matrix_inv_eq_of_mul_eq_one {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℝ}
    (hMN : M * N = 1) (hNM : N * M = 1) : M⁻¹ = N :=
  (Matrix.coe_units_inv ⟨M, N, hMN, hNM⟩).symm

private lemma matrix_opNorm_one_le (n : ℕ) : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
  cases n with
  | zero => rw [Subsingleton.elim (1 : Matrix (Fin 0) (Fin 0) ℝ) 0, norm_zero]; exact zero_le_one
  | succ m =>
    rw [show (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) = Matrix.diagonal (fun _ ↦ (1 : ℝ)) from
      (Matrix.diagonal_one).symm, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ by simp

private noncomputable def matrixMulVecCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ({ toFun := fun M ↦ (Matrix.mulVecLin M).toContinuousLinearMap
     map_add' := fun M N ↦ by ext v i; simp
     map_smul' := fun c M ↦ by ext v i; simp } :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).toContinuousLinearMap

private noncomputable def matrixTransposeCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toContinuousLinearMap

private lemma norm_dysonTerm_le_integral_pow {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    {q : ℝ → B} (hq : Continuous q) (h1 : ‖(1 : B)‖ ≤ 1) :
    ∀ (k : ℕ) (u : ℝ),
      ‖TauCeti.dysonTerm q k u‖ ≤ |∫ v in (0 : ℝ)..u, ‖q v‖| ^ k / (Nat.factorial k : ℝ) := by
  intro k; induction k with
  | zero => intro u; simpa using h1
  | succ k ih =>
    intro u; set Ψ : ℝ → ℝ := fun v ↦ ∫ w in (0 : ℝ)..v, ‖q w‖
    have hΨ_d : ∀ v, HasDerivAt Ψ ‖q v‖ v :=
      fun v ↦ (hq.norm.integral_hasStrictDerivAt 0 v).hasDerivAt
    have hΨc : Continuous Ψ := continuous_iff_continuousAt.2 fun v ↦ (hΨ_d v).continuousAt
    rcases le_total 0 u with hu | hu
    · have hnn : ∀ v, 0 ≤ v → 0 ≤ Ψ v := fun v hv ↦
        intervalIntegral.integral_nonneg hv fun _ _ ↦ norm_nonneg _
      have hprim : ∀ v, HasDerivAt (fun v ↦ Ψ v ^ (k + 1) / (Nat.factorial (k + 1) : ℝ))
          (Ψ v ^ k / (Nat.factorial k : ℝ) * ‖q v‖) v := fun v ↦ by
        refine (((hΨ_d v).pow (k + 1)).div_const (Nat.factorial (k + 1) : ℝ)).congr_deriv ?_
        rw [Nat.factorial_succ]; push_cast; have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk1]
      have hc : Continuous (fun v ↦ Ψ v ^ k / (Nat.factorial k : ℝ) * ‖q v‖) := by fun_prop
      rw [TauCeti.dysonTerm_succ, abs_of_nonneg (hnn u hu)]
      refine (intervalIntegral.norm_integral_le_of_norm_le hu (Filter.Eventually.of_forall
        fun v hv ↦ ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (ih v)
          (norm_nonneg _))).trans_eq (by rw [abs_of_nonneg (hnn v hv.1.le)]))
        (hc.intervalIntegrable _ _)).trans_eq ?_
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hprim v)
        (hc.intervalIntegrable _ _), show Ψ 0 = 0 from intervalIntegral.integral_same,
        zero_pow (Nat.succ_ne_zero k), zero_div, sub_zero]
    · set Ψn : ℝ → ℝ := -Ψ
      have hnn : ∀ v, v ≤ 0 → 0 ≤ Ψn v := fun v hv ↦ by
        have hsym : Ψn v = ∫ w in v..0, ‖q w‖ := by
          simpa [Ψn, Ψ] using (intervalIntegral.integral_symm 0 v (f := fun w ↦ ‖q w‖)).symm
        rw [hsym]; exact intervalIntegral.integral_nonneg hv fun _ _ ↦ norm_nonneg _
      have hnp : ∀ v, v ≤ 0 → Ψ v ≤ 0 := fun v hv ↦ neg_nonneg.mp (by simpa [Ψn] using hnn v hv)
      have hprim : ∀ v, HasDerivAt (fun v ↦ -(Ψn v ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)))
          (Ψn v ^ k / (Nat.factorial k : ℝ) * ‖q v‖) v := fun v ↦ by
        refine (((((hΨ_d v).neg).pow (k + 1)).div_const
          (Nat.factorial (k + 1) : ℝ)).neg).congr_deriv ?_
        rw [Nat.factorial_succ]; push_cast; have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk1]; ring
      have hc : Continuous (fun v ↦ Ψn v ^ k / (Nat.factorial k : ℝ) * ‖q v‖) := by fun_prop
      rw [TauCeti.dysonTerm_succ, intervalIntegral.integral_symm u 0, norm_neg,
        abs_of_nonpos (hnp u hu)]
      refine (intervalIntegral.norm_integral_le_of_norm_le hu (Filter.Eventually.of_forall
        fun v hv ↦ ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (ih v)
          (norm_nonneg _))).trans_eq (by rw [abs_of_nonpos (hnp v hv.2)]; rfl))
        (hc.intervalIntegrable _ _)).trans_eq ?_
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ hprim v)
        (hc.intervalIntegrable _ _)]; simp [Ψn, Ψ]

private lemma intervalIntegral_neg_to_pos_eq_integral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → F} {L : ℝ} (hL : 0 ≤ L) (hg : ∀ τ : ℝ, L ≤ |τ| → g τ = 0) :
    ∫ τ in (-L)..L, g τ = ∫ τ : ℝ, g τ := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun τ hτ ↦ hg τ ?_
  rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hτ; rcases hτ with h | h <;>
    [exact (by linarith : L ≤ -τ).trans (neg_le_abs τ); exact h.le.trans (le_abs_self τ)]

private lemma intervalIntegral_neg_eq_setIntegral_Iic {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → F} {L : ℝ} (hg : ∀ τ : ℝ, L ≤ |τ| → g τ = 0) (s : ℝ) :
    ∫ τ in (-L)..s, g τ = ∫ τ in Set.Iic s, g τ := by
  rcases lt_or_ge s (-L) with hs | hs
  · rw [intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun τ hτ ↦ hg τ (by
        rw [Set.uIoc_of_ge hs.le] at hτ; exact (by linarith [hτ.2] : L ≤ -τ).trans (neg_le_abs τ))),
      setIntegral_eq_zero_of_forall_eq_zero fun τ hτ ↦ hg τ
        ((by linarith [Set.mem_Iic.mp hτ] : L ≤ -τ).trans (neg_le_abs τ))]
  · rw [intervalIntegral.integral_of_le hs]; symm
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Iic.nullMeasurableSet
      Set.Ioc_subset_Iic_self (Filter.Eventually.of_forall fun τ hτ ↦ hg τ ?_)
    exact (by linarith [not_lt.mp fun hlt ↦ hτ.2 ⟨hlt, hτ.1⟩] : L ≤ -τ).trans (neg_le_abs τ)

private lemma hasCompactSupport_of_abs_ge_eq_zero {F : Type*} [Zero F] {g : ℝ → F} (L : ℝ)
    (hg : ∀ τ : ℝ, L ≤ |τ| → g τ = 0) : HasCompactSupport g := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -L) (b := L)) ?_
  intro τ hτ; rw [Function.mem_support] at hτ; by_contra hmem; apply hτ; apply hg
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem; rcases hmem with h | h <;>
    [exact (by linarith : L ≤ -τ).trans (neg_le_abs τ); exact h.le.trans (le_abs_self τ)]

private lemma abs_intervalIntegral_le_integral {f : ℝ → ℝ} (hf_nn : ∀ τ, 0 ≤ f τ)
    (hf_int : Integrable f) (s t : ℝ) : |∫ τ in s..t, f τ| ≤ ∫ τ : ℝ, f τ := by
  rcases le_total s t with hst | hts
  · rw [intervalIntegral.integral_of_le hst,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun τ _ ↦ hf_nn τ)]
    exact setIntegral_le_integral hf_int (Filter.Eventually.of_forall hf_nn)
  · rw [intervalIntegral.integral_symm t s, abs_neg, intervalIntegral.integral_of_le hts,
      abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc fun τ _ ↦ hf_nn τ)]
    exact setIntegral_le_integral hf_int (Filter.Eventually.of_forall hf_nn)
end PrivateHelpers

section PropagatorCalculus
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- Initial-value uniqueness for homogeneous linear matrix differential equations on
$\mathbb{R}$. -/
theorem eq_of_matrix_ode_ivp {M₀ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hM₀ : Continuous M₀)
    {W₁ W₂ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hW₁ : ∀ t, HasDerivAt W₁ (M₀ t * W₁ t) t)
    (hW₂ : ∀ t, HasDerivAt W₂ (M₀ t * W₂ t) t) {r : ℝ} (hr : W₁ r = W₂ r) : W₁ = W₂ :=
  ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).continuous.comp
    hM₀).eq_of_hasDerivAt_clm_apply (fun t ↦ by simpa using hW₁ t)
      (fun t ↦ by simpa using hW₂ t) hr

/-- Initial-value uniqueness for homogeneous linear vector differential equations on
$\mathbb{R}$. -/
theorem eq_of_matrix_mulVec_ode_ivp {M₀ : ℝ → Matrix (Fin n) (Fin n) ℝ} (hM₀ : Continuous M₀)
    {w₁ w₂ : ℝ → Fin n → ℝ} (hw₁ : ∀ t, HasDerivAt w₁ (M₀ t *ᵥ w₁ t) t)
    (hw₂ : ∀ t, HasDerivAt w₂ (M₀ t *ᵥ w₂ t) t) {r : ℝ} (hr : w₁ r = w₂ r) : w₁ = w₂ :=
  ((matrixMulVecCLM n).continuous.comp hM₀).eq_of_hasDerivAt_clm_apply
    (fun t ↦ by simpa [matrixMulVecCLM] using hw₁ t)
    (fun t ↦ by simpa [matrixMulVecCLM] using hw₂ t) hr

/-- Initial-value uniqueness for homogeneous linear matrix differential equations on $[a, b]$. -/
theorem eqOn_Icc_of_matrix_ode_ivp {a b : ℝ} {M₀ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM₀ : ContinuousOn M₀ (Set.Icc a b)) {W₁ W₂ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hW₁ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt W₁ (M₀ t * W₁ t) (Set.Icc a b) t)
    (hW₂ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt W₂ (M₀ t * W₂ t) (Set.Icc a b) t)
    {r : ℝ} (hr_mem : r ∈ Set.Icc a b) (hr : W₁ r = W₂ r) :
    Set.EqOn W₁ W₂ (Set.Icc a b) := by
  let L : ℝ → Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    fun t ↦ ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) (M₀ t)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).continuous.comp_continuousOn hM₀)
  have hLip : ∀ t ∈ Set.Icc a b, LipschitzOnWith (Real.toNNReal K) (L t) Set.univ := fun t ht ↦
    ((L t).lipschitzWith.weaken (NNReal.le_toNNReal_of_coe_le (hK t ht))).lipschitzOnWith
  have hC₁ : ContinuousOn W₁ (Set.Icc a b) := fun t ht ↦ (hW₁ t ht).continuousWithinAt
  have hC₂ : ContinuousOn W₂ (Set.Icc a b) := fun t ht ↦ (hW₂ t ht).continuousWithinAt
  have hmL : ∀ t ∈ Set.Ioc a r, Set.Icc a b ∈ nhdsWithin t (Set.Iic t) := fun t ht ↦
    mem_nhdsWithin.2 ⟨Set.Ioo a (b + 1), isOpen_Ioo, ⟨ht.1, by linarith [ht.2, hr_mem.2]⟩,
      fun u hu ↦ ⟨hu.1.1.le, hu.2.trans (ht.2.trans hr_mem.2)⟩⟩
  have hmR : ∀ t ∈ Set.Ico r b, Set.Icc a b ∈ nhdsWithin t (Set.Ici t) := fun t ht ↦
    mem_nhdsWithin.2 ⟨Set.Ioo (a - 1) b, isOpen_Ioo, ⟨by linarith [hr_mem.1, ht.1], ht.2⟩,
      fun u hu ↦ ⟨(hr_mem.1.trans ht.1).trans hu.2, hu.1.2.le⟩⟩
  rw [← Set.Icc_union_Icc_eq_Icc hr_mem.1 hr_mem.2]
  exact Set.EqOn.union
    (ODE_solution_unique_of_mem_Icc_left (fun t ht ↦ hLip t ⟨ht.1.le, ht.2.trans hr_mem.2⟩)
      (hC₁.mono (Set.Icc_subset_Icc_right hr_mem.2))
      (fun t ht ↦ (hW₁ t ⟨ht.1.le, ht.2.trans hr_mem.2⟩).mono_of_mem_nhdsWithin (hmL t ht))
      (fun _ _ ↦ Set.mem_univ _) (hC₂.mono (Set.Icc_subset_Icc_right hr_mem.2))
      (fun t ht ↦ (hW₂ t ⟨ht.1.le, ht.2.trans hr_mem.2⟩).mono_of_mem_nhdsWithin (hmL t ht))
      (fun _ _ ↦ Set.mem_univ _) hr)
    (ODE_solution_unique_of_mem_Icc_right (fun t ht ↦ hLip t ⟨hr_mem.1.trans ht.1, ht.2.le⟩)
      (hC₁.mono (Set.Icc_subset_Icc_left hr_mem.1))
      (fun t ht ↦ (hW₁ t ⟨hr_mem.1.trans ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (hmR t ht))
      (fun _ _ ↦ Set.mem_univ _) (hC₂.mono (Set.Icc_subset_Icc_left hr_mem.1))
      (fun t ht ↦ (hW₂ t ⟨hr_mem.1.trans ht.1, ht.2.le⟩).mono_of_mem_nhdsWithin (hmR t ht))
      (fun _ _ ↦ Set.mem_univ _) hr)

/-- Ray-shift covariance $T_{A, x + r\xi, \xi}(t, s) = T_{A, x, \xi}(t + r, s + r)$. -/
theorem rayPropagator_shift (A : E × E → Matrix (Fin n) (Fin n) ℝ) (x ξ : E) (r t s : ℝ) :
    rayPropagator A (x + r • ξ) ξ t s = rayPropagator A x ξ (t + r) (s + r) := by
  rw [rayPropagator_def, rayPropagator_def, add_sub_add_right_eq_sub]
  congr 1; ext u; rw [add_assoc, ← add_smul]; congr 2; ring_nf

section WithCont
variable {A : E × E → Matrix (Fin n) (Fin n) ℝ} {x ξ : E}
variable (hA : Continuous (fun τ : ℝ ↦ A (x + τ • ξ, ξ)))
include hA

/-- Time derivative $\frac{\partial}{\partial t} T_{A,x,\xi}(t, s) =
A(x + t\xi, \xi)\, T_{A,x,\xi}(t, s)$. -/
theorem hasDerivAt_rayPropagator (t s : ℝ) :
    HasDerivAt (fun t ↦ rayPropagator A x ξ t s)
      (A (x + t • ξ, ξ) * rayPropagator A x ξ t s) t := by
  have hp : Continuous (fun u : ℝ ↦ A (x + (s + u) • ξ, ξ)) :=
    hA.comp (continuous_const.add continuous_id)
  refine ((TauCeti.hasDerivAt_dysonSeriesLeft hp (t - s)).scomp t
    ((hasDerivAt_id' t).sub_const s)).congr_deriv ?_
  simp only [rayPropagator_def, add_sub_cancel, one_smul]

/-- Joint continuity of $(t, s) \mapsto T_{A,x,\xi}(t, s)$ on $\mathbb{R} \times \mathbb{R}$. -/
theorem continuous_rayPropagator :
    Continuous (fun q : ℝ × ℝ ↦ rayPropagator A x ξ q.1 q.2) :=
  (TauCeti.continuous_parametric_dysonSeriesLeft (p := fun s u : ℝ ↦ A (x + (s + u) • ξ, ξ))
    (hA.comp (continuous_fst.add continuous_snd))).comp
    (continuous_snd.prodMk (continuous_fst.sub continuous_snd))

/-- Continuity of $t \mapsto T_{A,x,\xi}(t, s)$ for fixed $s \in \mathbb{R}$. -/
theorem continuous_rayPropagator_left (s : ℝ) :
    Continuous (fun t ↦ rayPropagator A x ξ t s) :=
  (continuous_rayPropagator hA).comp (continuous_id.prodMk continuous_const)

/-- Continuity of $s \mapsto T_{A,x,\xi}(t, s)$ for fixed $t \in \mathbb{R}$. -/
theorem continuous_rayPropagator_right (t : ℝ) :
    Continuous (fun s ↦ rayPropagator A x ξ t s) :=
  (continuous_rayPropagator hA).comp (continuous_const.prodMk continuous_id)

/-- Volterra integral equation
$T_{A,x,\xi}(t, s) = I_n + \int_s^t A(x + \tau\xi, \xi)\, T_{A,x,\xi}(\tau, s)\, d\tau$. -/
theorem rayPropagator_eq_one_add_integral (t s : ℝ) : rayPropagator A x ξ t s =
    1 + ∫ τ in s..t, A (x + τ • ξ, ξ) * rayPropagator A x ξ τ s := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hasDerivAt_rayPropagator hA τ s)
      ((hA.mul (continuous_rayPropagator_left hA s)).intervalIntegrable s t),
    rayPropagator_same, add_sub_cancel]

/-- Sharp $L^1$ Grönwall exponential operator-norm bound across all ranks $n \in \mathbb{N}$. -/
theorem norm_rayPropagator_le_exp (t s : ℝ) :
    ‖rayPropagator A x ξ t s‖ ≤ Real.exp |∫ τ in s..t, ‖A (x + τ • ξ, ξ)‖| := by
  set q : ℝ → (Matrix (Fin n) (Fin n) ℝ)ᵐᵒᵖ :=
    fun u ↦ MulOpposite.op (A (x + (s + u) • ξ, ξ))
  have hq : Continuous q :=
    MulOpposite.continuous_op.comp (hA.comp (continuous_const.add continuous_id))
  have h1 : ‖(1 : (Matrix (Fin n) (Fin n) ℝ)ᵐᵒᵖ)‖ ≤ 1 := by
    rw [← MulOpposite.op_one, MulOpposite.norm_op]; exact matrix_opNorm_one_le n
  set I : ℝ := |∫ u in (0 : ℝ)..(t - s), ‖q u‖|
  have hterm : ∀ k : ℕ, ‖TauCeti.dysonTerm q k (t - s)‖ ≤ I ^ k / (Nat.factorial k : ℝ) :=
    fun k ↦ norm_dysonTerm_le_integral_pow hq h1 k (t - s)
  have hsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
    (Real.summable_pow_div_factorial I)
  have hshift : I = |∫ τ in s..t, ‖A (x + τ • ξ, ξ)‖| := by
    simp only [I, q, MulOpposite.norm_op]
    simpa [add_sub_cancel] using congrArg abs (intervalIntegral.integral_comp_add_left
      (fun τ ↦ ‖A (x + τ • ξ, ξ)‖) s (a := 0) (b := t - s))
  calc ‖rayPropagator A x ξ t s‖
      = ‖TauCeti.dysonSeries q (t - s)‖ := by
          rw [← MulOpposite.norm_op (rayPropagator A x ξ t s), rayPropagator_def,
            TauCeti.op_dysonSeriesLeft]
    _ = ‖∑' k : ℕ, TauCeti.dysonTerm q k (t - s)‖ := by
        rw [(TauCeti.hasSum_dysonSeries hq (t - s)).tsum_eq]
    _ ≤ ∑' k : ℕ, ‖TauCeti.dysonTerm q k (t - s)‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' k : ℕ, (I ^ k / (Nat.factorial k : ℝ)) :=
        hsum.tsum_le_tsum hterm (Real.summable_pow_div_factorial I)
    _ = Real.exp |∫ τ in s..t, ‖A (x + τ • ξ, ξ)‖| := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div, hshift]

/-- Multiplicative cocycle law $T_{A,x,\xi}(t, r)\, T_{A,x,\xi}(r, s) = T_{A,x,\xi}(t, s)$. -/
theorem rayPropagator_mul (t r s : ℝ) :
    rayPropagator A x ξ t r * rayPropagator A x ξ r s = rayPropagator A x ξ t s :=
  congrFun (eq_of_matrix_ode_ivp hA
    (fun u ↦ ((hasDerivAt_rayPropagator hA u r).mul_const (rayPropagator A x ξ r s)).congr_deriv
      (mul_assoc _ _ _))
    (fun u ↦ hasDerivAt_rayPropagator hA u s) (r := r) (by rw [rayPropagator_same, one_mul])) t

/-- Invertibility of $T_{A,x,\xi}(t, s)$ in $M_n(\mathbb{R})$. -/
theorem isUnit_rayPropagator (t s : ℝ) : IsUnit (rayPropagator A x ξ t s) :=
  ⟨⟨rayPropagator A x ξ t s, rayPropagator A x ξ s t,
    (rayPropagator_mul hA t s t).trans (rayPropagator_same A x ξ t),
    (rayPropagator_mul hA s t s).trans (rayPropagator_same A x ξ s)⟩, rfl⟩

/-- Nonsingular matrix inverse $T_{A,x,\xi}(t, s)^{-1} = T_{A,x,\xi}(s, t)$. -/
theorem rayPropagator_inv (t s : ℝ) : (rayPropagator A x ξ t s)⁻¹ = rayPropagator A x ξ s t :=
  matrix_inv_eq_of_mul_eq_one ((rayPropagator_mul hA t s t).trans (rayPropagator_same A x ξ t))
    ((rayPropagator_mul hA s t s).trans (rayPropagator_same A x ξ s))

/-- Right-inverse cancellation $T_{A,x,\xi}(t, s)\, T_{A,x,\xi}(t, s)^{-1} = I_n$. -/
theorem rayPropagator_mul_inv (t s : ℝ) :
    rayPropagator A x ξ t s * (rayPropagator A x ξ t s)⁻¹ = 1 := by
  rw [rayPropagator_inv hA, rayPropagator_mul hA, rayPropagator_same]

/-- Left-inverse cancellation $T_{A,x,\xi}(t, s)^{-1}\, T_{A,x,\xi}(t, s) = I_n$. -/
theorem inv_mul_rayPropagator (t s : ℝ) :
    (rayPropagator A x ξ t s)⁻¹ * rayPropagator A x ξ t s = 1 := by
  rw [rayPropagator_inv hA, rayPropagator_mul hA, rayPropagator_same]

/-- Time derivative of the inverse ray propagator. -/
theorem hasDerivAt_rayPropagator_inv (t s : ℝ) :
    HasDerivAt (fun t ↦ (rayPropagator A x ξ t s)⁻¹)
      (-(rayPropagator A x ξ t s)⁻¹ * A (x + t • ξ, ξ)) t := by
  set p : ℝ → Matrix (Fin n) (Fin n) ℝ := fun u ↦ A (x + (s + u) • ξ, ξ)
  have hp : Continuous p := hA.comp (continuous_const.add continuous_id)
  have hinv : ∀ u : ℝ, (rayPropagator A x ξ u s)⁻¹ = TauCeti.dysonSeries (-p) (u - s) := fun u ↦
    matrix_inv_eq_of_mul_eq_one (TauCeti.dysonSeriesLeft_mul_dysonSeries_neg hp (u - s))
      (TauCeti.dysonSeries_neg_mul_dysonSeriesLeft hp (u - s))
  rw [funext hinv]
  refine ((TauCeti.hasDerivAt_dysonSeries hp.neg (t - s)).scomp t
    ((hasDerivAt_id' t).sub_const s)).congr_deriv ?_
  simp only [← hinv t, p, Pi.neg_apply, add_sub_cancel, one_smul, mul_neg, neg_mul]

/-- Scalar-modulated exponential formula on $[\min(s, t), \max(s, t)]$. -/
theorem rayPropagator_eq_exp_of_smul_on_uIcc {φ : ℝ → ℝ} (hφ : Continuous φ)
    {M : Matrix (Fin n) (Fin n) ℝ} {t s : ℝ}
    (hmod : ∀ τ ∈ Set.uIcc s t, A (x + τ • ξ, ξ) = φ τ • M) :
    rayPropagator A x ξ t s = NormedSpace.exp ((∫ τ in s..t, φ τ) • M) := by
  set W₂ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun u ↦ NormedSpace.exp ((∫ τ in s..u, φ τ) • M)
  have hW₂ : ∀ u : ℝ, HasDerivAt W₂ ((φ u • M) * W₂ u) u := fun u ↦ by
    refine ((hasDerivAt_exp_smul_const' M (∫ τ in s..u, φ τ)).scomp u
      (hφ.integral_hasStrictDerivAt s u).hasDerivAt).congr_deriv ?_
    rw [smul_mul_assoc]
  exact (eqOn_Icc_of_matrix_ode_ivp (a := min s t) (b := max s t) hA.continuousOn
    (fun u _ ↦ (hasDerivAt_rayPropagator hA u s).hasDerivWithinAt)
    (fun u hu ↦ by rw [hmod u hu]; exact (hW₂ u).hasDerivWithinAt)
    Set.left_mem_uIcc (by simp [W₂])) Set.right_mem_uIcc

/-- Constant-potential exponential formula $T_{A,x,\xi}(t, s) = \exp((t - s) M)$. -/
theorem rayPropagator_eq_exp_of_const_on_uIcc {M : Matrix (Fin n) (Fin n) ℝ} {t s : ℝ}
    (hconst : ∀ τ ∈ Set.uIcc s t, A (x + τ • ξ, ξ) = M) :
    rayPropagator A x ξ t s = NormedSpace.exp ((t - s) • M) := by
  simpa using rayPropagator_eq_exp_of_smul_on_uIcc hA (φ := fun _ ↦ (1 : ℝ)) continuous_const
    (fun τ hτ ↦ by simp [hconst τ hτ])

/-- Vanishing-potential identity $T_{A,x,\xi}(t, s) = I_n$. -/
theorem rayPropagator_eq_one_of_eq_zero_on_uIcc {t s : ℝ}
    (hzero : ∀ τ ∈ Set.uIcc s t, A (x + τ • ξ, ξ) = 0) : rayPropagator A x ξ t s = 1 := by
  simpa using rayPropagator_eq_exp_of_const_on_uIcc hA (M := 0) hzero
end WithCont

@[simp, grind =]
theorem rayPropagator_zero (x ξ : E) (t s : ℝ) :
    rayPropagator (0 : E × E → Matrix (Fin n) (Fin n) ℝ) x ξ t s = 1 := by
  simpa using rayPropagator_eq_one_of_eq_zero_on_uIcc (A := 0) (x := x) (ξ := ξ)
    continuous_const (t := t) (s := s) (fun _ _ ↦ rfl)
end PropagatorCalculus

section RaySupportAndTruncation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- Spatial exterior vanishing $\forall y,\, R_0 \le \|y\| \implies A(y, \xi) = 0$ implies ray
vanishing for $|\tau| \ge (\|x\| + R_0)/\|\xi\|$ whenever $\xi \ne 0$. -/
theorem ray_potential_eq_zero_of_norm_ge {F : Type*} [Zero F] {A : E × E → F} {x ξ : E} {R₀ : ℝ}
    (hξ : ξ ≠ 0) (hsupp : ∀ y : E, R₀ ≤ ‖y‖ → A (y, ξ) = 0) :
    ∀ τ : ℝ, (‖x‖ + R₀) / ‖ξ‖ ≤ |τ| → A (x + τ • ξ, ξ) = 0 := by
  intro τ hτ; apply hsupp
  have hmul : ‖x‖ + R₀ ≤ |τ| * ‖ξ‖ := (div_le_iff₀ (norm_pos_iff.mpr hξ)).mp hτ
  have htri : ‖τ • ξ‖ ≤ ‖x + τ • ξ‖ + ‖x‖ := by
    calc ‖τ • ξ‖ = ‖(x + τ • ξ) + (-x)‖ := by simp
      _ ≤ ‖x + τ • ξ‖ + ‖x‖ := by simpa [norm_neg] using norm_add_le (x + τ • ξ) (-x)
  rw [norm_smul, Real.norm_eq_abs] at htri; linarith

/-- Unit-direction specialization of `ray_potential_eq_zero_of_norm_ge` for $\|\xi\| = 1$. -/
theorem ray_potential_eq_zero_of_norm_ge_of_norm_eq_one {F : Type*} [Zero F] {A : E × E → F}
    {x ξ : E} {R₀ : ℝ} (hξ : ‖ξ‖ = 1) (hsupp : ∀ y : E, R₀ ≤ ‖y‖ → A (y, ξ) = 0) :
    ∀ τ : ℝ, ‖x‖ + R₀ ≤ |τ| → A (x + τ • ξ, ξ) = 0 := by
  have hne : ξ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hξ; norm_num at hξ
  simpa [hξ] using ray_potential_eq_zero_of_norm_ge hne hsupp

omit [NormedSpace ℝ E] in
/-- A compactly supported map on $E$ vanishes outside some nonnegative ball radius $R_0 \ge 0$. -/
theorem exists_norm_ge_eq_zero_of_hasCompactSupport {F : Type*} [Zero F] {g : E → F}
    (hg : HasCompactSupport g) : ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ y : E, R₀ ≤ ‖y‖ → g y = 0 := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).mp hg.isCompact.isBounded
  refine ⟨max R 0 + 1, by positivity, fun y hy ↦ ?_⟩; by_contra hne
  have hle : ‖y‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      hR (subset_tsupport g (Function.mem_support.mpr hne))
  linarith [le_max_left R 0]

/-- Compact spatial support along $\xi \ne 0$ induces compact ray support on $[-L, L]$ and
`HasCompactSupport` of the ray profile $\tau \mapsto A(x + \tau\xi, \xi)$. -/
theorem exists_ray_support_of_hasCompactSupport {F : Type*} [Zero F] {A : E × E → F} {x ξ : E}
    (hξ : ξ ≠ 0) (hA : HasCompactSupport (fun y : E ↦ A (y, ξ))) :
    (∃ L : ℝ, 0 ≤ L ∧ ∀ τ : ℝ, L ≤ |τ| → A (x + τ • ξ, ξ) = 0) ∧
      HasCompactSupport (fun τ : ℝ ↦ A (x + τ • ξ, ξ)) := by
  obtain ⟨R₀, _, hsupp⟩ := exists_norm_ge_eq_zero_of_hasCompactSupport hA
  have hray := ray_potential_eq_zero_of_norm_ge (x := x) hξ hsupp
  exact ⟨⟨(‖x‖ + R₀) / ‖ξ‖, by positivity, hray⟩, hasCompactSupport_of_abs_ge_eq_zero _ hray⟩

section CompactRaySupport
variable {A : E × E → Matrix (Fin n) (Fin n) ℝ} {x ξ : E} {L : ℝ}

section WithRaySupport
variable (hA : Continuous (fun τ : ℝ ↦ A (x + τ • ξ, ξ)))
  (hsupp : ∀ τ : ℝ, L ≤ |τ| → A (x + τ • ξ, ξ) = 0)
include hA hsupp

/-- Under ray support on $[-L, L]$, the incoming propagator from $s_0 \le -L$ to $-L$ is $I_n$. -/
theorem rayPropagator_eq_one_of_le_neg {s₀ : ℝ} (hs₀ : s₀ ≤ -L) :
    rayPropagator A x ξ (-L) s₀ = 1 := by
  refine rayPropagator_eq_one_of_eq_zero_on_uIcc hA fun τ hτ ↦ hsupp τ ?_
  rw [Set.uIcc_of_le hs₀] at hτ; exact (by linarith [hτ.2] : L ≤ -τ).trans (neg_le_abs τ)

private lemma rayPropagator_eq_one_of_ge {s : ℝ} (hs : L ≤ s) :
    rayPropagator A x ξ s L = 1 := by
  refine rayPropagator_eq_one_of_eq_zero_on_uIcc hA fun τ hτ ↦ hsupp τ ?_
  rw [Set.uIcc_of_le hs] at hτ; exact hτ.1.trans (le_abs_self τ)

/-- Under ray support on $[-L, L]$, for $s_0 \le -L - |s|$ the shifted propagator stabilizes to
$T_{A,x,\xi}(s, -L)$. -/
theorem rayPropagator_shift_zero_eq_of_le (s : ℝ) {s₀ : ℝ} (hs₀ : s₀ ≤ -L - |s|) :
    rayPropagator A (x + s • ξ) ξ 0 s₀ = rayPropagator A x ξ s (-L) := by
  rw [rayPropagator_shift, zero_add, add_comm s₀ s, ← rayPropagator_mul hA s (-L) (s + s₀),
    rayPropagator_eq_one_of_le_neg hA hsupp (by linarith [le_abs_self s]), mul_one]

/-- Existence of $\Sigma_A(x + s\xi, \xi)$ under compact ray support on $[-L, L]$. -/
theorem hasRayFundamentalMatrix_shift_of_ray_support (s : ℝ) :
    HasRayFundamentalMatrix A (x + s • ξ) ξ := by
  refine ⟨rayPropagator A x ξ s (-L), tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Filter.eventually_le_atBot (-L - |s|)] with s₀ hs₀
  exact (rayPropagator_shift_zero_eq_of_le hA hsupp s hs₀).symm

/-- Exact evaluation $\Sigma_A(x + s\xi, \xi) = T_{A,x,\xi}(s, -L)$ under compact ray support. -/
theorem rayFundamentalMatrix_shift_eq_rayPropagator (s : ℝ) :
    rayFundamentalMatrix A (x + s • ξ) ξ = rayPropagator A x ξ s (-L) :=
  rayFundamentalMatrix_eq_of_tendsto (tendsto_const_nhds.congr' (by
    filter_upwards [Filter.eventually_le_atBot (-L - |s|)] with s₀ hs₀
    exact (rayPropagator_shift_zero_eq_of_le hA hsupp s hs₀).symm))

/-- Invertibility of $\Sigma_A(x + s\xi, \xi)$ in $M_n(\mathbb{R})$ under compact ray support. -/
theorem isUnit_rayFundamentalMatrix_shift_of_ray_support (s : ℝ) :
    IsUnit (rayFundamentalMatrix A (x + s • ξ) ξ) := by
  rw [rayFundamentalMatrix_shift_eq_rayPropagator hA hsupp s]; exact isUnit_rayPropagator hA s (-L)

/-- Incoming stabilization $\Sigma_A(x + s\xi, \xi) = I_n$ for all $s \le -L$. -/
theorem rayFundamentalMatrix_shift_eq_one_of_le_neg {s : ℝ} (hs : s ≤ -L) :
    rayFundamentalMatrix A (x + s • ξ) ξ = 1 := by
  rw [rayFundamentalMatrix_shift_eq_rayPropagator hA hsupp s]
  refine rayPropagator_eq_one_of_eq_zero_on_uIcc hA fun τ hτ ↦ hsupp τ ?_
  rw [Set.uIcc_of_ge hs] at hτ; exact (by linarith [hτ.2] : L ≤ -τ).trans (neg_le_abs τ)

/-- Incoming boundary limit $\lim_{s \to -\infty} \Sigma_A(x + s\xi, \xi) = I_n$. -/
theorem tendsto_rayFundamentalMatrix_atBot_of_ray_support :
    Filter.Tendsto (fun s : ℝ ↦ rayFundamentalMatrix A (x + s • ξ) ξ) Filter.atBot (nhds 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_le_atBot (-L)] with s hs
  exact (rayFundamentalMatrix_shift_eq_one_of_le_neg hA hsupp hs).symm

/-- Ray ODE $\frac{d}{ds}\Sigma_A(x + s\xi, \xi) = A(x + s\xi, \xi)\,\Sigma_A(x + s\xi, \xi)$. -/
theorem hasDerivAt_rayFundamentalMatrix_shift_of_ray_support (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ rayFundamentalMatrix A (x + s • ξ) ξ)
      (A (x + s • ξ, ξ) * rayFundamentalMatrix A (x + s • ξ) ξ) s := by
  rw [show (fun u : ℝ ↦ rayFundamentalMatrix A (x + u • ξ) ξ) = fun u ↦ rayPropagator A x ξ u (-L)
      from funext (rayFundamentalMatrix_shift_eq_rayPropagator hA hsupp),
    rayFundamentalMatrix_shift_eq_rayPropagator hA hsupp s]
  exact hasDerivAt_rayPropagator hA s (-L)

private lemma rayFundamentalMatrix_shift_eq_of_ge {s : ℝ} (hs : L ≤ s) :
    rayFundamentalMatrix A (x + s • ξ) ξ = rayPropagator A x ξ L (-L) := by
  rw [rayFundamentalMatrix_shift_eq_rayPropagator hA hsupp s,
    ← rayPropagator_mul hA s L (-L), rayPropagator_eq_one_of_ge hA hsupp hs, one_mul]

/-- Existence of $S(A)(x, \xi)$ under compact ray support on $[-L, L]$. -/
theorem hasNonAbelianRadonTransform_of_ray_support : HasNonAbelianRadonTransform A x ξ := by
  refine ⟨Filter.Eventually.of_forall (hasRayFundamentalMatrix_shift_of_ray_support hA hsupp),
    rayPropagator A x ξ L (-L), tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Filter.eventually_ge_atTop L] with s hs
  exact (rayFundamentalMatrix_shift_eq_of_ge hA hsupp hs).symm

/-- Exact evaluation $S(A)(x, \xi) = T_{A,x,\xi}(L, -L)$ under compact ray support on $[-L, L]$. -/
theorem nonAbelianRadonTransform_eq_rayPropagator :
    nonAbelianRadonTransform A x ξ = rayPropagator A x ξ L (-L) :=
  nonAbelianRadonTransform_eq_of_tendsto (tendsto_const_nhds.congr' (by
    filter_upwards [Filter.eventually_ge_atTop L] with s hs
    exact (rayFundamentalMatrix_shift_eq_of_ge hA hsupp hs).symm))

/-- Invertibility of $S(A)(x, \xi)$ in $M_n(\mathbb{R})$ under compact ray support. -/
theorem isUnit_nonAbelianRadonTransform_of_ray_support :
    IsUnit (nonAbelianRadonTransform A x ξ) := by
  rw [nonAbelianRadonTransform_eq_rayPropagator hA hsupp]; exact isUnit_rayPropagator hA L (-L)

/-- Outgoing stabilization $\Sigma_A(x + s\xi, \xi) = S(A)(x, \xi)$ for all $s \ge L$. -/
theorem rayFundamentalMatrix_shift_eq_nonAbelianRadonTransform_of_ge {s : ℝ} (hs : L ≤ s) :
    rayFundamentalMatrix A (x + s • ξ) ξ = nonAbelianRadonTransform A x ξ := by
  rw [nonAbelianRadonTransform_eq_rayPropagator hA hsupp]
  exact rayFundamentalMatrix_shift_eq_of_ge hA hsupp hs

/-- Asymptotic ODE uniqueness: under compact ray support, $s \mapsto \Sigma_A(x + s\xi, \xi)$
is the unique $C^1$ solution of $U'(s) = A(x + s\xi, \xi) U(s)$ with
$\lim_{s \to -\infty} U(s) = I_n$. -/
theorem eq_rayFundamentalMatrix_of_ode_tendsto_atBot {U : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hU : ∀ s : ℝ, HasDerivAt U (A (x + s • ξ, ξ) * U s) s)
    (hU_bot : Filter.Tendsto U Filter.atBot (nhds 1)) :
    ∀ s : ℝ, U s = rayFundamentalMatrix A (x + s • ξ) ξ := by
  have hU_const : ∀ s : ℝ, s ≤ -L → U s = U (-L) := fun s hs ↦ by
    have hc := hA.mul (continuous_iff_continuousAt.2 fun τ ↦ (hU τ).continuousAt)
    have h0 : ∫ τ in s..(-L), A (x + τ • ξ, ξ) * U τ = 0 := intervalIntegral.integral_zero_ae
      (Filter.Eventually.of_forall fun τ hτ ↦ by
        rw [Set.uIoc_of_le hs] at hτ
        rw [hsupp τ ((by linarith [hτ.2] : L ≤ -τ).trans (neg_le_abs τ)), zero_mul])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hU τ)
      (hc.intervalIntegrable s (-L))
    rw [h0] at hftc; exact (sub_eq_zero.1 hftc.symm).symm
  have hU_negL : U (-L) = 1 := tendsto_nhds_unique (tendsto_const_nhds.congr' (by
    filter_upwards [Filter.eventually_le_atBot (-L)] with s hs; exact (hU_const s hs).symm)) hU_bot
  exact congrFun (eq_of_matrix_ode_ivp hA hU
    (hasDerivAt_rayFundamentalMatrix_shift_of_ray_support hA hsupp) (r := -L)
    (by rw [hU_negL, rayFundamentalMatrix_shift_eq_one_of_le_neg hA hsupp le_rfl]))
end WithRaySupport

/-- Scalar-modulated exponential formula for $\Sigma_A(x + s\xi, \xi)$. -/
theorem rayFundamentalMatrix_shift_eq_exp_of_smul {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφ_supp : ∀ τ : ℝ, L ≤ |τ| → φ τ = 0) {M : Matrix (Fin n) (Fin n) ℝ}
    (hmod : ∀ τ : ℝ, A (x + τ • ξ, ξ) = φ τ • M) (s : ℝ) :
    rayFundamentalMatrix A (x + s • ξ) ξ =
      NormedSpace.exp ((∫ τ in Set.Iic s, φ τ) • M) := by
  have hA : Continuous (fun τ : ℝ ↦ A (x + τ • ξ, ξ)) := by simp_rw [hmod]; fun_prop
  have hsupp : ∀ τ : ℝ, L ≤ |τ| → A (x + τ • ξ, ξ) = 0 := fun τ hτ ↦ by
    rw [hmod τ, hφ_supp τ hτ, zero_smul]
  rw [rayFundamentalMatrix_shift_eq_rayPropagator hA hsupp s,
    rayPropagator_eq_exp_of_smul_on_uIcc hA hφ (fun τ _ ↦ hmod τ),
    intervalIntegral_neg_eq_setIntegral_Iic hφ_supp s]

/-- Scalar-modulated exponential formula for $S(A)(x, \xi)$. -/
theorem nonAbelianRadonTransform_eq_exp_of_smul {φ : ℝ → ℝ} (hφ : Continuous φ) (hL : 0 ≤ L)
    (hφ_supp : ∀ τ : ℝ, L ≤ |τ| → φ τ = 0) {M : Matrix (Fin n) (Fin n) ℝ}
    (hmod : ∀ τ : ℝ, A (x + τ • ξ, ξ) = φ τ • M) :
    nonAbelianRadonTransform A x ξ = NormedSpace.exp ((∫ s : ℝ, φ s) • M) := by
  have hA : Continuous (fun τ : ℝ ↦ A (x + τ • ξ, ξ)) := by simp_rw [hmod]; fun_prop
  have hsupp : ∀ τ : ℝ, L ≤ |τ| → A (x + τ • ξ, ξ) = 0 := fun τ hτ ↦ by
    rw [hmod τ, hφ_supp τ hτ, zero_smul]
  rw [nonAbelianRadonTransform_eq_rayPropagator hA hsupp,
    rayPropagator_eq_exp_of_smul_on_uIcc hA hφ (fun τ _ ↦ hmod τ),
    intervalIntegral_neg_to_pos_eq_integral hL hφ_supp]
end CompactRaySupport

section ShiftAndDuhamel

/-- Line-shift invariance of the non-Abelian Radon transform. -/
theorem hasNonAbelianRadonTransform_shift_and_eq {A : E × E → Matrix (Fin n) (Fin n) ℝ}
    {x ξ : E} (h : HasNonAbelianRadonTransform A x ξ) (t : ℝ) :
    HasNonAbelianRadonTransform A (x + t • ξ) ξ ∧
      nonAbelianRadonTransform A (x + t • ξ) ξ = nonAbelianRadonTransform A x ξ := by
  have hshift := Filter.tendsto_atTop_add_const_left Filter.atTop t tendsto_id
  have h1 : ∀ᶠ s : ℝ in Filter.atTop, HasRayFundamentalMatrix A ((x + t • ξ) + s • ξ) ξ :=
    (hshift.eventually h.1).mono fun s hs ↦ by simpa [add_assoc, add_smul] using hs
  have h2 : Filter.Tendsto (fun s : ℝ ↦ rayFundamentalMatrix A ((x + t • ξ) + s • ξ) ξ)
      Filter.atTop (nhds (nonAbelianRadonTransform A x ξ)) :=
    ((tendsto_rayFundamentalMatrix_atTop_of_hasNonAbelianRadonTransform h).comp
      hshift).congr fun s ↦ by simp [add_assoc, add_smul]
  exact ⟨⟨h1, _, h2⟩, nonAbelianRadonTransform_eq_of_tendsto h2⟩

/-- Line-shift invariance equality $S(A)(x + t\xi, \xi) = S(A)(x, \xi)$. -/
theorem nonAbelianRadonTransform_shift {A : E × E → Matrix (Fin n) (Fin n) ℝ} {x ξ : E}
    (h : HasNonAbelianRadonTransform A x ξ) (t : ℝ) :
    nonAbelianRadonTransform A (x + t • ξ) ξ = nonAbelianRadonTransform A x ξ :=
  (hasNonAbelianRadonTransform_shift_and_eq h t).2

variable {A B : E × E → Matrix (Fin n) (Fin n) ℝ} {x ξ : E} {L : ℝ}

/-- Derivative of $\Sigma_A(x + s\xi, \xi)^{-1}$ under compact ray support. -/
theorem hasDerivAt_inv_rayFundamentalMatrix_shift
    (hA : Continuous (fun τ : ℝ ↦ A (x + τ • ξ, ξ)))
    (hA_supp : ∀ τ : ℝ, L ≤ |τ| → A (x + τ • ξ, ξ) = 0) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (rayFundamentalMatrix A (x + s • ξ) ξ)⁻¹)
      (-(rayFundamentalMatrix A (x + s • ξ) ξ)⁻¹ * A (x + s • ξ, ξ)) s := by
  rw [show (fun u : ℝ ↦ (rayFundamentalMatrix A (x + u • ξ) ξ)⁻¹) =
      fun u ↦ (rayPropagator A x ξ u (-L))⁻¹ from funext fun u ↦ by
        rw [rayFundamentalMatrix_shift_eq_rayPropagator hA hA_supp u],
    rayFundamentalMatrix_shift_eq_rayPropagator hA hA_supp s]
  exact hasDerivAt_rayPropagator_inv hA s (-L)

section DuhamelPair
variable (hA : Continuous (fun τ : ℝ ↦ A (x + τ • ξ, ξ)))
  (hB : Continuous (fun τ : ℝ ↦ B (x + τ • ξ, ξ)))
include hA hB

/-- Derivative of $\Sigma_A(x + s\xi, \xi)^{-1}(\Sigma_B(x + s\xi, \xi) -
\Sigma_A(x + s\xi, \xi))$ along a ray. -/
theorem hasDerivAt_inv_rayFundamentalMatrix_mul_sub
    (hA_supp : ∀ τ : ℝ, L ≤ |τ| → A (x + τ • ξ, ξ) = 0)
    (hB_supp : ∀ τ : ℝ, L ≤ |τ| → B (x + τ • ξ, ξ) = 0) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (rayFundamentalMatrix A (x + s • ξ) ξ)⁻¹ *
        (rayFundamentalMatrix B (x + s • ξ) ξ - rayFundamentalMatrix A (x + s • ξ) ξ))
      ((rayFundamentalMatrix A (x + s • ξ) ξ)⁻¹ * (B (x + s • ξ, ξ) - A (x + s • ξ, ξ)) *
        rayFundamentalMatrix B (x + s • ξ) ξ) s := by
  have hinv : ∀ u : ℝ, (rayFundamentalMatrix A (x + u • ξ) ξ)⁻¹ *
      (rayFundamentalMatrix B (x + u • ξ) ξ - rayFundamentalMatrix A (x + u • ξ) ξ) =
      (rayFundamentalMatrix A (x + u • ξ) ξ)⁻¹ * rayFundamentalMatrix B (x + u • ξ) ξ - 1 := by
    intro u; rw [mul_sub]; congr 1
    rw [rayFundamentalMatrix_shift_eq_rayPropagator hA hA_supp u]
    exact inv_mul_rayPropagator hA u (-L)
  rw [funext hinv]
  refine (((hasDerivAt_inv_rayFundamentalMatrix_shift hA hA_supp s).mul
    (hasDerivAt_rayFundamentalMatrix_shift_of_ray_support hB hB_supp s)).sub_const 1).congr_deriv ?_
  noncomm_ring

section WithNonnegL
variable (hL : 0 ≤ L) (hA_supp : ∀ τ : ℝ, L ≤ |τ| → A (x + τ • ξ, ξ) = 0)
  (hB_supp : ∀ τ : ℝ, L ≤ |τ| → B (x + τ • ξ, ξ) = 0)
include hL hA_supp hB_supp

/-- Exact non-Abelian Duhamel variation identity. -/
theorem nonAbelianRadonTransform_duhamel :
    (nonAbelianRadonTransform A x ξ)⁻¹ *
        (nonAbelianRadonTransform B x ξ - nonAbelianRadonTransform A x ξ) =
      ∫ s : ℝ, (rayFundamentalMatrix A (x + s • ξ) ξ)⁻¹ *
        (B (x + s • ξ, ξ) - A (x + s • ξ, ξ)) * rayFundamentalMatrix B (x + s • ξ) ξ := by
  have hcont : Continuous (fun s : ℝ ↦ (rayFundamentalMatrix A (x + s • ξ) ξ)⁻¹ *
      (B (x + s • ξ, ξ) - A (x + s • ξ, ξ)) * rayFundamentalMatrix B (x + s • ξ) ξ) :=
    ((continuous_iff_continuousAt.2 fun s ↦
      (hasDerivAt_inv_rayFundamentalMatrix_shift hA hA_supp s).continuousAt).mul (hB.sub hA)).mul
      (continuous_iff_continuousAt.2 fun s ↦
        (hasDerivAt_rayFundamentalMatrix_shift_of_ray_support hB hB_supp s).continuousAt)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_inv_rayFundamentalMatrix_mul_sub hA hB hA_supp hB_supp s)
    (hcont.intervalIntegrable (-L) L)
  rw [rayFundamentalMatrix_shift_eq_one_of_le_neg hA hA_supp le_rfl,
    rayFundamentalMatrix_shift_eq_one_of_le_neg hB hB_supp le_rfl, sub_self, mul_zero, sub_zero,
    rayFundamentalMatrix_shift_eq_nonAbelianRadonTransform_of_ge hA hA_supp le_rfl,
    rayFundamentalMatrix_shift_eq_nonAbelianRadonTransform_of_ge hB hB_supp le_rfl] at hftc
  rw [← hftc]; refine intervalIntegral_neg_to_pos_eq_integral hL fun s hs ↦ ?_
  rw [hB_supp s hs, hA_supp s hs, sub_self, mul_zero, zero_mul]

private lemma norm_duhamel_remainder_le_of_bounds {C_A C_B : ℝ} (hCA_nn : 0 ≤ C_A)
    (hCA : ∀ t s : ℝ, ‖rayPropagator A x ξ t s‖ ≤ C_A)
    (hCB : ∀ t : ℝ, ‖rayPropagator B x ξ t (-L)‖ ≤ C_B) :
    ‖(nonAbelianRadonTransform A x ξ)⁻¹ *
        (nonAbelianRadonTransform B x ξ - nonAbelianRadonTransform A x ξ) -
      ∫ s : ℝ, (rayFundamentalMatrix A (x + s • ξ) ξ)⁻¹ *
        (B (x + s • ξ, ξ) - A (x + s • ξ, ξ)) * rayFundamentalMatrix A (x + s • ξ) ξ‖ ≤
      (1 / 2 : ℝ) * C_A ^ 2 * C_B *
        (∫ s : ℝ, ‖B (x + s • ξ, ξ) - A (x + s • ξ, ξ)‖) ^ 2 := by
  set U_A := fun s : ℝ ↦ rayFundamentalMatrix A (x + s • ξ) ξ
  set U_B := fun s : ℝ ↦ rayFundamentalMatrix B (x + s • ξ) ξ
  set D := fun s : ℝ ↦ B (x + s • ξ, ξ) - A (x + s • ξ, ξ)
  have hUA_c : Continuous U_A := continuous_iff_continuousAt.2 fun s ↦
    (hasDerivAt_rayFundamentalMatrix_shift_of_ray_support hA hA_supp s).continuousAt
  have hUAi_c : Continuous (fun s ↦ (U_A s)⁻¹) := continuous_iff_continuousAt.2 fun s ↦
    (hasDerivAt_inv_rayFundamentalMatrix_shift hA hA_supp s).continuousAt
  have hUB_c : Continuous U_B := continuous_iff_continuousAt.2 fun s ↦
    (hasDerivAt_rayFundamentalMatrix_shift_of_ray_support hB hB_supp s).continuousAt
  have hD_c : Continuous D := hB.sub hA
  have hD_supp : ∀ s : ℝ, L ≤ |s| → D s = 0 := fun s hs ↦ by simp [D, hB_supp s hs, hA_supp s hs]
  have hI1 : Integrable (fun s ↦ (U_A s)⁻¹ * D s * U_B s) :=
    ((hUAi_c.mul hD_c).mul hUB_c).integrable_of_hasCompactSupport
      (hasCompactSupport_of_abs_ge_eq_zero L fun s hs ↦ by simp [hD_supp s hs])
  have hI2 : Integrable (fun s ↦ (U_A s)⁻¹ * D s * U_A s) :=
    ((hUAi_c.mul hD_c).mul hUA_c).integrable_of_hasCompactSupport
      (hasCompactSupport_of_abs_ge_eq_zero L fun s hs ↦ by simp [hD_supp s hs])
  have hrem : (nonAbelianRadonTransform A x ξ)⁻¹ *
        (nonAbelianRadonTransform B x ξ - nonAbelianRadonTransform A x ξ) -
      ∫ s : ℝ, (U_A s)⁻¹ * D s * U_A s = ∫ s in (-L)..L, (U_A s)⁻¹ * D s * (U_B s - U_A s) := by
    rw [nonAbelianRadonTransform_duhamel hA hB hL hA_supp hB_supp, ← integral_sub hI1 hI2]; symm
    exact (intervalIntegral_neg_to_pos_eq_integral hL fun s hs ↦ by
      simp [hD_supp s hs]).trans (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      noncomm_ring))
  set Ψ : ℝ → ℝ := fun s ↦ ∫ τ in (-L)..s, ‖D τ‖
  have hΨ_d : ∀ s, HasDerivAt Ψ ‖D s‖ s :=
    fun s ↦ (hD_c.norm.integral_hasStrictDerivAt (-L) s).hasDerivAt
  have hΨ_c : Continuous Ψ := continuous_iff_continuousAt.2 fun s ↦ (hΨ_d s).continuousAt
  have hdiff : ∀ s : ℝ, -L ≤ s → ‖U_B s - U_A s‖ ≤ C_A * C_B * Ψ s := fun s hs ↦ by
    have hc : Continuous (fun τ ↦ (U_A τ)⁻¹ * D τ * U_B τ) := (hUAi_c.mul hD_c).mul hUB_c
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ ↦ hasDerivAt_inv_rayFundamentalMatrix_mul_sub hA hB hA_supp hB_supp τ)
      (hc.intervalIntegrable (-L) s)
    rw [rayFundamentalMatrix_shift_eq_one_of_le_neg hA hA_supp le_rfl,
      rayFundamentalMatrix_shift_eq_one_of_le_neg hB hB_supp le_rfl, sub_self, mul_zero,
      sub_zero] at hftc
    let Lmul := ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) (U_A s)
    have hL_eq : Lmul ((U_A s)⁻¹ * (U_B s - U_A s)) = U_B s - U_A s := by
      simp [Lmul, ← mul_assoc, show U_A s = rayPropagator A x ξ s (-L) from
        rayFundamentalMatrix_shift_eq_rayPropagator hA hA_supp s, rayPropagator_mul_inv hA s (-L)]
    have hmul_eq : U_B s - U_A s = ∫ τ in (-L)..s, rayPropagator A x ξ s τ * D τ * U_B τ := by
      rw [← hL_eq, ← congrArg Lmul hftc,
        ← Lmul.intervalIntegral_comp_comm (hc.intervalIntegrable (-L) s)]
      exact intervalIntegral.integral_congr fun τ _ ↦ by
        simp [Lmul, show U_A s = rayPropagator A x ξ s (-L) from
          rayFundamentalMatrix_shift_eq_rayPropagator hA hA_supp s,
          show U_A τ = rayPropagator A x ξ τ (-L) from
          rayFundamentalMatrix_shift_eq_rayPropagator hA hA_supp τ,
          rayPropagator_inv hA, ← mul_assoc, rayPropagator_mul hA s (-L) τ]
    rw [hmul_eq]
    refine (intervalIntegral.norm_integral_le_of_norm_le hs
      (Filter.Eventually.of_forall fun τ _ ↦ ?_)
      ((hD_c.norm.const_mul (C_A * C_B)).intervalIntegrable (-L) s)).trans_eq
      (intervalIntegral.integral_const_mul _ _)
    have hUτ : ‖U_B τ‖ ≤ C_B := by
      rw [show U_B τ = rayPropagator B x ξ τ (-L) from
        rayFundamentalMatrix_shift_eq_rayPropagator hB hB_supp τ]; exact hCB τ
    exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
      (norm_nonneg _))).trans ((mul_le_mul (mul_le_mul_of_nonneg_right (hCA s τ) (norm_nonneg _))
      hUτ (norm_nonneg _) (mul_nonneg hCA_nn (norm_nonneg _))).trans_eq (by ring))
  have hbc : Continuous (fun s ↦ C_A ^ 2 * C_B * (‖D s‖ * Ψ s)) := by fun_prop
  have hprim : ∀ s, HasDerivAt (fun s ↦ (1 / 2 : ℝ) * C_A ^ 2 * C_B * Ψ s ^ 2)
      (C_A ^ 2 * C_B * (‖D s‖ * Ψ s)) s := fun s ↦
    (((hΨ_d s).pow 2).const_mul ((1 / 2 : ℝ) * C_A ^ 2 * C_B)).congr_deriv (by ring)
  rw [hrem]
  refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith)
    (Filter.Eventually.of_forall fun s hs ↦ ?_) (hbc.intervalIntegrable (-L) L)).trans_eq ?_
  · have his : ‖(U_A s)⁻¹‖ ≤ C_A := by
      rw [show U_A s = rayPropagator A x ξ s (-L) from
        rayFundamentalMatrix_shift_eq_rayPropagator hA hA_supp s, rayPropagator_inv hA]
      exact hCA (-L) s
    exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
      (norm_nonneg _))).trans ((mul_le_mul (mul_le_mul_of_nonneg_right his (norm_nonneg _))
      (hdiff s hs.1.le) (norm_nonneg _) (mul_nonneg hCA_nn (norm_nonneg _))).trans_eq (by ring))
  · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hprim s)
      (hbc.intervalIntegrable (-L) L), show Ψ (-L) = 0 from intervalIntegral.integral_same,
      show Ψ L = ∫ s : ℝ, ‖D s‖ from
        intervalIntegral_neg_to_pos_eq_integral hL fun s hs ↦ by simp [hD_supp s hs]]
    ring

/-- Quadratic Grönwall remainder estimate for the first-order Duhamel linearization. -/
theorem norm_nonAbelianRadonTransform_duhamel_remainder_le :
    ‖(nonAbelianRadonTransform A x ξ)⁻¹ *
        (nonAbelianRadonTransform B x ξ - nonAbelianRadonTransform A x ξ) -
      ∫ s : ℝ, (rayFundamentalMatrix A (x + s • ξ) ξ)⁻¹ *
        (B (x + s • ξ, ξ) - A (x + s • ξ, ξ)) * rayFundamentalMatrix A (x + s • ξ) ξ‖ ≤
      (1 / 2 : ℝ) *
        Real.exp (2 * (∫ s : ℝ, ‖A (x + s • ξ, ξ)‖) + ∫ s : ℝ, ‖B (x + s • ξ, ξ)‖) *
        (∫ s : ℝ, ‖B (x + s • ξ, ξ) - A (x + s • ξ, ξ)‖) ^ 2 := by
  have hIA : Integrable (fun τ : ℝ ↦ ‖A (x + τ • ξ, ξ)‖) := hA.norm.integrable_of_hasCompactSupport
    (hasCompactSupport_of_abs_ge_eq_zero L fun τ hτ ↦ by simp [hA_supp τ hτ])
  have hIB : Integrable (fun τ : ℝ ↦ ‖B (x + τ • ξ, ξ)‖) := hB.norm.integrable_of_hasCompactSupport
    (hasCompactSupport_of_abs_ge_eq_zero L fun τ hτ ↦ by simp [hB_supp τ hτ])
  refine (norm_duhamel_remainder_le_of_bounds hA hB hL hA_supp hB_supp (Real.exp_pos _).le
    (fun t s ↦ (norm_rayPropagator_le_exp hA t s).trans
      (Real.exp_le_exp.mpr (abs_intervalIntegral_le_integral (fun _ ↦ norm_nonneg _) hIA s t)))
    (fun t ↦ (norm_rayPropagator_le_exp hB t (-L)).trans
      (Real.exp_le_exp.mpr
        (abs_intervalIntegral_le_integral (fun _ ↦ norm_nonneg _) hIB (-L) t)))).trans_eq ?_
  rw [← Real.exp_natCast_mul, mul_assoc (1 / 2 : ℝ), ← Real.exp_add]; norm_num

/-- Isometric/unit-norm quadratic Duhamel remainder bound. -/
theorem norm_nonAbelianRadonTransform_duhamel_remainder_le_of_norm_le_one
    (hNA : ∀ t s : ℝ, ‖rayPropagator A x ξ t s‖ ≤ 1)
    (hNB : ∀ t : ℝ, ‖rayPropagator B x ξ t (-L)‖ ≤ 1) :
    ‖(nonAbelianRadonTransform A x ξ)⁻¹ *
        (nonAbelianRadonTransform B x ξ - nonAbelianRadonTransform A x ξ) -
      ∫ s : ℝ, (rayFundamentalMatrix A (x + s • ξ) ξ)⁻¹ *
        (B (x + s • ξ, ξ) - A (x + s • ξ, ξ)) * rayFundamentalMatrix A (x + s • ξ) ξ‖ ≤
      (1 / 2 : ℝ) * (∫ s : ℝ, ‖B (x + s • ξ, ξ) - A (x + s • ξ, ξ)‖) ^ 2 := by
  simpa using norm_duhamel_remainder_le_of_bounds hA hB hL hA_supp hB_supp zero_le_one hNA hNB
end WithNonnegL
end DuhamelPair
end ShiftAndDuhamel
end RaySupportAndTruncation

/-! ### 3. Orthogonal and Special Orthogonal Transport (`SO(n)`) -/

section OrthogonalTransport
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

private lemma isClosed_specialOrthogonalGroup (n : ℕ) :
    IsClosed {Q : Matrix (Fin n) (Fin n) ℝ | Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ} := by
  have heq : {Q : Matrix (Fin n) (Fin n) ℝ | Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ} =
      {Q : Matrix (Fin n) (Fin n) ℝ | Qᵀ * Q = 1} ∩
        {Q : Matrix (Fin n) (Fin n) ℝ | Q.det = 1} := by
    ext Q; simp [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  rw [heq]
  exact (isClosed_eq (continuous_id.matrix_transpose.mul continuous_id) continuous_const).inter
    (isClosed_eq continuous_id.matrix_det continuous_const)

private lemma norm_le_one_of_mem_orthogonalGroup {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ) : ‖Q‖ ≤ 1 := by
  have hQ' : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ
  have hsq : ‖Q‖ * ‖Q‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self Q]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, hQ'] using matrix_opNorm_one_le n
  nlinarith [norm_nonneg Q]

variable {A : E × E → Matrix (Fin n) (Fin n) ℝ} {x ξ : E}
variable (hA : Continuous (fun τ : ℝ ↦ A (x + τ • ξ, ξ)))
  (hskew : ∀ τ : ℝ, (A (x + τ • ξ, ξ))ᵀ = -A (x + τ • ξ, ξ))
include hA hskew

/-- Derivative of $T_{A,x,\xi}(t, s)^T T_{A,x,\xi}(t, s)$ vanishes for skew-symmetric $A$. -/
theorem hasDerivAt_rayPropagator_transpose_mul_self (t s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (rayPropagator A x ξ t s)ᵀ * rayPropagator A x ξ t s) 0 t := by
  have hT := hasDerivAt_rayPropagator hA t s
  have hT_tr : HasDerivAt (fun t : ℝ ↦ (rayPropagator A x ξ t s)ᵀ)
      (-(rayPropagator A x ξ t s)ᵀ * A (x + t • ξ, ξ)) t := by
    refine ((matrixTransposeCLM n).hasFDerivAt.comp_hasDerivAt t hT).congr_deriv ?_
    simp [matrixTransposeCLM, Matrix.transpose_mul, hskew t]
  exact (hT_tr.mul hT).congr_deriv (by noncomm_ring)

/-- Special orthogonal transport: $T_{A,x,\xi}(t, s) \in \mathrm{SO}(n)$ for skew-symmetric
potentials. -/
theorem rayPropagator_mem_specialOrthogonalGroup (t s : ℝ) :
    rayPropagator A x ξ t s ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  have hd : ∀ u : ℝ, HasDerivAt
      (fun u : ℝ ↦ (rayPropagator A x ξ u s)ᵀ * rayPropagator A x ξ u s) 0 u :=
    fun u ↦ hasDerivAt_rayPropagator_transpose_mul_self hA hskew u s
  have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hd u).differentiableAt) fun u ↦ (hd u).deriv
  have horth : ∀ u : ℝ, (rayPropagator A x ξ u s)ᵀ * rayPropagator A x ξ u s = 1 :=
    fun u ↦ (hconst u s).trans (by simp)
  have hdet_sq : ∀ u : ℝ, (rayPropagator A x ξ u s).det ^ 2 = 1 := fun u ↦ by
    rw [sq]; nth_rw 1 [← Matrix.det_transpose]; rw [← Matrix.det_mul, horth u, Matrix.det_one]
  have hdet_one : (rayPropagator A x ξ t s).det = 1 := by
    by_contra hne; rcases sq_eq_one_iff.mp (hdet_sq t) with h1 | hm1
    · exact hne h1
    · have h0 : (0 : ℝ) ∈ Set.Icc (rayPropagator A x ξ t s).det (rayPropagator A x ξ s s).det :=
        ⟨by linarith, by rw [rayPropagator_same, Matrix.det_one]; exact zero_le_one⟩
      obtain ⟨u, _, hu⟩ := intermediate_value_uIcc
        ((continuous_rayPropagator_left hA s).matrix_det).continuousOn (Set.Icc_subset_uIcc h0)
      dsimp only at hu; have hsq := hdet_sq u; rw [hu] at hsq; norm_num at hsq
  exact Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mpr (horth t), hdet_one⟩

/-- Guarded $\mathrm{SO}(n)$ membership and $\Sigma_A^{-1} = \Sigma_A^T$ under skew-symmetry. -/
theorem rayFundamentalMatrix_mem_specialOrthogonalGroup (hhas : HasRayFundamentalMatrix A x ξ) :
    rayFundamentalMatrix A x ξ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
      (rayFundamentalMatrix A x ξ)⁻¹ = (rayFundamentalMatrix A x ξ)ᵀ := by
  have hmem := (isClosed_specialOrthogonalGroup n).mem_of_tendsto
    (tendsto_rayPropagator_atBot_of_hasRayFundamentalMatrix hhas)
    (Filter.Eventually.of_forall fun s₀ ↦ rayPropagator_mem_specialOrthogonalGroup hA hskew 0 s₀)
  have horth := (Matrix.mem_specialOrthogonalGroup_iff.mp hmem).1
  exact ⟨hmem, matrix_inv_eq_of_mul_eq_one ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp horth)
    ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp horth)⟩

/-- Guarded $\mathrm{SO}(n)$ membership and $S(A)^{-1} = S(A)^T$ under skew-symmetry. -/
theorem nonAbelianRadonTransform_mem_specialOrthogonalGroup
    (hhas : HasNonAbelianRadonTransform A x ξ) :
    nonAbelianRadonTransform A x ξ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
      (nonAbelianRadonTransform A x ξ)⁻¹ = (nonAbelianRadonTransform A x ξ)ᵀ := by
  have hev : ∀ᶠ s : ℝ in Filter.atTop,
      rayFundamentalMatrix A (x + s • ξ) ξ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
    refine hhas.1.mono fun s hs ↦ ?_
    have hAs : Continuous (fun τ : ℝ ↦ A ((x + s • ξ) + τ • ξ, ξ)) := by
      simp_rw [add_assoc, ← add_smul]; exact hA.comp (by fun_prop)
    have hsks : ∀ τ : ℝ, (A ((x + s • ξ) + τ • ξ, ξ))ᵀ = -A ((x + s • ξ) + τ • ξ, ξ) := fun τ ↦ by
      simpa only [add_assoc, ← add_smul] using hskew (s + τ)
    exact (rayFundamentalMatrix_mem_specialOrthogonalGroup hAs hsks hs).1
  have hmem := (isClosed_specialOrthogonalGroup n).mem_of_tendsto
    (tendsto_rayFundamentalMatrix_atTop_of_hasNonAbelianRadonTransform hhas) hev
  have horth := (Matrix.mem_specialOrthogonalGroup_iff.mp hmem).1
  exact ⟨hmem, matrix_inv_eq_of_mul_eq_one ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp horth)
    ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp horth)⟩

/-- Transpose transport ODE under skew-symmetry and compact ray support. -/
theorem hasDerivAt_rayFundamentalMatrix_transpose_of_ray_support {L : ℝ}
    (hsupp : ∀ τ : ℝ, L ≤ |τ| → A (x + τ • ξ, ξ) = 0) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (rayFundamentalMatrix A (x + s • ξ) ξ)ᵀ)
      (-(rayFundamentalMatrix A (x + s • ξ) ξ)ᵀ * A (x + s • ξ, ξ)) s := by
  refine ((matrixTransposeCLM n).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_rayFundamentalMatrix_shift_of_ray_support hA hsupp s)).congr_deriv ?_
  simp [matrixTransposeCLM, Matrix.transpose_mul, hskew s]

/-- Isometric quadratic Duhamel remainder bound when both $A$ and $B$ are skew-symmetric. -/
theorem norm_nonAbelianRadonTransform_duhamel_remainder_le_of_skew
    {B : E × E → Matrix (Fin n) (Fin n) ℝ} {L : ℝ}
    (hB : Continuous (fun τ : ℝ ↦ B (x + τ • ξ, ξ)))
    (hskewB : ∀ τ : ℝ, (B (x + τ • ξ, ξ))ᵀ = -B (x + τ • ξ, ξ)) (hL : 0 ≤ L)
    (hA_supp : ∀ τ : ℝ, L ≤ |τ| → A (x + τ • ξ, ξ) = 0)
    (hB_supp : ∀ τ : ℝ, L ≤ |τ| → B (x + τ • ξ, ξ) = 0) :
    ‖(nonAbelianRadonTransform A x ξ)⁻¹ *
        (nonAbelianRadonTransform B x ξ - nonAbelianRadonTransform A x ξ) -
      ∫ s : ℝ, (rayFundamentalMatrix A (x + s • ξ) ξ)⁻¹ *
        (B (x + s • ξ, ξ) - A (x + s • ξ, ξ)) * rayFundamentalMatrix A (x + s • ξ) ξ‖ ≤
      (1 / 2 : ℝ) * (∫ s : ℝ, ‖B (x + s • ξ, ξ) - A (x + s • ξ, ξ)‖) ^ 2 :=
  norm_nonAbelianRadonTransform_duhamel_remainder_le_of_norm_le_one hA hB hL hA_supp hB_supp
    (fun t s ↦ norm_le_one_of_mem_orthogonalGroup (Matrix.mem_specialOrthogonalGroup_iff.mp
      (rayPropagator_mem_specialOrthogonalGroup hA hskew t s)).1)
    (fun t ↦ norm_le_one_of_mem_orthogonalGroup (Matrix.mem_specialOrthogonalGroup_iff.mp
      (rayPropagator_mem_specialOrthogonalGroup hB hskewB t (-L))).1)
end OrthogonalTransport

/-! ### 4. Block Upper-Triangular Transport and Matrix-Attenuated Ray Integrals -/

section BlockUpperTriangular

section BlockMatrices
variable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) (c : ℝ)

/-- Block upper-triangular $(n + 1) \times (n + 1)$ matrix
$\begin{pmatrix} M & v \\ 0 & c \end{pmatrix}$. -/
def blockUpperTriangularMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases c (fun _ ↦ 0) j) (fun i' ↦ Fin.lastCases (v i') (M i') j) i

lemma blockUpperTriangularMatrix_def : blockUpperTriangularMatrix M v c = Matrix.of fun i j ↦
    Fin.lastCases (Fin.lastCases c (fun _ ↦ 0) j) (fun i' ↦ Fin.lastCases (v i') (M i') j) i :=
  rfl

@[simp, grind =] theorem blockUpperTriangularMatrix_castSucc_castSucc (i j : Fin n) :
    blockUpperTriangularMatrix M v c (Fin.castSucc i) (Fin.castSucc j) = M i j := by
  simp [blockUpperTriangularMatrix_def]

@[simp, grind =] theorem blockUpperTriangularMatrix_castSucc_last (i : Fin n) :
    blockUpperTriangularMatrix M v c (Fin.castSucc i) (Fin.last n) = v i := by
  simp [blockUpperTriangularMatrix_def]

@[simp, grind =] theorem blockUpperTriangularMatrix_last_castSucc (j : Fin n) :
    blockUpperTriangularMatrix M v c (Fin.last n) (Fin.castSucc j) = 0 := by
  simp [blockUpperTriangularMatrix_def]

@[simp, grind =] theorem blockUpperTriangularMatrix_last_last :
    blockUpperTriangularMatrix M v c (Fin.last n) (Fin.last n) = c := by
  simp [blockUpperTriangularMatrix_def]

@[simp, grind =] theorem blockUpperTriangularMatrix_zero_zero_zero :
    blockUpperTriangularMatrix (0 : Matrix (Fin n) (Fin n) ℝ) 0 0 = 0 := by
  ext i j; cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp

@[simp] theorem blockUpperTriangularMatrix_one_zero_one :
    blockUpperTriangularMatrix (1 : Matrix (Fin n) (Fin n) ℝ) 0 1 = 1 := by
  ext i j; cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [Matrix.one_apply, Fin.castSucc_inj, Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]

/-- Block upper-triangular multiplication law. -/
theorem blockUpperTriangularMatrix_mul (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ)
    (v₁ v₂ : Fin n → ℝ) (c₁ c₂ : ℝ) :
    blockUpperTriangularMatrix M₁ v₁ c₁ * blockUpperTriangularMatrix M₂ v₂ c₂ =
      blockUpperTriangularMatrix (M₁ * M₂) (M₁ *ᵥ v₂ + c₂ • v₁) (c₁ * c₂) := by
  ext i j; cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.mulVec, dotProduct, mul_comm]

private lemma blockUpperTriangularMatrix_mul_inv_eq {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M) (v : Fin n → ℝ) :
    blockUpperTriangularMatrix M v 1 * blockUpperTriangularMatrix M⁻¹ (-(M⁻¹ *ᵥ v)) 1 = 1 ∧
      blockUpperTriangularMatrix M⁻¹ (-(M⁻¹ *ᵥ v)) 1 * blockUpperTriangularMatrix M v 1 = 1 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det M).mp hM
  refine ⟨?_, ?_⟩
  · rw [blockUpperTriangularMatrix_mul, Matrix.mul_nonsing_inv M hdet, one_mul, one_smul,
      Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec,
      neg_add_cancel, blockUpperTriangularMatrix_one_zero_one]
  · rw [blockUpperTriangularMatrix_mul, Matrix.nonsing_inv_mul M hdet, one_mul, one_smul,
      add_neg_cancel, blockUpperTriangularMatrix_one_zero_one]

/-- Invertibility of `blockUpperTriangularMatrix M v 1` when `IsUnit M`. -/
theorem isUnit_blockUpperTriangularMatrix_one {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M) (v : Fin n → ℝ) : IsUnit (blockUpperTriangularMatrix M v 1) :=
  let h := blockUpperTriangularMatrix_mul_inv_eq hM v; ⟨⟨_, _, h.1, h.2⟩, rfl⟩

/-- Inverse of `blockUpperTriangularMatrix M v 1` when `IsUnit M`. -/
theorem blockUpperTriangularMatrix_inv_one {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsUnit M) (v : Fin n → ℝ) :
    (blockUpperTriangularMatrix M v 1)⁻¹ = blockUpperTriangularMatrix M⁻¹ (-(M⁻¹ *ᵥ v)) 1 :=
  let h := blockUpperTriangularMatrix_mul_inv_eq hM v; matrix_inv_eq_of_mul_eq_one h.1 h.2
end BlockMatrices

/-- Block upper-triangular potential
$\widetilde{A}^{(f)}(x, \xi) = \begin{pmatrix} A(x, \xi) & f(x) \\ 0 & 0 \end{pmatrix}$. -/
def blockUpperPotential {E : Type*} {n : ℕ} (A : E × E → Matrix (Fin n) (Fin n) ℝ)
    (f : E → Fin n → ℝ) : E × E → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun p ↦ blockUpperTriangularMatrix (A p) (f p.1) 0

lemma blockUpperPotential_def {E : Type*} {n : ℕ} (A : E × E → Matrix (Fin n) (Fin n) ℝ)
    (f : E → Fin n → ℝ) :
    blockUpperPotential A f = fun p ↦ blockUpperTriangularMatrix (A p) (f p.1) 0 := rfl

@[simp, grind =] theorem blockUpperPotential_apply {E : Type*} {n : ℕ}
    (A : E × E → Matrix (Fin n) (Fin n) ℝ) (f : E → Fin n → ℝ) (p : E × E) :
    blockUpperPotential A f p = blockUpperTriangularMatrix (A p) (f p.1) 0 := rfl

/-- Matrix-attenuated X-ray transform
$I_A(f)(x, \xi) := \int_{-\infty}^\infty \Sigma_A(x + \tau\xi, \xi)^{-1} f(x + \tau\xi)\,d\tau$. -/
noncomputable def matrixAttenuatedRayIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (A : E × E → Matrix (Fin n) (Fin n) ℝ) (f : E → Fin n → ℝ) (x ξ : E) :
    Fin n → ℝ :=
  ∫ τ : ℝ, (rayFundamentalMatrix A (x + τ • ξ) ξ)⁻¹ *ᵥ f (x + τ • ξ)

lemma matrixAttenuatedRayIntegral_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (A : E × E → Matrix (Fin n) (Fin n) ℝ) (f : E → Fin n → ℝ) :
    matrixAttenuatedRayIntegral A f = fun x ξ ↦
      ∫ τ : ℝ, (rayFundamentalMatrix A (x + τ • ξ) ξ)⁻¹ *ᵥ f (x + τ • ξ) := rfl

@[simp, grind =] theorem matrixAttenuatedRayIntegral_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} (A : E × E → Matrix (Fin n) (Fin n) ℝ)
    (f : E → Fin n → ℝ) (x ξ : E) : matrixAttenuatedRayIntegral A f x ξ =
      ∫ τ : ℝ, (rayFundamentalMatrix A (x + τ • ξ) ξ)⁻¹ *ᵥ f (x + τ • ξ) := rfl

/-- Planar matrix-attenuated X-ray transform $I_{(A_1, A_2, A_0)}(f)(x, \xi)$ on $\mathbb{R}^2$. -/
noncomputable def planarMatrixAttenuatedRayIntegral {n : ℕ}
    (A₁ A₂ A₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → Fin n → ℝ) (x ξ : EuclideanSpace ℝ (Fin 2)) : Fin n → ℝ :=
  matrixAttenuatedRayIntegral (planarConnectionHiggsPotential A₁ A₂ A₀) f x ξ

lemma planarMatrixAttenuatedRayIntegral_def {n : ℕ}
    (A₁ A₂ A₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → Fin n → ℝ) :
    planarMatrixAttenuatedRayIntegral A₁ A₂ A₀ f =
      matrixAttenuatedRayIntegral (planarConnectionHiggsPotential A₁ A₂ A₀) f := rfl

@[simp, grind =] theorem planarMatrixAttenuatedRayIntegral_apply {n : ℕ}
    (A₁ A₂ A₀ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin 2) → Fin n → ℝ) (x ξ : EuclideanSpace ℝ (Fin 2)) :
    planarMatrixAttenuatedRayIntegral A₁ A₂ A₀ f x ξ =
      matrixAttenuatedRayIntegral (planarConnectionHiggsPotential A₁ A₂ A₀) f x ξ := rfl

private lemma continuous_blockUpperTriangularMatrix {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {v : ℝ → Fin n → ℝ} {c : ℝ → ℝ} (hM : Continuous M) (hv : Continuous v)
    (hc : Continuous c) :
    Continuous (fun s : ℝ ↦ blockUpperTriangularMatrix (M s) (v s) (c s)) := by
  refine continuous_matrix fun i j ↦ ?_
  cases i using Fin.lastCases with
  | last => cases j using Fin.lastCases <;> [simpa using hc; simpa using continuous_const]
  | cast i' => cases j using Fin.lastCases with
    | last => simpa using continuous_pi_iff.mp hv i'
    | cast j' => simpa using hM.matrix_elem i' j'

private lemma hasDerivAt_blockUpperTriangularMatrix {n : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} {M' : Matrix (Fin n) (Fin n) ℝ}
    {v : ℝ → Fin n → ℝ} {v' : Fin n → ℝ} {c : ℝ → ℝ} {c' s : ℝ}
    (hM : HasDerivAt M M' s) (hv : HasDerivAt v v' s) (hc : HasDerivAt c c' s) :
    HasDerivAt (fun t : ℝ ↦ blockUpperTriangularMatrix (M t) (v t) (c t))
      (blockUpperTriangularMatrix M' v' c') s := by
  let blockLM : Matrix (Fin n) (Fin n) ℝ × (Fin n → ℝ) × ℝ →ₗ[ℝ]
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    { toFun := fun q ↦ blockUpperTriangularMatrix q.1 q.2.1 q.2.2
      map_add' := fun _ _ ↦ by ext i j; cases i using Fin.lastCases <;>
        cases j using Fin.lastCases <;> simp
      map_smul' := fun _ _ ↦ by ext i j; cases i using Fin.lastCases <;>
        cases j using Fin.lastCases <;> simp }
  have hd := (blockLM.toContinuousLinearMap.hasFDerivAt.comp s
    (hM.hasFDerivAt.prodMk (hv.hasFDerivAt.prodMk hc.hasFDerivAt))).hasDerivAt
  have hfun : (⇑blockLM.toContinuousLinearMap ∘ fun t : ℝ ↦ (M t, (v t, c t))) =
      fun t : ℝ ↦ blockUpperTriangularMatrix (M t) (v t) (c t) := by ext t i j; simp [blockLM]
  have hder : (blockLM.toContinuousLinearMap ∘SL
      ((ContinuousLinearMap.toSpanSingleton ℝ M').prod
        ((ContinuousLinearMap.toSpanSingleton ℝ v').prod
          (ContinuousLinearMap.toSpanSingleton ℝ c')))) (1 : ℝ) =
      blockUpperTriangularMatrix M' v' c' := by ext i j; simp [blockLM]
  rw [hfun, hder] at hd; exact hd

/-- Exact block upper-triangular formula for $\Sigma_{\widetilde{A}^{(f)}}(x + s\xi, \xi)$. -/
theorem rayFundamentalMatrix_blockUpperPotential_shift
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {A : E × E → Matrix (Fin n) (Fin n) ℝ} {f : E → Fin n → ℝ} {x ξ : E} {L : ℝ}
    (hA : Continuous (fun τ : ℝ ↦ A (x + τ • ξ, ξ)))
    (hf : Continuous (fun τ : ℝ ↦ f (x + τ • ξ)))
    (hA_supp : ∀ τ : ℝ, L ≤ |τ| → A (x + τ • ξ, ξ) = 0)
    (hf_supp : ∀ τ : ℝ, L ≤ |τ| → f (x + τ • ξ) = 0) (s : ℝ) :
    rayFundamentalMatrix (blockUpperPotential A f) (x + s • ξ) ξ =
      blockUpperTriangularMatrix (rayFundamentalMatrix A (x + s • ξ) ξ)
        (rayFundamentalMatrix A (x + s • ξ) ξ *ᵥ
          ∫ τ in Set.Iic s, (rayFundamentalMatrix A (x + τ • ξ) ξ)⁻¹ *ᵥ f (x + τ • ξ)) 1 := by
  set U_A := fun u : ℝ ↦ rayFundamentalMatrix A (x + u • ξ) ξ
  set g := fun τ : ℝ ↦ (U_A τ)⁻¹ *ᵥ f (x + τ • ξ)
  set I := fun u : ℝ ↦ ∫ τ in (-L)..u, g τ
  set w := fun u : ℝ ↦ U_A u *ᵥ I u
  set U_t := fun u : ℝ ↦ blockUpperTriangularMatrix (U_A u) (w u) 1
  have hUA_inv_c : Continuous (fun τ ↦ (U_A τ)⁻¹) := continuous_iff_continuousAt.2 fun τ ↦
    (hasDerivAt_inv_rayFundamentalMatrix_shift hA hA_supp τ).continuousAt
  have hg_c : Continuous g := (matrixMulVecCLM n).continuous₂.comp (hUA_inv_c.prodMk hf)
  have hg_supp : ∀ τ : ℝ, L ≤ |τ| → g τ = 0 := fun τ hτ ↦ by simp [g, hf_supp τ hτ]
  have hAt_c : Continuous (fun τ : ℝ ↦ blockUpperPotential A f (x + τ • ξ, ξ)) :=
    continuous_blockUpperTriangularMatrix hA hf continuous_const
  have hAt_supp : ∀ τ : ℝ, L ≤ |τ| → blockUpperPotential A f (x + τ • ξ, ξ) = 0 := fun τ hτ ↦ by
    simp [blockUpperPotential_apply, hA_supp τ hτ, hf_supp τ hτ]
  have hU_d : ∀ u : ℝ, HasDerivAt U_t (blockUpperPotential A f (x + u • ξ, ξ) * U_t u) u := by
    intro u; have hUA_d := hasDerivAt_rayFundamentalMatrix_shift_of_ray_support hA hA_supp u
    have hw_d : HasDerivAt w (A (x + u • ξ, ξ) *ᵥ w u + f (x + u • ξ)) u := by
      refine ((matrixMulVecCLM n).hasDerivAt_of_bilinear (fun _ ↦ hUA_d)
        (fun _ ↦ (hg_c.integral_hasStrictDerivAt (-L) u).hasDerivAt)).congr_deriv ?_
      have hU_eq : U_A u = rayPropagator A x ξ u (-L) :=
        rayFundamentalMatrix_shift_eq_rayPropagator hA hA_supp u
      change U_A u *ᵥ g u + (A (x + u • ξ, ξ) * U_A u) *ᵥ I u =
        A (x + u • ξ, ξ) *ᵥ w u + f (x + u • ξ)
      dsimp only [g, w]; rw [Matrix.mulVec_mulVec, hU_eq, rayPropagator_mul_inv hA u (-L),
        Matrix.one_mulVec, ← Matrix.mulVec_mulVec, add_comm]
    refine (hasDerivAt_blockUpperTriangularMatrix hUA_d hw_d
      (hasDerivAt_const u (1 : ℝ))).congr_deriv ?_
    change blockUpperTriangularMatrix (A (x + u • ξ, ξ) * U_A u)
        (A (x + u • ξ, ξ) *ᵥ w u + f (x + u • ξ)) 0 =
      blockUpperPotential A f (x + u • ξ, ξ) * U_t u
    simp [blockUpperPotential_apply, U_t, blockUpperTriangularMatrix_mul]
  have hU_bot : Filter.Tendsto U_t Filter.atBot (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_le_atBot (-L)] with u hu
    have hI0 : I u = 0 := intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun τ hτ ↦
      hg_supp τ (by
        rw [Set.uIoc_of_ge hu] at hτ
        exact (by linarith [hτ.2] : L ≤ -τ).trans (neg_le_abs τ)))
    have hUA1 : U_A u = 1 := rayFundamentalMatrix_shift_eq_one_of_le_neg hA hA_supp hu
    simp [U_t, w, hUA1, hI0]
  have heq := (eq_rayFundamentalMatrix_of_ode_tendsto_atBot hAt_c hAt_supp hU_d hU_bot s).symm
  dsimp only [U_t, w, I] at heq
  rw [intervalIntegral_neg_eq_setIntegral_Iic hg_supp s] at heq; exact heq

/-- Exact block upper-triangular formula for $S(\widetilde{A}^{(f)})(x, \xi)$ in terms of
$S(A)(x, \xi)$ and $I_A(f)(x, \xi)$. -/
theorem nonAbelianRadonTransform_blockUpperPotential
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {A : E × E → Matrix (Fin n) (Fin n) ℝ} {f : E → Fin n → ℝ} {x ξ : E} {L : ℝ}
    (hA : Continuous (fun τ : ℝ ↦ A (x + τ • ξ, ξ)))
    (hf : Continuous (fun τ : ℝ ↦ f (x + τ • ξ))) (hL : 0 ≤ L)
    (hA_supp : ∀ τ : ℝ, L ≤ |τ| → A (x + τ • ξ, ξ) = 0)
    (hf_supp : ∀ τ : ℝ, L ≤ |τ| → f (x + τ • ξ) = 0) :
    nonAbelianRadonTransform (blockUpperPotential A f) x ξ =
      blockUpperTriangularMatrix (nonAbelianRadonTransform A x ξ)
        (nonAbelianRadonTransform A x ξ *ᵥ matrixAttenuatedRayIntegral A f x ξ) 1 := by
  have hAt_c : Continuous (fun τ : ℝ ↦ blockUpperPotential A f (x + τ • ξ, ξ)) :=
    continuous_blockUpperTriangularMatrix hA hf continuous_const
  have hAt_supp : ∀ τ : ℝ, L ≤ |τ| → blockUpperPotential A f (x + τ • ξ, ξ) = 0 := fun τ hτ ↦ by
    simp [blockUpperPotential_apply, hA_supp τ hτ, hf_supp τ hτ]
  rw [← rayFundamentalMatrix_shift_eq_nonAbelianRadonTransform_of_ge hAt_c hAt_supp
      (le_rfl (a := L)),
    rayFundamentalMatrix_blockUpperPotential_shift hA hf hA_supp hf_supp L,
    rayFundamentalMatrix_shift_eq_nonAbelianRadonTransform_of_ge hA hA_supp le_rfl]
  congr 2
  have hg_supp : ∀ τ : ℝ, L ≤ |τ| →
      (rayFundamentalMatrix A (x + τ • ξ) ξ)⁻¹ *ᵥ f (x + τ • ξ) = 0 := fun τ hτ ↦ by
    simp [hf_supp τ hτ]
  rw [← intervalIntegral_neg_eq_setIntegral_Iic hg_supp L,
    intervalIntegral_neg_to_pos_eq_integral hL hg_supp, matrixAttenuatedRayIntegral_apply]

end BlockUpperTriangular

end MeasureTheory
