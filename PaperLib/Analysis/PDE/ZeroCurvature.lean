module

public import PaperLib.Analysis.ODE.LaxPair
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Matrix Zero-Curvature Equations, Schwarz Compatibility, Gauge Invariance, and AKNS Systems

Reusable infrastructure for the matrix zero-curvature (flat-connection) partial differential
equation `M_t + [M, N] = N_x` on `Matrix ι ι 𝕜'`: entrywise differentiation
`Matrix.entrywiseDeriv`, pointwise zero-curvature compatibility `Matrix.IsZeroCurvatureAt`,
mixed-partial Schwarz compatibility for wavefunctions and invertible fundamental matrices over `ℝ`,
scalar trace gauge invariance, explicit `2×2` Zakharov–Shabat / AKNS matrix calculus, the drifted
Sturm–Liouville / AKNS evolution equation (both with and without the trace-free ansatz), and
concrete positive and negative witnesses.

## Main declarations

- `Matrix.entrywiseDeriv`, `Matrix.entrywiseDeriv_def`, `Matrix.entrywiseDeriv_apply`,
  `Matrix.HasEntryDerivAt.entrywiseDeriv_eq`, `Matrix.hasEntryDerivAt_entrywiseDeriv`,
  `Matrix.entrywiseDeriv_const`, `Matrix.entrywiseDeriv_add`, `Matrix.entrywiseDeriv_sub`,
  `Matrix.entrywiseDeriv_neg`, `Matrix.entrywiseDeriv_smul`,
  `Matrix.entrywiseDeriv_const_smul`, `Matrix.entrywiseDeriv_smul_algebra`,
  `Matrix.entrywiseDeriv_transpose`, `Matrix.entrywiseDeriv_mul`
- `Matrix.IsZeroCurvatureAt`, `Matrix.isZeroCurvatureAt_def`, `Matrix.isZeroCurvatureAt_iff`,
  `Matrix.isZeroCurvatureAt_of_hasEntryDerivAt`, `Matrix.IsZeroCurvatureAt.hasEntryDerivAt_time`,
  `Matrix.IsZeroCurvatureAt.hasEntryDerivAt_space`, `Matrix.IsZeroCurvatureAt.eq`
- `Matrix.zeroCurvature_mulVec_eq_zero_of_commuting_mixed_derivs`,
  `Matrix.isZeroCurvatureAt_of_fundamentalMatrix_entrywise`,
  `Matrix.isZeroCurvatureAt_of_fundamentalMatrix`,
  `Matrix.isZeroCurvatureAt_of_fundamentalMatrix_det_ne_zero`
- `Matrix.adCommutator_one_right`, `Matrix.adCommutator_smul_one_right`,
  `Matrix.adCommutator_smul_one_left`, `Matrix.isZeroCurvatureAt_add_smul_one_right_iff`,
  `Matrix.isZeroCurvatureAt_add_smul_one_left_iff`
- `Matrix.matrixTwo`, `Matrix.matrixTwo_def`, `Matrix.matrixTwo_zero_zero`,
  `Matrix.matrixTwo_zero_one`, `Matrix.matrixTwo_one_zero`, `Matrix.matrixTwo_one_one`,
  `Matrix.matrixTwo_add`, `Matrix.matrixTwo_sub`, `Matrix.matrixTwo_neg`, `Matrix.matrixTwo_smul`,
  `Matrix.matrixTwo_mul`, `Matrix.adCommutator_matrixTwo`, `Matrix.det_matrixTwo`,
  `Matrix.trace_matrixTwo`, `Matrix.isZeroCurvatureAt_matrixTwo_iff`
- `Matrix.driftedSLMatrix`, `Matrix.driftedSLMatrix_def`, `Matrix.aknsTraceFree`,
  `Matrix.aknsTraceFree_def`, `Matrix.isZeroCurvatureAt_driftedSLMatrix_aknsTraceFree_iff`,
  `Matrix.hasDerivAt_add_diag_of_isZeroCurvatureAt`, `Matrix.akns_evolution_of_isZeroCurvatureAt`,
  `Matrix.akns_evolution_of_isZeroCurvatureAt_with_derivs`
- `Matrix.isZeroCurvatureAt_driftedSLMatrix_const`,
  `Matrix.isZeroCurvatureAt_driftedSLMatrix_exp_linear`,
  `Matrix.isZeroCurvatureAt_driftedSLMatrix_cos`,
  `Matrix.isZeroCurvatureAt_driftedSLMatrix_exp_linear_gauge`,
  `Matrix.not_isZeroCurvatureAt_driftedSLMatrix_linear_t`

## References

* Jorge P. Zubelli, Kuldeep Singh, Vinicius Albani, Ioannis Kourakis, *Travelling wave solutions
  of an equation of Harry Dym type arising in the Black-Scholes framework*, arXiv:2412.19020
  (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

open scoped Matrix Topology

/-! ### Entrywise Matrix Derivative Operator -/

section EntrywiseDeriv

variable {𝕜 𝕜' l m n : Type*} [NontriviallyNormedField 𝕜]

section NormedSpace

variable [NormedAddCommGroup 𝕜'] [NormedSpace 𝕜 𝕜']

/-- Entrywise derivative of a matrix-valued function `A : 𝕜 → Matrix m n 𝕜'` at `t : 𝕜`,
defined by taking `deriv` of each coordinate function `s ↦ A s i j`. -/
noncomputable def entrywiseDeriv (A : 𝕜 → Matrix m n 𝕜') (t : 𝕜) : Matrix m n 𝕜' :=
  Matrix.of fun i j ↦ deriv (fun s ↦ A s i j) t

/-- Definitional expansion of `Matrix.entrywiseDeriv`. -/
theorem entrywiseDeriv_def (A : 𝕜 → Matrix m n 𝕜') (t : 𝕜) :
    entrywiseDeriv A t = Matrix.of fun i j ↦ deriv (fun s ↦ A s i j) t := by
  rfl

/-- The `(i, j)` entry of `entrywiseDeriv A t` is `deriv (fun s ↦ A s i j) t`. -/
@[simp, grind =]
theorem entrywiseDeriv_apply (A : 𝕜 → Matrix m n 𝕜') (t : 𝕜) (i : m) (j : n) :
    entrywiseDeriv A t i j = deriv (fun s ↦ A s i j) t := by
  rfl

/-- If `A` has entrywise derivative `A'` at `t`, then `entrywiseDeriv A t = A'`. -/
theorem HasEntryDerivAt.entrywiseDeriv_eq {A : 𝕜 → Matrix m n 𝕜'} {A' : Matrix m n 𝕜'}
    {t : 𝕜} (hA : HasEntryDerivAt A A' t) : entrywiseDeriv A t = A' := by
  ext i j
  simp only [entrywiseDeriv_apply]
  exact (hA.apply i j).deriv

/-- If every entry of `A` is differentiable at `t`, then `A` has entrywise derivative
`entrywiseDeriv A t` at `t`. -/
theorem hasEntryDerivAt_entrywiseDeriv {A : 𝕜 → Matrix m n 𝕜'} {t : 𝕜}
    (hA : ∀ i j, DifferentiableAt 𝕜 (fun s ↦ A s i j) t) :
    HasEntryDerivAt A (entrywiseDeriv A t) t :=
  hasEntryDerivAt_iff.mpr fun i j ↦ (hA i j).hasDerivAt

/-- The entrywise derivative of a constant matrix-valued function is `0`. -/
@[simp]
theorem entrywiseDeriv_const (C : Matrix m n 𝕜') (t : 𝕜) :
    entrywiseDeriv (fun _ ↦ C) t = 0 :=
  (HasEntryDerivAt.const C t).entrywiseDeriv_eq

/-- Entrywise derivative of a sum of entrywise differentiable matrix-valued functions. -/
theorem entrywiseDeriv_add {A B : 𝕜 → Matrix m n 𝕜'} {t : 𝕜}
    (hA : ∀ i j, DifferentiableAt 𝕜 (fun s ↦ A s i j) t)
    (hB : ∀ i j, DifferentiableAt 𝕜 (fun s ↦ B s i j) t) :
    entrywiseDeriv (fun s ↦ A s + B s) t = entrywiseDeriv A t + entrywiseDeriv B t :=
  ((hasEntryDerivAt_entrywiseDeriv hA).add (hasEntryDerivAt_entrywiseDeriv hB)).entrywiseDeriv_eq

/-- Entrywise derivative of a difference of entrywise differentiable matrix-valued functions. -/
theorem entrywiseDeriv_sub {A B : 𝕜 → Matrix m n 𝕜'} {t : 𝕜}
    (hA : ∀ i j, DifferentiableAt 𝕜 (fun s ↦ A s i j) t)
    (hB : ∀ i j, DifferentiableAt 𝕜 (fun s ↦ B s i j) t) :
    entrywiseDeriv (fun s ↦ A s - B s) t = entrywiseDeriv A t - entrywiseDeriv B t :=
  ((hasEntryDerivAt_entrywiseDeriv hA).sub (hasEntryDerivAt_entrywiseDeriv hB)).entrywiseDeriv_eq

/-- Entrywise derivative commutes with negation unconditionally. -/
theorem entrywiseDeriv_neg (A : 𝕜 → Matrix m n 𝕜') (t : 𝕜) :
    entrywiseDeriv (fun s ↦ -A s) t = -entrywiseDeriv A t := by
  ext i j
  simp only [entrywiseDeriv_apply, Matrix.neg_apply, deriv.fun_neg]

/-- Product rule for the entrywise derivative of a base-field scalar multiple `c s • A s`. -/
theorem entrywiseDeriv_smul {c : 𝕜 → 𝕜} {A : 𝕜 → Matrix m n 𝕜'} {t : 𝕜}
    (hc : DifferentiableAt 𝕜 c t) (hA : ∀ i j, DifferentiableAt 𝕜 (fun s ↦ A s i j) t) :
    entrywiseDeriv (fun s ↦ c s • A s) t = deriv c t • A t + c t • entrywiseDeriv A t :=
  (HasEntryDerivAt.smul hc.hasDerivAt (hasEntryDerivAt_entrywiseDeriv hA)).entrywiseDeriv_eq

/-- Entrywise derivative commutes with constant base-field scalar multiplication. -/
theorem entrywiseDeriv_const_smul (c : 𝕜) {A : 𝕜 → Matrix m n 𝕜'} {t : 𝕜}
    (hA : ∀ i j, DifferentiableAt 𝕜 (fun s ↦ A s i j) t) :
    entrywiseDeriv (fun s ↦ c • A s) t = c • entrywiseDeriv A t :=
  ((hasEntryDerivAt_entrywiseDeriv hA).const_smul c).entrywiseDeriv_eq

/-- Entrywise derivative commutes with matrix transpose unconditionally. -/
theorem entrywiseDeriv_transpose (A : 𝕜 → Matrix m n 𝕜') (t : 𝕜) :
    entrywiseDeriv (fun s ↦ (A s)ᵀ) t = (entrywiseDeriv A t)ᵀ := by
  ext i j
  simp only [entrywiseDeriv_apply, Matrix.transpose_apply]

end NormedSpace

section NormedAlgebra

variable [NormedRing 𝕜'] [NormedAlgebra 𝕜 𝕜']

/-- Product rule for the entrywise derivative of an algebra-valued scalar multiple `c s • A s`. -/
theorem entrywiseDeriv_smul_algebra {c : 𝕜 → 𝕜'} {A : 𝕜 → Matrix m n 𝕜'} {t : 𝕜}
    (hc : DifferentiableAt 𝕜 c t) (hA : ∀ i j, DifferentiableAt 𝕜 (fun s ↦ A s i j) t) :
    entrywiseDeriv (fun s ↦ c s • A s) t = deriv c t • A t + c t • entrywiseDeriv A t := by
  have h : HasEntryDerivAt (fun s ↦ c s • A s) (deriv c t • A t + c t • entrywiseDeriv A t) t := by
    rw [hasEntryDerivAt_iff]
    intro i j
    have hmul := hc.hasDerivAt.fun_mul (hA i j).hasDerivAt
    convert hmul using 1
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, entrywiseDeriv_apply]
  exact h.entrywiseDeriv_eq

/-- Product rule for the entrywise derivative of a matrix product `s ↦ A s * B s`. -/
theorem entrywiseDeriv_mul [Fintype m] {A : 𝕜 → Matrix l m 𝕜'} {B : 𝕜 → Matrix m n 𝕜'} {t : 𝕜}
    (hA : ∀ i k, DifferentiableAt 𝕜 (fun s ↦ A s i k) t)
    (hB : ∀ k j, DifferentiableAt 𝕜 (fun s ↦ B s k j) t) :
    entrywiseDeriv (fun s ↦ A s * B s) t =
      entrywiseDeriv A t * B t + A t * entrywiseDeriv B t :=
  ((hasEntryDerivAt_entrywiseDeriv hA).mul (hasEntryDerivAt_entrywiseDeriv hB)).entrywiseDeriv_eq

end NormedAlgebra

end EntrywiseDeriv

/-! ### Pointwise Matrix Zero-Curvature Equation -/

section ZeroCurvature

variable {𝕜 𝕜' ι : Type*} [NontriviallyNormedField 𝕜] [NormedCommRing 𝕜']
  [NormedAlgebra 𝕜 𝕜'] [Fintype ι]

/-- A pair `(M, N)` of two-variable square matrix-valued functions satisfies the zero-curvature
equation at `(x, t)` if `s ↦ M x s` is entrywise differentiable at `t`, `y ↦ N y t` is entrywise
differentiable at `x`, and `∂_t M(x, t) + [M(x, t), N(x, t)] = ∂_x N(x, t)`. -/
def IsZeroCurvatureAt (M N : 𝕜 → 𝕜 → Matrix ι ι 𝕜') (x t : 𝕜) : Prop :=
  (∀ i j, DifferentiableAt 𝕜 (fun s ↦ M x s i j) t) ∧
    (∀ i j, DifferentiableAt 𝕜 (fun s ↦ N s t i j) x) ∧
    entrywiseDeriv (fun s ↦ M x s) t + adCommutator (M x t) (N x t) =
      entrywiseDeriv (fun s ↦ N s t) x

/-- Definitional expansion of `Matrix.IsZeroCurvatureAt`. -/
theorem isZeroCurvatureAt_def (M N : 𝕜 → 𝕜 → Matrix ι ι 𝕜') (x t : 𝕜) :
    IsZeroCurvatureAt M N x t =
      ((∀ i j, DifferentiableAt 𝕜 (fun s ↦ M x s i j) t) ∧
        (∀ i j, DifferentiableAt 𝕜 (fun s ↦ N s t i j) x) ∧
        entrywiseDeriv (fun s ↦ M x s) t + adCommutator (M x t) (N x t) =
          entrywiseDeriv (fun s ↦ N s t) x) := by
  rfl

/-- Characterization of `Matrix.IsZeroCurvatureAt` in terms of entrywise differentiability and the
zero-curvature commutator identity. -/
@[simp, grind =]
theorem isZeroCurvatureAt_iff {M N : 𝕜 → 𝕜 → Matrix ι ι 𝕜'} {x t : 𝕜} :
    IsZeroCurvatureAt M N x t ↔
      (∀ i j, DifferentiableAt 𝕜 (fun s ↦ M x s i j) t) ∧
        (∀ i j, DifferentiableAt 𝕜 (fun s ↦ N s t i j) x) ∧
        entrywiseDeriv (fun s ↦ M x s) t + adCommutator (M x t) (N x t) =
          entrywiseDeriv (fun s ↦ N s t) x :=
  Iff.rfl

/-- Construct `IsZeroCurvatureAt M N x t` from explicit entrywise derivative matrices `Mt` and `Nx`
satisfying `Mt + [M x t, N x t] = Nx`. -/
theorem isZeroCurvatureAt_of_hasEntryDerivAt {M N : 𝕜 → 𝕜 → Matrix ι ι 𝕜'}
    {Mt Nx : Matrix ι ι 𝕜'} {x t : 𝕜}
    (hM : HasEntryDerivAt (fun s ↦ M x s) Mt t)
    (hN : HasEntryDerivAt (fun s ↦ N s t) Nx x)
    (hzc : Mt + adCommutator (M x t) (N x t) = Nx) :
    IsZeroCurvatureAt M N x t := by
  refine ⟨fun i j ↦ (hM.apply i j).differentiableAt, fun i j ↦ (hN.apply i j).differentiableAt,
    ?_⟩
  rw [hM.entrywiseDeriv_eq, hN.entrywiseDeriv_eq]
  exact hzc

/-- Extract entrywise differentiability in time of `M x ·` from `IsZeroCurvatureAt M N x t`. -/
theorem IsZeroCurvatureAt.differentiableAt_time {M N : 𝕜 → 𝕜 → Matrix ι ι 𝕜'} {x t : 𝕜}
    (h : IsZeroCurvatureAt M N x t) (i j : ι) :
    DifferentiableAt 𝕜 (fun s ↦ M x s i j) t :=
  h.1 i j

/-- Extract entrywise differentiability in space of `N · t` from `IsZeroCurvatureAt M N x t`. -/
theorem IsZeroCurvatureAt.differentiableAt_space {M N : 𝕜 → 𝕜 → Matrix ι ι 𝕜'} {x t : 𝕜}
    (h : IsZeroCurvatureAt M N x t) (i j : ι) :
    DifferentiableAt 𝕜 (fun s ↦ N s t i j) x :=
  h.2.1 i j

/-- Extract `HasEntryDerivAt` in time for `M x ·` from `IsZeroCurvatureAt M N x t`. -/
theorem IsZeroCurvatureAt.hasEntryDerivAt_time {M N : 𝕜 → 𝕜 → Matrix ι ι 𝕜'} {x t : 𝕜}
    (h : IsZeroCurvatureAt M N x t) :
    HasEntryDerivAt (fun s ↦ M x s) (entrywiseDeriv (fun s ↦ M x s) t) t :=
  hasEntryDerivAt_entrywiseDeriv h.1

/-- Extract `HasEntryDerivAt` in space for `N · t` from `IsZeroCurvatureAt M N x t`. -/
theorem IsZeroCurvatureAt.hasEntryDerivAt_space {M N : 𝕜 → 𝕜 → Matrix ι ι 𝕜'} {x t : 𝕜}
    (h : IsZeroCurvatureAt M N x t) :
    HasEntryDerivAt (fun s ↦ N s t) (entrywiseDeriv (fun s ↦ N s t) x) x :=
  hasEntryDerivAt_entrywiseDeriv h.2.1

/-- Extract the pointwise zero-curvature matrix identity from `IsZeroCurvatureAt M N x t`. -/
theorem IsZeroCurvatureAt.eq {M N : 𝕜 → 𝕜 → Matrix ι ι 𝕜'} {x t : 𝕜}
    (h : IsZeroCurvatureAt M N x t) :
    entrywiseDeriv (fun s ↦ M x s) t + adCommutator (M x t) (N x t) =
      entrywiseDeriv (fun s ↦ N s t) x :=
  h.2.2

end ZeroCurvature

/-! ### Mixed-Partial Schwarz Compatibility over `ℝ` -/

section SchwarzCompatibility

private lemma mixed_deriv_comm_of_contDiffAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (f fx ft : ℝ → ℝ → F) {x t : ℝ} {fxt ftx : F}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (x, t))
    (hfx : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t), HasDerivAt (fun y ↦ f y p.2) (fx p.1 p.2) p.1)
    (hft : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t), HasDerivAt (fun s ↦ f p.1 s) (ft p.1 p.2) p.2)
    (hfxt : HasDerivAt (fun s ↦ fx x s) fxt t)
    (hftx : HasDerivAt (fun y ↦ ft y t) ftx x) : fxt = ftx := by
  let u : ℝ × ℝ → F := Function.uncurry f
  have hsymm : fderiv ℝ (fderiv ℝ u) (x, t) (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ u) (x, t) (1, 0) (0, 1) :=
    (hf.isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0)
  have hu_diff : ∀ᶠ p in 𝓝 (x, t), DifferentiableAt ℝ u p := by
    have hev : ∀ᶠ p in 𝓝 (x, t), ContDiffAt ℝ 2 u p := hf.eventually (by simp)
    exact hev.mono fun p hp ↦ hp.differentiableAt (by simp)
  have hdfx : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t), fderiv ℝ u p (1, 0) = fx p.1 p.2 := by
    filter_upwards [hu_diff, hfx] with p hp hpx
    have hcurve : HasDerivAt (fun y ↦ (y, p.2)) (1, 0) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hcomp := hp.hasFDerivAt.comp_hasDerivAt p.1 hcurve
    exact hcomp.unique hpx
  have hdft : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t), fderiv ℝ u p (0, 1) = ft p.1 p.2 := by
    filter_upwards [hu_diff, hft] with p hp hpt
    have hcurve : HasDerivAt (fun s ↦ (p.1, s)) (0, 1) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have hcomp := hp.hasFDerivAt.comp_hasDerivAt p.2 hcurve
    exact hcomp.unique hpt
  have hdf_diff : DifferentiableAt ℝ (fderiv ℝ u) (x, t) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have ht_tend : Filter.Tendsto (fun s : ℝ ↦ (x, s)) (𝓝 t) (𝓝 (x, t)) :=
    (continuousAt_const.prodMk continuousAt_id).tendsto
  have hx_tend : Filter.Tendsto (fun y : ℝ ↦ (y, t)) (𝓝 x) (𝓝 (x, t)) :=
    (continuousAt_id.prodMk continuousAt_const).tendsto
  have hd_xt : HasDerivAt (fun s ↦ fderiv ℝ u (x, s) (1, 0))
      (fderiv ℝ (fderiv ℝ u) (x, t) (0, 1) (1, 0)) t := by
    have hclm := (ContinuousLinearMap.apply ℝ F ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp (x, t)
      hdf_diff.hasFDerivAt
    have hcurve : HasDerivAt (fun s ↦ (x, s)) (0, 1) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    exact hclm.comp_hasDerivAt t hcurve
  have hd_tx : HasDerivAt (fun y ↦ fderiv ℝ u (y, t) (0, 1))
      (fderiv ℝ (fderiv ℝ u) (x, t) (1, 0) (0, 1)) x := by
    have hclm := (ContinuousLinearMap.apply ℝ F ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp (x, t)
      hdf_diff.hasFDerivAt
    have hcurve : HasDerivAt (fun y ↦ (y, t)) (1, 0) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x t)
    exact hclm.comp_hasDerivAt x hcurve
  have hev_xt : (fun s ↦ fx x s) =ᶠ[𝓝 t] fun s ↦ fderiv ℝ u (x, s) (1, 0) :=
    (ht_tend.eventually hdfx).mono fun _ h ↦ h.symm
  have hev_tx : (fun y ↦ ft y t) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ u (y, t) (0, 1) :=
    (hx_tend.eventually hdft).mono fun _ h ↦ h.symm
  have hfxt_eq : fderiv ℝ (fderiv ℝ u) (x, t) (0, 1) (1, 0) = fxt :=
    (hd_xt.congr_of_eventuallyEq hev_xt).unique hfxt
  have hftx_eq : fderiv ℝ (fderiv ℝ u) (x, t) (1, 0) (0, 1) = ftx :=
    (hd_tx.congr_of_eventuallyEq hev_tx).unique hftx
  calc
    fxt = fderiv ℝ (fderiv ℝ u) (x, t) (0, 1) (1, 0) := hfxt_eq.symm
    _ = fderiv ℝ (fderiv ℝ u) (x, t) (1, 0) (0, 1) := hsymm
    _ = ftx := hftx_eq

/-- Compatibility of mixed partial derivatives for a `C^2` solution `Ψ` of the linear auxiliary
system `Ψ_x = M Ψ`, `Ψ_t = N Ψ`: `(M_t - N_x + [M, N]) Ψ = 0` at `(x, t)`. -/
theorem zeroCurvature_mulVec_eq_zero_of_commuting_mixed_derivs {𝕜' ι : Type*}
    [NormedCommRing 𝕜'] [NormedAlgebra ℝ 𝕜'] [Fintype ι]
    {M N : ℝ → ℝ → Matrix ι ι 𝕜'} {Mt Nx : Matrix ι ι 𝕜'} {Ψ : ℝ → ℝ → ι → 𝕜'} {x t : ℝ}
    (hΨ : ContDiffAt ℝ 2 (Function.uncurry Ψ) (x, t))
    (hΨ_deriv : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t),
      (∀ i, HasDerivAt (fun s ↦ Ψ s p.2 i) ((M p.1 p.2 *ᵥ Ψ p.1 p.2) i) p.1) ∧
        (∀ i, HasDerivAt (fun s ↦ Ψ p.1 s i) ((N p.1 p.2 *ᵥ Ψ p.1 p.2) i) p.2))
    (hM : HasEntryDerivAt (fun s ↦ M x s) Mt t)
    (hN : HasEntryDerivAt (fun s ↦ N s t) Nx x) :
    (Mt - Nx + adCommutator (M x t) (N x t)) *ᵥ Ψ x t = 0 := by
  have hfx : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t),
      HasDerivAt (fun y ↦ Ψ y p.2) (M p.1 p.2 *ᵥ Ψ p.1 p.2) p.1 :=
    hΨ_deriv.mono fun p hp ↦ hasDerivAt_pi.mpr hp.1
  have hft : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t),
      HasDerivAt (fun s ↦ Ψ p.1 s) (N p.1 p.2 *ᵥ Ψ p.1 p.2) p.2 :=
    hΨ_deriv.mono fun p hp ↦ hasDerivAt_pi.mpr hp.2
  have hΨ_pt := hΨ_deriv.self_of_nhds
  have hfxt : HasDerivAt (fun s ↦ M x s *ᵥ Ψ x s)
      (Mt *ᵥ Ψ x t + M x t *ᵥ (N x t *ᵥ Ψ x t)) t :=
    hasDerivAt_pi.mpr (hM.mulVec hΨ_pt.2)
  have hftx : HasDerivAt (fun y ↦ N y t *ᵥ Ψ y t)
      (Nx *ᵥ Ψ x t + N x t *ᵥ (M x t *ᵥ Ψ x t)) x :=
    hasDerivAt_pi.mpr (hN.mulVec hΨ_pt.1)
  have hcomm := mixed_deriv_comm_of_contDiffAt Ψ
    (fun y s ↦ M y s *ᵥ Ψ y s) (fun y s ↦ N y s *ᵥ Ψ y s) hΨ hfx hft hfxt hftx
  ext i
  have hi := congrFun hcomm i
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, adCommutator_apply, Pi.add_apply, Pi.sub_apply,
    Pi.zero_apply]
  simp only [Pi.add_apply, Matrix.mulVec_mulVec] at hi ⊢
  linear_combination hi

/-- Entrywise `C^2` fundamental matrix criterion for zero curvature: if every entry of `Φ` is
`C^2` at `(x, t)`, `Φ x t` is a unit, `Φ_x = M * Φ` and `Φ_t = N * Φ` on a neighborhood of
`(x, t)`, and `M x ·` is differentiable at `t` while `N · t` is differentiable at `x`, then
`IsZeroCurvatureAt M N x t`. -/
theorem isZeroCurvatureAt_of_fundamentalMatrix_entrywise {𝕜' ι : Type*}
    [NormedCommRing 𝕜'] [NormedAlgebra ℝ 𝕜'] [Fintype ι] [DecidableEq ι]
    {M N Φ : ℝ → ℝ → Matrix ι ι 𝕜'} {x t : ℝ}
    (hΦ : ∀ i j, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Φ p.1 p.2 i j) (x, t))
    (hunit : IsUnit (Φ x t))
    (hΦ_deriv : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t),
      HasEntryDerivAt (fun y ↦ Φ y p.2) (M p.1 p.2 * Φ p.1 p.2) p.1 ∧
        HasEntryDerivAt (fun s ↦ Φ p.1 s) (N p.1 p.2 * Φ p.1 p.2) p.2)
    (hM : ∀ i j, DifferentiableAt ℝ (fun s ↦ M x s i j) t)
    (hN : ∀ i j, DifferentiableAt ℝ (fun y ↦ N y t i j) x) :
    IsZeroCurvatureAt M N x t := by
  let Mt := entrywiseDeriv (fun s ↦ M x s) t
  let Nx := entrywiseDeriv (fun y ↦ N y t) x
  have hMt : HasEntryDerivAt (fun s ↦ M x s) Mt t := hasEntryDerivAt_entrywiseDeriv hM
  have hNx : HasEntryDerivAt (fun y ↦ N y t) Nx x := hasEntryDerivAt_entrywiseDeriv hN
  have hmul : (Mt - Nx + adCommutator (M x t) (N x t)) * Φ x t = 0 := by
    ext i j
    let Ψ : ℝ → ℝ → ι → 𝕜' := fun y s k ↦ Φ y s k j
    have hΨ : ContDiffAt ℝ 2 (Function.uncurry Ψ) (x, t) :=
      contDiffAt_pi.mpr fun k ↦ hΦ k j
    have hΨ_deriv : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t),
        (∀ k, HasDerivAt (fun y ↦ Ψ y p.2 k) ((M p.1 p.2 *ᵥ Ψ p.1 p.2) k) p.1) ∧
          (∀ k, HasDerivAt (fun s ↦ Ψ p.1 s k) ((N p.1 p.2 *ᵥ Ψ p.1 p.2) k) p.2) := by
      refine hΦ_deriv.mono fun p hp ↦ ⟨fun k ↦ ?_, fun k ↦ ?_⟩
      · simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Ψ] using hp.1.apply k j
      · simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Ψ] using hp.2.apply k j
    have hcol := zeroCurvature_mulVec_eq_zero_of_commuting_mixed_derivs hΨ hΨ_deriv hMt hNx
    have hi := congrFun hcol i
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.zero_apply, Pi.zero_apply, Ψ]
      using hi
  have hzero : Mt - Nx + adCommutator (M x t) (N x t) = 0 := hunit.mul_left_eq_zero.mp hmul
  refine isZeroCurvatureAt_of_hasEntryDerivAt hMt hNx ?_
  calc
    Mt + adCommutator (M x t) (N x t)
        = (Mt - Nx + adCommutator (M x t) (N x t)) + Nx := by abel
    _ = Nx := by rw [hzero, zero_add]

/-- Fundamental matrix criterion for zero curvature under the elementwise matrix norm
`Matrix.Norms.Elementwise`: if `Φ` is `C^2` at `(x, t)` with `IsUnit (Φ x t)`, satisfies
`Φ_x = M * Φ` and `Φ_t = N * Φ` near `(x, t)`, and `M` is `t`-differentiable while `N` is
`x`-differentiable at `(x, t)`, then `IsZeroCurvatureAt M N x t`. -/
theorem isZeroCurvatureAt_of_fundamentalMatrix {𝕜' ι : Type*}
    [NormedCommRing 𝕜'] [NormedAlgebra ℝ 𝕜'] [Fintype ι] [DecidableEq ι]
    {M N Φ : ℝ → ℝ → Matrix ι ι 𝕜'} {x t : ℝ}
    (hΦ : open scoped Matrix.Norms.Elementwise in ContDiffAt ℝ 2 (Function.uncurry Φ) (x, t))
    (hunit : IsUnit (Φ x t))
    (hΦ_deriv : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t),
      HasEntryDerivAt (fun y ↦ Φ y p.2) (M p.1 p.2 * Φ p.1 p.2) p.1 ∧
        HasEntryDerivAt (fun s ↦ Φ p.1 s) (N p.1 p.2 * Φ p.1 p.2) p.2)
    (hM : ∀ i j, DifferentiableAt ℝ (fun s ↦ M x s i j) t)
    (hN : ∀ i j, DifferentiableAt ℝ (fun y ↦ N y t i j) x) :
    IsZeroCurvatureAt M N x t := by
  open scoped Matrix.Norms.Elementwise in
  have hΦ_entry : ∀ i j, ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Φ p.1 p.2 i j) (x, t) :=
    fun i j ↦ (contDiffAt_pi.mp (contDiffAt_pi.mp hΦ i) j)
  exact isZeroCurvatureAt_of_fundamentalMatrix_entrywise hΦ_entry hunit hΦ_deriv hM hN

/-- Field determinant variant of `isZeroCurvatureAt_of_fundamentalMatrix`: over a normed field `𝕜'`
algebra over `ℝ`, `(Φ x t).det ≠ 0` suffices for `IsZeroCurvatureAt M N x t`. -/
theorem isZeroCurvatureAt_of_fundamentalMatrix_det_ne_zero {𝕜' ι : Type*}
    [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜'] [Fintype ι] [DecidableEq ι]
    {M N Φ : ℝ → ℝ → Matrix ι ι 𝕜'} {x t : ℝ}
    (hΦ : open scoped Matrix.Norms.Elementwise in ContDiffAt ℝ 2 (Function.uncurry Φ) (x, t))
    (hdet : (Φ x t).det ≠ 0)
    (hΦ_deriv : ∀ᶠ p : ℝ × ℝ in 𝓝 (x, t),
      HasEntryDerivAt (fun y ↦ Φ y p.2) (M p.1 p.2 * Φ p.1 p.2) p.1 ∧
        HasEntryDerivAt (fun s ↦ Φ p.1 s) (N p.1 p.2 * Φ p.1 p.2) p.2)
    (hM : ∀ i j, DifferentiableAt ℝ (fun s ↦ M x s i j) t)
    (hN : ∀ i j, DifferentiableAt ℝ (fun y ↦ N y t i j) x) :
    IsZeroCurvatureAt M N x t :=
  isZeroCurvatureAt_of_fundamentalMatrix hΦ
    ((Matrix.isUnit_iff_isUnit_det (Φ x t)).mpr (isUnit_iff_ne_zero.mpr hdet)) hΦ_deriv hM hN

end SchwarzCompatibility

/-! ### Scalar Trace Gauge Invariance -/

section GaugeInvariance

variable {𝕜 𝕜' ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every matrix commutes with the identity matrix on the right: `adCommutator L 1 = 0`. -/
@[grind =]
theorem adCommutator_one_right {R : Type*} [CommRing R] (L : Matrix ι ι R) :
    adCommutator L (1 : Matrix ι ι R) = 0 := by
  simp only [adCommutator_apply, Matrix.mul_one, Matrix.one_mul, sub_self]

/-- Every matrix commutes with any scalar multiple of the identity on the right. -/
@[grind =]
theorem adCommutator_smul_one_right {R : Type*} [CommRing R] (L : Matrix ι ι R) (c : R) :
    adCommutator L (c • (1 : Matrix ι ι R)) = 0 := by
  rw [map_smul, adCommutator_one_right, smul_zero]

/-- Every matrix commutes with any scalar multiple of the identity on the left. -/
@[grind =]
theorem adCommutator_smul_one_left {R : Type*} [CommRing R] (c : R) (X : Matrix ι ι R) :
    adCommutator (c • (1 : Matrix ι ι R)) X = 0 := by
  simp only [adCommutator_apply, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
    sub_self]

/-- Scalar trace gauge invariance in `N`: shifting `N y s` by `c s • 1` (depending only on the
second variable `s`) leaves `IsZeroCurvatureAt M N x t` unchanged without any differentiability
assumption on `c`. -/
theorem isZeroCurvatureAt_add_smul_one_right_iff [NontriviallyNormedField 𝕜]
    [NormedCommRing 𝕜'] [NormedAlgebra 𝕜 𝕜'] {M N : 𝕜 → 𝕜 → Matrix ι ι 𝕜'}
    (c : 𝕜 → 𝕜') (x t : 𝕜) :
    IsZeroCurvatureAt M (fun y s ↦ N y s + c s • (1 : Matrix ι ι 𝕜')) x t ↔
      IsZeroCurvatureAt M N x t := by
  have hdiff :
      (∀ i j, DifferentiableAt 𝕜 (fun y ↦ (N y t + c t • (1 : Matrix ι ι 𝕜')) i j) x) ↔
        (∀ i j, DifferentiableAt 𝕜 (fun y ↦ N y t i j) x) := by
    refine forall₂_congr fun i j ↦ ?_
    simp only [Matrix.add_apply, differentiableAt_add_const_iff]
  have hderiv :
      entrywiseDeriv (fun y ↦ N y t + c t • (1 : Matrix ι ι 𝕜')) x =
        entrywiseDeriv (fun y ↦ N y t) x := by
    ext i j
    simp only [entrywiseDeriv_apply, Matrix.add_apply, deriv_add_const]
  have hcomm :
      adCommutator (M x t) (N x t + c t • (1 : Matrix ι ι 𝕜')) = adCommutator (M x t) (N x t) := by
    rw [map_add, adCommutator_smul_one_right, add_zero]
  simp only [isZeroCurvatureAt_iff, hdiff, hderiv, hcomm]

/-- Scalar trace gauge invariance in `M`: shifting `M y s` by `a y • 1` (depending only on the
first variable `y`) leaves `IsZeroCurvatureAt M N x t` unchanged without any differentiability
assumption on `a`. -/
theorem isZeroCurvatureAt_add_smul_one_left_iff [NontriviallyNormedField 𝕜]
    [NormedCommRing 𝕜'] [NormedAlgebra 𝕜 𝕜'] {M N : 𝕜 → 𝕜 → Matrix ι ι 𝕜'}
    (a : 𝕜 → 𝕜') (x t : 𝕜) :
    IsZeroCurvatureAt (fun y s ↦ M y s + a y • (1 : Matrix ι ι 𝕜')) N x t ↔
      IsZeroCurvatureAt M N x t := by
  have hdiff :
      (∀ i j, DifferentiableAt 𝕜 (fun s ↦ (M x s + a x • (1 : Matrix ι ι 𝕜')) i j) t) ↔
        (∀ i j, DifferentiableAt 𝕜 (fun s ↦ M x s i j) t) := by
    refine forall₂_congr fun i j ↦ ?_
    simp only [Matrix.add_apply, differentiableAt_add_const_iff]
  have hderiv :
      entrywiseDeriv (fun s ↦ M x s + a x • (1 : Matrix ι ι 𝕜')) t =
        entrywiseDeriv (fun s ↦ M x s) t := by
    ext i j
    simp only [entrywiseDeriv_apply, Matrix.add_apply, deriv_add_const]
  have hcomm :
      adCommutator (M x t + a x • (1 : Matrix ι ι 𝕜')) (N x t) = adCommutator (M x t) (N x t) := by
    simp only [adCommutator_apply, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one]
    abel
  simp only [isZeroCurvatureAt_iff, hdiff, hderiv, hcomm]

end GaugeInvariance

/-! ### Explicit `2×2` Matrix Algebra and Zakharov–Shabat / AKNS Systems -/

section MatrixTwo

/-- The explicit `2×2` matrix `[[a, b], [c, d]]` indexed by `Fin 2`. -/
def matrixTwo {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => c
    | 1, 1 => d

/-- Definitional expansion of `Matrix.matrixTwo`. -/
theorem matrixTwo_def {R : Type*} (a b c d : R) :
    matrixTwo a b c d = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a
      | 0, 1 => b
      | 1, 0 => c
      | 1, 1 => d := by
  rfl

/-- Top-left entry of `matrixTwo a b c d`. -/
@[simp, grind =]
theorem matrixTwo_zero_zero {R : Type*} (a b c d : R) : matrixTwo a b c d 0 0 = a := by rfl

/-- Top-right entry of `matrixTwo a b c d`. -/
@[simp, grind =]
theorem matrixTwo_zero_one {R : Type*} (a b c d : R) : matrixTwo a b c d 0 1 = b := by rfl

/-- Bottom-left entry of `matrixTwo a b c d`. -/
@[simp, grind =]
theorem matrixTwo_one_zero {R : Type*} (a b c d : R) : matrixTwo a b c d 1 0 = c := by rfl

/-- Bottom-right entry of `matrixTwo a b c d`. -/
@[simp, grind =]
theorem matrixTwo_one_one {R : Type*} (a b c d : R) : matrixTwo a b c d 1 1 = d := by rfl

/-- Two `matrixTwo` matrices are equal if and only if their four entries are equal. -/
theorem matrixTwo_inj {R : Type*} {a b c d a' b' c' d' : R} :
    matrixTwo a b c d = matrixTwo a' b' c' d' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using congrFun (congrFun h 0) 0
    · simpa using congrFun (congrFun h 0) 1
    · simpa using congrFun (congrFun h 1) 0
    · simpa using congrFun (congrFun h 1) 1
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

/-- Every `2×2` matrix equals `matrixTwo` of its four entries. -/
theorem eta_matrixTwo {R : Type*} (A : Matrix (Fin 2) (Fin 2) R) :
    matrixTwo (A 0 0) (A 0 1) (A 1 0) (A 1 1) = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The zero `2×2` matrix expressed via `matrixTwo`. -/
@[simp, grind =]
theorem matrixTwo_zero {R : Type*} [Zero R] : matrixTwo (0 : R) 0 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The identity `2×2` matrix expressed via `matrixTwo`. -/
@[simp, grind =]
theorem matrixTwo_one {R : Type*} [Zero R] [One R] : matrixTwo (1 : R) 0 0 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Entrywise addition of `matrixTwo` matrices. -/
theorem matrixTwo_add {R : Type*} [Add R] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    matrixTwo a₁ b₁ c₁ d₁ + matrixTwo a₂ b₂ c₂ d₂ =
      matrixTwo (a₁ + a₂) (b₁ + b₂) (c₁ + c₂) (d₁ + d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Entrywise subtraction of `matrixTwo` matrices. -/
theorem matrixTwo_sub {R : Type*} [Sub R] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    matrixTwo a₁ b₁ c₁ d₁ - matrixTwo a₂ b₂ c₂ d₂ =
      matrixTwo (a₁ - a₂) (b₁ - b₂) (c₁ - c₂) (d₁ - d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Entrywise negation of a `matrixTwo` matrix. -/
theorem matrixTwo_neg {R : Type*} [Neg R] (a b c d : R) :
    -matrixTwo a b c d = matrixTwo (-a) (-b) (-c) (-d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Entrywise scalar multiplication of a `matrixTwo` matrix. -/
theorem matrixTwo_smul {S R : Type*} [SMul S R] (s : S) (a b c d : R) :
    s • matrixTwo a b c d = matrixTwo (s • a) (s • b) (s • c) (s • d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Explicit `2×2` matrix product formula for `matrixTwo`. -/
theorem matrixTwo_mul {R : Type*} [NonUnitalNonAssocSemiring R]
    (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    matrixTwo a₁ b₁ c₁ d₁ * matrixTwo a₂ b₂ c₂ d₂ =
      matrixTwo (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> rfl

/-- Explicit commutator formula `[matrixTwo a₁ b₁ c₁ d₁, matrixTwo a₂ b₂ c₂ d₂]`. -/
@[grind =]
theorem adCommutator_matrixTwo {R : Type*} [CommRing R] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    adCommutator (matrixTwo a₁ b₁ c₁ d₁) (matrixTwo a₂ b₂ c₂ d₂) =
      matrixTwo (b₁ * c₂ - c₁ * b₂) ((a₁ - d₁) * b₂ - b₁ * (a₂ - d₂))
        (c₁ * (a₂ - d₂) - (a₁ - d₁) * c₂) (c₁ * b₂ - b₁ * c₂) := by
  rw [adCommutator_apply, matrixTwo_mul, matrixTwo_mul, matrixTwo_sub, matrixTwo_inj]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Determinant of `matrixTwo a b c d`. -/
@[simp, grind =]
theorem det_matrixTwo {R : Type*} [CommRing R] (a b c d : R) :
    (matrixTwo a b c d).det = a * d - b * c := by
  rw [Matrix.det_fin_two]
  rfl

/-- Trace of `matrixTwo a b c d`. -/
@[simp, grind =]
theorem trace_matrixTwo {R : Type*} [AddCommMonoid R] (a b c d : R) :
    (matrixTwo a b c d).trace = a + d := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Transpose of `matrixTwo a b c d`. -/
@[simp, grind =]
theorem transpose_matrixTwo {R : Type*} (a b c d : R) :
    (matrixTwo a b c d)ᵀ = matrixTwo a c b d := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

section MatrixTwoDeriv

variable {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup 𝕜'] [NormedSpace 𝕜 𝕜']

/-- Entrywise derivative of a `matrixTwo`-valued curve at `t`. -/
theorem entrywiseDeriv_matrixTwo (a b c d : 𝕜 → 𝕜') (t : 𝕜) :
    entrywiseDeriv (fun s ↦ matrixTwo (a s) (b s) (c s) (d s)) t =
      matrixTwo (deriv a t) (deriv b t) (deriv c t) (deriv d t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Entrywise differentiability equivalence for a `matrixTwo`-valued curve. -/
theorem hasEntryDerivAt_matrixTwo_iff {a b c d : 𝕜 → 𝕜'} {a' b' c' d' : 𝕜'} {t : 𝕜} :
    HasEntryDerivAt (fun s ↦ matrixTwo (a s) (b s) (c s) (d s)) (matrixTwo a' b' c' d') t ↔
      HasDerivAt a a' t ∧ HasDerivAt b b' t ∧ HasDerivAt c c' t ∧ HasDerivAt d d' t := by
  rw [hasEntryDerivAt_iff]
  constructor
  · intro h
    exact ⟨by simpa using h 0 0, by simpa using h 0 1,
      by simpa using h 1 0, by simpa using h 1 1⟩
  · rintro ⟨ha, hb, hc, hd⟩ i j
    fin_cases i <;> fin_cases j <;> simpa using ‹_›

end MatrixTwoDeriv

/-- Exact four-equation characterization of the `2×2` matrix zero-curvature equation. -/
theorem isZeroCurvatureAt_matrixTwo_iff {𝕜 𝕜' : Type*} [NontriviallyNormedField 𝕜]
    [NormedCommRing 𝕜'] [NormedAlgebra 𝕜 𝕜']
    {m₀₀ m₀₁ m₁₀ m₁₁ A B C D : 𝕜 → 𝕜 → 𝕜'} {x t : 𝕜} :
    IsZeroCurvatureAt (fun y s ↦ matrixTwo (m₀₀ y s) (m₀₁ y s) (m₁₀ y s) (m₁₁ y s))
      (fun y s ↦ matrixTwo (A y s) (B y s) (C y s) (D y s)) x t ↔
      (DifferentiableAt 𝕜 (fun s ↦ m₀₀ x s) t ∧
        DifferentiableAt 𝕜 (fun s ↦ m₀₁ x s) t ∧
        DifferentiableAt 𝕜 (fun s ↦ m₁₀ x s) t ∧
        DifferentiableAt 𝕜 (fun s ↦ m₁₁ x s) t) ∧
      (DifferentiableAt 𝕜 (fun y ↦ A y t) x ∧
        DifferentiableAt 𝕜 (fun y ↦ B y t) x ∧
        DifferentiableAt 𝕜 (fun y ↦ C y t) x ∧
        DifferentiableAt 𝕜 (fun y ↦ D y t) x) ∧
      (deriv (fun s ↦ m₀₀ x s) t + (m₀₁ x t * C x t - m₁₀ x t * B x t) =
        deriv (fun y ↦ A y t) x ∧
      deriv (fun s ↦ m₀₁ x s) t + ((m₀₀ x t - m₁₁ x t) * B x t - m₀₁ x t * (A x t - D x t)) =
        deriv (fun y ↦ B y t) x ∧
      deriv (fun s ↦ m₁₀ x s) t + (m₁₀ x t * (A x t - D x t) - (m₀₀ x t - m₁₁ x t) * C x t) =
        deriv (fun y ↦ C y t) x ∧
      deriv (fun s ↦ m₁₁ x s) t + (m₁₀ x t * B x t - m₀₁ x t * C x t) =
        deriv (fun y ↦ D y t) x) := by
  rw [isZeroCurvatureAt_iff, entrywiseDeriv_matrixTwo, entrywiseDeriv_matrixTwo,
    adCommutator_matrixTwo, matrixTwo_add, matrixTwo_inj]
  have hm :
      (∀ i j : Fin 2, DifferentiableAt 𝕜 (fun s ↦ matrixTwo (m₀₀ x s) (m₀₁ x s)
          (m₁₀ x s) (m₁₁ x s) i j) t) ↔
        DifferentiableAt 𝕜 (fun s ↦ m₀₀ x s) t ∧
          DifferentiableAt 𝕜 (fun s ↦ m₀₁ x s) t ∧
          DifferentiableAt 𝕜 (fun s ↦ m₁₀ x s) t ∧
          DifferentiableAt 𝕜 (fun s ↦ m₁₁ x s) t := by
    constructor
    · intro h
      exact ⟨by simpa using h 0 0, by simpa using h 0 1,
        by simpa using h 1 0, by simpa using h 1 1⟩
    · rintro ⟨h00, h01, h10, h11⟩ i j
      fin_cases i <;> fin_cases j <;> simpa using ‹_›
  have hn :
      (∀ i j : Fin 2, DifferentiableAt 𝕜 (fun y ↦ matrixTwo (A y t) (B y t)
          (C y t) (D y t) i j) x) ↔
        DifferentiableAt 𝕜 (fun y ↦ A y t) x ∧
          DifferentiableAt 𝕜 (fun y ↦ B y t) x ∧
          DifferentiableAt 𝕜 (fun y ↦ C y t) x ∧
          DifferentiableAt 𝕜 (fun y ↦ D y t) x := by
    constructor
    · intro h
      exact ⟨by simpa using h 0 0, by simpa using h 0 1,
        by simpa using h 1 0, by simpa using h 1 1⟩
    · rintro ⟨hA, hB, hC, hD⟩ i j
      fin_cases i <;> fin_cases j <;> simpa using ‹_›
  rw [hm, hn]

end MatrixTwo

/-! ### Drifted Sturm–Liouville / AKNS Hierarchy -/

section DriftedSL

/-- The drifted Sturm–Liouville companion matrix `[[0, 1], [q, r]]` encoding `ψ_{xx} = r ψ_x + q ψ`.
-/
def driftedSLMatrix {R : Type*} [Zero R] [One R] (r q : R) : Matrix (Fin 2) (Fin 2) R :=
  matrixTwo 0 1 q r

/-- Definitional expansion of `Matrix.driftedSLMatrix`. -/
theorem driftedSLMatrix_def {R : Type*} [Zero R] [One R] (r q : R) :
    driftedSLMatrix r q = matrixTwo 0 1 q r := by
  rfl

/-- Top-left entry of `driftedSLMatrix r q`. -/
@[simp, grind =]
theorem driftedSLMatrix_zero_zero {R : Type*} [Zero R] [One R] (r q : R) :
    driftedSLMatrix r q 0 0 = 0 := by rfl

/-- Top-right entry of `driftedSLMatrix r q`. -/
@[simp, grind =]
theorem driftedSLMatrix_zero_one {R : Type*} [Zero R] [One R] (r q : R) :
    driftedSLMatrix r q 0 1 = 1 := by rfl

/-- Bottom-left entry of `driftedSLMatrix r q`. -/
@[simp, grind =]
theorem driftedSLMatrix_one_zero {R : Type*} [Zero R] [One R] (r q : R) :
    driftedSLMatrix r q 1 0 = q := by rfl

/-- Bottom-right entry of `driftedSLMatrix r q`. -/
@[simp, grind =]
theorem driftedSLMatrix_one_one {R : Type*} [Zero R] [One R] (r q : R) :
    driftedSLMatrix r q 1 1 = r := by rfl

/-- Trace of `driftedSLMatrix r q`. -/
@[simp, grind =]
theorem trace_driftedSLMatrix {R : Type*} [AddCommMonoid R] [One R] (r q : R) :
    (driftedSLMatrix r q).trace = r := by
  rw [driftedSLMatrix_def, trace_matrixTwo, zero_add]

/-- Determinant of `driftedSLMatrix r q`. -/
@[simp, grind =]
theorem det_driftedSLMatrix {R : Type*} [CommRing R] (r q : R) :
    (driftedSLMatrix r q).det = -q := by
  rw [driftedSLMatrix_def, det_matrixTwo, zero_mul, one_mul, zero_sub]

/-- The trace-free AKNS time-evolution matrix associated to `driftedSLMatrix r q` and profile `B`
with spatial derivatives `Bx`, `Bxx`:
`[[-(Bx + r * B) / 2, B], [-(Bxx + r * Bx) / 2 + q * B, (Bx + r * B) / 2]]`. -/
def aknsTraceFree {R : Type*} [DivisionRing R] (r q B Bx Bxx : R) : Matrix (Fin 2) (Fin 2) R :=
  matrixTwo (-(Bx + r * B) / 2) B (-(Bxx + r * Bx) / 2 + q * B) ((Bx + r * B) / 2)

/-- Definitional expansion of `Matrix.aknsTraceFree`. -/
theorem aknsTraceFree_def {R : Type*} [DivisionRing R] (r q B Bx Bxx : R) :
    aknsTraceFree r q B Bx Bxx =
      matrixTwo (-(Bx + r * B) / 2) B (-(Bxx + r * Bx) / 2 + q * B) ((Bx + r * B) / 2) := by
  rfl

/-- Top-left entry of `aknsTraceFree r q B Bx Bxx`. -/
@[simp, grind =]
theorem aknsTraceFree_zero_zero {R : Type*} [DivisionRing R] (r q B Bx Bxx : R) :
    aknsTraceFree r q B Bx Bxx 0 0 = -(Bx + r * B) / 2 := by rfl

/-- Top-right entry of `aknsTraceFree r q B Bx Bxx`. -/
@[simp, grind =]
theorem aknsTraceFree_zero_one {R : Type*} [DivisionRing R] (r q B Bx Bxx : R) :
    aknsTraceFree r q B Bx Bxx 0 1 = B := by rfl

/-- Bottom-left entry of `aknsTraceFree r q B Bx Bxx`. -/
@[simp, grind =]
theorem aknsTraceFree_one_zero {R : Type*} [DivisionRing R] (r q B Bx Bxx : R) :
    aknsTraceFree r q B Bx Bxx 1 0 = -(Bxx + r * Bx) / 2 + q * B := by rfl

/-- Bottom-right entry of `aknsTraceFree r q B Bx Bxx`. -/
@[simp, grind =]
theorem aknsTraceFree_one_one {R : Type*} [DivisionRing R] (r q B Bx Bxx : R) :
    aknsTraceFree r q B Bx Bxx 1 1 = (Bx + r * B) / 2 := by rfl

/-- `aknsTraceFree r q B Bx Bxx` is always traceless. -/
@[simp, grind =]
theorem trace_aknsTraceFree {R : Type*} [DivisionRing R] (r q B Bx Bxx : R) :
    (aknsTraceFree r q B Bx Bxx).trace = 0 := by
  rw [aknsTraceFree_def, trace_matrixTwo, neg_div, neg_add_cancel]

/-- Exact AKNS equivalence for the drifted Sturm–Liouville / trace-free pair
`(driftedSLMatrix r q, aknsTraceFree r q B Bx Bxx)`: zero curvature holds at `(x, t)` if and only
if `qt = -(1 / 2) * Bxxx + (r ^ 2 / 2) * Bx + 2 * q * Bx + qx * B`. -/
theorem isZeroCurvatureAt_driftedSLMatrix_aknsTraceFree_iff {𝕜 𝕜' : Type*}
    [NontriviallyNormedField 𝕜] [NormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] [NeZero (2 : 𝕜')]
    {r : 𝕜'} {q B Bx Bxx : 𝕜 → 𝕜 → 𝕜'} {x t : 𝕜} {qt qx Bxxx : 𝕜'}
    (hqt : HasDerivAt (fun s ↦ q x s) qt t)
    (hqx : HasDerivAt (fun y ↦ q y t) qx x)
    (hB : HasDerivAt (fun y ↦ B y t) (Bx x t) x)
    (hBx : HasDerivAt (fun y ↦ Bx y t) (Bxx x t) x)
    (hBxx : HasDerivAt (fun y ↦ Bxx y t) Bxxx x) :
    IsZeroCurvatureAt (fun y s ↦ driftedSLMatrix r (q y s))
      (fun y s ↦ aknsTraceFree r (q y s) (B y s) (Bx y s) (Bxx y s)) x t ↔
      qt = -(1 / 2 : 𝕜') * Bxxx + (r ^ 2 / 2) * Bx x t + 2 * q x t * Bx x t + qx * B x t := by
  have h2 : (2 : 𝕜') ≠ 0 := NeZero.ne 2
  have hA : HasDerivAt (fun y ↦ -(Bx y t + r * B y t) / 2)
      (-(Bxx x t + r * Bx x t) / 2) x := by
    have hneg := ((hBx.fun_add (hB.const_mul r)).div_const (2 : 𝕜')).fun_neg
    simp_rw [neg_div]
    exact hneg
  have hD : HasDerivAt (fun y ↦ (Bx y t + r * B y t) / 2)
      ((Bxx x t + r * Bx x t) / 2) x :=
    (hBx.fun_add (hB.const_mul r)).div_const (2 : 𝕜')
  have hC : HasDerivAt (fun y ↦ -(Bxx y t + r * Bx y t) / 2 + q y t * B y t)
      (-(Bxxx + r * Bxx x t) / 2 + (qx * B x t + q x t * Bx x t)) x := by
    have h1 : HasDerivAt (fun y ↦ -(Bxx y t + r * Bx y t) / 2)
        (-(Bxxx + r * Bxx x t) / 2) x := by
      have hneg := ((hBxx.fun_add (hBx.const_mul r)).div_const (2 : 𝕜')).fun_neg
      simp_rw [neg_div]
      exact hneg
    exact h1.fun_add (hqx.fun_mul hB)
  simp only [driftedSLMatrix_def, aknsTraceFree_def]
  rw [isZeroCurvatureAt_matrixTwo_iff]
  have hdiffM : DifferentiableAt 𝕜 (fun _ : 𝕜 ↦ (0 : 𝕜')) t ∧
      DifferentiableAt 𝕜 (fun _ : 𝕜 ↦ (1 : 𝕜')) t ∧
      DifferentiableAt 𝕜 (fun s ↦ q x s) t ∧
      DifferentiableAt 𝕜 (fun _ : 𝕜 ↦ r) t :=
    ⟨differentiableAt_const _, differentiableAt_const _, hqt.differentiableAt,
      differentiableAt_const _⟩
  have hdiffN : DifferentiableAt 𝕜 (fun y ↦ -(Bx y t + r * B y t) / 2) x ∧
      DifferentiableAt 𝕜 (fun y ↦ B y t) x ∧
      DifferentiableAt 𝕜 (fun y ↦ -(Bxx y t + r * Bx y t) / 2 + q y t * B y t) x ∧
      DifferentiableAt 𝕜 (fun y ↦ (Bx y t + r * B y t) / 2) x :=
    ⟨hA.differentiableAt, hB.differentiableAt, hC.differentiableAt, hD.differentiableAt⟩
  have heq00 : deriv (fun _ : 𝕜 ↦ (0 : 𝕜')) t +
      (1 * (-(Bxx x t + r * Bx x t) / 2 + q x t * B x t) - q x t * B x t) =
      deriv (fun y ↦ -(Bx y t + r * B y t) / 2) x := by
    rw [deriv_const, hA.deriv]
    ring
  have heq01 : deriv (fun _ : 𝕜 ↦ (1 : 𝕜')) t +
      ((0 - r) * B x t - 1 * (-(Bx x t + r * B x t) / 2 - (Bx x t + r * B x t) / 2)) =
      deriv (fun y ↦ B y t) x := by
    rw [deriv_const, hB.deriv]
    field_simp
    ring
  have heq11 : deriv (fun _ : 𝕜 ↦ r) t +
      (q x t * B x t - 1 * (-(Bxx x t + r * Bx x t) / 2 + q x t * B x t)) =
      deriv (fun y ↦ (Bx y t + r * B y t) / 2) x := by
    rw [deriv_const, hD.deriv]
    ring
  have heq10 :
      (deriv (fun s ↦ q x s) t +
        (q x t * (-(Bx x t + r * B x t) / 2 - (Bx x t + r * B x t) / 2) -
          (0 - r) * (-(Bxx x t + r * Bx x t) / 2 + q x t * B x t)) =
        deriv (fun y ↦ -(Bxx y t + r * Bx y t) / 2 + q y t * B y t) x) ↔
      qt = -(1 / 2 : 𝕜') * Bxxx + (r ^ 2 / 2) * Bx x t + 2 * q x t * Bx x t + qx * B x t := by
    rw [hqt.deriv, hC.deriv]
    constructor <;> intro h <;> · field_simp at h ⊢; linear_combination h
  simp only [hdiffM, hdiffN, heq00, heq01, heq11, true_and, and_true]
  exact heq10

/-- Without assuming `A + D = 0`, the zero-curvature equation for `driftedSLMatrix r q` against an
arbitrary `2×2` matrix `matrixTwo A B C D` forces `(A + D)_x = 0` at `x`. -/
theorem hasDerivAt_add_diag_of_isZeroCurvatureAt {𝕜 𝕜' : Type*}
    [NontriviallyNormedField 𝕜] [NormedCommRing 𝕜'] [NormedAlgebra 𝕜 𝕜']
    {r : 𝕜'} {q A B C D : 𝕜 → 𝕜 → 𝕜'} {x t : 𝕜}
    (hzc : IsZeroCurvatureAt (fun u s ↦ driftedSLMatrix r (q u s))
      (fun u s ↦ matrixTwo (A u s) (B u s) (C u s) (D u s)) x t) :
    HasDerivAt (fun y ↦ A y t + D y t) 0 x := by
  simp only [driftedSLMatrix_def] at hzc
  rcases isZeroCurvatureAt_matrixTwo_iff.mp hzc with ⟨_, ⟨hA, _, _, hD⟩, ⟨heq00, _, _, heq11⟩⟩
  rw [deriv_const] at heq00 heq11
  have hsum := hA.hasDerivAt.add hD.hasDerivAt
  refine hsum.congr_deriv ?_
  rw [← heq00, ← heq11]
  ring

/-- **General AKNS evolution without trace-free ansatz**: if `(driftedSLMatrix r q, matrixTwo A B C
D)` satisfies `IsZeroCurvatureAt` on a neighborhood of `x` (without assuming `D = -A`) and `q` is
`x`-differentiable at `x` and `t`-differentiable at `t`, then `(A + D)_x = 0`, `B(·, t)` is
automatically three times `x`-differentiable at `x`, and `q_t` satisfies the exact same AKNS
evolution equation `q_t = -(1/2) B_{xxx} + (r^2 / 2) B_x + 2 q B_x + q_x B`. -/
theorem akns_evolution_of_isZeroCurvatureAt {𝕜 𝕜' : Type*}
    [NontriviallyNormedField 𝕜] [NormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] [NeZero (2 : 𝕜')]
    {r : 𝕜'} {q A B C D : 𝕜 → 𝕜 → 𝕜'} {x t : 𝕜} {qt qx : 𝕜'}
    (hzc : ∀ᶠ y in 𝓝 x,
      IsZeroCurvatureAt (fun u s ↦ driftedSLMatrix r (q u s))
        (fun u s ↦ matrixTwo (A u s) (B u s) (C u s) (D u s)) y t)
    (hqt : HasDerivAt (fun s ↦ q x s) qt t)
    (hqx : HasDerivAt (fun y ↦ q y t) qx x) :
    let Bx := fun y ↦ deriv (fun z ↦ B z t) y
    let Bxx := fun y ↦ deriv Bx y
    HasDerivAt (fun y ↦ A y t + D y t) 0 x ∧
      HasDerivAt (fun y ↦ B y t) (Bx x) x ∧
      HasDerivAt Bx (Bxx x) x ∧
      DifferentiableAt 𝕜 Bxx x ∧
      qt = -(1 / 2 : 𝕜') * deriv Bxx x + (r ^ 2 / 2) * Bx x + 2 * q x t * Bx x + qx * B x t := by
  intro Bx Bxx
  have h2 : (2 : 𝕜') ≠ 0 := NeZero.ne 2
  have hzc_x := hzc.self_of_nhds
  have hAD := hasDerivAt_add_diag_of_isZeroCurvatureAt hzc_x
  have hlocal : ∀ᶠ y in 𝓝 x,
      DifferentiableAt 𝕜 (fun z ↦ A z t) y ∧
      DifferentiableAt 𝕜 (fun z ↦ B z t) y ∧
      DifferentiableAt 𝕜 (fun z ↦ C z t) y ∧
      DifferentiableAt 𝕜 (fun z ↦ D z t) y ∧
      deriv (fun z ↦ A z t) y = C y t - q y t * B y t ∧
      deriv (fun z ↦ B z t) y = D y t - A y t - r * B y t ∧
      deriv (fun z ↦ D z t) y = q y t * B y t - C y t := by
    refine hzc.mono fun y hy ↦ ?_
    simp only [driftedSLMatrix_def] at hy
    rcases isZeroCurvatureAt_matrixTwo_iff.mp hy with
      ⟨_, ⟨hAy, hBy, hCy, hDy⟩, ⟨e00, e01, _, e11⟩⟩
    rw [deriv_const] at e00 e01 e11
    refine ⟨hAy, hBy, hCy, hDy, ?_, ?_, ?_⟩
    · linear_combination -e00
    · linear_combination -e01
    · linear_combination -e11
  have hloc_x := hlocal.self_of_nhds
  have hB_at : HasDerivAt (fun y ↦ B y t) (Bx x) x := hloc_x.2.1.hasDerivAt
  have hBx_eq : Bx =ᶠ[𝓝 x] fun y ↦ D y t - A y t - r * B y t :=
    hlocal.mono fun y hy ↦ hy.2.2.2.2.2.1
  have hBx_ev : ∀ᶠ y in 𝓝 x,
      HasDerivAt Bx (2 * (q y t * B y t - C y t) - r * Bx y) y := by
    refine hlocal.eventually_nhds.mp (hlocal.mono fun y hy hnhds ↦ ?_)
    have hdiff : HasDerivAt (fun z ↦ D z t - A z t - r * B z t)
        (deriv (fun z ↦ D z t) y - deriv (fun z ↦ A z t) y - r * deriv (fun z ↦ B z t) y) y :=
      (hy.2.2.2.1.hasDerivAt.fun_sub hy.1.hasDerivAt).fun_sub (hy.2.1.hasDerivAt.const_mul r)
    have hcongr : Bx =ᶠ[𝓝 y] fun z ↦ D z t - A z t - r * B z t :=
      hnhds.mono fun z hz ↦ hz.2.2.2.2.2.1
    refine (hdiff.congr_of_eventuallyEq hcongr).congr_deriv ?_
    rw [hy.2.2.2.2.2.2, hy.2.2.2.2.1]
    dsimp only [Bx]
    ring
  have hBx_x : HasDerivAt Bx (Bxx x) x := hBx_ev.self_of_nhds.differentiableAt.hasDerivAt
  have hBxx_eq : Bxx =ᶠ[𝓝 x] fun y ↦ 2 * (q y t * B y t - C y t) - r * Bx y :=
    hBx_ev.mono fun y hy ↦ hy.deriv
  have hBxx_at : HasDerivAt Bxx
      (2 * (qx * B x t + q x t * Bx x - deriv (fun z ↦ C z t) x) - r * Bxx x) x := by
    have hdiff : HasDerivAt (fun y ↦ 2 * (q y t * B y t - C y t) - r * Bx y)
        (2 * (qx * B x t + q x t * Bx x - deriv (fun z ↦ C z t) x) - r * Bxx x) x :=
      (((hqx.fun_mul hB_at).fun_sub hloc_x.2.2.1.hasDerivAt).const_mul 2).fun_sub
        (hBx_x.const_mul r)
    exact hdiff.congr_of_eventuallyEq hBxx_eq
  have hBxx_val : Bxx x = 2 * (q x t * B x t - C x t) - r * Bx x :=
    hBx_ev.self_of_nhds.deriv
  have hBxxx_val : deriv Bxx x =
      2 * (qx * B x t + q x t * Bx x - deriv (fun z ↦ C z t) x) - r * Bxx x :=
    hBxx_at.deriv
  simp only [driftedSLMatrix_def] at hzc_x
  rcases isZeroCurvatureAt_matrixTwo_iff.mp hzc_x with ⟨_, _, ⟨_, e01, e10, _⟩⟩
  rw [deriv_const] at e01
  rw [hqt.deriv] at e10
  have hAD_val : A x t - D x t = -(Bx x + r * B x t) := by
    have h1 : Bx x = D x t - A x t - r * B x t := hloc_x.2.2.2.2.2.1
    linear_combination h1
  refine ⟨hAD, hB_at, hBx_x, hBxx_at.differentiableAt, ?_⟩
  have h2qt : 2 * qt =
      -deriv Bxx x + r ^ 2 * Bx x + 4 * q x t * Bx x + 2 * qx * B x t := by
    linear_combination 2 * e10 + hBxxx_val - 2 * q x t * hAD_val - r * hBxx_val
  field_simp
  linear_combination h2qt

/-- Variant of `akns_evolution_of_isZeroCurvatureAt` taking user-supplied derivative functions
`Bx`, `Bxx` and third-derivative value `Bxxx` at `(x, t)`. -/
theorem akns_evolution_of_isZeroCurvatureAt_with_derivs {𝕜 𝕜' : Type*}
    [NontriviallyNormedField 𝕜] [NormedField 𝕜'] [NormedAlgebra 𝕜 𝕜'] [NeZero (2 : 𝕜')]
    {r : 𝕜'} {q A B C D : 𝕜 → 𝕜 → 𝕜'} {Bx Bxx : 𝕜 → 𝕜'} {x t : 𝕜} {qt qx Bxxx : 𝕜'}
    (hzc : ∀ᶠ y in 𝓝 x,
      IsZeroCurvatureAt (fun u s ↦ driftedSLMatrix r (q u s))
        (fun u s ↦ matrixTwo (A u s) (B u s) (C u s) (D u s)) y t)
    (hqt : HasDerivAt (fun s ↦ q x s) qt t)
    (hqx : HasDerivAt (fun y ↦ q y t) qx x)
    (hB : ∀ᶠ y in 𝓝 x, HasDerivAt (fun z ↦ B z t) (Bx y) y)
    (hBx : ∀ᶠ y in 𝓝 x, HasDerivAt Bx (Bxx y) y)
    (hBxx : HasDerivAt Bxx Bxxx x) :
    HasDerivAt (fun y ↦ A y t + D y t) 0 x ∧
      qt = -(1 / 2 : 𝕜') * Bxxx + (r ^ 2 / 2) * Bx x + 2 * q x t * Bx x + qx * B x t := by
  have hmain := akns_evolution_of_isZeroCurvatureAt hzc hqt hqx
  have hBx_eq : Bx =ᶠ[𝓝 x] fun y ↦ deriv (fun z ↦ B z t) y := hB.mono fun y hy ↦ hy.deriv.symm
  have hBx_x : Bx x = deriv (fun z ↦ B z t) x := hBx_eq.eq_of_nhds
  have hBxx_eq : Bxx =ᶠ[𝓝 x] fun y ↦ deriv (fun z ↦ deriv (fun w ↦ B w t) z) y := by
    filter_upwards [hBx, hBx_eq.eventually_nhds] with y hy hy_nhds
    rw [hy.deriv.symm, Filter.EventuallyEq.deriv_eq hy_nhds]
  have hBxxx_eq : Bxxx = deriv (fun y ↦ deriv (fun z ↦ deriv (fun w ↦ B w t) z) y) x := by
    rw [← hBxx.deriv, Filter.EventuallyEq.deriv_eq hBxx_eq]
  refine ⟨hmain.1, ?_⟩
  rw [hBx_x, hBxxx_eq]
  exact hmain.2.2.2.2

end DriftedSL

/-! ### Non-Vacuity and Failure Witnesses -/

section Witnesses

/-- Positive constant witness: for any `r, q₀, b₀ : ℝ`, the constant pair
`(driftedSLMatrix r q₀, aknsTraceFree r q₀ b₀ 0 0)` satisfies `IsZeroCurvatureAt` everywhere on
`ℝ × ℝ`. -/
theorem isZeroCurvatureAt_driftedSLMatrix_const (r q₀ b₀ x t : ℝ) :
    IsZeroCurvatureAt (fun _ _ ↦ driftedSLMatrix r q₀)
      (fun _ _ ↦ aknsTraceFree r q₀ b₀ 0 0) x t := by
  refine (isZeroCurvatureAt_driftedSLMatrix_aknsTraceFree_iff
    (q := fun _ _ ↦ q₀) (B := fun _ _ ↦ b₀) (Bx := fun _ _ ↦ 0) (Bxx := fun _ _ ↦ 0)
    (hasDerivAt_const t q₀) (hasDerivAt_const x q₀) (hasDerivAt_const x b₀)
    (hasDerivAt_const x (0 : ℝ)) (hasDerivAt_const x (0 : ℝ))).mpr ?_
  ring

/-- Positive non-constant `(x, t)`-dependent witness: for every drift `r : ℝ`, the potential
`q(x, t) = (x + t - 1) * Real.exp (3 * t) - r ^ 2 / 4` and profile `B(x, t) = x + t` solve the
drifted Sturm–Liouville zero-curvature equation everywhere on `ℝ × ℝ`. -/
theorem isZeroCurvatureAt_driftedSLMatrix_exp_linear (r x t : ℝ) :
    IsZeroCurvatureAt
      (fun y s ↦ driftedSLMatrix r ((y + s - 1) * Real.exp (3 * s) - r ^ 2 / 4))
      (fun y s ↦ aknsTraceFree r ((y + s - 1) * Real.exp (3 * s) - r ^ 2 / 4) (y + s) 1 0)
      x t := by
  have hqt : HasDerivAt (fun s ↦ (x + s - 1) * Real.exp (3 * s) - r ^ 2 / 4)
      ((3 * x + 3 * t - 2) * Real.exp (3 * t)) t := by
    have hlin : HasDerivAt (fun s ↦ x + s - 1) 1 t :=
      (((hasDerivAt_const t x).fun_add (hasDerivAt_id t)).fun_sub
        (hasDerivAt_const t 1)).congr_deriv (by ring)
    have hexp : HasDerivAt (fun s ↦ Real.exp (3 * s)) (3 * Real.exp (3 * t)) t := by
      have h3 : HasDerivAt (fun s ↦ 3 * s) 3 t := by
        simpa using (hasDerivAt_id t).const_mul (3 : ℝ)
      have hcomp := (Real.hasDerivAt_exp (3 * t)).comp t h3
      change HasDerivAt (fun s ↦ Real.exp (3 * s)) (Real.exp (3 * t) * 3) t at hcomp
      exact hcomp.congr_deriv (by ring)
    exact ((hlin.fun_mul hexp).fun_sub (hasDerivAt_const t (r ^ 2 / 4))).congr_deriv (by ring)
  have hqx : HasDerivAt (fun y ↦ (y + t - 1) * Real.exp (3 * t) - r ^ 2 / 4)
      (Real.exp (3 * t)) x := by
    have hlin : HasDerivAt (fun y ↦ y + t - 1) 1 x :=
      (((hasDerivAt_id x).fun_add (hasDerivAt_const x t)).fun_sub
        (hasDerivAt_const x 1)).congr_deriv (by ring)
    exact ((hlin.mul_const (Real.exp (3 * t))).fun_sub
      (hasDerivAt_const x (r ^ 2 / 4))).congr_deriv (by ring)
  have hB : HasDerivAt (fun y ↦ y + t) (1 : ℝ) x :=
    ((hasDerivAt_id x).fun_add (hasDerivAt_const x t)).congr_deriv (by ring)
  refine (isZeroCurvatureAt_driftedSLMatrix_aknsTraceFree_iff
    (q := fun y s ↦ (y + s - 1) * Real.exp (3 * s) - r ^ 2 / 4)
    (B := fun y s ↦ y + s) (Bx := fun _ _ ↦ (1 : ℝ)) (Bxx := fun _ _ ↦ (0 : ℝ))
    hqt hqx hB (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_const x (0 : ℝ))).mpr ?_
  ring

/-- Positive dispersive third-derivative witness: for any `r : ℝ`, the constant potential
`q = -(1 + r ^ 2 / 4)` with wave profile `B(x, t) = Real.cos (2 * x + t)` satisfies
`IsZeroCurvatureAt` everywhere on `ℝ × ℝ` with non-vanishing third derivative `B_{xxx}`. -/
theorem isZeroCurvatureAt_driftedSLMatrix_cos (r x t : ℝ) :
    IsZeroCurvatureAt
      (fun _ _ ↦ driftedSLMatrix r (-(1 + r ^ 2 / 4)))
      (fun y s ↦ aknsTraceFree r (-(1 + r ^ 2 / 4)) (Real.cos (2 * y + s))
        (-2 * Real.sin (2 * y + s)) (-4 * Real.cos (2 * y + s)))
      x t := by
  have hlin : HasDerivAt (fun y ↦ 2 * y + t) 2 x :=
    (((hasDerivAt_id x).const_mul (2 : ℝ)).fun_add (hasDerivAt_const x t)).congr_deriv (by ring)
  have hB : HasDerivAt (fun y ↦ Real.cos (2 * y + t)) (-2 * Real.sin (2 * x + t)) x := by
    have hcomp := (Real.hasDerivAt_cos (2 * x + t)).comp x hlin
    change HasDerivAt (fun y ↦ Real.cos (2 * y + t)) (-Real.sin (2 * x + t) * 2) x at hcomp
    exact hcomp.congr_deriv (by ring)
  have hBx : HasDerivAt (fun y ↦ -2 * Real.sin (2 * y + t)) (-4 * Real.cos (2 * x + t)) x := by
    have hsin : HasDerivAt (fun y ↦ Real.sin (2 * y + t)) (2 * Real.cos (2 * x + t)) x := by
      have hcomp := (Real.hasDerivAt_sin (2 * x + t)).comp x hlin
      change HasDerivAt (fun y ↦ Real.sin (2 * y + t)) (Real.cos (2 * x + t) * 2) x at hcomp
      exact hcomp.congr_deriv (by ring)
    exact (hsin.const_mul (-2 : ℝ)).congr_deriv (by ring)
  have hBxx : HasDerivAt (fun y ↦ -4 * Real.cos (2 * y + t)) (8 * Real.sin (2 * x + t)) x :=
    (hB.const_mul (-4 : ℝ)).congr_deriv (by ring)
  refine (isZeroCurvatureAt_driftedSLMatrix_aknsTraceFree_iff
    (q := fun _ _ ↦ -(1 + r ^ 2 / 4))
    (B := fun y s ↦ Real.cos (2 * y + s))
    (Bx := fun y s ↦ -2 * Real.sin (2 * y + s))
    (Bxx := fun y s ↦ -4 * Real.cos (2 * y + s))
    (hasDerivAt_const t _) (hasDerivAt_const x _) hB hBx hBxx).mpr ?_
  ring

/-- Positive gauge-shifted non-traceless witness: adding `Real.sin s • 1` to the AKNS matrix of
`isZeroCurvatureAt_driftedSLMatrix_exp_linear` preserves `IsZeroCurvatureAt` everywhere. -/
theorem isZeroCurvatureAt_driftedSLMatrix_exp_linear_gauge (r x t : ℝ) :
    IsZeroCurvatureAt
      (fun y s ↦ driftedSLMatrix r ((y + s - 1) * Real.exp (3 * s) - r ^ 2 / 4))
      (fun y s ↦ aknsTraceFree r ((y + s - 1) * Real.exp (3 * s) - r ^ 2 / 4) (y + s) 1 0 +
        Real.sin s • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      x t :=
  (isZeroCurvatureAt_add_smul_one_right_iff Real.sin x t).mpr
    (isZeroCurvatureAt_driftedSLMatrix_exp_linear r x t)

/-- Negative witness: `q(x, t) = t` with constant `B = 1` fails `IsZeroCurvatureAt` at
`(x, t)` for any `r, x, t : ℝ`. -/
theorem not_isZeroCurvatureAt_driftedSLMatrix_linear_t (r x t : ℝ) :
    ¬ IsZeroCurvatureAt (fun _ s ↦ driftedSLMatrix r s)
      (fun _ s ↦ aknsTraceFree r s (1 : ℝ) 0 0) x t := by
  rw [isZeroCurvatureAt_driftedSLMatrix_aknsTraceFree_iff
    (q := fun _ s ↦ s) (B := fun _ _ ↦ (1 : ℝ)) (Bx := fun _ _ ↦ (0 : ℝ))
    (Bxx := fun _ _ ↦ (0 : ℝ)) (hasDerivAt_id t)
    (hasDerivAt_const x t) (hasDerivAt_const x (1 : ℝ)) (hasDerivAt_const x (0 : ℝ))
    (hasDerivAt_const x (0 : ℝ))]
  norm_num

end Witnesses

end Matrix
