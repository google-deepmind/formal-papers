module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Fréchet–Volterra Integral Series, Quadratic Convolution Operators, and Perturbation Bounds

This module develops the functional-analytic and interval-integral theory of causal scalar
Fréchet–Volterra integral series and quadratic convolution Volterra operators on `[0, T]`.

## Main definitions

* `PaperLib.MeasureTheory.stationaryVolterraTerm`,
  `PaperLib.MeasureTheory.stationaryVolterraPartial`,
  `PaperLib.MeasureTheory.stationaryVolterraSeries`: recursive degree-`n` stationary (convolution)
  Fréchet–Volterra integral operators, finite partial sums, and infinite series.
* `PaperLib.MeasureTheory.nonstationaryVolterraTerm`,
  `PaperLib.MeasureTheory.nonstationaryVolterraPartial`,
  `PaperLib.MeasureTheory.nonstationaryVolterraSeries`: recursive degree-`n` nonstationary
  Fréchet–Volterra integral operators, finite partial sums, and infinite series.
* `PaperLib.MeasureTheory.volterraConvLinear`, `PaperLib.MeasureTheory.volterraConvBilinear`,
  `PaperLib.MeasureTheory.volterraConvQuad`: explicit first-order linear, second-order homogeneous
  quadratic, and inhomogeneous quadratic causal convolution Volterra operators.
* `PaperLib.MeasureTheory.symmetrizeKernel`: symmetrization of a bivariate Volterra kernel.
* `PaperLib.MeasureTheory.volterraQuadSupResidual`: uniform residual norm on `[0, T]`.

## Main results

* `PaperLib.MeasureTheory.continuous_parametric_stationaryVolterraTerm`,
  `PaperLib.MeasureTheory.continuous_parametric_nonstationaryVolterraTerm`,
  `PaperLib.MeasureTheory.continuous_stationaryVolterraTerm`,
  `PaperLib.MeasureTheory.continuous_nonstationaryVolterraTerm`: continuity on `ℝ` for continuous
  kernels and input signals.
* `PaperLib.MeasureTheory.stationaryVolterraTerm_smul_input`,
  `PaperLib.MeasureTheory.stationaryVolterraTerm_eq_nonstationaryVolterraTerm`,
  `PaperLib.MeasureTheory.stationaryVolterraPartial_eq_nonstationaryVolterraPartial`,
  `PaperLib.MeasureTheory.stationaryVolterraSeries_eq_nonstationaryVolterraSeries`: multilinear
  scalar homogeneity and the translation-kernel stationarity bridge.
* `PaperLib.MeasureTheory.stationaryVolterraTerm_shift_causal`,
  `PaperLib.MeasureTheory.stationaryVolterraPartial_shift_causal`,
  `PaperLib.MeasureTheory.stationaryVolterraSeries_shift_causal`,
  `PaperLib.MeasureTheory.stationaryVolterraTerm_shift_eq_zero_of_le`,
  `PaperLib.MeasureTheory.stationaryVolterraTerm_one_shift_noncausal_ne`: causal time-shift
  equivariance, pre-shift silence on `[0, τ]`, and sharpness without causality.
* `PaperLib.MeasureTheory.stationaryVolterraTerm_one_eq_volterraConvLinear`,
  `PaperLib.MeasureTheory.stationaryVolterraTerm_two_eq_volterraConvBilinear`,
  `PaperLib.MeasureTheory.stationaryVolterraPartial_two_eq_volterraConvQuad`,
  `PaperLib.MeasureTheory.volterraConvLinear_sum_kernel`,
  `PaperLib.MeasureTheory.volterraConvBilinear_sum_kernel`,
  `PaperLib.MeasureTheory.continuous_volterraConvLinear`,
  `PaperLib.MeasureTheory.continuous_volterraConvBilinear`,
  `PaperLib.MeasureTheory.continuous_volterraConvQuad`: exact degree-`1, 2` bridges, kernel
  linearity, and continuity.
* `PaperLib.MeasureTheory.volterraConvBilinear_mul_eq`,
  `PaperLib.MeasureTheory.volterraConvBilinear_sum_mul_eq`,
  `PaperLib.MeasureTheory.volterraConvBilinear_swap`,
  `PaperLib.MeasureTheory.volterraConvBilinear_symmetrizeKernel`,
  `PaperLib.MeasureTheory.volterraConvBilinear_eq_zero_of_skew`: separable rank-one factorization,
  kernel symmetrization invariance via Fubini exchange, and skew-kernel annihilation.
* `PaperLib.MeasureTheory.isGreatest_volterraQuadSupResidual`,
  `PaperLib.MeasureTheory.le_volterraQuadSupResidual_at_zero`,
  `PaperLib.MeasureTheory.volterraQuadSupResidual_le_iff`,
  `PaperLib.MeasureTheory.volterraQuadSupResidual_eq_zero_iff`,
  `PaperLib.MeasureTheory.abs_volterraConvQuad_sub_le`,
  `PaperLib.MeasureTheory.abs_volterraQuadSupResidual_sub_le`,
  `PaperLib.MeasureTheory.volterraQuadSupResidual_le_of_eqOn`,
  `PaperLib.MeasureTheory.abs_volterraConvQuad_sub_input_le`,
  `PaperLib.MeasureTheory.abs_volterraQuadSupResidual_sub_input_output_le`,
  `PaperLib.MeasureTheory.one_le_volterraQuadSupResidual_one_add_id`: supremum attainment,
  initial-value lower bound, zero-residual characterization, and quantitative kernel and
  input/output perturbation stability bounds on `[0, T]`.

## References

* G. Gripenberg, S. O. Londen, O. Staffans, *Volterra Integral and Functional Equations*,
  Cambridge University Press, 1990, DOI `10.1017/cbo9780511662805`.
* I. Gohberg, M. Krein, *Theory and Applications of Volterra Operators in Hilbert Space*,
  American Mathematical Society, 2004, DOI `10.1090/mmono/024`.
* Stephen Boyd, L. O. Chua, C. A. Desoer, *Analytical Foundations of Volterra Series*,
  IMA Journal of Mathematical Control and Information, 1984, DOI `10.1093/imamci/1.3.243`.
* R. J. P. de Figueiredo, *The Volterra and Wiener theories of nonlinear systems*,
  Proceedings of the IEEE, 1982, DOI `10.1109/proc.1982.12307`.
* G. Palm, T. Poggio, *The Volterra Representation and the Wiener Expansion: Validity and Pitfalls*,
  SIAM Journal on Applied Mathematics, 1977, DOI `10.1137/0133012`.
* Denis Sidorov, Aleksandr Tynda, Vladislav Muratov, Eugeny Yanitsky, *Volterra black-box models
  identification methods: direct collocation vs least squares*, arXiv:2310.19382 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Set intervalIntegral MeasureTheory

namespace PaperLib.MeasureTheory

/-! ### 1. Continuity Helpers -/

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact Continuous.add (hf a (Finset.mem_insert_self a s'))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 2. Homogeneous Stationary and Nonstationary Fréchet–Volterra Operators -/

/-- Homogeneous degree-`n` stationary (convolution) Fréchet–Volterra integral operator. -/
noncomputable def stationaryVolterraTerm : ∀ n : ℕ, ((Fin n → ℝ) → ℝ) → (ℝ → ℝ) → ℝ → ℝ
  | 0, K, _, _ => K Fin.elim0
  | n + 1, K, x, t =>
    ∫ s in 0..t, stationaryVolterraTerm n (fun u ↦ K (Fin.cons s u)) x t * x (t - s)

@[simp, grind =] theorem stationaryVolterraTerm_zero (K : (Fin 0 → ℝ) → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    stationaryVolterraTerm 0 K x t = K Fin.elim0 := by rfl

@[simp, grind =] theorem stationaryVolterraTerm_succ (n : ℕ) (K : (Fin (n + 1) → ℝ) → ℝ)
    (x : ℝ → ℝ) (t : ℝ) : stationaryVolterraTerm (n + 1) K x t =
      ∫ s in 0..t, stationaryVolterraTerm n (fun u ↦ K (Fin.cons s u)) x t * x (t - s) := by rfl

/-- Finite partial sum of positive-degree stationary Fréchet–Volterra terms up to degree `N`. -/
noncomputable def stationaryVolterraPartial (N : ℕ) (K : ∀ n, (Fin n → ℝ) → ℝ)
    (x : ℝ → ℝ) (t : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 N, stationaryVolterraTerm n (K n) x t

theorem stationaryVolterraPartial_def (N : ℕ) (K : ∀ n, (Fin n → ℝ) → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    stationaryVolterraPartial N K x t =
      ∑ n ∈ Finset.Icc 1 N, stationaryVolterraTerm n (K n) x t := by rfl

@[simp, grind =] theorem stationaryVolterraPartial_zero (K : ∀ n, (Fin n → ℝ) → ℝ)
    (x : ℝ → ℝ) (t : ℝ) : stationaryVolterraPartial 0 K x t = 0 := by
  simp [stationaryVolterraPartial_def]

theorem stationaryVolterraPartial_succ (N : ℕ) (K : ∀ n, (Fin n → ℝ) → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    stationaryVolterraPartial (N + 1) K x t =
      stationaryVolterraPartial N K x t + stationaryVolterraTerm (N + 1) (K (N + 1)) x t := by
  simp [stationaryVolterraPartial_def, Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N))]

/-- Infinite series of positive-degree stationary Fréchet–Volterra terms. -/
noncomputable def stationaryVolterraSeries (K : ∀ n, (Fin n → ℝ) → ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, stationaryVolterraTerm (n + 1) (K (n + 1)) x t

theorem stationaryVolterraSeries_def (K : ∀ n, (Fin n → ℝ) → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    stationaryVolterraSeries K x t =
      ∑' n : ℕ, stationaryVolterraTerm (n + 1) (K (n + 1)) x t := by rfl

/-- Homogeneous degree-`n` nonstationary Fréchet–Volterra integral operator. -/
noncomputable def nonstationaryVolterraTerm : ∀ n : ℕ, (ℝ → (Fin n → ℝ) → ℝ) → (ℝ → ℝ) → ℝ → ℝ
  | 0, K, _, t => K t Fin.elim0
  | n + 1, K, x, t =>
    ∫ s in 0..t, nonstationaryVolterraTerm n (fun t' u ↦ K t' (Fin.cons s u)) x t * x s

@[simp, grind =] theorem nonstationaryVolterraTerm_zero (K : ℝ → (Fin 0 → ℝ) → ℝ)
    (x : ℝ → ℝ) (t : ℝ) : nonstationaryVolterraTerm 0 K x t = K t Fin.elim0 := by rfl

@[simp, grind =] theorem nonstationaryVolterraTerm_succ (n : ℕ) (K : ℝ → (Fin (n + 1) → ℝ) → ℝ)
    (x : ℝ → ℝ) (t : ℝ) : nonstationaryVolterraTerm (n + 1) K x t =
      ∫ s in 0..t, nonstationaryVolterraTerm n (fun t' u ↦ K t' (Fin.cons s u)) x t * x s := by
  rfl

/-- Finite partial sum of positive-degree nonstationary Fréchet–Volterra terms up to degree `N`. -/
noncomputable def nonstationaryVolterraPartial (N : ℕ) (K : ∀ n, ℝ → (Fin n → ℝ) → ℝ)
    (x : ℝ → ℝ) (t : ℝ) : ℝ := ∑ n ∈ Finset.Icc 1 N, nonstationaryVolterraTerm n (K n) x t

theorem nonstationaryVolterraPartial_def (N : ℕ) (K : ∀ n, ℝ → (Fin n → ℝ) → ℝ)
    (x : ℝ → ℝ) (t : ℝ) : nonstationaryVolterraPartial N K x t =
      ∑ n ∈ Finset.Icc 1 N, nonstationaryVolterraTerm n (K n) x t := by rfl

@[simp, grind =] theorem nonstationaryVolterraPartial_zero (K : ∀ n, ℝ → (Fin n → ℝ) → ℝ)
    (x : ℝ → ℝ) (t : ℝ) : nonstationaryVolterraPartial 0 K x t = 0 := by
  simp [nonstationaryVolterraPartial_def]

theorem nonstationaryVolterraPartial_succ (N : ℕ) (K : ∀ n, ℝ → (Fin n → ℝ) → ℝ)
    (x : ℝ → ℝ) (t : ℝ) : nonstationaryVolterraPartial (N + 1) K x t =
      nonstationaryVolterraPartial N K x t + nonstationaryVolterraTerm (N + 1) (K (N + 1)) x t := by
  simp [nonstationaryVolterraPartial_def,
    Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N))]

/-- Infinite series of positive-degree nonstationary Fréchet–Volterra terms. -/
noncomputable def nonstationaryVolterraSeries (K : ∀ n, ℝ → (Fin n → ℝ) → ℝ)
    (x : ℝ → ℝ) (t : ℝ) : ℝ := ∑' n : ℕ, nonstationaryVolterraTerm (n + 1) (K (n + 1)) x t

theorem nonstationaryVolterraSeries_def (K : ∀ n, ℝ → (Fin n → ℝ) → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    nonstationaryVolterraSeries K x t =
      ∑' n : ℕ, nonstationaryVolterraTerm (n + 1) (K (n + 1)) x t := by rfl

section HierarchyProperties
/-- Every positive-degree stationary Fréchet–Volterra term vanishes at `t = 0`. -/
theorem stationaryVolterraTerm_at_zero {n : ℕ} (hn : 1 ≤ n) (K : (Fin n → ℝ) → ℝ) (x : ℝ → ℝ) :
    stationaryVolterraTerm n K x 0 = 0 := by cases n with | zero => omega | succ _ => simp

@[simp, grind =] theorem stationaryVolterraPartial_at_zero (N : ℕ) (K : ∀ n, (Fin n → ℝ) → ℝ)
    (x : ℝ → ℝ) : stationaryVolterraPartial N K x 0 = 0 :=
  Finset.sum_eq_zero fun n hn ↦ stationaryVolterraTerm_at_zero (Finset.mem_Icc.mp hn).1 (K n) x

@[simp, grind =] theorem stationaryVolterraSeries_at_zero (K : ∀ n, (Fin n → ℝ) → ℝ) (x : ℝ → ℝ) :
    stationaryVolterraSeries K x 0 = 0 := by simp [stationaryVolterraSeries_def]

/-- Every positive-degree nonstationary Fréchet–Volterra term vanishes at `t = 0`. -/
theorem nonstationaryVolterraTerm_at_zero {n : ℕ} (hn : 1 ≤ n)
    (K : ℝ → (Fin n → ℝ) → ℝ) (x : ℝ → ℝ) : nonstationaryVolterraTerm n K x 0 = 0 := by
  cases n with | zero => omega | succ _ => simp

@[simp, grind =] theorem nonstationaryVolterraPartial_at_zero (N : ℕ)
    (K : ∀ n, ℝ → (Fin n → ℝ) → ℝ) (x : ℝ → ℝ) : nonstationaryVolterraPartial N K x 0 = 0 :=
  Finset.sum_eq_zero fun n hn ↦ nonstationaryVolterraTerm_at_zero (Finset.mem_Icc.mp hn).1 (K n) x

@[simp, grind =] theorem nonstationaryVolterraSeries_at_zero (K : ∀ n, ℝ → (Fin n → ℝ) → ℝ)
    (x : ℝ → ℝ) : nonstationaryVolterraSeries K x 0 = 0 := by simp [nonstationaryVolterraSeries_def]

@[simp, grind =] theorem stationaryVolterraTerm_zero_kernel (n : ℕ) (x : ℝ → ℝ) (t : ℝ) :
    stationaryVolterraTerm n 0 x t = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => change ∫ s in 0..t, stationaryVolterraTerm m 0 x t * x (t - s) = 0; simp [ih]

/-- Every positive-degree stationary Fréchet–Volterra term vanishes on the zero input signal. -/
theorem stationaryVolterraTerm_zero_input {n : ℕ} (hn : 1 ≤ n) (K : (Fin n → ℝ) → ℝ) (t : ℝ) :
    stationaryVolterraTerm n K 0 t = 0 := by cases n with | zero => omega | succ _ => simp

@[simp, grind =] theorem stationaryVolterraPartial_zero_kernel (N : ℕ) (x : ℝ → ℝ) (t : ℝ) :
    stationaryVolterraPartial N 0 x t = 0 := by simp [stationaryVolterraPartial_def]

@[simp, grind =] theorem stationaryVolterraPartial_zero_input (N : ℕ) (K : ∀ n, (Fin n → ℝ) → ℝ)
    (t : ℝ) : stationaryVolterraPartial N K 0 t = 0 :=
  Finset.sum_eq_zero fun n hn ↦ stationaryVolterraTerm_zero_input (Finset.mem_Icc.mp hn).1 (K n) t

@[simp, grind =] theorem stationaryVolterraSeries_zero_kernel (x : ℝ → ℝ) (t : ℝ) :
    stationaryVolterraSeries 0 x t = 0 := by
  simp only [stationaryVolterraSeries_def, Pi.zero_apply, stationaryVolterraTerm_zero_kernel,
    tsum_zero]

@[simp, grind =] theorem stationaryVolterraSeries_zero_input (K : ∀ n, (Fin n → ℝ) → ℝ) (t : ℝ) :
    stationaryVolterraSeries K 0 t = 0 := by simp [stationaryVolterraSeries_def]

@[simp, grind =] theorem nonstationaryVolterraTerm_zero_kernel (n : ℕ) (x : ℝ → ℝ) (t : ℝ) :
    nonstationaryVolterraTerm n 0 x t = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => change ∫ s in 0..t, nonstationaryVolterraTerm m 0 x t * x s = 0; simp [ih]

/-- Every positive-degree nonstationary Fréchet–Volterra term vanishes on the zero input signal. -/
theorem nonstationaryVolterraTerm_zero_input {n : ℕ} (hn : 1 ≤ n)
    (K : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) : nonstationaryVolterraTerm n K 0 t = 0 := by
  cases n with | zero => omega | succ _ => simp

@[simp, grind =] theorem nonstationaryVolterraPartial_zero_kernel (N : ℕ) (x : ℝ → ℝ) (t : ℝ) :
    nonstationaryVolterraPartial N 0 x t = 0 := by simp [nonstationaryVolterraPartial_def]

@[simp, grind =] theorem nonstationaryVolterraPartial_zero_input (N : ℕ)
    (K : ∀ n, ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) : nonstationaryVolterraPartial N K 0 t = 0 :=
  Finset.sum_eq_zero fun n hn ↦
    nonstationaryVolterraTerm_zero_input (Finset.mem_Icc.mp hn).1 (K n) t

@[simp, grind =] theorem nonstationaryVolterraSeries_zero_kernel (x : ℝ → ℝ) (t : ℝ) :
    nonstationaryVolterraSeries 0 x t = 0 := by
  simp only [nonstationaryVolterraSeries_def, Pi.zero_apply, nonstationaryVolterraTerm_zero_kernel,
    tsum_zero]

@[simp, grind =] theorem nonstationaryVolterraSeries_zero_input (K : ∀ n, ℝ → (Fin n → ℝ) → ℝ)
    (t : ℝ) : nonstationaryVolterraSeries K 0 t = 0 := by simp [nonstationaryVolterraSeries_def]

/-- Degree-`n` scalar homogeneity of `stationaryVolterraTerm` in the input signal. -/
theorem stationaryVolterraTerm_smul_input (n : ℕ) (K : (Fin n → ℝ) → ℝ) (c : ℝ)
    (x : ℝ → ℝ) (t : ℝ) :
    stationaryVolterraTerm n K (fun s ↦ c * x s) t = c ^ n * stationaryVolterraTerm n K x t := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [stationaryVolterraTerm_succ, ih]
    rw [show (fun s ↦ c ^ m * stationaryVolterraTerm m (fun u ↦ K (Fin.cons s u)) x t *
        (c * x (t - s))) = fun s ↦ c ^ (m + 1) *
          (stationaryVolterraTerm m (fun u ↦ K (Fin.cons s u)) x t * x (t - s)) from
        funext fun _ ↦ by ring, intervalIntegral.integral_const_mul]

/-- Linear homogeneity of `stationaryVolterraTerm` in the kernel argument. -/
theorem stationaryVolterraTerm_smul_kernel (n : ℕ) (c : ℝ) (K : (Fin n → ℝ) → ℝ)
    (x : ℝ → ℝ) (t : ℝ) :
    stationaryVolterraTerm n (c • K) x t = c * stationaryVolterraTerm n K x t := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [stationaryVolterraTerm_succ]
    have hslice : ∀ s, (fun u ↦ (c • K) (Fin.cons s u)) = c • fun u ↦ K (Fin.cons s u) :=
      fun _ ↦ rfl
    simp_rw [hslice, ih, mul_assoc]; exact intervalIntegral.integral_const_mul _ _

/-- Degree-`n` scalar homogeneity of `nonstationaryVolterraTerm` in the input signal. -/
theorem nonstationaryVolterraTerm_smul_input (n : ℕ) (K : ℝ → (Fin n → ℝ) → ℝ) (c : ℝ)
    (x : ℝ → ℝ) (t : ℝ) : nonstationaryVolterraTerm n K (fun s ↦ c * x s) t =
      c ^ n * nonstationaryVolterraTerm n K x t := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [nonstationaryVolterraTerm_succ, ih]
    rw [show (fun s ↦ c ^ m * nonstationaryVolterraTerm m
        (fun t' u ↦ K t' (Fin.cons s u)) x t * (c * x s)) = fun s ↦ c ^ (m + 1) *
          (nonstationaryVolterraTerm m (fun t' u ↦ K t' (Fin.cons s u)) x t * x s) from
        funext fun _ ↦ by ring, intervalIntegral.integral_const_mul]

/-- Linear homogeneity of `nonstationaryVolterraTerm` in the kernel argument. -/
theorem nonstationaryVolterraTerm_smul_kernel (n : ℕ) (c : ℝ) (K : ℝ → (Fin n → ℝ) → ℝ)
    (x : ℝ → ℝ) (t : ℝ) :
    nonstationaryVolterraTerm n (c • K) x t = c * nonstationaryVolterraTerm n K x t := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp only [nonstationaryVolterraTerm_succ]
    have hslice : ∀ s, (fun t' u ↦ (c • K) t' (Fin.cons s u)) =
        c • fun t' u ↦ K t' (Fin.cons s u) := fun _ ↦ rfl
    simp_rw [hslice, ih, mul_assoc]; exact intervalIntegral.integral_const_mul _ _

/-- Parametric continuity of degree-`n` stationary Fréchet–Volterra operators over any topological
parameter space `P`. -/
theorem continuous_parametric_stationaryVolterraTerm (n : ℕ) {x : ℝ → ℝ} (hx : Continuous x) :
    ∀ {P : Type*} [TopologicalSpace P] {F : P → (Fin n → ℝ) → ℝ},
      Continuous F.uncurry →
      Continuous (fun q : P × ℝ ↦ stationaryVolterraTerm n (F q.1) x q.2) := by
  induction n with
  | zero => exact fun hF ↦ hF.comp (continuous_fst.prodMk continuous_const)
  | succ m ih =>
    intro P _ F hF
    let F' : (P × ℝ) → (Fin m → ℝ) → ℝ := fun ps u ↦ F ps.1 (Fin.cons ps.2 u)
    have hcons : Continuous (fun q : (P × ℝ) × (Fin m → ℝ) ↦
        (q.1.1, @Fin.cons m (fun _ ↦ ℝ) q.1.2 q.2)) :=
      continuous_fst.fst.prodMk <| continuous_pi <| Fin.cases
        (by simp only [Fin.cons_zero]; fun_prop)
        (fun j ↦ by simp only [Fin.cons_succ]; fun_prop)
    have h_inner := ih (P := P × ℝ) (F := F') (hF.comp hcons)
    let Φ : (P × ℝ) → ℝ → ℝ := fun qt s ↦
      stationaryVolterraTerm m (fun u ↦ F qt.1 (Fin.cons s u)) x qt.2 * x (qt.2 - s)
    have hΦ : Continuous Φ.uncurry :=
      (h_inner.comp ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd)).mul
        (hx.comp (continuous_fst.snd.sub continuous_snd))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hΦ continuous_snd

/-- For continuous `K` and continuous `x`, `stationaryVolterraTerm n K x` is continuous on `ℝ`. -/
theorem continuous_stationaryVolterraTerm (n : ℕ) {K : (Fin n → ℝ) → ℝ} {x : ℝ → ℝ}
    (hK : Continuous K) (hx : Continuous x) : Continuous (stationaryVolterraTerm n K x) :=
  (continuous_parametric_stationaryVolterraTerm n hx (P := ℝ) (F := fun _ ↦ K)
    (hK.comp continuous_snd)).comp (continuous_id.prodMk continuous_id)

/-- Finite stationary Fréchet–Volterra partial sums with continuous data are continuous on `ℝ`. -/
theorem continuous_stationaryVolterraPartial (N : ℕ) {K : ∀ n, (Fin n → ℝ) → ℝ} {x : ℝ → ℝ}
    (hK : ∀ n ∈ Finset.Icc 1 N, Continuous (K n)) (hx : Continuous x) :
    Continuous (stationaryVolterraPartial N K x) :=
  continuous_sum_finset _ fun n hn ↦ continuous_stationaryVolterraTerm n (hK n hn) hx

/-- Parametric continuity of degree-`n` nonstationary Fréchet–Volterra operators over any
topological parameter space `P`. -/
theorem continuous_parametric_nonstationaryVolterraTerm (n : ℕ) {x : ℝ → ℝ}
    (hx : Continuous x) :
    ∀ {P : Type*} [TopologicalSpace P] {F : P → ℝ → (Fin n → ℝ) → ℝ},
      Continuous (fun q : P × ℝ × (Fin n → ℝ) ↦ F q.1 q.2.1 q.2.2) →
      Continuous (fun q : P × ℝ ↦ nonstationaryVolterraTerm n (F q.1) x q.2) := by
  induction n with
  | zero => exact fun hF ↦ hF.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  | succ m ih =>
    intro P _ F hF
    let F' : (P × ℝ) → ℝ → (Fin m → ℝ) → ℝ := fun ps t' u ↦ F ps.1 t' (Fin.cons ps.2 u)
    have hcons : Continuous (fun q : (P × ℝ) × ℝ × (Fin m → ℝ) ↦
        (q.1.1, q.2.1, @Fin.cons m (fun _ ↦ ℝ) q.1.2 q.2.2)) :=
      continuous_fst.fst.prodMk <| continuous_snd.fst.prodMk <| continuous_pi <| Fin.cases
        (by simp only [Fin.cons_zero]; fun_prop)
        (fun j ↦ by simp only [Fin.cons_succ]; fun_prop)
    have h_inner := ih (P := P × ℝ) (F := F') (hF.comp hcons)
    let Φ : (P × ℝ) → ℝ → ℝ := fun qt s ↦
      nonstationaryVolterraTerm m (fun t' u ↦ F qt.1 t' (Fin.cons s u)) x qt.2 * x s
    have hΦ : Continuous Φ.uncurry :=
      (h_inner.comp ((continuous_fst.fst.prodMk continuous_snd).prodMk continuous_fst.snd)).mul
        (hx.comp continuous_snd)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hΦ continuous_snd

/-- For jointly continuous `K` and continuous `x`, `nonstationaryVolterraTerm n K x` is continuous
on `ℝ`. -/
theorem continuous_nonstationaryVolterraTerm (n : ℕ) {K : ℝ → (Fin n → ℝ) → ℝ} {x : ℝ → ℝ}
    (hK : Continuous K.uncurry) (hx : Continuous x) :
    Continuous (nonstationaryVolterraTerm n K x) :=
  (continuous_parametric_nonstationaryVolterraTerm n hx (P := ℝ) (F := fun _ ↦ K)
    (hK.comp continuous_snd)).comp (continuous_id.prodMk continuous_id)

/-- Finite nonstationary Fréchet–Volterra partial sums with continuous data are continuous on
`ℝ`. -/
theorem continuous_nonstationaryVolterraPartial (N : ℕ) {K : ∀ n, ℝ → (Fin n → ℝ) → ℝ}
    {x : ℝ → ℝ} (hK : ∀ n ∈ Finset.Icc 1 N, Continuous (K n).uncurry) (hx : Continuous x) :
    Continuous (nonstationaryVolterraPartial N K x) :=
  continuous_sum_finset _ fun n hn ↦ continuous_nonstationaryVolterraTerm n (hK n hn) hx

private lemma nonstationaryVolterraTerm_congr_at_time (n : ℕ)
    (K₁ K₂ : ℝ → (Fin n → ℝ) → ℝ) {x : ℝ → ℝ} {t : ℝ} (h : ∀ u, K₁ t u = K₂ t u) :
    nonstationaryVolterraTerm n K₁ x t = nonstationaryVolterraTerm n K₂ x t := by
  induction n with
  | zero => exact h Fin.elim0
  | succ m ih =>
    simp only [nonstationaryVolterraTerm_succ]; congr 1; ext s
    rw [ih (fun t' u ↦ K₁ t' (Fin.cons s u)) (fun t' u ↦ K₂ t' (Fin.cons s u))
      fun u ↦ h (Fin.cons s u)]

/-- Stationarity bridge: every degree-`n` stationary convolution Volterra operator agrees with the
nonstationary Volterra operator for the translation kernel `(t', u) ↦ K (fun i ↦ t' - u i)`. -/
theorem stationaryVolterraTerm_eq_nonstationaryVolterraTerm (n : ℕ)
    (K : (Fin n → ℝ) → ℝ) (x : ℝ → ℝ) (t : ℝ) : stationaryVolterraTerm n K x t =
      nonstationaryVolterraTerm n (fun t' u ↦ K (fun i ↦ t' - u i)) x t := by
  induction n with
  | zero =>
    simp only [stationaryVolterraTerm_zero, nonstationaryVolterraTerm_zero]
    congr 1; ext i; exact Fin.elim0 i
  | succ m ih =>
    rw [stationaryVolterraTerm_succ, nonstationaryVolterraTerm_succ]
    let g : ℝ → ℝ := fun r ↦
      stationaryVolterraTerm m (fun u ↦ K (Fin.cons (t - r) u)) x t * x r
    have hrefl : (∫ s in 0..t, stationaryVolterraTerm m (fun u ↦ K (Fin.cons s u)) x t *
        x (t - s)) = ∫ r in 0..t, g r := by
      simpa only [g, sub_self, sub_zero, sub_sub_cancel] using
        intervalIntegral.integral_comp_sub_left (a := 0) (b := t) g t
    rw [hrefl]; congr 1; ext r; dsimp only [g]
    rw [ih (fun u ↦ K (Fin.cons (t - r) u))]; congr 1
    exact nonstationaryVolterraTerm_congr_at_time m _ _ fun u ↦
      congrArg K (funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j)

/-- Stationarity bridge for finite Fréchet–Volterra partial sums. -/
theorem stationaryVolterraPartial_eq_nonstationaryVolterraPartial (N : ℕ)
    (K : ∀ n, (Fin n → ℝ) → ℝ) (x : ℝ → ℝ) (t : ℝ) : stationaryVolterraPartial N K x t =
      nonstationaryVolterraPartial N (fun n t' u ↦ K n (fun i ↦ t' - u i)) x t := by
  simp only [stationaryVolterraPartial_def, nonstationaryVolterraPartial_def,
    stationaryVolterraTerm_eq_nonstationaryVolterraTerm]

/-- Summability equivalence between stationary terms and translation-kernel nonstationary terms. -/
theorem summable_stationaryVolterraTerm_iff_nonstationaryVolterraTerm
    (K : ∀ n, (Fin n → ℝ) → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    Summable (fun n ↦ stationaryVolterraTerm (n + 1) (K (n + 1)) x t) ↔
      Summable (fun n ↦
        nonstationaryVolterraTerm (n + 1) (fun t' u ↦ K (n + 1) (fun i ↦ t' - u i)) x t) := by
  simp only [stationaryVolterraTerm_eq_nonstationaryVolterraTerm]

/-- `HasSum` equivalence between stationary terms and translation-kernel nonstationary terms. -/
theorem hasSum_stationaryVolterraTerm_iff_nonstationaryVolterraTerm
    (K : ∀ n, (Fin n → ℝ) → ℝ) (x : ℝ → ℝ) (t a : ℝ) :
    HasSum (fun n ↦ stationaryVolterraTerm (n + 1) (K (n + 1)) x t) a ↔
      HasSum (fun n ↦
        nonstationaryVolterraTerm (n + 1) (fun t' u ↦ K (n + 1) (fun i ↦ t' - u i)) x t) a := by
  simp only [stationaryVolterraTerm_eq_nonstationaryVolterraTerm]

/-- Stationarity bridge for infinite Fréchet–Volterra series. -/
theorem stationaryVolterraSeries_eq_nonstationaryVolterraSeries
    (K : ∀ n, (Fin n → ℝ) → ℝ) (x : ℝ → ℝ) (t : ℝ) : stationaryVolterraSeries K x t =
      nonstationaryVolterraSeries (fun n t' u ↦ K n (fun i ↦ t' - u i)) x t := by
  simp only [stationaryVolterraSeries_def, nonstationaryVolterraSeries_def,
    stationaryVolterraTerm_eq_nonstationaryVolterraTerm]

/-- Causal time-shift equivariance: if `x s = 0` for all `s ≤ 0`, `0 ≤ τ`, and `0 ≤ t`, shifting
the input by `τ` and evaluating at `t + τ` reproduces `stationaryVolterraTerm n K x t`. -/
theorem stationaryVolterraTerm_shift_causal (n : ℕ) (K : (Fin n → ℝ) → ℝ) {x : ℝ → ℝ}
    (hx : ∀ s ≤ 0, x s = 0) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    stationaryVolterraTerm n K (fun s ↦ x (s - τ)) (t + τ) = stationaryVolterraTerm n K x t := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [stationaryVolterraTerm_succ, stationaryVolterraTerm_succ]
    have htτ : 0 ≤ t + τ := by linarith
    have h_ig : (fun s ↦ stationaryVolterraTerm m (fun u ↦ K (Fin.cons s u))
        (fun r ↦ x (r - τ)) (t + τ) * x (t + τ - s - τ)) =
        fun s ↦ stationaryVolterraTerm m (fun u ↦ K (Fin.cons s u)) x t * x (t - s) := by
      ext s; rw [ih (fun u ↦ K (Fin.cons s u)), show t + τ - s - τ = t - s by ring]
    rw [h_ig, intervalIntegral.integral_of_le htτ, intervalIntegral.integral_of_le ht,
      ← MeasureTheory.integral_indicator measurableSet_Ioc,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    congr 1; ext s
    by_cases hs1 : s ∈ Ioc 0 t
    · simp [hs1, show s ∈ Ioc 0 (t + τ) from ⟨hs1.1, by linarith [hs1.2]⟩]
    · by_cases hs2 : s ∈ Ioc 0 (t + τ)
      · have hts : t - s ≤ 0 := by
          simp only [mem_Ioc, not_and_or, not_le] at hs1 hs2
          rcases hs1 with hle | hlt <;> linarith [hs2.1]
        simp [hs1, hs2, hx (t - s) hts]
      · simp [hs1, hs2]

/-- Causal time-shift equivariance for finite Fréchet–Volterra partial sums. -/
theorem stationaryVolterraPartial_shift_causal (N : ℕ) (K : ∀ n, (Fin n → ℝ) → ℝ) {x : ℝ → ℝ}
    (hx : ∀ s ≤ 0, x s = 0) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    stationaryVolterraPartial N K (fun s ↦ x (s - τ)) (t + τ) =
      stationaryVolterraPartial N K x t := by
  simp only [stationaryVolterraPartial_def, stationaryVolterraTerm_shift_causal _ _ hx hτ ht]

/-- Summability equivalence under causal time-shift. -/
theorem summable_stationaryVolterraTerm_shift_causal_iff (K : ∀ n, (Fin n → ℝ) → ℝ) {x : ℝ → ℝ}
    (hx : ∀ s ≤ 0, x s = 0) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    Summable (fun n ↦ stationaryVolterraTerm (n + 1) (K (n + 1)) (fun s ↦ x (s - τ)) (t + τ)) ↔
      Summable (fun n ↦ stationaryVolterraTerm (n + 1) (K (n + 1)) x t) := by
  simp only [stationaryVolterraTerm_shift_causal _ _ hx hτ ht]

/-- Causal time-shift equivariance for infinite Fréchet–Volterra series. -/
theorem stationaryVolterraSeries_shift_causal (K : ∀ n, (Fin n → ℝ) → ℝ) {x : ℝ → ℝ}
    (hx : ∀ s ≤ 0, x s = 0) {τ t : ℝ} (hτ : 0 ≤ τ) (ht : 0 ≤ t) :
    stationaryVolterraSeries K (fun s ↦ x (s - τ)) (t + τ) = stationaryVolterraSeries K x t := by
  simp only [stationaryVolterraSeries_def, stationaryVolterraTerm_shift_causal _ _ hx hτ ht]

/-- Pre-shift causal silence: for `1 ≤ n`, if `x s = 0` for all `s ≤ 0` and `0 ≤ t ≤ τ`, then
`stationaryVolterraTerm n K (fun s ↦ x (s - τ)) t = 0`. -/
theorem stationaryVolterraTerm_shift_eq_zero_of_le {n : ℕ} (hn : 1 ≤ n)
    (K : (Fin n → ℝ) → ℝ) {x : ℝ → ℝ} (hx : ∀ s ≤ 0, x s = 0) {τ t : ℝ}
    (ht : 0 ≤ t) (htτ : t ≤ τ) : stationaryVolterraTerm n K (fun s ↦ x (s - τ)) t = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    rw [stationaryVolterraTerm_succ, intervalIntegral.integral_of_le ht,
      ← MeasureTheory.integral_indicator measurableSet_Ioc]
    have hzero : (Ioc 0 t).indicator (fun s ↦ stationaryVolterraTerm m
        (fun u ↦ K (Fin.cons s u)) (fun r ↦ x (r - τ)) t * x (t - s - τ)) = 0 := by
      ext s; by_cases hs : s ∈ Ioc 0 t
      · simp [hs, hx (t - s - τ) (by linarith [hs.1])]
      · simp [hs]
    simp [hzero]

/-- Pre-shift causal silence for finite stationary Fréchet–Volterra partial sums on `[0, τ]`. -/
theorem stationaryVolterraPartial_shift_eq_zero_of_le (N : ℕ) (K : ∀ n, (Fin n → ℝ) → ℝ)
    {x : ℝ → ℝ} (hx : ∀ s ≤ 0, x s = 0) {τ t : ℝ} (ht : 0 ≤ t) (htτ : t ≤ τ) :
    stationaryVolterraPartial N K (fun s ↦ x (s - τ)) t = 0 :=
  Finset.sum_eq_zero fun n hn ↦
    stationaryVolterraTerm_shift_eq_zero_of_le (Finset.mem_Icc.mp hn).1 (K n) hx ht htτ

/-- Pre-shift causal silence for infinite stationary Fréchet–Volterra series on `[0, τ]`. -/
theorem stationaryVolterraSeries_shift_eq_zero_of_le (K : ∀ n, (Fin n → ℝ) → ℝ)
    {x : ℝ → ℝ} (hx : ∀ s ≤ 0, x s = 0) {τ t : ℝ} (ht : 0 ≤ t) (htτ : t ≤ τ) :
    stationaryVolterraSeries K (fun s ↦ x (s - τ)) t = 0 := by
  have hterm : ∀ n : ℕ,
      stationaryVolterraTerm (n + 1) (K (n + 1)) (fun s ↦ x (s - τ)) t = 0 := fun n ↦
    stationaryVolterraTerm_shift_eq_zero_of_le (Nat.succ_pos n) (K (n + 1)) hx ht htτ
  simp only [stationaryVolterraSeries_def, hterm, tsum_zero]
end HierarchyProperties

/-! ### 3. Linear, Bilinear, and Quadratic Convolution Volterra Operators -/

/-- First-order (linear) causal convolution Volterra operator `∫ s in 0..t, K₁ s * x (t - s)`. -/
noncomputable def volterraConvLinear (K₁ : ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in 0..t, K₁ s * x (t - s)

theorem volterraConvLinear_def (K₁ : ℝ → ℝ) (x : ℝ → ℝ) :
    volterraConvLinear K₁ x = fun t ↦ ∫ s in 0..t, K₁ s * x (t - s) := by rfl

theorem volterraConvLinear_apply (K₁ : ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    volterraConvLinear K₁ x t = ∫ s in 0..t, K₁ s * x (t - s) := by rfl

/-- Second-order homogeneous quadratic causal convolution Volterra operator. -/
noncomputable def volterraConvBilinear (K₂ : ℝ → ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s₁ in 0..t, ∫ s₂ in 0..t, K₂ s₁ s₂ * x (t - s₁) * x (t - s₂)

theorem volterraConvBilinear_def (K₂ : ℝ → ℝ → ℝ) (x : ℝ → ℝ) : volterraConvBilinear K₂ x =
    fun t ↦ ∫ s₁ in 0..t, ∫ s₂ in 0..t, K₂ s₁ s₂ * x (t - s₁) * x (t - s₂) := by rfl

theorem volterraConvBilinear_apply (K₂ : ℝ → ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    volterraConvBilinear K₂ x t =
      ∫ s₁ in 0..t, ∫ s₂ in 0..t, K₂ s₁ s₂ * x (t - s₁) * x (t - s₂) := by rfl

/-- Second-degree quadratic causal convolution Volterra operator. -/
noncomputable def volterraConvQuad (K₁ : ℝ → ℝ) (K₂ : ℝ → ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) : ℝ :=
  volterraConvLinear K₁ x t + volterraConvBilinear K₂ x t

theorem volterraConvQuad_def (K₁ : ℝ → ℝ) (K₂ : ℝ → ℝ → ℝ) (x : ℝ → ℝ) :
    volterraConvQuad K₁ K₂ x = fun t ↦ volterraConvLinear K₁ x t + volterraConvBilinear K₂ x t := by
  rfl

theorem volterraConvQuad_apply (K₁ : ℝ → ℝ) (K₂ : ℝ → ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    volterraConvQuad K₁ K₂ x t = volterraConvLinear K₁ x t + volterraConvBilinear K₂ x t := by
  rfl

section ConvBasicAPI
@[simp, grind =] theorem volterraConvLinear_zero_time (K₁ : ℝ → ℝ) (x : ℝ → ℝ) :
    volterraConvLinear K₁ x 0 = 0 := by simp [volterraConvLinear_apply]

@[simp, grind =] theorem volterraConvLinear_zero_kernel (x : ℝ → ℝ) (t : ℝ) :
    volterraConvLinear 0 x t = 0 := by simp [volterraConvLinear_apply]

@[simp, grind =] theorem volterraConvLinear_zero_input (K₁ : ℝ → ℝ) (t : ℝ) :
    volterraConvLinear K₁ 0 t = 0 := by simp [volterraConvLinear_apply]

@[simp, grind =] theorem volterraConvLinear_smul_kernel (c : ℝ) (K₁ : ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    volterraConvLinear (c • K₁) x t = c * volterraConvLinear K₁ x t := by
  simp only [volterraConvLinear_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
    intervalIntegral.integral_const_mul]

theorem volterraConvLinear_mul_kernel (c : ℝ) (K₁ : ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    volterraConvLinear (fun s ↦ c * K₁ s) x t = c * volterraConvLinear K₁ x t :=
  volterraConvLinear_smul_kernel c K₁ x t

@[simp, grind =] theorem volterraConvLinear_neg_kernel (K₁ : ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    volterraConvLinear (-K₁) x t = -volterraConvLinear K₁ x t := by
  simpa [neg_one_smul] using volterraConvLinear_smul_kernel (-1) K₁ x t

theorem volterraConvLinear_smul_input (c : ℝ) (K₁ : ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    volterraConvLinear K₁ (fun s ↦ c * x s) t = c * volterraConvLinear K₁ x t := by
  rw [volterraConvLinear_apply, volterraConvLinear_apply,
    show (fun s ↦ K₁ s * (c * x (t - s))) = fun s ↦ c * (K₁ s * x (t - s)) from
      funext fun _ ↦ by ring, intervalIntegral.integral_const_mul]

@[simp, grind =] theorem volterraConvBilinear_zero_time (K₂ : ℝ → ℝ → ℝ) (x : ℝ → ℝ) :
    volterraConvBilinear K₂ x 0 = 0 := by simp [volterraConvBilinear_apply]

@[simp, grind =] theorem volterraConvBilinear_zero_kernel (x : ℝ → ℝ) (t : ℝ) :
    volterraConvBilinear 0 x t = 0 := by simp [volterraConvBilinear_apply]

@[simp, grind =] theorem volterraConvBilinear_zero_input (K₂ : ℝ → ℝ → ℝ) (t : ℝ) :
    volterraConvBilinear K₂ 0 t = 0 := by simp [volterraConvBilinear_apply]

@[simp, grind =] theorem volterraConvBilinear_smul_kernel (c : ℝ) (K₂ : ℝ → ℝ → ℝ)
    (x : ℝ → ℝ) (t : ℝ) : volterraConvBilinear (c • K₂) x t = c * volterraConvBilinear K₂ x t := by
  simp only [volterraConvBilinear_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
    intervalIntegral.integral_const_mul]

theorem volterraConvBilinear_mul_kernel (c : ℝ) (K₂ : ℝ → ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    volterraConvBilinear (fun s₁ s₂ ↦ c * K₂ s₁ s₂) x t = c * volterraConvBilinear K₂ x t :=
  volterraConvBilinear_smul_kernel c K₂ x t

@[simp, grind =] theorem volterraConvBilinear_neg_kernel (K₂ : ℝ → ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    volterraConvBilinear (-K₂) x t = -volterraConvBilinear K₂ x t := by
  simpa [neg_one_smul] using volterraConvBilinear_smul_kernel (-1) K₂ x t

theorem volterraConvBilinear_smul_input (c : ℝ) (K₂ : ℝ → ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    volterraConvBilinear K₂ (fun s ↦ c * x s) t = c ^ 2 * volterraConvBilinear K₂ x t := by
  rw [volterraConvBilinear_apply, volterraConvBilinear_apply]
  have hmul : ∀ s₁, (fun s₂ ↦ K₂ s₁ s₂ * (c * x (t - s₁)) * (c * x (t - s₂))) =
      fun s₂ ↦ c ^ 2 * (K₂ s₁ s₂ * x (t - s₁) * x (t - s₂)) := fun _ ↦ funext fun _ ↦ by ring
  simp_rw [hmul, intervalIntegral.integral_const_mul]

@[simp, grind =] theorem volterraConvQuad_zero_time (K₁ : ℝ → ℝ) (K₂ : ℝ → ℝ → ℝ) (x : ℝ → ℝ) :
    volterraConvQuad K₁ K₂ x 0 = 0 := by simp [volterraConvQuad_apply]

@[simp, grind =] theorem volterraConvQuad_zero_kernel (x : ℝ → ℝ) (t : ℝ) :
    volterraConvQuad 0 0 x t = 0 := by simp [volterraConvQuad_apply]

@[simp, grind =] theorem volterraConvQuad_zero_input (K₁ : ℝ → ℝ) (K₂ : ℝ → ℝ → ℝ) (t : ℝ) :
    volterraConvQuad K₁ K₂ 0 t = 0 := by simp [volterraConvQuad_apply]

@[simp, grind =] theorem volterraConvQuad_smul_kernel (c : ℝ) (K₁ : ℝ → ℝ) (K₂ : ℝ → ℝ → ℝ)
    (x : ℝ → ℝ) (t : ℝ) :
    volterraConvQuad (c • K₁) (c • K₂) x t = c * volterraConvQuad K₁ K₂ x t := by
  rw [volterraConvQuad_apply, volterraConvQuad_apply, volterraConvLinear_smul_kernel,
    volterraConvBilinear_smul_kernel, mul_add]

@[simp, grind =] theorem volterraConvQuad_neg_kernel (K₁ : ℝ → ℝ) (K₂ : ℝ → ℝ → ℝ)
    (x : ℝ → ℝ) (t : ℝ) : volterraConvQuad (-K₁) (-K₂) x t = -volterraConvQuad K₁ K₂ x t := by
  simpa [neg_one_smul] using volterraConvQuad_smul_kernel (-1) K₁ K₂ x t

/-- Degree-`1` bridge from `stationaryVolterraTerm 1` to `volterraConvLinear`. -/
theorem stationaryVolterraTerm_one_eq_volterraConvLinear (K : (Fin 1 → ℝ) → ℝ)
    (x : ℝ → ℝ) (t : ℝ) : stationaryVolterraTerm 1 K x t =
      volterraConvLinear (fun s ↦ K (Fin.cons s Fin.elim0)) x t := by rfl

/-- Inverse degree-`1` bridge expressing `volterraConvLinear` as `stationaryVolterraTerm 1`. -/
theorem volterraConvLinear_eq_stationaryVolterraTerm_one (K₁ : ℝ → ℝ) (x : ℝ → ℝ) (t : ℝ) :
    volterraConvLinear K₁ x t = stationaryVolterraTerm 1 (fun u ↦ K₁ (u 0)) x t := by rfl

/-- Degree-`2` bridge from `stationaryVolterraTerm 2` to `volterraConvBilinear`. -/
theorem stationaryVolterraTerm_two_eq_volterraConvBilinear (K : (Fin 2 → ℝ) → ℝ)
    (x : ℝ → ℝ) (t : ℝ) : stationaryVolterraTerm 2 K x t =
      volterraConvBilinear (fun s₁ s₂ ↦ K (Fin.cons s₁ (Fin.cons s₂ Fin.elim0))) x t := by
  simp only [stationaryVolterraTerm_succ, stationaryVolterraTerm_zero, volterraConvBilinear_apply]
  congr 1; ext s₁; rw [← intervalIntegral.integral_mul_const]; congr 1; ext s₂; ring

/-- Inverse degree-`2` bridge expressing `volterraConvBilinear` as `stationaryVolterraTerm 2`. -/
theorem volterraConvBilinear_eq_stationaryVolterraTerm_two (K₂ : ℝ → ℝ → ℝ)
    (x : ℝ → ℝ) (t : ℝ) :
    volterraConvBilinear K₂ x t = stationaryVolterraTerm 2 (fun u ↦ K₂ (u 0) (u 1)) x t := by
  rw [stationaryVolterraTerm_two_eq_volterraConvBilinear]; rfl

/-- Second-order partial-sum bridge: `stationaryVolterraPartial 2` equals `volterraConvQuad`. -/
theorem stationaryVolterraPartial_two_eq_volterraConvQuad (K : ∀ n, (Fin n → ℝ) → ℝ)
    (x : ℝ → ℝ) (t : ℝ) : stationaryVolterraPartial 2 K x t =
      volterraConvQuad (fun s ↦ K 1 (Fin.cons s Fin.elim0))
        (fun s₁ s₂ ↦ K 2 (Fin.cons s₁ (Fin.cons s₂ Fin.elim0))) x t := by
  rw [stationaryVolterraPartial_succ 1, stationaryVolterraPartial_succ 0,
    stationaryVolterraPartial_zero, zero_add, stationaryVolterraTerm_one_eq_volterraConvLinear,
    stationaryVolterraTerm_two_eq_volterraConvBilinear, volterraConvQuad_apply]
end ConvBasicAPI

/-! ### 4. Continuity, Kernel Linearity, Separable Factorization, and Symmetrization -/

section ContinuityAndLinearity
/-- For continuous `K₁` and continuous `x`, `volterraConvLinear K₁ x` is continuous on `ℝ`. -/
theorem continuous_volterraConvLinear {K₁ x : ℝ → ℝ} (hK₁ : Continuous K₁) (hx : Continuous x) :
    Continuous (volterraConvLinear K₁ x) := by
  rw [volterraConvLinear_def]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    ((hK₁.comp continuous_snd).mul (hx.comp (continuous_fst.sub continuous_snd))) continuous_id

private lemma continuous_inner_volterraConvBilinear {K₂ : ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hK₂ : Continuous K₂.uncurry) (hx : Continuous x) :
    Continuous (fun p : ℝ × ℝ ↦ ∫ s₂ in 0..p.1, K₂ p.2 s₂ * x (p.1 - p.2) * x (p.1 - s₂)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (((hK₂.comp (continuous_fst.snd.prodMk continuous_snd)).mul
      (hx.comp (continuous_fst.fst.sub continuous_fst.snd))).mul
      (hx.comp (continuous_fst.fst.sub continuous_snd))) continuous_fst

/-- For jointly continuous `K₂` and continuous `x`, `volterraConvBilinear K₂ x` is continuous on
`ℝ`. -/
theorem continuous_volterraConvBilinear {K₂ : ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hK₂ : Continuous K₂.uncurry) (hx : Continuous x) :
    Continuous (volterraConvBilinear K₂ x) := by
  rw [volterraConvBilinear_def]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (continuous_inner_volterraConvBilinear hK₂ hx) continuous_id

/-- For continuous `K₁`, jointly continuous `K₂`, and continuous `x`, `volterraConvQuad K₁ K₂ x` is
continuous on `ℝ`. -/
theorem continuous_volterraConvQuad {K₁ : ℝ → ℝ} {K₂ : ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hK₁ : Continuous K₁) (hK₂ : Continuous K₂.uncurry) (hx : Continuous x) :
    Continuous (volterraConvQuad K₁ K₂ x) :=
  (continuous_volterraConvLinear hK₁ hx).add (continuous_volterraConvBilinear hK₂ hx)

/-- Additivity of `volterraConvLinear` in continuous kernels. -/
theorem volterraConvLinear_add_kernel {K₁ K₁' x : ℝ → ℝ} (hK₁ : Continuous K₁)
    (hK₁' : Continuous K₁') (hx : Continuous x) (t : ℝ) :
    volterraConvLinear (K₁ + K₁') x t =
      volterraConvLinear K₁ x t + volterraConvLinear K₁' x t := by
  have hc1 : Continuous (fun s ↦ K₁ s * x (t - s)) := by fun_prop
  have hc2 : Continuous (fun s ↦ K₁' s * x (t - s)) := by fun_prop
  rw [volterraConvLinear_apply, volterraConvLinear_apply, volterraConvLinear_apply,
    show (fun s ↦ (K₁ + K₁') s * x (t - s)) =
      fun s ↦ K₁ s * x (t - s) + K₁' s * x (t - s) from funext fun _ ↦ add_mul _ _ _,
    intervalIntegral.integral_add (hc1.intervalIntegrable 0 t) (hc2.intervalIntegrable 0 t)]

/-- Subtractivity of `volterraConvLinear` in continuous kernels. -/
theorem volterraConvLinear_sub_kernel {K₁ K₁' x : ℝ → ℝ} (hK₁ : Continuous K₁)
    (hK₁' : Continuous K₁') (hx : Continuous x) (t : ℝ) :
    volterraConvLinear (K₁ - K₁') x t =
      volterraConvLinear K₁ x t - volterraConvLinear K₁' x t := by
  rw [sub_eq_add_neg, volterraConvLinear_add_kernel hK₁ hK₁'.neg hx,
    volterraConvLinear_neg_kernel, sub_eq_add_neg]

/-- Finite-sum linearity of `volterraConvLinear` in the kernel argument. -/
theorem volterraConvLinear_sum_kernel {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) {x : ℝ → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) (hx : Continuous x) (t : ℝ) :
    volterraConvLinear (fun u ↦ ∑ i ∈ s, f i u) x t = ∑ i ∈ s, volterraConvLinear (f i) x t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact volterraConvLinear_zero_kernel x t
  | insert a s' ha ih =>
    have hs'_cont : ∀ i ∈ s', Continuous (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [show (fun u ↦ f a u + ∑ i ∈ s', f i u) = f a + fun u ↦ ∑ i ∈ s', f i u from rfl,
      volterraConvLinear_add_kernel (hf a (Finset.mem_insert_self a s'))
        (continuous_sum_finset s' hs'_cont) hx, ih hs'_cont]

/-- Additivity of `volterraConvBilinear` in jointly continuous kernels. -/
theorem volterraConvBilinear_add_kernel {K₂ K₂' : ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hK₂ : Continuous K₂.uncurry) (hK₂' : Continuous K₂'.uncurry) (hx : Continuous x) (t : ℝ) :
    volterraConvBilinear (K₂ + K₂') x t =
      volterraConvBilinear K₂ x t + volterraConvBilinear K₂' x t := by
  rw [volterraConvBilinear_apply, volterraConvBilinear_apply, volterraConvBilinear_apply]
  have hinner : ∀ s₁, (∫ s₂ in 0..t, (K₂ + K₂') s₁ s₂ * x (t - s₁) * x (t - s₂)) =
      (∫ s₂ in 0..t, K₂ s₁ s₂ * x (t - s₁) * x (t - s₂)) +
        ∫ s₂ in 0..t, K₂' s₁ s₂ * x (t - s₁) * x (t - s₂) := fun s₁ ↦ by
    have hc1 : Continuous (fun s₂ ↦ K₂ s₁ s₂ * x (t - s₁) * x (t - s₂)) :=
      ((hK₂.comp (continuous_const.prodMk continuous_id)).mul continuous_const).mul
        (hx.comp (continuous_const.sub continuous_id))
    have hc2 : Continuous (fun s₂ ↦ K₂' s₁ s₂ * x (t - s₁) * x (t - s₂)) :=
      ((hK₂'.comp (continuous_const.prodMk continuous_id)).mul continuous_const).mul
        (hx.comp (continuous_const.sub continuous_id))
    rw [show (fun s₂ ↦ (K₂ + K₂') s₁ s₂ * x (t - s₁) * x (t - s₂)) =
        fun s₂ ↦ K₂ s₁ s₂ * x (t - s₁) * x (t - s₂) +
          K₂' s₁ s₂ * x (t - s₁) * x (t - s₂) from funext fun _ ↦ by simp [Pi.add_apply]; ring,
      intervalIntegral.integral_add (hc1.intervalIntegrable 0 t) (hc2.intervalIntegrable 0 t)]
  simp_rw [hinner]
  have ho1 : Continuous (fun s₁ ↦ ∫ s₂ in 0..t, K₂ s₁ s₂ * x (t - s₁) * x (t - s₂)) :=
    (continuous_inner_volterraConvBilinear hK₂ hx).comp (continuous_const.prodMk continuous_id)
  have ho2 : Continuous (fun s₁ ↦ ∫ s₂ in 0..t, K₂' s₁ s₂ * x (t - s₁) * x (t - s₂)) :=
    (continuous_inner_volterraConvBilinear hK₂' hx).comp (continuous_const.prodMk continuous_id)
  exact intervalIntegral.integral_add (ho1.intervalIntegrable 0 t) (ho2.intervalIntegrable 0 t)

/-- Subtractivity of `volterraConvBilinear` in jointly continuous kernels. -/
theorem volterraConvBilinear_sub_kernel {K₂ K₂' : ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hK₂ : Continuous K₂.uncurry) (hK₂' : Continuous K₂'.uncurry) (hx : Continuous x) (t : ℝ) :
    volterraConvBilinear (K₂ - K₂') x t =
      volterraConvBilinear K₂ x t - volterraConvBilinear K₂' x t := by
  have hneg : Continuous (-K₂').uncurry := hK₂'.neg
  rw [sub_eq_add_neg, volterraConvBilinear_add_kernel hK₂ hneg hx,
    volterraConvBilinear_neg_kernel, sub_eq_add_neg]

/-- Finite-sum linearity of `volterraConvBilinear` in the kernel argument. -/
theorem volterraConvBilinear_sum_kernel {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℝ → ℝ)
    {x : ℝ → ℝ} (hF : ∀ i ∈ s, Continuous (F i).uncurry) (hx : Continuous x) (t : ℝ) :
    volterraConvBilinear (fun s₁ s₂ ↦ ∑ i ∈ s, F i s₁ s₂) x t =
      ∑ i ∈ s, volterraConvBilinear (F i) x t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact volterraConvBilinear_zero_kernel x t
  | insert a s' ha ih =>
    have hs'_cont : ∀ i ∈ s', Continuous (F i).uncurry :=
      fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    have hsum_cont : Continuous (fun s₁ s₂ ↦ ∑ i ∈ s', F i s₁ s₂).uncurry :=
      continuous_sum_finset s' hs'_cont
    simp_rw [Finset.sum_insert ha]
    rw [show (fun s₁ s₂ ↦ F a s₁ s₂ + ∑ i ∈ s', F i s₁ s₂) =
        F a + fun s₁ s₂ ↦ ∑ i ∈ s', F i s₁ s₂ from rfl,
      volterraConvBilinear_add_kernel (hF a (Finset.mem_insert_self a s')) hsum_cont hx,
      ih hs'_cont]

/-- Additivity of `volterraConvQuad` in continuous kernels. -/
theorem volterraConvQuad_add_kernel {K₁ K₁' : ℝ → ℝ} {K₂ K₂' : ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hK₁ : Continuous K₁) (hK₁' : Continuous K₁') (hK₂ : Continuous K₂.uncurry)
    (hK₂' : Continuous K₂'.uncurry) (hx : Continuous x) (t : ℝ) :
    volterraConvQuad (K₁ + K₁') (K₂ + K₂') x t =
      volterraConvQuad K₁ K₂ x t + volterraConvQuad K₁' K₂' x t := by
  rw [volterraConvQuad_apply, volterraConvQuad_apply, volterraConvQuad_apply,
    volterraConvLinear_add_kernel hK₁ hK₁' hx, volterraConvBilinear_add_kernel hK₂ hK₂' hx]; ring

/-- Subtractivity of `volterraConvQuad` in continuous kernels. -/
theorem volterraConvQuad_sub_kernel {K₁ K₁' : ℝ → ℝ} {K₂ K₂' : ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hK₁ : Continuous K₁) (hK₁' : Continuous K₁') (hK₂ : Continuous K₂.uncurry)
    (hK₂' : Continuous K₂'.uncurry) (hx : Continuous x) (t : ℝ) :
    volterraConvQuad (K₁ - K₁') (K₂ - K₂') x t =
      volterraConvQuad K₁ K₂ x t - volterraConvQuad K₁' K₂' x t := by
  rw [volterraConvQuad_apply, volterraConvQuad_apply, volterraConvQuad_apply,
    volterraConvLinear_sub_kernel hK₁ hK₁' hx, volterraConvBilinear_sub_kernel hK₂ hK₂' hx]; ring

/-- Separable product-kernel factorization: for `(s₁, s₂) ↦ f s₁ * g s₂`, `volterraConvBilinear`
factors into `volterraConvLinear f x t * volterraConvLinear g x t`. -/
theorem volterraConvBilinear_mul_eq (f g x : ℝ → ℝ) (t : ℝ) :
    volterraConvBilinear (fun s₁ s₂ ↦ f s₁ * g s₂) x t =
      volterraConvLinear f x t * volterraConvLinear g x t := by
  rw [volterraConvBilinear_apply, volterraConvLinear_apply, volterraConvLinear_apply]
  have hinner : ∀ s₁, (∫ s₂ in 0..t, f s₁ * g s₂ * x (t - s₁) * x (t - s₂)) =
      (f s₁ * x (t - s₁)) * ∫ s₂ in 0..t, g s₂ * x (t - s₂) := fun s₁ ↦ by
    rw [show (fun s₂ ↦ f s₁ * g s₂ * x (t - s₁) * x (t - s₂)) =
        fun s₂ ↦ (f s₁ * x (t - s₁)) * (g s₂ * x (t - s₂)) from funext fun _ ↦ by ring,
      intervalIntegral.integral_const_mul]
  simp_rw [hinner, intervalIntegral.integral_mul_const]

/-- Finite tensor-product expansion for `volterraConvBilinear`. -/
theorem volterraConvBilinear_sum_mul_eq {ι κ : Type*} (I : Finset ι) (J : Finset κ)
    (C : ι → κ → ℝ) (f : ι → ℝ → ℝ) (g : κ → ℝ → ℝ) {x : ℝ → ℝ}
    (hf : ∀ i ∈ I, Continuous (f i)) (hg : ∀ j ∈ J, Continuous (g j))
    (hx : Continuous x) (t : ℝ) :
    volterraConvBilinear (fun s₁ s₂ ↦ ∑ i ∈ I, ∑ j ∈ J, C i j * f i s₁ * g j s₂) x t =
      ∑ i ∈ I, ∑ j ∈ J, C i j * volterraConvLinear (f i) x t * volterraConvLinear (g j) x t := by
  have hrow : ∀ i ∈ I, Continuous (fun s₁ s₂ ↦ ∑ j ∈ J, C i j * f i s₁ * g j s₂).uncurry :=
    fun i hi ↦ continuous_sum_finset J fun j hj ↦
      (continuous_const.mul ((hf i hi).comp continuous_fst)).mul ((hg j hj).comp continuous_snd)
  rw [volterraConvBilinear_sum_kernel I (fun i s₁ s₂ ↦ ∑ j ∈ J, C i j * f i s₁ * g j s₂) hrow hx]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hterm : ∀ j ∈ J, Continuous (fun s₁ s₂ ↦ C i j * f i s₁ * g j s₂).uncurry := fun j hj ↦
    (continuous_const.mul ((hf i hi).comp continuous_fst)).mul ((hg j hj).comp continuous_snd)
  rw [volterraConvBilinear_sum_kernel J (fun j s₁ s₂ ↦ C i j * f i s₁ * g j s₂) hterm hx]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show (fun s₁ s₂ ↦ C i j * f i s₁ * g j s₂) =
      fun s₁ s₂ ↦ C i j * (f i s₁ * g j s₂) from funext fun _ ↦ funext fun _ ↦ mul_assoc _ _ _,
    volterraConvBilinear_mul_kernel, volterraConvBilinear_mul_eq, mul_assoc]

/-- Symmetrization `(K₂ s₁ s₂ + K₂ s₂ s₁) / 2` of a bivariate Volterra kernel. -/
noncomputable def symmetrizeKernel (K₂ : ℝ → ℝ → ℝ) (s₁ s₂ : ℝ) : ℝ :=
  (K₂ s₁ s₂ + K₂ s₂ s₁) / 2

theorem symmetrizeKernel_def (K₂ : ℝ → ℝ → ℝ) :
    symmetrizeKernel K₂ = fun s₁ s₂ ↦ (K₂ s₁ s₂ + K₂ s₂ s₁) / 2 := by rfl

@[simp, grind =] theorem symmetrizeKernel_apply (K₂ : ℝ → ℝ → ℝ) (s₁ s₂ : ℝ) :
    symmetrizeKernel K₂ s₁ s₂ = (K₂ s₁ s₂ + K₂ s₂ s₁) / 2 := by rfl

/-- `symmetrizeKernel K₂` is symmetric in its two arguments. -/
theorem symmetrizeKernel_comm (K₂ : ℝ → ℝ → ℝ) (s₁ s₂ : ℝ) :
    symmetrizeKernel K₂ s₁ s₂ = symmetrizeKernel K₂ s₂ s₁ := by
  simp only [symmetrizeKernel_apply, add_comm]

/-- A symmetric bivariate kernel is fixed by `symmetrizeKernel`. -/
theorem symmetrizeKernel_eq_self {K₂ : ℝ → ℝ → ℝ} (hK : ∀ s₁ s₂, K₂ s₁ s₂ = K₂ s₂ s₁) :
    symmetrizeKernel K₂ = K₂ := by ext s₁ s₂; rw [symmetrizeKernel_apply, hK s₂ s₁]; ring

@[simp, grind =] theorem symmetrizeKernel_idem (K₂ : ℝ → ℝ → ℝ) :
    symmetrizeKernel (symmetrizeKernel K₂) = symmetrizeKernel K₂ :=
  symmetrizeKernel_eq_self (symmetrizeKernel_comm K₂)

/-- Joint continuity of `K₂` implies joint continuity of `symmetrizeKernel K₂`. -/
theorem continuous_uncurry_symmetrizeKernel {K₂ : ℝ → ℝ → ℝ} (hK₂ : Continuous K₂.uncurry) :
    Continuous (symmetrizeKernel K₂).uncurry := (hK₂.add (hK₂.comp continuous_swap)).div_const 2

/-- Fubini transpose invariance of `volterraConvBilinear` for jointly continuous `K₂` and
continuous `x`. -/
theorem volterraConvBilinear_swap {K₂ : ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hK₂ : Continuous K₂.uncurry) (hx : Continuous x) (t : ℝ) :
    volterraConvBilinear (fun s₁ s₂ ↦ K₂ s₂ s₁) x t = volterraConvBilinear K₂ x t := by
  rw [volterraConvBilinear_apply, volterraConvBilinear_apply]
  let F : ℝ → ℝ → ℝ := fun s₁ s₂ ↦ K₂ s₂ s₁ * x (t - s₁) * x (t - s₂)
  have hF_cont : Continuous F.uncurry :=
    ((hK₂.comp continuous_swap).mul (hx.comp (continuous_const.sub continuous_fst))).mul
      (hx.comp (continuous_const.sub continuous_snd))
  have hF_int : IntegrableOn F.uncurry (uIoc 0 t ×ˢ uIoc 0 t) :=
    (hF_cont.continuousOn.integrableOn_compact
      (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [show (∫ s₁ in 0..t, ∫ s₂ in 0..t, K₂ s₂ s₁ * x (t - s₁) * x (t - s₂)) =
      ∫ s₁ in 0..t, ∫ s₂ in 0..t, F s₁ s₂ from rfl,
    intervalIntegral_intervalIntegral_swap hF_int]
  congr 1; ext s₂; congr 1; ext s₁; dsimp only [F]; ring

/-- Kernel symmetrization invariance of `volterraConvBilinear`. -/
theorem volterraConvBilinear_symmetrizeKernel {K₂ : ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hK₂ : Continuous K₂.uncurry) (hx : Continuous x) (t : ℝ) :
    volterraConvBilinear (symmetrizeKernel K₂) x t = volterraConvBilinear K₂ x t := by
  have heq : symmetrizeKernel K₂ = (2⁻¹ : ℝ) • (K₂ + fun s₁ s₂ ↦ K₂ s₂ s₁) := by
    ext s₁ s₂; simp only [symmetrizeKernel_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  have hswap_cont : Continuous (fun s₁ s₂ ↦ K₂ s₂ s₁).uncurry := hK₂.comp continuous_swap
  rw [heq, volterraConvBilinear_smul_kernel, volterraConvBilinear_add_kernel hK₂ hswap_cont hx,
    volterraConvBilinear_swap hK₂ hx]; ring

/-- Kernel symmetrization invariance of `volterraConvQuad`. -/
theorem volterraConvQuad_symmetrizeKernel (K₁ : ℝ → ℝ) {K₂ : ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hK₂ : Continuous K₂.uncurry) (hx : Continuous x) (t : ℝ) :
    volterraConvQuad K₁ (symmetrizeKernel K₂) x t = volterraConvQuad K₁ K₂ x t := by
  rw [volterraConvQuad_apply, volterraConvQuad_apply, volterraConvBilinear_symmetrizeKernel hK₂ hx]

/-- Every jointly continuous skew-symmetric kernel is annihilated by `volterraConvBilinear`. -/
theorem volterraConvBilinear_eq_zero_of_skew {S : ℝ → ℝ → ℝ} {x : ℝ → ℝ}
    (hS_cont : Continuous S.uncurry) (hx : Continuous x) (hS : ∀ s₁ s₂, S s₂ s₁ = -S s₁ s₂)
    (t : ℝ) : volterraConvBilinear S x t = 0 := by
  rw [← volterraConvBilinear_symmetrizeKernel hS_cont hx]
  have hzero : symmetrizeKernel S = 0 := by ext s₁ s₂; simp [symmetrizeKernel_apply, hS s₁ s₂]
  simp [hzero]
end ContinuityAndLinearity

/-! ### 5. Uniform Residual Norm and Quantitative Perturbation Bounds -/

/-- Uniform residual norm `sup_{t ∈ [0, T]} |y t - volterraConvQuad K₁ K₂ x t|` on `[0, T]`. -/
noncomputable def volterraQuadSupResidual (T : ℝ) (x y K₁ : ℝ → ℝ) (K₂ : ℝ → ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ |y t - volterraConvQuad K₁ K₂ x t|) '' Icc 0 T)

theorem volterraQuadSupResidual_def (T : ℝ) (x y K₁ : ℝ → ℝ) (K₂ : ℝ → ℝ → ℝ) :
    volterraQuadSupResidual T x y K₁ K₂ =
      sSup ((fun t ↦ |y t - volterraConvQuad K₁ K₂ x t|) '' Icc 0 T) := by rfl

section ResidualProperties
@[simp, grind =] theorem volterraQuadSupResidual_self (T : ℝ) (x K₁ : ℝ → ℝ) (K₂ : ℝ → ℝ → ℝ) :
    volterraQuadSupResidual T x (volterraConvQuad K₁ K₂ x) K₁ K₂ = 0 := by
  rw [volterraQuadSupResidual_def]
  rcases lt_or_ge T 0 with hT | hT
  · simp [Icc_eq_empty (not_le.mpr hT)]
  · simp [nonempty_Icc.mpr hT]

/-- Symmetrizing a jointly continuous second-order kernel preserves `volterraQuadSupResidual`. -/
theorem volterraQuadSupResidual_symmetrizeKernel (T : ℝ) {x : ℝ → ℝ} (y K₁ : ℝ → ℝ)
    {K₂ : ℝ → ℝ → ℝ} (hK₂ : Continuous K₂.uncurry) (hx : Continuous x) :
    volterraQuadSupResidual T x y K₁ (symmetrizeKernel K₂) =
      volterraQuadSupResidual T x y K₁ K₂ := by
  simp only [volterraQuadSupResidual_def, volterraConvQuad_symmetrizeKernel K₁ hK₂ hx]

/-- `volterraQuadSupResidual` is always nonnegative. -/
theorem volterraQuadSupResidual_nonneg (T : ℝ) (x y K₁ : ℝ → ℝ) (K₂ : ℝ → ℝ → ℝ) :
    0 ≤ volterraQuadSupResidual T x y K₁ K₂ := by
  rw [volterraQuadSupResidual_def]; exact Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _

private lemma continuous_volterraQuadResidualProfile {x y K₁ : ℝ → ℝ} {K₂ : ℝ → ℝ → ℝ}
    (hx : Continuous x) (hy : Continuous y) (hK₁ : Continuous K₁) (hK₂ : Continuous K₂.uncurry) :
    Continuous (fun t ↦ |y t - volterraConvQuad K₁ K₂ x t|) :=
  (hy.sub (continuous_volterraConvQuad hK₁ hK₂ hx)).abs

/-- For `0 ≤ T` and continuous data, `volterraQuadSupResidual` is the greatest element of the
residual image on `[0, T]`. -/
theorem isGreatest_volterraQuadSupResidual {T : ℝ} (hT : 0 ≤ T) {x y K₁ : ℝ → ℝ}
    {K₂ : ℝ → ℝ → ℝ} (hx : Continuous x) (hy : Continuous y) (hK₁ : Continuous K₁)
    (hK₂ : Continuous K₂.uncurry) :
    IsGreatest ((fun t ↦ |y t - volterraConvQuad K₁ K₂ x t|) '' Icc 0 T)
      (volterraQuadSupResidual T x y K₁ K₂) := by
  have hcomp :=
    (isCompact_Icc (a := 0) (b := T)).image (continuous_volterraQuadResidualProfile hx hy hK₁ hK₂)
  exact ⟨hcomp.sSup_mem ((nonempty_Icc.mpr hT).image _), fun _ ha ↦ le_csSup hcomp.bddAbove ha⟩

/-- For `0 ≤ T` and continuous data, the residual supremum is attained at some `t₀ ∈ [0, T]`. -/
theorem exists_mem_Icc_eq_volterraQuadSupResidual {T : ℝ} (hT : 0 ≤ T) {x y K₁ : ℝ → ℝ}
    {K₂ : ℝ → ℝ → ℝ} (hx : Continuous x) (hy : Continuous y) (hK₁ : Continuous K₁)
    (hK₂ : Continuous K₂.uncurry) :
    ∃ t₀ ∈ Icc 0 T,
      |y t₀ - volterraConvQuad K₁ K₂ x t₀| = volterraQuadSupResidual T x y K₁ K₂ :=
  (isGreatest_volterraQuadSupResidual hT hx hy hK₁ hK₂).1

/-- Pointwise residual upper bound on `[0, T]` whenever the residual image is bounded above. -/
theorem le_volterraQuadSupResidual_of_mem_Icc {T t : ℝ} {x y K₁ : ℝ → ℝ} {K₂ : ℝ → ℝ → ℝ}
    (hbdd : BddAbove ((fun s ↦ |y s - volterraConvQuad K₁ K₂ x s|) '' Icc 0 T))
    (ht : t ∈ Icc 0 T) :
    |y t - volterraConvQuad K₁ K₂ x t| ≤ volterraQuadSupResidual T x y K₁ K₂ :=
  le_csSup hbdd (mem_image_of_mem _ ht)

/-- Pointwise residual upper bound on `[0, T]` for continuous data. -/
theorem abs_sub_volterraConvQuad_le_volterraQuadSupResidual {T t : ℝ} {x y K₁ : ℝ → ℝ}
    {K₂ : ℝ → ℝ → ℝ} (hx : Continuous x) (hy : Continuous y) (hK₁ : Continuous K₁)
    (hK₂ : Continuous K₂.uncurry) (ht : t ∈ Icc 0 T) :
    |y t - volterraConvQuad K₁ K₂ x t| ≤ volterraQuadSupResidual T x y K₁ K₂ :=
  le_volterraQuadSupResidual_of_mem_Icc
    (isCompact_Icc.image (continuous_volterraQuadResidualProfile hx hy hK₁ hK₂)).bddAbove ht

/-- Initial-value lower bound `|y 0| ≤ volterraQuadSupResidual T x y K₁ K₂` under `BddAbove`. -/
theorem le_volterraQuadSupResidual_at_zero_of_bddAbove {T : ℝ} (hT : 0 ≤ T)
    {x y K₁ : ℝ → ℝ} {K₂ : ℝ → ℝ → ℝ}
    (hbdd : BddAbove ((fun s ↦ |y s - volterraConvQuad K₁ K₂ x s|) '' Icc 0 T)) :
    |y 0| ≤ volterraQuadSupResidual T x y K₁ K₂ := by
  simpa using le_volterraQuadSupResidual_of_mem_Icc hbdd ⟨le_rfl, hT⟩

/-- Initial-value lower bound `|y 0| ≤ volterraQuadSupResidual T x y K₁ K₂` for continuous data. -/
theorem le_volterraQuadSupResidual_at_zero {T : ℝ} (hT : 0 ≤ T) {x y K₁ : ℝ → ℝ}
    {K₂ : ℝ → ℝ → ℝ} (hx : Continuous x) (hy : Continuous y) (hK₁ : Continuous K₁)
    (hK₂ : Continuous K₂.uncurry) : |y 0| ≤ volterraQuadSupResidual T x y K₁ K₂ :=
  le_volterraQuadSupResidual_at_zero_of_bddAbove hT
    (isCompact_Icc.image (continuous_volterraQuadResidualProfile hx hy hK₁ hK₂)).bddAbove

/-- Upper-bound characterization of `volterraQuadSupResidual` on `[0, T]`. -/
theorem volterraQuadSupResidual_le_iff {T M : ℝ} (hT : 0 ≤ T) {x y K₁ : ℝ → ℝ}
    {K₂ : ℝ → ℝ → ℝ} (hx : Continuous x) (hy : Continuous y) (hK₁ : Continuous K₁)
    (hK₂ : Continuous K₂.uncurry) : volterraQuadSupResidual T x y K₁ K₂ ≤ M ↔
      ∀ t ∈ Icc 0 T, |y t - volterraConvQuad K₁ K₂ x t| ≤ M :=
  ⟨fun hle _ ht ↦ (abs_sub_volterraConvQuad_le_volterraQuadSupResidual hx hy hK₁ hK₂ ht).trans hle,
    fun hpt ↦ csSup_le ((nonempty_Icc.mpr hT).image _) fun _ ⟨t, ht, h⟩ ↦ h ▸ hpt t ht⟩

/-- Zero-residual characterization of `volterraQuadSupResidual` on `[0, T]`. -/
theorem volterraQuadSupResidual_eq_zero_iff {T : ℝ} (hT : 0 ≤ T) {x y K₁ : ℝ → ℝ}
    {K₂ : ℝ → ℝ → ℝ} (hx : Continuous x) (hy : Continuous y) (hK₁ : Continuous K₁)
    (hK₂ : Continuous K₂.uncurry) : volterraQuadSupResidual T x y K₁ K₂ = 0 ↔
      ∀ t ∈ Icc 0 T, y t = volterraConvQuad K₁ K₂ x t := by
  constructor
  · intro h0 t ht
    exact sub_eq_zero.mp (abs_nonpos_iff.mp
      ((volterraQuadSupResidual_le_iff hT hx hy hK₁ hK₂).mp h0.le t ht))
  · intro hpt
    refine le_antisymm ((volterraQuadSupResidual_le_iff hT hx hy hK₁ hK₂).mpr fun t ht ↦ ?_)
      (volterraQuadSupResidual_nonneg T x y K₁ K₂)
    simp [hpt t ht]
end ResidualProperties

section PerturbationBounds
private lemma abs_sSup_abs_image_sub_le {f g : ℝ → ℝ} {T B : ℝ} (hT : 0 ≤ T)
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ t ∈ Icc 0 T, |f t - g t| ≤ B) :
    |sSup ((fun t ↦ |f t|) '' Icc 0 T) - sSup ((fun t ↦ |g t|) '' Icc 0 T)| ≤ B := by
  have hbdd_f := ((isCompact_Icc (a := 0) (b := T)).image hf.abs).bddAbove
  have hbdd_g := ((isCompact_Icc (a := 0) (b := T)).image hg.abs).bddAbove
  rw [abs_sub_le_iff]
  refine ⟨sub_le_iff_le_add.mpr <| csSup_le ((nonempty_Icc.mpr hT).image _) ?_,
    sub_le_iff_le_add.mpr <| csSup_le ((nonempty_Icc.mpr hT).image _) ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    have h1 : |f t| ≤ |g t| + |f t - g t| :=
      (congrArg abs (by ring : f t = g t + (f t - g t))).trans_le (abs_add_le _ _)
    linarith [le_csSup hbdd_g (mem_image_of_mem (fun s ↦ |g s|) ht), hfg t ht]
  · rintro _ ⟨t, ht, rfl⟩
    have h1 : |g t| ≤ |f t| + |f t - g t| :=
      (congrArg abs (by ring : g t = f t - (f t - g t))).trans_le (abs_sub _ _)
    linarith [le_csSup hbdd_f (mem_image_of_mem (fun s ↦ |f s|) ht), hfg t ht]

/-- Pointwise kernel-perturbation bound for `volterraConvLinear` on `[0, T]`. -/
theorem abs_volterraConvLinear_sub_le {T Mx E₁ t : ℝ} {x K₁ K₁' : ℝ → ℝ}
    (hx : Continuous x) (hK₁ : Continuous K₁) (hK₁' : Continuous K₁')
    (hx_le : ∀ s ∈ Icc 0 T, |x s| ≤ Mx) (hK₁_le : ∀ s ∈ Icc 0 T, |K₁ s - K₁' s| ≤ E₁)
    (ht : t ∈ Icc 0 T) :
    |volterraConvLinear K₁ x t - volterraConvLinear K₁' x t| ≤ T * Mx * E₁ := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hMx0 : 0 ≤ Mx := (abs_nonneg (x 0)).trans (hx_le 0 ⟨le_rfl, hT⟩)
  have hE₁0 : 0 ≤ E₁ := (abs_nonneg (K₁ 0 - K₁' 0)).trans (hK₁_le 0 ⟨le_rfl, hT⟩)
  rw [← volterraConvLinear_sub_kernel hK₁ hK₁' hx, volterraConvLinear_apply]
  have hbound : ‖∫ s in 0..t, (K₁ - K₁') s * x (t - s)‖ ≤ (E₁ * Mx) * |t - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      rw [uIoc_of_le ht.1] at hs; rw [Real.norm_eq_abs, Pi.sub_apply, abs_mul]
      exact mul_le_mul (hK₁_le s ⟨hs.1.le, hs.2.trans ht.2⟩)
        (hx_le (t - s) ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩) (abs_nonneg _) hE₁0
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hbound
  calc |∫ s in 0..t, (K₁ - K₁') s * x (t - s)|
      ≤ E₁ * Mx * t := hbound
    _ ≤ E₁ * Mx * T := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hE₁0 hMx0)
    _ = T * Mx * E₁ := by ring

/-- Pointwise kernel-perturbation bound for `volterraConvBilinear` on `[0, T]`. -/
theorem abs_volterraConvBilinear_sub_le {T Mx E₂ t : ℝ} {x : ℝ → ℝ} {K₂ K₂' : ℝ → ℝ → ℝ}
    (hx : Continuous x) (hK₂ : Continuous K₂.uncurry) (hK₂' : Continuous K₂'.uncurry)
    (hx_le : ∀ s ∈ Icc 0 T, |x s| ≤ Mx)
    (hK₂_le : ∀ s₁ ∈ Icc 0 T, ∀ s₂ ∈ Icc 0 T, |K₂ s₁ s₂ - K₂' s₁ s₂| ≤ E₂)
    (ht : t ∈ Icc 0 T) :
    |volterraConvBilinear K₂ x t - volterraConvBilinear K₂' x t| ≤ T ^ 2 * Mx ^ 2 * E₂ := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hMx0 : 0 ≤ Mx := (abs_nonneg (x 0)).trans (hx_le 0 ⟨le_rfl, hT⟩)
  have hE₂0 : 0 ≤ E₂ :=
    (abs_nonneg (K₂ 0 0 - K₂' 0 0)).trans (hK₂_le 0 ⟨le_rfl, hT⟩ 0 ⟨le_rfl, hT⟩)
  rw [← volterraConvBilinear_sub_kernel hK₂ hK₂' hx, volterraConvBilinear_apply]
  have houter : ‖∫ s₁ in 0..t, ∫ s₂ in 0..t, (K₂ - K₂') s₁ s₂ * x (t - s₁) * x (t - s₂)‖ ≤
      (E₂ * Mx * Mx * t) * |t - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s₁ hs₁ ↦ by
      rw [uIoc_of_le ht.1] at hs₁
      have hinner : ‖∫ s₂ in 0..t, (K₂ - K₂') s₁ s₂ * x (t - s₁) * x (t - s₂)‖ ≤
          (E₂ * Mx * Mx) * |t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s₂ hs₂ ↦ by
          rw [uIoc_of_le ht.1] at hs₂
          rw [Real.norm_eq_abs, Pi.sub_apply, Pi.sub_apply, abs_mul, abs_mul]
          exact mul_le_mul (mul_le_mul
            (hK₂_le s₁ ⟨hs₁.1.le, hs₁.2.trans ht.2⟩ s₂ ⟨hs₂.1.le, hs₂.2.trans ht.2⟩)
            (hx_le (t - s₁) ⟨by linarith [hs₁.2], by linarith [hs₁.1, ht.2]⟩)
            (abs_nonneg _) hE₂0)
            (hx_le (t - s₂) ⟨by linarith [hs₂.2], by linarith [hs₂.1, ht.2]⟩)
            (abs_nonneg _) (mul_nonneg hE₂0 hMx0)
      simpa [sub_zero, abs_of_nonneg ht.1] using hinner
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at houter
  have ht2 : t ^ 2 ≤ T ^ 2 := sq_le_sq' (by linarith [ht.1, hT]) ht.2
  calc |∫ s₁ in 0..t, ∫ s₂ in 0..t, (K₂ - K₂') s₁ s₂ * x (t - s₁) * x (t - s₂)|
      ≤ E₂ * Mx * Mx * t * t := houter
    _ = t ^ 2 * (Mx ^ 2 * E₂) := by ring
    _ ≤ T ^ 2 * (Mx ^ 2 * E₂) := mul_le_mul_of_nonneg_right ht2 (by positivity)
    _ = T ^ 2 * Mx ^ 2 * E₂ := by ring

/-- Pointwise kernel-perturbation Lipschitz bound for `volterraConvQuad` on `[0, T]`. -/
theorem abs_volterraConvQuad_sub_le {T Mx E₁ E₂ t : ℝ} {x K₁ K₁' : ℝ → ℝ}
    {K₂ K₂' : ℝ → ℝ → ℝ} (hx : Continuous x) (hK₁ : Continuous K₁) (hK₁' : Continuous K₁')
    (hK₂ : Continuous K₂.uncurry) (hK₂' : Continuous K₂'.uncurry)
    (hx_le : ∀ s ∈ Icc 0 T, |x s| ≤ Mx) (hK₁_le : ∀ s ∈ Icc 0 T, |K₁ s - K₁' s| ≤ E₁)
    (hK₂_le : ∀ s₁ ∈ Icc 0 T, ∀ s₂ ∈ Icc 0 T, |K₂ s₁ s₂ - K₂' s₁ s₂| ≤ E₂)
    (ht : t ∈ Icc 0 T) :
    |volterraConvQuad K₁ K₂ x t - volterraConvQuad K₁' K₂' x t| ≤
      T * Mx * E₁ + T ^ 2 * Mx ^ 2 * E₂ := by
  rw [show volterraConvQuad K₁ K₂ x t - volterraConvQuad K₁' K₂' x t =
      (volterraConvLinear K₁ x t - volterraConvLinear K₁' x t) +
        (volterraConvBilinear K₂ x t - volterraConvBilinear K₂' x t) by
      simp only [volterraConvQuad_apply]; ring]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_volterraConvLinear_sub_le hx hK₁ hK₁' hx_le hK₁_le ht)
    (abs_volterraConvBilinear_sub_le hx hK₂ hK₂' hx_le hK₂_le ht))

/-- Uniform residual kernel-perturbation Lipschitz bound on `[0, T]`. -/
theorem abs_volterraQuadSupResidual_sub_le {T Mx E₁ E₂ : ℝ} (hT : 0 ≤ T) {x y K₁ K₁' : ℝ → ℝ}
    {K₂ K₂' : ℝ → ℝ → ℝ} (hx : Continuous x) (hy : Continuous y) (hK₁ : Continuous K₁)
    (hK₁' : Continuous K₁') (hK₂ : Continuous K₂.uncurry) (hK₂' : Continuous K₂'.uncurry)
    (hx_le : ∀ s ∈ Icc 0 T, |x s| ≤ Mx) (hK₁_le : ∀ s ∈ Icc 0 T, |K₁ s - K₁' s| ≤ E₁)
    (hK₂_le : ∀ s₁ ∈ Icc 0 T, ∀ s₂ ∈ Icc 0 T, |K₂ s₁ s₂ - K₂' s₁ s₂| ≤ E₂) :
    |volterraQuadSupResidual T x y K₁ K₂ - volterraQuadSupResidual T x y K₁' K₂'| ≤
      T * Mx * E₁ + T ^ 2 * Mx ^ 2 * E₂ := by
  refine abs_sSup_abs_image_sub_le hT (hy.sub (continuous_volterraConvQuad hK₁ hK₂ hx))
    (hy.sub (continuous_volterraConvQuad hK₁' hK₂' hx)) fun t ht ↦ ?_
  rw [show (y t - volterraConvQuad K₁ K₂ x t) - (y t - volterraConvQuad K₁' K₂' x t) =
      -(volterraConvQuad K₁ K₂ x t - volterraConvQuad K₁' K₂' x t) by ring, abs_neg]
  exact abs_volterraConvQuad_sub_le hx hK₁ hK₁' hK₂ hK₂' hx_le hK₁_le hK₂_le ht

/-- Uniform residual bound when `y` equals `volterraConvQuad K₁ K₂ x` on `[0, T]`. -/
theorem volterraQuadSupResidual_le_of_eqOn {T Mx E₁ E₂ : ℝ} (hT : 0 ≤ T) {x y K₁ K₁' : ℝ → ℝ}
    {K₂ K₂' : ℝ → ℝ → ℝ} (hx : Continuous x) (hK₁ : Continuous K₁) (hK₁' : Continuous K₁')
    (hK₂ : Continuous K₂.uncurry) (hK₂' : Continuous K₂'.uncurry)
    (hy_eq : ∀ t ∈ Icc 0 T, y t = volterraConvQuad K₁ K₂ x t)
    (hx_le : ∀ s ∈ Icc 0 T, |x s| ≤ Mx) (hK₁_le : ∀ s ∈ Icc 0 T, |K₁ s - K₁' s| ≤ E₁)
    (hK₂_le : ∀ s₁ ∈ Icc 0 T, ∀ s₂ ∈ Icc 0 T, |K₂ s₁ s₂ - K₂' s₁ s₂| ≤ E₂) :
    volterraQuadSupResidual T x y K₁' K₂' ≤ T * Mx * E₁ + T ^ 2 * Mx ^ 2 * E₂ := by
  refine csSup_le ((nonempty_Icc.mpr hT).image _) ?_
  rintro _ ⟨t, ht, rfl⟩; dsimp only; rw [hy_eq t ht]
  exact abs_volterraConvQuad_sub_le hx hK₁ hK₁' hK₂ hK₂' hx_le hK₁_le hK₂_le ht

/-- Pointwise input-perturbation bound for `volterraConvLinear` on `[0, T]`. -/
theorem abs_volterraConvLinear_sub_input_le {T M₁ δ t : ℝ} {x x' K₁ : ℝ → ℝ}
    (hx : Continuous x) (hx' : Continuous x') (hK₁ : Continuous K₁)
    (hx_diff : ∀ s ∈ Icc 0 T, |x' s - x s| ≤ δ)
    (hK₁_le : ∀ s ∈ Icc 0 T, |K₁ s| ≤ M₁) (ht : t ∈ Icc 0 T) :
    |volterraConvLinear K₁ x' t - volterraConvLinear K₁ x t| ≤ T * M₁ * δ := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hδ0 : 0 ≤ δ := (abs_nonneg (x' 0 - x 0)).trans (hx_diff 0 ⟨le_rfl, hT⟩)
  have hM₁0 : 0 ≤ M₁ := (abs_nonneg (K₁ 0)).trans (hK₁_le 0 ⟨le_rfl, hT⟩)
  have hc1 : Continuous (fun s ↦ K₁ s * x' (t - s)) := by fun_prop
  have hc2 : Continuous (fun s ↦ K₁ s * x (t - s)) := by fun_prop
  rw [volterraConvLinear_apply, volterraConvLinear_apply,
    ← intervalIntegral.integral_sub (hc1.intervalIntegrable 0 t) (hc2.intervalIntegrable 0 t)]
  have hbound : ‖∫ s in 0..t, (K₁ s * x' (t - s) - K₁ s * x (t - s))‖ ≤ (M₁ * δ) * |t - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
      rw [uIoc_of_le ht.1] at hs; rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      exact mul_le_mul (hK₁_le s ⟨hs.1.le, hs.2.trans ht.2⟩)
        (hx_diff (t - s) ⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩) (abs_nonneg _) hM₁0
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hbound
  calc |∫ s in 0..t, (K₁ s * x' (t - s) - K₁ s * x (t - s))|
      ≤ M₁ * δ * t := hbound
    _ ≤ M₁ * δ * T := mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hM₁0 hδ0)
    _ = T * M₁ * δ := by ring

/-- Pointwise input-perturbation bound for `volterraConvBilinear` on `[0, T]`. -/
theorem abs_volterraConvBilinear_sub_input_le {T Mx M₂ δ t : ℝ} {x x' : ℝ → ℝ}
    {K₂ : ℝ → ℝ → ℝ} (hx : Continuous x) (hx' : Continuous x') (hK₂ : Continuous K₂.uncurry)
    (hx_diff : ∀ s ∈ Icc 0 T, |x' s - x s| ≤ δ) (hx_le : ∀ s ∈ Icc 0 T, |x s| ≤ Mx)
    (hK₂_le : ∀ s₁ ∈ Icc 0 T, ∀ s₂ ∈ Icc 0 T, |K₂ s₁ s₂| ≤ M₂) (ht : t ∈ Icc 0 T) :
    |volterraConvBilinear K₂ x' t - volterraConvBilinear K₂ x t| ≤
      T ^ 2 * M₂ * (2 * Mx + δ) * δ := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hδ0 : 0 ≤ δ := (abs_nonneg (x' 0 - x 0)).trans (hx_diff 0 ⟨le_rfl, hT⟩)
  have hMx0 : 0 ≤ Mx := (abs_nonneg (x 0)).trans (hx_le 0 ⟨le_rfl, hT⟩)
  have hM₂0 : 0 ≤ M₂ := (abs_nonneg (K₂ 0 0)).trans (hK₂_le 0 ⟨le_rfl, hT⟩ 0 ⟨le_rfl, hT⟩)
  have hx'_le : ∀ s ∈ Icc 0 T, |x' s| ≤ Mx + δ := fun s hs ↦
    ((congrArg abs (by ring : x' s = x s + (x' s - x s))).trans_le (abs_add_le _ _)).trans
      (add_le_add (hx_le s hs) (hx_diff s hs))
  have ho1 : Continuous (fun s₁ ↦ ∫ s₂ in 0..t, K₂ s₁ s₂ * x' (t - s₁) * x' (t - s₂)) :=
    (continuous_inner_volterraConvBilinear hK₂ hx').comp (continuous_const.prodMk continuous_id)
  have ho2 : Continuous (fun s₁ ↦ ∫ s₂ in 0..t, K₂ s₁ s₂ * x (t - s₁) * x (t - s₂)) :=
    (continuous_inner_volterraConvBilinear hK₂ hx).comp (continuous_const.prodMk continuous_id)
  rw [volterraConvBilinear_apply, volterraConvBilinear_apply,
    ← intervalIntegral.integral_sub (ho1.intervalIntegrable 0 t) (ho2.intervalIntegrable 0 t)]
  have houter : ‖∫ s₁ in 0..t,
      ((∫ s₂ in 0..t, K₂ s₁ s₂ * x' (t - s₁) * x' (t - s₂)) -
        ∫ s₂ in 0..t, K₂ s₁ s₂ * x (t - s₁) * x (t - s₂))‖ ≤
      (M₂ * ((2 * Mx + δ) * δ) * t) * |t - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun s₁ hs₁ ↦ by
      rw [uIoc_of_le ht.1] at hs₁
      have hs₁_mem : s₁ ∈ Icc 0 T := ⟨hs₁.1.le, hs₁.2.trans ht.2⟩
      have hts₁_mem : t - s₁ ∈ Icc 0 T := ⟨by linarith [hs₁.2], by linarith [hs₁.1, ht.2]⟩
      have hi1 : Continuous (fun s₂ ↦ K₂ s₁ s₂ * x' (t - s₁) * x' (t - s₂)) :=
        ((hK₂.comp (continuous_const.prodMk continuous_id)).mul continuous_const).mul
          (hx'.comp (continuous_const.sub continuous_id))
      have hi2 : Continuous (fun s₂ ↦ K₂ s₁ s₂ * x (t - s₁) * x (t - s₂)) :=
        ((hK₂.comp (continuous_const.prodMk continuous_id)).mul continuous_const).mul
          (hx.comp (continuous_const.sub continuous_id))
      rw [← intervalIntegral.integral_sub (hi1.intervalIntegrable 0 t) (hi2.intervalIntegrable 0 t)]
      have hinner : ‖∫ s₂ in 0..t,
          (K₂ s₁ s₂ * x' (t - s₁) * x' (t - s₂) - K₂ s₁ s₂ * x (t - s₁) * x (t - s₂))‖ ≤
          (M₂ * ((2 * Mx + δ) * δ)) * |t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s₂ hs₂ ↦ by
          rw [uIoc_of_le ht.1] at hs₂
          have hts₂_mem : t - s₂ ∈ Icc 0 T := ⟨by linarith [hs₂.2], by linarith [hs₂.1, ht.2]⟩
          rw [Real.norm_eq_abs, show K₂ s₁ s₂ * x' (t - s₁) * x' (t - s₂) -
              K₂ s₁ s₂ * x (t - s₁) * x (t - s₂) =
              K₂ s₁ s₂ * ((x' (t - s₁) - x (t - s₁)) * x' (t - s₂) +
                x (t - s₁) * (x' (t - s₂) - x (t - s₂))) by ring, abs_mul]
          have hprod : |(x' (t - s₁) - x (t - s₁)) * x' (t - s₂) +
              x (t - s₁) * (x' (t - s₂) - x (t - s₂))| ≤ (2 * Mx + δ) * δ :=
            calc |(x' (t - s₁) - x (t - s₁)) * x' (t - s₂) +
                  x (t - s₁) * (x' (t - s₂) - x (t - s₂))|
                ≤ |x' (t - s₁) - x (t - s₁)| * |x' (t - s₂)| +
                    |x (t - s₁)| * |x' (t - s₂) - x (t - s₂)| := by
                    simpa only [abs_mul] using abs_add_le
                      ((x' (t - s₁) - x (t - s₁)) * x' (t - s₂))
                      (x (t - s₁) * (x' (t - s₂) - x (t - s₂)))
              _ ≤ δ * (Mx + δ) + Mx * δ := add_le_add
                  (mul_le_mul (hx_diff _ hts₁_mem) (hx'_le _ hts₂_mem) (abs_nonneg _) hδ0)
                  (mul_le_mul (hx_le _ hts₁_mem) (hx_diff _ hts₂_mem) (abs_nonneg _) hMx0)
              _ = (2 * Mx + δ) * δ := by ring
          exact mul_le_mul (hK₂_le s₁ hs₁_mem s₂ ⟨hs₂.1.le, hs₂.2.trans ht.2⟩) hprod
            (abs_nonneg _) hM₂0
      simpa [sub_zero, abs_of_nonneg ht.1] using hinner
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at houter
  have ht2 : t ^ 2 ≤ T ^ 2 := sq_le_sq' (by linarith [ht.1, hT]) ht.2
  calc |∫ s₁ in 0..t, ((∫ s₂ in 0..t, K₂ s₁ s₂ * x' (t - s₁) * x' (t - s₂)) -
        ∫ s₂ in 0..t, K₂ s₁ s₂ * x (t - s₁) * x (t - s₂))|
      ≤ M₂ * ((2 * Mx + δ) * δ) * t * t := houter
    _ = t ^ 2 * (M₂ * (2 * Mx + δ) * δ) := by ring
    _ ≤ T ^ 2 * (M₂ * (2 * Mx + δ) * δ) := mul_le_mul_of_nonneg_right ht2 (by positivity)
    _ = T ^ 2 * M₂ * (2 * Mx + δ) * δ := by ring

/-- Pointwise input-perturbation bound for `volterraConvQuad` on `[0, T]`. -/
theorem abs_volterraConvQuad_sub_input_le {T Mx M₁ M₂ δ t : ℝ} {x x' K₁ : ℝ → ℝ}
    {K₂ : ℝ → ℝ → ℝ} (hx : Continuous x) (hx' : Continuous x') (hK₁ : Continuous K₁)
    (hK₂ : Continuous K₂.uncurry) (hx_diff : ∀ s ∈ Icc 0 T, |x' s - x s| ≤ δ)
    (hx_le : ∀ s ∈ Icc 0 T, |x s| ≤ Mx) (hK₁_le : ∀ s ∈ Icc 0 T, |K₁ s| ≤ M₁)
    (hK₂_le : ∀ s₁ ∈ Icc 0 T, ∀ s₂ ∈ Icc 0 T, |K₂ s₁ s₂| ≤ M₂) (ht : t ∈ Icc 0 T) :
    |volterraConvQuad K₁ K₂ x' t - volterraConvQuad K₁ K₂ x t| ≤
      T * M₁ * δ + T ^ 2 * M₂ * (2 * Mx + δ) * δ := by
  rw [show volterraConvQuad K₁ K₂ x' t - volterraConvQuad K₁ K₂ x t =
      (volterraConvLinear K₁ x' t - volterraConvLinear K₁ x t) +
        (volterraConvBilinear K₂ x' t - volterraConvBilinear K₂ x t) by
      simp only [volterraConvQuad_apply]; ring]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_volterraConvLinear_sub_input_le hx hx' hK₁ hx_diff hK₁_le ht)
    (abs_volterraConvBilinear_sub_input_le hx hx' hK₂ hx_diff hx_le hK₂_le ht))

/-- Joint input/output perturbation bound for `volterraQuadSupResidual` on `[0, T]`. -/
theorem abs_volterraQuadSupResidual_sub_input_output_le {T Mx M₁ M₂ δ : ℝ} (hT : 0 ≤ T)
    {x x' y y' K₁ : ℝ → ℝ} {K₂ : ℝ → ℝ → ℝ} (hx : Continuous x) (hx' : Continuous x')
    (hy : Continuous y) (hy' : Continuous y') (hK₁ : Continuous K₁) (hK₂ : Continuous K₂.uncurry)
    (hx_diff : ∀ t ∈ Icc 0 T, |x' t - x t| ≤ δ) (hy_diff : ∀ t ∈ Icc 0 T, |y' t - y t| ≤ δ)
    (hx_le : ∀ t ∈ Icc 0 T, |x t| ≤ Mx) (hK₁_le : ∀ s ∈ Icc 0 T, |K₁ s| ≤ M₁)
    (hK₂_le : ∀ s₁ ∈ Icc 0 T, ∀ s₂ ∈ Icc 0 T, |K₂ s₁ s₂| ≤ M₂) :
    |volterraQuadSupResidual T x' y' K₁ K₂ - volterraQuadSupResidual T x y K₁ K₂| ≤
      δ + T * M₁ * δ + T ^ 2 * M₂ * (2 * Mx + δ) * δ := by
  refine abs_sSup_abs_image_sub_le hT (hy'.sub (continuous_volterraConvQuad hK₁ hK₂ hx'))
    (hy.sub (continuous_volterraConvQuad hK₁ hK₂ hx)) fun t ht ↦ ?_
  rw [show (y' t - volterraConvQuad K₁ K₂ x' t) - (y t - volterraConvQuad K₁ K₂ x t) =
      (y' t - y t) - (volterraConvQuad K₁ K₂ x' t - volterraConvQuad K₁ K₂ x t) by ring,
    add_assoc]
  exact (abs_sub _ _).trans (add_le_add (hy_diff t ht)
    (abs_volterraConvQuad_sub_input_le hx hx' hK₁ hK₂ hx_diff hx_le hK₁_le hK₂_le ht))
end PerturbationBounds

/-! ### 6. Concrete Positive and Negative Benchmark Witnesses on `[0, 1]` -/

section Witnesses
/-- Positive benchmark witness on `[0, 1]`: for `K₁ = 1`, `K₂ = 1`, and `x t = t`,
`volterraConvQuad` evaluates to `t ^ 2 / 2 + t ^ 4 / 4`, equals `3 / 4` at `t = 1`, and has zero
uniform residual on `[0, 1]`. -/
private theorem volterraConvQuad_const_one_id_witness :
    (∀ t : ℝ, volterraConvQuad (fun _ ↦ 1) (fun _ _ ↦ 1) id t = t ^ 2 / 2 + t ^ 4 / 4) ∧
      volterraConvQuad (fun _ ↦ 1) (fun _ _ ↦ 1) id 1 = 3 / 4 ∧
      volterraQuadSupResidual 1 id (fun t ↦ t ^ 2 / 2 + t ^ 4 / 4) (fun _ ↦ 1) (fun _ _ ↦ 1) =
        0 := by
  have hlin : ∀ t : ℝ, volterraConvLinear (fun _ ↦ 1) id t = t ^ 2 / 2 := fun t ↦ by
    rw [volterraConvLinear_apply]; simp only [one_mul, id_eq]
    have hrefl : (∫ s in 0..t, (t - s)) = ∫ s in 0..t, s := by
      simpa using intervalIntegral.integral_comp_sub_left (a := 0) (b := t) id t
    have hc1 : Continuous (fun s : ℝ ↦ t - s) := by fun_prop
    have hc2 : Continuous (fun s : ℝ ↦ s) := continuous_id
    have hsum : (∫ s in 0..t, (t - s)) + (∫ s in 0..t, s) = t ^ 2 := by
      rw [← intervalIntegral.integral_add (hc1.intervalIntegrable 0 t)
        (hc2.intervalIntegrable 0 t)]
      simp only [sub_add_cancel, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
    linarith
  have hquad : ∀ t : ℝ, volterraConvQuad (fun _ ↦ 1) (fun _ _ ↦ 1) id t =
      t ^ 2 / 2 + t ^ 4 / 4 := fun t ↦ by
    rw [volterraConvQuad_apply, hlin t,
      show (fun _ _ : ℝ ↦ (1 : ℝ)) = fun _ _ ↦ (1 : ℝ) * 1 from
        funext fun _ ↦ funext fun _ ↦ (mul_one 1).symm,
      volterraConvBilinear_mul_eq (fun _ ↦ 1) (fun _ ↦ 1) id t, hlin t]; ring
  refine ⟨hquad, by rw [hquad 1]; norm_num, ?_⟩
  have hy_cont : Continuous (fun t : ℝ ↦ t ^ 2 / 2 + t ^ 4 / 4) := by fun_prop
  exact (volterraQuadSupResidual_eq_zero_iff zero_le_one continuous_id hy_cont
    continuous_const continuous_const).mpr fun t _ ↦ (hquad t).symm

/-- Skew-symmetric kernel witness: `S s₁ s₂ = s₁ - s₂` is nonzero at `(1, 0)` yet
`volterraConvBilinear S x t = 0` for all continuous `x`. -/
private theorem volterraConvBilinear_sub_kernel_skew_witness :
    (fun s₁ s₂ : ℝ ↦ s₁ - s₂) 1 0 ≠ 0 ∧
      ∀ x : ℝ → ℝ, Continuous x → ∀ t : ℝ,
        volterraConvBilinear (fun s₁ s₂ ↦ s₁ - s₂) x t = 0 :=
  ⟨by norm_num, fun _ hx t ↦ volterraConvBilinear_eq_zero_of_skew
    (continuous_fst.sub continuous_snd) hx (fun s₁ s₂ ↦ (neg_sub s₁ s₂).symm) t⟩

/-- Negative benchmark witness on `[0, 1]`: `y t = 1 + t` forces uniform residual `≥ 1 > 0` for
all continuous `x, K₁, K₂`. -/
theorem one_le_volterraQuadSupResidual_one_add_id {x K₁ : ℝ → ℝ} {K₂ : ℝ → ℝ → ℝ}
    (hx : Continuous x) (hK₁ : Continuous K₁) (hK₂ : Continuous K₂.uncurry) :
    1 ≤ volterraQuadSupResidual 1 x (fun t ↦ 1 + t) K₁ K₂ ∧
      volterraQuadSupResidual 1 x (fun t ↦ 1 + t) K₁ K₂ ≠ 0 := by
  have hy_cont : Continuous (fun t : ℝ ↦ 1 + t) := by fun_prop
  have hle := le_volterraQuadSupResidual_at_zero zero_le_one hx hy_cont hK₁ hK₂
  norm_num at hle; exact ⟨hle, by linarith⟩

/-- Sharpness witness for causal time-shift equivariance without causality (`x = 1`). -/
theorem stationaryVolterraTerm_one_shift_noncausal_ne :
    stationaryVolterraTerm 1 (fun _ ↦ 1) (fun s ↦ (fun _ : ℝ ↦ (1 : ℝ)) (s - 1)) (1 + 1) ≠
      stationaryVolterraTerm 1 (fun _ ↦ 1) (fun _ ↦ 1) 1 := by
  simp [stationaryVolterraTerm_succ, stationaryVolterraTerm_zero]
end Witnesses

end PaperLib.MeasureTheory
