module

public import PaperLib.Analysis.Fourier.DiscreteTorus
public import PaperLib.Probability.RandomWalk.DiscreteTorus.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Spectral Heat Kernel and Dirichlet Dissipation on Discrete Tori

On the $d$-dimensional finite discrete torus $(\mathbb{Z}/N\mathbb{Z})^d$ modeled canonically as
`Fin d → ZMod N`, this module establishes the cosine/Fourier diagonalization and coordinate
tensorization of the continuous-time lazy simple random walk heat kernel, together with the
$L^2(\pi)$ variance dissipation ODE and improper dissipation integral:

1. **Eigenvalues, spectral gap, relaxation time, cosine kernel, and $d$-fold tensorization**:
   `ProbabilityTheory.torusEigenvalue1D`, `ProbabilityTheory.torusSpectralGap`,
   `ProbabilityTheory.torusRelaxationTime`, non-asymptotic quadratic and fourth-order Taylor bounds
   and `atTop` scaling limits, multi-dimensional eigenvalues `ProbabilityTheory.torusEigenvalue`,
   the double-rate 1D cosine kernel `ProbabilityTheory.torusDoubleSrw1D`, identification with
   `heatKernelMatrix (torusSrwRate 1 N) (2 * t)` for `3 ≤ N`, the `N = 2` closed form
   `heatKernelMatrix_torusSrwRate_one_two` and sharpness witness, and unconditional $d$-fold
   tensorization `heatKernelMatrix_torusSrwRate_eq_prod`.
2. **Multi-dimensional Fourier/Plancherel expansions and $L^2(\pi)$ Dirichlet dissipation**:
   discrete torus DFT `piDFT_heatKernelMatrix_torusSrwRate_zero`, Plancherel variance identity
   `sum_torusUniform_mul_sq_div_sub_one_eq`, neighbor-difference and product representations of
   `torusDirichletForm` along the relative heat-kernel density, the $L^2(\pi)$ dissipation ODE
   `hasDerivAt_sum_torusUniform_mul_sq_div_sub_one`, spectral expansion
   `torusDirichletForm_heatKernelMatrix_div_torusUniform_eq`, ergodic limit
   `tendsto_heatKernelMatrix_torusSrwRate_atTop`, and improper integral
   $\int_0^\infty 2\,\mathcal{E}_{d, N}(\pi_t(0, \cdot) / \pi)\,\mathrm{d}t = N^d - 1$.

All declarations are proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.torusEigenvalue1D`, `ProbabilityTheory.torusSpectralGap`,
  `ProbabilityTheory.torusRelaxationTime`, `ProbabilityTheory.tendsto_sq_mul_torusSpectralGap`,
  `ProbabilityTheory.tendsto_torusRelaxationTime_div_sq`, `ProbabilityTheory.torusEigenvalue`,
  `ProbabilityTheory.torusDoubleSrw1D`.
* `ProbabilityTheory.heatKernelMatrix_torusSrwRate_one_two_mul`,
  `ProbabilityTheory.heatKernelMatrix_torusSrwRate_one_two`,
  `ProbabilityTheory.heatKernelMatrix_torusSrwRate_one_two_ne_torusDoubleSrw1D`,
  `ProbabilityTheory.heatKernelMatrix_torusSrwRate_eq_prod`,
  `ProbabilityTheory.heatKernelMatrix_torusSrwRate_two_mul_eq_prod`.
* `ProbabilityTheory.piDFT_heatKernelMatrix_torusSrwRate_zero`,
  `ProbabilityTheory.sum_torusUniform_mul_sq_div_sub_one_eq`,
  `ProbabilityTheory.torusDirichletForm_heatKernelMatrix_div_torusUniform_eq_sum_neighborFinset`,
  `ProbabilityTheory.torusDirichletForm_heatKernelMatrix_div_torusUniform_eq_mul_sub`,
  `ProbabilityTheory.hasDerivAt_sum_torusUniform_mul_sq_div_sub_one`,
  `ProbabilityTheory.torusDirichletForm_heatKernelMatrix_div_torusUniform_eq`,
  `ProbabilityTheory.tendsto_heatKernelMatrix_torusSrwRate_atTop`,
  `ProbabilityTheory.integral_Ioi_two_mul_torusDirichletForm_heatKernelMatrix`.

## References

* Federico Sau, *Concentration and local smoothness of the averaging process*, arXiv:2311.14176
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set

namespace ProbabilityTheory

/-! ### 1. 1D Eigenvalues, Cosine Decomposition, Tensorization, and $L^2(\pi)$ Dissipation -/

section SpectralAndDissipation

/-- The $j$-th $1$-dimensional discrete torus Laplacian eigenvalue
$\lambda_j = 1 - \cos(2 \pi j / N)$. -/
def torusEigenvalue1D (N : ℕ) (j : ℕ) : ℝ :=
  1 - Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ))

/-- Definitional expansion of `ProbabilityTheory.torusEigenvalue1D`. -/
theorem torusEigenvalue1D_def (N j : ℕ) :
    torusEigenvalue1D N j = 1 - Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ)) := by rfl

/-- Half-angle sine-squared representation $\lambda_j = 2 \sin^2(\pi j / N)$. -/
theorem torusEigenvalue1D_eq_two_mul_sq_sin (N j : ℕ) :
    torusEigenvalue1D N j = 2 * Real.sin (Real.pi * (j : ℝ) / (N : ℝ)) ^ 2 := by
  rw [torusEigenvalue1D_def,
    show 2 * Real.pi * (j : ℝ) / (N : ℝ) = 2 * (Real.pi * (j : ℝ) / (N : ℝ)) by ring,
    Real.cos_two_mul', Real.cos_sq']
  ring

/-- At mode `j = 0`, `torusEigenvalue1D N 0 = 0`. -/
@[simp, grind =] theorem torusEigenvalue1D_zero (N : ℕ) : torusEigenvalue1D N 0 = 0 := by
  simp [torusEigenvalue1D_def]

/-- Nonnegativity `0 ≤ torusEigenvalue1D N j` for all `N j : ℕ`. -/
theorem torusEigenvalue1D_nonneg (N j : ℕ) : 0 ≤ torusEigenvalue1D N j := by
  rw [torusEigenvalue1D_eq_two_mul_sq_sin]; positivity

/-- Upper bound `torusEigenvalue1D N j ≤ 2` for all `N j : ℕ`. -/
theorem torusEigenvalue1D_le_two (N j : ℕ) : torusEigenvalue1D N j ≤ 2 := by
  rw [torusEigenvalue1D_def]
  linarith [Real.neg_one_le_cos (2 * Real.pi * (j : ℝ) / (N : ℝ))]

/-- Strict positivity `0 < torusEigenvalue1D N j` for every nontrivial mode `1 ≤ j < N`. -/
theorem torusEigenvalue1D_pos {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j < N) :
    0 < torusEigenvalue1D N j := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have harg_lt : Real.pi * (j : ℝ) / (N : ℝ) < Real.pi :=
    (div_lt_iff₀ hN_pos).mpr (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hjN) Real.pi_pos)
  rw [torusEigenvalue1D_eq_two_mul_sq_sin]
  exact mul_pos zero_lt_two (pow_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity) harg_lt) 2)

/-- The spectral gap $\gamma_N = 1 - \cos(2 \pi / N)$ of the $1$-dimensional torus walk. -/
def torusSpectralGap (N : ℕ) : ℝ := torusEigenvalue1D N 1

/-- Definitional expansion of `ProbabilityTheory.torusSpectralGap`. -/
theorem torusSpectralGap_def (N : ℕ) : torusSpectralGap N = torusEigenvalue1D N 1 := by rfl

/-- At `N = 0`, `torusSpectralGap 0 = 0`. -/
@[simp, grind =] theorem torusSpectralGap_zero : torusSpectralGap 0 = 0 := by
  simp [torusSpectralGap_def, torusEigenvalue1D_def]

/-- At `N = 1`, `torusSpectralGap 1 = 0`. -/
@[simp, grind =] theorem torusSpectralGap_one : torusSpectralGap 1 = 0 := by
  simp [torusSpectralGap_def, torusEigenvalue1D_def]

/-- The relaxation time $\tau_{\mathrm{rel}}(N) = \gamma_N^{-1}$ of the 1D torus walk. -/
def torusRelaxationTime (N : ℕ) : ℝ := (torusSpectralGap N)⁻¹

/-- Definitional expansion of `ProbabilityTheory.torusRelaxationTime`. -/
theorem torusRelaxationTime_def (N : ℕ) : torusRelaxationTime N = (torusSpectralGap N)⁻¹ := by rfl

/-- At `N = 0`, `torusRelaxationTime 0 = 0`. -/
@[simp, grind =] theorem torusRelaxationTime_zero : torusRelaxationTime 0 = 0 := by
  simp [torusRelaxationTime_def]

/-- At `N = 1`, `torusRelaxationTime 1 = 0`. -/
@[simp, grind =] theorem torusRelaxationTime_one : torusRelaxationTime 1 = 0 := by
  simp [torusRelaxationTime_def]

/-- Strict positivity `0 < torusSpectralGap N` for `2 ≤ N`. -/
theorem torusSpectralGap_pos {N : ℕ} (hN : 2 ≤ N) : 0 < torusSpectralGap N :=
  torusEigenvalue1D_pos le_rfl hN

/-- Strict positivity `0 < torusRelaxationTime N` for `2 ≤ N`. -/
theorem torusRelaxationTime_pos {N : ℕ} (hN : 2 ≤ N) : 0 < torusRelaxationTime N :=
  inv_pos.mpr (torusSpectralGap_pos hN)

/-- Upper bound `torusSpectralGap N ≤ 2 * π^2 / N^2` valid for every `N : ℕ`. -/
theorem torusSpectralGap_le (N : ℕ) :
    torusSpectralGap N ≤ 2 * Real.pi ^ 2 / (N : ℝ) ^ 2 := by
  rw [torusSpectralGap_def, torusEigenvalue1D_eq_two_mul_sq_sin, Nat.cast_one, mul_one]
  have hsq : Real.sin (Real.pi / (N : ℝ)) ^ 2 ≤ (Real.pi / (N : ℝ)) ^ 2 := Real.sin_sq_le_sq
  linarith [show 2 * (Real.pi / (N : ℝ)) ^ 2 = 2 * Real.pi ^ 2 / (N : ℝ) ^ 2 by ring]

/-- Explicit uniform quadratic lower bound `8 / N^2 ≤ torusSpectralGap N` for `2 ≤ N`. -/
theorem eight_div_sq_le_torusSpectralGap {N : ℕ} (hN : 2 ≤ N) :
    (8 : ℝ) / (N : ℝ) ^ 2 ≤ torusSpectralGap N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ge : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have habs : |2 * Real.pi * (1 : ℝ) / (N : ℝ)| ≤ Real.pi := by
    rw [abs_of_nonneg (by positivity), mul_one, div_le_iff₀ hN_pos]; nlinarith [Real.pi_pos]
  have hcos := Real.cos_le_one_sub_mul_cos_sq habs
  rw [torusSpectralGap_def, torusEigenvalue1D_def, Nat.cast_one]
  have hpi : 2 / Real.pi ^ 2 * (2 * Real.pi * 1 / (N : ℝ)) ^ 2 = (8 : ℝ) / (N : ℝ) ^ 2 := by
    field_simp [Real.pi_ne_zero]; ring
  linarith

/-- Sharp fourth-order Taylor lower bound
`(2 * π^2 / N^2) * (1 - π^2 / (3 * N^2)) ≤ torusSpectralGap N` for `2 ≤ N`. -/
theorem le_torusSpectralGap {N : ℕ} (hN : 2 ≤ N) :
    (2 * Real.pi ^ 2 / (N : ℝ) ^ 2) * (1 - Real.pi ^ 2 / (3 * (N : ℝ) ^ 2)) ≤
      torusSpectralGap N := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let u : ℝ := Real.pi / (N : ℝ)
  have hu_pos : 0 < u := div_pos Real.pi_pos hN_pos
  have hu_sq : u ^ 2 ≤ 4 := by
    have hle : u ≤ 2 := by
      have hN_ge : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
      rw [div_le_iff₀ hN_pos]; linarith [Real.pi_lt_four]
    nlinarith
  have hsq : (u - u ^ 3 / 6) ^ 2 ≤ Real.sin u ^ 2 :=
    pow_le_pow_left₀ (by nlinarith) (Real.sin_gt_sub_cube hu_pos).le 2
  rw [torusSpectralGap_def, torusEigenvalue1D_eq_two_mul_sq_sin, Nat.cast_one, mul_one,
    show (2 * Real.pi ^ 2 / (N : ℝ) ^ 2) * (1 - Real.pi ^ 2 / (3 * (N : ℝ) ^ 2)) =
      2 * u ^ 2 * (1 - u ^ 2 / 3) by simp only [u]; ring]
  nlinarith [sq_nonneg (u ^ 3)]

/-- Lower bound `N^2 / (2 * π^2) ≤ torusRelaxationTime N` for `2 ≤ N`. -/
theorem sq_div_two_mul_pi_sq_le_torusRelaxationTime {N : ℕ} (hN : 2 ≤ N) :
    (N : ℝ) ^ 2 / (2 * Real.pi ^ 2) ≤ torusRelaxationTime N := by
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  rw [torusRelaxationTime_def, le_inv_comm₀ (by positivity) (torusSpectralGap_pos hN), inv_div]
  exact torusSpectralGap_le N

/-- Upper bound `torusRelaxationTime N ≤ N^2 / 8` for `2 ≤ N`. -/
theorem torusRelaxationTime_le_sq_div_eight {N : ℕ} (hN : 2 ≤ N) :
    torusRelaxationTime N ≤ (N : ℝ) ^ 2 / 8 := by
  have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  rw [torusRelaxationTime_def, inv_le_comm₀ (torusSpectralGap_pos hN) (by positivity), inv_div]
  exact eight_div_sq_le_torusSpectralGap hN

/-- Exact quadratic scaling limit `N^2 * torusSpectralGap N → 2 * π^2` as `N → ∞`. -/
theorem tendsto_sq_mul_torusSpectralGap :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ 2 * torusSpectralGap N) atTop (nhds (2 * Real.pi ^ 2)) := by
  have hinv : Tendsto (fun N : ℕ ↦ ((N : ℝ) ^ 2)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hlow_lim : Tendsto
      (fun N : ℕ ↦ 2 * Real.pi ^ 2 * (1 - Real.pi ^ 2 / 3 * ((N : ℝ) ^ 2)⁻¹))
      atTop (nhds (2 * Real.pi ^ 2)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      (hinv.const_mul (Real.pi ^ 2 / 3))).const_mul (2 * Real.pi ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with N hN
    have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    calc
      2 * Real.pi ^ 2 * (1 - Real.pi ^ 2 / 3 * ((N : ℝ) ^ 2)⁻¹)
        = (N : ℝ) ^ 2 * ((2 * Real.pi ^ 2 / (N : ℝ) ^ 2) *
            (1 - Real.pi ^ 2 / (3 * (N : ℝ) ^ 2))) := by field_simp [hN2.ne']
      _ ≤ (N : ℝ) ^ 2 * torusSpectralGap N :=
          mul_le_mul_of_nonneg_left (le_torusSpectralGap hN) hN2.le
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN2 : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
    calc
      (N : ℝ) ^ 2 * torusSpectralGap N ≤ (N : ℝ) ^ 2 * (2 * Real.pi ^ 2 / (N : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (torusSpectralGap_le N) hN2.le
      _ = 2 * Real.pi ^ 2 := by field_simp [hN2.ne']

/-- Exact relaxation-time scaling limit `torusRelaxationTime N / N^2 → 1 / (2 * π^2)` as
`N → ∞`. -/
theorem tendsto_torusRelaxationTime_div_sq :
    Tendsto (fun N : ℕ ↦ torusRelaxationTime N / (N : ℝ) ^ 2)
      atTop (nhds (1 / (2 * Real.pi ^ 2))) := by
  rw [one_div]
  refine (tendsto_sq_mul_torusSpectralGap.inv₀ (by positivity)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N _
  rw [torusRelaxationTime_def]; ring

/-- Multi-dimensional torus Laplacian eigenvalue $\Lambda_m = \sum_{i=1}^d \lambda_{m_i}$ indexed
by frequency `m : Fin d → ZMod N`. -/
def torusEigenvalue (d N : ℕ) (m : Fin d → ZMod N) : ℝ :=
  ∑ i : Fin d, torusEigenvalue1D N (m i).val

/-- Definitional expansion of `ProbabilityTheory.torusEigenvalue`. -/
theorem torusEigenvalue_def (d N : ℕ) (m : Fin d → ZMod N) :
    torusEigenvalue d N m = ∑ i : Fin d, torusEigenvalue1D N (m i).val := by rfl

/-- At zero frequency, `torusEigenvalue d N 0 = 0`. -/
@[simp, grind =] theorem torusEigenvalue_zero (d N : ℕ) : torusEigenvalue d N 0 = 0 := by
  simp [torusEigenvalue_def]

/-- Nonnegativity of `torusEigenvalue d N m`. -/
theorem torusEigenvalue_nonneg (d N : ℕ) (m : Fin d → ZMod N) :
    0 ≤ torusEigenvalue d N m :=
  Finset.sum_nonneg fun i _ ↦ torusEigenvalue1D_nonneg N (m i).val

/-- Strict positivity of `torusEigenvalue d N m` for every nonzero frequency `m ≠ 0`
(`[NeZero N]`). -/
theorem torusEigenvalue_pos_of_ne_zero {d N : ℕ} [NeZero N] {m : Fin d → ZMod N} (hm : m ≠ 0) :
    0 < torusEigenvalue d N m := by
  obtain ⟨i, hi⟩ : ∃ i : Fin d, m i ≠ 0 := by by_contra! h; exact hm (funext h)
  exact Finset.sum_pos' (fun j _ ↦ torusEigenvalue1D_nonneg N (m j).val)
    ⟨i, Finset.mem_univ i,
      torusEigenvalue1D_pos (Nat.one_le_iff_ne_zero.mpr ((ZMod.val_ne_zero (m i)).mpr hi))
        (ZMod.val_lt (m i))⟩

private def torusDoubleCosKernel (N : ℕ) (t : ℝ) (x : ZMod N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
    Real.cos (2 * Real.pi * (x.val : ℝ) * (j : ℝ) / (N : ℝ)) *
      Real.exp (-2 * torusEigenvalue1D N j * t)

/-- Double-rate $1$-dimensional cosine kernel
$p_t(x) = N^{-1} \sum_{j=0}^{N-1} \cos(2 \pi x j / N) e^{-2 \lambda_j t}$ on `ZMod N`,
backed canonically by `ProbabilityTheory.discreteTorusSrwKernel1D N 1 t x 0` for `N ≠ 0`. -/
def torusDoubleSrw1D (N : ℕ) (t : ℝ) (x : ZMod N) : ℝ :=
  if h : N = 0 then 0 else letI : NeZero N := ⟨h⟩; discreteTorusSrwKernel1D N 1 t x 0

private lemma stdAddChar_mul_re {N : ℕ} [NeZero N] (x : ZMod N) (j : ℕ) :
    (ZMod.stdAddChar (x * (j : ZMod N))).re =
      Real.cos (2 * Real.pi * (x.val : ℝ) * (j : ℝ) / (N : ℝ)) := by
  have hx : x * (j : ZMod N) = (((x.val * j : ℕ) : ℤ) : ZMod N) := by
    rw [Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [hx, ZMod.stdAddChar_coe, Int.cast_natCast,
    show (2 * Real.pi * Complex.I * ((x.val * j : ℕ) : ℂ) / (N : ℂ)) =
      (((2 * Real.pi * (x.val : ℝ) * (j : ℝ) / (N : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

private lemma sum_range_eq_sum_zmod {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M]
    (f : ZMod N → M) : ∑ j ∈ Finset.range N, f (j : ZMod N) = ∑ z : ZMod N, f z := by
  refine Finset.sum_bij (fun j _ ↦ (j : ZMod N)) (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ hj₁ j₂ hj₂ h ↦ ?_) (fun z _ ↦ ⟨z.val, Finset.mem_range.mpr (ZMod.val_lt z),
      ZMod.natCast_zmod_val z⟩) (fun _ _ ↦ rfl)
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt (Finset.mem_range.mp hj₁),
    ZMod.val_natCast_of_lt (Finset.mem_range.mp hj₂)] at hv

private lemma torusEigenvalue1D_val_eq {N : ℕ} [NeZero N] (z : ZMod N) :
    torusEigenvalue1D N z.val = 1 - (ZMod.stdAddChar z).re := by
  have h := stdAddChar_mul_re (1 : ZMod N) z.val
  rw [one_mul, ZMod.natCast_zmod_val] at h
  by_cases hN1 : N = 1
  · subst hN1; rw [Subsingleton.elim z 0]; simp [torusEigenvalue1D_def]
  · have _ : Fact (1 < N) := ⟨by have := NeZero.pos N; omega⟩
    rw [ZMod.val_one] at h; simp [torusEigenvalue1D_def, h]

private lemma torusEigenvalue1D_val_neg {N : ℕ} [NeZero N] (z : ZMod N) :
    torusEigenvalue1D N (-z).val = torusEigenvalue1D N z.val := by
  rw [torusEigenvalue1D_val_eq, torusEigenvalue1D_val_eq, AddChar.map_neg_eq_inv,
    AddChar.inv_apply_eq_conj, Complex.conj_re]

private lemma torusDoubleCosKernel_eq_sum_zmod {N : ℕ} [NeZero N] (t : ℝ) (x : ZMod N) :
    torusDoubleCosKernel N t x =
      (N : ℝ)⁻¹ * ∑ z : ZMod N,
        (ZMod.stdAddChar (x * z)).re * Real.exp (-2 * torusEigenvalue1D N z.val * t) := by
  rw [torusDoubleCosKernel, ← sum_range_eq_sum_zmod]
  exact congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j hj ↦ by
    rw [stdAddChar_mul_re, ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)])

private lemma sum_stdAddChar_mul_re {N : ℕ} [NeZero N] (w : ZMod N) :
    (∑ z : ZMod N, (ZMod.stdAddChar (w * z)).re) = if w = 0 then (N : ℝ) else 0 := by
  let χ : AddChar (ZMod N) ℂ := ZMod.stdAddChar.mulShift w
  have hre : (∑ z : ZMod N, (ZMod.stdAddChar (w * z)).re) = (∑ z : ZMod N, χ z).re := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [χ, AddChar.mulShift_apply]
  have hχ0 : χ = 0 ↔ w = 0 := ⟨fun h ↦ by
      have h1 : ZMod.stdAddChar (w * (1 : ZMod N)) = ZMod.stdAddChar (0 : ZMod N) := by
        simpa [χ, AddChar.mulShift_apply] using DFunLike.congr_fun h (1 : ZMod N)
      simpa using ZMod.injective_stdAddChar h1,
    fun hw ↦ by subst hw; ext z; simp [χ]⟩
  rw [hre, AddChar.sum_eq_ite]
  simp only [hχ0, ZMod.card]
  split_ifs <;> simp

private lemma discreteTorusSrwKernel1D_eq_torusDoubleCosKernel {N : ℕ} [NeZero N]
    (t : ℝ) (x : ZMod N) :
    discreteTorusSrwKernel1D N 1 t x 0 = torusDoubleCosKernel N t x := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let u : ℝ → ZMod N → ℝ := fun s y ↦ torusDoubleCosKernel N s y
  have hu_deriv : ∀ s y, HasDerivAt (fun r ↦ u r y)
      (jumpGenerator (torusStepRate1D N 1) (u s) y) s := fun s y ↦ by
    have hd_sum : HasDerivAt (fun r ↦ torusDoubleCosKernel N r y)
        ((N : ℝ)⁻¹ * ∑ z : ZMod N,
          ((ZMod.stdAddChar (y * z)).re * (-2 * torusEigenvalue1D N z.val)) *
            Real.exp (-2 * torusEigenvalue1D N z.val * s)) s := by
      rw [show (fun r ↦ torusDoubleCosKernel N r y) = fun r ↦
          (N : ℝ)⁻¹ * ∑ z : ZMod N,
            (ZMod.stdAddChar (y * z)).re * Real.exp (-2 * torusEigenvalue1D N z.val * r) from
        funext fun r ↦ torusDoubleCosKernel_eq_sum_zmod r y]
      refine (HasDerivAt.fun_sum fun z _ ↦ ?_).const_mul (N : ℝ)⁻¹
      have hexp := (((hasDerivAt_id' s).const_mul (-2 * torusEigenvalue1D N z.val)).exp).const_mul
        (ZMod.stdAddChar (y * z)).re
      exact hexp.congr_deriv (by ring)
    have htrig : ∀ z : ZMod N,
        ((ZMod.stdAddChar (y * z)).re * (-2 * torusEigenvalue1D N z.val)) *
            Real.exp (-2 * torusEigenvalue1D N z.val * s) =
          (ZMod.stdAddChar ((y + 1) * z)).re * Real.exp (-2 * torusEigenvalue1D N z.val * s) +
            (ZMod.stdAddChar ((y - 1) * z)).re * Real.exp (-2 * torusEigenvalue1D N z.val * s) -
            2 * ((ZMod.stdAddChar (y * z)).re *
              Real.exp (-2 * torusEigenvalue1D N z.val * s)) := fun z ↦ by
      have hplus : ZMod.stdAddChar ((y + 1) * z) = ZMod.stdAddChar (y * z) * ZMod.stdAddChar z := by
        rw [add_mul, one_mul, AddChar.map_add_eq_mul]
      have hminus : ZMod.stdAddChar ((y - 1) * z) =
          ZMod.stdAddChar (y * z) * star (ZMod.stdAddChar z) := by
        rw [sub_mul, one_mul, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv,
          AddChar.inv_apply_eq_conj, RCLike.star_def]
      have hre_add := congrArg Complex.re (congrArg₂ (· + ·) hplus hminus)
      simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im] at hre_add
      have hre : (ZMod.stdAddChar (y * z)).re * (-2 * torusEigenvalue1D N z.val) =
          (ZMod.stdAddChar ((y + 1) * z)).re + (ZMod.stdAddChar ((y - 1) * z)).re -
            2 * (ZMod.stdAddChar (y * z)).re := by
        rw [torusEigenvalue1D_val_eq]; linarith
      calc
        ((ZMod.stdAddChar (y * z)).re * (-2 * torusEigenvalue1D N z.val)) *
            Real.exp (-2 * torusEigenvalue1D N z.val * s)
          = ((ZMod.stdAddChar ((y + 1) * z)).re + (ZMod.stdAddChar ((y - 1) * z)).re -
              2 * (ZMod.stdAddChar (y * z)).re) *
              Real.exp (-2 * torusEigenvalue1D N z.val * s) := by rw [hre]
        _ = _ := by ring
    refine hd_sum.congr_deriv ?_
    simp_rw [htrig, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [mul_sub, mul_add, show (N : ℝ)⁻¹ * (2 * ∑ i, (ZMod.stdAddChar (y * i)).re *
        Real.exp (-2 * torusEigenvalue1D N i.val * s)) =
        2 * ((N : ℝ)⁻¹ * ∑ i, (ZMod.stdAddChar (y * i)).re *
          Real.exp (-2 * torusEigenvalue1D N i.val * s)) by ring,
      ← torusDoubleCosKernel_eq_sum_zmod, ← torusDoubleCosKernel_eq_sum_zmod,
      ← torusDoubleCosKernel_eq_sum_zmod, jumpGenerator_torusStepRate1D]
    dsimp [u]; ring
  have heq := congrFun (eq_jumpSemigroup_of_hasDerivAt (torusStepRate1D N 1) u hu_deriv t) x
  have hu0 : u 0 = fun k : ZMod N ↦ if k = 0 then 1 else 0 := by
    ext k
    simp only [u, torusDoubleCosKernel_eq_sum_zmod, mul_zero, Real.exp_zero, mul_one,
      sum_stdAddChar_mul_re]
    split_ifs <;> simp [hN]
  rw [hu0, ← heatKernelMatrix_apply_eq_jumpSemigroup, ← discreteTorusSrwKernel1D_def] at heq
  exact heq.symm

/-- Definitional cosine-series expansion of `ProbabilityTheory.torusDoubleSrw1D`. -/
theorem torusDoubleSrw1D_def (N : ℕ) (t : ℝ) (x : ZMod N) :
    torusDoubleSrw1D N t x =
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N,
        Real.cos (2 * Real.pi * (x.val : ℝ) * (j : ℝ) / (N : ℝ)) *
          Real.exp (-2 * torusEigenvalue1D N j * t) := by
  by_cases h : N = 0
  · subst h; simp [torusDoubleSrw1D]
  · have : NeZero N := ⟨h⟩
    simp only [torusDoubleSrw1D, h, ↓reduceDIte, discreteTorusSrwKernel1D_eq_torusDoubleCosKernel]
    rfl

/-- Bridge between the canonical 1D kernel `discreteTorusSrwKernel1D` and `torusDoubleSrw1D`
for all `[NeZero N]`, `r`, and `t`. -/
theorem discreteTorusSrwKernel1D_eq_torusDoubleSrw1D {N : ℕ} [NeZero N] (r t : ℝ)
    (u v : ZMod N) :
    discreteTorusSrwKernel1D N r t u v = torusDoubleSrw1D N (r * t) (u - v) := by
  rw [discreteTorusSrwKernel1D_eq_sub_zero]
  conv_lhs => rw [← mul_one r]
  rw [← discreteTorusSrwKernel1D_mul_time N r 1 t]
  simp only [torusDoubleSrw1D, NeZero.ne N, ↓reduceDIte]

private lemma torusDoubleSrw1D_eq_sum_zmod {N : ℕ} [NeZero N] (t : ℝ) (x : ZMod N) :
    torusDoubleSrw1D N t x =
      (N : ℝ)⁻¹ * ∑ z : ZMod N,
        (ZMod.stdAddChar (x * z)).re * Real.exp (-2 * torusEigenvalue1D N z.val * t) := by
  simp only [torusDoubleSrw1D, NeZero.ne N, ↓reduceDIte,
    discreteTorusSrwKernel1D_eq_torusDoubleCosKernel, torusDoubleCosKernel_eq_sum_zmod]

/-- Evenness `torusDoubleSrw1D N t (-x) = torusDoubleSrw1D N t x` for `[NeZero N]`. -/
@[simp] theorem torusDoubleSrw1D_neg {N : ℕ} [NeZero N] (t : ℝ) (x : ZMod N) :
    torusDoubleSrw1D N t (-x) = torusDoubleSrw1D N t x := by
  rw [torusDoubleSrw1D_eq_sum_zmod, torusDoubleSrw1D_eq_sum_zmod]
  exact congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun z _ ↦ by
    rw [neg_mul, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj, Complex.conj_re])

/-- Cosine-mode eigendecomposition of `discreteTorusSrwKernel1D N r t u v` over `Fin N` for all
`[NeZero N]`, `r`, and `t`. -/
theorem discreteTorusSrwKernel1D_eq_sum_cos (N : ℕ) [NeZero N] (r t : ℝ) (u v : ZMod N) :
    discreteTorusSrwKernel1D N r t u v = (1 / (N : ℝ)) *
      ∑ k : Fin N, Real.exp (-2 * r * t * (1 - Real.cos (2 * Real.pi * (k : ℝ) / N))) *
        Real.cos (2 * Real.pi * (k : ℝ) * ((v - u).val : ℝ) / N) := by
  rw [discreteTorusSrwKernel1D_eq_torusDoubleSrw1D, show u - v = -(v - u) by abel,
    torusDoubleSrw1D_neg, torusDoubleSrw1D_def, one_div]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
    Real.cos (2 * Real.pi * ((v - u).val : ℝ) * (j : ℝ) / (N : ℝ)) *
      Real.exp (-2 * torusEigenvalue1D N j * (r * t)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [torusEigenvalue1D_def]
  have hring : -2 * (1 - Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ))) * (r * t) =
      -2 * r * t * (1 - Real.cos (2 * Real.pi * (k : ℝ) / (N : ℝ))) := by ring
  rw [hring, mul_comm (Real.exp _)]
  congr 1; congr 1; ring

/-- At `t = 0`, `torusDoubleSrw1D N 0 x` is the origin Kronecker delta `if x = 0 then 1 else 0`. -/
@[simp, grind =] theorem torusDoubleSrw1D_zero_left {N : ℕ} [NeZero N] (x : ZMod N) :
    torusDoubleSrw1D N 0 x = if x = 0 then 1 else 0 := by
  simp [torusDoubleSrw1D, NeZero.ne N]

/-- Total mass of `torusDoubleSrw1D N t` over `ZMod N` equals `1` for `[NeZero N]`. -/
theorem sum_torusDoubleSrw1D {N : ℕ} [NeZero N] (t : ℝ) :
    ∑ x : ZMod N, torusDoubleSrw1D N t x = 1 := by
  simp only [torusDoubleSrw1D, NeZero.ne N, ↓reduceDIte]
  simp_rw [discreteTorusSrwKernel1D_symm 1 t _ 0]
  exact sum_discreteTorusSrwKernel1D_row 1 t 0

/-- Exact $1$-dimensional cosine eigendecomposition: for `3 ≤ N`, the double-rate torus heat
kernel `heatKernelMatrix (torusSrwRate 1 N) (2 * t) (fun _ ↦ x) 0` equals
`torusDoubleSrw1D N t x`. -/
theorem heatKernelMatrix_torusSrwRate_one_two_mul {N : ℕ} [NeZero N] (hN : 3 ≤ N) (t : ℝ)
    (x : ZMod N) :
    heatKernelMatrix (torusSrwRate 1 N) (2 * t) (fun _ ↦ x) 0 = torusDoubleSrw1D N t x := by
  rw [← discreteTorusSrwKernel_half_eq_heatKernelMatrix_torusSrwRate hN,
    discreteTorusSrwKernel_one_dim_eq, discreteTorusSrwKernel1D_eq_torusDoubleSrw1D]
  rw [Pi.zero_apply, sub_zero, show (1 / 2 : ℝ) * (2 * t) = t by ring]

/-- Two-point $1$-dimensional double-rate heat-kernel formula for `3 ≤ N`. -/
theorem heatKernelMatrix_torusSrwRate_one_two_mul_sub {N : ℕ} [NeZero N] (hN : 3 ≤ N) (t : ℝ)
    (x y : Fin 1 → ZMod N) :
    heatKernelMatrix (torusSrwRate 1 N) (2 * t) x y = torusDoubleSrw1D N t (x 0 - y 0) := by
  have hxy : x - y = fun _ ↦ x 0 - y 0 := funext fun i ↦ by fin_cases i; rfl
  rw [heatKernelMatrix_torusSrwRate_eq_sub_zero, hxy, heatKernelMatrix_torusSrwRate_one_two_mul hN]

/-- Pointwise nonnegativity `0 ≤ torusDoubleSrw1D N t x` for `3 ≤ N` and `0 ≤ t`. -/
theorem torusDoubleSrw1D_nonneg {N : ℕ} (hN : 3 ≤ N) {t : ℝ} (ht : 0 ≤ t) (x : ZMod N) :
    0 ≤ torusDoubleSrw1D N t x := by
  have _ : NeZero N := ⟨by omega⟩
  rw [← heatKernelMatrix_torusSrwRate_one_two_mul hN t x]
  exact heatKernelMatrix_nonneg (hasNonnegOffDiag_torusSrwRate 1 N) (by linarith) _ _

private lemma zmod_two_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl ha
  · rfl

private lemma fin_one_zmod_two_eq_of_ne {z w : Fin 1 → ZMod 2} (hw : w ≠ fun _ ↦ z 0 + 1) :
    w = z := by
  ext i; fin_cases i
  by_cases h0 : w 0 = z 0
  · exact h0
  · exfalso; apply hw; ext j; fin_cases j
    have h1 : w 0 - z 0 = 1 := zmod_two_eq_one_of_ne_zero (sub_ne_zero.mpr h0)
    calc w 0 = z 0 + (w 0 - z 0) := by ring
      _ = z 0 + 1 := by rw [h1]

/-- Closed-form $1$-dimensional heat kernel at modulus `N = 2`, reflecting the collapse of `+1`
and `-1` in `ZMod 2` into a single edge of jump rate `1 / 2`. -/
theorem heatKernelMatrix_torusSrwRate_one_two (t : ℝ) (x y : Fin 1 → ZMod 2) :
    heatKernelMatrix (torusSrwRate 1 2) t x y =
      if (x - y) 0 = 0 then (1 + Real.exp (-t)) / 2 else (1 - Real.exp (-t)) / 2 := by
  let u : ℝ → (Fin 1 → ZMod 2) → ℝ :=
    fun s z ↦ if z 0 = 0 then (1 + Real.exp (-s)) / 2 else (1 - Real.exp (-s)) / 2
  have hu_deriv : ∀ s z, HasDerivAt (fun r ↦ u r z)
      (jumpGenerator (torusSrwRate 1 2) (u s) z) s := fun s z ↦ by
    have hadj : (SimpleGraph.discreteTorusGraph 1 2).Adj z (fun _ ↦ z 0 + 1) := by
      refine ⟨0, 1, Or.inl rfl, fun h ↦ ?_, funext fun i ↦ by fin_cases i; simp⟩
      have h0 : (0 : ZMod 2) = 1 := by simpa using congrFun h 0
      revert h0; decide
    have hgen : jumpGenerator (torusSrwRate 1 2) (u s) z =
        (1 / 2 : ℝ) * (u s (fun _ ↦ z 0 + 1) - u s z) := by
      rw [jumpGenerator_apply, Finset.sum_eq_single (fun _ ↦ z 0 + 1)
        (fun w _ hw ↦ by rw [fin_one_zmod_two_eq_of_ne hw, sub_self, mul_zero])
        (fun hm ↦ False.elim (hm (Finset.mem_univ _))), torusSrwRate_apply]
      simp only [hadj, ↓reduceIte]
    rw [hgen]
    have hexp : HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_id' s).neg.exp
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    by_cases hz0 : z 0 = 0
    · rw [show (fun r ↦ u r z) = fun r ↦ (1 + Real.exp (-r)) / 2 by ext r; simp [u, hz0]]
      refine ((hexp.const_add 1).div_const 2).congr_deriv ?_
      simp only [u, hz0, zero_add, h10, ↓reduceIte]; ring
    · have hz1 : z 0 + 1 = 0 := by rw [zmod_two_eq_one_of_ne_zero hz0]; decide
      rw [show (fun r ↦ u r z) = fun r ↦ (1 - Real.exp (-r)) / 2 by ext r; simp [u, hz0]]
      refine ((hexp.const_sub 1).div_const 2).congr_deriv ?_
      simp only [u, hz0, hz1, ↓reduceIte]; ring
  have hu0 : u 0 = fun k : Fin 1 → ZMod 2 ↦ if k = 0 then 1 else 0 := by
    ext k
    have hk0 : k 0 = 0 ↔ k = 0 :=
      ⟨fun h ↦ funext fun i ↦ by fin_cases i; exact h, fun h ↦ by simp [h]⟩
    by_cases hk : k = 0 <;> simp [u, hk, hk0]
  have heq := congrFun (eq_jumpSemigroup_of_hasDerivAt (torusSrwRate 1 2) u hu_deriv t) (x - y)
  rw [hu0, ← heatKernelMatrix_apply_eq_jumpSemigroup] at heq
  rw [heatKernelMatrix_torusSrwRate_eq_sub_zero, ← heq]

/-- Hypothesis-sharpness witness at `N = 2`: because `discreteTorusGraph 1 2` has degree `1`
rather than `2`, `heatKernelMatrix (torusSrwRate 1 2) (2 * 1) 0 0` differs strictly from
`torusDoubleSrw1D 2 1 0`. -/
theorem heatKernelMatrix_torusSrwRate_one_two_ne_torusDoubleSrw1D :
    heatKernelMatrix (torusSrwRate 1 2) (2 * 1) 0 0 ≠ torusDoubleSrw1D 2 1 0 := by
  have hlhs : heatKernelMatrix (torusSrwRate 1 2) (2 * 1) 0 0 = (1 + Real.exp (-2)) / 2 := by
    simpa using heatKernelMatrix_torusSrwRate_one_two 2 0 0
  have hrhs : torusDoubleSrw1D 2 1 0 = (1 + Real.exp (-4)) / 2 := by
    have hlam : torusEigenvalue1D 2 1 = 2 := by
      rw [torusEigenvalue1D_def, Nat.cast_one, Nat.cast_ofNat,
        show 2 * Real.pi * (1 : ℝ) / (2 : ℝ) = Real.pi by ring, Real.cos_pi]; ring
    rw [torusDoubleSrw1D_def, Finset.sum_range_succ, Finset.sum_range_one, torusEigenvalue1D_zero,
      hlam]
    simp only [ZMod.val_zero, Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero,
      Real.exp_zero, one_mul, Nat.cast_ofNat]
    ring_nf
  rw [hlhs, hrhs]
  linarith [Real.exp_lt_exp.mpr (by norm_num : (-4 : ℝ) < -2)]

/-- General $d$-fold tensorization of `heatKernelMatrix (torusSrwRate d N)` into a coordinate
product of $1$-dimensional `heatKernelMatrix (torusSrwRate 1 N)` factors, valid for every `d N : ℕ`
with `[NeZero N]`. -/
theorem heatKernelMatrix_torusSrwRate_eq_prod {d N : ℕ} [NeZero N] (s : ℝ)
    (x y : Fin d → ZMod N) :
    heatKernelMatrix (torusSrwRate d N) s x y =
      ∏ i : Fin d, heatKernelMatrix (torusSrwRate 1 N) s (fun _ ↦ x i) (fun _ ↦ y i) := by
  rcases lt_trichotomy N 2 with hN1 | rfl | hN3
  · have hN : N = 1 := by have := NeZero.pos N; omega
    subst hN
    simp [heatKernelMatrix_torusSrwRate_one_eq_one]
  · rw [show s = 4 * (1 / 4 : ℝ) * s by ring,
      ← discreteTorusSrwKernel_two_eq_heatKernelMatrix_torusSrwRate,
      discreteTorusSrwKernel_eq_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← discreteTorusSrwKernel_one_dim_eq 2 (1 / 4) s
        (fun _ ↦ x i) (fun _ ↦ y i),
      discreteTorusSrwKernel_two_eq_heatKernelMatrix_torusSrwRate]
  · rw [← discreteTorusSrwKernel_half_eq_heatKernelMatrix_torusSrwRate hN3,
      discreteTorusSrwKernel_eq_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← discreteTorusSrwKernel_one_dim_eq N (1 / 2) s (fun _ ↦ x i) (fun _ ↦ y i),
      discreteTorusSrwKernel_half_eq_heatKernelMatrix_torusSrwRate hN3]

/-- For `3 ≤ N`, the $d$-dimensional double-rate torus heat kernel factors as the product of
`torusDoubleSrw1D N t (x i)` across all coordinates `i : Fin d`. -/
theorem heatKernelMatrix_torusSrwRate_two_mul_eq_prod {d N : ℕ} [NeZero N] (hN : 3 ≤ N) (t : ℝ)
    (x : Fin d → ZMod N) :
    heatKernelMatrix (torusSrwRate d N) (2 * t) x 0 =
      ∏ i : Fin d, torusDoubleSrw1D N t (x i) := by
  rw [heatKernelMatrix_torusSrwRate_eq_prod]
  exact Finset.prod_congr rfl fun i _ ↦ heatKernelMatrix_torusSrwRate_one_two_mul hN t (x i)

private lemma torusDoubleSrw1D_complex {N : ℕ} [NeZero N] (t : ℝ) (x : ZMod N) :
    ((torusDoubleSrw1D N t x : ℝ) : ℂ) =
      (N : ℂ)⁻¹ * ∑ z : ZMod N,
        ZMod.stdAddChar (x * z) * ((Real.exp (-2 * torusEigenvalue1D N z.val * t) : ℝ) : ℂ) := by
  have him_zero : ∑ z : ZMod N,
      (ZMod.stdAddChar (x * z)).im * Real.exp (-2 * torusEigenvalue1D N z.val * t) = 0 := by
    have hneg : (∑ z : ZMod N,
          (ZMod.stdAddChar (x * z)).im * Real.exp (-2 * torusEigenvalue1D N z.val * t)) =
        -∑ z : ZMod N,
          (ZMod.stdAddChar (x * z)).im * Real.exp (-2 * torusEigenvalue1D N z.val * t) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.neg (ZMod N))]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp only [Equiv.neg_apply, mul_neg, AddChar.map_neg_eq_inv, AddChar.inv_apply_eq_conj,
        Complex.conj_im, torusEigenvalue1D_val_neg, neg_mul]
    linarith
  have hN_im : ((N : ℂ)⁻¹).im = 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_im]
  have hN_re : ((N : ℂ)⁻¹).re = (N : ℝ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re]
  apply Complex.ext
  · rw [Complex.ofReal_re, Complex.mul_re, hN_re, hN_im, zero_mul, sub_zero, Complex.re_sum,
      torusDoubleSrw1D_eq_sum_zmod]
    congr 1
    exact Finset.sum_congr rfl fun z _ ↦ by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  · rw [Complex.ofReal_im, Complex.mul_im, hN_re, hN_im, zero_mul, add_zero, Complex.im_sum]
    have hsum : (∑ z : ZMod N,
        (ZMod.stdAddChar (x * z) *
          ((Real.exp (-2 * torusEigenvalue1D N z.val * t) : ℝ) : ℂ)).im) =
        ∑ z : ZMod N,
          (ZMod.stdAddChar (x * z)).im * Real.exp (-2 * torusEigenvalue1D N z.val * t) :=
      Finset.sum_congr rfl fun z _ ↦ by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    rw [hsum, him_zero, mul_zero]

/-- Multi-dimensional discrete torus Fourier transform of `heatKernelMatrix (torusSrwRate d N) t 0`:
for `3 ≤ N`, the `m`-th DFT coefficient equals `exp(-torusEigenvalue d N m * t)`. -/
theorem piDFT_heatKernelMatrix_torusSrwRate_zero {d N : ℕ} [NeZero N] (hN : 3 ≤ N) (t : ℝ)
    (m : Fin d → ZMod N) :
    ZMod.piDFT (fun x : Fin d → ZMod N ↦
        ((heatKernelMatrix (torusSrwRate d N) t 0 x : ℝ) : ℂ)) m =
      ((Real.exp (-torusEigenvalue d N m * t) : ℝ) : ℂ) := by
  let g : (Fin d → ZMod N) → ℂ := fun l ↦ ((Real.exp (-torusEigenvalue d N l * t) : ℝ) : ℂ)
  suffices hidft : (fun x : Fin d → ZMod N ↦
      ((heatKernelMatrix (torusSrwRate d N) t 0 x : ℝ) : ℂ)) = ZMod.piIDFT g by
    rw [hidft, ZMod.piDFT_piIDFT]
  ext x
  have hprod_re : heatKernelMatrix (torusSrwRate d N) t 0 x =
      ∏ i : Fin d, torusDoubleSrw1D N (t / 2) (x i) := by
    rw [heatKernelMatrix_torusSrwRate_symm]
    conv_lhs => rw [show t = 2 * (t / 2) by ring]
    exact heatKernelMatrix_torusSrwRate_two_mul_eq_prod hN (t / 2) x
  rw [hprod_re, Complex.ofReal_prod, ZMod.piIDFT_apply_sum]
  simp_rw [torusDoubleSrw1D_complex (t / 2), Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ← inv_pow]
  congr 1
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hexp_prod : (∏ i : Fin d,
        ZMod.stdAddChar (x i * l i) *
          ((Real.exp (-2 * torusEigenvalue1D N (l i).val * (t / 2)) : ℝ) : ℂ)) =
      (∏ i : Fin d, ZMod.stdAddChar (x i * l i)) *
        (∏ i : Fin d, ((Real.exp (-torusEigenvalue1D N (l i).val * t) : ℝ) : ℂ)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by congr 2; ring_nf
  have hchar : (∏ i : Fin d, ZMod.stdAddChar (x i * l i)) = ZMod.piAddChar N x l := by
    rw [ZMod.piAddChar_apply, dotProduct]
    suffices hmap : ∀ s : Finset (Fin d),
        (∏ i ∈ s, ZMod.stdAddChar (x i * l i)) = ZMod.stdAddChar (∑ i ∈ s, x i * l i) from
      hmap Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, AddChar.map_add_eq_mul, ih]
  rw [hexp_prod, hchar, ← Complex.ofReal_prod, ← Real.exp_sum]
  have hsum_lam : (∑ i : Fin d, -torusEigenvalue1D N (l i).val * t) =
      -torusEigenvalue d N l * t := by
    rw [torusEigenvalue_def, ← Finset.sum_mul, Finset.sum_neg_distrib, neg_mul]
  rw [hsum_lam, mul_comm]

/-- Multi-dimensional Plancherel expansion of the $L^2(\pi)$ relative variance of the heat kernel
for `3 ≤ N`:
$\sum_x \pi(x) (\pi_t(0, x) / \pi(x) - 1)^2 = \sum_{m \ne 0} e^{-2 \Lambda_m t}$. -/
theorem sum_torusUniform_mul_sq_div_sub_one_eq {d N : ℕ} [NeZero N] (hN : 3 ≤ N) (t : ℝ) :
    ∑ x : Fin d → ZMod N,
        torusUniform d N x *
          (heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x - 1) ^ 2 =
      ∑ m ∈ Finset.univ.erase (0 : Fin d → ZMod N),
        Real.exp (-2 * torusEigenvalue d N m * t) := by
  let f : EuclideanSpace ℂ (Fin d → ZMod N) := WithLp.toLp 2 fun x ↦
    (((heatKernelMatrix (torusSrwRate d N) t 0 x - torusUniform d N x) : ℝ) : ℂ)
  have hf_dft : ∀ m : Fin d → ZMod N,
      ZMod.piDFT (⇑f) m =
        if m = 0 then 0 else ((Real.exp (-torusEigenvalue d N m * t) : ℝ) : ℂ) := fun m ↦ by
    have hconst : ZMod.piDFT (fun _ : Fin d → ZMod N ↦ (1 : ℂ)) m =
        if m = 0 then ((N : ℂ) ^ d) else 0 := by
      rw [ZMod.piDFT_apply]
      simp_rw [mul_one, ZMod.star_piAddChar]
      have hm0 : ZMod.piAddChar N (-m) = 0 ↔ m = 0 := by
        rw [← ZMod.piAddChar_zero_left N (ι := Fin d),
          (ZMod.piAddChar_injective N).eq_iff, neg_eq_zero]
      rw [AddChar.sum_eq_ite _]
      simp only [hm0, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      split_ifs <;> simp
    have hsub_dft : ZMod.piDFT (⇑f) m =
        ZMod.piDFT (fun x ↦ ((heatKernelMatrix (torusSrwRate d N) t 0 x : ℝ) : ℂ)) m -
          (((N : ℝ) ^ d)⁻¹ : ℂ) * ZMod.piDFT (fun _ ↦ (1 : ℂ)) m := by
      rw [show (⇑f : (Fin d → ZMod N) → ℂ) =
          (fun x ↦ ((heatKernelMatrix (torusSrwRate d N) t 0 x : ℝ) : ℂ)) +
            (-(((N : ℝ) ^ d)⁻¹ : ℂ)) • fun _ ↦ (1 : ℂ) by ext x; simp [f, sub_eq_add_neg],
        ZMod.piDFT_add, ZMod.piDFT_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        neg_mul, ← sub_eq_add_neg]
    rw [hsub_dft, piDFT_heatKernelMatrix_torusSrwRate_zero hN t m, hconst]
    have hNd_ne : ((N : ℂ) ^ d) ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne N))
    split_ifs with hm
    · subst hm; simp [Complex.ofReal_natCast, inv_mul_cancel₀ hNd_ne]
    · simp
  have hplanch := ZMod.sum_norm_piDFT_sq_eq f
  rw [Fintype.card_fin, EuclideanSpace.norm_sq_eq] at hplanch
  have hlhs : (N : ℝ) ^ d * ∑ x : Fin d → ZMod N, ‖f x‖ ^ 2 =
      ∑ x : Fin d → ZMod N,
        torusUniform d N x *
          (heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x - 1) ^ 2 := by
    have hNd_pos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) d
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [f, Complex.norm_real, Real.norm_eq_abs, sq_abs, torusUniform_apply]
    field_simp [hNd_pos.ne']
  have hf0 : ZMod.piDFT (⇑f) 0 = 0 := by rw [hf_dft 0]; simp only [↓reduceIte]
  have hrhs : ∑ m : Fin d → ZMod N, ‖ZMod.piDFT (⇑f) m‖ ^ 2 =
      ∑ m ∈ Finset.univ.erase (0 : Fin d → ZMod N),
        Real.exp (-2 * torusEigenvalue d N m * t) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d → ZMod N)), hf0,
      norm_zero, sq, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hne := Finset.ne_of_mem_erase hm
    simp only [hf_dft m, hne, ↓reduceIte, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_natCast_mul]
    congr 1; push_cast; ring
  linarith

/-- Neighbor-difference representation of `torusDirichletForm` along the relative heat-kernel
density, valid for every `d N : ℕ` with `[NeZero N]` and every `t : ℝ`. -/
theorem torusDirichletForm_heatKernelMatrix_div_torusUniform_eq_sum_neighborFinset
    {d N : ℕ} [NeZero N] (t : ℝ) :
    torusDirichletForm d N
        (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x) =
      ((N : ℝ) ^ d / 2) *
        ∑ z ∈ (SimpleGraph.discreteTorusGraph d N).neighborFinset 0,
          (heatKernelMatrix (torusSrwRate d N) (2 * t) 0 0 -
            heatKernelMatrix (torusSrwRate d N) (2 * t) 0 z) := by
  have hsmul : (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x) =
      fun x ↦ (N : ℝ) ^ d * heatKernelMatrix (torusSrwRate d N) t 0 x := by
    ext x; simp [div_eq_inv_mul]
  have hd_lhs : HasDerivAt (fun s ↦ heatKernelMatrix (torusSrwRate d N) (s + t) 0 0)
      (jumpGenerator (torusSrwRate d N) (fun x ↦ heatKernelMatrix (torusSrwRate d N) (2 * t) 0 x)
        0) t := by
    have hc := HasDerivAt.comp (h₂ := fun s ↦ heatKernelMatrix (torusSrwRate d N) s 0 0)
      (h := fun s ↦ s + t) t
      (hasDerivAt_heatKernelMatrix_torusSrwRate_zero (d := d) (N := N) 0 (t + t))
      ((hasDerivAt_id' t).add_const t)
    exact hc.congr_deriv (by rw [← two_mul, mul_one])
  have hck : (fun s ↦ heatKernelMatrix (torusSrwRate d N) (s + t) 0 0) =
      fun s ↦ ∑ x : Fin d → ZMod N,
        heatKernelMatrix (torusSrwRate d N) t 0 x * heatKernelMatrix (torusSrwRate d N) s 0 x := by
    ext s
    rw [add_comm s t, heatKernelMatrix_add, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [heatKernelMatrix_torusSrwRate_symm s x 0]
  rw [hck] at hd_lhs
  have hd_rhs : HasDerivAt
      (fun s ↦ ∑ x : Fin d → ZMod N,
        heatKernelMatrix (torusSrwRate d N) t 0 x * heatKernelMatrix (torusSrwRate d N) s 0 x)
      (∑ x : Fin d → ZMod N, heatKernelMatrix (torusSrwRate d N) t 0 x *
        jumpGenerator (torusSrwRate d N) (fun y ↦ heatKernelMatrix (torusSrwRate d N) t 0 y) x)
      t :=
    HasDerivAt.fun_sum fun x _ ↦ (hasDerivAt_heatKernelMatrix_torusSrwRate_zero x t).const_mul _
  have hsum_eq := hd_rhs.unique hd_lhs
  have hNd : (N : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hsmul' : (fun x ↦ (N : ℝ) ^ d * heatKernelMatrix (torusSrwRate d N) t 0 x) =
      ((N : ℝ) ^ d) • fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x := rfl
  rw [hsmul, hsmul', torusDirichletForm_smul, ← torusDirichletForm_eq_neg_sum_mul_jumpGenerator]
  simp_rw [mul_neg, Finset.sum_neg_distrib]
  rw [hsum_eq, jumpGenerator_torusSrwRate_eq_sum_neighborFinset]
  have hneg_sum : ∀ A : Finset (Fin d → ZMod N), ∀ g : (Fin d → ZMod N) → ℝ,
      -((1 / 2 : ℝ) * ∑ z ∈ A, (g z - g 0)) = (1 / 2 : ℝ) * ∑ z ∈ A, (g 0 - g z) :=
    fun A g ↦ by
      have : ∑ z ∈ A, (g 0 - g z) = -∑ z ∈ A, (g z - g 0) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [this]; ring
  rw [hneg_sum]; field_simp [hNd]

/-- Product factorization of `torusDirichletForm` along the relative heat-kernel density for
`3 ≤ N`: $\mathcal{E}_{d, N}(\pi_t(0, \cdot) / \pi) = d N^d p_t(0)^{d-1}(p_t(0) - p_t(1))$. -/
theorem torusDirichletForm_heatKernelMatrix_div_torusUniform_eq_mul_sub {d N : ℕ} [NeZero N]
    (hN : 3 ≤ N) (t : ℝ) :
    torusDirichletForm d N
        (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x) =
      (d : ℝ) * (N : ℝ) ^ d * torusDoubleSrw1D N t 0 ^ (d - 1) *
        (torusDoubleSrw1D N t 0 - torusDoubleSrw1D N t 1) := by
  by_cases hd : d = 0
  · subst hd
    rw [Nat.cast_zero, zero_mul, zero_mul, zero_mul, torusDirichletForm_eq_zero_iff]
    intro x y; rw [Subsingleton.elim x y]
  · rw [torusDirichletForm_heatKernelMatrix_div_torusUniform_eq_sum_neighborFinset]
    let e : Fin d × Bool ≃ (SimpleGraph.discreteTorusGraph d N).neighborFinset 0 :=
      (SimpleGraph.discreteTorusNeighborEquiv hN 0).trans
        (Equiv.subtypeEquivRight fun _ ↦
          (SimpleGraph.mem_neighborSet _ _ _).trans (SimpleGraph.mem_neighborFinset _ _ _).symm)
    have hbij : ∑ z ∈ (SimpleGraph.discreteTorusGraph d N).neighborFinset 0,
          (heatKernelMatrix (torusSrwRate d N) (2 * t) 0 0 -
            heatKernelMatrix (torusSrwRate d N) (2 * t) 0 z) =
        ∑ p : Fin d × Bool,
          (heatKernelMatrix (torusSrwRate d N) (2 * t) 0 0 -
            heatKernelMatrix (torusSrwRate d N) (2 * t) 0
              ((SimpleGraph.discreteTorusNeighborEquiv hN 0 p : _).val)) := by
      rw [← Finset.sum_attach ((SimpleGraph.discreteTorusGraph d N).neighborFinset 0)]
      exact (Fintype.sum_equiv e _ _ fun _ ↦ rfl).symm
    have h00 : heatKernelMatrix (torusSrwRate d N) (2 * t) 0 0 =
        torusDoubleSrw1D N t 0 ^ d := by
      rw [heatKernelMatrix_torusSrwRate_two_mul_eq_prod hN]; simp [Finset.prod_const]
    have hstep : ∀ p : Fin d × Bool,
        heatKernelMatrix (torusSrwRate d N) (2 * t) 0
            ((SimpleGraph.discreteTorusNeighborEquiv hN 0 p : _).val) =
          torusDoubleSrw1D N t 0 ^ (d - 1) * torusDoubleSrw1D N t 1 := by
      rintro ⟨i, b⟩
      rw [heatKernelMatrix_torusSrwRate_symm, heatKernelMatrix_torusSrwRate_two_mul_eq_prod hN,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [SimpleGraph.discreteTorusNeighborEquiv_apply, Pi.zero_apply, zero_add,
        Function.update_self]
      have hb : torusDoubleSrw1D N t (if b then 1 else -1) = torusDoubleSrw1D N t 1 := by
        cases b <;> simp
      have hrest : (∏ j ∈ Finset.univ.erase i,
            torusDoubleSrw1D N t (Function.update (0 : Fin d → ZMod N) i
              (if b then 1 else -1) j)) =
          torusDoubleSrw1D N t 0 ^ (d - 1) := by
        rw [Finset.prod_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), Pi.zero_apply],
          Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin]
      rw [hb, hrest, mul_comm]
    have hpow : torusDoubleSrw1D N t 0 ^ d =
        torusDoubleSrw1D N t 0 ^ (d - 1) * torusDoubleSrw1D N t 0 := by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hd), pow_succ]
    rw [hbij]
    simp_rw [h00, hstep, hpow, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    ring

/-- Exact $L^2(\pi)$ variance dissipation ODE, valid for every `d N : ℕ` with `[NeZero N]` and
every `t : ℝ`. -/
theorem hasDerivAt_sum_torusUniform_mul_sq_div_sub_one {d N : ℕ} [NeZero N] (t : ℝ) :
    HasDerivAt
      (fun s ↦ ∑ x : Fin d → ZMod N,
        torusUniform d N x *
          (heatKernelMatrix (torusSrwRate d N) s 0 x / torusUniform d N x - 1) ^ 2)
      (-2 * torusDirichletForm d N
        (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x)) t := by
  let h : ℝ → (Fin d → ZMod N) → ℝ :=
    fun s x ↦ heatKernelMatrix (torusSrwRate d N) s 0 x / torusUniform d N x
  have hh_eq : ∀ s, h s = ((N : ℝ) ^ d) • heatKernelMatrix (torusSrwRate d N) s 0 := fun s ↦ by
    ext x; simp [h, div_eq_inv_mul]
  have hh_deriv : ∀ x : Fin d → ZMod N,
      HasDerivAt (fun s ↦ h s x) (jumpGenerator (torusSrwRate d N) (h t) x) t := fun x ↦ by
    have hd := (hasDerivAt_heatKernelMatrix_torusSrwRate_zero x t).const_mul ((N : ℝ) ^ d)
    have hfn : (fun s ↦ (N : ℝ) ^ d * heatKernelMatrix (torusSrwRate d N) s 0 x) =
        fun s ↦ h s x := by ext s; simp [h, div_eq_inv_mul]
    have hgen : (N : ℝ) ^ d *
        jumpGenerator (torusSrwRate d N) (heatKernelMatrix (torusSrwRate d N) t 0) x =
        jumpGenerator (torusSrwRate d N) (h t) x := by
      rw [hh_eq t, jumpGenerator_smul, Pi.smul_apply, smul_eq_mul]
    rwa [hfn, hgen] at hd
  have hsum_deriv : HasDerivAt
      (fun s ↦ ∑ x : Fin d → ZMod N, torusUniform d N x * (h s x - 1) ^ 2)
      (∑ x : Fin d → ZMod N,
        torusUniform d N x * (2 * (h t x - 1) * jumpGenerator (torusSrwRate d N) (h t) x)) t := by
    refine HasDerivAt.fun_sum fun x _ ↦ ?_
    have hsq : HasDerivAt (fun s ↦ (h s x - 1) ^ 2)
        (2 * (h t x - 1) * jumpGenerator (torusSrwRate d N) (h t) x) t := by
      simpa using HasDerivAt.fun_pow ((hh_deriv x).sub_const 1) 2
    exact hsq.const_mul (torusUniform d N x)
  refine hsum_deriv.congr_deriv ?_
  rw [← torusDirichletForm_eq_neg_sum_mul_jumpGenerator]
  have hsplit : (∑ x : Fin d → ZMod N,
        torusUniform d N x * (2 * (h t x - 1) * jumpGenerator (torusSrwRate d N) (h t) x)) =
      -2 * (((N : ℝ) ^ d)⁻¹ *
        ∑ x : Fin d → ZMod N, h t x * (-jumpGenerator (torusSrwRate d N) (h t) x)) -
        2 * ((N : ℝ) ^ d)⁻¹ * ∑ x : Fin d → ZMod N, jumpGenerator (torusSrwRate d N) (h t) x := by
    simp_rw [torusUniform_apply, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, sum_jumpGenerator_torusSrwRate (h t), mul_zero, sub_zero]

/-- Multi-dimensional spectral cosine/exponential expansion of `torusDirichletForm` along the
relative heat-kernel density for `3 ≤ N`:
$\mathcal{E}_{d, N}(\pi_t(0, \cdot) / \pi) = \sum_{m \ne 0} \Lambda_m e^{-2 \Lambda_m t}$. -/
theorem torusDirichletForm_heatKernelMatrix_div_torusUniform_eq {d N : ℕ} [NeZero N]
    (hN : 3 ≤ N) (t : ℝ) :
    torusDirichletForm d N
        (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x) =
      ∑ m ∈ Finset.univ.erase (0 : Fin d → ZMod N),
        torusEigenvalue d N m * Real.exp (-2 * torusEigenvalue d N m * t) := by
  have hd1 := hasDerivAt_sum_torusUniform_mul_sq_div_sub_one (d := d) (N := N) t
  rw [funext (sum_torusUniform_mul_sq_div_sub_one_eq hN)] at hd1
  have hd2 : HasDerivAt
      (fun s ↦ ∑ m ∈ Finset.univ.erase (0 : Fin d → ZMod N),
        Real.exp (-2 * torusEigenvalue d N m * s))
      (∑ m ∈ Finset.univ.erase (0 : Fin d → ZMod N),
        (-2 * torusEigenvalue d N m) * Real.exp (-2 * torusEigenvalue d N m * t)) t := by
    refine HasDerivAt.fun_sum fun m _ ↦ ?_
    have hexp := (((hasDerivAt_id' t).const_mul (-2 * torusEigenvalue d N m)).exp)
    exact hexp.congr_deriv (by ring)
  have heq := hd1.unique hd2
  have hpull : (∑ m ∈ Finset.univ.erase (0 : Fin d → ZMod N),
        (-2 * torusEigenvalue d N m) * Real.exp (-2 * torusEigenvalue d N m * t)) =
      -2 * ∑ m ∈ Finset.univ.erase (0 : Fin d → ZMod N),
        torusEigenvalue d N m * Real.exp (-2 * torusEigenvalue d N m * t) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

private lemma tendsto_sum_finset {α ι : Type*} (s : Finset ι) {f : ι → α → ℝ}
    {a : ι → ℝ} {l : Filter α} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact (hf j (Finset.mem_insert_self j s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_prod_finset {α ι : Type*} (s : Finset ι) {f : ι → α → ℝ}
    {a : ι → ℝ} {l : Filter α} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (a i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (nhds (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert j s hj ih =>
      simp_rw [Finset.prod_insert hj]
      exact (hf j (Finset.mem_insert_self j s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_heatKernelMatrix_torusSrwRate_one_atTop {N : ℕ} [NeZero N]
    (x y : Fin 1 → ZMod N) :
    Tendsto (fun t : ℝ ↦ heatKernelMatrix (torusSrwRate 1 N) t x y)
      atTop (nhds ((N : ℝ)⁻¹)) := by
  by_cases hN1 : N = 1
  · subst hN1
    have hrate : torusSrwRate 1 1 = 0 := by
      ext u v; simp [Subsingleton.elim u v]
    have hconst : ∀ t : ℝ, heatKernelMatrix (torusSrwRate 1 1) t x y = 1 := fun t ↦ by
      rw [Subsingleton.elim x y, heatKernelMatrix_apply_eq_jumpSemigroup, hrate,
        jumpSemigroup_zero_left]
      simp
    simp_rw [hconst, Nat.cast_one, inv_one]
    exact tendsto_const_nhds
  · by_cases hN2 : N = 2
    · subst hN2
      simp_rw [heatKernelMatrix_torusSrwRate_one_two]
      have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      by_cases hxy0 : (x - y) 0 = 0
      · simp only [hxy0, ↓reduceIte]
        simpa [one_div] using (hexp0.const_add 1).div_const 2
      · simp only [hxy0, ↓reduceIte]
        simpa [one_div] using (hexp0.const_sub 1).div_const 2
    · have hN3 : 3 ≤ N := by have := NeZero.pos N; omega
      have hform : ∀ t : ℝ, heatKernelMatrix (torusSrwRate 1 N) t x y =
          torusDoubleSrw1D N (t / 2) (x 0 - y 0) := fun t ↦ by
        conv_lhs => rw [show t = 2 * (t / 2) by ring]
        exact heatKernelMatrix_torusSrwRate_one_two_mul_sub hN3 (t / 2) x y
      simp_rw [hform, torusDoubleSrw1D_def]
      have hlim_sum : Tendsto
          (fun t : ℝ ↦ ∑ j ∈ Finset.range N,
            Real.cos (2 * Real.pi * ((x 0 - y 0).val : ℝ) * (j : ℝ) / (N : ℝ)) *
              Real.exp (-2 * torusEigenvalue1D N j * (t / 2)))
          atTop (nhds 1) := by
        have h0_mem : 0 ∈ Finset.range N := Finset.mem_range.mpr (NeZero.pos N)
        have hsplit : ∀ t : ℝ,
            (∑ j ∈ Finset.range N,
              Real.cos (2 * Real.pi * ((x 0 - y 0).val : ℝ) * (j : ℝ) / (N : ℝ)) *
                Real.exp (-2 * torusEigenvalue1D N j * (t / 2))) =
            1 + ∑ j ∈ (Finset.range N).erase 0,
              Real.cos (2 * Real.pi * ((x 0 - y 0).val : ℝ) * (j : ℝ) / (N : ℝ)) *
                Real.exp (-torusEigenvalue1D N j * t) := fun t ↦ by
          rw [← Finset.add_sum_erase _ _ h0_mem]
          simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, torusEigenvalue1D_zero,
            zero_mul, Real.exp_zero, mul_one, add_right_inj]
          exact Finset.sum_congr rfl fun _ _ ↦ by congr 2; ring
        simp_rw [hsplit]
        suffices herase : Tendsto
            (fun t : ℝ ↦ ∑ j ∈ (Finset.range N).erase 0,
              Real.cos (2 * Real.pi * ((x 0 - y 0).val : ℝ) * (j : ℝ) / (N : ℝ)) *
                Real.exp (-torusEigenvalue1D N j * t))
            atTop (nhds 0) by simpa using herase.const_add 1
        have hterm_j : ∀ j ∈ (Finset.range N).erase 0,
            Tendsto (fun t : ℝ ↦
              Real.cos (2 * Real.pi * ((x 0 - y 0).val : ℝ) * (j : ℝ) / (N : ℝ)) *
                Real.exp (-torusEigenvalue1D N j * t)) atTop (nhds 0) := fun j hj ↦ by
          have hpos : 0 < torusEigenvalue1D N j :=
            torusEigenvalue1D_pos (Nat.one_le_iff_ne_zero.mpr (Finset.ne_of_mem_erase hj))
              (Finset.mem_range.mp (Finset.mem_of_mem_erase hj))
          have hlin : Tendsto (fun t : ℝ ↦ torusEigenvalue1D N j * t) atTop atTop :=
            Filter.tendsto_atTop_atTop.mpr fun b ↦
              ⟨b / torusEigenvalue1D N j, fun t ht ↦ by
                have := mul_le_mul_of_nonneg_left ht hpos.le
                rwa [mul_div_cancel₀ _ hpos.ne'] at this⟩
          have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-torusEigenvalue1D N j * t)) atTop (nhds 0) :=
            (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hlin)).congr
              fun t ↦ by simp [neg_mul]
          simpa using hexp.const_mul
            (Real.cos (2 * Real.pi * ((x 0 - y 0).val : ℝ) * (j : ℝ) / (N : ℝ)))
        simpa using tendsto_sum_finset ((Finset.range N).erase 0) hterm_j
      simpa using hlim_sum.const_mul (N : ℝ)⁻¹

/-- Ergodic convergence of `heatKernelMatrix (torusSrwRate d N) t x y` to the uniform mass
`((N : ℝ) ^ d)⁻¹` as `t → ∞`, valid for every `d N : ℕ` with `[NeZero N]`. -/
theorem tendsto_heatKernelMatrix_torusSrwRate_atTop {d N : ℕ} [NeZero N]
    (x y : Fin d → ZMod N) :
    Tendsto (fun t : ℝ ↦ heatKernelMatrix (torusSrwRate d N) t x y)
      atTop (nhds (((N : ℝ) ^ d)⁻¹)) := by
  rw [funext fun t ↦ heatKernelMatrix_torusSrwRate_eq_prod t x y]
  simpa [inv_pow] using tendsto_prod_finset (Finset.univ : Finset (Fin d)) fun i _ ↦
    tendsto_heatKernelMatrix_torusSrwRate_one_atTop (N := N) (fun _ ↦ x i) (fun _ ↦ y i)

private lemma hasDerivAt_neg_sum_torusUniform_mul_sq_div_sub_one {d N : ℕ} [NeZero N] (t : ℝ) :
    HasDerivAt
      (fun s ↦ -∑ x : Fin d → ZMod N,
        torusUniform d N x *
          (heatKernelMatrix (torusSrwRate d N) s 0 x / torusUniform d N x - 1) ^ 2)
      (2 * torusDirichletForm d N
        (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x)) t := by
  have hd := (hasDerivAt_sum_torusUniform_mul_sq_div_sub_one (d := d) (N := N) t).fun_neg
  exact hd.congr_deriv (by ring)

private lemma tendsto_neg_sum_torusUniform_mul_sq_div_sub_one_atTop (d N : ℕ) [NeZero N] :
    Tendsto
      (fun t : ℝ ↦ -∑ x : Fin d → ZMod N,
        torusUniform d N x *
          (heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x - 1) ^ 2)
      atTop (nhds 0) := by
  suffices hV0 : Tendsto
      (fun t : ℝ ↦ ∑ x : Fin d → ZMod N,
        torusUniform d N x *
          (heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x - 1) ^ 2)
      atTop (nhds 0) by simpa using hV0.neg
  have hterm : ∀ x ∈ (Finset.univ : Finset (Fin d → ZMod N)),
      Tendsto (fun t : ℝ ↦ torusUniform d N x *
        (heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x - 1) ^ 2)
        atTop (nhds 0) := fun x _ ↦ by
    have hNd_ne : ((N : ℝ) ^ d) ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne N))
    have hdiv : Tendsto
        (fun t : ℝ ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x)
        atTop (nhds 1) := by
      have h1 : (((N : ℝ) ^ d)⁻¹) / torusUniform d N x = 1 := by
        rw [torusUniform_apply, div_self (inv_ne_zero hNd_ne)]
      rw [← h1]
      exact (tendsto_heatKernelMatrix_torusSrwRate_atTop 0 x).div_const (torusUniform d N x)
    simpa using ((hdiv.sub_const 1).pow 2).const_mul (torusUniform d N x)
  simpa using tendsto_sum_finset Finset.univ hterm

/-- Integrability of `2 * torusDirichletForm` along the relative heat-kernel trajectory on
`Set.Ioi 0`, valid for every `d N : ℕ` with `[NeZero N]`. -/
theorem integrableOn_two_mul_torusDirichletForm_heatKernelMatrix (d N : ℕ) [NeZero N] :
    IntegrableOn
      (fun t : ℝ ↦ 2 * torusDirichletForm d N
        (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x))
      (Set.Ioi 0) :=
  MeasureTheory.integrableOn_Ioi_deriv_of_nonneg'
    (fun t _ ↦ hasDerivAt_neg_sum_torusUniform_mul_sq_div_sub_one t)
    (fun _ _ ↦ mul_nonneg zero_le_two (torusDirichletForm_nonneg d N _))
    (tendsto_neg_sum_torusUniform_mul_sq_div_sub_one_atTop d N)

/-- Exact improper integral identity $\int_0^\infty 2\,\mathcal{E}_{d, N}(\pi_t(0, \cdot) /
\pi)\,\mathrm{d}t = N^d - 1$, valid for every `d N : ℕ` with `[NeZero N]`. -/
theorem integral_Ioi_two_mul_torusDirichletForm_heatKernelMatrix (d N : ℕ) [NeZero N] :
    (∫ t in Set.Ioi (0 : ℝ), 2 * torusDirichletForm d N
        (fun x ↦ heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x)) =
      (N : ℝ) ^ d - 1 := by
  let V : ℝ → ℝ := fun t ↦ ∑ x : Fin d → ZMod N,
    torusUniform d N x *
      (heatKernelMatrix (torusSrwRate d N) t 0 x / torusUniform d N x - 1) ^ 2
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (g := fun t ↦ -V t) (a := 0) (l := 0)
    (fun t _ ↦ hasDerivAt_neg_sum_torusUniform_mul_sq_div_sub_one t)
    (fun _ _ ↦ mul_nonneg zero_le_two (torusDirichletForm_nonneg d N _))
    (tendsto_neg_sum_torusUniform_mul_sq_div_sub_one_atTop d N)
  have hV_zero : V 0 = (N : ℝ) ^ d - 1 := by
    have hNd_ne : ((N : ℝ) ^ d) ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne N))
    simp only [V, heatKernelMatrix_zero, torusUniform_apply]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin d → ZMod N))]
    have herase : ∑ x ∈ Finset.univ.erase (0 : Fin d → ZMod N),
        ((N : ℝ) ^ d)⁻¹ * ((1 : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ) 0 x /
          ((N : ℝ) ^ d)⁻¹ - 1) ^ 2 =
        ((N : ℝ) ^ d - 1) * ((N : ℝ) ^ d)⁻¹ := by
      have hterm : ∀ x ∈ Finset.univ.erase (0 : Fin d → ZMod N),
          ((N : ℝ) ^ d)⁻¹ * ((1 : Matrix (Fin d → ZMod N) (Fin d → ZMod N) ℝ) 0 x /
            ((N : ℝ) ^ d)⁻¹ - 1) ^ 2 = ((N : ℝ) ^ d)⁻¹ := fun x hx ↦ by
        simp [(Finset.ne_of_mem_erase hx).symm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
        ZMod.card, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (Nat.one_le_pow d N (NeZero.pos N)), Nat.cast_pow, Nat.cast_one]
    rw [herase]
    simp only [Matrix.one_apply_eq, div_inv_eq_mul, one_mul]
    field_simp [hNd_ne]; ring
  linarith

end SpectralAndDissipation


end ProbabilityTheory

end
