module

public import PaperLib.Analysis.Harmonic.Polyharmonic
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.NumberTheory.Harmonic.Defs
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Basic

import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.Analysis.SpecialFunctions.Pow.Regularization
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Polyharmonic Fundamental Solutions on Euclidean Space

This module constructs and verifies the normalized fundamental solutions $\mathcal{G}_k^d(x, x')$
for the polyharmonic operator $(-\Delta)^k$ on `EuclideanSpace ℝ (Fin d)` for all $d \ge 1$ and
$k \ge 1$, proved under standard Lean axioms.

In even dimensions $d = 2m$ with $k \ge m$, the kernel is logarithmic with harmonic-number shift
$\beta_{p, d} = \frac{1}{2}(H_p + H_{d/2 + p - 1} - H_{d/2 - 1})$; otherwise it is a pure power
law $\|x - x'\|^{2k - d}$ weighted by $\Gamma(d/2 - k)$. At $k = 1$, this bridges directly to
`TauCeti.planarNewtonianKernel` ($d = 2$) and `TauCeti.newtonianKernel` ($d \ge 3$).

## Main declarations

* `Real.polyharmonicBeta`: harmonic-number shift $\beta_{p, d}$ with `polyharmonicBeta_def`,
  `polyharmonicBeta_zero_left`, `polyharmonicBeta_succ_left`.
* `InnerProductSpace.polyharmonicFundamental`: normalized fundamental solution $\mathcal{G}_k^d$
  guarded by $0$ on the diagonal, with `_def`, `_self`, `_comm`, `_of_ne_even_ge`,
  `_of_ne_not_even_ge`, translation and orthogonal invariance, and $k = 1$ Newtonian bridges.
* `InnerProductSpace.contDiffAt_polyharmonicFundamental`,
  `InnerProductSpace.laplacian_polyharmonicFundamental_succ`,
  `InnerProductSpace.iteratedLaplacian_polyharmonicFundamental_eq_zero`,
  `InnerProductSpace.polyharmonicOnNhd_polyharmonicFundamental`: off-diagonal smoothness,
  $-\Delta \mathcal{G}_{k+1}^d = \mathcal{G}_k^d$, and $k$-polyharmonicity on $\{x'\}^c$.
* `InnerProductSpace.locallyIntegrable_polyharmonicFundamental`,
  `InnerProductSpace.integral_neg_laplacian_mul_polyharmonicFundamental_succ`,
  `InnerProductSpace.integral_iteratedLaplacian_mul_polyharmonicFundamental`,
  `InnerProductSpace.polyharmonicFundamental_distribution_eq`,
  `InnerProductSpace.polyharmonicFundamental_distribution_apply`: local integrability and the
  distributional identity $(-\Delta)^k \mathcal{G}_k^d(\cdot, x') = \delta_{x'}$.

## Source correspondence

* `sec:pde-polyharmonic-fundamental` — module overview.
* `def:pde-polyharmonic-beta` — `Real.polyharmonicBeta`, `Real.polyharmonicBeta_def`,
  `Real.polyharmonicBeta_zero_left`, `Real.polyharmonicBeta_succ_left`.
* `def:pde-polyharmonic-fundamental` — `InnerProductSpace.polyharmonicFundamental`, `_def`,
  `_self`, `_comm`, `_of_ne_even_ge`, `_of_ne_not_even_ge`, `_add_right`, `_sub_zero`,
  `_map_linearIsometryEquiv`.
* `prop:pde-polyharmonic-newtonian-bridges` —
  `InnerProductSpace.polyharmonicFundamental_one_two_eq_planarNewtonianKernel`,
  `InnerProductSpace.polyharmonicFundamental_one_of_three_le_eq_newtonianKernel`,
  `InnerProductSpace.polyharmonicFundamental_one_one`.
* `thm:pde-polyharmonic-fundamental-laplacian` —
  `InnerProductSpace.contDiffAt_polyharmonicFundamental`,
  `InnerProductSpace.laplacian_polyharmonicFundamental_succ`,
  `InnerProductSpace.iteratedLaplacian_polyharmonicFundamental_eq_zero`,
  `InnerProductSpace.polyharmonicOnNhd_polyharmonicFundamental`.
* `thm:pde-polyharmonic-fundamental-distributional` —
  `InnerProductSpace.locallyIntegrable_polyharmonicFundamental`,
  `InnerProductSpace.integral_neg_laplacian_mul_polyharmonicFundamental_succ`,
  `InnerProductSpace.integral_iteratedLaplacian_mul_polyharmonicFundamental`,
  `InnerProductSpace.polyharmonicFundamental_distribution_eq`,
  `InnerProductSpace.polyharmonicFundamental_distribution_apply`.
* `prop:pde-polyharmonic-fundamental-witnesses` —
  `Real.polyharmonicBeta_one_two`, `Real.polyharmonicBeta_one_four`,
  `InnerProductSpace.polyharmonicFundamental_two_two_of_ne`,
  `InnerProductSpace.polyharmonicFundamental_four_two_of_ne`,
  `InnerProductSpace.polyharmonicFundamental_three_one`,
  `InnerProductSpace.polyharmonicFundamental_two_two_half_neg`,
  `InnerProductSpace.polyharmonicFundamental_four_two_half_pos`.

## References

* Howard S. Cohl, *Fourier expansions for a logarithmic fundamental solution of the polyharmonic
  equation*, arXiv:1202.1811 (2012) (source licensed under CC-PDDC).
-/

public section

noncomputable section

/-! ## Harmonic-Number Shift Constant $\beta_{p, d}$ -/

namespace Real

/-- The harmonic-number shift constant
`β_{p, d} = (H_p + H_{d/2 + p - 1} - H_{d/2 - 1}) / 2` appearing in the logarithmic fundamental
solution of `(-Δ)^k` in even dimension `d` with `p = k - d / 2`. -/
def polyharmonicBeta (p d : ℕ) : ℝ :=
  ((harmonic p + harmonic (d / 2 + p - 1) - harmonic (d / 2 - 1) : ℚ) : ℝ) / 2

/-- Definitional unfolding of `Real.polyharmonicBeta`. -/
theorem polyharmonicBeta_def (p d : ℕ) :
    polyharmonicBeta p d =
      ((harmonic p + harmonic (d / 2 + p - 1) - harmonic (d / 2 - 1) : ℚ) : ℝ) / 2 := by
  rw [polyharmonicBeta]

/-- At `p = 0`, the harmonic-number shift vanishes identically in every dimension `d`. -/
@[simp, grind =]
theorem polyharmonicBeta_zero_left (d : ℕ) : polyharmonicBeta 0 d = 0 := by
  simp [polyharmonicBeta_def]

/-- Incrementing `p` in even dimension `d ≥ 2` increases `polyharmonicBeta p d` by
`(1 / (p + 1) + 1 / (d / 2 + p)) / 2`. -/
theorem polyharmonicBeta_succ_left {p d : ℕ} (hd : Even d) (hd2 : 2 ≤ d) :
    polyharmonicBeta (p + 1) d - polyharmonicBeta p d =
      (1 / ((p + 1 : ℕ) : ℝ) + 1 / ((d / 2 + p : ℕ) : ℝ)) / 2 := by
  rcases hd with ⟨m, rfl⟩
  have hdiv : (m + m) / 2 = m := by omega
  rw [polyharmonicBeta_def, polyharmonicBeta_def, hdiv,
    show m + (p + 1) - 1 = (m + p - 1) + 1 by omega, harmonic_succ (m + p - 1), harmonic_succ p,
    show m + p - 1 + 1 = m + p by omega]
  push_cast; ring

/-- Concrete evaluation `polyharmonicBeta 1 2 = 1`. -/
@[simp]
theorem polyharmonicBeta_one_two : polyharmonicBeta 1 2 = 1 := by
  rw [polyharmonicBeta_def]; norm_num [harmonic_succ]

/-- Concrete evaluation `polyharmonicBeta 1 4 = 3 / 4`. -/
@[simp]
theorem polyharmonicBeta_one_four : polyharmonicBeta 1 4 = 3 / 4 := by
  rw [polyharmonicBeta_def]; norm_num [harmonic_succ]

end Real

/-! ## Normalized Polyharmonic Fundamental Solution $\mathcal{G}_k^d$ -/

namespace InnerProductSpace

open Filter Gradient InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace
open Topology
open scoped ContDiff Distributions RealInnerProductSpace

/-- The normalized fundamental solution $\mathcal{G}_k^d(x, x')$ of $(-\Delta)^k$ on
`EuclideanSpace ℝ (Fin d)`, guarded by `0` on the diagonal `x = x'`.

When `Even d ∧ d / 2 ≤ k`, this is the logarithmic kernel
`(-1)^{k + d/2 + 1} ‖x - x'‖^{2k - d} / ((k - 1)! (k - d/2)! 2^{2k - 1} π^{d/2}) *`
`(log ‖x - x'‖ - β_{k - d/2, d})`. Otherwise, it is the pure power-law kernel
`Γ(d/2 - k) ‖x - x'‖^{2k - d} / ((k - 1)! 2^{2k} π^{d/2})`. -/
def polyharmonicFundamental (d k : ℕ) (x x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if x = x' then 0
  else if Even d ∧ d / 2 ≤ k then
    (-1 : ℝ) ^ (k + d / 2 + 1) * ‖x - x'‖ ^ (2 * k - d) /
      ((Nat.factorial (k - 1) : ℝ) * (Nat.factorial (k - d / 2) : ℝ) *
        (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ ((d : ℝ) / 2)) *
      (Real.log ‖x - x'‖ - Real.polyharmonicBeta (k - d / 2) d)
  else
    Real.Gamma ((d : ℝ) / 2 - (k : ℝ)) * ‖x - x'‖ ^ ((2 * k : ℤ) - d) /
      ((Nat.factorial (k - 1) : ℝ) * (2 : ℝ) ^ (2 * k) * Real.pi ^ ((d : ℝ) / 2))

/-- Definitional unfolding of `InnerProductSpace.polyharmonicFundamental`. -/
theorem polyharmonicFundamental_def (d k : ℕ) (x x' : EuclideanSpace ℝ (Fin d)) :
    polyharmonicFundamental d k x x' =
      if x = x' then 0
      else if Even d ∧ d / 2 ≤ k then
        (-1 : ℝ) ^ (k + d / 2 + 1) * ‖x - x'‖ ^ (2 * k - d) /
          ((Nat.factorial (k - 1) : ℝ) * (Nat.factorial (k - d / 2) : ℝ) *
            (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ ((d : ℝ) / 2)) *
          (Real.log ‖x - x'‖ - Real.polyharmonicBeta (k - d / 2) d)
      else
        Real.Gamma ((d : ℝ) / 2 - (k : ℝ)) * ‖x - x'‖ ^ ((2 * k : ℤ) - d) /
          ((Nat.factorial (k - 1) : ℝ) * (2 : ℝ) ^ (2 * k) * Real.pi ^ ((d : ℝ) / 2)) := by
  rw [polyharmonicFundamental]

/-- On the diagonal `x = x'`, `polyharmonicFundamental` vanishes by definition. -/
@[simp, grind =]
theorem polyharmonicFundamental_self (d k : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    polyharmonicFundamental d k x x = 0 := by simp [polyharmonicFundamental_def]

/-- Symmetry of the fundamental solution kernel under swapping `x` and `x'`. -/
theorem polyharmonicFundamental_comm (d k : ℕ) (x x' : EuclideanSpace ℝ (Fin d)) :
    polyharmonicFundamental d k x x' = polyharmonicFundamental d k x' x := by
  rw [polyharmonicFundamental_def, polyharmonicFundamental_def]
  by_cases h : x = x'
  · subst h; simp
  · simp only [h, Ne.symm h, ↓reduceIte, norm_sub_rev]

/-- Explicit off-diagonal formula in the logarithmic regime `Even d` and `d / 2 ≤ k`. -/
theorem polyharmonicFundamental_of_ne_even_ge {d k : ℕ} (hd : Even d) (hdk : d / 2 ≤ k)
    {x x' : EuclideanSpace ℝ (Fin d)} (hxx' : x ≠ x') :
    polyharmonicFundamental d k x x' =
      (-1 : ℝ) ^ (k + d / 2 + 1) * ‖x - x'‖ ^ (2 * k - d) /
        ((Nat.factorial (k - 1) : ℝ) * (Nat.factorial (k - d / 2) : ℝ) *
          (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ ((d : ℝ) / 2)) *
        (Real.log ‖x - x'‖ - Real.polyharmonicBeta (k - d / 2) d) := by
  rw [polyharmonicFundamental_def, ite_eq_right_iff.mpr (fun h ↦ (hxx' h).elim),
    ite_eq_left_iff.mpr (fun h ↦ (h ⟨hd, hdk⟩).elim)]

/-- Explicit off-diagonal formula in the power-law regime `¬ (Even d ∧ d / 2 ≤ k)`. -/
theorem polyharmonicFundamental_of_ne_not_even_ge {d k : ℕ} (h : ¬ (Even d ∧ d / 2 ≤ k))
    {x x' : EuclideanSpace ℝ (Fin d)} (hxx' : x ≠ x') :
    polyharmonicFundamental d k x x' =
      Real.Gamma ((d : ℝ) / 2 - (k : ℝ)) * ‖x - x'‖ ^ ((2 * k : ℤ) - d) /
        ((Nat.factorial (k - 1) : ℝ) * (2 : ℝ) ^ (2 * k) * Real.pi ^ ((d : ℝ) / 2)) := by
  rw [polyharmonicFundamental_def, ite_eq_right_iff.mpr (fun h0 ↦ (hxx' h0).elim),
    ite_eq_right_iff.mpr (fun h0 ↦ (h h0).elim)]

/-- Translation invariance of `polyharmonicFundamental`. -/
theorem polyharmonicFundamental_add_right (d k : ℕ) (x x' a : EuclideanSpace ℝ (Fin d)) :
    polyharmonicFundamental d k (x + a) (x' + a) = polyharmonicFundamental d k x x' := by
  rw [polyharmonicFundamental_def, polyharmonicFundamental_def]
  simp only [add_left_inj, add_sub_add_right_eq_sub]

/-- Reduction of the pole `x'` to `0` by translation. -/
theorem polyharmonicFundamental_sub_zero (d k : ℕ) (x x' : EuclideanSpace ℝ (Fin d)) :
    polyharmonicFundamental d k (x - x') 0 = polyharmonicFundamental d k x x' := by
  simpa using (polyharmonicFundamental_add_right d k (x - x') 0 x').symm

/-- Orthogonal invariance of `polyharmonicFundamental`. -/
theorem polyharmonicFundamental_map_linearIsometryEquiv (d k : ℕ)
    (e : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x x' : EuclideanSpace ℝ (Fin d)) :
    polyharmonicFundamental d k (e x) (e x') = polyharmonicFundamental d k x x' := by
  rw [polyharmonicFundamental_def, polyharmonicFundamental_def]
  simp only [e.injective.eq_iff, ← map_sub, e.norm_map]

/-! ## Consistency Bridges at `k = 1` -/

/-- In dimension `d = 2` and order `k = 1`, `polyharmonicFundamental 2 1` agrees with
`TauCeti.planarNewtonianKernel` across any linear isometry `ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
theorem polyharmonicFundamental_one_two_eq_planarNewtonianKernel
    (e : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (z z' : ℂ) :
    polyharmonicFundamental 2 1 (e z) (e z') = TauCeti.planarNewtonianKernel (z - z') := by
  by_cases hzz' : z = z'
  · subst hzz'; simp [TauCeti.planarNewtonianKernel_zero]
  · rw [polyharmonicFundamental_of_ne_even_ge (by decide) (by omega) (fun h ↦ hzz' (e.injective h)),
      TauCeti.planarNewtonianKernel_def, ← map_sub, e.norm_map]
    norm_num [Real.polyharmonicBeta_zero_left]; ring

/-- In dimension `d ≥ 3` and order `k = 1`, `polyharmonicFundamental d 1` agrees with
`TauCeti.newtonianKernel`. -/
theorem polyharmonicFundamental_one_of_three_le_eq_newtonianKernel {d : ℕ} (hd : 3 ≤ d)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    polyharmonicFundamental d 1 x x' = TauCeti.newtonianKernel d (x - x') := by
  by_cases hxx' : x = x'
  · subst hxx'; simp [TauCeti.newtonianKernel_zero]
  · have hnot : ¬ (Even d ∧ d / 2 ≤ 1) := fun ⟨⟨m, hm⟩, hle⟩ ↦ by omega
    rw [polyharmonicFundamental_of_ne_not_even_ge hnot hxx', TauCeti.newtonianKernel_def]
    have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    have hvol : volume.real (ball (0 : EuclideanSpace ℝ (Fin d)) 1) =
        √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) := by
      have h := EuclideanSpace.volume_ball (Fin d) 0 1
      simp only [Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul] at h
      have hnn : 0 ≤ √Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1) :=
        div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (Real.Gamma_pos_of_pos (by positivity)).le
      rw [Measure.real, h, ENNReal.toReal_ofReal hnn]
    have hpi : √Real.pi ^ d = Real.pi ^ ((d : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.pi ^ (1 / 2 : ℝ)) d,
        ← Real.rpow_mul Real.pi_pos.le]; congr 1; ring
    have hdℝ : (3 : ℝ) ≤ d := by exact_mod_cast hd
    have hgam1 := Real.Gamma_add_one (s := (d : ℝ) / 2) (by linarith)
    have hgam2 : Real.Gamma ((d : ℝ) / 2) = ((d : ℝ) / 2 - 1) * Real.Gamma ((d : ℝ) / 2 - 1) := by
      simpa [sub_add_cancel] using Real.Gamma_add_one (by linarith : (d : ℝ) / 2 - 1 ≠ 0)
    have hrpow : ‖x - x'‖ ^ ((2 * (1 : ℕ) : ℤ) - d) = ‖x - x'‖ ^ (2 - (d : ℝ)) := by
      rw [← Real.rpow_intCast]; congr 1; push_cast; ring
    have hd2 : (d : ℝ) - 2 ≠ 0 := by linarith
    have hd_ne : (d : ℝ) ≠ 0 := by linarith
    have hgam_ne : Real.Gamma ((d : ℝ) / 2 - 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hpi_ne : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
    rw [hvol, hpi, hgam1, hgam2, hrpow]
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul]
    rw [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
    field_simp [hd_ne, hd2, hgam_ne, hpi_ne]; ring

/-- In dimension `d = 1` and order `k = 1`, `polyharmonicFundamental 1 1 x x'` equals
`-(1 / 2) * ‖x - x'‖`. -/
theorem polyharmonicFundamental_one_one (x x' : EuclideanSpace ℝ (Fin 1)) :
    polyharmonicFundamental 1 1 x x' = -(1 / 2 : ℝ) * ‖x - x'‖ := by
  by_cases hxx' : x = x'
  · subst hxx'; simp
  · rw [polyharmonicFundamental_of_ne_not_even_ge (by decide) hxx']
    have hgam : Real.Gamma ((1 : ℝ) / 2 - (1 : ℝ)) = -2 * √Real.pi := by
      have h1 := Real.Gamma_add_one (s := -(1 / 2 : ℝ)) (by norm_num)
      rw [show (-(1 / 2 : ℝ)) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq] at h1
      rw [show (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) by norm_num]; linarith
    have hsqrt : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one]
    rw [show ‖x - x'‖ ^ (2 * (1 : ℤ) - 1) = ‖x - x'‖ by norm_num, hgam, ← Real.sqrt_eq_rpow]
    norm_num; field_simp [hsqrt]; ring

/-! ## Smoothness, Recursive Laplacian Stepping, and Off-Diagonal Polyharmonicity -/

/-- Away from the pole `x'`, `y ↦ polyharmonicFundamental d k y x'` is real-analytic (`C^⊤`). -/
theorem contDiffAt_polyharmonicFundamental {d k : ℕ} {x x' : EuclideanSpace ℝ (Fin d)}
    (hxx' : x ≠ x') :
    ContDiffAt ℝ ⊤ (fun y ↦ polyharmonicFundamental d k y x') x := by
  have hdiff : x - x' ≠ 0 := sub_ne_zero.mpr hxx'
  have hnorm : ContDiffAt ℝ ⊤ (fun y ↦ ‖y - x'‖) x :=
    (contDiffAt_norm ℝ hdiff).comp x (contDiffAt_id.sub contDiffAt_const)
  have hnorm_ne : ‖x - x'‖ ≠ 0 := norm_ne_zero_iff.mpr hdiff
  by_cases h : Even d ∧ d / 2 ≤ k
  · have hfun : ContDiffAt ℝ ⊤ (fun y ↦
        (-1 : ℝ) ^ (k + d / 2 + 1) * ‖y - x'‖ ^ (2 * k - d) /
          ((Nat.factorial (k - 1) : ℝ) * (Nat.factorial (k - d / 2) : ℝ) *
            (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ ((d : ℝ) / 2)) *
          (Real.log ‖y - x'‖ - Real.polyharmonicBeta (k - d / 2) d)) x :=
      ((contDiffAt_const.mul (hnorm.pow _)).div_const _).mul
        ((hnorm.log hnorm_ne).sub contDiffAt_const)
    exact hfun.congr_of_eventuallyEq ((eventually_ne_nhds hxx').mono
      fun _ hy ↦ polyharmonicFundamental_of_ne_even_ge h.1 h.2 hy)
  · have hfun : ContDiffAt ℝ ⊤ (fun y ↦
        Real.Gamma ((d : ℝ) / 2 - (k : ℝ)) * ‖y - x'‖ ^ (((2 * k : ℤ) - d : ℤ) : ℝ) /
          ((Nat.factorial (k - 1) : ℝ) * (2 : ℝ) ^ (2 * k) * Real.pi ^ ((d : ℝ) / 2))) x :=
      (contDiffAt_const.mul (hnorm.rpow_const_of_ne hnorm_ne)).div_const _
    refine hfun.congr_of_eventuallyEq ((eventually_ne_nhds hxx').mono fun y hy ↦ ?_)
    dsimp only; rw [polyharmonicFundamental_of_ne_not_even_ge h hy, Real.rpow_intCast]

private lemma inner_gradient_norm_rpow_log_norm {d : ℕ} (r β : ℝ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    ⟪∇ (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ r) z,
      ∇ (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.log ‖y‖ - β) z⟫_ℝ = r * ‖z‖ ^ (r - 2) := by
  have hg : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.log ‖y‖ - β)
      ((‖z‖ ^ 2)⁻¹ • innerSL ℝ z) z := (TauCeti.hasFDerivAt_log_norm_of_ne hz).sub_const β
  rw [inner_gradient_left, TauCeti.fderiv_norm_rpow_of_ne r hz, smul_apply, innerSL_apply_apply,
    smul_eq_mul, real_inner_comm, inner_gradient_left, hg.fderiv, smul_apply, innerSL_apply_apply,
    smul_eq_mul, real_inner_self_eq_norm_sq,
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)), mul_one]

private lemma laplacian_polyharmonicFundamental_succ_zero {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    -Δ (fun y ↦ polyharmonicFundamental d (k + 1) y 0) z = polyharmonicFundamental d k z 0 := by
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hfinrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by
    rw [finrank_euclideanSpace_fin]
  have hpi_ne : Real.pi ^ ((d : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfact_ne : (Nat.factorial (k - 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfactk : (Nat.factorial k : ℝ) = (k : ℝ) * (Nat.factorial (k - 1) : ℝ) := by
    rw [← Nat.mul_factorial_pred (by omega : k ≠ 0)]; push_cast; ring
  by_cases h1 : Even d ∧ d / 2 ≤ k
  · rcases h1 with ⟨⟨m, rfl⟩, hdk⟩
    have hm : 1 ≤ m := by omega
    have hdiv : (m + m) / 2 = m := by omega
    set p : ℕ := k - m
    let c : ℝ := (-1 : ℝ) ^ (k + 1 + m + 1) / ((Nat.factorial k : ℝ) * (Nat.factorial (p + 1) : ℝ) *
      (2 : ℝ) ^ (2 * (k + 1) - 1) * Real.pi ^ (((m + m : ℕ) : ℝ) / 2))
    let f : EuclideanSpace ℝ (Fin (m + m)) → ℝ := fun y ↦ ‖y‖ ^ ((2 * p + 2 : ℕ) : ℝ)
    let g : EuclideanSpace ℝ (Fin (m + m)) → ℝ :=
      fun y ↦ Real.log ‖y‖ - Real.polyharmonicBeta (p + 1) (m + m)
    have hnhds : (fun y ↦ polyharmonicFundamental (m + m) (k + 1) y 0) =ᶠ[𝓝 z]
        c • fun y ↦ f y * g y := by
      filter_upwards [eventually_ne_nhds hz] with y hy
      rw [polyharmonicFundamental_of_ne_even_ge ⟨m, rfl⟩ (by omega) hy, sub_zero, hdiv,
        show k + 1 - m = p + 1 by omega, show 2 * (k + 1) - (m + m) = 2 * p + 2 by omega,
        show k + 1 - 1 = k by omega, Pi.smul_apply, smul_eq_mul]
      dsimp [c, f, g]; rw [Real.rpow_natCast]; ring
    have hf_cd : ContDiffAt ℝ 2 f z := (contDiffAt_norm ℝ hz).rpow_const_of_ne hzn
    have hg_cd : ContDiffAt ℝ 2 g z := ((contDiffAt_norm ℝ hz).log hzn).sub contDiffAt_const
    have hΔf : Δ f z = ((2 * p + 2 : ℕ) : ℝ) * (((2 * p + 2 : ℕ) : ℝ) + (m + m : ℕ) - 2) *
        ‖z‖ ^ (((2 * p + 2 : ℕ) : ℝ) - 2) := by
      simpa [f, hfinrank] using TauCeti.laplacian_norm_rpow_of_ne
        (E := EuclideanSpace ℝ (Fin (m + m))) ((2 * p + 2 : ℕ) : ℝ) hz
    have hΔg : Δ g z = (((m + m : ℕ) : ℝ) - 2) / ‖z‖ ^ 2 := by
      have hsub : g = (fun y : EuclideanSpace ℝ (Fin (m + m)) ↦ Real.log ‖y‖) -
          (fun _ ↦ Real.polyharmonicBeta (p + 1) (m + m)) := rfl
      rw [hsub, ((contDiffAt_norm ℝ hz).log hzn).laplacian_sub contDiffAt_const, laplacian_const,
        Pi.zero_apply, sub_zero]
      simpa [hfinrank] using TauCeti.laplacian_log_norm_of_ne
        (E := EuclideanSpace ℝ (Fin (m + m))) hz
    have hinner := inner_gradient_norm_rpow_log_norm ((2 * p + 2 : ℕ) : ℝ)
      (Real.polyharmonicBeta (p + 1) (m + m)) hz
    have hfz : f z = ‖z‖ ^ (2 * p : ℕ) * ‖z‖ ^ 2 := by dsimp [f]; rw [Real.rpow_natCast, pow_add]
    have hzpow : ‖z‖ ^ (((2 * p + 2 : ℕ) : ℝ) - 2) = ‖z‖ ^ (2 * p : ℕ) := by
      rw [show (((2 * p + 2 : ℕ) : ℝ) - 2) = ((2 * p : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    have hβ : Real.polyharmonicBeta (p + 1) (m + m) = Real.polyharmonicBeta p (m + m) +
        (1 / ((p + 1 : ℕ) : ℝ) + 1 / ((m + p : ℕ) : ℝ)) / 2 := by
      have hb := Real.polyharmonicBeta_succ_left (p := p) (d := m + m) ⟨m, rfl⟩ (by omega)
      rw [hdiv] at hb; linarith
    have hp1_ne : (p : ℝ) + 1 ≠ 0 := by positivity
    have hmp_ne : (m : ℝ) + (p : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm; positivity
    have hΔ_fg : Δ (fun y ↦ f y * g y) z = 4 * ((p + 1 : ℕ) : ℝ) * (k : ℝ) * ‖z‖ ^ (2 * p : ℕ) *
        (Real.log ‖z‖ - Real.polyharmonicBeta p (m + m)) := by
      rw [hf_cd.laplacian_fun_mul hg_cd, hΔf, hΔg, hinner, hfz, hzpow]
      dsimp [g]; rw [hβ, show (k : ℝ) = (m : ℝ) + (p : ℝ) by exact_mod_cast (by omega : k = m + p)]
      push_cast; field_simp [hzn, hp1_ne, hmp_ne]; ring
    rw [(laplacian_congr_nhds hnhds).eq_of_nhds, laplacian_smul c (hf_cd.mul hg_cd), hΔ_fg,
      polyharmonicFundamental_of_ne_even_ge ⟨m, rfl⟩ (by omega) hz, sub_zero, hdiv,
      show 2 * k - (m + m) = 2 * p by omega]
    have hp1_fact : (Nat.factorial (p + 1) : ℝ) = ((p : ℝ) + 1) * (Nat.factorial p : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hc_pow : (-1 : ℝ) ^ (k + 1 + m + 1) = -(-1 : ℝ) ^ (k + m + 1) := by
      rw [show k + 1 + m + 1 = (k + m + 1) + 1 by omega, pow_succ]; ring
    have h2pow : (2 : ℝ) ^ (2 * (k + 1) - 1) = 4 * (2 : ℝ) ^ (2 * k - 1) := by
      rw [show 2 * (k + 1) - 1 = (2 * k - 1) + 2 by omega, pow_add,
        show (2 : ℝ) ^ 2 = 4 by norm_num, mul_comm]
    have hpfact_ne : (Nat.factorial p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    dsimp [c]; rw [hc_pow, hfactk, hp1_fact, h2pow]
    push_cast; field_simp [hk_ne, hfact_ne, hp1_ne, hpfact_ne, hpi_ne]; ring
  · by_cases h2 : Even d ∧ d / 2 ≤ k + 1
    · rcases h2 with ⟨⟨m, rfl⟩, hdk1⟩
      have hnot_le : ¬ (m + m) / 2 ≤ k := fun hle ↦ h1 ⟨⟨m, rfl⟩, hle⟩
      have hm_eq : m = k + 1 := by omega
      subst hm_eq
      have hnhds : (fun y ↦ polyharmonicFundamental (k + 1 + (k + 1)) (k + 1) y 0) =ᶠ[𝓝 z]
          (((-1 : ℝ) ^ (k + 1 + (k + 1) + 1) / ((Nat.factorial k : ℝ) * (1 : ℝ) *
            (2 : ℝ) ^ (2 * (k + 1) - 1) * Real.pi ^ (((k + 1 + (k + 1) : ℕ) : ℝ) / 2))) •
            fun y ↦ Real.log ‖y‖) := by
        filter_upwards [eventually_ne_nhds hz] with y hy
        rw [polyharmonicFundamental_of_ne_even_ge ⟨k + 1, rfl⟩ (by omega) hy, sub_zero,
          show (k + 1 + (k + 1)) / 2 = k + 1 by omega, Nat.sub_self, Nat.factorial_zero,
          Nat.cast_one, Real.polyharmonicBeta_zero_left, sub_zero,
          show 2 * (k + 1) - (k + 1 + (k + 1)) = 0 by omega, pow_zero, mul_one,
          show k + 1 - 1 = k by omega, Pi.smul_apply, smul_eq_mul]
      have hnot0 : ¬ (Even (k + 1 + (k + 1)) ∧ (k + 1 + (k + 1)) / 2 ≤ k) := fun ⟨_, h⟩ ↦ by omega
      rw [(laplacian_congr_nhds hnhds).eq_of_nhds,
        laplacian_smul _ ((contDiffAt_norm ℝ hz).log hzn),
        TauCeti.laplacian_log_norm_of_ne hz, finrank_euclideanSpace_fin,
        polyharmonicFundamental_of_ne_not_even_ge hnot0 hz, sub_zero, smul_eq_mul,
        show (-1 : ℝ) ^ (k + 1 + (k + 1) + 1) = -1 by
          rw [show k + 1 + (k + 1) + 1 = 2 * (k + 1) + 1 by omega, pow_add, pow_mul]; norm_num,
        show Real.Gamma (((k + 1 + (k + 1) : ℕ) : ℝ) / 2 - (k : ℝ)) = 1 by
          rw [show ((k + 1 + (k + 1) : ℕ) : ℝ) / 2 - (k : ℝ) = 1 by push_cast; ring]
          exact Real.Gamma_one,
        show ‖z‖ ^ ((2 * k : ℤ) - (k + 1 + (k + 1) : ℕ)) = (‖z‖ ^ 2)⁻¹ by
          rw [show (2 * k : ℤ) - (k + 1 + (k + 1) : ℕ) = (-2 : ℤ) by omega, zpow_neg,
            show (2 : ℤ) = (2 : ℕ) by rfl, zpow_natCast],
        hfactk, show (2 : ℝ) ^ (2 * (k + 1) - 1) = 2 * (2 : ℝ) ^ (2 * k) by
          rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, pow_succ, mul_comm],
        show ((k + 1 + (k + 1) : ℕ) : ℝ) / 2 = (k : ℝ) + 1 by push_cast; ring]
      push_cast; field_simp [hk_ne, hfact_ne, hzn, hpi_ne]; ring
    · let p : ℝ := (2 * (k + 1 : ℕ) : ℝ) - d
      let c : ℝ := Real.Gamma ((d : ℝ) / 2 - ((k + 1 : ℕ) : ℝ)) /
        ((Nat.factorial k : ℝ) * (2 : ℝ) ^ (2 * (k + 1)) * Real.pi ^ ((d : ℝ) / 2))
      have hnhds : (fun y ↦ polyharmonicFundamental d (k + 1) y 0) =ᶠ[𝓝 z]
          c • fun y ↦ ‖y‖ ^ p := by
        filter_upwards [eventually_ne_nhds hz] with y hy
        rw [polyharmonicFundamental_of_ne_not_even_ge h2 hy, sub_zero, show k + 1 - 1 = k by omega,
          Pi.smul_apply, smul_eq_mul, ← Real.rpow_intCast,
          show (((2 * (k + 1 : ℕ) : ℤ) - d : ℤ) : ℝ) = p by dsimp [p]; push_cast; ring]
        dsimp [c]; ring
      have hd_ne_k1 : (d : ℝ) / 2 - ((k + 1 : ℕ) : ℝ) ≠ 0 := fun heq ↦ by
        push_cast at heq
        have hd_nat : d = 2 * (k + 1) := by
          exact_mod_cast (by push_cast; linarith : (d : ℝ) = ((2 * (k + 1) : ℕ) : ℝ))
        exact h2 ⟨⟨k + 1, by omega⟩, by omega⟩
      have hgam : ((d : ℝ) / 2 - ((k + 1 : ℕ) : ℝ)) *
          Real.Gamma ((d : ℝ) / 2 - ((k + 1 : ℕ) : ℝ)) = Real.Gamma ((d : ℝ) / 2 - (k : ℝ)) := by
        have h := (Real.Gamma_add_one hd_ne_k1).symm
        rwa [show ((d : ℝ) / 2 - ((k + 1 : ℕ) : ℝ)) + 1 = (d : ℝ) / 2 - (k : ℝ) by
          push_cast; ring] at h
      have hpow_step : ‖z‖ ^ (p - 2) = ‖z‖ ^ ((2 * k : ℤ) - d) := by
        rw [← Real.rpow_intCast]; congr 1; dsimp [p]; push_cast; ring
      rw [(laplacian_congr_nhds hnhds).eq_of_nhds,
        laplacian_smul c ((contDiffAt_norm ℝ hz).rpow_const_of_ne hzn),
        TauCeti.laplacian_norm_rpow_of_ne p hz, hfinrank, hpow_step,
        polyharmonicFundamental_of_ne_not_even_ge h1 hz, sub_zero]
      have hp_eq : p * (p + d - 2) = -4 * (k : ℝ) * ((d : ℝ) / 2 - ((k + 1 : ℕ) : ℝ)) := by
        dsimp [p]; push_cast; ring
      have h2pow : (2 : ℝ) ^ (2 * (k + 1)) = 4 * (2 : ℝ) ^ (2 * k) := by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add,
          show (2 : ℝ) ^ 2 = 4 by norm_num, mul_comm]
      dsimp [c]; rw [hp_eq, hfactk, h2pow, ← hgam]
      field_simp [hk_ne, hfact_ne, hpi_ne]

/-- **Recursive Laplacian stepping**: for `d ≥ 1`, `k ≥ 1`, and `x ≠ x'`,
`-Δ_x G_{k+1}^d(x, x') = G_k^d(x, x')`. -/
theorem laplacian_polyharmonicFundamental_succ {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {x x' : EuclideanSpace ℝ (Fin d)} (hxx' : x ≠ x') :
    -Δ (fun y ↦ polyharmonicFundamental d (k + 1) y x') x =
      polyharmonicFundamental d k x x' := by
  have htr : (fun y ↦ polyharmonicFundamental d (k + 1) y x') =
      fun y ↦ polyharmonicFundamental d (k + 1) (y + (-x')) 0 :=
    funext fun y ↦ by rw [← sub_eq_add_neg, polyharmonicFundamental_sub_zero]
  rw [htr, TauCeti.laplacian_comp_add_right (fun z ↦ polyharmonicFundamental d (k + 1) z 0) (-x')]
  dsimp only; rw [← sub_eq_add_neg, ← polyharmonicFundamental_sub_zero d k x x']
  exact laplacian_polyharmonicFundamental_succ_zero hd hk (sub_ne_zero.mpr hxx')

private lemma laplacian_polyharmonicFundamental_one_zero {d : ℕ} (hd : 1 ≤ d)
    {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    Δ (fun y ↦ polyharmonicFundamental d 1 y 0) z = 0 := by
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hfinrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) = d := by
    rw [finrank_euclideanSpace_fin]
  by_cases hd2 : d = 2
  · subst hd2
    have hnhds : (fun y ↦ polyharmonicFundamental 2 1 y 0) =ᶠ[𝓝 z]
        (-(2 * Real.pi)⁻¹ • fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log ‖y‖) := by
      filter_upwards [eventually_ne_nhds hz] with y hy
      rw [polyharmonicFundamental_of_ne_even_ge (by decide) (by omega) hy, sub_zero,
        Pi.smul_apply, smul_eq_mul]
      norm_num [Real.polyharmonicBeta_zero_left]; ring
    rw [(laplacian_congr_nhds hnhds).eq_of_nhds, laplacian_smul _ ((contDiffAt_norm ℝ hz).log hzn),
      TauCeti.laplacian_log_norm_of_ne hz, finrank_euclideanSpace_fin]; norm_num
  · have hnot : ¬ (Even d ∧ d / 2 ≤ 1) := fun ⟨⟨m, hm⟩, hle⟩ ↦ by omega
    let c : ℝ := Real.Gamma ((d : ℝ) / 2 - 1) / ((2 : ℝ) ^ 2 * Real.pi ^ ((d : ℝ) / 2))
    have hnhds : (fun y ↦ polyharmonicFundamental d 1 y 0) =ᶠ[𝓝 z]
        c • fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ (2 - (d : ℝ)) := by
      filter_upwards [eventually_ne_nhds hz] with y hy
      rw [polyharmonicFundamental_of_ne_not_even_ge hnot hy, sub_zero, ← Real.rpow_intCast,
        Pi.smul_apply, smul_eq_mul]
      simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul, Nat.mul_one]
      dsimp [c]; rw [show (((2 : ℤ) - d : ℤ) : ℝ) = 2 - (d : ℝ) by push_cast; ring]; ring
    rw [(laplacian_congr_nhds hnhds).eq_of_nhds,
      laplacian_smul c ((contDiffAt_norm ℝ hz).rpow_const_of_ne hzn),
      TauCeti.laplacian_norm_rpow_of_ne (2 - (d : ℝ)) hz, hfinrank]; ring

/-- **Off-diagonal polyharmonicity**: for `d ≥ 1`, `k ≥ 1`, and `x ≠ x'`, the `k`-fold iterated
Laplacian of `y ↦ polyharmonicFundamental d k y x'` vanishes at `x`. -/
theorem iteratedLaplacian_polyharmonicFundamental_eq_zero {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {x x' : EuclideanSpace ℝ (Fin d)} (hxx' : x ≠ x') :
    iteratedLaplacian k (fun y ↦ polyharmonicFundamental d k y x') x = 0 := by
  induction k, hk using Nat.le_induction generalizing x with
  | base =>
    rw [iteratedLaplacian_one]
    have htr : (fun y ↦ polyharmonicFundamental d 1 y x') =
        fun y ↦ polyharmonicFundamental d 1 (y + (-x')) 0 :=
      funext fun y ↦ by rw [← sub_eq_add_neg, polyharmonicFundamental_sub_zero]
    rw [htr, TauCeti.laplacian_comp_add_right (fun z ↦ polyharmonicFundamental d 1 z 0) (-x')]
    exact laplacian_polyharmonicFundamental_one_zero hd (sub_ne_zero.mpr hxx')
  | succ k hk_ge ih =>
    rw [iteratedLaplacian_succ']
    have hnhds : Δ (fun y ↦ polyharmonicFundamental d (k + 1) y x') =ᶠ[𝓝 x]
        -fun y ↦ polyharmonicFundamental d k y x' := by
      filter_upwards [eventually_ne_nhds hxx'] with y hy
      rw [Pi.neg_apply, ← laplacian_polyharmonicFundamental_succ hd hk_ge hy, neg_neg]
    rw [(iteratedLaplacian_congr_nhds k hnhds).eq_of_nhds, iteratedLaplacian_neg, Pi.neg_apply,
      ih hxx', neg_zero]

/-- For `d ≥ 1` and `k ≥ 1`, `y ↦ polyharmonicFundamental d k y x'` is `k`-polyharmonic on the
punctured space `{x'}ᶜ`. -/
theorem polyharmonicOnNhd_polyharmonicFundamental {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (x' : EuclideanSpace ℝ (Fin d)) :
    PolyharmonicOnNhd k (fun y ↦ polyharmonicFundamental d k y x') {x'}ᶜ := by
  rw [polyharmonicOnNhd_def]; intro x hx; rw [polyharmonicAt_def]
  exact ⟨(contDiffAt_polyharmonicFundamental hx).of_le le_top,
    (eventually_ne_nhds hx).mono fun _ hy ↦
      iteratedLaplacian_polyharmonicFundamental_eq_zero hd hk hy⟩

/-! ## Local Integrability and Distributional Fundamental Solution Identity -/

private lemma locallyIntegrable_continuous_mul_log_sub {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → ℝ) (ha : Continuous a) (x' : EuclideanSpace ℝ (Fin d))
    (β : ℝ) : LocallyIntegrable (fun y ↦ a y * (Real.log ‖y - x'‖ - β)) := by
  rw [locallyIntegrable_iff]; intro K hK
  have hpres := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin d))) (-x')
  have hemb := (MeasurableEquiv.addRight (-x') :
    EuclideanSpace ℝ (Fin d) ≃ᵐ EuclideanSpace ℝ (Fin d)).measurableEmbedding
  have hlog : LocallyIntegrable (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.log ‖z‖ - β) volume :=
    (TauCeti.locallyIntegrable_log_norm (E := EuclideanSpace ℝ (Fin d)) (μ := volume)).sub
      (locallyIntegrable_const β)
  have hint_log : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.log ‖y - x'‖ - β) K := by
    have hcomp := (hpres.integrableOn_comp_preimage hemb).mpr
      (hlog.integrableOn_isCompact ((Homeomorph.addRight x').isCompact_preimage.mpr hK))
    change IntegrableOn ((fun z : EuclideanSpace ℝ (Fin d) ↦ Real.log ‖z‖ - β) ∘
        (fun y ↦ y + -x')) ((fun y ↦ y + -x') ⁻¹' ((fun z ↦ z + x') ⁻¹' K)) at hcomp
    have hpre : (fun y : EuclideanSpace ℝ (Fin d) ↦ y + -x') ⁻¹'
        ((fun z ↦ z + x') ⁻¹' K) = K := by ext y; simp
    have hfun : ((fun z : EuclideanSpace ℝ (Fin d) ↦ Real.log ‖z‖ - β) ∘ (fun y ↦ y + -x')) =
        fun y ↦ Real.log ‖y - x'‖ - β := funext fun y ↦ by simp [sub_eq_add_neg]
    rwa [hpre, hfun] at hcomp
  simpa [mul_comm] using hint_log.mul_continuousOn ha.continuousOn hK

/-- For every `d ≥ 1` and `k ≥ 1`, `y ↦ polyharmonicFundamental d k y x'` is locally integrable
on `EuclideanSpace ℝ (Fin d)`. -/
theorem locallyIntegrable_polyharmonicFundamental {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (x' : EuclideanSpace ℝ (Fin d)) :
    LocallyIntegrable (fun y ↦ polyharmonicFundamental d k y x') := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  by_cases h : Even d ∧ d / 2 ≤ k
  · let a : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
      (-1 : ℝ) ^ (k + d / 2 + 1) * ‖y - x'‖ ^ (2 * k - d) /
        ((Nat.factorial (k - 1) : ℝ) * (Nat.factorial (k - d / 2) : ℝ) *
          (2 : ℝ) ^ (2 * k - 1) * Real.pi ^ ((d : ℝ) / 2))
    have ha : Continuous a := (continuous_const.mul ((continuous_norm.comp
      (continuous_id.sub continuous_const)).pow _)).div_const _
    refine (locallyIntegrable_continuous_mul_log_sub a ha x'
      (Real.polyharmonicBeta (k - d / 2) d)).congr ?_
    filter_upwards [volume.ae_ne x'] with y hy
    exact (polyharmonicFundamental_of_ne_even_ge h.1 h.2 hy).symm
  · let c : ℝ := Real.Gamma ((d : ℝ) / 2 - (k : ℝ)) /
      ((Nat.factorial (k - 1) : ℝ) * (2 : ℝ) ^ (2 * k) * Real.pi ^ ((d : ℝ) / 2))
    have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < (2 * k : ℝ) - d := by
      rw [finrank_euclideanSpace_fin]; have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk; linarith
    refine ((TauCeti.locallyIntegrable_norm_sub_rpow hs x').smul c).congr ?_
    filter_upwards [volume.ae_ne x'] with y hy
    rw [polyharmonicFundamental_of_ne_not_even_ge h hy, norm_sub_rev, ← Real.rpow_intCast,
      Pi.smul_apply, smul_eq_mul,
      show (((2 * k : ℤ) - d : ℤ) : ℝ) = (2 * k : ℝ) - d by push_cast; ring]
    dsimp [c]; ring

private lemma integral_laplacian_mul_eq_integral_mul_laplacian
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {u ψ : E → ℝ} (hu : ContDiff ℝ 2 u) (hψ : ContDiff ℝ 2 ψ) (hcψ : HasCompactSupport ψ) :
    ∫ x, Δ ψ x * u x = ∫ x, ψ x * Δ u x := by
  have hcs_d (g : E → ℝ) (hcg : HasCompactSupport g) (v : E) :
      HasCompactSupport fun x ↦ fderiv ℝ g x v :=
    (hcg.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] ℝ ↦ L v) rfl
  have hibp1 (a b : E → ℝ) (ha : ContDiff ℝ 1 a) (hb : ContDiff ℝ 1 b) (hcb : HasCompactSupport b)
      (v : E) : ∫ x, a x * fderiv ℝ b x v = -∫ x, fderiv ℝ a x v * b x := by
    have ha' := (ha.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))
    have hb' := (hb.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := v))
    simpa using integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
      (B := ContinuousLinearMap.mul ℝ ℝ) (f := a) (f' := fun x ↦ fderiv ℝ a x v)
      (g := b) (g' := fun x ↦ fderiv ℝ b x v)
      ((ha'.mul hb.continuous).integrable_of_hasCompactSupport hcb.mul_left)
      ((ha.continuous.mul hb').integrable_of_hasCompactSupport (hcs_d b hcb v).mul_left)
      ((ha.continuous.mul hb.continuous).integrable_of_hasCompactSupport hcb.mul_left)
      (fun x _ ↦ ((ha.differentiable one_ne_zero) x).hasFDerivAt.hasLineDerivAt v)
      (fun x _ ↦ ((hb.differentiable one_ne_zero) x).hasFDerivAt.hasLineDerivAt v)
  set b := stdOrthonormalBasis ℝ E
  have hu1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hψ1 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by norm_num)
  have hΔu (x : E) : Δ u x = ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) x (b i) :=
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hu1.differentiable one_ne_zero x)
  have hΔψ (x : E) : Δ ψ x = ∑ i, fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b i)) x (b i) :=
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (hψ1.differentiable one_ne_zero x)
  have hint_l (i) : Integrable (fun x ↦ fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b i)) x (b i) * u x) :=
    ((((hψ1.clm_apply contDiff_const).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).mul hu.continuous).integrable_of_hasCompactSupport
        (hcs_d _ (hcs_d ψ hcψ (b i)) (b i)).mul_right
  have hint_r (i) : Integrable (fun x ↦ ψ x * fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) x (b i)) :=
    (hψ.continuous.mul (((hu1.clm_apply contDiff_const).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport hcψ.mul_right
  simp_rw [hΔψ, hΔu, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ fun i _ ↦ hint_l i, integral_finsetSum _ fun i _ ↦ hint_r i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := hibp1 u (fun y ↦ fderiv ℝ ψ y (b i)) (hu.of_le (by norm_num))
    (hψ1.clm_apply contDiff_const) (hcs_d ψ hcψ (b i)) (b i)
  have h2 := hibp1 (fun y ↦ fderiv ℝ u y (b i)) ψ (hu1.clm_apply contDiff_const)
    (hψ.of_le (by norm_num)) hcψ (b i)
  calc ∫ x, fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b i)) x (b i) * u x
      = ∫ x, u x * fderiv ℝ (fun y ↦ fderiv ℝ ψ y (b i)) x (b i) := by congr 1; funext x; ring
    _ = -∫ x, fderiv ℝ u x (b i) * fderiv ℝ ψ x (b i) := h1
    _ = -(-∫ x, fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) x (b i) * ψ x) := by rw [h2]
    _ = ∫ x, ψ x * fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) x (b i) := by
        rw [neg_neg]; congr 1; funext x; ring

private lemma tsupport_iteratedLaplacian_subset {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ) (f : E → F) : tsupport (iteratedLaplacian m f) ⊆ tsupport f := by
  induction m with
  | zero => exact Subset.rfl
  | succ m ih => rw [iteratedLaplacian_succ]; exact (TauCeti.tsupport_laplacian_subset _).trans ih

private lemma hasCompactSupport_iteratedLaplacian {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} {f : E → F} (hc : HasCompactSupport f) : HasCompactSupport (iteratedLaplacian m f) :=
  HasCompactSupport.of_support_subset_isCompact hc.isCompact
    ((subset_tsupport _).trans (tsupport_iteratedLaplacian_subset m f))

private def regPolyC (d k : ℕ) : ℝ :=
  if Even d ∧ d / 2 ≤ k + 1 then
    (-1 : ℝ) ^ (k + 1 + d / 2 + 1) /
      ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1 - d / 2) : ℝ) *
        (2 : ℝ) ^ (2 * (k + 1) - 1) * Real.pi ^ ((d : ℝ) / 2))
  else
    Real.Gamma ((d : ℝ) / 2 - ((k + 1 : ℕ) : ℝ)) /
      ((Nat.factorial k : ℝ) * (2 : ℝ) ^ (2 * (k + 1)) * Real.pi ^ ((d : ℝ) / 2))

private def regPolyK (d k : ℕ) (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if Even d ∧ d / 2 ≤ k + 1 then
    regPolyC d k * ((‖y‖ ^ 2 + t) ^ (k + 1 - d / 2) *
      ((1 / 2 : ℝ) * Real.log (‖y‖ ^ 2 + t) - Real.polyharmonicBeta (k + 1 - d / 2) d))
  else
    regPolyC d k * (‖y‖ ^ 2 + t) ^ ((k + 1 : ℝ) - (d : ℝ) / 2)

private def regPolyLaplacian (d k : ℕ) (t : ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  let s := ‖y‖ ^ 2 + t
  if Even d ∧ d / 2 ≤ k + 1 then
    match k + 1 - d / 2 with
    | 0 => regPolyC d k * ((2 * ((d / 2 : ℕ) : ℝ) - 2) * ‖y‖ ^ 2 + 2 * ((d / 2 : ℕ) : ℝ) * t) /
        s ^ 2
    | q + 1 =>
      let M := ((q : ℝ) + 1) * ((1 / 2 : ℝ) * Real.log s - Real.polyharmonicBeta (q + 1) d) + 1 / 2
      regPolyC d k * s ^ q * ((4 * (q : ℝ) * M + 2 * ((q : ℝ) + 1)) * (‖y‖ ^ 2 / s) +
        2 * (d : ℝ) * M)
  else
    let e : ℝ := (k + 1 : ℝ) - (d : ℝ) / 2
    regPolyC d k * s ^ (e - 1) * (4 * (k : ℝ) * e - 4 * e * (e - 1) * (t / s))

private lemma contDiff_regPolyK (d k : ℕ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ 2 (regPolyK d k t) := by
  have hq : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2 + t) :=
    ((contDiff_norm_sq ℝ).of_le le_top).add contDiff_const
  have hpos : ∀ y : EuclideanSpace ℝ (Fin d), ‖y‖ ^ 2 + t ≠ 0 := fun y ↦
    (add_pos_of_nonneg_of_pos (sq_nonneg _) ht).ne'
  by_cases h : Even d ∧ d / 2 ≤ k + 1
  · rw [show regPolyK d k t = fun y ↦ regPolyC d k * ((‖y‖ ^ 2 + t) ^ (k + 1 - d / 2) *
        ((1 / 2 : ℝ) * Real.log (‖y‖ ^ 2 + t) - Real.polyharmonicBeta (k + 1 - d / 2) d)) from
      funext fun y ↦ by simp only [regPolyK, h, and_self, ↓reduceIte]]
    exact contDiff_const.mul ((hq.pow _).mul
      ((contDiff_const.mul (hq.log hpos)).sub contDiff_const))
  · rw [show regPolyK d k t = fun y ↦
        regPolyC d k * (‖y‖ ^ 2 + t) ^ ((k + 1 : ℝ) - (d : ℝ) / 2) from
      funext fun y ↦ by simp only [regPolyK, h, ↓reduceIte]]
    exact contDiff_const.mul (hq.rpow_const_of_ne hpos)

private lemma norm_gradient_sq_and_laplacian_norm_sq_add {d : ℕ} (t : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ‖∇ (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 + t) y‖ ^ 2 = 4 * ‖y‖ ^ 2 ∧
      Δ (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 + t) y = 2 * (d : ℝ) := by
  have hgrad : ‖∇ (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 + t) y‖ = 2 * ‖y‖ := by
    rw [gradient, LinearIsometryEquiv.norm_map]
    have hf : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 + t)
        ((2 : ℝ) • innerSL ℝ y) y := by
      convert (hasStrictFDerivAt_norm_sq y).hasFDerivAt.add_const t using 1
      ext v; simp [nsmul_eq_mul]
    rw [hf.fderiv, norm_smul, Real.norm_of_nonneg (by norm_num), innerSL_apply_norm]
  have hΔ : Δ (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 + t) y = 2 * (d : ℝ) := by
    have hadd : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 + t) =
        (fun z ↦ ‖z‖ ^ 2) + (fun _ ↦ t) := rfl
    rw [hadd, (contDiff_norm_sq ℝ).contDiffAt.laplacian_add contDiffAt_const, laplacian_const,
      Pi.zero_apply, add_zero, TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]
  exact ⟨by rw [hgrad]; ring, hΔ⟩

private lemma laplacian_regPolyK_of_pos (d k : ℕ) {t : ℝ} {y : EuclideanSpace ℝ (Fin d)}
    (hs_pos : 0 < ‖y‖ ^ 2 + t) : Δ (regPolyK d k t) y = regPolyLaplacian d k t y := by
  set s : ℝ := ‖y‖ ^ 2 + t
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hq : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 + t) y :=
    (((contDiff_norm_sq ℝ).of_le le_top).add contDiff_const).contDiffAt
  obtain ⟨hgrad, hΔq⟩ := norm_gradient_sq_and_laplacian_norm_sq_add t y
  dsimp only [regPolyLaplacian]
  by_cases h : Even d ∧ d / 2 ≤ k + 1
  · simp only [h, and_self, ↓reduceIte]
    rcases hp_eq : k + 1 - d / 2 with _ | q
    · let F : ℝ → ℝ := fun u ↦ regPolyC d k * ((1 / 2 : ℝ) * Real.log u - Real.polyharmonicBeta 0 d)
      have hcomp : regPolyK d k t = F ∘ (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 + t) :=
        funext fun z ↦ by
          simp only [regPolyK, h, and_self, ↓reduceIte, Function.comp_apply, F, hp_eq, pow_zero,
            one_mul]
      have hF_cd : ContDiffAt ℝ 2 F s :=
        contDiffAt_const.mul ((contDiffAt_const.mul (Real.contDiffAt_log.2 hs_ne)).sub
          contDiffAt_const)
      have hd1 : deriv F =ᶠ[𝓝 s] fun u ↦ regPolyC d k / (2 * u) :=
        (eventually_ne_nhds hs_ne).mono fun u hu ↦
          (((((Real.hasDerivAt_log hu).const_mul (1 / 2 : ℝ)).sub_const _).const_mul
            (regPolyC d k)).congr_deriv (by field_simp [hu])).deriv
      have hd2 : deriv (deriv F) s = -regPolyC d k / (2 * s ^ 2) := by
        rw [hd1.deriv_eq]
        exact ((((hasDerivAt_id s).const_mul (2 : ℝ)).inv (by positivity : 2 * s ≠ 0)).const_mul
          (regPolyC d k) |>.congr_deriv (by dsimp; field_simp [hs_ne])).deriv
      rcases h.1 with ⟨m, rfl⟩
      rw [hcomp, hF_cd.laplacian_comp (q := fun z ↦ ‖z‖ ^ 2 + t) hq, hgrad, hΔq, hd1.eq_of_nhds,
        hd2, show (m + m) / 2 = m by omega]
      change -regPolyC (m + m) k / (2 * s ^ 2) * (4 * ‖y‖ ^ 2) +
          regPolyC (m + m) k / (2 * s) * (2 * ((m + m : ℕ) : ℝ)) =
          regPolyC (m + m) k * ((2 * (m : ℝ) - 2) * ‖y‖ ^ 2 + 2 * (m : ℝ) * t) / s ^ 2
      have hy_t : s = ‖y‖ ^ 2 + t := rfl
      push_cast; field_simp [hs_ne]; rw [hy_t]; ring
    · let F : ℝ → ℝ := fun u ↦
        regPolyC d k * (u ^ (q + 1) * ((1 / 2 : ℝ) * Real.log u - Real.polyharmonicBeta (q + 1) d))
      have hcomp : regPolyK d k t = F ∘ (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 + t) :=
        funext fun z ↦ by
          simp only [regPolyK, h, and_self, ↓reduceIte, Function.comp_apply, F, hp_eq]
      have hF_cd : ContDiffAt ℝ 2 F s :=
        contDiffAt_const.mul ((contDiffAt_id.pow _).mul
          ((contDiffAt_const.mul (Real.contDiffAt_log.2 hs_ne)).sub contDiffAt_const))
      have hd1 : deriv F =ᶠ[𝓝 s] fun u ↦
          regPolyC d k * (u ^ q * (((q : ℝ) + 1) * ((1 / 2 : ℝ) * Real.log u -
            Real.polyharmonicBeta (q + 1) d) + 1 / 2)) := by
        filter_upwards [eventually_ne_nhds hs_ne] with u hu
        have hp1 : HasDerivAt (fun x : ℝ ↦ x ^ (q + 1)) (((q + 1 : ℕ) : ℝ) * u ^ q) u := by
          simpa using hasDerivAt_pow (q + 1) u
        have hl : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * Real.log x -
            Real.polyharmonicBeta (q + 1) d) (1 / (2 * u)) u :=
          (((Real.hasDerivAt_log hu).const_mul (1 / 2 : ℝ)).sub_const _).congr_deriv
            (by field_simp [hu])
        refine ((hp1.mul hl).const_mul (regPolyC d k)).deriv.trans ?_
        rw [pow_succ u q]; push_cast; field_simp [hu]
      have hd2 : deriv (deriv F) s =
          regPolyC d k * (s ^ q / s * ((q : ℝ) * (((q : ℝ) + 1) * ((1 / 2 : ℝ) * Real.log s -
            Real.polyharmonicBeta (q + 1) d) + 1 / 2) + ((q : ℝ) + 1) / 2)) := by
        rw [hd1.deriv_eq]
        have hpq : HasDerivAt (fun x : ℝ ↦ x ^ q) ((q : ℝ) * s ^ q / s) s := by
          rcases q with _ | q'
          · simpa using hasDerivAt_const s (1 : ℝ)
          · refine (hasDerivAt_pow (q' + 1) s).congr_deriv ?_
            rw [pow_succ s q']; push_cast; field_simp [hs_ne]
        have hl : HasDerivAt (fun u : ℝ ↦ ((q : ℝ) + 1) * ((1 / 2 : ℝ) * Real.log u -
            Real.polyharmonicBeta (q + 1) d) + 1 / 2) (((q : ℝ) + 1) / (2 * s)) s :=
          (((((Real.hasDerivAt_log hs_ne).const_mul (1 / 2 : ℝ)).sub_const _).const_mul
            ((q : ℝ) + 1)).add_const _).congr_deriv (by field_simp [hs_ne])
        refine ((hpq.mul hl).const_mul (regPolyC d k)).deriv.trans ?_; field_simp [hs_ne]
      rw [hcomp, hF_cd.laplacian_comp (q := fun z ↦ ‖z‖ ^ 2 + t) hq, hgrad, hΔq, hd1.eq_of_nhds,
        hd2]
      let M := ((q : ℝ) + 1) * ((1 / 2 : ℝ) * Real.log s - Real.polyharmonicBeta (q + 1) d) + 1 / 2
      change regPolyC d k * (s ^ q / s * ((q : ℝ) * M + ((q : ℝ) + 1) / 2)) * (4 * ‖y‖ ^ 2) +
          regPolyC d k * (s ^ q * M) * (2 * (d : ℝ)) =
          regPolyC d k * s ^ q * ((4 * (q : ℝ) * M + 2 * ((q : ℝ) + 1)) * (‖y‖ ^ 2 / s) +
            2 * (d : ℝ) * M)
      field_simp [hs_ne]; ring
  · simp only [h, ↓reduceIte]
    let e : ℝ := (k + 1 : ℝ) - (d : ℝ) / 2
    let F : ℝ → ℝ := fun u ↦ regPolyC d k * u ^ e
    have hcomp : regPolyK d k t = F ∘ (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖z‖ ^ 2 + t) :=
      funext fun z ↦ by simp only [regPolyK, h, ↓reduceIte, Function.comp_apply, F, e]
    have hF_cd : ContDiffAt ℝ 2 F s :=
      contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne hs_ne)
    have hd1 : deriv F =ᶠ[𝓝 s] fun u ↦ regPolyC d k * (e * u ^ (e - 1)) :=
      (eventually_ne_nhds hs_ne).mono fun _ hu ↦
        ((Real.hasDerivAt_rpow_const (p := e) (Or.inl hu)).const_mul (regPolyC d k)).deriv
    have hd2 : deriv (deriv F) s = regPolyC d k * (e * ((e - 1) * s ^ (e - 2))) := by
      rw [hd1.deriv_eq, show e - 2 = e - 1 - 1 by ring]
      exact (((Real.hasDerivAt_rpow_const (p := e - 1) (Or.inl hs_ne)).const_mul e).const_mul
        (regPolyC d k)).deriv
    rw [hcomp, hF_cd.laplacian_comp (q := fun z ↦ ‖z‖ ^ 2 + t) hq, hgrad, hΔq, hd1.eq_of_nhds, hd2]
    change _ = regPolyC d k * s ^ (e - 1) * (4 * (k : ℝ) * e - 4 * e * (e - 1) * (t / s))
    have hy_sq : ‖y‖ ^ 2 = s - t := by dsimp [s]; ring
    have hs_pow : s ^ (e - 2) = s ^ (e - 1) * s⁻¹ := by
      rw [show e - 2 = (e - 1) + (-1 : ℝ) by ring, Real.rpow_add hs_pos, Real.rpow_neg_one]
    have h4e : 4 * (e - 1) + 2 * (d : ℝ) = 4 * (k : ℝ) := by dsimp [e]; ring
    rw [hy_sq, hs_pow, ← h4e]; field_simp [hs_ne]; ring

private lemma abs_log_norm_sq_add_le {E : Type*} [NormedAddCommGroup E]
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {y : E} (hy : y ≠ 0) :
    |Real.log (‖y‖ ^ 2 + t)| ≤ 2 * |Real.log ‖y‖| + Real.log (‖y‖ ^ 2 + 1) := by
  have hpos : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hy) 2
  have hlog_le : Real.log (‖y‖ ^ 2 + t) ≤ Real.log (‖y‖ ^ 2 + 1) :=
    Real.log_le_log (by linarith) (by linarith)
  have hlog_ge : 2 * Real.log ‖y‖ ≤ Real.log (‖y‖ ^ 2 + t) := by
    have := Real.log_le_log hpos (by linarith : ‖y‖ ^ 2 ≤ ‖y‖ ^ 2 + t)
    rw [Real.log_pow] at this; push_cast at this; exact this
  have hlog1 : 0 ≤ Real.log (‖y‖ ^ 2 + 1) := Real.log_nonneg (by linarith [sq_nonneg ‖y‖])
  exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log ‖y‖)],
    by linarith [abs_nonneg (Real.log ‖y‖)]⟩

private lemma abs_half_log_sub_le {E : Type*} [NormedAddCommGroup E]
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) {y : E} (hy : y ≠ 0) (β : ℝ) :
    |(1 / 2 : ℝ) * Real.log (‖y‖ ^ 2 + t) - β| ≤
      (|Real.log ‖y‖| + Real.log (‖y‖ ^ 2 + 1) + 1) * (1 + |β|) := by
  have hlog1 : 0 ≤ Real.log (‖y‖ ^ 2 + 1) := Real.log_nonneg (by linarith [sq_nonneg ‖y‖])
  have hG : 1 ≤ |Real.log ‖y‖| + Real.log (‖y‖ ^ 2 + 1) + 1 := by
    linarith [abs_nonneg (Real.log ‖y‖)]
  have h1 : |(1 / 2 : ℝ) * Real.log (‖y‖ ^ 2 + t)| ≤ |Real.log ‖y‖| + Real.log (‖y‖ ^ 2 + 1) := by
    rw [abs_mul, abs_of_nonneg (by norm_num)]
    linarith [abs_log_norm_sq_add_le ht0 ht1 hy, abs_nonneg (Real.log ‖y‖)]
  have h2 : |(1 / 2 : ℝ) * Real.log (‖y‖ ^ 2 + t) - β| ≤
      |Real.log ‖y‖| + Real.log (‖y‖ ^ 2 + 1) + |β| := (abs_sub _ _).trans (by linarith)
  nlinarith [abs_nonneg β]

private lemma locallyIntegrable_poly_mul_log_dom (d q : ℕ) (B : ℝ) :
    LocallyIntegrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      B * (‖y‖ ^ 2 + 1) ^ q * (|Real.log ‖y‖| + Real.log (‖y‖ ^ 2 + 1) + 1)) volume := by
  have hdom_inner : LocallyIntegrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      |Real.log ‖y‖| + (Real.log (‖y‖ ^ 2 + 1) + 1)) volume :=
    (locallyIntegrable_iff.mpr fun K hK ↦
      (TauCeti.locallyIntegrable_log_norm.integrableOn_isCompact hK).norm).add
      (Continuous.locallyIntegrable ((((continuous_norm.pow 2).add continuous_const).log
        fun y ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) one_pos).ne').add continuous_const))
  have hcont_a : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ B * (‖y‖ ^ 2 + 1) ^ q) :=
    continuous_const.mul (((continuous_norm.pow 2).add continuous_const).pow q)
  have hrew : (fun y : EuclideanSpace ℝ (Fin d) ↦
      B * (‖y‖ ^ 2 + 1) ^ q * (|Real.log ‖y‖| + Real.log (‖y‖ ^ 2 + 1) + 1)) =
      fun y ↦ (B * (‖y‖ ^ 2 + 1) ^ q) * (|Real.log ‖y‖| + (Real.log (‖y‖ ^ 2 + 1) + 1)) :=
    funext fun y ↦ by ring
  rw [hrew, locallyIntegrable_iff]; intro K hK
  simpa [mul_comm] using (hdom_inner.integrableOn_isCompact hK).mul_continuousOn
    hcont_a.continuousOn hK

private lemma exists_dom_sq_add_rpow {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : -(d : ℝ) < 2 * r) :
    ∃ dom : EuclideanSpace ℝ (Fin d) → ℝ, LocallyIntegrable dom volume ∧
      (∀ y, 0 ≤ dom y) ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ᵐ y : EuclideanSpace ℝ (Fin d) ∂volume,
        (‖y‖ ^ 2 + t) ^ r ≤ dom y := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  by_cases hle : r ≤ 0
  · have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < 2 * r := by
      rw [finrank_euclideanSpace_fin]; exact hr
    refine ⟨fun y ↦ ‖y‖ ^ (2 * r),
      (TauCeti.locallyIntegrable_norm_sub_rpow hs 0).congr (ae_of_all _ fun _ ↦ by simp),
      fun y ↦ Real.rpow_nonneg (norm_nonneg y) _, fun t ht ↦ ?_⟩
    filter_upwards [volume.ae_ne 0] with y hy
    have hsq := TauCeti.sq_add_rpow_le (norm_ne_zero_iff.mpr hy) ht.1.le hle
    rw [add_zero, ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y)] at hsq
    simpa using hsq
  · push Not at hle
    have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ (‖y‖ ^ 2 + 1) ^ r) :=
      ((continuous_norm.pow 2).add continuous_const).rpow_const fun y ↦
        Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg _) one_pos).ne'
    refine ⟨fun y ↦ (‖y‖ ^ 2 + 1) ^ r, hcont.locallyIntegrable,
      fun _ ↦ Real.rpow_nonneg (by positivity) _, fun t ht ↦ ae_of_all _ fun y ↦
        Real.rpow_le_rpow (add_pos_of_nonneg_of_pos (sq_nonneg _) ht.1).le
          (by linarith [ht.2]) hle.le⟩

private lemma exists_dom_regPolyK {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    ∃ dom : EuclideanSpace ℝ (Fin d) → ℝ, LocallyIntegrable dom volume ∧
      ∀ t ∈ Ioc (0 : ℝ) 1, ∀ᵐ y : EuclideanSpace ℝ (Fin d) ∂volume,
        |regPolyK d k t y| ≤ dom y := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  by_cases h : Even d ∧ d / 2 ≤ k + 1
  · let p' := k + 1 - d / 2
    let B : ℝ := |regPolyC d k| * (1 + |Real.polyharmonicBeta p' d|)
    refine ⟨fun y ↦ B * (‖y‖ ^ 2 + 1) ^ p' * (|Real.log ‖y‖| + Real.log (‖y‖ ^ 2 + 1) + 1),
      locallyIntegrable_poly_mul_log_dom d p' B, fun t ht ↦ ?_⟩
    filter_upwards [volume.ae_ne 0] with y hy
    have hreg : regPolyK d k t y = regPolyC d k * ((‖y‖ ^ 2 + t) ^ p' *
        ((1 / 2 : ℝ) * Real.log (‖y‖ ^ 2 + t) - Real.polyharmonicBeta p' d)) := by
      simp only [regPolyK, h, and_self, ↓reduceIte, p']
    rw [hreg, abs_mul, abs_mul]
    have hpow_le : |(‖y‖ ^ 2 + t) ^ p'| ≤ (‖y‖ ^ 2 + 1) ^ p' := by
      rw [abs_of_nonneg (pow_nonneg (by linarith [sq_nonneg ‖y‖, ht.1]) _)]
      exact pow_le_pow_left₀ (by linarith [sq_nonneg ‖y‖, ht.1]) (by linarith [ht.2]) _
    have hlin := abs_half_log_sub_le ht.1 ht.2 hy (Real.polyharmonicBeta p' d)
    calc |regPolyC d k| * (|(‖y‖ ^ 2 + t) ^ p'| *
            |(1 / 2 : ℝ) * Real.log (‖y‖ ^ 2 + t) - Real.polyharmonicBeta p' d|)
        ≤ |regPolyC d k| * ((‖y‖ ^ 2 + 1) ^ p' *
            ((|Real.log ‖y‖| + Real.log (‖y‖ ^ 2 + 1) + 1) *
              (1 + |Real.polyharmonicBeta p' d|))) := by gcongr
      _ = _ := by dsimp [B]; ring
  · let e : ℝ := (k + 1 : ℝ) - (d : ℝ) / 2
    have hr : -(d : ℝ) < 2 * e := by
      have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk; dsimp [e]; linarith
    obtain ⟨dom₀, hdom₀_loc, _, hdom₀⟩ := exists_dom_sq_add_rpow hd hr
    refine ⟨fun y ↦ |regPolyC d k| * dom₀ y,
      (hdom₀_loc.smul |regPolyC d k|).congr (ae_of_all _ fun _ ↦ by simp [smul_eq_mul]),
      fun t ht ↦ ?_⟩
    filter_upwards [hdom₀ t ht] with y hy_dom
    have hreg : regPolyK d k t y = regPolyC d k * (‖y‖ ^ 2 + t) ^ e := by
      simp only [regPolyK, h, ↓reduceIte, e]
    rw [hreg, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (add_pos_of_nonneg_of_pos (sq_nonneg _) ht.1).le _)]
    exact mul_le_mul_of_nonneg_left hy_dom (abs_nonneg _)

private lemma regPolyK_zero_eq (d k : ℕ) {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    regPolyK d k 0 z = polyharmonicFundamental d (k + 1) z 0 := by
  by_cases h : Even d ∧ d / 2 ≤ k + 1
  · rw [polyharmonicFundamental_of_ne_even_ge h.1 h.2 hz, sub_zero]
    simp only [regPolyK, regPolyC, h, and_self, ↓reduceIte, add_zero, Real.log_pow,
      show k + 1 - 1 = k by omega]
    rw [← pow_mul, show 2 * (k + 1 - d / 2) = 2 * (k + 1) - d by rcases h.1 with ⟨m, rfl⟩; omega]
    push_cast; ring
  · rw [polyharmonicFundamental_of_ne_not_even_ge h hz, sub_zero]
    simp only [regPolyK, regPolyC, h, ↓reduceIte, add_zero, show k + 1 - 1 = k by omega]
    rw [← Real.rpow_natCast ‖z‖ 2, ← Real.rpow_mul (norm_nonneg z), ← Real.rpow_intCast,
      show (((2 * (k + 1 : ℕ) : ℤ) - d : ℤ) : ℝ) = 2 * ((k : ℝ) + 1 - (d : ℝ) / 2) by
        push_cast; ring]
    push_cast; ring

private lemma tendsto_regPolyK (d k : ℕ) {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) :
    Tendsto (fun t ↦ regPolyK d k t y) (𝓝[>] 0)
      (𝓝 (polyharmonicFundamental d (k + 1) y 0)) := by
  rw [← regPolyK_zero_eq d k hy]
  have hs0 : ‖y‖ ^ 2 + 0 ≠ 0 := by simpa using hy
  by_cases h : Even d ∧ d / 2 ≤ k + 1
  · have hcont_t : ContinuousAt (fun t : ℝ ↦ regPolyC d k * ((‖y‖ ^ 2 + t) ^ (k + 1 - d / 2) *
        ((1 / 2 : ℝ) * Real.log (‖y‖ ^ 2 + t) - Real.polyharmonicBeta (k + 1 - d / 2) d))) 0 :=
      continuousAt_const.mul (((continuousAt_const.add continuousAt_id).pow _).mul
        ((continuousAt_const.mul ((continuousAt_const.add continuousAt_id).log hs0)).sub
          continuousAt_const))
    simpa only [regPolyK, h, and_self, ↓reduceIte] using
      hcont_t.tendsto.mono_left nhdsWithin_le_nhds
  · have hcont_t : ContinuousAt (fun t : ℝ ↦
        regPolyC d k * (‖y‖ ^ 2 + t) ^ ((k + 1 : ℝ) - (d : ℝ) / 2)) 0 :=
      continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow_const (Or.inl hs0))
    simpa only [regPolyK, h, ↓reduceIte] using hcont_t.tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_integral_regPolyK_mul {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : Continuous w) (hcw : HasCompactSupport w) :
    Tendsto (fun t ↦ ∫ y : EuclideanSpace ℝ (Fin d), regPolyK d k t y * w y) (𝓝[>] 0)
      (𝓝 (∫ y : EuclideanSpace ℝ (Fin d), polyharmonicFundamental d (k + 1) y 0 * w y)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨dom, hdom_loc, hdom⟩ := exists_dom_regPolyK hd hk
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ dom y * |w y|) ?_ ?_
    (hdom_loc.integrable_smul_right_of_hasCompactSupport hw.abs (hcw.comp_left abs_zero)) ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact ((contDiff_regPolyK d k ht).continuous.mul hw).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    filter_upwards [hdom t ht] with y hy
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
  · filter_upwards [volume.ae_ne 0] with y hy; exact (tendsto_regPolyK d k hy).mul_const _

private lemma exists_dom_laplacian_regPolyK {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    ∃ dom : EuclideanSpace ℝ (Fin d) → ℝ, LocallyIntegrable dom volume ∧
      ∀ t ∈ Ioc (0 : ℝ) 1, ∀ᵐ y : EuclideanSpace ℝ (Fin d) ∂volume,
        |-Δ (regPolyK d k t) y| ≤ dom y := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  by_cases h : Even d ∧ d / 2 ≤ k + 1
  · rcases hp_eq : k + 1 - d / 2 with _ | q
    · rcases h.1 with ⟨m, rfl⟩
      have hm2 : 2 ≤ m := by omega
      have hdiv : (m + m) / 2 = m := by omega
      let dom : EuclideanSpace ℝ (Fin (m + m)) → ℝ := fun y ↦
        |regPolyC (m + m) k| * (4 * (m : ℝ)) * ‖y‖ ^ (-2 : ℝ)
      have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + m))) : ℝ) < -2 := by
        rw [finrank_euclideanSpace_fin]
        have : (4 : ℝ) ≤ (m + m : ℕ) := by exact_mod_cast (by omega : 4 ≤ m + m)
        linarith
      have hdom_loc : LocallyIntegrable dom volume :=
        ((TauCeti.locallyIntegrable_norm_sub_rpow hs 0).smul
          (|regPolyC (m + m) k| * (4 * (m : ℝ)))).congr
          (ae_of_all _ fun y ↦ by simp [dom, smul_eq_mul])
      refine ⟨dom, hdom_loc, fun t ht ↦ ?_⟩
      filter_upwards [volume.ae_ne 0] with y hy
      have hs_pos : 0 < ‖y‖ ^ 2 + t := add_pos_of_nonneg_of_pos (sq_nonneg _) ht.1
      have hΔ : Δ (regPolyK (m + m) k t) y =
          regPolyC (m + m) k * ((2 * (m : ℝ) - 2) * ‖y‖ ^ 2 + 2 * (m : ℝ) * t) /
            (‖y‖ ^ 2 + t) ^ 2 := by
        rw [laplacian_regPolyK_of_pos (m + m) k (t := t) hs_pos]
        dsimp only [regPolyLaplacian]; rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim, hp_eq, hdiv]
      have hm1 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      have hnum_nn : 0 ≤ (2 * (m : ℝ) - 2) * ‖y‖ ^ 2 + 2 * (m : ℝ) * t := by
        nlinarith [sq_nonneg ‖y‖, ht.1]
      have hnum_le : (2 * (m : ℝ) - 2) * ‖y‖ ^ 2 + 2 * (m : ℝ) * t ≤
          4 * (m : ℝ) * (‖y‖ ^ 2 + t) := by nlinarith [sq_nonneg ‖y‖, ht.1]
      have hs_le : (‖y‖ ^ 2 + t)⁻¹ ≤ (‖y‖ ^ 2)⁻¹ :=
        inv_anti₀ (pow_pos (norm_pos_iff.mpr hy) 2) (by linarith [ht.1])
      rw [abs_neg, hΔ]
      calc |regPolyC (m + m) k * ((2 * (m : ℝ) - 2) * ‖y‖ ^ 2 + 2 * (m : ℝ) * t) /
              (‖y‖ ^ 2 + t) ^ 2|
          = |regPolyC (m + m) k| *
              (((2 * (m : ℝ) - 2) * ‖y‖ ^ 2 + 2 * (m : ℝ) * t) / (‖y‖ ^ 2 + t) ^ 2) := by
            rw [abs_div, abs_mul, abs_of_nonneg hnum_nn, abs_of_pos (pow_pos hs_pos 2),
              mul_div_assoc]
        _ ≤ |regPolyC (m + m) k| * (4 * (m : ℝ) * (‖y‖ ^ 2 + t) / (‖y‖ ^ 2 + t) ^ 2) := by gcongr
        _ = |regPolyC (m + m) k| * (4 * (m : ℝ)) * (‖y‖ ^ 2 + t)⁻¹ := by field_simp [hs_pos.ne']
        _ ≤ |regPolyC (m + m) k| * (4 * (m : ℝ)) * (‖y‖ ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left hs_le (by positivity)
        _ = dom y := by
            dsimp [dom]; rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_neg (norm_nonneg y)]; norm_num
    · let K₁ : ℝ := ((q : ℝ) + 1) * (1 + |Real.polyharmonicBeta (q + 1) d|) + 1 / 2
      let B : ℝ := |regPolyC d k| * (4 * (q : ℝ) * K₁ + 2 * ((q : ℝ) + 1) + 2 * (d : ℝ) * K₁)
      refine ⟨fun y ↦ B * (‖y‖ ^ 2 + 1) ^ q * (|Real.log ‖y‖| + Real.log (‖y‖ ^ 2 + 1) + 1),
        locallyIntegrable_poly_mul_log_dom d q B, fun t ht ↦ ?_⟩
      filter_upwards [volume.ae_ne 0] with y hy
      have hs_pos : 0 < ‖y‖ ^ 2 + t := add_pos_of_nonneg_of_pos (sq_nonneg _) ht.1
      set s : ℝ := ‖y‖ ^ 2 + t
      set L : ℝ := (1 / 2 : ℝ) * Real.log s - Real.polyharmonicBeta (q + 1) d
      set M : ℝ := ((q : ℝ) + 1) * L + 1 / 2
      set G : ℝ := |Real.log ‖y‖| + Real.log (‖y‖ ^ 2 + 1) + 1
      have hΔ : Δ (regPolyK d k t) y = regPolyC d k * s ^ q *
          ((4 * (q : ℝ) * M + 2 * ((q : ℝ) + 1)) * (‖y‖ ^ 2 / s) + 2 * (d : ℝ) * M) := by
        rw [laplacian_regPolyK_of_pos d k (t := t) hs_pos]
        dsimp only [regPolyLaplacian]; rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim, hp_eq]
      have hlog1 : 0 ≤ Real.log (‖y‖ ^ 2 + 1) := Real.log_nonneg (by linarith [sq_nonneg ‖y‖])
      have hG : 1 ≤ G := by dsimp [G]; linarith [abs_nonneg (Real.log ‖y‖)]
      have hL := abs_half_log_sub_le ht.1 ht.2 hy (Real.polyharmonicBeta (q + 1) d)
      have hM : |M| ≤ K₁ * G := by
        have h1 : |M| ≤ ((q : ℝ) + 1) * |L| + 1 / 2 := (abs_add_le _ _).trans (by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (q : ℝ) + 1),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)])
        have h2 := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ (q : ℝ) + 1)
        dsimp [K₁, L, G] at *; linarith
      have hfrac : |‖y‖ ^ 2 / s| ≤ 1 := by
        rw [abs_of_nonneg (by positivity)]; exact (div_le_one hs_pos).mpr (by linarith [ht.1])
      have hsq : |s ^ q| ≤ (‖y‖ ^ 2 + 1) ^ q := by
        rw [abs_of_nonneg (pow_nonneg hs_pos.le _)]
        exact pow_le_pow_left₀ hs_pos.le (by linarith [ht.2]) q
      have hterm : |(4 * (q : ℝ) * M + 2 * ((q : ℝ) + 1)) * (‖y‖ ^ 2 / s) + 2 * (d : ℝ) * M| ≤
          (4 * (q : ℝ) * K₁ + 2 * ((q : ℝ) + 1) + 2 * (d : ℝ) * K₁) * G := by
        have hA1 : |4 * (q : ℝ) * M + 2 * ((q : ℝ) + 1)| ≤
            4 * (q : ℝ) * |M| + 2 * ((q : ℝ) + 1) := (abs_add_le _ _).trans (by
          rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * (q : ℝ)),
            abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * ((q : ℝ) + 1))])
        have hA : |4 * (q : ℝ) * M + 2 * ((q : ℝ) + 1)| ≤
            (4 * (q : ℝ) * K₁ + 2 * ((q : ℝ) + 1)) * G := by
          have := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ 4 * (q : ℝ))
          have hqG := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ 2 * ((q : ℝ) + 1)) hG
          linarith
        have hB1 : |(4 * (q : ℝ) * M + 2 * ((q : ℝ) + 1)) * (‖y‖ ^ 2 / s) + 2 * (d : ℝ) * M| ≤
            |4 * (q : ℝ) * M + 2 * ((q : ℝ) + 1)| * |‖y‖ ^ 2 / s| + 2 * (d : ℝ) * |M| :=
          (abs_add_le _ _).trans (by
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))])
        have hB2 := mul_le_mul hA hfrac (abs_nonneg _) (by dsimp [K₁]; positivity)
        have hB3 := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℝ) ≤ 2 * (d : ℝ))
        linarith
      have hK1_0 : 0 ≤ 4 * (q : ℝ) * K₁ + 2 * ((q : ℝ) + 1) + 2 * (d : ℝ) * K₁ := by
        dsimp [K₁]; positivity
      rw [abs_neg, hΔ, abs_mul, abs_mul]
      calc |regPolyC d k| * |s ^ q| *
              |(4 * (q : ℝ) * M + 2 * ((q : ℝ) + 1)) * (‖y‖ ^ 2 / s) + 2 * (d : ℝ) * M|
          ≤ |regPolyC d k| * (‖y‖ ^ 2 + 1) ^ q *
              ((4 * (q : ℝ) * K₁ + 2 * ((q : ℝ) + 1) + 2 * (d : ℝ) * K₁) * G) := by gcongr
        _ = _ := by dsimp [B, G]; ring
  · let e : ℝ := (k + 1 : ℝ) - (d : ℝ) / 2
    let M : ℝ := 4 * (k : ℝ) * |e| + 4 * |e * (e - 1)|
    have hr : -(d : ℝ) < 2 * (e - 1) := by
      have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk; dsimp [e]; linarith
    obtain ⟨dom₀, hdom₀_loc, hdom₀_nn, hdom₀⟩ := exists_dom_sq_add_rpow hd hr
    refine ⟨fun y ↦ |regPolyC d k| * M * dom₀ y,
      (hdom₀_loc.smul (|regPolyC d k| * M)).congr (ae_of_all _ fun _ ↦ by simp [smul_eq_mul]),
      fun t ht ↦ ?_⟩
    filter_upwards [hdom₀ t ht] with y hy_dom
    have hs_pos : 0 < ‖y‖ ^ 2 + t := add_pos_of_nonneg_of_pos (sq_nonneg _) ht.1
    have hΔ : Δ (regPolyK d k t) y = regPolyC d k * (‖y‖ ^ 2 + t) ^ (e - 1) *
        (4 * (k : ℝ) * e - 4 * e * (e - 1) * (t / (‖y‖ ^ 2 + t))) := by
      rw [laplacian_regPolyK_of_pos d k (t := t) hs_pos]
      dsimp only [regPolyLaplacian]; rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
    have ht_le : |t / (‖y‖ ^ 2 + t)| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg ht.1.le hs_pos.le)]
      exact (div_le_one hs_pos).mpr (by linarith [sq_nonneg ‖y‖])
    have hM : |4 * (k : ℝ) * e - 4 * e * (e - 1) * (t / (‖y‖ ^ 2 + t))| ≤ M := by
      have h1 : |4 * (k : ℝ) * e| = 4 * (k : ℝ) * |e| := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 4 * (k : ℝ))]
      have h2 : |4 * e * (e - 1) * (t / (‖y‖ ^ 2 + t))| =
          4 * |e * (e - 1)| * |t / (‖y‖ ^ 2 + t)| := by
        rw [show 4 * e * (e - 1) = 4 * (e * (e - 1)) by ring, abs_mul, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
      have h3 := mul_le_mul_of_nonneg_left ht_le (by positivity : (0 : ℝ) ≤ 4 * |e * (e - 1)|)
      have hsub := abs_sub (4 * (k : ℝ) * e) (4 * e * (e - 1) * (t / (‖y‖ ^ 2 + t)))
      dsimp [M]; linarith
    rw [abs_neg, hΔ, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hs_pos.le _)]
    calc |regPolyC d k| * (‖y‖ ^ 2 + t) ^ (e - 1) *
            |4 * (k : ℝ) * e - 4 * e * (e - 1) * (t / (‖y‖ ^ 2 + t))|
        ≤ |regPolyC d k| * dom₀ y * M :=
          mul_le_mul (mul_le_mul_of_nonneg_left hy_dom (abs_nonneg _)) hM (abs_nonneg _)
            (mul_nonneg (abs_nonneg _) (hdom₀_nn y))
      _ = |regPolyC d k| * M * dom₀ y := by ring

private lemma tendsto_neg_laplacian_regPolyK {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) :
    Tendsto (fun t ↦ -Δ (regPolyK d k t) y) (𝓝[>] 0)
      (𝓝 (polyharmonicFundamental d k y 0)) := by
  have hyn_pos : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hy) 2
  have hs0 : ‖y‖ ^ 2 + 0 ≠ 0 := by simpa using hyn_pos.ne'
  rw [← laplacian_polyharmonicFundamental_succ hd hk hy]
  refine Tendsto.neg ?_
  have hnhds0 : (fun z ↦ polyharmonicFundamental d (k + 1) z 0) =ᶠ[𝓝 y] regPolyK d k 0 :=
    (eventually_ne_nhds hy).mono fun z hz ↦ (regPolyK_zero_eq d k hz).symm
  rw [(laplacian_congr_nhds hnhds0).eq_of_nhds,
    laplacian_regPolyK_of_pos d k (t := 0) (y := y) (by simpa using hyn_pos)]
  have hcont_lap : ContinuousAt (fun t ↦ regPolyLaplacian d k t y) 0 := by
    by_cases h : Even d ∧ d / 2 ≤ k + 1
    · rcases hp_eq : k + 1 - d / 2 with _ | q
      · rw [show (fun t ↦ regPolyLaplacian d k t y) = fun t ↦
            regPolyC d k * ((2 * ((d / 2 : ℕ) : ℝ) - 2) * ‖y‖ ^ 2 + 2 * ((d / 2 : ℕ) : ℝ) * t) /
              (‖y‖ ^ 2 + t) ^ 2 from funext fun _ ↦ by
          dsimp only [regPolyLaplacian]; rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim, hp_eq]]
        exact (continuousAt_const.mul (continuousAt_const.add
          (continuousAt_const.mul continuousAt_id))).div
          ((continuousAt_const.add continuousAt_id).pow 2) (pow_ne_zero 2 hs0)
      · let Mf : ℝ → ℝ := fun t ↦ ((q : ℝ) + 1) *
          ((1 / 2 : ℝ) * Real.log (‖y‖ ^ 2 + t) - Real.polyharmonicBeta (q + 1) d) + 1 / 2
        have hMc : ContinuousAt Mf 0 := (continuousAt_const.mul ((continuousAt_const.mul
          ((continuousAt_const.add continuousAt_id).log hs0)).sub
          continuousAt_const)).add continuousAt_const
        rw [show (fun t ↦ regPolyLaplacian d k t y) = fun t ↦
            regPolyC d k * (‖y‖ ^ 2 + t) ^ q * ((4 * (q : ℝ) * Mf t + 2 * ((q : ℝ) + 1)) *
              (‖y‖ ^ 2 / (‖y‖ ^ 2 + t)) + 2 * (d : ℝ) * Mf t) from funext fun _ ↦ by
          dsimp only [regPolyLaplacian, Mf]; rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim, hp_eq]]
        exact (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).pow q)).mul
          ((((continuousAt_const.mul hMc).add continuousAt_const).mul
            (continuousAt_const.div (continuousAt_const.add continuousAt_id) hs0)).add
            (continuousAt_const.mul hMc))
    · let e : ℝ := (k + 1 : ℝ) - (d : ℝ) / 2
      rw [show (fun t ↦ regPolyLaplacian d k t y) = fun t ↦
          regPolyC d k * (‖y‖ ^ 2 + t) ^ (e - 1) *
            (4 * (k : ℝ) * e - 4 * e * (e - 1) * (t / (‖y‖ ^ 2 + t))) from funext fun _ ↦ by
        dsimp only [regPolyLaplacian, e]; rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]]
      exact (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow_const
        (Or.inl hs0))).mul (continuousAt_const.sub (continuousAt_const.mul
          (continuousAt_id.div (continuousAt_const.add continuousAt_id) hs0)))
  refine (hcont_lap.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact (laplacian_regPolyK_of_pos d k (t := t) (add_pos_of_nonneg_of_pos (sq_nonneg _) ht)).symm

private lemma tendsto_integral_neg_laplacian_regPolyK_mul {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : Continuous w) (hcw : HasCompactSupport w) :
    Tendsto (fun t ↦ ∫ y : EuclideanSpace ℝ (Fin d), -Δ (regPolyK d k t) y * w y) (𝓝[>] 0)
      (𝓝 (∫ y : EuclideanSpace ℝ (Fin d), polyharmonicFundamental d k y 0 * w y)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨dom, hdom_loc, hdom⟩ := exists_dom_laplacian_regPolyK hd hk
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ dom y * |w y|) ?_ ?_
    (hdom_loc.integrable_smul_right_of_hasCompactSupport hw.abs (hcw.comp_left abs_zero)) ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact ((contDiff_regPolyK d k ht).continuous_laplacian.neg.mul hw).aestronglyMeasurable
  · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    filter_upwards [hdom t ht] with y hy
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right hy (abs_nonneg _)
  · filter_upwards [volume.ae_ne 0] with y hy
    exact (tendsto_neg_laplacian_regPolyK hd hk hy).mul_const _

/-- **Inductive integration-by-parts stepping for fundamental solutions**:
for `d ≥ 1`, `k ≥ 1`, any `C²` compactly supported function `ψ`, and any pole `x'`,
`∫ x, (-Δ ψ x) * G_{k+1}^d(x, x') = ∫ x, ψ x * G_k^d(x, x')`. -/
theorem integral_neg_laplacian_mul_polyharmonicFundamental_succ {d k : ℕ} (hd : 1 ≤ d)
    (hk : 1 ≤ k) (x' : EuclideanSpace ℝ (Fin d)) {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ) :
    ∫ x, (-Δ ψ x) * polyharmonicFundamental d (k + 1) x x' =
      ∫ x, ψ x * polyharmonicFundamental d k x x' := by
  have hzero (w : EuclideanSpace ℝ (Fin d) → ℝ) (hw : ContDiff ℝ 2 w)
      (hcw : HasCompactSupport w) :
      ∫ y, (-Δ w y) * polyharmonicFundamental d (k + 1) y 0 =
        ∫ y, w y * polyharmonicFundamental d k y 0 := by
    have hgreen : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ∫ y, regPolyK d k t y * (-Δ w y) = ∫ y, (-Δ (regPolyK d k t) y) * w y :=
      eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ by
        have h2 := integral_laplacian_mul_eq_integral_mul_laplacian (contDiff_regPolyK d k ht)
          hw hcw
        have hl : (fun y ↦ regPolyK d k t y * (-Δ w y)) = fun y ↦ -(Δ w y * regPolyK d k t y) :=
          funext fun y ↦ by ring
        have hr : (fun y ↦ (-Δ (regPolyK d k t) y) * w y) =
            fun y ↦ -(w y * Δ (regPolyK d k t) y) := funext fun y ↦ by ring
        rw [hl, hr, integral_neg, integral_neg, h2]
    have hL : Tendsto (fun t ↦ ∫ y, regPolyK d k t y * (-Δ w y)) (𝓝[>] 0)
        (𝓝 (∫ y, (-Δ w y) * polyharmonicFundamental d (k + 1) y 0)) := by
      simpa only [mul_comm, Pi.neg_apply] using
        tendsto_integral_regPolyK_mul hd hk hw.continuous_laplacian.neg hcw.laplacian.neg
    have hR : Tendsto (fun t ↦ ∫ y, (-Δ (regPolyK d k t) y) * w y) (𝓝[>] 0)
        (𝓝 (∫ y, w y * polyharmonicFundamental d k y 0)) := by
      simpa only [mul_comm] using
        tendsto_integral_neg_laplacian_regPolyK_mul hd hk hw.continuous hcw
    exact tendsto_nhds_unique (hL.congr' hgreen) hR
  have h := hzero (fun y ↦ ψ (y + x')) (hψ.comp (contDiff_id.add contDiff_const))
    (hc.comp_homeomorph (Homeomorph.addRight x'))
  rw [TauCeti.laplacian_comp_add_right] at h
  rw [← integral_add_right_eq_self (fun x ↦ (-Δ ψ x) * polyharmonicFundamental d (k + 1) x x') x',
    ← integral_add_right_eq_self (fun x ↦ ψ x * polyharmonicFundamental d k x x') x']
  simp_rw [← polyharmonicFundamental_sub_zero d _ _ x', add_sub_cancel_right]; exact h

private def realEquivFin1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  invFun x := x 0
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' t := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; change √(‖t‖ ^ 2) = ‖t‖
    rw [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma laplacian_real_eq_deriv_deriv (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (t : ℝ) :
    Δ f t = deriv (deriv f) t := by
  let b := (stdOrthonormalBasis ℝ ℝ).reindex (finCongr (Module.finrank_self ℝ))
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b (h1.differentiable one_ne_zero t),
    Fin.sum_univ_one]
  have hsq : b 0 * b 0 = 1 := by rcases orthonormalBasis_one_dim b with hb | hb <;> simp [hb]
  have hfd : (fun y : ℝ ↦ fderiv ℝ f y (b 0)) = fun y ↦ b 0 * deriv f y := funext fun y ↦ by
    simpa only [smul_eq_mul, mul_one, fderiv_apply_one_eq_deriv] using
      (fderiv ℝ f y).map_smul (b 0) (1 : ℝ)
  have hd_diff : Differentiable ℝ (deriv f) := by
    rw [show deriv f = fun y ↦ fderiv ℝ f y 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv.symm]
    exact (h1.clm_apply contDiff_const).differentiable one_ne_zero
  have hf_eq := (fderiv ℝ (fun y ↦ b 0 * deriv f y) t).map_smul (b 0) (1 : ℝ)
  simp only [smul_eq_mul, mul_one, fderiv_apply_one_eq_deriv,
    ((hd_diff t).hasDerivAt.const_mul (b 0)).deriv] at hf_eq
  rw [hfd, hf_eq, ← mul_assoc, hsq, one_mul]

private lemma integral_neg_laplacian_mul_polyharmonicFundamental_one_one
    (x' : EuclideanSpace ℝ (Fin 1)) {φ : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∫ x, (-Δ φ x) * polyharmonicFundamental 1 1 x x' = φ x' := by
  let ψ : ℝ → ℝ := fun t ↦ φ (realEquivFin1 t + x')
  have hψ_cd : ContDiff ℝ 2 ψ := hφ.comp ((realEquivFin1.contDiff.of_le le_top).add contDiff_const)
  have hψ_cs : HasCompactSupport ψ :=
    (hc.comp_homeomorph (Homeomorph.addRight x')).comp_homeomorph realEquivFin1.toHomeomorph
  have hΔ_eq (t : ℝ) : Δ φ (realEquivFin1 t + x') = deriv (deriv ψ) t := by
    have hψ_eq : ψ = (fun x ↦ φ (x + x')) ∘ realEquivFin1 := rfl
    rw [← laplacian_real_eq_deriv_deriv ψ hψ_cd t, hψ_eq,
      TauCeti.laplacian_comp_linearIsometryEquiv_right realEquivFin1, Function.comp_apply,
      TauCeti.laplacian_comp_add_right]
  have hint_tr : ∫ x, (-Δ φ x) * polyharmonicFundamental 1 1 x x' =
      (1 / 2 : ℝ) * ∫ t : ℝ, deriv (deriv ψ) t * |t| := by
    rw [← integral_add_right_eq_self (fun x ↦ (-Δ φ x) * polyharmonicFundamental 1 1 x x') x',
      ← realEquivFin1.measurePreserving.integral_comp
        realEquivFin1.toHomeomorph.toMeasurableEquiv.measurableEmbedding, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    dsimp only
    rw [polyharmonicFundamental_one_one, add_sub_cancel_right, hΔ_eq t, realEquivFin1.norm_map,
      Real.norm_eq_abs]; ring
  obtain ⟨R₀, hR₀⟩ := hψ_cs.isBounded.subset_closedBall (0 : ℝ)
  let R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by positivity
  have hR₀_lt : R₀ < R := lt_of_le_of_lt (le_max_left R₀ 0) (lt_add_one _)
  have hψ_out (t : ℝ) (ht : R ≤ |t|) : ψ t = 0 ∧ deriv ψ t = 0 ∧ deriv (deriv ψ) t = 0 := by
    have hnot : t ∉ tsupport ψ := fun hm ↦ by
      have := hR₀ hm; simp only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
      linarith
    have hnhds : ψ =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with u hu
      exact image_eq_zero_of_notMem_tsupport hu
    have h1d : deriv ψ =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) :=
      hnhds.eventuallyEq_nhds.mono fun _ hu ↦ by rw [hu.deriv_eq, deriv_const']
    exact ⟨hnhds.self_of_nhds, h1d.self_of_nhds, by rw [h1d.deriv_eq, deriv_const']⟩
  have hψ_R := hψ_out R (by rw [abs_of_pos hR_pos])
  have hψ_negR := hψ_out (-R) (by rw [abs_neg, abs_of_pos hR_pos])
  have h1 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ_cd.fderiv_right (by norm_num)
  have hderiv_eq : (fun y : ℝ ↦ fderiv ℝ ψ y (1 : ℝ)) = deriv ψ :=
    funext fun _ ↦ fderiv_apply_one_eq_deriv
  have hdd_cont : Continuous (deriv (deriv ψ)) :=
    (((h1.clm_apply contDiff_const).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).congr fun t ↦ by
        change fderiv ℝ (fun y : ℝ ↦ fderiv ℝ ψ y (1 : ℝ)) t (1 : ℝ) = deriv (deriv ψ) t
        rw [hderiv_eq, fderiv_apply_one_eq_deriv]
  have hint_interval : ∫ t : ℝ, deriv (deriv ψ) t * |t| =
      ∫ t in (-R)..R, deriv (deriv ψ) t * |t| := by
    rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht; rw [mem_Ioc, not_and_or, not_lt, not_le] at ht
    have hgt : R ≤ |t| := by
      rcases ht with h | h
      · rw [abs_of_nonpos (by linarith)]; linarith
      · exact h.le.trans (le_abs_self t)
    rw [(hψ_out t hgt).2.2, zero_mul]
  have hint_abs (a b : ℝ) : IntervalIntegrable (fun t ↦ deriv (deriv ψ) t * |t|) volume a b :=
    (hdd_cont.mul continuous_abs).intervalIntegrable a b
  have hsplit : ∫ t in (-R)..R, deriv (deriv ψ) t * |t| =
      (∫ t in (-R)..0, deriv (deriv ψ) t * (-t)) + (∫ t in (0 : ℝ)..R, deriv (deriv ψ) t * t) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint_abs (-R) 0) (hint_abs 0 R)]
    congr 1
    · refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le (by linarith : -R ≤ 0)] at ht; rw [abs_of_nonpos ht.2]
    · refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hR_pos.le] at ht; rw [abs_of_nonneg ht.1]
  have hd2_at (t : ℝ) : HasDerivAt (deriv ψ) (deriv (deriv ψ) t) t := by
    have hd1 : Differentiable ℝ (deriv ψ) := by
      rw [← hderiv_eq]; exact (h1.clm_apply contDiff_const).differentiable one_ne_zero
    exact (hd1 t).hasDerivAt
  have hpos_int : ∫ t in (0 : ℝ)..R, deriv (deriv ψ) t * t = ψ 0 := by
    have hci : IntervalIntegrable (fun t ↦ deriv (deriv ψ) t * t) volume 0 R :=
      (hdd_cont.mul continuous_id).intervalIntegrable 0 R
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ deriv ψ s * s - ψ s)
      (fun t _ ↦ (((hd2_at t).mul (hasDerivAt_id t)).sub
        ((hψ_cd.differentiable (by norm_num) t).hasDerivAt)).congr_deriv (by dsimp only [id]; ring))
      hci, hψ_R.1, hψ_R.2.1]; ring
  have hneg_int : ∫ t in (-R)..0, deriv (deriv ψ) t * (-t) = ψ 0 := by
    have hci : IntervalIntegrable (fun t ↦ deriv (deriv ψ) t * (-t)) volume (-R) 0 :=
      (hdd_cont.mul continuous_id.neg).intervalIntegrable (-R) 0
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ ψ s - deriv ψ s * s)
      (fun t _ ↦ (((hψ_cd.differentiable (by norm_num) t).hasDerivAt).sub
        ((hd2_at t).mul (hasDerivAt_id t))).congr_deriv (by dsimp only [id]; ring))
      hci, hψ_negR.1, hψ_negR.2.1]; ring
  rw [hint_tr, hint_interval, hsplit, hpos_int, hneg_int, show ψ 0 = φ x' by simp [ψ]]; ring

/-- **Distributional fundamental solution identity**: for all `d ≥ 1`, `k ≥ 1`, any pole `x'`,
and any compactly supported `C^{2k}` function `φ : EuclideanSpace ℝ (Fin d) → ℝ`,
`∫ x, ((-1)^k * iteratedLaplacian k φ x) * polyharmonicFundamental d k x x' = φ x'`. -/
theorem integral_iteratedLaplacian_mul_polyharmonicFundamental {d k : ℕ} (hd : 1 ≤ d)
    (hk : 1 ≤ k) (x' : EuclideanSpace ℝ (Fin d)) {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ (2 * k : ℕ) φ) (hc : HasCompactSupport φ) :
    ∫ x, ((-1 : ℝ) ^ k * iteratedLaplacian k φ x) * polyharmonicFundamental d k x x' = φ x' := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [pow_one, neg_one_mul, iteratedLaplacian_one]
    rcases (by omega : d = 1 ∨ d = 2 ∨ 3 ≤ d) with rfl | rfl | hd3
    · exact integral_neg_laplacian_mul_polyharmonicFundamental_one_one x' hφ hc
    · let e := Complex.orthonormalBasisOneI.repr
      have he_eq (z : ℂ) : polyharmonicFundamental 2 1 (e z) x' =
          TauCeti.planarNewtonianKernel (z - e.symm x') := by
        simpa using polyharmonicFundamental_one_two_eq_planarNewtonianKernel e z (e.symm x')
      rw [← e.measurePreserving.integral_comp
        e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun x ↦ (-Δ φ x) * polyharmonicFundamental 2 1 x x')]
      have hrewrite : (fun z : ℂ ↦ (-Δ φ (e z)) * polyharmonicFundamental 2 1 (e z) x') =
          fun z ↦ -(Δ (φ ∘ e) z * TauCeti.planarNewtonianKernel (z - e.symm x')) := by
        funext z; rw [he_eq z, TauCeti.laplacian_comp_linearIsometryEquiv_right e φ]
        simp only [Function.comp_apply]; ring
      rw [hrewrite, integral_neg, TauCeti.integral_laplacian_mul_planarNewtonianKernel_sub
        (hφ.comp e.contDiff) (hc.comp_homeomorph e.toHomeomorph) (e.symm x'),
        neg_neg, Function.comp_apply, e.apply_symm_apply]
    · have hrewrite : (fun x : EuclideanSpace ℝ (Fin d) ↦
          (-Δ φ x) * polyharmonicFundamental d 1 x x') =
          fun x ↦ -(Δ φ x * TauCeti.newtonianKernel d (x - x')) := funext fun x ↦ by
        rw [polyharmonicFundamental_one_of_three_le_eq_newtonianKernel hd3 x x']; ring
      rw [hrewrite, integral_neg,
        TauCeti.integral_laplacian_mul_newtonianKernel_sub (by omega) (by omega) hφ hc x',
        neg_neg]
  | succ k hk_ge ih =>
    let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ (-1 : ℝ) ^ k * iteratedLaplacian k φ x
    have hk2 : ((2 : ℕ) : WithTop ℕ∞) + ((2 * k : ℕ) : WithTop ℕ∞) ≤
        ((2 * (k + 1) : ℕ) : WithTop ℕ∞) := by
      rw [← Nat.cast_add]; exact_mod_cast (by omega : 2 + 2 * k ≤ 2 * (k + 1))
    have hiter_cd : ContDiff ℝ 2 (iteratedLaplacian k φ) := hφ.iteratedLaplacian hk2
    have hΔψ (x) : -Δ ψ x = (-1 : ℝ) ^ (k + 1) * iteratedLaplacian (k + 1) φ x := by
      have hsmul : ψ = ((-1 : ℝ) ^ k) • iteratedLaplacian k φ := rfl
      rw [hsmul, laplacian_smul _ hiter_cd.contDiffAt, smul_eq_mul, ← iteratedLaplacian_succ,
        pow_succ]; ring
    have hstep := integral_neg_laplacian_mul_polyharmonicFundamental_succ hd hk_ge x' (ψ := ψ)
      (contDiff_const.mul hiter_cd) (hasCompactSupport_iteratedLaplacian hc).mul_left
    simp_rw [hΔψ] at hstep; rw [hstep]
    exact ih (hφ.of_le (by exact_mod_cast (by omega : 2 * k ≤ 2 * (k + 1))))

private lemma distribution_laplacianCLM_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Opens E} (T : 𝓓'(Ω, ℝ)) (φ : 𝓓(Ω, ℝ)) :
    LineDeriv.laplacianCLM ℝ E 𝓓'(Ω, ℝ) T φ = T (LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ) φ) := by
  rw [LineDeriv.laplacianCLM_eq_sum (stdOrthonormalBasis ℝ E) T,
    LineDeriv.laplacianCLM_eq_sum (stdOrthonormalBasis ℝ E) φ]
  simp only [FunLike.coe_sum, Finset.sum_apply, Distribution.lineDerivOp_apply_apply,
    map_neg, neg_neg, map_sum]

private lemma distribution_iterate_laplacianCLM_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Opens E} (k : ℕ) (T : 𝓓'(Ω, ℝ))
    (φ : 𝓓(Ω, ℝ)) : (LineDeriv.laplacianCLM ℝ E 𝓓'(Ω, ℝ))^[k] T φ =
      T ((LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ))^[k] φ) := by
  induction k generalizing T φ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply, distribution_laplacianCLM_apply,
      ih]

private lemma coe_iterate_testFunction_laplacianCLM {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Opens E} (k : ℕ) (φ : 𝓓(Ω, ℝ)) :
    ⇑((LineDeriv.laplacianCLM ℝ E 𝓓(Ω, ℝ))^[k] φ) = iteratedLaplacian k (φ : E → ℝ) := by
  induction k generalizing φ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', iteratedLaplacian_succ]
    funext x; rw [TestFunction.laplacianCLM_apply, ih]

/-- **Distributional equation `(-Δ)^k G_k^d(·, x') = δ_{x'}`** on `𝓓((⊤ : Opens _), ℝ)` for
`d ≥ 1` and `k ≥ 1`. -/
theorem polyharmonicFundamental_distribution_eq {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (x' : EuclideanSpace ℝ (Fin d)) :
    (-1 : ℝ) ^ k •
        (LineDeriv.laplacianCLM ℝ (EuclideanSpace ℝ (Fin d))
          𝓓'((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ))^[k]
          (Distribution.ofFun ⊤ (fun x ↦ polyharmonicFundamental d k x x') volume ⊤) =
      Distribution.delta x' := by
  ext φ
  rw [smul_apply, smul_eq_mul, distribution_iterate_laplacianCLM_apply,
    Distribution.ofFun_apply
      ((locallyIntegrable_polyharmonicFundamental hd hk x').locallyIntegrableOn _),
    Distribution.delta_apply, coe_iterate_testFunction_laplacianCLM, ← integral_const_mul]
  have hrew : (fun x ↦ (-1 : ℝ) ^ k * (iteratedLaplacian k (φ : EuclideanSpace ℝ (Fin d) → ℝ) x •
      polyharmonicFundamental d k x x')) =
      fun x ↦ ((-1 : ℝ) ^ k * iteratedLaplacian k (φ : EuclideanSpace ℝ (Fin d) → ℝ) x) *
        polyharmonicFundamental d k x x' := funext fun x ↦ by simp only [smul_eq_mul]; ring
  rw [hrew]
  exact integral_iteratedLaplacian_mul_polyharmonicFundamental hd hk x'
    (φ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)) φ.hasCompactSupport

/-- Test-function pairing form of `polyharmonicFundamental_distribution_eq`:
for any `φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)`, pairing `G_k^d(·, x')` against
`(-1)^k Δ^k φ` evaluates `φ x'`. -/
theorem polyharmonicFundamental_distribution_apply {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (x' : EuclideanSpace ℝ (Fin d)) (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ)) :
    ∫ x, ((-1 : ℝ) ^ k * iteratedLaplacian k (φ : EuclideanSpace ℝ (Fin d) → ℝ) x) *
        polyharmonicFundamental d k x x' = φ x' :=
  integral_iteratedLaplacian_mul_polyharmonicFundamental hd hk x'
    (φ.contDiff.of_le (WithTop.coe_le_coe.mpr le_top)) φ.hasCompactSupport

/-! ## Concrete Evaluations and Non-Vacuity Witnesses -/

/-- Explicit off-diagonal evaluation for `d = 2, k = 2`:
`G_2^2(x, x') = ‖x - x'‖^2 / (8π) * (log ‖x - x'‖ - 1)`. -/
theorem polyharmonicFundamental_two_two_of_ne {x x' : EuclideanSpace ℝ (Fin 2)} (hxx' : x ≠ x') :
    polyharmonicFundamental 2 2 x x' = ‖x - x'‖ ^ 2 / (8 * Real.pi) * (Real.log ‖x - x'‖ - 1) := by
  rw [polyharmonicFundamental_of_ne_even_ge (by decide) (by omega) hxx']
  norm_num [Real.polyharmonicBeta_one_two]

/-- Off-diagonal evaluation for `d = 4, k = 2`: `G_2^4(x, x') = -(8π²)⁻¹ * log ‖x - x'‖`. -/
theorem polyharmonicFundamental_four_two_of_ne {x x' : EuclideanSpace ℝ (Fin 4)} (hxx' : x ≠ x') :
    polyharmonicFundamental 4 2 x x' = -(8 * Real.pi ^ 2)⁻¹ * Real.log ‖x - x'‖ := by
  rw [polyharmonicFundamental_of_ne_even_ge (by decide) (by omega) hxx']
  norm_num [Real.polyharmonicBeta_zero_left]; ring

/-- Explicit evaluation for `d = 3, k = 1`: `G_1^3(x, x') = (4π ‖x - x'‖)⁻¹`. -/
theorem polyharmonicFundamental_three_one (x x' : EuclideanSpace ℝ (Fin 3)) :
    polyharmonicFundamental 3 1 x x' = (4 * Real.pi * ‖x - x'‖)⁻¹ := by
  rw [polyharmonicFundamental_one_of_three_le_eq_newtonianKernel (by omega),
    TauCeti.newtonianKernel_three]

/-- Non-vacuity witness at `d = 2, k = 2`: `G_2^2((1/2, 0), 0) < 0`. -/
theorem polyharmonicFundamental_two_two_half_neg :
    polyharmonicFundamental 2 2 (WithLp.toLp 2 ![2⁻¹, 0]) 0 < 0 := by
  have hne : (WithLp.toLp 2 ![2⁻¹, 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num at h0
  have hnorm : ‖(WithLp.toLp 2 ![2⁻¹, 0] : EuclideanSpace ℝ (Fin 2))‖ = 2⁻¹ := by
    rw [EuclideanSpace.norm_eq]; norm_num [Fin.sum_univ_two]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  rw [polyharmonicFundamental_two_two_of_ne hne, sub_zero, hnorm]
  exact mul_neg_of_pos_of_neg (by positivity)
    (by linarith [Real.log_neg (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (2⁻¹ : ℝ) < 1)])

/-- Non-vacuity witness at `d = 4, k = 2`: `0 < G_2^4((1/2, 0, 0, 0), 0)`. -/
theorem polyharmonicFundamental_four_two_half_pos :
    0 < polyharmonicFundamental 4 2 (WithLp.toLp 2 ![2⁻¹, 0, 0, 0]) 0 := by
  have hne : (WithLp.toLp 2 ![2⁻¹, 0, 0, 0] : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) h; norm_num at h0
  have hnorm : ‖(WithLp.toLp 2 ![2⁻¹, 0, 0, 0] : EuclideanSpace ℝ (Fin 4))‖ = 2⁻¹ := by
    rw [EuclideanSpace.norm_eq]; norm_num [Fin.sum_univ_four]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  rw [polyharmonicFundamental_four_two_of_ne hne, sub_zero, hnorm]
  exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr (by positivity))
    (Real.log_neg (by norm_num) (by norm_num))

end InnerProductSpace
