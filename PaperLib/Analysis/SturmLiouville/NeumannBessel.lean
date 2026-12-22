module

public import PaperLib.Analysis.SturmLiouville.TransmutationIntegral

import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Neumann Series of Spherical Bessel Functions for Regular Sturm–Liouville Solutions

Neumann series of spherical Bessel functions (NSBF) representations for the Carathéodory
fundamental solutions $\varphi(\rho, x)$, $S(\rho, x)$, $T(\rho, x)$ and their spatial derivatives
$\varphi'(\rho, x)$, $S'(\rho, x)$ of regular Sturm–Liouville equations $-y'' + q(x) y = \rho^2 y$
with real-valued $q \in L^2(0, L)$, together with starting-coefficient identities and potential
recovery formulas, proved under standard Lean axioms.

## Main declarations

* `SturmLiouville.nsbfPhiCoeff`, `SturmLiouville.nsbfSinCoeff`,
  `SturmLiouville.nsbfPhiDerivCoeff`, `SturmLiouville.nsbfSinDerivCoeff`,
  `SturmLiouville.nsbfTermCoeff`, `SturmLiouville.nsbfPhiPartial`,
  `SturmLiouville.nsbfSinPartial`, `SturmLiouville.nsbfPhiDerivPartial`,
  `SturmLiouville.nsbfSinDerivPartial`, `SturmLiouville.nsbfTermPartial`.
* `SturmLiouville.hasSum_phiSol_nsbf`, `SturmLiouville.hasSum_sinSol_nsbf`,
  `SturmLiouville.hasSum_sinSol_nsbf_of_ne_zero`, `SturmLiouville.hasSum_phiDeriv_nsbf`,
  `SturmLiouville.hasSum_sinDeriv_nsbf`, `SturmLiouville.hasSum_sinDeriv_nsbf_of_ne_zero`,
  `SturmLiouville.hasSum_termSol_nsbf`, `SturmLiouville.hasSum_termSol_nsbf_of_ne_zero`,
  `SturmLiouville.hasSum_termSol_nsbf_centered`,
  `SturmLiouville.hasSum_termSol_nsbf_centered_of_ne_zero`.
* `SturmLiouville.nsbfPhiCoeff_zero_eq`, `SturmLiouville.nsbfSinCoeff_zero_eq`,
  `SturmLiouville.nsbfPhiDerivCoeff_zero_eq`, `SturmLiouville.nsbfSinDerivCoeff_zero_eq`,
  `SturmLiouville.nsbfSinDerivCoeff_zero_eq_deriv`,
  `SturmLiouville.hasDerivAt_nsbfPhiCoeff_zero`,
  `SturmLiouville.hasDerivAt_nsbfPhiCoeff_zero_deriv`,
  `SturmLiouville.eq_div_nsbfPhiCoeff_zero_add_one`,
  `SturmLiouville.hasDerivAt_mul_nsbfSinCoeff_zero`,
  `SturmLiouville.hasDerivAt_mul_nsbfSinCoeff_zero_deriv`,
  `SturmLiouville.eq_div_mul_nsbfSinCoeff_zero`.

## References

* Sergei A. Avdonin, Kira V. Khmelnytskaya, Vladislav V. Kravchenko, *Recovery of a potential on
  a quantum star graph from Weyl's matrix*, arXiv:2210.15536 (2022) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace SturmLiouville

/-! ### NSBF expansion coefficients and entire partial sums -/

/-- The $n$-th NSBF coefficient $g_n(x) = (4n + 1) x \int_{-1}^1 K(x, x u) P_{2n}(u)\,du$
for the Neumann-normalized fundamental solution $\varphi(\rho, x)$. -/
def nsbfPhiCoeff (q : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (4 * (n : ℝ) + 1) * x * legendreMoment (fun u ↦ povznerLevitanKernel q x (x * u)) (2 * n)

/-- Definitional equation for `nsbfPhiCoeff`. -/
theorem nsbfPhiCoeff_def (q : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    nsbfPhiCoeff q n x =
      (4 * (n : ℝ) + 1) * x *
        legendreMoment (fun u ↦ povznerLevitanKernel q x (x * u)) (2 * n) := by rfl

@[simp] theorem nsbfPhiCoeff_zero_right (q : ℝ → ℝ) (n : ℕ) :
    nsbfPhiCoeff q n 0 = 0 := by simp [nsbfPhiCoeff]

/-- The $n$-th NSBF coefficient $s_n(x) = (4n + 3) x \int_{-1}^1 K(x, x u) P_{2n+1}(u)\,du$
for the Dirichlet-normalized fundamental solution $S(\rho, x)$. -/
def nsbfSinCoeff (q : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (4 * (n : ℝ) + 3) * x * legendreMoment (fun u ↦ povznerLevitanKernel q x (x * u)) (2 * n + 1)

/-- Definitional equation for `nsbfSinCoeff`. -/
theorem nsbfSinCoeff_def (q : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    nsbfSinCoeff q n x =
      (4 * (n : ℝ) + 3) * x *
        legendreMoment (fun u ↦ povznerLevitanKernel q x (x * u)) (2 * n + 1) := by rfl

@[simp] theorem nsbfSinCoeff_zero_right (q : ℝ → ℝ) (n : ℕ) :
    nsbfSinCoeff q n 0 = 0 := by simp [nsbfSinCoeff]

/-- The $n$-th NSBF derivative coefficient
$\gamma_n(x) = (4n + 1) x \int_{-1}^1 \Gamma(x, x u) P_{2n}(u)\,du$ for $\varphi'(\rho, x)$. -/
def nsbfPhiDerivCoeff (q : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (4 * (n : ℝ) + 1) * x *
    legendreMoment (fun u ↦ povznerLevitanDerivKernel q x (x * u)) (2 * n)

/-- Definitional equation for `nsbfPhiDerivCoeff`. -/
theorem nsbfPhiDerivCoeff_def (q : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    nsbfPhiDerivCoeff q n x =
      (4 * (n : ℝ) + 1) * x *
        legendreMoment (fun u ↦ povznerLevitanDerivKernel q x (x * u)) (2 * n) := by rfl

@[simp] theorem nsbfPhiDerivCoeff_zero_right (q : ℝ → ℝ) (n : ℕ) :
    nsbfPhiDerivCoeff q n 0 = 0 := by simp [nsbfPhiDerivCoeff]

/-- The $n$-th NSBF derivative coefficient
$\sigma_n(x) = (4n + 3) x \int_{-1}^1 \Gamma(x, x u) P_{2n+1}(u)\,du$ for $S'(\rho, x)$. -/
def nsbfSinDerivCoeff (q : ℝ → ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (4 * (n : ℝ) + 3) * x *
    legendreMoment (fun u ↦ povznerLevitanDerivKernel q x (x * u)) (2 * n + 1)

/-- Definitional equation for `nsbfSinDerivCoeff`. -/
theorem nsbfSinDerivCoeff_def (q : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    nsbfSinDerivCoeff q n x =
      (4 * (n : ℝ) + 3) * x *
        legendreMoment (fun u ↦ povznerLevitanDerivKernel q x (x * u)) (2 * n + 1) := by rfl

@[simp] theorem nsbfSinDerivCoeff_zero_right (q : ℝ → ℝ) (n : ℕ) :
    nsbfSinDerivCoeff q n 0 = 0 := by simp [nsbfSinDerivCoeff]

/-- The $n$-th NSBF coefficient $t_n(x) = \widetilde{s}_n(L - x)$ for the right-endpoint
fundamental solution $T(\rho, x) = -\widetilde{S}(\rho, L - x)$. -/
def nsbfTermCoeff (q : ℝ → ℝ) (L : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  nsbfSinCoeff (fun u ↦ q (L - u)) n (L - x)

/-- Definitional equation for `nsbfTermCoeff`. -/
theorem nsbfTermCoeff_def (q : ℝ → ℝ) (L : ℝ) (n : ℕ) (x : ℝ) :
    nsbfTermCoeff q L n x = nsbfSinCoeff (fun u ↦ q (L - u)) n (L - x) := by rfl

@[simp] theorem nsbfTermCoeff_right (q : ℝ → ℝ) (L : ℝ) (n : ℕ) :
    nsbfTermCoeff q L n L = 0 := by simp [nsbfTermCoeff]

/-- Entire NSBF partial sum $\varphi_N(\rho, x) = \cos(\rho x) +
\sum_{n=0}^N (-1)^n g_n(x)\, j_{2n}(\rho x)$. -/
def nsbfPhiPartial (q : ℝ → ℝ) (N : ℕ) (ρ : ℂ) (x : ℝ) : ℂ :=
  cos (ρ * x) + ∑ n ∈ Finset.range (N + 1),
    (-1 : ℂ) ^ n * (nsbfPhiCoeff q n x : ℂ) * sphericalBesselJ (2 * n) (ρ * x)

/-- Definitional equation for `nsbfPhiPartial`. -/
theorem nsbfPhiPartial_def (q : ℝ → ℝ) (N : ℕ) (ρ : ℂ) (x : ℝ) :
    nsbfPhiPartial q N ρ x = cos (ρ * x) + ∑ n ∈ Finset.range (N + 1),
      (-1 : ℂ) ^ n * (nsbfPhiCoeff q n x : ℂ) * sphericalBesselJ (2 * n) (ρ * x) := by rfl

@[simp] theorem nsbfPhiPartial_zero_right (q : ℝ → ℝ) (N : ℕ) (ρ : ℂ) :
    nsbfPhiPartial q N ρ 0 = 1 := by simp [nsbfPhiPartial]

/-- Entire NSBF partial sum $S_N(\rho, x) = x\, j_0(\rho x) +
x \sum_{n=0}^N (-1)^n s_n(x)\, \widetilde{j}_{2n}(\rho x)$, globally analytic at $\rho = 0$. -/
def nsbfSinPartial (q : ℝ → ℝ) (N : ℕ) (ρ : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) * sphericalBesselJ 0 (ρ * x) +
    (x : ℂ) * ∑ n ∈ Finset.range (N + 1),
      (-1 : ℂ) ^ n * (nsbfSinCoeff q n x : ℂ) * dividedSphericalBesselJ (2 * n) (ρ * x)

/-- Definitional equation for `nsbfSinPartial`. -/
theorem nsbfSinPartial_def (q : ℝ → ℝ) (N : ℕ) (ρ : ℂ) (x : ℝ) :
    nsbfSinPartial q N ρ x = (x : ℂ) * sphericalBesselJ 0 (ρ * x) +
      (x : ℂ) * ∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * (nsbfSinCoeff q n x : ℂ) * dividedSphericalBesselJ (2 * n) (ρ * x) := by
  rfl

@[simp] theorem nsbfSinPartial_zero_right (q : ℝ → ℝ) (N : ℕ) (ρ : ℂ) :
    nsbfSinPartial q N ρ 0 = 0 := by simp [nsbfSinPartial]

/-- Entire NSBF derivative partial sum
$\varphi'_N(\rho, x) = -\rho\sin(\rho x) + \bigl(\frac{1}{2}\int_0^x q(t)\,dt\bigr)\cos(\rho x) +
\sum_{n=0}^N (-1)^n \gamma_n(x)\, j_{2n}(\rho x)$. -/
def nsbfPhiDerivPartial (q : ℝ → ℝ) (N : ℕ) (ρ : ℂ) (x : ℝ) : ℂ :=
  -ρ * sin (ρ * x) +
    (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, q u : ℝ) : ℂ) * cos (ρ * x) +
    ∑ n ∈ Finset.range (N + 1),
      (-1 : ℂ) ^ n * (nsbfPhiDerivCoeff q n x : ℂ) * sphericalBesselJ (2 * n) (ρ * x)

/-- Definitional equation for `nsbfPhiDerivPartial`. -/
theorem nsbfPhiDerivPartial_def (q : ℝ → ℝ) (N : ℕ) (ρ : ℂ) (x : ℝ) :
    nsbfPhiDerivPartial q N ρ x = -ρ * sin (ρ * x) +
      (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, q u : ℝ) : ℂ) * cos (ρ * x) +
      ∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * (nsbfPhiDerivCoeff q n x : ℂ) *
          sphericalBesselJ (2 * n) (ρ * x) := by rfl

@[simp] theorem nsbfPhiDerivPartial_zero_right (q : ℝ → ℝ) (N : ℕ) (ρ : ℂ) :
    nsbfPhiDerivPartial q N ρ 0 = 0 := by simp [nsbfPhiDerivPartial]

/-- Entire NSBF derivative partial sum
$S'_N(\rho, x) = \cos(\rho x) + \bigl(\frac{1}{2}\int_0^x q(t)\,dt\bigr) x\, j_0(\rho x) +
x \sum_{n=0}^N (-1)^n \sigma_n(x)\, \widetilde{j}_{2n}(\rho x)$, globally analytic at $\rho = 0$. -/
def nsbfSinDerivPartial (q : ℝ → ℝ) (N : ℕ) (ρ : ℂ) (x : ℝ) : ℂ :=
  cos (ρ * x) +
    (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, q u : ℝ) : ℂ) * ((x : ℂ) * sphericalBesselJ 0 (ρ * x)) +
    (x : ℂ) * ∑ n ∈ Finset.range (N + 1),
      (-1 : ℂ) ^ n * (nsbfSinDerivCoeff q n x : ℂ) * dividedSphericalBesselJ (2 * n) (ρ * x)

/-- Definitional equation for `nsbfSinDerivPartial`. -/
theorem nsbfSinDerivPartial_def (q : ℝ → ℝ) (N : ℕ) (ρ : ℂ) (x : ℝ) :
    nsbfSinDerivPartial q N ρ x = cos (ρ * x) +
      (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, q u : ℝ) : ℂ) *
        ((x : ℂ) * sphericalBesselJ 0 (ρ * x)) +
      (x : ℂ) * ∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * (nsbfSinDerivCoeff q n x : ℂ) *
          dividedSphericalBesselJ (2 * n) (ρ * x) := by rfl

@[simp] theorem nsbfSinDerivPartial_zero_right (q : ℝ → ℝ) (N : ℕ) (ρ : ℂ) :
    nsbfSinDerivPartial q N ρ 0 = 1 := by simp [nsbfSinDerivPartial]

/-- Entire NSBF partial sum
$T_N(\rho, x) = (x - L)\, j_0(\rho(x - L)) +
(x - L) \sum_{n=0}^N (-1)^n t_n(x)\, \widetilde{j}_{2n}(\rho(x - L))$, globally analytic at
$\rho = 0$. -/
def nsbfTermPartial (q : ℝ → ℝ) (L : ℝ) (N : ℕ) (ρ : ℂ) (x : ℝ) : ℂ :=
  ((x - L : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * ((x - L : ℝ) : ℂ)) +
    ((x - L : ℝ) : ℂ) * ∑ n ∈ Finset.range (N + 1),
      (-1 : ℂ) ^ n * (nsbfTermCoeff q L n x : ℂ) *
        dividedSphericalBesselJ (2 * n) (ρ * ((x - L : ℝ) : ℂ))

/-- Definitional equation for `nsbfTermPartial`. -/
theorem nsbfTermPartial_def (q : ℝ → ℝ) (L : ℝ) (N : ℕ) (ρ : ℂ) (x : ℝ) :
    nsbfTermPartial q L N ρ x =
      ((x - L : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * ((x - L : ℝ) : ℂ)) +
        ((x - L : ℝ) : ℂ) * ∑ n ∈ Finset.range (N + 1),
          (-1 : ℂ) ^ n * (nsbfTermCoeff q L n x : ℂ) *
            dividedSphericalBesselJ (2 * n) (ρ * ((x - L : ℝ) : ℂ)) := by rfl

@[simp] theorem nsbfTermPartial_right (q : ℝ → ℝ) (L : ℝ) (N : ℕ) (ρ : ℂ) :
    nsbfTermPartial q L N ρ L = 0 := by simp [nsbfTermPartial]

private lemma ofReal_mul_sphericalBesselJ_zero (ρ : ℂ) (x : ℝ) {hρ : ρ ≠ 0} :
    (x : ℂ) * sphericalBesselJ 0 (ρ * x) = sin (ρ * x) / ρ := by
  rw [eq_div_iff hρ]
  calc (x : ℂ) * sphericalBesselJ 0 (ρ * x) * ρ
      = (ρ * (x : ℂ)) * sphericalBesselJ 0 (ρ * x) := by ring
    _ = sin (ρ * x) := mul_sphericalBesselJ_zero_eq_sin (ρ * x)

private lemma ofReal_mul_dividedSphericalBesselJ (n : ℕ) (ρ : ℂ) (x : ℝ) {hρ : ρ ≠ 0} :
    (x : ℂ) * dividedSphericalBesselJ (2 * n) (ρ * x) =
      sphericalBesselJ (2 * n + 1) (ρ * x) / ρ := by
  rw [eq_div_iff hρ]
  calc (x : ℂ) * dividedSphericalBesselJ (2 * n) (ρ * x) * ρ
      = (ρ * (x : ℂ)) * dividedSphericalBesselJ (2 * n) (ρ * x) := by ring
    _ = sphericalBesselJ (2 * n + 1) (ρ * x) := mul_dividedSphericalBesselJ (2 * n) (ρ * x)

/-- Away from $\rho = 0$, the entire partial sum $S_N(\rho, x)$ equals
$\frac{\sin(\rho x)}{\rho} + \frac{1}{\rho}\sum_{n=0}^N (-1)^n s_n(x)\, j_{2n+1}(\rho x)$. -/
theorem nsbfSinPartial_eq_of_ne_zero (q : ℝ → ℝ) (N : ℕ) {ρ : ℂ} (hρ : ρ ≠ 0) (x : ℝ) :
    nsbfSinPartial q N ρ x = sin (ρ * x) / ρ +
      (1 / ρ) * ∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * (nsbfSinCoeff q n x : ℂ) * sphericalBesselJ (2 * n + 1) (ρ * x) := by
  rw [nsbfSinPartial_def, ofReal_mul_sphericalBesselJ_zero ρ x (hρ := hρ), Finset.mul_sum,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  calc (x : ℂ) * ((-1 : ℂ) ^ n * (nsbfSinCoeff q n x : ℂ) *
          dividedSphericalBesselJ (2 * n) (ρ * x))
      = (-1 : ℂ) ^ n * (nsbfSinCoeff q n x : ℂ) *
          ((x : ℂ) * dividedSphericalBesselJ (2 * n) (ρ * x)) := by ring
    _ = (-1 : ℂ) ^ n * (nsbfSinCoeff q n x : ℂ) *
          (sphericalBesselJ (2 * n + 1) (ρ * x) / ρ) := by
        rw [ofReal_mul_dividedSphericalBesselJ n ρ x (hρ := hρ)]
    _ = (1 / ρ) * ((-1 : ℂ) ^ n * (nsbfSinCoeff q n x : ℂ) *
          sphericalBesselJ (2 * n + 1) (ρ * x)) := by ring

/-- Away from $\rho = 0$, the entire derivative partial sum $S'_N(\rho, x)$ equals
$\cos(\rho x) + \bigl(\frac{1}{2}\int_0^x q(t)\,dt\bigr)\frac{\sin(\rho x)}{\rho} +
\frac{1}{\rho}\sum_{n=0}^N (-1)^n \sigma_n(x)\, j_{2n+1}(\rho x)$. -/
theorem nsbfSinDerivPartial_eq_of_ne_zero (q : ℝ → ℝ) (N : ℕ) {ρ : ℂ} (hρ : ρ ≠ 0) (x : ℝ) :
    nsbfSinDerivPartial q N ρ x = cos (ρ * x) +
      (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, q u : ℝ) : ℂ) * (sin (ρ * x) / ρ) +
      (1 / ρ) * ∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * (nsbfSinDerivCoeff q n x : ℂ) *
          sphericalBesselJ (2 * n + 1) (ρ * x) := by
  rw [nsbfSinDerivPartial_def, ofReal_mul_sphericalBesselJ_zero ρ x (hρ := hρ),
    Finset.mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  calc (x : ℂ) * ((-1 : ℂ) ^ n * (nsbfSinDerivCoeff q n x : ℂ) *
          dividedSphericalBesselJ (2 * n) (ρ * x))
      = (-1 : ℂ) ^ n * (nsbfSinDerivCoeff q n x : ℂ) *
          ((x : ℂ) * dividedSphericalBesselJ (2 * n) (ρ * x)) := by ring
    _ = (-1 : ℂ) ^ n * (nsbfSinDerivCoeff q n x : ℂ) *
          (sphericalBesselJ (2 * n + 1) (ρ * x) / ρ) := by
        rw [ofReal_mul_dividedSphericalBesselJ n ρ x (hρ := hρ)]
    _ = (1 / ρ) * ((-1 : ℂ) ^ n * (nsbfSinDerivCoeff q n x : ℂ) *
          sphericalBesselJ (2 * n + 1) (ρ * x)) := by ring

/-- Symmetry relation $T_N(\rho, x) = -\widetilde{S}_N(\rho, L - x)$ with the reflected
potential $\widetilde{q}(u) = q(L - u)$. -/
theorem nsbfTermPartial_eq_neg_nsbfSinPartial (q : ℝ → ℝ) (L : ℝ) (N : ℕ) (ρ : ℂ) (x : ℝ) :
    nsbfTermPartial q L N ρ x = -nsbfSinPartial (fun u ↦ q (L - u)) N ρ (L - x) := by
  rw [nsbfTermPartial_def, nsbfSinPartial_def]
  have hsub : ((x - L : ℝ) : ℂ) = -((L - x : ℝ) : ℂ) := by push_cast; ring
  have harg : ρ * (-((L - x : ℝ) : ℂ)) = -(ρ * ((L - x : ℝ) : ℂ)) := by ring
  rw [hsub, harg, sphericalBesselJ_two_mul_neg 0]
  simp_rw [dividedSphericalBesselJ_two_mul_neg, nsbfTermCoeff_def]
  ring

/-- Away from $\rho = 0$, the entire right-endpoint partial sum $T_N(\rho, x)$ equals
$\frac{\sin(\rho(x - L))}{\rho} +
\frac{1}{\rho}\sum_{n=0}^N (-1)^n t_n(x)\, j_{2n+1}(\rho(x - L))$. -/
theorem nsbfTermPartial_eq_of_ne_zero (q : ℝ → ℝ) (L : ℝ) (N : ℕ) {ρ : ℂ} (hρ : ρ ≠ 0)
    (x : ℝ) :
    nsbfTermPartial q L N ρ x = sin (ρ * ((x - L : ℝ) : ℂ)) / ρ +
      (1 / ρ) * ∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * (nsbfTermCoeff q L n x : ℂ) *
          sphericalBesselJ (2 * n + 1) (ρ * ((x - L : ℝ) : ℂ)) := by
  rw [nsbfTermPartial_eq_neg_nsbfSinPartial, nsbfSinPartial_eq_of_ne_zero _ N hρ (L - x)]
  have harg : ρ * ((x - L : ℝ) : ℂ) = -(ρ * ((L - x : ℝ) : ℂ)) := by push_cast; ring
  rw [harg, Complex.sin_neg]
  simp_rw [sphericalBesselJ_two_mul_add_one_neg, nsbfTermCoeff_def]
  simp [Finset.mul_sum]
  ring

/-- Endpoint partial-sum formula at $x = 0$ away from $\rho = 0$:
$T_N(\rho, 0) = -\frac{\sin(\rho L)}{\rho} -
\frac{1}{\rho}\sum_{n=0}^N (-1)^n t_n(0)\, j_{2n+1}(\rho L)$. -/
theorem nsbfTermPartial_zero_of_ne_zero (q : ℝ → ℝ) (L : ℝ) (N : ℕ) {ρ : ℂ} (hρ : ρ ≠ 0) :
    nsbfTermPartial q L N ρ 0 = -sin (ρ * L) / ρ -
      (1 / ρ) * ∑ n ∈ Finset.range (N + 1),
        (-1 : ℂ) ^ n * (nsbfTermCoeff q L n 0 : ℂ) * sphericalBesselJ (2 * n + 1) (ρ * L) := by
  rw [nsbfTermPartial_eq_of_ne_zero q L N hρ 0]
  have harg : ρ * ((0 - L : ℝ) : ℂ) = -(ρ * (L : ℂ)) := by push_cast; ring
  rw [harg, Complex.sin_neg]
  simp_rw [sphericalBesselJ_two_mul_add_one_neg]
  simp [Finset.mul_sum]
  ring

/-- Entirety of $\rho \mapsto \varphi_N(\rho, x)$ on $\mathbb{C}$. -/
theorem differentiable_nsbfPhiPartial (q : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    Differentiable ℂ (fun ρ : ℂ ↦ nsbfPhiPartial q N ρ x) := by
  unfold nsbfPhiPartial
  refine (Complex.differentiable_cos.comp (differentiable_id.mul_const _)).add ?_
  refine Differentiable.fun_sum fun n _ ↦ ?_
  exact ((Complex.differentiable_sphericalBesselJ (2 * n)).comp
    (differentiable_id.mul_const _)).const_mul _

/-- Entirety of $\rho \mapsto S_N(\rho, x)$ on $\mathbb{C}$. -/
theorem differentiable_nsbfSinPartial (q : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    Differentiable ℂ (fun ρ : ℂ ↦ nsbfSinPartial q N ρ x) := by
  unfold nsbfSinPartial
  refine (((Complex.differentiable_sphericalBesselJ 0).comp
    (differentiable_id.mul_const _)).const_mul _).add ?_
  refine (Differentiable.fun_sum fun n _ ↦ ?_).const_mul _
  exact ((Complex.differentiable_dividedSphericalBesselJ (2 * n)).comp
    (differentiable_id.mul_const _)).const_mul _

/-- Entirety of $\rho \mapsto \varphi'_N(\rho, x)$ on $\mathbb{C}$. -/
theorem differentiable_nsbfPhiDerivPartial (q : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    Differentiable ℂ (fun ρ : ℂ ↦ nsbfPhiDerivPartial q N ρ x) := by
  unfold nsbfPhiDerivPartial
  refine ((differentiable_id.neg.mul
    (Complex.differentiable_sin.comp (differentiable_id.mul_const _))).add
    ((Complex.differentiable_cos.comp (differentiable_id.mul_const _)).const_mul _)).add ?_
  refine Differentiable.fun_sum fun n _ ↦ ?_
  exact ((Complex.differentiable_sphericalBesselJ (2 * n)).comp
    (differentiable_id.mul_const _)).const_mul _

/-- Entirety of $\rho \mapsto S'_N(\rho, x)$ on $\mathbb{C}$. -/
theorem differentiable_nsbfSinDerivPartial (q : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    Differentiable ℂ (fun ρ : ℂ ↦ nsbfSinDerivPartial q N ρ x) := by
  unfold nsbfSinDerivPartial
  refine ((Complex.differentiable_cos.comp (differentiable_id.mul_const _)).add
    (((Complex.differentiable_sphericalBesselJ 0).comp
      (differentiable_id.mul_const _)).const_mul _ |>.const_mul _)).add ?_
  refine (Differentiable.fun_sum fun n _ ↦ ?_).const_mul _
  exact ((Complex.differentiable_dividedSphericalBesselJ (2 * n)).comp
    (differentiable_id.mul_const _)).const_mul _

/-- Entirety of $\rho \mapsto T_N(\rho, x)$ on $\mathbb{C}$. -/
theorem differentiable_nsbfTermPartial (q : ℝ → ℝ) (L : ℝ) (N : ℕ) (x : ℝ) :
    Differentiable ℂ (fun ρ : ℂ ↦ nsbfTermPartial q L N ρ x) := by
  have h : (fun ρ : ℂ ↦ nsbfTermPartial q L N ρ x) =
      fun ρ ↦ -nsbfSinPartial (fun u ↦ q (L - u)) N ρ (L - x) := by
    ext ρ; exact nsbfTermPartial_eq_neg_nsbfSinPartial q L N ρ x
  rw [h]
  exact (differentiable_nsbfSinPartial (fun u ↦ q (L - u)) N (L - x)).neg

/-! ### Private change-of-variables and reflection helpers -/

private lemma memLp_comp_mul_Ioo {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf : MemLp f 2 (volume.restrict (Ioo (-x) x))) :
    MemLp (fun u ↦ f (x * u)) 2 (volume.restrict (Ioo (-1) 1)) := by
  have hpre : (fun u : ℝ ↦ x * u) ⁻¹' Ioo (-x) x = Ioo (-1) 1 := by
    ext u
    simp only [mem_preimage, mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by nlinarith, by nlinarith⟩
  have hmap : Measure.map (fun u : ℝ ↦ x * u) volume = ENNReal.ofReal |x|⁻¹ • volume := by
    rw [Real.map_volume_mul_left hx.ne', abs_inv]
  have hmp : MeasurePreserving (fun u : ℝ ↦ x * u) (volume.restrict (Ioo (-1) 1))
      (ENNReal.ofReal |x|⁻¹ • volume.restrict (Ioo (-x) x)) := by
    refine ⟨measurable_const.mul measurable_id, ?_⟩
    nth_rw 1 [← hpre]
    rw [← Measure.restrict_map (by fun_prop : Measurable fun u ↦ x * u)
      measurableSet_Ioo, hmap, Measure.restrict_smul]
  exact (hf.smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving hmp

private lemma integral_cos_transmutation_eq {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (ρ : ℂ) :
    (∫ t in (-x)..x, (f t : ℂ) * cos (ρ * t)) =
      (x : ℂ) * ∫ u in (-1 : ℝ)..1, (f (x * u) : ℂ) * cos ((ρ * x) * u) := by
  have h := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ ↦ (f t : ℂ) * cos (ρ * t)) hx.ne' (a := (-1 : ℝ)) (b := 1)
  have hx1 : x * (-1 : ℝ) = -x := by ring
  have hx2 : x * (1 : ℝ) = x := mul_one x
  rw [hx1, hx2, Complex.real_smul] at h
  have hcongr : (∫ u in (-1 : ℝ)..1, (f (x * u) : ℂ) * cos (ρ * ((x * u : ℝ) : ℂ))) =
      ∫ u in (-1 : ℝ)..1, (f (x * u) : ℂ) * cos ((ρ * x) * u) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    push_cast; ring_nf
  rw [hcongr] at h
  rw [h, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hx.ne', Complex.ofReal_one, one_mul]

private lemma integral_sphericalBesselJ_zero_transmutation_eq {f : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (ρ : ℂ) :
    (∫ t in (-x)..x, (f t : ℂ) * ((t : ℂ) * sphericalBesselJ 0 (ρ * t))) =
      (x : ℂ) * ((x : ℂ) * ∫ u in (-1 : ℝ)..1,
        (f (x * u) : ℂ) * ((u : ℂ) * sphericalBesselJ 0 ((ρ * x) * u))) := by
  have h := intervalIntegral.integral_comp_mul_left
    (fun t : ℝ ↦ (f t : ℂ) * ((t : ℂ) * sphericalBesselJ 0 (ρ * t)))
    hx.ne' (a := (-1 : ℝ)) (b := 1)
  have hx1 : x * (-1 : ℝ) = -x := by ring
  have hx2 : x * (1 : ℝ) = x := mul_one x
  rw [hx1, hx2, Complex.real_smul] at h
  have hcongr : (∫ u in (-1 : ℝ)..1,
        (f (x * u) : ℂ) * (((x * u : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * ((x * u : ℝ) : ℂ)))) =
      (x : ℂ) * ∫ u in (-1 : ℝ)..1,
        (f (x * u) : ℂ) * ((u : ℂ) * sphericalBesselJ 0 ((ρ * x) * u)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    push_cast; ring_nf
  rw [hcongr] at h
  rw [h, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hx.ne', Complex.ofReal_one, one_mul]

private lemma memLp_reflect_potential {q : ℝ → ℝ} {L : ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) :
    MemLp (fun u : ℝ ↦ q (L - u)) 2 (volume.restrict (Ioo 0 L)) := by
  have hpre : (fun u : ℝ ↦ L - u) ⁻¹' Ioo 0 L = Ioo 0 L := by
    ext u; simp [mem_Ioo]
  have hmp : MeasurePreserving (fun u : ℝ ↦ L - u) (volume.restrict (Ioo 0 L))
      (volume.restrict (Ioo 0 L)) := by
    refine ⟨measurable_const.sub measurable_id, ?_⟩
    nth_rw 1 [← hpre]
    rw [← Measure.restrict_map (by fun_prop : Measurable fun u ↦ L - u)
      measurableSet_Ioo, (Measure.measurePreserving_sub_left volume L).map_eq]
  exact hq.comp_measurePreserving hmp

/-! ### Exact NSBF series expansions for $\varphi, S, \varphi', S', T$ -/

/-- Exact NSBF expansion $\varphi(\rho, x) = \cos(\rho x) +
\sum_{n=0}^\infty (-1)^n g_n(x)\, j_{2n}(\rho x)$ for $x \in (0, L]$ and $\rho \in \mathbb{C}$. -/
theorem hasSum_phiSol_nsbf {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (nsbfPhiCoeff q n x : ℂ) *
        sphericalBesselJ (2 * n) (ρ * x))
      (phiSol q ρ x - cos (ρ * x)) := by
  have hg : MemLp (fun u ↦ povznerLevitanKernel q x (x * u)) 2 (volume.restrict (Ioo (-1) 1)) :=
    memLp_comp_mul_Ioo hx.1 (memLp_povznerLevitanKernel_slice hL hq hx)
  have hseries := (hasSum_legendre_sphericalBesselJ_even hg (ρ * x)).mul_left (x : ℂ)
  rw [← integral_cos_transmutation_eq hx.1 ρ,
    ← sub_eq_iff_eq_add'.mpr (phiSol_eq_transmutation hL hq ρ ⟨hx.1.le, hx.2⟩)] at hseries
  refine hseries.congr_fun fun n ↦ ?_
  rw [nsbfPhiCoeff_def]; push_cast; ring

/-- `tsum` form of the NSBF expansion for $\varphi(\rho, x)$. -/
theorem tsum_phiSol_nsbf {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    phiSol q ρ x = cos (ρ * x) + ∑' n : ℕ,
      (-1 : ℂ) ^ n * (nsbfPhiCoeff q n x : ℂ) * sphericalBesselJ (2 * n) (ρ * x) := by
  rw [(hasSum_phiSol_nsbf hL hq ρ hx).tsum_eq]; ring

/-- Entire NSBF expansion $S(\rho, x) = x\, j_0(\rho x) +
x \sum_{n=0}^\infty (-1)^n s_n(x)\, \widetilde{j}_{2n}(\rho x)$ for all $\rho \in \mathbb{C}$
and $x \in (0, L]$. -/
theorem hasSum_sinSol_nsbf {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    HasSum (fun n : ℕ ↦ (x : ℂ) * ((-1 : ℂ) ^ n * (nsbfSinCoeff q n x : ℂ) *
        dividedSphericalBesselJ (2 * n) (ρ * x)))
      (sinSol q ρ x - (x : ℂ) * sphericalBesselJ 0 (ρ * x)) := by
  have hg : MemLp (fun u ↦ povznerLevitanKernel q x (x * u)) 2 (volume.restrict (Ioo (-1) 1)) :=
    memLp_comp_mul_Ioo hx.1 (memLp_povznerLevitanKernel_slice hL hq hx)
  have hseries :=
    ((hasSum_legendre_dividedSphericalBesselJ hg (ρ * x)).mul_left (x : ℂ)).mul_left (x : ℂ)
  rw [← integral_sphericalBesselJ_zero_transmutation_eq hx.1 ρ,
    ← sub_eq_iff_eq_add'.mpr (sinSol_eq_transmutation hL hq ρ ⟨hx.1.le, hx.2⟩)] at hseries
  refine hseries.congr_fun fun n ↦ ?_
  rw [nsbfSinCoeff_def]; push_cast; ring

/-- `tsum` form of the NSBF expansion for $S(\rho, x)$. -/
theorem tsum_sinSol_nsbf {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    sinSol q ρ x = (x : ℂ) * sphericalBesselJ 0 (ρ * x) +
      (x : ℂ) * ∑' n : ℕ, (-1 : ℂ) ^ n * (nsbfSinCoeff q n x : ℂ) *
        dividedSphericalBesselJ (2 * n) (ρ * x) := by
  rw [← tsum_mul_left, (hasSum_sinSol_nsbf hL hq ρ hx).tsum_eq]; ring

/-- Divided NSBF expansion $S(\rho, x) = \frac{\sin(\rho x)}{\rho} +
\frac{1}{\rho}\sum_{n=0}^\infty (-1)^n s_n(x)\, j_{2n+1}(\rho x)$ for $\rho \neq 0$. -/
theorem hasSum_sinSol_nsbf_of_ne_zero {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ρ : ℂ} (hρ : ρ ≠ 0) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (nsbfSinCoeff q n x : ℂ) *
        sphericalBesselJ (2 * n + 1) (ρ * x) / ρ)
      (sinSol q ρ x - sin (ρ * x) / ρ) := by
  have hs := hasSum_sinSol_nsbf hL hq ρ hx
  rw [ofReal_mul_sphericalBesselJ_zero ρ x (hρ := hρ)] at hs
  refine hs.congr_fun fun n ↦ ?_
  calc (-1 : ℂ) ^ n * (nsbfSinCoeff q n x : ℂ) * sphericalBesselJ (2 * n + 1) (ρ * x) / ρ
      = (-1 : ℂ) ^ n * (nsbfSinCoeff q n x : ℂ) *
          (sphericalBesselJ (2 * n + 1) (ρ * x) / ρ) := by ring
    _ = (-1 : ℂ) ^ n * (nsbfSinCoeff q n x : ℂ) *
          ((x : ℂ) * dividedSphericalBesselJ (2 * n) (ρ * x)) := by
        rw [ofReal_mul_dividedSphericalBesselJ n ρ x (hρ := hρ)]
    _ = (x : ℂ) * ((-1 : ℂ) ^ n * (nsbfSinCoeff q n x : ℂ) *
          dividedSphericalBesselJ (2 * n) (ρ * x)) := by ring

/-- Exact NSBF expansion for $\varphi'(\rho, x)$ on $x \in (0, L]$ and $\rho \in \mathbb{C}$. -/
theorem hasSum_phiDeriv_nsbf {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (nsbfPhiDerivCoeff q n x : ℂ) *
        sphericalBesselJ (2 * n) (ρ * x))
      (phiDeriv q ρ x - (-ρ * sin (ρ * x) +
        (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, q u : ℝ) : ℂ) * cos (ρ * x))) := by
  have hg : MemLp (fun u ↦ povznerLevitanDerivKernel q x (x * u)) 2
      (volume.restrict (Ioo (-1) 1)) :=
    memLp_comp_mul_Ioo hx.1 (memLp_povznerLevitanDerivKernel_slice hL hq hx)
  have hseries := (hasSum_legendre_sphericalBesselJ_even hg (ρ * x)).mul_left (x : ℂ)
  rw [← integral_cos_transmutation_eq hx.1 ρ,
    ← sub_eq_iff_eq_add'.mpr (phiDeriv_eq_transmutation hL hq ρ ⟨hx.1.le, hx.2⟩)] at hseries
  refine hseries.congr_fun fun n ↦ ?_
  rw [nsbfPhiDerivCoeff_def]; push_cast; ring

/-- `tsum` form of the NSBF expansion for $\varphi'(\rho, x)$. -/
theorem tsum_phiDeriv_nsbf {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    phiDeriv q ρ x = -ρ * sin (ρ * x) +
      (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, q u : ℝ) : ℂ) * cos (ρ * x) +
      ∑' n : ℕ, (-1 : ℂ) ^ n * (nsbfPhiDerivCoeff q n x : ℂ) *
        sphericalBesselJ (2 * n) (ρ * x) := by
  rw [(hasSum_phiDeriv_nsbf hL hq ρ hx).tsum_eq]; ring

/-- Entire NSBF expansion for $S'(\rho, x)$ on $x \in (0, L]$ and $\rho \in \mathbb{C}$. -/
theorem hasSum_sinDeriv_nsbf {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    HasSum (fun n : ℕ ↦ (x : ℂ) * ((-1 : ℂ) ^ n * (nsbfSinDerivCoeff q n x : ℂ) *
        dividedSphericalBesselJ (2 * n) (ρ * x)))
      (sinDeriv q ρ x - (cos (ρ * x) +
        (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, q u : ℝ) : ℂ) *
          ((x : ℂ) * sphericalBesselJ 0 (ρ * x)))) := by
  have hg : MemLp (fun u ↦ povznerLevitanDerivKernel q x (x * u)) 2
      (volume.restrict (Ioo (-1) 1)) :=
    memLp_comp_mul_Ioo hx.1 (memLp_povznerLevitanDerivKernel_slice hL hq hx)
  have hseries :=
    ((hasSum_legendre_dividedSphericalBesselJ hg (ρ * x)).mul_left (x : ℂ)).mul_left (x : ℂ)
  rw [← integral_sphericalBesselJ_zero_transmutation_eq hx.1 ρ,
    ← sub_eq_iff_eq_add'.mpr (sinDeriv_eq_transmutation hL hq ρ ⟨hx.1.le, hx.2⟩)] at hseries
  refine hseries.congr_fun fun n ↦ ?_
  rw [nsbfSinDerivCoeff_def]; push_cast; ring

/-- `tsum` form of the NSBF expansion for $S'(\rho, x)$. -/
theorem tsum_sinDeriv_nsbf {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    sinDeriv q ρ x = cos (ρ * x) +
      (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, q u : ℝ) : ℂ) * ((x : ℂ) * sphericalBesselJ 0 (ρ * x)) +
      (x : ℂ) * ∑' n : ℕ, (-1 : ℂ) ^ n * (nsbfSinDerivCoeff q n x : ℂ) *
        dividedSphericalBesselJ (2 * n) (ρ * x) := by
  rw [← tsum_mul_left, (hasSum_sinDeriv_nsbf hL hq ρ hx).tsum_eq]; ring

/-- Divided NSBF expansion for $S'(\rho, x)$ away from $\rho = 0$. -/
theorem hasSum_sinDeriv_nsbf_of_ne_zero {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ρ : ℂ} (hρ : ρ ≠ 0) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (nsbfSinDerivCoeff q n x : ℂ) *
        sphericalBesselJ (2 * n + 1) (ρ * x) / ρ)
      (sinDeriv q ρ x - (cos (ρ * x) +
        (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, q u : ℝ) : ℂ) * (sin (ρ * x) / ρ))) := by
  have hs := hasSum_sinDeriv_nsbf hL hq ρ hx
  rw [ofReal_mul_sphericalBesselJ_zero ρ x (hρ := hρ)] at hs
  refine hs.congr_fun fun n ↦ ?_
  calc (-1 : ℂ) ^ n * (nsbfSinDerivCoeff q n x : ℂ) * sphericalBesselJ (2 * n + 1) (ρ * x) / ρ
      = (-1 : ℂ) ^ n * (nsbfSinDerivCoeff q n x : ℂ) *
          (sphericalBesselJ (2 * n + 1) (ρ * x) / ρ) := by ring
    _ = (-1 : ℂ) ^ n * (nsbfSinDerivCoeff q n x : ℂ) *
          ((x : ℂ) * dividedSphericalBesselJ (2 * n) (ρ * x)) := by
        rw [ofReal_mul_dividedSphericalBesselJ n ρ x (hρ := hρ)]
    _ = (x : ℂ) * ((-1 : ℂ) ^ n * (nsbfSinDerivCoeff q n x : ℂ) *
          dividedSphericalBesselJ (2 * n) (ρ * x)) := by ring

/-- Entire NSBF expansion for the right-endpoint fundamental solution $T(\rho, x)$ on
$x \in [0, L)$ and $\rho \in \mathbb{C}$. -/
theorem hasSum_termSol_nsbf {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Ico 0 L) :
    HasSum (fun n : ℕ ↦ -(((L - x : ℝ) : ℂ) * ((-1 : ℂ) ^ n * (nsbfTermCoeff q L n x : ℂ) *
        dividedSphericalBesselJ (2 * n) (ρ * ((L - x : ℝ) : ℂ)))))
      (termSol q L ρ x - (-(((L - x : ℝ) : ℂ) *
        sphericalBesselJ 0 (ρ * ((L - x : ℝ) : ℂ))))) := by
  have hx' : L - x ∈ Ioc 0 L := ⟨sub_pos.mpr hx.2, sub_le_self L hx.1⟩
  have hs := (hasSum_sinSol_nsbf hL (memLp_reflect_potential hq) ρ hx').neg
  rw [neg_sub', ← termSol_def] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [nsbfTermCoeff_def]

/-- `tsum` form of the NSBF expansion for $T(\rho, x)$. -/
theorem tsum_termSol_nsbf {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Ico 0 L) :
    termSol q L ρ x = -(((L - x : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * ((L - x : ℝ) : ℂ))) -
      ((L - x : ℝ) : ℂ) * ∑' n : ℕ, (-1 : ℂ) ^ n * (nsbfTermCoeff q L n x : ℂ) *
        dividedSphericalBesselJ (2 * n) (ρ * ((L - x : ℝ) : ℂ)) := by
  have hx' : L - x ∈ Ioc 0 L := ⟨sub_pos.mpr hx.2, sub_le_self L hx.1⟩
  rw [termSol_def, tsum_sinSol_nsbf hL (memLp_reflect_potential hq) ρ hx']
  simp_rw [nsbfTermCoeff_def]
  ring

/-- Divided NSBF expansion for $T(\rho, x)$ away from $\rho = 0$. -/
theorem hasSum_termSol_nsbf_of_ne_zero {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ρ : ℂ} (hρ : ρ ≠ 0) {x : ℝ} (hx : x ∈ Ico 0 L) :
    HasSum (fun n : ℕ ↦ -((-1 : ℂ) ^ n * (nsbfTermCoeff q L n x : ℂ) *
        sphericalBesselJ (2 * n + 1) (ρ * ((L - x : ℝ) : ℂ)) / ρ))
      (termSol q L ρ x - (-sin (ρ * ((L - x : ℝ) : ℂ)) / ρ)) := by
  have hx' : L - x ∈ Ioc 0 L := ⟨sub_pos.mpr hx.2, sub_le_self L hx.1⟩
  have hs := (hasSum_sinSol_nsbf_of_ne_zero hL (memLp_reflect_potential hq) hρ hx').neg
  have hrew : -(sinSol (fun u ↦ q (L - u)) ρ (L - x) - sin (ρ * ((L - x : ℝ) : ℂ)) / ρ) =
      termSol q L ρ x - (-sin (ρ * ((L - x : ℝ) : ℂ)) / ρ) := by
    rw [termSol_def]; ring
  rw [hrew] at hs
  refine hs.congr_fun fun n ↦ ?_
  rw [nsbfTermCoeff_def]

/-- Centered entire NSBF expansion
$T(\rho, x) = (x - L)\, j_0(\rho(x - L)) +
(x - L) \sum_{n=0}^\infty (-1)^n t_n(x)\, \widetilde{j}_{2n}(\rho(x - L))$
for $x \in [0, L)$ and $\rho \in \mathbb{C}$. -/
theorem hasSum_termSol_nsbf_centered {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Ico 0 L) :
    HasSum (fun n : ℕ ↦ ((x - L : ℝ) : ℂ) * ((-1 : ℂ) ^ n * (nsbfTermCoeff q L n x : ℂ) *
        dividedSphericalBesselJ (2 * n) (ρ * ((x - L : ℝ) : ℂ))))
      (termSol q L ρ x - ((x - L : ℝ) : ℂ) *
        sphericalBesselJ 0 (ρ * ((x - L : ℝ) : ℂ))) := by
  have hs := hasSum_termSol_nsbf hL hq ρ hx
  have hsub : ((x - L : ℝ) : ℂ) = -((L - x : ℝ) : ℂ) := by push_cast; ring
  have harg : ρ * (-((L - x : ℝ) : ℂ)) = -(ρ * ((L - x : ℝ) : ℂ)) := by ring
  have hzero : sphericalBesselJ 0 (-(ρ * ((L - x : ℝ) : ℂ))) =
      sphericalBesselJ 0 (ρ * ((L - x : ℝ) : ℂ)) := by
    simpa using sphericalBesselJ_two_mul_neg 0 (ρ * ((L - x : ℝ) : ℂ))
  rw [hsub, harg, hzero]
  simp_rw [dividedSphericalBesselJ_two_mul_neg]
  rw [show termSol q L ρ x - (-((L - x : ℝ) : ℂ)) * sphericalBesselJ 0 (ρ * ((L - x : ℝ) : ℂ)) =
      termSol q L ρ x - -(((L - x : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * ((L - x : ℝ) : ℂ))) by ring]
  refine hs.congr_fun fun n ↦ ?_
  ring

/-- Centered `tsum` form of the NSBF expansion for $T(\rho, x)$ in $\rho(x - L)$. -/
theorem tsum_termSol_nsbf_centered {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) (ρ : ℂ) {x : ℝ} (hx : x ∈ Ico 0 L) :
    termSol q L ρ x = ((x - L : ℝ) : ℂ) * sphericalBesselJ 0 (ρ * ((x - L : ℝ) : ℂ)) +
      ((x - L : ℝ) : ℂ) * ∑' n : ℕ, (-1 : ℂ) ^ n * (nsbfTermCoeff q L n x : ℂ) *
        dividedSphericalBesselJ (2 * n) (ρ * ((x - L : ℝ) : ℂ)) := by
  rw [← tsum_mul_left, (hasSum_termSol_nsbf_centered hL hq ρ hx).tsum_eq]; ring

/-- Centered divided NSBF expansion
$T(\rho, x) = \frac{\sin(\rho(x - L))}{\rho} +
\frac{1}{\rho}\sum_{n=0}^\infty (-1)^n t_n(x)\, j_{2n+1}(\rho(x - L))$
for $\rho \ne 0$ and $x \in [0, L)$. -/
theorem hasSum_termSol_nsbf_centered_of_ne_zero {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ρ : ℂ} (hρ : ρ ≠ 0) {x : ℝ} (hx : x ∈ Ico 0 L) :
    HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (nsbfTermCoeff q L n x : ℂ) *
        sphericalBesselJ (2 * n + 1) (ρ * ((x - L : ℝ) : ℂ)) / ρ)
      (termSol q L ρ x - sin (ρ * ((x - L : ℝ) : ℂ)) / ρ) := by
  have hs := hasSum_termSol_nsbf_of_ne_zero hL hq hρ hx
  have harg : ρ * ((x - L : ℝ) : ℂ) = -(ρ * ((L - x : ℝ) : ℂ)) := by push_cast; ring
  rw [harg, Complex.sin_neg]
  simp_rw [sphericalBesselJ_two_mul_add_one_neg]
  refine hs.congr_fun fun n ↦ ?_
  ring

/-- Centered `tsum` form of the divided NSBF expansion for $T(\rho, x)$ away from $\rho = 0$. -/
theorem tsum_termSol_nsbf_centered_of_ne_zero {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {ρ : ℂ} (hρ : ρ ≠ 0) {x : ℝ} (hx : x ∈ Ico 0 L) :
    termSol q L ρ x = sin (ρ * ((x - L : ℝ) : ℂ)) / ρ +
      (1 / ρ) * ∑' n : ℕ, (-1 : ℂ) ^ n * (nsbfTermCoeff q L n x : ℂ) *
        sphericalBesselJ (2 * n + 1) (ρ * ((x - L : ℝ) : ℂ)) := by
  have htsum : (1 / ρ) * ∑' n : ℕ, (-1 : ℂ) ^ n * (nsbfTermCoeff q L n x : ℂ) *
      sphericalBesselJ (2 * n + 1) (ρ * ((x - L : ℝ) : ℂ)) =
      ∑' n : ℕ, (-1 : ℂ) ^ n * (nsbfTermCoeff q L n x : ℂ) *
        sphericalBesselJ (2 * n + 1) (ρ * ((x - L : ℝ) : ℂ)) / ρ := by
    rw [← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    ring
  rw [htsum, (hasSum_termSol_nsbf_centered_of_ne_zero hL hq hρ hx).tsum_eq]
  ring

/-! ### Starting coefficients and potential recovery -/

/-- Starting coefficient identity $g_0(x) = \varphi(0, x) - 1$ for $x \in (0, L]$. -/
theorem nsbfPhiCoeff_zero_eq {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    (nsbfPhiCoeff q 0 x : ℂ) = phiSol q 0 x - 1 := by
  have hs := hasSum_phiSol_nsbf hL hq 0 hx
  have hsingle : HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (nsbfPhiCoeff q n x : ℂ) *
      sphericalBesselJ (2 * n) ((0 : ℂ) * x)) (nsbfPhiCoeff q 0 x : ℂ) := by
    have hs0 := hasSum_single (f := fun n : ℕ ↦ (-1 : ℂ) ^ n * (nsbfPhiCoeff q n x : ℂ) *
      sphericalBesselJ (2 * n) ((0 : ℂ) * x)) 0 fun n hn ↦ by
      cases n with
      | zero => exact absurd rfl hn
      | succ m =>
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
        simp [sphericalBesselJ_succ_zero_arg]
    simpa [sphericalBesselJ_zero_arg] using hs0
  have huniq := hsingle.unique hs
  simpa using huniq

/-- Starting coefficient identity $s_0(x) = 3\bigl(S(0, x) / x - 1\bigr)$ for $x \in (0, L]$. -/
theorem nsbfSinCoeff_zero_eq {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    (nsbfSinCoeff q 0 x : ℂ) = 3 * (sinSol q 0 x / (x : ℂ) - 1) := by
  have hs := hasSum_sinSol_nsbf hL hq 0 hx
  have hsingle : HasSum (fun n : ℕ ↦ (x : ℂ) * ((-1 : ℂ) ^ n * (nsbfSinCoeff q n x : ℂ) *
      dividedSphericalBesselJ (2 * n) ((0 : ℂ) * x)))
      ((x : ℂ) * (nsbfSinCoeff q 0 x : ℂ) * (3 : ℂ)⁻¹) := by
    have hs0 := hasSum_single (f := fun n : ℕ ↦ (x : ℂ) * ((-1 : ℂ) ^ n *
      (nsbfSinCoeff q n x : ℂ) * dividedSphericalBesselJ (2 * n) ((0 : ℂ) * x))) 0
      fun n hn ↦ by
      cases n with
      | zero => exact absurd rfl hn
      | succ m =>
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
        simp [dividedSphericalBesselJ_succ_zero]
    simpa [dividedSphericalBesselJ_zero_zero, mul_assoc] using hs0
  have huniq := hsingle.unique hs
  simp only [zero_mul, sphericalBesselJ_zero_arg, mul_one] at huniq
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
  field_simp [hx0]
  linear_combination 3 * huniq

/-- Starting derivative coefficient identity
$\gamma_0(x) = \varphi'(0, x) - \frac{1}{2}\int_0^x q(t)\,dt$ for $x \in (0, L]$. -/
theorem nsbfPhiDerivCoeff_zero_eq {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    (nsbfPhiDerivCoeff q 0 x : ℂ) =
      phiDeriv q 0 x - (((1 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, q u : ℝ) : ℂ) := by
  have hs := hasSum_phiDeriv_nsbf hL hq 0 hx
  have hsingle : HasSum (fun n : ℕ ↦ (-1 : ℂ) ^ n * (nsbfPhiDerivCoeff q n x : ℂ) *
      sphericalBesselJ (2 * n) ((0 : ℂ) * x)) (nsbfPhiDerivCoeff q 0 x : ℂ) := by
    have hs0 := hasSum_single (f := fun n : ℕ ↦ (-1 : ℂ) ^ n *
      (nsbfPhiDerivCoeff q n x : ℂ) * sphericalBesselJ (2 * n) ((0 : ℂ) * x)) 0
      fun n hn ↦ by
      cases n with
      | zero => exact absurd rfl hn
      | succ m =>
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
        simp [sphericalBesselJ_succ_zero_arg]
    simpa [sphericalBesselJ_zero_arg] using hs0
  have huniq := hsingle.unique hs
  simpa using huniq

/-- Starting derivative coefficient identity
$\sigma_0(x) = 3\,\frac{S'(0, x) - 1}{x} - \frac{3}{2}\int_0^x q(t)\,dt$ for $x \in (0, L]$. -/
theorem nsbfSinDerivCoeff_zero_eq {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : MemLp q 2 (volume.restrict (Ioo 0 L))) {x : ℝ} (hx : x ∈ Ioc 0 L) :
    (nsbfSinDerivCoeff q 0 x : ℂ) = 3 * ((sinDeriv q 0 x - 1) / (x : ℂ)) -
      (((3 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, q u : ℝ) : ℂ) := by
  have hs := hasSum_sinDeriv_nsbf hL hq 0 hx
  have hsingle : HasSum (fun n : ℕ ↦ (x : ℂ) * ((-1 : ℂ) ^ n * (nsbfSinDerivCoeff q n x : ℂ) *
      dividedSphericalBesselJ (2 * n) ((0 : ℂ) * x)))
      ((x : ℂ) * (nsbfSinDerivCoeff q 0 x : ℂ) * (3 : ℂ)⁻¹) := by
    have hs0 := hasSum_single (f := fun n : ℕ ↦ (x : ℂ) * ((-1 : ℂ) ^ n *
      (nsbfSinDerivCoeff q n x : ℂ) * dividedSphericalBesselJ (2 * n) ((0 : ℂ) * x))) 0
      fun n hn ↦ by
      cases n with
      | zero => exact absurd rfl hn
      | succ m =>
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega]
        simp [dividedSphericalBesselJ_succ_zero]
    simpa [dividedSphericalBesselJ_zero_zero, mul_assoc] using hs0
  have huniq := hsingle.unique hs
  simp only [zero_mul, cos_zero, sphericalBesselJ_zero_arg, mul_one] at huniq
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
  push_cast at huniq ⊢
  field_simp [hx0]
  linear_combination 6 * huniq

private lemma memLp_of_continuousOn_Icc {q : ℝ → ℝ} {L : ℝ}
    (hq : ContinuousOn q (Icc 0 L)) :
    MemLp q 2 (volume.restrict (Ioo 0 L)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioo 0 L)) := ⟨by simp [Real.volume_Ioo]⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  refine MemLp.of_bound
    ((hq.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hM t (Ioo_subset_Icc_self ht)

private lemma intervalIntegrable_q_continuousOn {q : ℝ → ℝ} {L x : ℝ}
    (hq : ContinuousOn q (Icc 0 L)) (hx : x ∈ Icc 0 L) :
    IntervalIntegrable q volume 0 x := by
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hx.1.trans hx.2⟩
  exact (hq.mono (uIcc_subset_Icc h0L hx)).intervalIntegrable

/-- First derivative $g_0'(x) = \int_0^x q(t)\,\mathrm{Re}\,\varphi(0, t)\,dt$ on $(0, L)$
for continuous $q$ on $[0, L]$. -/
theorem hasDerivAt_nsbfPhiCoeff_zero {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : ContinuousOn q (Icc 0 L)) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    HasDerivAt (fun t ↦ nsbfPhiCoeff q 0 t)
      (∫ t in (0 : ℝ)..x, q t * (phiSol q 0 t).re) x := by
  have hq_lp := memLp_of_continuousOn_Icc hq
  have hp'_cont : ContinuousOn (cauchySolDeriv q 0 1 0) (Icc 0 L) :=
    continuousOn_cauchySolDeriv hL hq_lp 0 1 0
  have hp_int : ∀ t ∈ Icc 0 L,
      cauchySol q 0 1 0 t = 1 + ∫ s in (0 : ℝ)..t, cauchySolDeriv q 0 1 0 s :=
    fun t ht ↦ cauchySol_eq_add_integral_cauchySolDeriv hL hq_lp 0 1 0 ht
  have hp'_int : ∀ t ∈ Icc 0 L,
      cauchySolDeriv q 0 1 0 t = 0 + ∫ s in (0 : ℝ)..t, ((q s : ℂ) - 0 ^ 2) * cauchySol q 0 1 0 s :=
    fun t _ ↦ cauchySolDeriv_def q 0 1 0 t
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hxIcc : x ∈ Icc 0 L := ⟨hx.1.le, hx.2.le⟩
  have hp'_re_cont : ContinuousOn (fun t ↦ (phiDeriv q 0 t).re) (Icc 0 L) :=
    Complex.continuous_re.comp_continuousOn hp'_cont
  have hftc : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, (phiDeriv q 0 s).re)
      ((phiDeriv q 0 x).re) x :=
    intervalIntegral.integral_hasDerivAt_right
      ((hp'_re_cont.mono (uIcc_subset_Icc h0L hxIcc)).intervalIntegrable)
      ((hp'_re_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hp'_re_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))
  have hval : (phiDeriv q 0 x).re = ∫ t in (0 : ℝ)..x, q t * (phiSol q 0 t).re := by
    have h1 := hp'_int x hxIcc
    rw [zero_add] at h1
    have hp_cont : ContinuousOn (phiSol q 0) (Icc 0 L) := continuousOn_cauchySol hL hq_lp 0 1 0
    have hint : IntervalIntegrable (fun t ↦ ((q t : ℂ) - 0 ^ 2) * cauchySol q 0 1 0 t)
        volume 0 x :=
      ((Complex.continuous_ofReal.comp_continuousOn (hq.mono (uIcc_subset_Icc h0L hxIcc))).sub
        continuousOn_const).mul (hp_cont.mono (uIcc_subset_Icc h0L hxIcc)) |>.intervalIntegrable
    have hcomm := (Complex.reCLM : ℂ →L[ℝ] ℝ).intervalIntegral_comp_comm hint
    simp only [Complex.reCLM_apply] at hcomm
    change (cauchySolDeriv q 0 1 0 x).re = _
    rw [h1, ← hcomm]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [phiSol_def]
  rw [hval] at hftc
  refine hftc.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  have htIcc : t ∈ Icc 0 L := ⟨ht.1.le, ht.2.le⟩
  have hg0 : nsbfPhiCoeff q 0 t = (phiSol q 0 t - 1).re := by
    have h := congrArg Complex.re (nsbfPhiCoeff_zero_eq hL hq_lp ⟨ht.1, ht.2.le⟩)
    simpa using h
  have hp_re : (phiSol q 0 t - 1).re = ∫ s in (0 : ℝ)..t, (phiDeriv q 0 s).re := by
    have h1 := hp_int t htIcc
    have hint : IntervalIntegrable (cauchySolDeriv q 0 1 0) volume 0 t :=
      (hp'_cont.mono (uIcc_subset_Icc h0L htIcc)).intervalIntegrable
    have hcomm := (Complex.reCLM : ℂ →L[ℝ] ℝ).intervalIntegral_comp_comm hint
    simp only [Complex.reCLM_apply] at hcomm
    have hsub : phiSol q 0 t - 1 = ∫ s in (0 : ℝ)..t, cauchySolDeriv q 0 1 0 s := by
      rw [phiSol_def, h1]; ring
    rw [hsub, ← hcomm]
    rfl
  rw [hg0, hp_re]

/-- Second derivative $g_0''(x) = q(x)\bigl(g_0(x) + 1\bigr)$ on $(0, L)$ for continuous $q$ on
$[0, L]$. -/
theorem hasDerivAt_nsbfPhiCoeff_zero_deriv {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : ContinuousOn q (Icc 0 L)) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    HasDerivAt (deriv (fun t ↦ nsbfPhiCoeff q 0 t))
      (q x * (nsbfPhiCoeff q 0 x + 1)) x := by
  have hq_lp := memLp_of_continuousOn_Icc hq
  have hp_cont : ContinuousOn (fun t ↦ (phiSol q 0 t).re) (Icc 0 L) :=
    Complex.continuous_re.comp_continuousOn (continuousOn_cauchySol hL hq_lp 0 1 0)
  have hprod_cont : ContinuousOn (fun t ↦ q t * (phiSol q 0 t).re) (Icc 0 L) :=
    hq.mul hp_cont
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hxIcc : x ∈ Icc 0 L := ⟨hx.1.le, hx.2.le⟩
  have hftc : HasDerivAt (fun t ↦ ∫ s in (0 : ℝ)..t, q s * (phiSol q 0 s).re)
      (q x * (phiSol q 0 x).re) x :=
    intervalIntegral.integral_hasDerivAt_right
      ((hprod_cont.mono (uIcc_subset_Icc h0L hxIcc)).intervalIntegrable)
      ((hprod_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hprod_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))
  have hval : (phiSol q 0 x).re = nsbfPhiCoeff q 0 x + 1 := by
    have h := congrArg Complex.re (nsbfPhiCoeff_zero_eq hL hq_lp ⟨hx.1, hx.2.le⟩)
    simp at h; linarith
  rw [hval] at hftc
  refine hftc.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  exact (hasDerivAt_nsbfPhiCoeff_zero hL hq ht).deriv

/-- Potential recovery formula $q(x) = g_0''(x) / \bigl(g_0(x) + 1\bigr)$ at every
$x \in (0, L)$ where $g_0(x) + 1 \neq 0$. -/
theorem eq_div_nsbfPhiCoeff_zero_add_one {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : ContinuousOn q (Icc 0 L)) {x : ℝ} (hx : x ∈ Ioo 0 L)
    (hne : nsbfPhiCoeff q 0 x + 1 ≠ 0) :
    q x = deriv (deriv (fun t ↦ nsbfPhiCoeff q 0 t)) x / (nsbfPhiCoeff q 0 x + 1) := by
  rw [(hasDerivAt_nsbfPhiCoeff_zero_deriv hL hq hx).deriv, mul_div_cancel_right₀ _ hne]

/-- First derivative $\bigl(x s_0(x)\bigr)' = 3\int_0^x q(t)\,\mathrm{Re}\,S(0, t)\,dt$ on
$(0, L)$ for continuous $q$ on $[0, L]$. -/
theorem hasDerivAt_mul_nsbfSinCoeff_zero {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : ContinuousOn q (Icc 0 L)) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    HasDerivAt (fun t ↦ t * nsbfSinCoeff q 0 t)
      (3 * ∫ t in (0 : ℝ)..x, q t * (sinSol q 0 t).re) x := by
  have hq_lp := memLp_of_continuousOn_Icc hq
  have hs'_cont : ContinuousOn (cauchySolDeriv q 0 0 1) (Icc 0 L) :=
    continuousOn_cauchySolDeriv hL hq_lp 0 0 1
  have hs_int : ∀ t ∈ Icc 0 L,
      cauchySol q 0 0 1 t = 0 + ∫ s in (0 : ℝ)..t, cauchySolDeriv q 0 0 1 s :=
    fun t ht ↦ cauchySol_eq_add_integral_cauchySolDeriv hL hq_lp 0 0 1 ht
  have hs'_int : ∀ t ∈ Icc 0 L,
      cauchySolDeriv q 0 0 1 t = 1 + ∫ s in (0 : ℝ)..t, ((q s : ℂ) - 0 ^ 2) * cauchySol q 0 0 1 s :=
    fun t _ ↦ cauchySolDeriv_def q 0 0 1 t
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hxIcc : x ∈ Icc 0 L := ⟨hx.1.le, hx.2.le⟩
  have hs'_re_cont : ContinuousOn (fun t ↦ (sinDeriv q 0 t).re) (Icc 0 L) :=
    Complex.continuous_re.comp_continuousOn hs'_cont
  have hftc : HasDerivAt (fun t ↦ 3 * ((∫ s in (0 : ℝ)..t, (sinDeriv q 0 s).re) - t))
      (3 * ((sinDeriv q 0 x).re - 1)) x :=
    ((intervalIntegral.integral_hasDerivAt_right
      ((hs'_re_cont.mono (uIcc_subset_Icc h0L hxIcc)).intervalIntegrable)
      ((hs'_re_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hs'_re_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))).sub (hasDerivAt_id x)).const_mul 3
  have hval : 3 * ((sinDeriv q 0 x).re - 1) =
      3 * ∫ t in (0 : ℝ)..x, q t * (sinSol q 0 t).re := by
    congr 1
    have h1 := hs'_int x hxIcc
    have hs_cont : ContinuousOn (sinSol q 0) (Icc 0 L) := continuousOn_cauchySol hL hq_lp 0 0 1
    have hint : IntervalIntegrable (fun t ↦ ((q t : ℂ) - 0 ^ 2) * cauchySol q 0 0 1 t)
        volume 0 x :=
      ((Complex.continuous_ofReal.comp_continuousOn (hq.mono (uIcc_subset_Icc h0L hxIcc))).sub
        continuousOn_const).mul (hs_cont.mono (uIcc_subset_Icc h0L hxIcc)) |>.intervalIntegrable
    have hcomm := (Complex.reCLM : ℂ →L[ℝ] ℝ).intervalIntegral_comp_comm hint
    simp only [Complex.reCLM_apply] at hcomm
    have hsub : sinDeriv q 0 x - 1 =
        ∫ t in (0 : ℝ)..x, ((q t : ℂ) - 0 ^ 2) * cauchySol q 0 0 1 t := by
      rw [sinDeriv_def, h1]; ring
    have hre := congrArg Complex.re hsub
    simp only [sub_re, one_re] at hre
    rw [hre, ← hcomm]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [sinSol_def]
  rw [hval] at hftc
  refine hftc.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  have htIcc : t ∈ Icc 0 L := ⟨ht.1.le, ht.2.le⟩
  have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  have hs0 : t * nsbfSinCoeff q 0 t = 3 * ((sinSol q 0 t).re - t) := by
    have h := nsbfSinCoeff_zero_eq hL hq_lp ⟨ht.1, ht.2.le⟩
    have hm : (t : ℂ) * (nsbfSinCoeff q 0 t : ℂ) = 3 * (sinSol q 0 t - (t : ℂ)) := by
      rw [h]; field_simp [ht0]
    have hre := congrArg Complex.re hm
    simpa only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_re,
      Complex.re_ofNat, Complex.im_ofNat] using hre
  have hs_re : (sinSol q 0 t).re = ∫ s in (0 : ℝ)..t, (sinDeriv q 0 s).re := by
    have h1 := hs_int t htIcc
    rw [zero_add] at h1
    have hint : IntervalIntegrable (cauchySolDeriv q 0 0 1) volume 0 t :=
      (hs'_cont.mono (uIcc_subset_Icc h0L htIcc)).intervalIntegrable
    have hcomm := (Complex.reCLM : ℂ →L[ℝ] ℝ).intervalIntegral_comp_comm hint
    simp only [Complex.reCLM_apply] at hcomm
    change (cauchySol q 0 0 1 t).re = _
    rw [h1, ← hcomm]
    rfl
  rw [hs0, hs_re]

/-- Starting derivative coefficient identity in derivative form
$\sigma_0(x) = \frac{s_0(x)}{x} + s_0'(x) - \frac{3}{2}\int_0^x q(t)\,dt$ on $(0, L)$ for
continuous $q$ on $[0, L]$. -/
theorem nsbfSinDerivCoeff_zero_eq_deriv {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : ContinuousOn q (Icc 0 L)) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    nsbfSinDerivCoeff q 0 x =
      nsbfSinCoeff q 0 x / x + deriv (fun t ↦ nsbfSinCoeff q 0 t) x -
        (3 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, q u := by
  have hq_lp := memLp_of_continuousOn_Icc hq
  have hxne : x ≠ 0 := hx.1.ne'
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hxIcc : x ∈ Icc 0 L := ⟨hx.1.le, hx.2.le⟩
  have h1 := hasDerivAt_mul_nsbfSinCoeff_zero hL hq hx
  have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hxne
  have hprod := hinv.mul h1
  have hcongr : (fun t : ℝ ↦ t⁻¹ * (t * nsbfSinCoeff q 0 t)) =ᶠ[nhds x]
      fun t ↦ nsbfSinCoeff q 0 t := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    rw [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul]
  have hd_s0 : deriv (fun t ↦ nsbfSinCoeff q 0 t) x =
      -(x ^ 2)⁻¹ * (x * nsbfSinCoeff q 0 x) +
        x⁻¹ * (3 * ∫ t in (0 : ℝ)..x, q t * (sinSol q 0 t).re) :=
    (hprod.congr_of_eventuallyEq hcongr.symm).deriv
  have hint_eq : ∫ t in (0 : ℝ)..x, q t * (sinSol q 0 t).re = (sinDeriv q 0 x).re - 1 := by
    have hsd := cauchySolDeriv_def q 0 0 1 x
    have hs_cont : ContinuousOn (sinSol q 0) (Icc 0 L) := continuousOn_cauchySol hL hq_lp 0 0 1
    have hint : IntervalIntegrable (fun t ↦ ((q t : ℂ) - 0 ^ 2) * cauchySol q 0 0 1 t)
        volume 0 x :=
      ((Complex.continuous_ofReal.comp_continuousOn (hq.mono (uIcc_subset_Icc h0L hxIcc))).sub
        continuousOn_const).mul (hs_cont.mono (uIcc_subset_Icc h0L hxIcc)) |>.intervalIntegrable
    have hcomm := (Complex.reCLM : ℂ →L[ℝ] ℝ).intervalIntegral_comp_comm hint
    simp only [Complex.reCLM_apply] at hcomm
    have hsub : sinDeriv q 0 x - 1 =
        ∫ t in (0 : ℝ)..x, ((q t : ℂ) - 0 ^ 2) * cauchySol q 0 0 1 t := by
      rw [sinDeriv_def, hsd]; ring
    have hre := congrArg Complex.re hsub
    simp only [sub_re, one_re] at hre
    rw [hre, ← hcomm]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [sinSol_def]
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxne
  have hsig_mul : (x : ℂ) * (nsbfSinDerivCoeff q 0 x : ℂ) =
      3 * (sinDeriv q 0 x - 1) - (x : ℂ) * (((3 / 2 : ℝ) * ∫ u in (0 : ℝ)..x, q u : ℝ) : ℂ) := by
    rw [nsbfSinDerivCoeff_zero_eq hL hq_lp ⟨hx.1, hx.2.le⟩]
    field_simp [hx0]
  have hsig_re := congrArg Complex.re hsig_mul
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_re,
    Complex.re_ofNat, Complex.im_ofNat, one_re] at hsig_re
  apply mul_left_cancel₀ hxne
  rw [hsig_re, hd_s0, hint_eq]
  field_simp [hxne]
  ring

/-- Second derivative $\bigl(x s_0(x)\bigr)'' = q(x)\bigl(x s_0(x) + 3x\bigr)$ on $(0, L)$ for
continuous $q$ on $[0, L]$. -/
theorem hasDerivAt_mul_nsbfSinCoeff_zero_deriv {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : ContinuousOn q (Icc 0 L)) {x : ℝ} (hx : x ∈ Ioo 0 L) :
    HasDerivAt (deriv (fun t ↦ t * nsbfSinCoeff q 0 t))
      (q x * (x * nsbfSinCoeff q 0 x + 3 * x)) x := by
  have hq_lp := memLp_of_continuousOn_Icc hq
  have hs_cont : ContinuousOn (fun t ↦ (sinSol q 0 t).re) (Icc 0 L) :=
    Complex.continuous_re.comp_continuousOn (continuousOn_cauchySol hL hq_lp 0 0 1)
  have hprod_cont : ContinuousOn (fun t ↦ q t * (sinSol q 0 t).re) (Icc 0 L) :=
    hq.mul hs_cont
  have h0L : (0 : ℝ) ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  have hxIcc : x ∈ Icc 0 L := ⟨hx.1.le, hx.2.le⟩
  have hftc : HasDerivAt (fun t ↦ 3 * ∫ s in (0 : ℝ)..t, q s * (sinSol q 0 s).re)
      (3 * (q x * (sinSol q 0 x).re)) x :=
    (intervalIntegral.integral_hasDerivAt_right
      ((hprod_cont.mono (uIcc_subset_Icc h0L hxIcc)).intervalIntegrable)
      ((hprod_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hprod_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))).const_mul 3
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
  have hval : 3 * (q x * (sinSol q 0 x).re) = q x * (x * nsbfSinCoeff q 0 x + 3 * x) := by
    have h := nsbfSinCoeff_zero_eq hL hq_lp ⟨hx.1, hx.2.le⟩
    have hm : (x : ℂ) * (nsbfSinCoeff q 0 x : ℂ) = 3 * (sinSol q 0 x - (x : ℂ)) := by
      rw [h]; field_simp [hx0]
    have hre := congrArg Complex.re hm
    simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, sub_re,
      Complex.re_ofNat, Complex.im_ofNat] at hre
    rw [hre]; ring
  rw [hval] at hftc
  refine hftc.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
  exact (hasDerivAt_mul_nsbfSinCoeff_zero hL hq ht).deriv

/-- Potential recovery formula $q(x) = \bigl(x s_0(x)\bigr)'' / \bigl(x s_0(x) + 3x\bigr)$ at
every $x \in (0, L)$ where $x s_0(x) + 3x \neq 0$. -/
theorem eq_div_mul_nsbfSinCoeff_zero {q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : ContinuousOn q (Icc 0 L)) {x : ℝ} (hx : x ∈ Ioo 0 L)
    (hne : x * nsbfSinCoeff q 0 x + 3 * x ≠ 0) :
    q x = deriv (deriv (fun t ↦ t * nsbfSinCoeff q 0 t)) x /
      (x * nsbfSinCoeff q 0 x + 3 * x) := by
  rw [(hasDerivAt_mul_nsbfSinCoeff_zero_deriv hL hq hx).deriv, mul_div_cancel_right₀ _ hne]

end SturmLiouville

end
