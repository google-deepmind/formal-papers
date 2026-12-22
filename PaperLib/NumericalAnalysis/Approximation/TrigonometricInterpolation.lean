module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Analysis.PDE.EllipticAnalytic.ConcentricH2
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Multivariate Trigonometric Interpolation, Aliasing, and Analytic Spectral Convergence

This module develops multivariate trigonometric interpolation on the uniform $N^d$-point grid of
the $d$-dimensional periodic torus box $\Omega_d = [0, 2\pi]^d \subset \mathbb{R}^d$ (modeled on
`EuclideanSpace ℝ (Fin d)`), establishes discrete and continuous Fourier orthogonality, exact
nodal interpolation, and the Poisson aliasing formula, proves uniform and $L^2(\Omega_d)$ aliasing
error bounds together with a sharp Nyquist aliasing witness, and establishes exponential Fourier
coefficient decay and exponential spectral convergence for $2\pi$-periodic real-analytic functions.

## Main declarations

* `NumericalAnalysis.freqBox`, `NumericalAnalysis.freqMod`, `NumericalAnalysis.freqQuot`:
  centered integer frequency box $Q_{d,N} = [-\lfloor N/2 \rfloor, \lfloor (N+1)/2 \rfloor)^d$ of
  cardinality $N^d$, exterior $\ell^1$ bound `l1Norm_ge_half_of_not_mem_freqBox`, and unique
  modulo-$N$ coset decomposition $m = r_N(m) + N q_N(m)$.
* `NumericalAnalysis.torusBox`, `NumericalAnalysis.IsTwoPiPeriodic`,
  `NumericalAnalysis.torusGridPoint`, `NumericalAnalysis.planeWave`,
  `NumericalAnalysis.discreteTorusInner`: fundamental box $[0, 2\pi]^d$ of Lebesgue volume
  $(2\pi)^d$, coordinatewise $2\pi$-periodicity (closed under algebraic operations and Fréchet
  derivatives), uniform grid nodes, Fourier plane waves, and discrete torus inner product.
* `NumericalAnalysis.discreteTorusInner_planeWave`, `NumericalAnalysis.discreteFourierCoeff`,
  `NumericalAnalysis.trigonometricInterpolant`,
  `NumericalAnalysis.trigonometricInterpolant_torusGridPoint`,
  `NumericalAnalysis.trigonometricInterpolant_planeWave`, `NumericalAnalysis.torusFourierCoeff`,
  `NumericalAnalysis.integral_torusBox_planeWave_mul_conj`,
  `NumericalAnalysis.integral_torusBox_norm_sum_planeWave_sq`: discrete and continuous plane-wave
  orthogonality, nodal exactness, modal reproduction, and Parseval's identity.
* `NumericalAnalysis.hasSum_torusFourierCoeff_planeWave`,
  `NumericalAnalysis.discreteFourierCoeff_eq_tsum_torusFourierCoeff`,
  `NumericalAnalysis.norm_trigonometricInterpolant_sub_le_two_tsum`,
  `NumericalAnalysis.l2Error_trigonometricInterpolant_le_two_tsum`,
  `NumericalAnalysis.trigonometricInterpolant_nyquist_alias`: pointwise Fourier expansion, Poisson
  aliasing identity, uniform and $L^2$ aliasing error bounds, and Nyquist aliasing witness.
* `NumericalAnalysis.exists_torusFourierCoeff_exp_decay_of_analytic`,
  `NumericalAnalysis.summable_norm_torusFourierCoeff_of_analytic`,
  `NumericalAnalysis.exists_sup_trigonometricInterpolant_exp_bound`,
  `NumericalAnalysis.exists_l2_trigonometricInterpolant_exp_bound`: exponential Fourier decay and
  exponential uniform and $L^2$ spectral convergence for $2\pi$-periodic real-analytic functions.

## References

* Xinyi Wei, Yangshuai Wang, Kai Jiang, Lei Zhang, *Amplitude Expansion Phase Field Crystal
  (APFC) Modeling based Efficient Dislocation Simulations using Fourier Pseudospectral Method*,
  arXiv:2410.22720 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff ENNReal Pointwise Real Topology

namespace NumericalAnalysis

/-! ### 1. Centered Frequency Box and Modulo-$N$ Coset Decomposition -/

/-- The centered integer frequency box $Q_{d,N} \subset \mathbb{Z}^d$ of modes `k : Fin d → ℤ`
satisfying `-⌊N / 2⌋ ≤ k i < ⌊(N + 1) / 2⌋` in every coordinate. -/
def freqBox (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (-((N / 2 : ℕ) : ℤ)) (((N + 1) / 2 : ℕ) : ℤ)

theorem freqBox_def (d N : ℕ) :
    freqBox d N = Fintype.piFinset fun _ : Fin d ↦
      Finset.Ico (-((N / 2 : ℕ) : ℤ)) (((N + 1) / 2 : ℕ) : ℤ) := by rfl

@[simp]
theorem mem_freqBox_iff {d N : ℕ} {k : Fin d → ℤ} :
    k ∈ freqBox d N ↔ ∀ i, -((N / 2 : ℕ) : ℤ) ≤ k i ∧ k i < (((N + 1) / 2 : ℕ) : ℤ) := by
  simp [freqBox, Fintype.mem_piFinset, Finset.mem_Ico]

/-- When `N` is even, `k ∈ freqBox d N` iff `-(N / 2 : ℤ) ≤ k i ∧ k i < (N / 2 : ℤ)` for all `i`. -/
theorem mem_freqBox_iff_of_even {d N : ℕ} (hN : Even N) {k : Fin d → ℤ} :
    k ∈ freqBox d N ↔ ∀ i, -((N : ℤ) / 2) ≤ k i ∧ k i < (N : ℤ) / 2 := by
  obtain ⟨r, rfl⟩ := hN
  have h1 : (((r + r) / 2 : ℕ) : ℤ) = ((r + r : ℕ) : ℤ) / 2 := by omega
  have h2 : (((r + r + 1) / 2 : ℕ) : ℤ) = ((r + r : ℕ) : ℤ) / 2 := by omega
  simp [mem_freqBox_iff, h1, h2]

/-- The centered frequency box `freqBox d N` has cardinality `N ^ d`. -/
@[simp]
theorem card_freqBox (d N : ℕ) : (freqBox d N).card = N ^ d := by
  rw [freqBox, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1; rw [Int.card_Ico]; omega

/-- Every integer multi-index `m ∉ freqBox d N` has $\ell^1$ norm at least `N / 2`. -/
theorem l1Norm_ge_half_of_not_mem_freqBox {d N : ℕ} {m : Fin d → ℤ} (hm : m ∉ freqBox d N) :
    (N : ℝ) / 2 ≤ ∑ i : Fin d, |(m i : ℝ)| := by
  rw [mem_freqBox_iff] at hm
  push Not at hm
  obtain ⟨i, hi⟩ := hm
  have h_coord : (N : ℝ) / 2 ≤ |(m i : ℝ)| := by
    by_cases hlo : -((N / 2 : ℕ) : ℤ) ≤ m i
    · have hhi : (((N + 1) / 2 : ℕ) : ℤ) ≤ m i := hi hlo
      have hnonneg : (0 : ℝ) ≤ (m i : ℝ) := by exact_mod_cast le_trans (by positivity) hhi
      rw [abs_of_nonneg hnonneg]
      have hN2 : (N : ℤ) ≤ 2 * m i := by
        have : (N : ℕ) ≤ 2 * ((N + 1) / 2) := by omega
        omega
      have hN2R : (N : ℝ) ≤ 2 * (m i : ℝ) := by exact_mod_cast hN2
      linarith
    · push Not at hlo
      have hneg : (m i : ℝ) < 0 := by exact_mod_cast lt_of_lt_of_le hlo (by omega)
      rw [abs_of_neg hneg]
      have hN2 : (N : ℤ) ≤ 2 * (-m i) := by
        have : (N : ℕ) ≤ 2 * (N / 2 + 1) := by omega
        omega
      have hN2R : (N : ℝ) ≤ 2 * -(m i : ℝ) := by exact_mod_cast hN2
      linarith
  exact h_coord.trans (Finset.single_le_sum (fun j _ ↦ abs_nonneg (m j : ℝ)) (Finset.mem_univ i))

/-- Centered modulo-`N` representative `r_N(m)` in `[-⌊N / 2⌋, ⌊(N + 1) / 2⌋)^d`. -/
def freqMod {d : ℕ} (N : ℕ) (m : Fin d → ℤ) : Fin d → ℤ :=
  fun i ↦ (m i + ((N / 2 : ℕ) : ℤ)) % (N : ℤ) - ((N / 2 : ℕ) : ℤ)

/-- Modulo-`N` coset quotient `q_N(m)` associated to `NumericalAnalysis.freqMod`. -/
def freqQuot {d : ℕ} (N : ℕ) (m : Fin d → ℤ) : Fin d → ℤ :=
  fun i ↦ (m i + ((N / 2 : ℕ) : ℤ)) / (N : ℤ)

theorem freqMod_def {d : ℕ} (N : ℕ) (m : Fin d → ℤ) :
    freqMod N m = fun i ↦ (m i + ((N / 2 : ℕ) : ℤ)) % (N : ℤ) - ((N / 2 : ℕ) : ℤ) := by rfl

theorem freqQuot_def {d : ℕ} (N : ℕ) (m : Fin d → ℤ) :
    freqQuot N m = fun i ↦ (m i + ((N / 2 : ℕ) : ℤ)) / (N : ℤ) := by rfl

@[simp]
theorem freqMod_apply {d : ℕ} (N : ℕ) (m : Fin d → ℤ) (i : Fin d) :
    freqMod N m i = (m i + ((N / 2 : ℕ) : ℤ)) % (N : ℤ) - ((N / 2 : ℕ) : ℤ) := by rfl

@[simp]
theorem freqQuot_apply {d : ℕ} (N : ℕ) (m : Fin d → ℤ) (i : Fin d) :
    freqQuot N m i = (m i + ((N / 2 : ℕ) : ℤ)) / (N : ℤ) := by rfl

private lemma nat_half_add_succ_half (N : ℕ) :
    ((N / 2 : ℕ) : ℤ) + (((N + 1) / 2 : ℕ) : ℤ) = (N : ℤ) := by
  have : N / 2 + (N + 1) / 2 = N := by omega
  exact_mod_cast this

/-- For `0 < N`, the centered modulo-`N` representative `freqMod N m` lies in `freqBox d N`. -/
theorem freqMod_mem_freqBox {d N : ℕ} (hN : 0 < N) (m : Fin d → ℤ) :
    freqMod N m ∈ freqBox d N := by
  rw [mem_freqBox_iff]
  intro i
  simp only [freqMod_apply]
  have hN_int : (0 : ℤ) < (N : ℤ) := Nat.cast_pos.mpr hN
  have h0 : 0 ≤ (m i + ((N / 2 : ℕ) : ℤ)) % (N : ℤ) := Int.emod_nonneg _ hN_int.ne'
  have h1 : (m i + ((N / 2 : ℕ) : ℤ)) % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos _ hN_int
  have h2 := nat_half_add_succ_half N
  omega

/-- Coset decomposition identity `freqMod N m + (N : ℤ) • freqQuot N m = m`. -/
theorem freqMod_add_nsmul_freqQuot {d : ℕ} (N : ℕ) (m : Fin d → ℤ) :
    freqMod N m + (N : ℤ) • freqQuot N m = m := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, freqMod_apply, freqQuot_apply]
  rw [zsmul_eq_mul, Int.emod_def]
  push_cast
  ring

/-- Uniqueness of the centered modulo-`N` coset decomposition: if `k ∈ freqBox d N` and
`k + (N : ℤ) • q = m` with `0 < N`, then `k = freqMod N m` and `q = freqQuot N m`. -/
theorem eq_freqMod_and_eq_freqQuot {d N : ℕ} (hN : 0 < N) {k q m : Fin d → ℤ}
    (hk : k ∈ freqBox d N) (h : k + (N : ℤ) • q = m) :
    k = freqMod N m ∧ q = freqQuot N m := by
  rw [mem_freqBox_iff] at hk
  have hNhalf := nat_half_add_succ_half N
  have hcoord : ∀ i, k i = freqMod N m i ∧ q i = freqQuot N m i := fun i ↦ by
    have hi : k i + (N : ℤ) * q i = m i := by
      simpa [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul] using congr_fun h i
    have hki := hk i
    have hlo : 0 ≤ k i + ((N / 2 : ℕ) : ℤ) := by omega
    have hhi : k i + ((N / 2 : ℕ) : ℤ) < (N : ℤ) := by omega
    have heq : m i + ((N / 2 : ℕ) : ℤ) = (k i + ((N / 2 : ℕ) : ℤ)) + (N : ℤ) * q i := by omega
    have hq_eq : (m i + ((N / 2 : ℕ) : ℤ)) / (N : ℤ) = q i := by
      rw [heq, Int.add_mul_ediv_left _ _ (by positivity : (N : ℤ) ≠ 0),
        Int.ediv_eq_zero_of_lt hlo hhi, zero_add]
    have hmod_eq : (m i + ((N / 2 : ℕ) : ℤ)) % (N : ℤ) = k i + ((N / 2 : ℕ) : ℤ) := by
      rw [heq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hlo hhi]
    simp only [freqMod_apply, freqQuot_apply, hq_eq, hmod_eq]
    exact ⟨by ring, trivial⟩
  exact ⟨funext fun i ↦ (hcoord i).1, funext fun i ↦ (hcoord i).2⟩

private def exteriorCosetEquiv {d N : ℕ} (hN : 0 < N) :
    ↥(freqBox d N) × {q : Fin d → ℤ // q ≠ 0} ≃ {m : Fin d → ℤ // m ∉ freqBox d N} where
  toFun p := ⟨p.1.val + (N : ℤ) • p.2.val, fun hm ↦ by
    have h1 := eq_freqMod_and_eq_freqQuot hN p.1.property
      (rfl : p.1.val + (N : ℤ) • p.2.val = p.1.val + (N : ℤ) • p.2.val)
    have h2 := eq_freqMod_and_eq_freqQuot hN hm
      (show (p.1.val + (N : ℤ) • p.2.val) + (N : ℤ) • (0 : Fin d → ℤ) = p.1.val + (N : ℤ) • p.2.val
        by simp)
    exact p.2.property (h1.2.trans h2.2.symm)⟩
  invFun m := ⟨⟨freqMod N m.val, freqMod_mem_freqBox hN m.val⟩, ⟨freqQuot N m.val, fun hq0 ↦ by
    have hm_eq := freqMod_add_nsmul_freqQuot N m.val
    rw [hq0, smul_zero, add_zero] at hm_eq
    exact m.property (hm_eq ▸ freqMod_mem_freqBox hN m.val)⟩⟩
  left_inv p := by
    obtain ⟨hk, hq⟩ := eq_freqMod_and_eq_freqQuot hN p.1.property
      (rfl : p.1.val + (N : ℤ) • p.2.val = p.1.val + (N : ℤ) • p.2.val)
    exact Prod.ext (Subtype.ext hk.symm) (Subtype.ext hq.symm)
  right_inv m := Subtype.ext (freqMod_add_nsmul_freqQuot N m.val)

/-! ### 2. Fundamental Torus Box, $2\pi$-Periodicity, Grid, Plane Waves & Discrete Inner Product -/

/-- The fundamental torus box $\Omega_d = [0, 2\pi]^d \subset \mathbb{R}^d$ in
`EuclideanSpace ℝ (Fin d)`. -/
def torusBox (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc 0 (2 * Real.pi)}

theorem torusBox_def (d : ℕ) :
    torusBox d = {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc 0 (2 * Real.pi)} := by rfl

@[simp]
theorem mem_torusBox_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ torusBox d ↔ ∀ i, x i ∈ Set.Icc 0 (2 * Real.pi) := by rfl

/-- `torusBox d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_torusBox (d : ℕ) : IsCompact (torusBox d) := by
  have heq : torusBox d =
      (@WithLp.toLp 2 (Fin d → ℝ)) '' Set.univ.pi (fun _ : Fin d ↦ Set.Icc 0 (2 * Real.pi)) := by
    ext x
    simp only [torusBox, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ_pi]
    exact ⟨fun hx ↦ ⟨x.ofLp, hx, WithLp.toLp_ofLp 2 x⟩, fun ⟨y, hy, hxy⟩ ↦ hxy ▸ hy⟩
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)

/-- `torusBox d` is a measurable subset of `EuclideanSpace ℝ (Fin d)`. -/
theorem measurableSet_torusBox (d : ℕ) : MeasurableSet (torusBox d) :=
  (isCompact_torusBox d).isClosed.measurableSet

/-- The Lebesgue volume of `torusBox d` equals `ENNReal.ofReal ((2 * Real.pi) ^ d)`. -/
@[simp]
theorem volume_torusBox (d : ℕ) :
    volume (torusBox d) = ENNReal.ofReal ((2 * Real.pi) ^ d) := by
  have hpre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' torusBox d =
      Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    ext y; simp only [torusBox, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ_pi]
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage
      (measurableSet_torusBox d).nullMeasurableSet, hpre, MeasureTheory.volume_pi, Measure.pi_pi]
  simp [Real.volume_Icc, ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

@[simp]
theorem volume_real_torusBox (d : ℕ) : volume.real (torusBox d) = (2 * Real.pi) ^ d := by
  rw [Measure.real, volume_torusBox, ENNReal.toReal_ofReal (by positivity)]

/-- Coordinatewise $2\pi$-periodicity of a map `u : EuclideanSpace ℝ (Fin d) → F`. -/
def IsTwoPiPeriodic {F : Type*} {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → F) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ),
    u (x + WithLp.toLp 2 (fun i ↦ 2 * Real.pi * (m i : ℝ))) = u x

theorem isTwoPiPeriodic_iff {F : Type*} {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → F} :
    IsTwoPiPeriodic u ↔ ∀ (x : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ),
      u (x + WithLp.toLp 2 (fun i ↦ 2 * Real.pi * (m i : ℝ))) = u x := by rfl

theorem IsTwoPiPeriodic.const {F : Type*} {d : ℕ} (c : F) :
    IsTwoPiPeriodic (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) := fun _ _ ↦ rfl

theorem IsTwoPiPeriodic.add {F : Type*} [Add F] {d : ℕ} {u v : EuclideanSpace ℝ (Fin d) → F}
    (hu : IsTwoPiPeriodic u) (hv : IsTwoPiPeriodic v) : IsTwoPiPeriodic (u + v) :=
  fun x m ↦ by simp [IsTwoPiPeriodic] at hu hv; simp [hu x m, hv x m]

theorem IsTwoPiPeriodic.sub {F : Type*} [Sub F] {d : ℕ} {u v : EuclideanSpace ℝ (Fin d) → F}
    (hu : IsTwoPiPeriodic u) (hv : IsTwoPiPeriodic v) : IsTwoPiPeriodic (u - v) :=
  fun x m ↦ by simp [IsTwoPiPeriodic] at hu hv; simp [hu x m, hv x m]

theorem IsTwoPiPeriodic.neg {F : Type*} [Neg F] {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → F}
    (hu : IsTwoPiPeriodic u) : IsTwoPiPeriodic (-u) :=
  fun x m ↦ by simp [IsTwoPiPeriodic] at hu; simp [hu x m]

theorem IsTwoPiPeriodic.mul {F : Type*} [Mul F] {d : ℕ} {u v : EuclideanSpace ℝ (Fin d) → F}
    (hu : IsTwoPiPeriodic u) (hv : IsTwoPiPeriodic v) : IsTwoPiPeriodic (u * v) :=
  fun x m ↦ by simp [IsTwoPiPeriodic] at hu hv; simp [hu x m, hv x m]

theorem IsTwoPiPeriodic.smul {R F : Type*} [SMul R F] {d : ℕ} (c : R)
    {u : EuclideanSpace ℝ (Fin d) → F} (hu : IsTwoPiPeriodic u) : IsTwoPiPeriodic (c • u) :=
  fun x m ↦ by simp [IsTwoPiPeriodic] at hu; simp [hu x m]

/-- The Fréchet derivative of a $2\pi$-periodic map is $2\pi$-periodic. -/
theorem IsTwoPiPeriodic.fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → F} (hu : IsTwoPiPeriodic u) :
    IsTwoPiPeriodic (fderiv ℝ u) :=
  fun x m ↦ Function.Periodic.fderiv (fun y ↦ hu y m) x

/-- Every iterated Fréchet derivative of a $2\pi$-periodic map is $2\pi$-periodic. -/
theorem IsTwoPiPeriodic.iteratedFDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → F} (hu : IsTwoPiPeriodic u) (k : ℕ) :
    IsTwoPiPeriodic (iteratedFDeriv ℝ k u) :=
  fun x m ↦ Function.Periodic.iteratedFDeriv (fun y ↦ hu y m) k x

/-- The uniform $N^d$-point torus grid node
$x^{(N)}_p = \frac{2\pi}{N}(p_0, \dots, p_{d-1}) \in \Omega_d$. -/
def torusGridPoint {d : ℕ} (N : ℕ) (p : Fin d → Fin N) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (2 * Real.pi / (N : ℝ)) * ((p i : ℕ) : ℝ))

theorem torusGridPoint_def {d : ℕ} (N : ℕ) (p : Fin d → Fin N) :
    torusGridPoint N p = WithLp.toLp 2 (fun i ↦ (2 * Real.pi / (N : ℝ)) * ((p i : ℕ) : ℝ)) := by rfl

@[simp]
theorem torusGridPoint_apply {d : ℕ} (N : ℕ) (p : Fin d → Fin N) (i : Fin d) :
    torusGridPoint N p i = (2 * Real.pi / (N : ℝ)) * ((p i : ℕ) : ℝ) := by rfl

theorem torusGridPoint_mem_torusBox {d N : ℕ} (p : Fin d → Fin N) :
    torusGridPoint N p ∈ torusBox d := by
  intro i
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Fin.elim0 (p i)
  · simp only [torusGridPoint_apply, Set.mem_Icc]
    have hp_le : ((p i : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (p i).isLt.le
    refine ⟨by positivity, (mul_le_mul_of_nonneg_left hp_le (by positivity)).trans_eq
      (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN.ne'))⟩

/-- Multivariate Fourier plane wave $e_k(x) = \exp\bigl(i \sum_{j=0}^{d-1} k_j x_j\bigr)$. -/
def planeWave {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (Complex.I * (∑ i : Fin d, (k i : ℝ) * x i : ℝ))

theorem planeWave_def {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    planeWave k x = Complex.exp (Complex.I * (∑ i : Fin d, (k i : ℝ) * x i : ℝ)) := by rfl

@[simp]
theorem norm_planeWave {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖planeWave k x‖ = 1 := by
  rw [planeWave, mul_comm, Complex.norm_exp_ofReal_mul_I]

theorem continuous_planeWave {d : ℕ} (k : Fin d → ℤ) : Continuous (planeWave k) := by
  unfold planeWave
  have : ∀ i : Fin d, Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) :=
    fun i ↦ (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  fun_prop

theorem isTwoPiPeriodic_planeWave {d : ℕ} (k : Fin d → ℤ) : IsTwoPiPeriodic (planeWave k) := by
  intro x m
  simp only [planeWave, PiLp.add_apply]
  have hsum : (Complex.I * ((∑ i : Fin d, (k i : ℝ) * (x i + 2 * Real.pi * (m i : ℝ)) : ℝ) : ℂ)) =
      Complex.I * ((∑ i : Fin d, (k i : ℝ) * x i : ℝ) : ℂ) +
        ((∑ i : Fin d, k i * m i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

@[simp]
theorem planeWave_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : planeWave 0 x = 1 := by
  simp [planeWave]

@[simp]
theorem planeWave_apply_zero {d : ℕ} (k : Fin d → ℤ) : planeWave k 0 = 1 := by
  simp [planeWave]

theorem planeWave_add {d : ℕ} (k l : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    planeWave (k + l) x = planeWave k x * planeWave l x := by
  simp only [planeWave, Pi.add_apply, Int.cast_add, ← Complex.exp_add]
  congr 1; push_cast; simp only [add_mul, Finset.sum_add_distrib, mul_add]

@[simp]
theorem planeWave_neg_eq_conj {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    planeWave (-k) x = starRingEnd ℂ (planeWave k x) := by
  simp only [planeWave, Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib,
    Complex.ofReal_neg, mul_neg, ← Complex.exp_conj]
  congr 1; simp

theorem planeWave_sub {d : ℕ} (k l : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    planeWave (k - l) x = planeWave k x * starRingEnd ℂ (planeWave l x) := by
  rw [sub_eq_add_neg, planeWave_add, planeWave_neg_eq_conj]

/-- Discrete inner product on the uniform $N^d$-point torus grid:
`⟨u, v⟩_N = N⁻ᵈ ∑_p u(x_p) * conj (v(x_p))`. -/
def discreteTorusInner {d : ℕ} (N : ℕ) (u v : EuclideanSpace ℝ (Fin d) → ℂ) : ℂ :=
  ((N : ℂ) ^ d)⁻¹ * ∑ p : Fin d → Fin N,
    u (torusGridPoint N p) * starRingEnd ℂ (v (torusGridPoint N p))

theorem discreteTorusInner_def {d : ℕ} (N : ℕ) (u v : EuclideanSpace ℝ (Fin d) → ℂ) :
    discreteTorusInner N u v = ((N : ℂ) ^ d)⁻¹ * ∑ p : Fin d → Fin N,
      u (torusGridPoint N p) * starRingEnd ℂ (v (torusGridPoint N p)) := by rfl

/-! ### 3. Discrete Orthogonality, DFT, Trigonometric Interpolant & Parseval -/

private lemma sum_fin_exp_two_pi_I_div {N : ℕ} (hN : 0 < N) (m : ℤ) :
    ∑ j : Fin N, (Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) / (N : ℝ)))) ^ (j : ℕ) =
      if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (N : ℂ)))
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hgoal : ∑ j : Fin N,
      (Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) / (N : ℝ)))) ^ (j : ℕ) =
        ∑ j : Fin N, ζ ^ (j : ℕ) := rfl
  rw [hgoal]
  split_ifs with hdvd
  · obtain ⟨q, hmq⟩ := hdvd
    have hζ1 : ζ = 1 := by
      dsimp [ζ]
      have harg : Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (N : ℂ)) =
          (q : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        rw [hmq]; push_cast; field_simp [hNC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ1]
  · rw [Fin.sum_univ_eq_sum_range (fun j ↦ ζ ^ j)]
    have hζN : ζ ^ N = 1 := by
      dsimp [ζ]; rw [← Complex.exp_natCast_mul]
      have harg : (N : ℂ) * (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (N : ℂ))) =
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by field_simp [hNC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hζ_ne : ζ - 1 ≠ 0 := by
      intro hsub
      obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp hsub)
      have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne') Complex.I_ne_zero
      have hq' : (2 * (Real.pi : ℂ) * Complex.I) * ((m : ℂ) / (N : ℂ)) =
          (2 * (Real.pi : ℂ) * Complex.I) * (q : ℂ) := by
        calc (2 * (Real.pi : ℂ) * Complex.I) * ((m : ℂ) / (N : ℂ))
            = Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (N : ℂ)) := by ring
          _ = (2 * (Real.pi : ℂ) * Complex.I) * (q : ℂ) := hq.trans (mul_comm _ _)
      have hmq : (m : ℂ) = (N : ℂ) * (q : ℂ) :=
        ((div_eq_iff hNC).mp (mul_left_cancel₀ h2piI hq')).trans (mul_comm _ _)
      exact hdvd ⟨q, by exact_mod_cast hmq⟩
    have hgeom : (∑ j ∈ Finset.range N, ζ ^ j) * (ζ - 1) = 0 := by
      rw [geom_sum_mul, hζN, sub_self]
    exact (mul_eq_zero.mp hgeom).resolve_right hζ_ne

/-- Discrete orthogonality of plane waves on the $N^d$-point torus grid:
`⟨e_k, e_l⟩_N = 1` if `N ∣ (k i - l i)` for all `i`, and `0` otherwise. -/
theorem discreteTorusInner_planeWave {d N : ℕ} (hN : 0 < N) (k l : Fin d → ℤ) :
    discreteTorusInner N (planeWave k) (planeWave l) =
      if (∀ i, (N : ℤ) ∣ (k i - l i)) then 1 else 0 := by
  rw [discreteTorusInner]
  have hfactor : ∀ p : Fin d → Fin N,
      planeWave k (torusGridPoint N p) * starRingEnd ℂ (planeWave l (torusGridPoint N p)) =
        ∏ i : Fin d, (Complex.exp
          (Complex.I * (2 * Real.pi * ((k i - l i : ℤ) : ℝ) / (N : ℝ)))) ^ (p i : ℕ) := by
    intro p
    rw [← planeWave_sub, planeWave]
    simp_rw [← Complex.exp_natCast_mul, ← Complex.exp_sum]
    congr 1; simp only [torusGridPoint_apply, Pi.sub_apply]; push_cast; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  simp_rw [hfactor]
  rw [← Fintype.prod_sum (fun (i : Fin d) (j : Fin N) ↦
    (Complex.exp (Complex.I * (2 * Real.pi * ((k i - l i : ℤ) : ℝ) / (N : ℝ)))) ^ (j : ℕ))]
  simp_rw [sum_fin_exp_two_pi_I_div hN]
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  split_ifs with hall
  · simp [hall, inv_mul_cancel₀ (pow_ne_zero d hNC)]
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]

/-- Modes in `freqBox d N` are orthonormal with respect to `discreteTorusInner N`. -/
theorem discreteTorusInner_planeWave_of_mem_freqBox {d N : ℕ} (hN : 0 < N) {k l : Fin d → ℤ}
    (hk : k ∈ freqBox d N) (hl : l ∈ freqBox d N) :
    discreteTorusInner N (planeWave k) (planeWave l) = if k = l then 1 else 0 := by
  rw [discreteTorusInner_planeWave hN]
  rw [mem_freqBox_iff] at hk hl
  have hNhalf := nat_half_add_succ_half N
  have hiff : (∀ i, (N : ℤ) ∣ (k i - l i)) ↔ k = l := by
    refine ⟨fun hdvd ↦ funext fun i ↦ ?_, fun heq ↦ by subst heq; simp⟩
    obtain ⟨q, hq⟩ := hdvd i
    have hki := hk i; have hli := hl i
    have hdiff_lo : -(N : ℤ) < k i - l i := by omega
    have hdiff_hi : k i - l i < (N : ℤ) := by omega
    have hq0 : q = 0 := by nlinarith
    subst hq0; omega
  simp [hiff]

/-- Discrete Fourier coefficient `ũ_N(k) = ⟨u, e_k⟩_N` on the $N^d$-point torus grid. -/
def discreteFourierCoeff {d : ℕ} (N : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (k : Fin d → ℤ) : ℂ :=
  discreteTorusInner N u (planeWave k)

theorem discreteFourierCoeff_def {d : ℕ} (N : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (k : Fin d → ℤ) : discreteFourierCoeff N u k = discreteTorusInner N u (planeWave k) := by rfl

/-- Degree-`N` multivariate trigonometric interpolant
`I_N u(x) = ∑_{k ∈ freqBox d N} ũ_N(k) e_k(x)`. -/
def trigonometricInterpolant {d : ℕ} (N : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ k ∈ freqBox d N, discreteFourierCoeff N u k * planeWave k x

theorem trigonometricInterpolant_def {d : ℕ} (N : ℕ) (u : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    trigonometricInterpolant N u x =
      ∑ k ∈ freqBox d N, discreteFourierCoeff N u k * planeWave k x := by rfl

/-- Exact nodal interpolation: `trigonometricInterpolant N u` agrees with `u` at every grid point
`torusGridPoint N p` whenever `0 < N`. -/
theorem trigonometricInterpolant_torusGridPoint {d N : ℕ} (hN : 0 < N)
    (u : EuclideanSpace ℝ (Fin d) → ℂ) (p : Fin d → Fin N) :
    trigonometricInterpolant N u (torusGridPoint N p) = u (torusGridPoint N p) := by
  have hNhalf := nat_half_add_succ_half N
  have hexpand : trigonometricInterpolant N u (torusGridPoint N p) =
      ∑ q : Fin d → Fin N, u (torusGridPoint N q) * (((N : ℂ) ^ d)⁻¹ * ∑ k ∈ freqBox d N,
        starRingEnd ℂ (planeWave k (torusGridPoint N q)) * planeWave k (torusGridPoint N p)) := by
    simp only [trigonometricInterpolant, discreteFourierCoeff, discreteTorusInner]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexpand]
  have hkern : ∀ q : Fin d → Fin N,
      ((N : ℂ) ^ d)⁻¹ * (∑ k ∈ freqBox d N,
          starRingEnd ℂ (planeWave k (torusGridPoint N q)) * planeWave k (torusGridPoint N p)) =
        if q = p then 1 else 0 := by
    intro q
    have hterm : ∀ k : Fin d → ℤ,
        starRingEnd ℂ (planeWave k (torusGridPoint N q)) * planeWave k (torusGridPoint N p) =
          ∏ i : Fin d, Complex.exp (Complex.I * ((k i : ℝ) * (2 * Real.pi *
            ((((p i : ℕ) : ℤ) - ((q i : ℕ) : ℤ) : ℤ) : ℝ) / (N : ℝ)))) := by
      intro k
      rw [mul_comm, ← planeWave_neg_eq_conj, planeWave, planeWave, ← Complex.exp_add,
        ← Complex.exp_sum]
      congr 1; simp only [torusGridPoint_apply, Pi.neg_apply, Int.cast_neg]; push_cast
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hterm]
    rw [freqBox, ← Finset.prod_univ_sum
      (fun _ : Fin d ↦ Finset.Ico (-((N / 2 : ℕ) : ℤ)) (((N + 1) / 2 : ℕ) : ℤ))
      (fun (i : Fin d) (r : ℤ) ↦ Complex.exp (Complex.I * ((r : ℝ) * (2 * Real.pi *
        ((((p i : ℕ) : ℤ) - ((q i : ℕ) : ℤ) : ℤ) : ℝ) / (N : ℝ)))))]
    have h1d : ∀ i : Fin d,
        ∑ r ∈ Finset.Ico (-((N / 2 : ℕ) : ℤ)) (((N + 1) / 2 : ℕ) : ℤ),
          Complex.exp (Complex.I * ((r : ℝ) * (2 * Real.pi *
            ((((p i : ℕ) : ℤ) - ((q i : ℕ) : ℤ) : ℤ) : ℝ) / (N : ℝ)))) =
          if q i = p i then (N : ℂ) else 0 := by
      intro i
      let m : ℤ := ((p i : ℕ) : ℤ) - ((q i : ℕ) : ℤ)
      let half : ℤ := ((N / 2 : ℕ) : ℤ)
      have hbij : Finset.Ico (-half) (((N + 1) / 2 : ℕ) : ℤ) =
          Finset.univ.image (fun j : Fin N ↦ (j : ℤ) - half) := by
        ext r
        simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_univ, true_and]
        refine ⟨fun hr ↦ ⟨⟨(r + half).toNat, by dsimp [half] at *; omega⟩,
          by dsimp [half] at *; omega⟩, ?_⟩
        rintro ⟨j, rfl⟩; have := j.isLt; dsimp [half] at *; omega
      rw [hbij, Finset.sum_image (fun a _ b _ hab ↦ Fin.ext (by omega))]
      have hexp_split : ∀ j : Fin N,
          Complex.exp (Complex.I * ((((j : ℤ) - half : ℤ) : ℝ) *
              (2 * Real.pi * (m : ℝ) / (N : ℝ)))) =
            Complex.exp (Complex.I * ((-half : ℝ) * (2 * Real.pi * (m : ℝ) / (N : ℝ)))) *
              (Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) / (N : ℝ)))) ^ (j : ℕ) := by
        intro j; rw [← Complex.exp_natCast_mul, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [Finset.sum_congr rfl fun j _ ↦ hexp_split j]
      rw [← Finset.mul_sum]
      change _ * (∑ j : Fin N, (Complex.exp (Complex.I * (2 * Real.pi * (m : ℝ) / (N : ℝ)))) ^
        (j : ℕ)) = _
      rw [sum_fin_exp_two_pi_I_div hN m]
      have hp_lt := (p i).isLt; have hq_lt := (q i).isLt
      have hdvd_iff : (N : ℤ) ∣ m ↔ q i = p i := by
        refine ⟨fun ⟨c, hc⟩ ↦ Fin.ext ?_, fun hqp ↦ by simp [m, hqp]⟩
        have hmlo : -(N : ℤ) < m := by dsimp [m]; omega
        have hmhi : m < (N : ℤ) := by dsimp [m]; omega
        have hc0 : c = 0 := by nlinarith
        subst hc0; dsimp [m] at hc; omega
      simp only [hdvd_iff]
      split_ifs with hqp
      · have hm0 : (m : ℝ) = 0 := by simp [m, hqp]
        simp [hm0]
      · exact mul_zero _
    simp_rw [h1d]
    have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    split_ifs with hqp
    · subst hqp; simp [inv_mul_cancel₀ (pow_ne_zero d hNC)]
    · have hex : ∃ i, q i ≠ p i := by contrapose! hqp; exact funext hqp
      obtain ⟨i, hi⟩ := hex
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
  simp_rw [hkern, mul_ite, mul_one, mul_zero]
  simp

/-- Modal exactness: `trigonometricInterpolant N` reproduces every `planeWave k` with
`k ∈ freqBox d N` when `0 < N`. -/
theorem trigonometricInterpolant_planeWave {d N : ℕ} (hN : 0 < N) {k : Fin d → ℤ}
    (hk : k ∈ freqBox d N) :
    trigonometricInterpolant N (planeWave k) = planeWave k := by
  ext x
  rw [trigonometricInterpolant]
  have hcoeff : ∀ l ∈ freqBox d N,
      discreteFourierCoeff N (planeWave k) l * planeWave l x =
        if l = k then planeWave k x else 0 := by
    intro l hl
    rw [discreteFourierCoeff, discreteTorusInner_planeWave_of_mem_freqBox hN hk hl]
    by_cases hlk : l = k
    · subst hlk; simp
    · simp [hlk, Ne.symm hlk]
  rw [Finset.sum_congr rfl hcoeff]
  simp [hk]

/-- Continuous torus Fourier coefficient
`û(m) = (2π)⁻ᵈ ∫_{x ∈ torusBox d} u(x) * conj (e_m(x))`. -/
def torusFourierCoeff {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℂ) (m : Fin d → ℤ) : ℂ :=
  ((2 * Real.pi) ^ d)⁻¹ • ∫ x in torusBox d, u x * starRingEnd ℂ (planeWave m x)

theorem torusFourierCoeff_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℂ) (m : Fin d → ℤ) :
    torusFourierCoeff u m =
      ((2 * Real.pi) ^ d)⁻¹ • ∫ x in torusBox d, u x * starRingEnd ℂ (planeWave m x) := by rfl

private lemma integral_unitAddTorus_eq_torusBox {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : EuclideanSpace ℝ (Fin d) → E) (g : UnitAddTorus (Fin d) → E)
    (hg : ∀ y : Fin d → ℝ,
      g (fun i ↦ (y i : UnitAddCircle)) = F (WithLp.toLp 2 (fun i ↦ 2 * Real.pi * y i))) :
    ∫ z : UnitAddTorus (Fin d), g z = ((2 * Real.pi) ^ d)⁻¹ • ∫ x in torusBox d, F x := by
  have h1 : ∫ z : UnitAddTorus (Fin d), g z =
      ∫ y : Fin d → ℝ in {y | ∀ i, y i ∈ Set.Ioc (0 : ℝ) 1},
        g (fun i ↦ (y i : UnitAddCircle)) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    exact (UnitAddTorus.integral_preimage g 0).trans (by simp [Set.mem_Ioc])
  rw [h1]; simp_rw [hg]
  have hset_Ioc : {y : Fin d → ℝ | ∀ i, y i ∈ Set.Ioc (0 : ℝ) 1} =
      Set.univ.pi fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1 := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
  have hset_Icc : {y : Fin d → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1} =
      Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
  have hmeas_eq : (volume : Measure (Fin d → ℝ)).restrict
        {y | ∀ i, y i ∈ Set.Ioc (0 : ℝ) 1} =
      (volume : Measure (Fin d → ℝ)).restrict
        {y | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1} := by
    rw [hset_Ioc, hset_Icc, MeasureTheory.volume_pi, Measure.restrict_pi_pi, Measure.restrict_pi_pi]
    congr 1; funext _; exact restrict_Ioc_eq_restrict_Icc
  rw [hmeas_eq]
  let cubeE : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
  have htoLp_eq : ∫ y : Fin d → ℝ in {y | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1},
        F (WithLp.toLp 2 (fun i ↦ 2 * Real.pi * y i)) =
      ∫ x in cubeE, F ((2 * Real.pi) • x) := by
    have hpre : (@WithLp.toLp 2 (Fin d → ℝ)) ⁻¹' cubeE =
        {y : Fin d → ℝ | ∀ i, y i ∈ Set.Icc (0 : ℝ) 1} := rfl
    rw [← hpre, ← MeasurePreserving.setIntegral_preimage_emb (PiLp.volume_preserving_toLp (Fin d))
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).measurableEmbedding
      (fun x ↦ F ((2 * Real.pi) • x)) cubeE]
    rfl
  rw [htoLp_eq, Measure.setIntegral_comp_smul_of_pos volume F cubeE
    (by positivity : 0 < 2 * Real.pi), finrank_euclideanSpace_fin]
  have hsmul_cube : (2 * Real.pi) • cubeE = torusBox d := by
    ext x
    simp only [Set.mem_smul_set, cubeE, torusBox, Set.mem_ofPred_eq, Set.mem_Icc]
    refine ⟨?_, fun hx ↦ ⟨(2 * Real.pi)⁻¹ • x, fun i ↦ ?_, ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩ i
      simp only [PiLp.smul_apply, smul_eq_mul]
      exact ⟨mul_nonneg (by positivity) (hy i).1,
        (mul_le_mul_of_nonneg_left (hy i).2 (by positivity)).trans_eq (mul_one _)⟩
    · simp only [PiLp.smul_apply, smul_eq_mul]
      exact ⟨mul_nonneg (by positivity) (hx i).1,
        (inv_mul_le_iff₀ (by positivity)).mpr (by linarith [(hx i).2])⟩
    · ext i
      simp only [PiLp.smul_apply, smul_eq_mul]
      field_simp
  rw [hsmul_cube]

private lemma mFourier_coe_eq_planeWave {d : ℕ} (m : Fin d → ℤ) (y : Fin d → ℝ) :
    UnitAddTorus.mFourier m (fun i ↦ (y i : UnitAddCircle)) =
      planeWave m (WithLp.toLp 2 (fun i ↦ 2 * Real.pi * y i)) := by
  rw [TauCeti.UnitAddTorus.mFourier_coe_apply, planeWave]
  congr 1; push_cast; simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma setIntegral_finset_sum_aux {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {A : Set α} (s : Finset ι)
    {f : ι → α → E} (hf : ∀ i ∈ s, IntegrableOn (f i) A μ) :
    (∫ x in A, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x in A, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hf_a : IntegrableOn (f a) A μ := hf a (Finset.mem_insert_self a s)
    have hf_s : ∀ i ∈ s, IntegrableOn (f i) A μ :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hf_sum : IntegrableOn (fun x ↦ ∑ i ∈ s, f i x) A μ := by
      clear ih ha hf_a hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert b t hb iht =>
        have hb' := hf_s b (Finset.mem_insert_self b t)
        have ht' := iht (fun i hi ↦ hf_s i (Finset.mem_insert_of_mem hi))
        simpa [Finset.sum_insert hb, Pi.add_def] using hb'.add ht'
    simp_rw [Finset.sum_insert ha]
    rw [integral_add hf_a hf_sum, ih hf_s]

/-- Continuous orthogonality of plane waves on `torusBox d`. -/
theorem integral_torusBox_planeWave_mul_conj {d : ℕ} (k l : Fin d → ℤ) :
    ∫ x in torusBox d, planeWave k x * starRingEnd ℂ (planeWave l x) =
      if k = l then ((2 * Real.pi : ℝ) ^ d : ℂ) else 0 := by
  simp_rw [← planeWave_sub]
  have h := integral_unitAddTorus_eq_torusBox (planeWave (k - l))
    (UnitAddTorus.mFourier (k - l)) (fun y ↦ mFourier_coe_eq_planeWave (k - l) y)
  simp only [TauCeti.UnitAddTorus.integral_mFourier, sub_eq_zero] at h
  have h2pi : ((2 * Real.pi) ^ d : ℝ) ≠ 0 := by positivity
  have h' : ∫ x in torusBox d, planeWave (k - l) x =
      ((2 * Real.pi) ^ d : ℝ) • (if k = l then (1 : ℂ) else 0) :=
    (inv_smul_eq_iff₀ h2pi).mp h.symm
  rw [h']
  split_ifs <;> simp [Complex.real_smul]

/-- **Parseval's identity** for finite trigonometric polynomials on `torusBox d`. -/
theorem integral_torusBox_norm_sum_planeWave_sq {d : ℕ} (s : Finset (Fin d → ℤ))
    (c : (Fin d → ℤ) → ℂ) :
    ∫ x in torusBox d, ‖∑ k ∈ s, c k * planeWave k x‖ ^ 2 =
      (2 * Real.pi) ^ d * ∑ k ∈ s, ‖c k‖ ^ 2 := by
  have hexpand : ∀ x : EuclideanSpace ℝ (Fin d),
      (‖∑ k ∈ s, c k * planeWave k x‖ ^ 2 : ℝ) =
        Complex.reCLM (∑ k ∈ s, ∑ l ∈ s,
          (c k * starRingEnd ℂ (c l)) * (planeWave k x * starRingEnd ℂ (planeWave l x))) := by
    intro x
    have h1 : ((‖∑ k ∈ s, c k * planeWave k x‖ ^ 2 : ℝ) : ℂ) =
        (∑ k ∈ s, c k * planeWave k x) * starRingEnd ℂ (∑ l ∈ s, c l * planeWave l x) := by
      rw [mul_comm, Complex.conj_mul', Complex.ofReal_pow]
    have hre := congrArg Complex.re h1
    simp only [Complex.ofReal_re, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum] at hre
    rw [hre, Complex.reCLM_apply, Finset.sum_comm]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  simp_rw [hexpand]
  have hp_cont := @continuous_planeWave d
  have hint_kl : ∀ k l : Fin d → ℤ, IntegrableOn
      (fun x ↦ (c k * starRingEnd ℂ (c l)) * (planeWave k x * starRingEnd ℂ (planeWave l x)))
      (torusBox d) volume := fun k l ↦
    (by fun_prop : Continuous fun x ↦ (c k * starRingEnd ℂ (c l)) *
      (planeWave k x * starRingEnd ℂ (planeWave l x))).continuousOn.integrableOn_compact
      (isCompact_torusBox d)
  have hint_k : ∀ k : Fin d → ℤ, IntegrableOn
      (fun x ↦ ∑ l ∈ s,
        (c k * starRingEnd ℂ (c l)) * (planeWave k x * starRingEnd ℂ (planeWave l x)))
      (torusBox d) volume := fun k ↦
    (by fun_prop : Continuous fun x ↦ ∑ l ∈ s, (c k * starRingEnd ℂ (c l)) *
      (planeWave k x * starRingEnd ℂ (planeWave l x))).continuousOn.integrableOn_compact
      (isCompact_torusBox d)
  have hint_sum : IntegrableOn
      (fun x ↦ ∑ k ∈ s, ∑ l ∈ s,
        (c k * starRingEnd ℂ (c l)) * (planeWave k x * starRingEnd ℂ (planeWave l x)))
      (torusBox d) volume :=
    (by fun_prop : Continuous fun x ↦ ∑ k ∈ s, ∑ l ∈ s, (c k * starRingEnd ℂ (c l)) *
      (planeWave k x * starRingEnd ℂ (planeWave l x))).continuousOn.integrableOn_compact
      (isCompact_torusBox d)
  rw [Complex.reCLM.integral_comp_comm hint_sum,
    setIntegral_finset_sum_aux s fun k _ ↦ hint_k k]
  have hinner : ∀ k ∈ s,
      (∫ x in torusBox d, ∑ l ∈ s,
          (c k * starRingEnd ℂ (c l)) * (planeWave k x * starRingEnd ℂ (planeWave l x))) =
        c k * starRingEnd ℂ (c k) * ((2 * Real.pi : ℝ) ^ d : ℂ) := by
    intro k hk
    rw [setIntegral_finset_sum_aux s fun l _ ↦ hint_kl k l]
    have hl_eval : ∀ l ∈ s,
        (∫ x in torusBox d,
            (c k * starRingEnd ℂ (c l)) * (planeWave k x * starRingEnd ℂ (planeWave l x))) =
          if k = l then c k * starRingEnd ℂ (c k) * ((2 * Real.pi : ℝ) ^ d : ℂ) else 0 := by
      intro l _
      rw [integral_const_mul, integral_torusBox_planeWave_mul_conj]
      split_ifs with hkl
      · subst hkl; rfl
      · exact mul_zero _
    rw [Finset.sum_congr rfl hl_eval, Finset.sum_ite_eq s k]
    simp [hk]
  rw [Finset.sum_congr rfl hinner, map_sum]
  have hre_term : ∀ k ∈ s,
      Complex.reCLM (c k * starRingEnd ℂ (c k) * ((2 * Real.pi : ℝ) ^ d : ℂ)) =
        (2 * Real.pi) ^ d * ‖c k‖ ^ 2 := by
    intro k _
    rw [Complex.reCLM_apply, mul_comm (c k), Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  rw [Finset.sum_congr rfl hre_term, ← Finset.mul_sum]

/-! ### 4. Aliasing Formula, Analytic Fourier Decay & Spectral $L^2$ Error Bound -/

private lemma exists_unitAddTorus_lift_of_isTwoPiPeriodic {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu_per : IsTwoPiPeriodic u) (hu_cont : Continuous u) :
    ∃ g : C(UnitAddTorus (Fin d), ℂ),
      (∀ y : Fin d → ℝ,
        g (fun i ↦ (y i : UnitAddCircle)) = u (WithLp.toLp 2 (fun i ↦ 2 * Real.pi * y i))) ∧
      (∀ m : Fin d → ℤ, UnitAddTorus.mFourierCoeff g m = torusFourierCoeff u m) := by
  let G : (Fin d → ℝ) → ℂ := fun y ↦ u (WithLp.toLp 2 (fun i ↦ 2 * Real.pi * y i))
  have hG_cont : Continuous G :=
    hu_cont.comp ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)))
  have hG_per : ∀ m : Fin d → ℤ, Function.Periodic G (fun i ↦ (m i : ℝ)) := fun m y ↦ by
    dsimp [G]
    have hadd : WithLp.toLp 2 (fun i : Fin d ↦ 2 * Real.pi * (y i + (m i : ℝ))) =
        WithLp.toLp 2 (fun i : Fin d ↦ 2 * Real.pi * y i) +
          WithLp.toLp 2 (fun i : Fin d ↦ 2 * Real.pi * (m i : ℝ)) := by
      ext i; simp [mul_add]
    rw [hadd, hu_per]
  obtain ⟨g₀, hg₀_cont, hg₀_eq⟩ := TauCeti.UnitAddTorus.exists_continuous_comp_coe_eq hG_cont hG_per
  refine ⟨⟨g₀, hg₀_cont⟩, hg₀_eq, fun m ↦ ?_⟩
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  exact integral_unitAddTorus_eq_torusBox
    (fun x ↦ u x * starRingEnd ℂ (planeWave m x))
    (fun z ↦ UnitAddTorus.mFourier (-m) z • g₀ z) fun y ↦ by
      rw [smul_eq_mul, hg₀_eq y, mFourier_coe_eq_planeWave (-m) y, planeWave_neg_eq_conj, mul_comm]

/-- Pointwise Fourier series expansion of a continuous $2\pi$-periodic function with absolutely
summable Fourier coefficients. -/
theorem hasSum_torusFourierCoeff_planeWave {d : ℕ} {u : EuclideanSpace ℝ (Fin d) → ℂ}
    (hu_per : IsTwoPiPeriodic u) (hu_cont : Continuous u)
    (hu_sum : Summable (fun m : Fin d → ℤ ↦ ‖torusFourierCoeff u m‖))
    (x : EuclideanSpace ℝ (Fin d)) :
    HasSum (fun m : Fin d → ℤ ↦ torusFourierCoeff u m * planeWave m x) (u x) := by
  obtain ⟨g, hg_eq, hg_coeff⟩ := exists_unitAddTorus_lift_of_isTwoPiPeriodic hu_per hu_cont
  have hsum_g : Summable (UnitAddTorus.mFourierCoeff g) :=
    Summable.of_norm (by simpa [hg_coeff] using hu_sum)
  let y : Fin d → ℝ := fun i ↦ x i / (2 * Real.pi)
  have hpt := UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum_g
    (fun i ↦ (y i : UnitAddCircle))
  have hx_eq : WithLp.toLp 2 (fun i : Fin d ↦ 2 * Real.pi * y i) = x := by
    ext i; simp [y, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
  rw [hg_eq y, hx_eq] at hpt
  exact hpt.congr_fun fun m ↦ by
    rw [smul_eq_mul, hg_coeff m, mFourier_coe_eq_planeWave m y, hx_eq]

/-- **Poisson aliasing identity** (`HasSum` form): for `0 < N` and a continuous $2\pi$-periodic `u`
with absolutely summable Fourier coefficients,
`HasSum (fun q ↦ torusFourierCoeff u (k + (N : ℤ) • q)) (discreteFourierCoeff N u k)`. -/
theorem hasSum_torusFourierCoeff_coset {d N : ℕ} (hN : 0 < N)
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu_per : IsTwoPiPeriodic u) (hu_cont : Continuous u)
    (hu_sum : Summable (fun m : Fin d → ℤ ↦ ‖torusFourierCoeff u m‖)) (k : Fin d → ℤ) :
    HasSum (fun q : Fin d → ℤ ↦ torusFourierCoeff u (k + (N : ℤ) • q))
      (discreteFourierCoeff N u k) := by
  have hgrid : ∀ p : Fin d → Fin N,
      HasSum (fun m : Fin d → ℤ ↦ torusFourierCoeff u m *
          (planeWave m (torusGridPoint N p) * starRingEnd ℂ (planeWave k (torusGridPoint N p))))
        (u (torusGridPoint N p) * starRingEnd ℂ (planeWave k (torusGridPoint N p))) := fun p ↦ by
    simpa [mul_assoc] using
      (hasSum_torusFourierCoeff_planeWave hu_per hu_cont hu_sum (torusGridPoint N p)).mul_right
        (starRingEnd ℂ (planeWave k (torusGridPoint N p)))
  have hfin_sum : ∀ s : Finset (Fin d → Fin N),
      HasSum (fun m : Fin d → ℤ ↦ ∑ p ∈ s, torusFourierCoeff u m *
          (planeWave m (torusGridPoint N p) * starRingEnd ℂ (planeWave k (torusGridPoint N p))))
        (∑ p ∈ s, u (torusGridPoint N p) * starRingEnd ℂ (planeWave k (torusGridPoint N p))) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp [hasSum_zero]
    | insert p s hp ih =>
      simpa [Finset.sum_insert hp] using (hgrid p).add ih
  have hsum_all : HasSum
      (fun m : Fin d → ℤ ↦ torusFourierCoeff u m * discreteTorusInner N (planeWave m) (planeWave k))
      (discreteFourierCoeff N u k) := by
    refine ((hfin_sum Finset.univ).mul_left (((N : ℂ) ^ d)⁻¹)).congr_fun fun m ↦ ?_
    simp [discreteTorusInner, Finset.mul_sum, mul_left_comm]
  let ι : (Fin d → ℤ) → (Fin d → ℤ) := fun q ↦ k + (N : ℤ) • q
  have hNZ : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hι_inj : Function.Injective ι := fun q₁ q₂ hq ↦ funext fun i ↦ by
    have hi : k i + (N : ℤ) * q₁ i = k i + (N : ℤ) * q₂ i := by
      simpa [ι, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul] using congr_fun hq i
    exact mul_left_cancel₀ hNZ (by linarith)
  have hzero_off : ∀ m ∉ Set.range ι,
      torusFourierCoeff u m * discreteTorusInner N (planeWave m) (planeWave k) = 0 := by
    intro m hm
    rw [discreteTorusInner_planeWave hN]
    split_ifs with hdvd
    · exfalso; apply hm
      refine ⟨fun i ↦ (m i - k i) / (N : ℤ), funext fun i ↦ ?_⟩
      obtain ⟨c, hc⟩ := hdvd i
      simp only [ι, Pi.add_apply, Pi.smul_apply]
      rw [zsmul_eq_mul, Int.cast_id, hc, Int.mul_ediv_cancel_left _ hNZ]
      omega
    · exact mul_zero _
  refine ((hι_inj.hasSum_iff hzero_off).mpr hsum_all).congr_fun fun q ↦ ?_
  simp only [Function.comp_apply, ι, discreteTorusInner_planeWave hN]
  have hdvd : ∀ i : Fin d, (N : ℤ) ∣ ((k + (N : ℤ) • q) i - k i) := fun i ↦
    ⟨q i, by simp [Pi.add_apply, zsmul_eq_mul]⟩
  rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hdvd).elim, mul_one]

/-- **Poisson aliasing identity** (`tsum` form): for `0 < N` and a continuous $2\pi$-periodic `u`
with absolutely summable Fourier coefficients,
`discreteFourierCoeff N u k = ∑' q : Fin d → ℤ, torusFourierCoeff u (k + (N : ℤ) • q)`. -/
theorem discreteFourierCoeff_eq_tsum_torusFourierCoeff {d N : ℕ} (hN : 0 < N)
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu_per : IsTwoPiPeriodic u) (hu_cont : Continuous u)
    (hu_sum : Summable (fun m : Fin d → ℤ ↦ ‖torusFourierCoeff u m‖)) (k : Fin d → ℤ) :
    discreteFourierCoeff N u k = ∑' q : Fin d → ℤ, torusFourierCoeff u (k + (N : ℤ) • q) :=
  (hasSum_torusFourierCoeff_coset hN hu_per hu_cont hu_sum k).tsum_eq.symm

/-- **Uniform aliasing error bound**: for `0 < N` and a continuous $2\pi$-periodic `u` with
absolutely summable Fourier coefficients, the pointwise interpolation error is at most twice the
exterior Fourier $\ell^1$ tail outside `freqBox d N`. -/
theorem norm_trigonometricInterpolant_sub_le_two_tsum {d N : ℕ} (hN : 0 < N)
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu_per : IsTwoPiPeriodic u) (hu_cont : Continuous u)
    (hu_sum : Summable (fun m : Fin d → ℤ ↦ ‖torusFourierCoeff u m‖))
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖trigonometricInterpolant N u x - u x‖ ≤
      2 * ∑' m : {m : Fin d → ℤ // m ∉ freqBox d N}, ‖torusFourierCoeff u m.val‖ := by
  have hsum_wx : Summable (fun m : Fin d → ℤ ↦ torusFourierCoeff u m * planeWave m x) :=
    Summable.of_norm (by simpa [norm_planeWave] using hu_sum)
  have hu_split : u x =
      (∑ k ∈ freqBox d N, torusFourierCoeff u k * planeWave k x) +
        ∑' m : {m : Fin d →
            ℤ // m ∉ freqBox d N}, torusFourierCoeff u m.val * planeWave m.val x := by
    rw [← (hasSum_torusFourierCoeff_planeWave hu_per hu_cont hu_sum x).tsum_eq]
    exact (hsum_wx.sum_add_tsum_compl (s := freqBox d N)).symm
  have hdiff : trigonometricInterpolant N u x - u x =
      (∑ k ∈ freqBox d N, (discreteFourierCoeff N u k - torusFourierCoeff u k) * planeWave k x) -
        ∑' m : {m : Fin d →
            ℤ // m ∉ freqBox d N}, torusFourierCoeff u m.val * planeWave m.val x := by
    rw [trigonometricInterpolant, hu_split]; simp only [sub_mul, Finset.sum_sub_distrib]; abel
  have htail_sum : Summable (fun m : {m : Fin d → ℤ // m ∉ freqBox d N} ↦
      ‖torusFourierCoeff u m.val‖) := hu_sum.subtype _
  have htail_le : ‖∑' m : {m : Fin d → ℤ // m ∉ freqBox d N},
        torusFourierCoeff u m.val * planeWave m.val x‖ ≤
      ∑' m : {m : Fin d → ℤ // m ∉ freqBox d N}, ‖torusFourierCoeff u m.val‖ :=
    (norm_tsum_le_tsum_norm (by simpa [norm_planeWave] using htail_sum)).trans_eq
      (by simp [norm_planeWave])
  have halias_le : ‖∑ k ∈ freqBox d N,
        (discreteFourierCoeff N u k - torusFourierCoeff u k) * planeWave k x‖ ≤
      ∑' m : {m : Fin d → ℤ // m ∉ freqBox d N}, ‖torusFourierCoeff u m.val‖ := by
    have hNZ : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hk_bound : ∀ k : ↥(freqBox d N),
        ‖discreteFourierCoeff N u k.val - torusFourierCoeff u k.val‖ ≤
          ∑' q : {q : Fin d → ℤ // q ≠ 0}, ‖torusFourierCoeff u (k.val + (N : ℤ) • q.val)‖ := by
      intro k
      have hinj_k : Function.Injective (fun q : Fin d → ℤ ↦ k.val + (N : ℤ) • q) :=
        fun q₁ q₂ hq ↦ funext fun i ↦ by
          have hi : k.val i + (N : ℤ) * q₁ i = k.val i + (N : ℤ) * q₂ i := by
            simpa [Pi.add_apply, Pi.smul_apply, zsmul_eq_mul] using congr_fun hq i
          exact mul_left_cancel₀ hNZ (by linarith)
      have hsum_q_norm : Summable (fun q : Fin d →
          ℤ ↦ ‖torusFourierCoeff u (k.val + (N : ℤ) • q)‖) :=
        hu_sum.comp_injective hinj_k
      have hsum_q : Summable (fun q : Fin d → ℤ ↦ torusFourierCoeff u (k.val + (N : ℤ) • q)) :=
        hsum_q_norm.of_norm
      have hsplit_q := hsum_q.sum_add_tsum_compl (s := ({0} : Finset (Fin d → ℤ)))
      simp only [Finset.sum_singleton, smul_zero, add_zero] at hsplit_q
      let eqv0 : {q : Fin d → ℤ // q ∉ ({0} : Finset (Fin d → ℤ))} ≃ {q : Fin d → ℤ // q ≠ 0} :=
        Equiv.subtypeEquivRight fun q ↦ Finset.mem_singleton.not
      have hsub_eq : discreteFourierCoeff N u k.val - torusFourierCoeff u k.val =
          ∑' q : {q : Fin d → ℤ // q ≠ 0}, torusFourierCoeff u (k.val + (N : ℤ) • q.val) := by
        rw [discreteFourierCoeff_eq_tsum_torusFourierCoeff hN hu_per hu_cont hu_sum k.val,
          ← hsplit_q, add_sub_cancel_left]
        exact eqv0.tsum_eq (fun q ↦ torusFourierCoeff u (k.val + (N : ℤ) • q.val))
      rw [hsub_eq]
      exact norm_tsum_le_tsum_norm (hsum_q_norm.subtype _)
    have hprod_sum : Summable (fun p : ↥(freqBox d N) × {q : Fin d → ℤ // q ≠ 0} ↦
        ‖torusFourierCoeff u (p.1.val + (N : ℤ) • p.2.val)‖) :=
      (exteriorCosetEquiv hN).summable_iff.mpr htail_sum
    have hprod_eq : ∑' p : ↥(freqBox d N) × {q : Fin d → ℤ // q ≠ 0},
          ‖torusFourierCoeff u (p.1.val + (N : ℤ) • p.2.val)‖ =
        ∑ k : ↥(freqBox d N),
          ∑' q : {q : Fin d → ℤ // q ≠ 0}, ‖torusFourierCoeff u (k.val + (N : ℤ) • q.val)‖ := by
      rw [hprod_sum.tsum_prod' fun k ↦ hprod_sum.comp_injective (Prod.mk_right_injective k),
        tsum_fintype]
    calc ‖∑ k ∈ freqBox d N, (discreteFourierCoeff N u k - torusFourierCoeff u k) * planeWave k x‖
        ≤ ∑ k ∈ freqBox d N,
            ‖(discreteFourierCoeff N u k - torusFourierCoeff u k) * planeWave k x‖ :=
          norm_sum_le _ _
      _ = ∑ k : ↥(freqBox d N), ‖discreteFourierCoeff N u k.val - torusFourierCoeff u k.val‖ := by
          rw [← Finset.sum_attach]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul, norm_planeWave, mul_one]
      _ ≤ ∑ k : ↥(freqBox d N),
            ∑' q : {q : Fin d → ℤ // q ≠ 0}, ‖torusFourierCoeff u (k.val + (N : ℤ) • q.val)‖ :=
          Finset.sum_le_sum fun k _ ↦ hk_bound k
      _ = ∑' m : {m : Fin d → ℤ // m ∉ freqBox d N}, ‖torusFourierCoeff u m.val‖ := by
          rw [← hprod_eq]
          exact (exteriorCosetEquiv hN).tsum_eq (fun m ↦ ‖torusFourierCoeff u m.val‖)
  rw [hdiff]
  calc ‖(∑ k ∈ freqBox d N, (discreteFourierCoeff N u k - torusFourierCoeff u k) * planeWave k x) -
          ∑' m : {m : Fin d → ℤ // m ∉ freqBox d N}, torusFourierCoeff u m.val * planeWave m.val x‖
      ≤ ‖∑ k ∈ freqBox d N, (discreteFourierCoeff N u k - torusFourierCoeff u k) * planeWave k x‖ +
          ‖∑' m : {m : Fin d →
              ℤ // m ∉ freqBox d N}, torusFourierCoeff u m.val * planeWave m.val x‖ :=
        norm_sub_le _ _
    _ ≤ (∑' m : {m : Fin d → ℤ // m ∉ freqBox d N}, ‖torusFourierCoeff u m.val‖) +
          ∑' m : {m : Fin d → ℤ // m ∉ freqBox d N}, ‖torusFourierCoeff u m.val‖ :=
        add_le_add halias_le htail_le
    _ = 2 * ∑' m : {m : Fin d → ℤ // m ∉ freqBox d N}, ‖torusFourierCoeff u m.val‖ := by ring

private lemma sqrt_setIntegral_norm_sq_le {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℂ}
    (hg : Continuous g) {B : ℝ} (hB : 0 ≤ B) (hpt : ∀ x ∈ torusBox d, ‖g x‖ ≤ B) :
    Real.sqrt (∫ x in torusBox d, ‖g x‖ ^ 2) ≤ (2 * Real.pi) ^ ((d : ℝ) / 2) * B := by
  have hint : IntegrableOn (fun x ↦ ‖g x‖ ^ 2) (torusBox d) volume :=
    (hg.norm.pow 2).continuousOn.integrableOn_compact (isCompact_torusBox d)
  have hint_const : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦ B ^ 2) (torusBox d) volume :=
    continuousOn_const.integrableOn_compact (isCompact_torusBox d)
  have hint_le : ∫ x in torusBox d, ‖g x‖ ^ 2 ≤ (2 * Real.pi) ^ d * B ^ 2 := by
    calc ∫ x in torusBox d, ‖g x‖ ^ 2
        ≤ ∫ _x in torusBox d, B ^ 2 := setIntegral_mono_on hint hint_const
            (measurableSet_torusBox d) fun x hx ↦ pow_le_pow_left₀ (norm_nonneg _) (hpt x hx) 2
      _ = (2 * Real.pi) ^ d * B ^ 2 := by rw [setIntegral_const, smul_eq_mul, volume_real_torusBox]
  have h2pi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  calc Real.sqrt (∫ x in torusBox d, ‖g x‖ ^ 2)
      ≤ Real.sqrt ((2 * Real.pi) ^ d * B ^ 2) := Real.sqrt_le_sqrt hint_le
    _ = Real.sqrt ((2 * Real.pi) ^ d) * Real.sqrt (B ^ 2) :=
        Real.sqrt_mul (pow_nonneg h2pi_nonneg d) (B ^ 2)
    _ = (2 * Real.pi) ^ ((d : ℝ) / 2) * B := by
        rw [Real.sqrt_sq hB, Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 * Real.pi) d,
          ← Real.rpow_mul h2pi_nonneg]
        congr 2; ring

/-- **$L^2(\Omega_d)$ aliasing error bound**: for `0 < N` and a continuous $2\pi$-periodic `u`
with absolutely summable Fourier coefficients,
`√(∫_{torusBox d} ‖I_N u(x) - u(x)‖²) ≤ 2 * (2π)^{d/2} * ∑'_{m ∉ freqBox d N} ‖û(m)‖`. -/
theorem l2Error_trigonometricInterpolant_le_two_tsum {d N : ℕ} (hN : 0 < N)
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu_per : IsTwoPiPeriodic u) (hu_cont : Continuous u)
    (hu_sum : Summable (fun m : Fin d → ℤ ↦ ‖torusFourierCoeff u m‖)) :
    Real.sqrt (∫ x in torusBox d, ‖trigonometricInterpolant N u x - u x‖ ^ 2) ≤
      2 * (2 * Real.pi) ^ ((d : ℝ) / 2) *
        ∑' m : {m : Fin d → ℤ // m ∉ freqBox d N}, ‖torusFourierCoeff u m.val‖ := by
  have hp_cont := @continuous_planeWave d
  have hinterp_cont : Continuous (trigonometricInterpolant N u) := by
    unfold trigonometricInterpolant; fun_prop
  refine (sqrt_setIntegral_norm_sq_le (hinterp_cont.sub hu_cont)
    (mul_nonneg zero_le_two (tsum_nonneg fun _ ↦ norm_nonneg _)) fun x _ ↦
      norm_trigonometricInterpolant_sub_le_two_tsum hN hu_per hu_cont hu_sum x).trans_eq (by ring)

/-! ### Exponential Fourier Decay and Spectral Convergence for Periodic Analytic Functions -/

private lemma summable_exp_neg_l1Norm {d : ℕ} {α : ℝ} (hα : 0 < α) :
    Summable (fun m : Fin d → ℤ ↦ Real.exp (-α * ∑ i : Fin d, |(m i : ℝ)|)) := by
  let r : ℝ := Real.exp (-α)
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1d : Summable (fun z : ℤ ↦ r ^ z.natAbs) := by
    refine Summable.of_nat_of_neg_add_one (by simpa using summable_geometric_of_lt_one hr0 hr1) ?_
    have : (fun n : ℕ ↦ r ^ (-(n + 1 : ℤ)).natAbs) = fun n : ℕ ↦ r * r ^ n := by
      ext n
      have hna : (-(n + 1 : ℤ)).natAbs = n + 1 := by omega
      rw [hna, pow_succ']
    rw [this]
    exact (summable_geometric_of_lt_one hr0 hr1).mul_left r
  have hprod : ∀ n : ℕ, Summable (fun m : Fin n → ℤ ↦ ∏ i : Fin n, r ^ (m i).natAbs) := by
    intro n
    induction n with
    | zero => exact Summable.of_finite
    | succ n ih =>
      have hp : Summable
          (fun p : ℤ × (Fin n → ℤ) ↦ r ^ p.1.natAbs * ∏ i : Fin n, r ^ (p.2 i).natAbs) :=
        Summable.mul_of_nonneg h1d ih (fun _ ↦ pow_nonneg hr0 _)
          (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ pow_nonneg hr0 _)
      let e : ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ) :=
        { toFun := fun p ↦ Fin.cons p.1 p.2
          invFun := fun m ↦ (m 0, Fin.tail m)
          left_inv := fun p ↦ by simp
          right_inv := fun m ↦ Fin.cons_self_tail m }
      exact e.summable_iff.mp (hp.congr fun p ↦ by simp [e, Fin.prod_univ_succ])
  refine (hprod d).congr fun m ↦ ?_
  rw [Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have habs : |(m i : ℝ)| = ((m i).natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [habs, ← Real.exp_natCast_mul]; congr 1; ring

/-- **Exponential Fourier decay** for $2\pi$-periodic real-analytic functions on
`EuclideanSpace ℝ (Fin d)`. -/
theorem exists_torusFourierCoeff_exp_decay_of_analytic {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu_per : IsTwoPiPeriodic u)
    (hu_ana : AnalyticOnNhd ℝ u Set.univ) :
    ∃ M > 0, ∃ σ > 0, ∀ m : Fin d → ℤ,
      ‖torusFourierCoeff u m‖ ≤ M * Real.exp (-σ * ∑ i : Fin d, |(m i : ℝ)|) := by
  have hloc : ∀ x : EuclideanSpace ℝ (Fin d),
      ∃ r₀ > 0, ∃ C ≥ 0, ∃ B ≥ 1, ∀ k : ℕ, ∀ y ∈ ball x r₀,
        ‖iteratedFDeriv ℝ k u y‖ ≤ C * B ^ k * (k.factorial : ℝ) :=
    fun x ↦ TauCeti.PDE.exists_norm_iteratedFDeriv_le_factorial_of_analyticAt
      (hu_ana x (Set.mem_univ x))
  choose r₀ hr₀ C₀ hC₀ B₀ hB₀ hball using hloc
  obtain ⟨s, hs_cov⟩ := (isCompact_torusBox d).elim_finite_subcover (fun x ↦ ball x (r₀ x))
    (fun x ↦ isOpen_ball) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, mem_ball_self (hr₀ x)⟩)
  let M₀ : ℝ := 1 + ∑ x ∈ s, C₀ x
  let R : ℝ := 1 + ∑ x ∈ s, B₀ x
  have hM₀_pos : 0 < M₀ := by linarith [Finset.sum_nonneg fun x (_ : x ∈ s) ↦ hC₀ x]
  have hR_ge : 1 ≤ R := by
    linarith [Finset.sum_nonneg fun x (_ : x ∈ s) ↦ le_trans zero_le_one (hB₀ x)]
  have hbox_bound : ∀ k : ℕ, ∀ x ∈ torusBox d,
      ‖iteratedFDeriv ℝ k u x‖ ≤ M₀ * R ^ k * (k.factorial : ℝ) := by
    intro k x hx
    have hx_mem := hs_cov hx
    simp only [Set.mem_iUnion, exists_prop] at hx_mem
    obtain ⟨z, hz_s, hxz⟩ := hx_mem
    have hCz : C₀ z ≤ M₀ := by linarith [Finset.single_le_sum (fun w _ ↦ hC₀ w) hz_s]
    have hBz : B₀ z ≤ R := by
      linarith [Finset.single_le_sum (fun w _ ↦ le_trans zero_le_one (hB₀ w)) hz_s]
    refine (hball z k x hxz).trans ?_
    have := hC₀ z; have := le_trans zero_le_one (hB₀ z); gcongr
  have huniv_bound : ∀ k : ℕ, ∀ x : EuclideanSpace ℝ (Fin d),
      ‖iteratedFDeriv ℝ k u x‖ ≤ M₀ * R ^ k * (k.factorial : ℝ) := by
    intro k x
    let m : Fin d → ℤ := fun i ↦ -⌊x i / (2 * Real.pi)⌋
    let x' : EuclideanSpace ℝ (Fin d) := x + WithLp.toLp 2 (fun i ↦ 2 * Real.pi * (m i : ℝ))
    have hx'_mem : x' ∈ torusBox d := fun i ↦ by
      simp only [x', m, PiLp.add_apply, Int.cast_neg, mul_neg, Set.mem_Icc]
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      have h1 : (⌊x i / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) ≤ x i :=
        (le_div_iff₀ h2pi).mp (Int.floor_le _)
      have h2 : x i < ((⌊x i / (2 * Real.pi)⌋ : ℝ) + 1) * (2 * Real.pi) :=
        (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
      constructor <;> linarith
    rw [← IsTwoPiPeriodic.iteratedFDeriv hu_per k x m]
    exact hbox_bound k x' hx'_mem
  let L : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (2 * Real.pi) • (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap
  have hL_apply : ∀ y : Fin d → ℝ, L y = WithLp.toLp 2 (fun i ↦ 2 * Real.pi * y i) := by
    intro y; ext i; simp [L]
  have hu_smooth : ContDiff ℝ ∞ u := hu_ana.contDiff
  obtain ⟨g, hg_eq, hg_coeff⟩ :=
    exists_unitAddTorus_lift_of_isTwoPiPeriodic hu_per hu_smooth.continuous
  have hg_lift_eq : (fun y : Fin d → ℝ ↦ g (fun i ↦ (y i : UnitAddCircle))) = u ∘ L := by
    ext y; simp [hg_eq y, hL_apply y]
  have hg_smooth : ContDiff ℝ ∞ (fun y : Fin d → ℝ ↦ g (fun i ↦ (y i : UnitAddCircle))) := by
    rw [hg_lift_eq]; exact hu_smooth.comp L.contDiff
  let A : ℝ := max 1 (R * (‖L‖ + 1) / (2 * Real.pi))
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdecay_k : ∀ (k : ℕ) (m : Fin d → ℤ),
      ‖m‖ ^ k * ‖torusFourierCoeff u m‖ ≤ M₀ * A ^ k * (k.factorial : ℝ) := by
    intro k m
    have hgk : ContDiff ℝ k (fun y : Fin d → ℝ ↦ g (fun i ↦ (y i : UnitAddCircle))) :=
      hg_smooth.of_le (mod_cast le_top)
    have hderiv_G : ∀ y : Fin d → ℝ,
        ‖iteratedFDeriv ℝ k (fun y : Fin d → ℝ ↦ g (fun i ↦ (y i : UnitAddCircle))) y‖ ≤
          M₀ * (2 * Real.pi * A) ^ k * (k.factorial : ℝ) := by
      intro y; rw [hg_lift_eq]
      have hRL_le : R * ‖L‖ ≤ 2 * Real.pi * A := by
        have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.pi)).mp
          (le_max_right 1 (R * (‖L‖ + 1) / (2 * Real.pi)))
        change R * (‖L‖ + 1) ≤ A * (2 * Real.pi) at h1
        nlinarith [le_trans zero_le_one hR_ge]
      calc ‖iteratedFDeriv ℝ k (u ∘ L) y‖
          ≤ ‖iteratedFDeriv ℝ k u (L y)‖ * ‖L‖ ^ k :=
            L.norm_iteratedFDeriv_comp_right_le hu_smooth y (mod_cast le_top)
        _ ≤ (M₀ * R ^ k * (k.factorial : ℝ)) * ‖L‖ ^ k := by gcongr; exact huniv_bound k (L y)
        _ = M₀ * (R * ‖L‖) ^ k * (k.factorial : ℝ) := by rw [mul_pow]; ring
        _ ≤ M₀ * (2 * Real.pi * A) ^ k * (k.factorial : ℝ) := by
            have : 0 ≤ R * ‖L‖ := mul_nonneg (le_trans zero_le_one hR_ge) (norm_nonneg _)
            gcongr
    have hpow := TauCeti.UnitAddTorus.pow_mul_norm_mFourierCoeff_le hgk hderiv_G m
    rw [hg_coeff m] at hpow
    have h1 : (2 * Real.pi * ‖m‖) ^ k * ‖torusFourierCoeff u m‖ =
        (2 * Real.pi) ^ k * (‖m‖ ^ k * ‖torusFourierCoeff u m‖) := by rw [mul_pow]; ring
    have h2 : M₀ * (2 * Real.pi * A) ^ k * (k.factorial : ℝ) =
        (2 * Real.pi) ^ k * (M₀ * A ^ k * (k.factorial : ℝ)) := by rw [mul_pow]; ring
    rw [h1, h2] at hpow
    exact le_of_mul_le_mul_left hpow (by positivity)
  let d' : ℝ := (max d 1 : ℕ)
  have hd'_pos : 0 < d' := by
    dsimp [d']; exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right d 1)
  refine ⟨M₀ * Real.exp (1 / 2), by positivity, 1 / (4 * A * d'), by positivity, fun m ↦ ?_⟩
  let k : ℕ := ⌊‖m‖ / (2 * A)⌋₊
  have hhalf_exp : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hm_sup : ‖torusFourierCoeff u m‖ ≤ M₀ * Real.exp (1 / 2 - ‖m‖ / (4 * A)) := by
    have hk_gt : ‖m‖ / (2 * A) - 1 < (k : ℝ) := by
      simpa [k] using Nat.sub_one_lt_floor (‖m‖ / (2 * A))
    have hquarter : ‖m‖ / (4 * A) = (‖m‖ / (2 * A)) / 2 := by ring
    have hexp_le : -(k : ℝ) / 2 ≤ 1 / 2 - ‖m‖ / (4 * A) := by linarith
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · have h0 := hdecay_k 0 m
      simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, mul_one] at h0
      have hk0R : (k : ℝ) = 0 := by simp [hk0]
      calc ‖torusFourierCoeff u m‖ ≤ M₀ * 1 := by linarith
        _ ≤ M₀ * Real.exp (1 / 2 - ‖m‖ / (4 * A)) := by
            gcongr; exact Real.one_le_exp (by linarith)
    · have hk_le : (k : ℝ) ≤ ‖m‖ / (2 * A) := Nat.floor_le (by positivity)
      have hm_pos : 0 < ‖m‖ := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
        have h2A := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * A)).mp (hk1.trans hk_le)
        linarith
      have hBk : A * (k : ℝ) / ‖m‖ ≤ 1 / 2 := by
        rw [div_le_iff₀ hm_pos]
        linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * A)).mp hk_le]
      have hfac_pow : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
      have hdiv : ‖torusFourierCoeff u m‖ ≤ M₀ * (A * (k : ℝ) / ‖m‖) ^ k := by
        rw [div_pow, mul_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hm_pos k),
          mul_comm _ (‖m‖ ^ k), ← mul_assoc M₀]
        exact (hdecay_k k m).trans (by gcongr)
      calc ‖torusFourierCoeff u m‖ ≤ M₀ * (A * (k : ℝ) / ‖m‖) ^ k := hdiv
        _ ≤ M₀ * (1 / 2 : ℝ) ^ k := by
            have : 0 ≤ A * (k : ℝ) / ‖m‖ := by positivity
            gcongr
        _ ≤ M₀ * (Real.exp (-(1 / 2 : ℝ))) ^ k := by gcongr
        _ = M₀ * Real.exp (-(k : ℝ) / 2) := by rw [← Real.exp_natCast_mul]; congr 2; ring
        _ ≤ M₀ * Real.exp (1 / 2 - ‖m‖ / (4 * A)) := by gcongr
  have hl1_le : ∑ i : Fin d, |(m i : ℝ)| ≤ d' * ‖m‖ := by
    calc ∑ i : Fin d, |(m i : ℝ)|
        ≤ ∑ _i : Fin d, ‖m‖ := Finset.sum_le_sum fun i _ ↦ by
            simpa [Int.norm_eq_abs] using norm_le_pi_norm m i
      _ = (d : ℝ) * ‖m‖ := by simp
      _ ≤ d' * ‖m‖ := by gcongr; dsimp [d']; exact_mod_cast le_max_left d 1
  have harg_le : 1 / 2 - ‖m‖ / (4 * A) ≤
      1 / 2 + -(1 / (4 * A * d')) * ∑ i : Fin d, |(m i : ℝ)| := by
    have hdiv_le : (1 / (4 * A * d')) * ∑ i : Fin d, |(m i : ℝ)| ≤ ‖m‖ / (4 * A) := by
      calc (1 / (4 * A * d')) * ∑ i : Fin d, |(m i : ℝ)|
          ≤ (1 / (4 * A * d')) * (d' * ‖m‖) := by gcongr
        _ = ‖m‖ / (4 * A) := by field_simp [hA_pos.ne', hd'_pos.ne']
    linarith
  calc ‖torusFourierCoeff u m‖
      ≤ M₀ * Real.exp (1 / 2 - ‖m‖ / (4 * A)) := hm_sup
    _ ≤ M₀ * Real.exp (1 / 2 + -(1 / (4 * A * d')) * ∑ i : Fin d, |(m i : ℝ)|) := by gcongr
    _ = M₀ * Real.exp (1 / 2) *
          Real.exp (-(1 / (4 * A * d')) * ∑ i : Fin d, |(m i : ℝ)|) := by
        rw [Real.exp_add]; ring

/-- The Fourier coefficients of a $2\pi$-periodic real-analytic function are absolutely summable. -/
theorem summable_norm_torusFourierCoeff_of_analytic {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu_per : IsTwoPiPeriodic u)
    (hu_ana : AnalyticOnNhd ℝ u Set.univ) :
    Summable (fun m : Fin d → ℤ ↦ ‖torusFourierCoeff u m‖) := by
  obtain ⟨M, _, σ, hσ, hbound⟩ := exists_torusFourierCoeff_exp_decay_of_analytic hu_per hu_ana
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
    ((summable_exp_neg_l1Norm hσ).mul_left M)

/-- **Uniform exponential spectral convergence** of `trigonometricInterpolant N u` for
$2\pi$-periodic real-analytic functions. -/
theorem exists_sup_trigonometricInterpolant_exp_bound {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu_per : IsTwoPiPeriodic u)
    (hu_ana : AnalyticOnNhd ℝ u Set.univ) :
    ∃ Cu > 0, ∃ c > 0, ∀ N : ℕ, 0 < N → ∀ x : EuclideanSpace ℝ (Fin d),
      ‖trigonometricInterpolant N u x - u x‖ ≤ Cu * Real.exp (-c * (N : ℝ)) := by
  obtain ⟨M, hM, σ, hσ, hdecay⟩ := exists_torusFourierCoeff_exp_decay_of_analytic hu_per hu_ana
  have hu_cont : Continuous u := (hu_ana.contDiff : ContDiff ℝ ∞ u).continuous
  have hu_sum : Summable (fun m : Fin d → ℤ ↦ ‖torusFourierCoeff u m‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdecay
      ((summable_exp_neg_l1Norm hσ).mul_left M)
  let g : (Fin d → ℤ) → ℝ := fun m ↦ Real.exp (-(σ / 2) * ∑ i : Fin d, |(m i : ℝ)|)
  have hg_sum : Summable g := summable_exp_neg_l1Norm (half_pos hσ)
  let S : ℝ := ∑' m : Fin d → ℤ, g m
  have hS_pos : 0 < S := by
    have h0_le : g 0 ≤ S := hg_sum.le_tsum 0 (fun _ _ ↦ (Real.exp_pos _).le)
    have hg0 : g 0 = 1 := by simp [g]
    linarith
  refine ⟨2 * M * S, by positivity, σ / 4, by positivity, fun N hN x ↦ ?_⟩
  have htail : ∑' m : {m : Fin d → ℤ // m ∉ freqBox d N}, ‖torusFourierCoeff u m.val‖ ≤
      M * S * Real.exp (-(σ / 4) * (N : ℝ)) := by
    have hterm : ∀ m : {m : Fin d → ℤ // m ∉ freqBox d N},
        ‖torusFourierCoeff u m.val‖ ≤ (M * Real.exp (-(σ / 4) * (N : ℝ))) * g m.val := fun m ↦ by
      have hl1 := l1Norm_ge_half_of_not_mem_freqBox m.property
      calc ‖torusFourierCoeff u m.val‖
          ≤ M * Real.exp (-σ * ∑ i : Fin d, |(m.val i : ℝ)|) := hdecay m.val
        _ ≤ M * Real.exp (-(σ / 4) * (N : ℝ) + -(σ / 2) * ∑ i : Fin d, |(m.val i : ℝ)|) := by
            gcongr; nlinarith
        _ = (M * Real.exp (-(σ / 4) * (N : ℝ))) * g m.val := by
            rw [Real.exp_add]; dsimp [g]; ring
    have hg_sub_le : (∑' m : {m : Fin d → ℤ // m ∉ freqBox d N}, g m.val) ≤ S :=
      tsum_comp_le_tsum_of_inj hg_sum (fun _ ↦ (Real.exp_pos _).le) Subtype.val_injective
    calc ∑' m : {m : Fin d → ℤ // m ∉ freqBox d N}, ‖torusFourierCoeff u m.val‖
        ≤ ∑' m : {m : Fin d → ℤ // m ∉ freqBox d N},
            (M * Real.exp (-(σ / 4) * (N : ℝ))) * g m.val :=
          (hu_sum.subtype _).tsum_le_tsum hterm ((hg_sum.subtype _).mul_left _)
      _ = (M * Real.exp (-(σ / 4) * (N : ℝ))) *
            ∑' m : {m : Fin d → ℤ // m ∉ freqBox d N}, g m.val := tsum_mul_left
      _ ≤ (M * Real.exp (-(σ / 4) * (N : ℝ))) * S := by gcongr
      _ = M * S * Real.exp (-(σ / 4) * (N : ℝ)) := by ring
  calc ‖trigonometricInterpolant N u x - u x‖
      ≤ 2 * ∑' m : {m : Fin d → ℤ // m ∉ freqBox d N}, ‖torusFourierCoeff u m.val‖ :=
        norm_trigonometricInterpolant_sub_le_two_tsum hN hu_per hu_cont hu_sum x
    _ ≤ 2 * (M * S * Real.exp (-(σ / 4) * (N : ℝ))) := by gcongr
    _ = 2 * M * S * Real.exp (-(σ / 4) * (N : ℝ)) := by ring

/-- **Exponential $L^2(\Omega_d)$ spectral convergence** of `trigonometricInterpolant N u` for
$2\pi$-periodic real-analytic functions. -/
theorem exists_l2_trigonometricInterpolant_exp_bound {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d) → ℂ} (hu_per : IsTwoPiPeriodic u)
    (hu_ana : AnalyticOnNhd ℝ u Set.univ) :
    ∃ Cs > 0, ∃ c > 0, ∀ N : ℕ, 0 < N →
      Real.sqrt (∫ x in torusBox d, ‖trigonometricInterpolant N u x - u x‖ ^ 2) ≤
        Cs * Real.exp (-c * (N : ℝ)) := by
  obtain ⟨Cu, hCu, c, hc, hsup⟩ := exists_sup_trigonometricInterpolant_exp_bound hu_per hu_ana
  have hu_cont : Continuous u := (hu_ana.contDiff : ContDiff ℝ ∞ u).continuous
  have hp_cont := @continuous_planeWave d
  refine ⟨(2 * Real.pi) ^ ((d : ℝ) / 2) * Cu, by positivity, c, hc, fun N hN ↦ ?_⟩
  have hinterp_cont : Continuous (trigonometricInterpolant N u) := by
    unfold trigonometricInterpolant; fun_prop
  exact (sqrt_setIntegral_norm_sq_le (hinterp_cont.sub hu_cont) (by positivity)
    fun x _ ↦ hsup N hN x).trans_eq (by ring)

/-- **Nyquist aliasing sharpness witness**: for `Even N`, `0 < N`, and `0 < d`, the positive
Nyquist mode `m = Pi.single ⟨0, hd⟩ ((N : ℤ) / 2)` lies outside `freqBox d N`, aliases on the
$N^d$-point grid to `planeWave (Pi.single ⟨0, hd⟩ (-((N : ℤ) / 2)))`, and incurs exact positive
$L^2(\Omega_d)$ error `√2 * (2π)^{d/2} > 0`. -/
theorem trigonometricInterpolant_nyquist_alias {d N : ℕ} (hNeven : Even N) (hNpos : 0 < N)
    (hd : 0 < d) :
    let i₀ : Fin d := ⟨0, hd⟩
    let m : Fin d → ℤ := Pi.single i₀ ((N : ℤ) / 2)
    let mAlias : Fin d → ℤ := Pi.single i₀ (-((N : ℤ) / 2))
    m ∉ freqBox d N ∧
      trigonometricInterpolant N (planeWave m) = planeWave mAlias ∧
      Real.sqrt (∫ x in torusBox d,
          ‖trigonometricInterpolant N (planeWave m) x - planeWave m x‖ ^ 2) =
        Real.sqrt 2 * (2 * Real.pi) ^ ((d : ℝ) / 2) ∧
      0 < Real.sqrt 2 * (2 * Real.pi) ^ ((d : ℝ) / 2) := by
  classical
  intro i₀ m mAlias
  obtain ⟨r, hr⟩ := hNeven
  have hr_pos : 0 < r := by omega
  have hN_div : ((N : ℤ) / 2) = (r : ℤ) := by omega
  have hm_not_mem : m ∉ freqBox d N := by
    rw [mem_freqBox_iff_of_even ⟨r, hr⟩]
    intro hall; have h0 := (hall i₀).2; simp [m, hN_div] at h0
  have hmAlias_mem : mAlias ∈ freqBox d N := by
    rw [mem_freqBox_iff_of_even ⟨r, hr⟩]; intro i
    by_cases hi : i = i₀
    · subst hi; simp only [mAlias, Pi.single_eq_same, hN_div]; omega
    · simp only [mAlias, Pi.single_eq_of_ne hi, hN_div]; omega
  have hgrid_eq : ∀ p : Fin d → Fin N,
      planeWave m (torusGridPoint N p) = planeWave mAlias (torusGridPoint N p) := by
    intro p
    rw [planeWave, planeWave]
    have hdiff : Complex.I * ((∑ i : Fin d, (m i : ℝ) * torusGridPoint N p i : ℝ) : ℂ) =
        Complex.I * ((∑ i : Fin d, (mAlias i : ℝ) * torusGridPoint N p i : ℝ) : ℂ) +
          ((p i₀ : ℕ) : ℤ) * (2 * Real.pi * Complex.I) := by
      have hsum_m : ∑ i : Fin d, (m i : ℝ) * torusGridPoint N p i =
          ((r : ℤ) : ℝ) * ((2 * Real.pi / (N : ℝ)) * ((p i₀ : ℕ) : ℝ)) := by
        rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [m, hj]) (by simp)]
        simp [m, hN_div]
      have hsum_alias : ∑ i : Fin d, (mAlias i : ℝ) * torusGridPoint N p i =
          (-(r : ℤ) : ℝ) * ((2 * Real.pi / (N : ℝ)) * ((p i₀ : ℕ) : ℝ)) := by
        rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by simp [mAlias, hj]) (by simp)]
        simp [mAlias, hN_div]
      rw [hsum_m, hsum_alias]
      have hN2r : (N : ℂ) = 2 * (r : ℂ) := by
        have : N = 2 * r := by omega
        exact_mod_cast this
      push_cast; rw [hN2r]
      field_simp [show (r : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hr_pos.ne']
      ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hinterp_eq : trigonometricInterpolant N (planeWave m) = planeWave mAlias := by
    have hcoeff_eq : ∀ k : Fin d → ℤ,
        discreteFourierCoeff N (planeWave m) k = discreteFourierCoeff N (planeWave mAlias) k :=
      fun k ↦ by simp [discreteFourierCoeff, discreteTorusInner, hgrid_eq]
    calc trigonometricInterpolant N (planeWave m)
        = trigonometricInterpolant N (planeWave mAlias) := by
            ext x; simp [trigonometricInterpolant, hcoeff_eq]
      _ = planeWave mAlias := trigonometricInterpolant_planeWave hNpos hmAlias_mem
  have hne : mAlias ≠ m := by
    intro heq
    have hi := congr_fun heq i₀
    simp only [m, mAlias, Pi.single_eq_same, hN_div] at hi; omega
  have hl2 : Real.sqrt (∫ x in torusBox d,
        ‖trigonometricInterpolant N (planeWave m) x - planeWave m x‖ ^ 2) =
      Real.sqrt 2 * (2 * Real.pi) ^ ((d : ℝ) / 2) := by
    rw [hinterp_eq]
    let s : Finset (Fin d → ℤ) := {mAlias, m}
    let c : (Fin d → ℤ) → ℂ := fun k ↦ if k = mAlias then 1 else -1
    have hfun : ∀ x : EuclideanSpace ℝ (Fin d),
        planeWave mAlias x - planeWave m x = ∑ k ∈ s, c k * planeWave k x := fun x ↦ by
      rw [Finset.sum_pair hne]; simp [c, hne.symm, sub_eq_add_neg]
    simp_rw [hfun]
    rw [integral_torusBox_norm_sum_planeWave_sq s c, Finset.sum_pair hne]
    have hnorm_sum : ‖c mAlias‖ ^ 2 + ‖c m‖ ^ 2 = (2 : ℝ) := by simp [c, hne.symm]; norm_num
    have h2pi_nonneg : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    rw [hnorm_sum, mul_comm ((2 * Real.pi) ^ d) 2, Real.sqrt_mul zero_le_two ((2 * Real.pi) ^ d),
      Real.sqrt_eq_rpow ((2 * Real.pi) ^ d), ← Real.rpow_natCast (2 * Real.pi) d,
      ← Real.rpow_mul h2pi_nonneg]
    congr 2; ring
  exact ⟨hm_not_mem, hinterp_eq, hl2, by positivity⟩

end NumericalAnalysis
