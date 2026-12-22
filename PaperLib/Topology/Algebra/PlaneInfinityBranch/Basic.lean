module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus
public import TauCeti.RingTheory.LaurentSeries.Puiseux.Basic
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization
public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.Radius
public import TauCeti.Topology.Algebra.MvPolynomial.ZeroLocus

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ENat.Lattice
import Mathlib.Topology.Bornology.Basic
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.MvPolynomial.Homogenization

/-!
# Plane and Space Puiseux Infinity Branches of Algebraic Curves

This module establishes the foundational definitions and basic properties of Puiseux series
expansions at infinity, plane and space Puiseux infinity branches, projective infinity points,
branch ramification and branch degree, asymptotic branch convergence, approaching algebraic curves,
and geometric hyperplane curve degree over `ℂ`:

* **Compatible fractional roots at infinity (`invRoot`)**: canonical `N`-th roots
  `exp (log z⁻¹ / N)` satisfying `(invRoot N z) ^ N = z⁻¹` for `z ≠ 0` and tower compatibility
  `(invRoot (N * d) z) ^ d = invRoot N z`.
* **Puiseux series evaluation and convergence (`puiseuxCoeff`, `ramificationIndex`, `truncNonneg`,
  `IsConvergentAtZero`, `evalAtInv`, `branchEval`)**: rational-exponent coefficients on
  `TauCeti.puiseuxField ℂ`, minimal ramification index `ν(φ) : ℕ+`, truncation `truncNonneg` to
  exponents `q ≤ 1`, analytic convergence at `0` via `PowerSeries.radius`, well-defined evaluation
  `evalAtInv φ z = φ(z⁻¹)` independent of the representing ramification level, and branch coordinate
  evaluation `branchEval φ z = z * φ(z⁻¹)`.
* **Plane and space infinity branches (`PlaneInfinityBranch`, `SpaceInfinityBranch`)**:
  convergent Puiseux parametrizations `(z, r₂(z)) ∈ ℂ²` and `(z, r₂(z), r₃(z)) ∈ ℂ³`, coordinate
  projections (`SpaceInfinityBranch.toPlane`, `branchPoint`, `branchTail`), associated projective
  points at infinity (`planeInfinityPoint`, `spaceInfinityPoint`), minimal branch ramification
  index `branchRamificationIndex`, and branch degree `branchDegree` / `planeBranchDegree` with
  `branchDegree B ∣ branchRamificationIndex B`.
* **Algebraic curve zero loci, asymptotic convergence, and hyperplane degree (`spaceCurveLocus`,
  `spaceCurveEuclidean`, `planeCurveLocus`, `projectiveClosure`, `IsSpaceInfinityBranchOf`,
  `IsPlaneInfinityBranchOf`, `BranchesConverge`, `ApproachesAt`, `CurvesApproach`,
  `IsAffineHyperplane`, `curveDegree`)**: affine and projective zero loci in `ℂ²`, `ℂ³`, and
  `ℙ³(ℂ)`, infinity branch membership, vanishing tail distance (`BranchesConverge`), approaching
  curves via `Metric.infDist` on unitary `EuclideanSpace ℂ (Fin 3)` (`ApproachesAt`,
  `CurvesApproach`), and geometric hyperplane degree `curveDegree` in `ℕ∞`.

## Main declarations

* `AlgebraicGeometry.invRoot`, `AlgebraicGeometry.invRoot_pow`,
  `AlgebraicGeometry.invRoot_mul_pow`, `AlgebraicGeometry.norm_invRoot`,
  `AlgebraicGeometry.invRoot_ofReal_pos`.
* `AlgebraicGeometry.puiseuxCoeff`, `AlgebraicGeometry.puiseuxField_ext`,
  `AlgebraicGeometry.ramificationIndex`,
  `AlgebraicGeometry.mem_range_levelEmbedding_iff_ramificationIndex_dvd`,
  `AlgebraicGeometry.truncNonneg`, `AlgebraicGeometry.ramificationIndex_truncNonneg_dvd`.
* `AlgebraicGeometry.IsConvergentAtZero`, `AlgebraicGeometry.isConvergentAtZero_algebraMap`,
  `AlgebraicGeometry.puiseuxCoeff_eq_zero_of_lt_zero`, `AlgebraicGeometry.evalAtInv`,
  `AlgebraicGeometry.evalAtInv_eq_evalAt`, `AlgebraicGeometry.branchEval`.
* `AlgebraicGeometry.PlaneInfinityBranch`, `AlgebraicGeometry.SpaceInfinityBranch`,
  `AlgebraicGeometry.SpaceInfinityBranch.toPlane`, `AlgebraicGeometry.planeBranchCoords`,
  `AlgebraicGeometry.spaceBranchCoords`, `AlgebraicGeometry.branchPoint`,
  `AlgebraicGeometry.branchTail`, `AlgebraicGeometry.spaceInfinityPoint`,
  `AlgebraicGeometry.planeInfinityPoint`, `AlgebraicGeometry.branchRamificationIndex`,
  `AlgebraicGeometry.branchDegree`, `AlgebraicGeometry.planeBranchDegree`,
  `AlgebraicGeometry.branchDegree_dvd_ramificationIndex`.
* `AlgebraicGeometry.spaceCurveLocus`, `AlgebraicGeometry.spaceCurveEuclidean`,
  `AlgebraicGeometry.planeCurveLocus`, `AlgebraicGeometry.projectiveClosure`,
  `AlgebraicGeometry.mem_projectiveClosure_iff`, `AlgebraicGeometry.IsSpaceInfinityBranchOf`,
  `AlgebraicGeometry.IsPlaneInfinityBranchOf`, `AlgebraicGeometry.BranchesConverge`,
  `AlgebraicGeometry.ApproachesAt`, `AlgebraicGeometry.CurvesApproach`,
  `AlgebraicGeometry.IsAffineHyperplane`, `AlgebraicGeometry.curveDegree`.

## References

* Sonia Pérez-Díaz, Li-Yong Shen, Xin-Yu Wang, R. Magdalena-Benedicto, *Infinity Branches and
  Asymptotic Analysis of Algebraic Space Curves: New Techniques and Applications*,
  arXiv:2503.03390 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology Bornology
open scoped LaurentSeries LinearAlgebra.Projectivization

namespace AlgebraicGeometry

/-! ### Compatible Fractional Roots at Infinity -/

/-- Canonical compatible `N`-th root of `z⁻¹`: `exp (log z⁻¹ / N)`.
Satisfies `(invRoot N z) ^ (N : ℕ) = z⁻¹` and `(invRoot (N * d) z) ^ (d : ℕ) = invRoot N z`
for all `z ≠ 0` and all `N, d : ℕ+`. -/
noncomputable def invRoot (N : ℕ+) (z : ℂ) : ℂ :=
  Complex.exp (Complex.log z⁻¹ / (N : ℂ))

theorem invRoot_def (N : ℕ+) (z : ℂ) :
    invRoot N z = Complex.exp (Complex.log z⁻¹ / (N : ℂ)) := by
  rw [invRoot]

/-- `invRoot N z` is never zero. -/
@[simp]
theorem invRoot_ne_zero (N : ℕ+) (z : ℂ) : invRoot N z ≠ 0 := by
  rw [invRoot_def]
  exact Complex.exp_ne_zero _

/-- Raising `invRoot N z` to the `N`-th power recovers `z⁻¹` for every `z ≠ 0`. -/
theorem invRoot_pow (N : ℕ+) {z : ℂ} (hz : z ≠ 0) :
    invRoot N z ^ (N : ℕ) = z⁻¹ := by
  rw [invRoot_def, ← Complex.exp_natCast_mul]
  have hN : ((N : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
  rw [mul_div_cancel₀ _ hN, Complex.exp_log (inv_ne_zero hz)]

/-- Compatibility across ramification towers: `(invRoot (N * d) z) ^ d = invRoot N z`. -/
theorem invRoot_mul_pow (N d : ℕ+) (z : ℂ) :
    invRoot (N * d) z ^ (d : ℕ) = invRoot N z := by
  rw [invRoot_def, invRoot_def, ← Complex.exp_natCast_mul]
  congr 1
  have hd : ((d : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr d.ne_zero
  simp only [PNat.mul_coe, Nat.cast_mul]
  field_simp [hd]

/-- At level `1`, `invRoot 1 z = z⁻¹` for `z ≠ 0`. -/
theorem invRoot_one {z : ℂ} (hz : z ≠ 0) : invRoot 1 z = z⁻¹ := by
  simpa using invRoot_pow 1 hz

/-- The modulus of `invRoot N z` satisfies `‖invRoot N z‖ ^ N = ‖z‖⁻¹` for `z ≠ 0`. -/
theorem norm_invRoot_pow (N : ℕ+) {z : ℂ} (hz : z ≠ 0) :
    ‖invRoot N z‖ ^ (N : ℕ) = ‖z‖⁻¹ := by
  rw [← norm_pow, invRoot_pow N hz, norm_inv]

/-- Explicit real-power formula for the modulus of `invRoot N z`. -/
theorem norm_invRoot (N : ℕ+) {z : ℂ} (hz : z ≠ 0) :
    ‖invRoot N z‖ = ‖z‖⁻¹ ^ ((N : ℝ)⁻¹) := by
  have hpos : 0 < ‖z‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hz)
  have h1 : ‖invRoot N z‖ = Real.exp ((Complex.log z⁻¹ / (N : ℂ)).re) := by
    rw [invRoot_def, Complex.norm_exp]
  rw [h1]
  have hre : (Complex.log z⁻¹ / (N : ℂ)).re = Real.log ‖z‖⁻¹ / (N : ℝ) := by
    rw [show (N : ℂ) = ((N : ℝ) : ℂ) by norm_cast, Complex.div_ofReal_re,
      Complex.log_re, norm_inv]
  rw [hre, div_eq_mul_inv, Real.rpow_def_of_pos hpos]

/-- On positive real numbers `x > 0`, `invRoot N x` is the positive real root `(x⁻¹) ^ (1 / N)`. -/
theorem invRoot_ofReal_pos (N : ℕ+) {x : ℝ} (hx : 0 < x) :
    invRoot N (x : ℂ) = (((x⁻¹) ^ ((N : ℝ)⁻¹) : ℝ) : ℂ) := by
  rw [invRoot_def, ← Complex.ofReal_inv, ← Complex.ofReal_log (inv_pos.mpr hx).le]
  have hN : ((N : ℕ) : ℂ) = ((N : ℝ) : ℂ) := by norm_cast
  rw [hN, ← Complex.ofReal_div, ← Complex.ofReal_exp, div_eq_mul_inv,
    ← Real.rpow_def_of_pos (inv_pos.mpr hx)]

/-! ### Puiseux Series Coefficients, Ramification Index, Convergence, and Truncation -/

/-- The `q`-th coefficient of a formal Puiseux series `φ ∈ TauCeti.puiseuxField K`. -/
noncomputable def puiseuxCoeff {K : Type*} [Field K]
    (φ : TauCeti.puiseuxField K) (q : ℚ) : K :=
  (φ : HahnSeries ℚ K).coeff q

theorem puiseuxCoeff_def {K : Type*} [Field K] (φ : TauCeti.puiseuxField K) (q : ℚ) :
    puiseuxCoeff φ q = (φ : HahnSeries ℚ K).coeff q := by
  rw [puiseuxCoeff]

/-- Two Puiseux series are equal iff all their rational coefficients agree. -/
theorem puiseuxField_ext {K : Type*} [Field K] {φ ψ : TauCeti.puiseuxField K}
    (h : ∀ q : ℚ, puiseuxCoeff φ q = puiseuxCoeff ψ q) : φ = ψ := by
  apply Subtype.ext
  ext q
  exact h q

@[simp]
theorem puiseuxCoeff_zero {K : Type*} [Field K] (q : ℚ) :
    puiseuxCoeff (0 : TauCeti.puiseuxField K) q = 0 := by
  simp [puiseuxCoeff_def]

@[simp]
theorem puiseuxCoeff_add {K : Type*} [Field K] (φ ψ : TauCeti.puiseuxField K) (q : ℚ) :
    puiseuxCoeff (φ + ψ) q = puiseuxCoeff φ q + puiseuxCoeff ψ q := by
  simp [puiseuxCoeff_def]

@[simp]
theorem puiseuxCoeff_sub {K : Type*} [Field K] (φ ψ : TauCeti.puiseuxField K) (q : ℚ) :
    puiseuxCoeff (φ - ψ) q = puiseuxCoeff φ q - puiseuxCoeff ψ q := by
  simp [puiseuxCoeff_def]

@[simp]
theorem puiseuxCoeff_neg {K : Type*} [Field K] (φ : TauCeti.puiseuxField K) (q : ℚ) :
    puiseuxCoeff (-φ) q = -puiseuxCoeff φ q := by
  simp [puiseuxCoeff_def]

@[simp]
theorem puiseuxCoeff_single {K : Type*} [Field K] (q r : ℚ) (a : K) :
    puiseuxCoeff (TauCeti.puiseuxField.single K q a) r = if r = q then a else 0 := by
  simp [puiseuxCoeff_def, HahnSeries.coeff_single, eq_comm]

@[simp]
theorem puiseuxCoeff_algebraMap {K : Type*} [Field K] (c : K) (q : ℚ) :
    puiseuxCoeff (algebraMap K (TauCeti.puiseuxField K) c) q = if q = 0 then c else 0 := by
  have h1 : TauCeti.puiseuxField.single K 0 1 = 1 := by
    apply Subtype.ext
    simp
  have h2 : algebraMap K (TauCeti.puiseuxField K) c = TauCeti.puiseuxField.single K 0 c := by
    simpa [h1] using TauCeti.puiseuxField.algebraMap_mul_single c 0 1
  rw [h2, puiseuxCoeff_single]

theorem puiseuxCoeff_levelEmbedding_intCast_div {K : Type*} [Field K]
    (N : ℕ+) (f : LaurentSeries K) (k : ℤ) :
    puiseuxCoeff (TauCeti.puiseuxField.levelEmbedding K N f) ((k : ℚ) / N) = f.coeff k := by
  rw [puiseuxCoeff_def, TauCeti.puiseuxField.coe_levelEmbedding,
    LaurentSeries.coeff_ramifiedEmbedding_intCast_div]

theorem puiseuxCoeff_levelEmbedding_of_not_dvd {K : Type*} [Field K]
    (N : ℕ+) (f : LaurentSeries K) {q : ℚ} (hq : ¬ q.den ∣ N) :
    puiseuxCoeff (TauCeti.puiseuxField.levelEmbedding K N f) q = 0 := by
  rw [puiseuxCoeff_def, TauCeti.puiseuxField.coe_levelEmbedding,
    LaurentSeries.coeff_ramifiedEmbedding_of_not_den_dvd _ _ hq]

private lemma exists_level_nat {K : Type*} [Field K] (φ : TauCeti.puiseuxField K) :
    ∃ n : ℕ, ∃ h : 0 < n,
      φ ∈ (TauCeti.puiseuxField.levelEmbedding K ⟨n, h⟩).range := by
  obtain ⟨N, hN⟩ := TauCeti.puiseuxField.exists_mem_range_levelEmbedding φ
  exact ⟨N.val, N.property, hN⟩

/-- Minimal ramification index `ν(φ) : ℕ+` of a Puiseux series `φ`: the least positive integer `N`
such that `φ` lies in the level-`N` embedding of `K⸨X⸩`. -/
noncomputable def ramificationIndex {K : Type*} [Field K]
    (φ : TauCeti.puiseuxField K) : ℕ+ := by
  classical
  exact ⟨Nat.find (exists_level_nat φ), (Nat.find_spec (exists_level_nat φ)).1⟩

/-- Every Puiseux series lies in the level given by its `ramificationIndex`. -/
theorem mem_range_levelEmbedding_ramificationIndex {K : Type*} [Field K]
    (φ : TauCeti.puiseuxField K) :
    φ ∈ (TauCeti.puiseuxField.levelEmbedding K (ramificationIndex φ)).range := by
  classical
  have hspec := Nat.find_spec (exists_level_nat φ)
  simpa only [ramificationIndex] using hspec.2

/-- `φ` lies in level `N` if and only if `ramificationIndex φ ∣ N`. -/
theorem mem_range_levelEmbedding_iff_ramificationIndex_dvd {K : Type*} [Field K]
    {φ : TauCeti.puiseuxField K} {N : ℕ+} :
    φ ∈ (TauCeti.puiseuxField.levelEmbedding K N).range ↔ ramificationIndex φ ∣ N := by
  constructor
  · intro hN
    have hR := mem_range_levelEmbedding_ramificationIndex φ
    have hinf : (φ : HahnSeries ℚ K) ∈
        (LaurentSeries.ramifiedEmbedding K ((ramificationIndex φ).gcd N)).range := by
      rw [← LaurentSeries.range_ramifiedEmbedding_inf]
      exact ⟨TauCeti.puiseuxField.mem_range_levelEmbedding_iff.mp hR,
        TauCeti.puiseuxField.mem_range_levelEmbedding_iff.mp hN⟩
    have hg : φ ∈ (TauCeti.puiseuxField.levelEmbedding K ((ramificationIndex φ).gcd N)).range :=
      TauCeti.puiseuxField.mem_range_levelEmbedding_iff.mpr hinf
    have hle : (ramificationIndex φ : ℕ) ≤ ((ramificationIndex φ).gcd N : ℕ) := by
      classical
      change Nat.find (exists_level_nat φ) ≤ ((ramificationIndex φ).gcd N : ℕ)
      exact Nat.find_min' (exists_level_nat φ) ⟨((ramificationIndex φ).gcd N).property, hg⟩
    have hdvd_left : ((ramificationIndex φ).gcd N : ℕ) ∣ (ramificationIndex φ : ℕ) :=
      Nat.gcd_dvd_left _ _
    have heq : ((ramificationIndex φ).gcd N : ℕ) = (ramificationIndex φ : ℕ) :=
      le_antisymm (Nat.le_of_dvd (ramificationIndex φ).property hdvd_left) hle
    exact PNat.dvd_iff.mpr (heq ▸ Nat.gcd_dvd_right _ _)
  · intro hdvd
    exact TauCeti.puiseuxField.range_levelEmbedding_le_of_dvd hdvd
      (mem_range_levelEmbedding_ramificationIndex φ)

/-- If `q` has nonzero coefficient in `φ`, then `q.den ∣ ramificationIndex φ`. -/
theorem den_dvd_ramificationIndex {K : Type*} [Field K]
    {φ : TauCeti.puiseuxField K} {q : ℚ}
    (hq : puiseuxCoeff φ q ≠ 0) : q.den ∣ (ramificationIndex φ : ℕ) := by
  have hmem := TauCeti.puiseuxField.mem_range_levelEmbedding_iff.mp
    (mem_range_levelEmbedding_ramificationIndex φ)
  exact (LaurentSeries.mem_range_ramifiedEmbedding_iff _).mp hmem q hq

/-- Truncation of a Puiseux series `φ(t)` to exponents `q ≤ 1`, corresponding to keeping only the
non-negative-exponent terms of `r(z) = z * φ(z⁻¹)`. -/
noncomputable def truncNonneg {K : Type*} [Field K]
    (φ : TauCeti.puiseuxField K) : TauCeti.puiseuxField K := by
  classical
  refine ⟨⟨fun q ↦ if q ≤ 1 then (φ : HahnSeries ℚ K).coeff q else 0, ?_⟩, ?_⟩
  · refine (φ : HahnSeries ℚ K).isPWO_support.mono fun q hq ↦ ?_
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hq
    exact hq.2
  · rw [TauCeti.mem_puiseuxField_iff_exists_den_dvd]
    obtain ⟨N, hN⟩ := TauCeti.mem_puiseuxField_iff_exists_den_dvd.mp φ.property
    refine ⟨N, fun q hq ↦ hN q ?_⟩
    change (if q ≤ 1 then (φ : HahnSeries ℚ K).coeff q else 0) ≠ 0 at hq
    by_cases hle : q ≤ 1
    · simpa [hle] using hq
    · simp [hle] at hq

@[simp]
theorem puiseuxCoeff_truncNonneg {K : Type*} [Field K]
    (φ : TauCeti.puiseuxField K) (q : ℚ) :
    puiseuxCoeff (truncNonneg φ) q = if q ≤ 1 then puiseuxCoeff φ q else 0 := by
  rw [puiseuxCoeff_def, puiseuxCoeff_def, truncNonneg]

theorem ramificationIndex_truncNonneg_dvd {K : Type*} [Field K]
    (φ : TauCeti.puiseuxField K) :
    ramificationIndex (truncNonneg φ) ∣ ramificationIndex φ := by
  rw [← mem_range_levelEmbedding_iff_ramificationIndex_dvd,
    TauCeti.puiseuxField.mem_range_levelEmbedding_iff,
    LaurentSeries.mem_range_ramifiedEmbedding_iff]
  intro q hq
  have hq' : puiseuxCoeff (truncNonneg φ) q ≠ 0 := hq
  rw [puiseuxCoeff_truncNonneg] at hq'
  split_ifs at hq' with hle
  · exact den_dvd_ramificationIndex hq'
  · exact absurd rfl hq'

/-- A formal Puiseux series `φ ∈ TauCeti.puiseuxField ℂ` is **convergent at `0`** (with no
negative exponents) if it is the level-`N` embedding of a power series `g ∈ ℂ⟦X⟧` with strictly
positive radius of convergence `0 < g.radius`. -/
def IsConvergentAtZero (φ : TauCeti.puiseuxField ℂ) : Prop :=
  ∃ (N : ℕ+) (g : PowerSeries ℂ), 0 < PowerSeries.radius g ∧
    TauCeti.puiseuxField.levelEmbedding ℂ N (HahnSeries.ofPowerSeries ℤ ℂ g) = φ

theorem isConvergentAtZero_iff (φ : TauCeti.puiseuxField ℂ) :
    IsConvergentAtZero φ ↔
      ∃ (N : ℕ+) (g : PowerSeries ℂ), 0 < PowerSeries.radius g ∧
        TauCeti.puiseuxField.levelEmbedding ℂ N (HahnSeries.ofPowerSeries ℤ ℂ g) = φ := by
  rw [IsConvergentAtZero]

/-- Every constant Puiseux series `algebraMap ℂ (TauCeti.puiseuxField ℂ) c` is convergent at `0`. -/
theorem isConvergentAtZero_algebraMap (c : ℂ) :
    IsConvergentAtZero (algebraMap ℂ (TauCeti.puiseuxField ℂ) c) := by
  refine ⟨1, PowerSeries.C c, ?_, ?_⟩
  · rw [← Polynomial.coe_C, PowerSeries.radius_coe]
    exact ENNReal.zero_lt_top
  · apply puiseuxField_ext
    intro q
    rw [puiseuxCoeff_algebraMap]
    by_cases hden : q.den = 1
    · have hq : ((q.num : ℤ) : ℚ) / ((1 : ℕ+) : ℕ) = q := by
        simp [Rat.eq_iff_mul_eq_mul, hden]
      rw [← hq, puiseuxCoeff_levelEmbedding_intCast_div, HahnSeries.ofPowerSeries_apply]
      by_cases hnonneg : 0 ≤ q.num
      · lift q.num to ℕ using hnonneg with k hk
        change (HahnSeries.embDomain Nat.castOrderEmbedding
          (HahnSeries.toPowerSeries.symm (PowerSeries.C c))).coeff
            (Nat.castOrderEmbedding k) = _
        rw [HahnSeries.embDomain_coeff]
        simp [PowerSeries.coeff_C]
      · have hnot : q.num ∉ Set.range (Nat.castOrderEmbedding : ℕ ↪o ℤ) := by
          rintro ⟨k, hk⟩
          change (k : ℤ) = q.num at hk
          omega
        rw [HahnSeries.embDomain_of_notMem_range hnot]
        have hne : ((q.num : ℤ) : ℚ) / ((1 : ℕ+) : ℕ) ≠ 0 := by
          simp only [PNat.val_ofNat, Nat.cast_one, div_one, ne_eq, Int.cast_eq_zero]
          omega
        rw [ite_eq_right hne]
    · have hndvd : ¬ q.den ∣ ((1 : ℕ+) : ℕ) := by
        simp [Nat.dvd_one, hden]
      have hqne : q ≠ 0 := by
        rintro rfl
        exact hden rfl
      rw [puiseuxCoeff_levelEmbedding_of_not_dvd 1 _ hndvd, ite_eq_right hqne]

/-- The zero Puiseux series is convergent at `0`. -/
theorem isConvergentAtZero_zero :
    IsConvergentAtZero (0 : TauCeti.puiseuxField ℂ) := by
  simpa using isConvergentAtZero_algebraMap 0

/-- Every negative-exponent coefficient of a series satisfying `IsConvergentAtZero` vanishes. -/
theorem puiseuxCoeff_eq_zero_of_lt_zero {φ : TauCeti.puiseuxField ℂ}
    (hφ : IsConvergentAtZero φ) {q : ℚ} (hq : q < 0) :
    puiseuxCoeff φ q = 0 := by
  rcases hφ with ⟨N, g, -, rfl⟩
  by_cases hd : q.den ∣ (N : ℕ)
  · obtain ⟨k, hk⟩ : ∃ k : ℤ, (k : ℚ) / (N : ℕ) = q := by
      obtain ⟨m, hm⟩ := hd
      refine ⟨q.num * (m : ℤ), ?_⟩
      have hN : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr N.ne_zero
      have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hmul : (q.num : ℚ) = q * (q.den : ℚ) := by
        rw [eq_comm, ← eq_div_iff hden]
        exact (Rat.num_div_den q).symm
      rw [div_eq_iff hN, Int.cast_mul, Int.cast_natCast, hm, Nat.cast_mul, hmul]
      ring
    rw [← hk, puiseuxCoeff_levelEmbedding_intCast_div]
    have hkneg : k < 0 := by
      have hNpos : (0 : ℚ) < (N : ℕ) := Nat.cast_pos.mpr N.property
      rw [← hk, div_lt_iff₀ hNpos, zero_mul] at hq
      exact_mod_cast hq
    exact TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨g, rfl⟩ k hkneg
  · exact puiseuxCoeff_levelEmbedding_of_not_dvd N _ hd

private lemma evalAt_expand_eq (d : ℕ+) (g : PowerSeries ℂ) (w : ℂ) :
    PowerSeries.evalAt (PowerSeries.expand (d : ℕ) d.ne_zero g) w =
      PowerSeries.evalAt g (w ^ (d : ℕ)) := by
  rw [PowerSeries.evalAt_def, PowerSeries.evalAt_def]
  have hinj : Function.Injective (fun k : ℕ ↦ (d : ℕ) * k) :=
    mul_right_injective₀ d.ne_zero
  have htsum := hinj.tsum_eq
    (f := fun m : ℕ ↦ PowerSeries.coeff m (PowerSeries.expand (d : ℕ) d.ne_zero g) • w ^ m) ?_
  · rw [← htsum]
    refine tsum_congr fun k ↦ ?_
    rw [PowerSeries.coeff_expand_mul, pow_mul]
  · intro m hm
    by_contra hnot
    have hndvd : ¬ (d : ℕ) ∣ m := fun ⟨k, hk⟩ ↦ hnot ⟨k, hk.symm⟩
    have hcoeff : PowerSeries.coeff m (PowerSeries.expand (d : ℕ) d.ne_zero g) = 0 := by
      rw [PowerSeries.coeff_expand]
      simp [hndvd]
    exact hm (by simp [hcoeff])

/-- Evaluation of a convergent Puiseux series `φ` at `z⁻¹`, using the compatible root
`invRoot N z` and `PowerSeries.evalAt`. Returns `0` if `φ` is not `IsConvergentAtZero`. -/
noncomputable def evalAtInv (φ : TauCeti.puiseuxField ℂ) (z : ℂ) : ℂ := by
  classical
  exact if h : IsConvergentAtZero φ then
    PowerSeries.evalAt h.choose_spec.choose (invRoot h.choose z)
  else 0

/-- `evalAtInv` is independent of the choice of ramification level `N` and representing power
series `g`: for any `N` and `g` representing a convergent `φ`,
`evalAtInv φ z = PowerSeries.evalAt g (invRoot N z)`. -/
theorem evalAtInv_eq_evalAt {φ : TauCeti.puiseuxField ℂ} (hφ : IsConvergentAtZero φ)
    {N : ℕ+} {g : PowerSeries ℂ}
    (hg : TauCeti.puiseuxField.levelEmbedding ℂ N (HahnSeries.ofPowerSeries ℤ ℂ g) = φ) (z : ℂ) :
    evalAtInv φ z = PowerSeries.evalAt g (invRoot N z) := by
  classical
  have heval : evalAtInv φ z = PowerSeries.evalAt hφ.choose_spec.choose (invRoot hφ.choose z) := by
    simp [evalAtInv, hφ]
  rw [heval]
  set N₁ : ℕ+ := hφ.choose
  set g₁ : PowerSeries ℂ := hφ.choose_spec.choose
  have hg₁ : TauCeti.puiseuxField.levelEmbedding ℂ N₁ (HahnSeries.ofPowerSeries ℤ ℂ g₁) = φ :=
    hφ.choose_spec.choose_spec.2
  have hexp_eq : PowerSeries.expand (N : ℕ) N.ne_zero g₁ =
      PowerSeries.expand (N₁ : ℕ) N₁.ne_zero g := by
    have h1 : TauCeti.puiseuxField.levelEmbedding ℂ (N₁ * N)
        (LaurentSeries.expand ℂ N (HahnSeries.ofPowerSeries ℤ ℂ g₁)) =
        TauCeti.puiseuxField.levelEmbedding ℂ (N₁ * N)
        (LaurentSeries.expand ℂ N₁ (HahnSeries.ofPowerSeries ℤ ℂ g)) := by
      rw [TauCeti.puiseuxField.levelEmbedding_expand, hg₁, mul_comm N₁ N,
        TauCeti.puiseuxField.levelEmbedding_expand, hg]
    have h2 : LaurentSeries.expand ℂ N (HahnSeries.ofPowerSeries ℤ ℂ g₁) =
        LaurentSeries.expand ℂ N₁ (HahnSeries.ofPowerSeries ℤ ℂ g) := by
      have hinj := LaurentSeries.ramifiedEmbedding_injective (R := ℂ) (N₁ * N)
      exact hinj
        (by simpa only [← TauCeti.puiseuxField.coe_levelEmbedding] using congrArg Subtype.val h1)
    rw [LaurentSeries.expand_coe, LaurentSeries.expand_coe] at h2
    exact HahnSeries.ofPowerSeries_injective h2
  calc PowerSeries.evalAt g₁ (invRoot N₁ z)
      = PowerSeries.evalAt g₁ (invRoot (N₁ * N) z ^ (N : ℕ)) := by
        rw [invRoot_mul_pow]
    _ = PowerSeries.evalAt (PowerSeries.expand (N : ℕ) N.ne_zero g₁) (invRoot (N₁ * N) z) :=
        (evalAt_expand_eq N g₁ _).symm
    _ = PowerSeries.evalAt (PowerSeries.expand (N₁ : ℕ) N₁.ne_zero g) (invRoot (N₁ * N) z) := by
        rw [hexp_eq]
    _ = PowerSeries.evalAt g (invRoot (N₁ * N) z ^ (N₁ : ℕ)) :=
        evalAt_expand_eq N₁ g _
    _ = PowerSeries.evalAt g (invRoot N z) := by
        rw [mul_comm N₁ N, invRoot_mul_pow]

theorem evalAtInv_of_not_convergent {φ : TauCeti.puiseuxField ℂ} (h : ¬ IsConvergentAtZero φ)
    (z : ℂ) : evalAtInv φ z = 0 := by
  classical
  simp [evalAtInv, h]

/-- The Puiseux branch coordinate function `r(z) = z * φ(z⁻¹)`. -/
noncomputable def branchEval (φ : TauCeti.puiseuxField ℂ) (z : ℂ) : ℂ :=
  z * evalAtInv φ z

theorem branchEval_def (φ : TauCeti.puiseuxField ℂ) (z : ℂ) :
    branchEval φ z = z * evalAtInv φ z := by
  rw [branchEval]

/-! ### Plane and Space Infinity Branches -/

/-- A planar Puiseux infinity branch `r₂(z) = z * φ₂(z⁻¹)` with `φ₂` convergent at `0`. -/
@[ext]
structure PlaneInfinityBranch where
  /-- The convergent Puiseux series `φ₂(t) = m₂ + ∑ a_{i,2} t^{N_{i,2}/N₂}`. -/
  φ₂ : TauCeti.puiseuxField ℂ
  /-- Analytic convergence of `φ₂` in a neighborhood of `0`. -/
  hconv₂ : IsConvergentAtZero φ₂

/-- A spatial Puiseux infinity branch `(z, r₂(z), r₃(z))` with `r_k(z) = z * φ_k(z⁻¹)` and
`φ₂, φ₃` convergent at `0`. -/
@[ext]
structure SpaceInfinityBranch where
  /-- The convergent Puiseux series `φ₂(t)` for the `x₂`-coordinate. -/
  φ₂ : TauCeti.puiseuxField ℂ
  /-- The convergent Puiseux series `φ₃(t)` for the `x₃`-coordinate. -/
  φ₃ : TauCeti.puiseuxField ℂ
  /-- Analytic convergence of `φ₂` in a neighborhood of `0`. -/
  hconv₂ : IsConvergentAtZero φ₂
  /-- Analytic convergence of `φ₃` in a neighborhood of `0`. -/
  hconv₃ : IsConvergentAtZero φ₃

/-- Constant-slope planar infinity branch `r₂(z) = m₂ * z`. -/
noncomputable def PlaneInfinityBranch.const (m₂ : ℂ) : PlaneInfinityBranch where
  φ₂ := algebraMap ℂ (TauCeti.puiseuxField ℂ) m₂
  hconv₂ := isConvergentAtZero_algebraMap m₂

/-- Constant-slope spatial infinity branch `(z, m₂ * z, m₃ * z)`. -/
noncomputable def SpaceInfinityBranch.const (m₂ m₃ : ℂ) : SpaceInfinityBranch where
  φ₂ := algebraMap ℂ (TauCeti.puiseuxField ℂ) m₂
  φ₃ := algebraMap ℂ (TauCeti.puiseuxField ℂ) m₃
  hconv₂ := isConvergentAtZero_algebraMap m₂
  hconv₃ := isConvergentAtZero_algebraMap m₃

/-- Project a spatial infinity branch `(φ₂, φ₃)` to the `x₁x₂`-plane branch `φ₂`. -/
def SpaceInfinityBranch.toPlane (B : SpaceInfinityBranch) : PlaneInfinityBranch :=
  ⟨B.φ₂, B.hconv₂⟩

@[simp]
theorem SpaceInfinityBranch.toPlane_φ₂ (B : SpaceInfinityBranch) : B.toPlane.φ₂ = B.φ₂ := by
  rw [SpaceInfinityBranch.toPlane]

/-- Coordinate tuple `(z, r₂(z)) ∈ ℂ²` of a plane infinity branch at parameter `z`. -/
noncomputable def planeBranchCoords (Bp : PlaneInfinityBranch) (z : ℂ) : Fin 2 → ℂ :=
  ![z, branchEval Bp.φ₂ z]

theorem planeBranchCoords_def (Bp : PlaneInfinityBranch) (z : ℂ) :
    planeBranchCoords Bp z = ![z, branchEval Bp.φ₂ z] := by
  rw [planeBranchCoords]

@[simp]
theorem planeBranchCoords_zero (Bp : PlaneInfinityBranch) (z : ℂ) :
    planeBranchCoords Bp z 0 = z := by
  rw [planeBranchCoords_def]; rfl

@[simp]
theorem planeBranchCoords_one (Bp : PlaneInfinityBranch) (z : ℂ) :
    planeBranchCoords Bp z 1 = branchEval Bp.φ₂ z := by
  rw [planeBranchCoords_def]; rfl

/-- Coordinate tuple `(z, r₂(z), r₃(z)) ∈ ℂ³` of a space infinity branch at parameter `z`. -/
noncomputable def spaceBranchCoords (B : SpaceInfinityBranch) (z : ℂ) : Fin 3 → ℂ :=
  ![z, branchEval B.φ₂ z, branchEval B.φ₃ z]

theorem spaceBranchCoords_def (B : SpaceInfinityBranch) (z : ℂ) :
    spaceBranchCoords B z = ![z, branchEval B.φ₂ z, branchEval B.φ₃ z] := by
  rw [spaceBranchCoords]

@[simp]
theorem spaceBranchCoords_zero (B : SpaceInfinityBranch) (z : ℂ) :
    spaceBranchCoords B z 0 = z := by
  rw [spaceBranchCoords_def]; rfl

@[simp]
theorem spaceBranchCoords_one (B : SpaceInfinityBranch) (z : ℂ) :
    spaceBranchCoords B z 1 = branchEval B.φ₂ z := by
  rw [spaceBranchCoords_def]; rfl

@[simp]
theorem spaceBranchCoords_two (B : SpaceInfinityBranch) (z : ℂ) :
    spaceBranchCoords B z 2 = branchEval B.φ₃ z := by
  rw [spaceBranchCoords_def]; rfl

/-- Point `(z, r₂(z), r₃(z))` in unitary `EuclideanSpace ℂ (Fin 3)` along `B`. -/
noncomputable def branchPoint (B : SpaceInfinityBranch) (z : ℂ) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 (spaceBranchCoords B z)

theorem branchPoint_def (B : SpaceInfinityBranch) (z : ℂ) :
    branchPoint B z = WithLp.toLp 2 (spaceBranchCoords B z) := by
  rw [branchPoint]

@[simp]
theorem branchPoint_apply (B : SpaceInfinityBranch) (z : ℂ) (i : Fin 3) :
    branchPoint B z i = spaceBranchCoords B z i := by
  rw [branchPoint_def]

/-- Tail point `(r₂(z), r₃(z))` in unitary `EuclideanSpace ℂ (Fin 2)` along `B`. -/
noncomputable def branchTail (B : SpaceInfinityBranch) (z : ℂ) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![branchEval B.φ₂ z, branchEval B.φ₃ z]

theorem branchTail_def (B : SpaceInfinityBranch) (z : ℂ) :
    branchTail B z = WithLp.toLp 2 ![branchEval B.φ₂ z, branchEval B.φ₃ z] := by
  rw [branchTail]

@[simp]
theorem branchTail_zero (B : SpaceInfinityBranch) (z : ℂ) :
    branchTail B z 0 = branchEval B.φ₂ z := by
  rw [branchTail_def]; rfl

@[simp]
theorem branchTail_one (B : SpaceInfinityBranch) (z : ℂ) :
    branchTail B z 1 = branchEval B.φ₃ z := by
  rw [branchTail_def]; rfl

/-- The point at infinity `P = (1 : m₂ : m₃ : 0) ∈ ℙ³(ℂ)` associated with a space infinity branch,
where `m_k = φ_k(0)`. -/
noncomputable def spaceInfinityPoint (B : SpaceInfinityBranch) : ℙ ℂ (Fin 4 → ℂ) :=
  Projectivization.mk ℂ ![1, puiseuxCoeff B.φ₂ 0, puiseuxCoeff B.φ₃ 0, 0]
    (by intro h; have := congrFun h 0; simp at this)

theorem spaceInfinityPoint_def (B : SpaceInfinityBranch) :
    spaceInfinityPoint B =
      Projectivization.mk ℂ ![1, puiseuxCoeff B.φ₂ 0, puiseuxCoeff B.φ₃ 0, 0]
        (by intro h; have := congrFun h 0; simp at this) := by
  rw [spaceInfinityPoint]

/-- The point at infinity `P = (1 : m₂ : 0) ∈ ℙ²(ℂ)` associated with a plane infinity branch. -/
noncomputable def planeInfinityPoint (Bp : PlaneInfinityBranch) : ℙ ℂ (Fin 3 → ℂ) :=
  Projectivization.mk ℂ ![1, puiseuxCoeff Bp.φ₂ 0, 0]
    (by intro h; have := congrFun h 0; simp at this)

theorem planeInfinityPoint_def (Bp : PlaneInfinityBranch) :
    planeInfinityPoint Bp =
      Projectivization.mk ℂ ![1, puiseuxCoeff Bp.φ₂ 0, 0]
        (by intro h; have := congrFun h 0; simp at this) := by
  rw [planeInfinityPoint]

/-- Minimal common ramification index `ν(B) = lcm(N₂, N₃)` of a space infinity branch `B`. -/
noncomputable def branchRamificationIndex (B : SpaceInfinityBranch) : ℕ+ :=
  ⟨Nat.lcm (ramificationIndex B.φ₂) (ramificationIndex B.φ₃),
    Nat.lcm_pos (ramificationIndex B.φ₂).property (ramificationIndex B.φ₃).property⟩

theorem branchRamificationIndex_def (B : SpaceInfinityBranch) :
    (branchRamificationIndex B : ℕ) =
      Nat.lcm (ramificationIndex B.φ₂) (ramificationIndex B.φ₃) := by
  rw [branchRamificationIndex]; rfl

/-- Degree of a space infinity branch `deg(B) = lcm(n₂, n₃)` where `n_k` is the minimal common
denominator of the non-negative-exponent terms of `r_k(z)`. -/
noncomputable def branchDegree (B : SpaceInfinityBranch) : ℕ+ :=
  ⟨Nat.lcm (ramificationIndex (truncNonneg B.φ₂)) (ramificationIndex (truncNonneg B.φ₃)),
    Nat.lcm_pos (ramificationIndex (truncNonneg B.φ₂)).property
      (ramificationIndex (truncNonneg B.φ₃)).property⟩

theorem branchDegree_def (B : SpaceInfinityBranch) :
    (branchDegree B : ℕ) =
      Nat.lcm (ramificationIndex (truncNonneg B.φ₂))
        (ramificationIndex (truncNonneg B.φ₃)) := by
  rw [branchDegree]; rfl

/-- Degree of a plane infinity branch `deg(B_p) = n₂`. -/
noncomputable def planeBranchDegree (Bp : PlaneInfinityBranch) : ℕ+ :=
  ramificationIndex (truncNonneg Bp.φ₂)

theorem planeBranchDegree_def (Bp : PlaneInfinityBranch) :
    planeBranchDegree Bp = ramificationIndex (truncNonneg Bp.φ₂) := by
  rw [planeBranchDegree]

/-- `deg(B) ∣ ν(B)`. -/
theorem branchDegree_dvd_ramificationIndex (B : SpaceInfinityBranch) :
    branchDegree B ∣ branchRamificationIndex B := by
  rw [PNat.dvd_iff, branchDegree_def, branchRamificationIndex_def]
  exact Nat.lcm_dvd
    ((PNat.dvd_iff.mp (ramificationIndex_truncNonneg_dvd B.φ₂)).trans (Nat.dvd_lcm_left _ _))
    ((PNat.dvd_iff.mp (ramificationIndex_truncNonneg_dvd B.φ₃)).trans (Nat.dvd_lcm_right _ _))

/-- `deg(B) ≤ ν(B)`. -/
theorem branchDegree_le_ramificationIndex (B : SpaceInfinityBranch) :
    (branchDegree B : ℕ) ≤ (branchRamificationIndex B : ℕ) :=
  Nat.le_of_dvd (branchRamificationIndex B).property
    (PNat.dvd_iff.mp (branchDegree_dvd_ramificationIndex B))

/-! ### Algebraic Curve Loci, Branch Membership, Convergence, and Hyperplane Degree -/

/-- Affine zero locus in `ℂ³` of an ideal `I ⊆ ℂ[x₁, x₂, x₃]`. -/
noncomputable def spaceCurveLocus (I : Ideal (MvPolynomial (Fin 3) ℂ)) : Set (Fin 3 → ℂ) :=
  MvPolynomial.zeroLocus ℂ I

@[simp]
theorem mem_spaceCurveLocus {I : Ideal (MvPolynomial (Fin 3) ℂ)} {x : Fin 3 → ℂ} :
    x ∈ spaceCurveLocus I ↔ ∀ p ∈ I, MvPolynomial.eval x p = 0 := by
  rw [spaceCurveLocus]
  simp [MvPolynomial.zeroLocus, MvPolynomial.aeval_def, MvPolynomial.eval₂_id]

/-- Affine zero locus in unitary `EuclideanSpace ℂ (Fin 3)`. -/
noncomputable def spaceCurveEuclidean (I : Ideal (MvPolynomial (Fin 3) ℂ)) :
    Set (EuclideanSpace ℂ (Fin 3)) :=
  (EuclideanSpace.equiv (Fin 3) ℂ) ⁻¹' spaceCurveLocus I

@[simp]
theorem mem_spaceCurveEuclidean {I : Ideal (MvPolynomial (Fin 3) ℂ)}
    {x : EuclideanSpace ℂ (Fin 3)} :
    x ∈ spaceCurveEuclidean I ↔ (fun i ↦ x i) ∈ spaceCurveLocus I := by
  rw [spaceCurveEuclidean]
  rfl

/-- Affine zero locus in `ℂ²` of a bivariate polynomial `f ∈ ℂ[x₁, x₂]`. -/
noncomputable def planeCurveLocus (f : MvPolynomial (Fin 2) ℂ) : Set (Fin 2 → ℂ) :=
  TauCeti.affineZeroLocus (fun _ : Unit ↦ f)

@[simp]
theorem mem_planeCurveLocus {f : MvPolynomial (Fin 2) ℂ} {x : Fin 2 → ℂ} :
    x ∈ planeCurveLocus f ↔ MvPolynomial.eval x f = 0 := by
  rw [planeCurveLocus]
  simp [TauCeti.mem_affineZeroLocus]

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Projective closure `C* ⊆ ℙ³(ℂ)` of `V(I)` via homogenization in the fourth coordinate `x₄`
(index `3 : Fin 4`). -/
noncomputable def projectiveClosure (I : Ideal (MvPolynomial (Fin 3) ℂ)) :
    Set (ℙ ℂ (Fin 4 → ℂ)) :=
  TauCeti.complexProjectiveZeroLocus
    (fun p : (I.homogenization 3).toIdeal ↦ (p : MvPolynomial (Fin 4) ℂ))

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem mem_projectiveClosure_iff {I : Ideal (MvPolynomial (Fin 3) ℂ)}
    {L : ℙ ℂ (Fin 4 → ℂ)} :
    L ∈ projectiveClosure I ↔
      ∀ (d : ℕ) (p : MvPolynomial (Fin 4) ℂ),
        p.IsHomogeneous d → TauCeti.dehomogenize 3 p ∈ I →
          ∀ v ∈ L.submodule, MvPolynomial.eval v p = 0 := by
  rw [projectiveClosure]
  simp only [TauCeti.mem_complexProjectiveZeroLocus, Subtype.forall]
  constructor
  · intro h d p hp hdeh v hv
    exact h p ((Ideal.mem_homogenization_iff_of_isHomogeneous hp).mpr hdeh) v hv
  · intro h p hp v hv
    rw [← MvPolynomial.sum_homogeneousComponent p, map_sum]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    exact h d (MvPolynomial.homogeneousComponent d p)
      (MvPolynomial.homogeneousComponent_isHomogeneous d p)
      (Ideal.mem_homogenization_iff.mp hp d) v hv

/-- `B` is an infinity branch of the space curve `V(I)` if there exists `M > 0` such that
`(z, r₂(z), r₃(z)) ∈ V(I)` for all `z ∈ ℂ` with `‖z‖ > M`. -/
def IsSpaceInfinityBranchOf (I : Ideal (MvPolynomial (Fin 3) ℂ))
    (B : SpaceInfinityBranch) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, M < ‖z‖ → spaceBranchCoords B z ∈ spaceCurveLocus I

theorem isSpaceInfinityBranchOf_iff (I : Ideal (MvPolynomial (Fin 3) ℂ))
    (B : SpaceInfinityBranch) :
    IsSpaceInfinityBranchOf I B ↔
      ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, M < ‖z‖ → spaceBranchCoords B z ∈ spaceCurveLocus I := by
  rw [IsSpaceInfinityBranchOf]

/-- `Bp` is an infinity branch of the plane curve `V(f)` if there exists `M > 0` such that
`(z, r₂(z)) ∈ V(f)` for all `z ∈ ℂ` with `‖z‖ > M`. -/
def IsPlaneInfinityBranchOf (f : MvPolynomial (Fin 2) ℂ) (Bp : PlaneInfinityBranch) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, M < ‖z‖ → planeBranchCoords Bp z ∈ planeCurveLocus f

theorem isPlaneInfinityBranchOf_iff (f : MvPolynomial (Fin 2) ℂ) (Bp : PlaneInfinityBranch) :
    IsPlaneInfinityBranchOf f Bp ↔
      ∃ M : ℝ, 0 < M ∧ ∀ z : ℂ, M < ‖z‖ → planeBranchCoords Bp z ∈ planeCurveLocus f := by
  rw [IsPlaneInfinityBranchOf]

/-- Two space infinity branches `B₁` and `B₂` **converge** if the unitary distance between
`(r₂(z), r₃(z))` and `(r̄₂(z), r̄₃(z))` tends to `0` as `‖z‖ → ∞`. -/
def BranchesConverge (B₁ B₂ : SpaceInfinityBranch) : Prop :=
  Tendsto (fun z : ℂ ↦ dist (branchTail B₁ z) (branchTail B₂ z)) (cobounded ℂ) (𝓝 0)

theorem branchesConverge_iff (B₁ B₂ : SpaceInfinityBranch) :
    BranchesConverge B₁ B₂ ↔
      Tendsto (fun z : ℂ ↦ dist (branchTail B₁ z) (branchTail B₂ z)) (cobounded ℂ) (𝓝 0) := by
  rw [BranchesConverge]

/-- Every space infinity branch converges to itself. -/
theorem branchesConverge_refl (B : SpaceInfinityBranch) : BranchesConverge B B := by
  rw [branchesConverge_iff]
  simp

/-- The curve `V(J)` **approaches** the branch `B` if `V(J)` is nonempty and
`Metric.infDist (z, r₂(z), r₃(z)) V(J) → 0` as `‖z‖ → ∞`.
Nonemptiness guards against the totalized default `Metric.infDist x ∅ = 0`. -/
def ApproachesAt (J : Ideal (MvPolynomial (Fin 3) ℂ)) (B : SpaceInfinityBranch) : Prop :=
  (spaceCurveLocus J).Nonempty ∧
    Tendsto (fun z : ℂ ↦ Metric.infDist (branchPoint B z) (spaceCurveEuclidean J))
      (cobounded ℂ) (𝓝 0)

theorem approachesAt_iff (J : Ideal (MvPolynomial (Fin 3) ℂ)) (B : SpaceInfinityBranch) :
    ApproachesAt J B ↔
      (spaceCurveLocus J).Nonempty ∧
        Tendsto (fun z : ℂ ↦ Metric.infDist (branchPoint B z) (spaceCurveEuclidean J))
          (cobounded ℂ) (𝓝 0) := by
  rw [ApproachesAt]

/-- Two space curves `V(I)` and `V(J)` **approach each other** if `V(J)` approaches `V(I)` at
some infinity branch `B` of `V(I)`. -/
def CurvesApproach (I J : Ideal (MvPolynomial (Fin 3) ℂ)) : Prop :=
  ∃ B : SpaceInfinityBranch, IsSpaceInfinityBranchOf I B ∧ ApproachesAt J B

theorem curvesApproach_iff (I J : Ideal (MvPolynomial (Fin 3) ℂ)) :
    CurvesApproach I J ↔
      ∃ B : SpaceInfinityBranch, IsSpaceInfinityBranchOf I B ∧ ApproachesAt J B := by
  rw [CurvesApproach]

/-- An affine hyperplane `{x ∈ ℂ³ | ∑ aᵢ xᵢ = b}` with `a ≠ 0`. -/
def IsAffineHyperplane (H : Set (Fin 3 → ℂ)) : Prop :=
  ∃ (a : Fin 3 → ℂ) (b : ℂ), a ≠ 0 ∧ H = {x : Fin 3 → ℂ | ∑ i : Fin 3, a i * x i = b}

theorem isAffineHyperplane_iff (H : Set (Fin 3 → ℂ)) :
    IsAffineHyperplane H ↔
      ∃ (a : Fin 3 → ℂ) (b : ℂ), a ≠ 0 ∧
        H = {x : Fin 3 → ℂ | ∑ i : Fin 3, a i * x i = b} := by
  rw [IsAffineHyperplane]

/-- The coordinate hyperplane `{x ∈ ℂ³ | x₀ = z}` is an affine hyperplane. -/
theorem isAffineHyperplane_coordZero (z : ℂ) :
    IsAffineHyperplane {x : Fin 3 → ℂ | x 0 = z} := by
  refine ⟨![1, 0, 0], z, ?_, ?_⟩
  · intro h; have := congrFun h 0; simp at this
  · ext x
    simp [Fin.sum_univ_three]

/-- Geometric hyperplane degree of a subset `S ⊆ ℂ³` in `ℕ∞`: the supremum of `(S ∩ H).encard`
over all affine hyperplanes `H ⊆ ℂ³` meeting `S` in finitely many points. -/
noncomputable def curveDegree (S : Set (Fin 3 → ℂ)) : ℕ∞ :=
  ⨆ (H : Set (Fin 3 → ℂ)) (_ : IsAffineHyperplane H) (_ : (S ∩ H).Finite), (S ∩ H).encard

theorem curveDegree_def (S : Set (Fin 3 → ℂ)) :
    curveDegree S =
      ⨆ (H : Set (Fin 3 → ℂ)) (_ : IsAffineHyperplane H) (_ : (S ∩ H).Finite),
        (S ∩ H).encard := by
  rw [curveDegree]

theorem le_curveDegree_of_inter_finite {S H : Set (Fin 3 → ℂ)}
    (hH : IsAffineHyperplane H) (hfin : (S ∩ H).Finite) :
    (S ∩ H).encard ≤ curveDegree S := by
  rw [curveDegree_def]
  exact le_iSup_of_le H (le_iSup_of_le hH (le_iSup_of_le hfin le_rfl))

theorem curveDegree_le_of_forall {S : Set (Fin 3 → ℂ)} {d : ℕ∞}
    (h : ∀ H, IsAffineHyperplane H → (S ∩ H).Finite → (S ∩ H).encard ≤ d) :
    curveDegree S ≤ d := by
  rw [curveDegree_def]
  exact iSup_le fun H ↦ iSup_le fun hH ↦ iSup_le fun hfin ↦ h H hH hfin

end AlgebraicGeometry
