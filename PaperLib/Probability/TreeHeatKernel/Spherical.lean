module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.Normed.Group.Tannery
public import TauCeti.Analysis.SpecialFunctions.Bessel.I
public import PaperLib.Probability.RandomWalk.LatticeWalk.HeatKernel

/-!
# Spherical Harmonic Analysis and CMS Heat Kernel Profile on Homogeneous Trees

Radial spherical harmonic analysis on a `(q + 1)`-regular homogeneous tree (`q ≥ 2`) and the
Cowling–Meda–Setti (CMS) heat kernel profile `treeHeatKernelProfile q t n`:
spectral symbols (`sphericalExponent`, `sphericalEigenvalue`, `realSphericalEigenvalue`,
`harishChandraC`, `plancherelDensity`), spherical functions (`sphericalFun`,
`imaginarySphericalFun`), Harish-Chandra expansion, radial recurrence, sharp bounds, ground-state
ratio asymptotics, and CMS (i)–(iii) in both `Real.besselI` and 1D lattice heat kernel
(`TauCeti.Probability.contSrw1D`, identical to `Lattice.heatKernel (1 / 2)`) forms.

## Main declarations

- `ProbabilityTheory.sphericalExponent`, `ProbabilityTheory.sphericalEigenvalue`,
  `ProbabilityTheory.realSphericalEigenvalue`, `ProbabilityTheory.harishChandraC`,
  `ProbabilityTheory.plancherelDensity`, `ProbabilityTheory.sphericalFun`,
  `ProbabilityTheory.imaginarySphericalFun` (with `_def` and `@[simp]` APIs).
- `ProbabilityTheory.sphericalEigenvalue_ofReal`,
  `ProbabilityTheory.plancherelDensity_eq_inv_normSq_harishChandraC`,
  `ProbabilityTheory.sphericalFun_eq_harishChandra`, `ProbabilityTheory.sphericalFun_recurrence`,
  `ProbabilityTheory.abs_sphericalFun_le`, `ProbabilityTheory.sphericalFun_zero_ratio_tendsto`,
  `ProbabilityTheory.imaginarySphericalFun_bounds`.
- `ProbabilityTheory.treeDiffusivity`, `ProbabilityTheory.treeHeatKernelProfile`,
  `ProbabilityTheory.treeHeatKernelProfile_eq_besselDiff`,
  `ProbabilityTheory.treeHeatKernelProfile_eq_contSrw1D_diff`,
  `ProbabilityTheory.treeHeatKernelProfile_eq_spectralIntegral`,
  `ProbabilityTheory.treeHeatKernelProfile_two_sided_bounds`,
  `ProbabilityTheory.treeHeatKernelProfile_two_sided_bounds_contSrw1D`,
  `ProbabilityTheory.treeHeatKernelProfile_pos`, `ProbabilityTheory.treeHeatKernelProfile_antitone`.

## References

* Edagardo Álvarez, Marina Murillo-Arcila, Rodrigo Ponce, Juan C. Pozo, *Logarithmic Bramson
  correction for Fisher--KPP equations on homogeneous trees*, arXiv:2609.33805 (2026) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Filter Topology Real Complex
open scoped BigOperators Real
namespace ProbabilityTheory

/-! ### Spectral Symbols, Harish-Chandra `c`-Function, and Spherical Functions -/

/-- The signed spherical exponent `δ_p = 1 / 2 - 1 / p` indexing `φ_{i δ_p}` on a homogeneous tree
(for `p ∈ [1, 2]`, `|δ_p| = 1 / p - 1 / 2`, and `imaginarySphericalFun` is even in `δ`). -/
@[expose] def sphericalExponent (p : ℝ) : ℝ := 1 / 2 - 1 / p
/-- Definitional expansion of `sphericalExponent`. -/
theorem sphericalExponent_def (p : ℝ) : sphericalExponent p = 1 / 2 - 1 / p := rfl
/-- At `p = 2`, `sphericalExponent 2 = 0`. -/
@[simp] theorem sphericalExponent_two : sphericalExponent 2 = 0 := by simp [sphericalExponent_def]
/-- At `p = 1`, `sphericalExponent 1 = -1 / 2`. -/
@[simp] theorem sphericalExponent_one : sphericalExponent 1 = -(1 / 2) := by
  rw [sphericalExponent_def]; ring
/-- Complex spherical eigenvalue `γ(z) = (q^{i z} + q^{-i z}) / (q^{1/2} + q^{-1/2})`. -/
@[expose] def sphericalEigenvalue (q : ℕ) (z : ℂ) : ℂ :=
  ((q : ℂ) ^ (Complex.I * z) + (q : ℂ) ^ (-Complex.I * z)) /
    ((q : ℂ) ^ (1 / 2 : ℂ) + (q : ℂ) ^ (-(1 / 2 : ℂ)))
/-- Definitional expansion of `sphericalEigenvalue`. -/
theorem sphericalEigenvalue_def (q : ℕ) (z : ℂ) :
    sphericalEigenvalue q z = ((q : ℂ) ^ (Complex.I * z) + (q : ℂ) ^ (-Complex.I * z)) /
      ((q : ℂ) ^ (1 / 2 : ℂ) + (q : ℂ) ^ (-(1 / 2 : ℂ))) := rfl
/-- Real spherical eigenvalue `γ(λ) = (2 √q / (q + 1)) cos(λ log q)`. -/
@[expose] def realSphericalEigenvalue (q : ℕ) (lam : ℝ) : ℝ :=
  (2 * Real.sqrt q / (q + 1)) * Real.cos (lam * Real.log q)
/-- Definitional expansion of `realSphericalEigenvalue`. -/
theorem realSphericalEigenvalue_def (q : ℕ) (lam : ℝ) :
    realSphericalEigenvalue q lam = (2 * Real.sqrt q / (q + 1)) * Real.cos (lam * Real.log q) := rfl
/-- At `λ = 0`, `realSphericalEigenvalue q 0 = 2 √q / (q + 1)`. -/
@[simp] theorem realSphericalEigenvalue_zero (q : ℕ) :
    realSphericalEigenvalue q 0 = 2 * Real.sqrt q / (q + 1) := by simp [realSphericalEigenvalue_def]
/-- Evenness of `realSphericalEigenvalue q`. -/
@[simp] theorem realSphericalEigenvalue_neg (q : ℕ) (lam : ℝ) :
    realSphericalEigenvalue q (-lam) = realSphericalEigenvalue q lam := by
  simp [realSphericalEigenvalue_def]
/-- Harish-Chandra's `c`-function on a `(q + 1)`-regular homogeneous tree. -/
@[expose] def harishChandraC (q : ℕ) (z : ℂ) : ℂ :=
  (1 / ((q : ℂ) ^ (1 / 2 : ℂ) + (q : ℂ) ^ (-(1 / 2 : ℂ)))) *
    (((q : ℂ) ^ (1 / 2 + Complex.I * z) - (q : ℂ) ^ (-(1 / 2) - Complex.I * z)) /
      ((q : ℂ) ^ (Complex.I * z) - (q : ℂ) ^ (-Complex.I * z)))
/-- Definitional expansion of `harishChandraC`. -/
theorem harishChandraC_def (q : ℕ) (z : ℂ) :
    harishChandraC q z = (1 / ((q : ℂ) ^ (1 / 2 : ℂ) + (q : ℂ) ^ (-(1 / 2 : ℂ)))) *
      (((q : ℂ) ^ (1 / 2 + Complex.I * z) - (q : ℂ) ^ (-(1 / 2) - Complex.I * z)) /
        ((q : ℂ) ^ (Complex.I * z) - (q : ℂ) ^ (-Complex.I * z))) := rfl
/-- Plancherel density `|c(λ)|^{-2} = 4 (q + 1)^2 sin^2(λ log q) / (q^2 + 1 - 2 q cos(2 λ log q))`.
-/
@[expose] def plancherelDensity (q : ℕ) (lam : ℝ) : ℝ :=
  4 * (q + 1 : ℝ) ^ 2 * (Real.sin (lam * Real.log q)) ^ 2 /
    ((q : ℝ) ^ 2 + 1 - 2 * q * Real.cos (2 * lam * Real.log q))
/-- Definitional expansion of `plancherelDensity`. -/
theorem plancherelDensity_def (q : ℕ) (lam : ℝ) :
    plancherelDensity q lam = 4 * (q + 1 : ℝ) ^ 2 * (Real.sin (lam * Real.log q)) ^ 2 /
      ((q : ℝ) ^ 2 + 1 - 2 * q * Real.cos (2 * lam * Real.log q)) := rfl
/-- At `λ = 0`, `plancherelDensity q 0 = 0`. -/
@[simp] theorem plancherelDensity_zero (q : ℕ) : plancherelDensity q 0 = 0 := by
  simp [plancherelDensity_def]
/-- Evenness of `plancherelDensity q`. -/
@[simp] theorem plancherelDensity_neg (q : ℕ) (lam : ℝ) :
    plancherelDensity q (-lam) = plancherelDensity q lam := by
  simp [plancherelDensity_def, mul_comm, Real.sin_neg, Real.cos_neg]
/-- Real spherical function `φ_λ(n)` on a `(q + 1)`-regular homogeneous tree at distance `n`. -/
@[expose] def sphericalFun (q : ℕ) (lam : ℝ) (n : ℕ) : ℝ :=
  if Real.sin (lam * Real.log q) = 0 then
    (Real.cos (lam * Real.log q)) ^ n * (q : ℝ) ^ (-(n : ℝ) / 2) *
      (1 + ((q : ℝ) - 1) / (q + 1) * n)
  else
    (q : ℝ) ^ (-(n : ℝ) / 2) *
      ((q : ℝ) / (q + 1) * Real.sin ((n + 1 : ℕ) * lam * Real.log q) /
          Real.sin (lam * Real.log q) -
        1 / ((q : ℝ) + 1) * Real.sin ((n - 1 : ℤ) * lam * Real.log q) /
          Real.sin (lam * Real.log q))
/-- Definitional expansion of `sphericalFun`. -/
theorem sphericalFun_def (q : ℕ) (lam : ℝ) (n : ℕ) :
    sphericalFun q lam n = if Real.sin (lam * Real.log q) = 0 then
      (Real.cos (lam * Real.log q)) ^ n * (q : ℝ) ^ (-(n : ℝ) / 2) *
        (1 + ((q : ℝ) - 1) / (q + 1) * n)
    else
      (q : ℝ) ^ (-(n : ℝ) / 2) *
        ((q : ℝ) / (q + 1) * Real.sin ((n + 1 : ℕ) * lam * Real.log q) /
            Real.sin (lam * Real.log q) -
          1 / ((q : ℝ) + 1) * Real.sin ((n - 1 : ℤ) * lam * Real.log q) /
            Real.sin (lam * Real.log q)) := rfl
/-- Imaginary spherical function `φ_{i δ}(n)` on a `(q + 1)`-regular homogeneous tree. -/
@[expose] def imaginarySphericalFun (q : ℕ) (δ : ℝ) (n : ℕ) : ℝ :=
  if δ = 0 then sphericalFun q 0 n
  else
    (q : ℝ) ^ (-(n : ℝ) / 2) *
      ((Real.sqrt q * ((q : ℝ) ^ (1 / 2 + δ) - (q : ℝ) ^ (-(1 / 2) - δ)) /
          ((q + 1 : ℝ) * ((q : ℝ) ^ δ - (q : ℝ) ^ (-δ)))) * (q : ℝ) ^ ((n : ℝ) * δ) +
        (Real.sqrt q * ((q : ℝ) ^ (1 / 2 - δ) - (q : ℝ) ^ (-(1 / 2) + δ)) /
          ((q + 1 : ℝ) * ((q : ℝ) ^ (-δ) - (q : ℝ) ^ δ))) * (q : ℝ) ^ (-(n : ℝ) * δ))
/-- Definitional expansion of `imaginarySphericalFun`. -/
theorem imaginarySphericalFun_def (q : ℕ) (δ : ℝ) (n : ℕ) :
    imaginarySphericalFun q δ n = if δ = 0 then sphericalFun q 0 n
    else
      (q : ℝ) ^ (-(n : ℝ) / 2) *
        ((Real.sqrt q * ((q : ℝ) ^ (1 / 2 + δ) - (q : ℝ) ^ (-(1 / 2) - δ)) /
            ((q + 1 : ℝ) * ((q : ℝ) ^ δ - (q : ℝ) ^ (-δ)))) * (q : ℝ) ^ ((n : ℝ) * δ) +
          (Real.sqrt q * ((q : ℝ) ^ (1 / 2 - δ) - (q : ℝ) ^ (-(1 / 2) + δ)) /
            ((q + 1 : ℝ) * ((q : ℝ) ^ (-δ) - (q : ℝ) ^ δ))) * (q : ℝ) ^ (-(n : ℝ) * δ)) := rfl

/-! ### Basic `@[simp]` Identities and Auxiliary Lemmas -/

private lemma q_pos {q : ℕ} (hq : 2 ≤ q) : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
private lemma one_lt_q {q : ℕ} (hq : 2 ≤ q) : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
private lemma qm1_pos {q : ℕ} (hq : 2 ≤ q) : (0 : ℝ) < (q : ℝ) - 1 := sub_pos.mpr (one_lt_q hq)
private lemma log_q_pos {q : ℕ} (hq : 2 ≤ q) : 0 < Real.log q := Real.log_pos (one_lt_q hq)
private abbrev eI (α : ℝ) : ℂ := Complex.exp ((α : ℂ) * Complex.I)
private lemma eI_add (α β : ℝ) : eI α * eI β = eI (α + β) := by
  simp only [eI, ← Complex.exp_add]; congr 1; push_cast; ring
private lemma eI_sub_neg (α : ℝ) : eI α - eI (-α) = 2 * Complex.I * (Real.sin α : ℂ) := by
  simp only [eI, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring
private lemma eI_add_neg (α : ℝ) : eI α + eI (-α) = 2 * (Real.cos α : ℂ) := by
  simp only [eI, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]; push_cast; ring
private lemma eI_conj (α : ℝ) : starRingEnd ℂ (eI α) = eI (-α) := by
  simp only [eI, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1; push_cast; ring
private lemma rpow_sub_rpow_neg_ne_zero {q : ℕ} (hq : 2 ≤ q) {δ : ℝ} (hδ : δ ≠ 0) :
    (q : ℝ) ^ δ - (q : ℝ) ^ (-δ) ≠ 0 := fun h => hδ <| by
  have := (Real.strictMono_rpow_of_base_gt_one (one_lt_q hq)).injective (sub_eq_zero.mp h); linarith
private lemma q_rpow_half (q : ℕ) : (q : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt q :=
  (Real.sqrt_eq_rpow (q : ℝ)).symm
private lemma q_rpow_neg_half {q : ℕ} (hq : 2 ≤ q) :
    (q : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt q)⁻¹ := by rw [Real.rpow_neg (q_pos hq).le, q_rpow_half]
private lemma q_rpow_half_add {q : ℕ} (hq : 2 ≤ q) (δ : ℝ) :
    (q : ℝ) ^ (1 / 2 + δ) = Real.sqrt q * (q : ℝ) ^ δ := by
  rw [Real.rpow_add (q_pos hq), q_rpow_half]
private lemma q_rpow_neg_half_add {q : ℕ} (hq : 2 ≤ q) (δ : ℝ) :
    (q : ℝ) ^ (-(1 / 2) + δ) = (Real.sqrt q)⁻¹ * (q : ℝ) ^ δ := by
  rw [Real.rpow_add (q_pos hq), q_rpow_neg_half hq]
private lemma q_rpow_neg_nat {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    (q : ℝ) ^ (-(k : ℝ)) = ((q : ℝ)⁻¹) ^ k := by
  rw [Real.rpow_neg (q_pos hq).le, Real.rpow_natCast, inv_pow]

/-- Normalization at distance zero: `φ_λ(0) = 1`. -/
@[simp] theorem sphericalFun_zero_dist (q : ℕ) (lam : ℝ) : sphericalFun q lam 0 = 1 := by
  rw [sphericalFun_def]; split_ifs with h
  · simp
  · have hq : ((q : ℝ) + 1) ≠ 0 := by positivity
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, one_mul, zero_add, Nat.cast_one,
      zero_sub, Int.cast_neg, Int.cast_one, neg_mul, Real.sin_neg]; field_simp; ring
/-- Ground spherical function `φ_0(n) = q^{-n/2} (1 + ((q - 1)/(q + 1)) n)`. -/
@[simp] theorem sphericalFun_zero_param (q : ℕ) (n : ℕ) :
    sphericalFun q 0 n = (q : ℝ) ^ (-(n : ℝ) / 2) * (1 + ((q : ℝ) - 1) / (q + 1) * n) := by
  simp [sphericalFun_def]
/-- Evenness of `sphericalFun` in the spectral parameter `λ`. -/
@[simp] theorem sphericalFun_neg (q : ℕ) (lam : ℝ) (n : ℕ) :
    sphericalFun q (-lam) n = sphericalFun q lam n := by
  rw [sphericalFun_def, sphericalFun_def]
  have hsin : Real.sin (-lam * Real.log q) = -Real.sin (lam * Real.log q) := by
    rw [neg_mul, Real.sin_neg]
  by_cases h : Real.sin (lam * Real.log q) = 0
  · simp [h]
  · rw [ite_eq_right (by rw [hsin]; exact neg_ne_zero.mpr h), ite_eq_right h, hsin,
      show ((n + 1 : ℕ) : ℝ) * (-lam) * Real.log q =
        -(((n + 1 : ℕ) : ℝ) * lam * Real.log q) by ring,
      show ((n - 1 : ℤ) : ℝ) * (-lam) * Real.log q =
        -(((n - 1 : ℤ) : ℝ) * lam * Real.log q) by ring, Real.sin_neg, Real.sin_neg]; ring
/-- At `δ = 0`, `imaginarySphericalFun q 0 n = sphericalFun q 0 n`. -/
@[simp] theorem imaginarySphericalFun_zero_param (q : ℕ) (n : ℕ) :
    imaginarySphericalFun q 0 n = sphericalFun q 0 n := by simp [imaginarySphericalFun_def]
/-- Evenness of `imaginarySphericalFun` in `δ`. -/
@[simp] theorem imaginarySphericalFun_neg (q : ℕ) (δ : ℝ) (n : ℕ) :
    imaginarySphericalFun q (-δ) n = imaginarySphericalFun q δ n := by
  rw [imaginarySphericalFun_def, imaginarySphericalFun_def]
  by_cases hδ : δ = 0
  · simp [hδ]
  · rw [ite_eq_right (neg_ne_zero.mpr hδ), ite_eq_right hδ]
    congr 1; simp only [neg_neg, mul_neg, sub_neg_eq_add]; rw [add_comm]
    congr 2 <;> congr 1 <;> ring_nf
/-- Normalization of `imaginarySphericalFun` at distance zero: `φ_{i δ}(0) = 1` for `2 ≤ q`. -/
@[simp] theorem imaginarySphericalFun_zero_dist {q : ℕ} (hq : 2 ≤ q) (δ : ℝ) :
    imaginarySphericalFun q δ 0 = 1 := by
  rw [imaginarySphericalFun_def]
  by_cases hδ : δ = 0
  · simp [hδ]
  · rw [ite_eq_right hδ]
    have hq0 := q_pos hq; have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
    have hdiff := rpow_sub_rpow_neg_ne_zero hq hδ
    have hsq0 : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, zero_mul, one_mul, mul_one]
    rw [q_rpow_half_add hq, show -(1 / 2 : ℝ) - δ = -(1 / 2 : ℝ) + (-δ) by ring,
      q_rpow_neg_half_add hq, sub_eq_add_neg (1 / 2 : ℝ), q_rpow_half_add hq,
      q_rpow_neg_half_add hq,
      show (q : ℝ) ^ (-δ) - (q : ℝ) ^ δ = -((q : ℝ) ^ δ - (q : ℝ) ^ (-δ)) by ring]
    field_simp [hq1, hdiff, hsq0]; rw [Real.sq_sqrt hq0.le]; ring
/-- At `δ = 1 / 2`, `φ_{i / 2}(n) = 1`. -/
theorem imaginarySphericalFun_half {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    imaginarySphericalFun q (1 / 2) n = 1 := by
  rw [imaginarySphericalFun_def, ite_eq_right (by norm_num)]
  have hq0 := q_pos hq; have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
  have hqm1 := (qm1_pos hq).ne'; have hsq0 : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
  have hsub : Real.sqrt q - (Real.sqrt q)⁻¹ ≠ 0 := by
    rw [← q_rpow_neg_half hq, ← q_rpow_half]; exact rpow_sub_rpow_neg_ne_zero hq (by norm_num)
  have hpow : (q : ℝ) ^ (-(n : ℝ) / 2) * (q : ℝ) ^ ((n : ℝ) * (1 / 2)) = 1 := by
    rw [← Real.rpow_add hq0, show -(n : ℝ) / 2 + (n : ℝ) * (1 / 2) = 0 by ring, Real.rpow_zero]
  rw [show (q : ℝ) ^ (1 / 2 - 1 / 2 : ℝ) - (q : ℝ) ^ (-(1 / 2) + 1 / 2 : ℝ) = 0 by norm_num,
    mul_zero, zero_div, zero_mul, add_zero,
    show (q : ℝ) ^ (1 / 2 + 1 / 2 : ℝ) = (q : ℝ) by norm_num,
    show (q : ℝ) ^ (-(1 / 2) - 1 / 2 : ℝ) = (q : ℝ)⁻¹ by
      rw [show -(1 / 2 : ℝ) - 1 / 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one],
    q_rpow_neg_half hq, q_rpow_half, mul_comm (_ / _), ← mul_assoc, hpow, one_mul]
  field_simp [hq0.ne', hq1, hsq0, hsub]; rw [Real.sq_sqrt hq0.le]; field_simp [hqm1]; ring
/-- At `δ = -1 / 2`, `φ_{-i / 2}(n) = 1`. -/
theorem imaginarySphericalFun_neg_half {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    imaginarySphericalFun q (-(1 / 2)) n = 1 := by
  rw [imaginarySphericalFun_neg, imaginarySphericalFun_half hq]

/-! ### Complex Spectral Symbols, Plancherel Density, and Harish-Chandra Expansion -/

private lemma cpow_q_eq_exp {q : ℕ} (hq : 2 ≤ q) (w : ℂ) :
    (q : ℂ) ^ w = Complex.exp (w * (Real.log q : ℂ)) := by
  have hq0 := q_pos hq; rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hq0.ne'), mul_comm]
  congr 2; rw [← Complex.ofReal_natCast, Complex.ofReal_log hq0.le]
private lemma cpow_q_ofReal {q : ℕ} (hq : 2 ≤ q) (r : ℝ) :
    (q : ℂ) ^ (r : ℂ) = (((q : ℝ) ^ r : ℝ) : ℂ) := by
  rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (q_pos hq).le]
private lemma cpow_q_half_add_neg_half {q : ℕ} (hq : 2 ≤ q) :
    (q : ℂ) ^ (1 / 2 : ℂ) + (q : ℂ) ^ (-(1 / 2 : ℂ)) = (((q : ℝ) + 1) / Real.sqrt q : ℝ) := by
  have hq0 := q_pos hq; have hsq0 : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
  rw [show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    cpow_q_ofReal hq, cpow_q_ofReal hq, q_rpow_half, q_rpow_neg_half hq]
  exact_mod_cast (show Real.sqrt q + (Real.sqrt q)⁻¹ = ((q : ℝ) + 1) / Real.sqrt q by
    field_simp [hsq0]; rw [Real.sq_sqrt hq0.le])
private lemma cpow_q_I_mul {q : ℕ} (hq : 2 ≤ q) (s : ℝ) :
    (q : ℂ) ^ (Complex.I * (s : ℂ)) = eI (s * Real.log q) := by
  rw [cpow_q_eq_exp hq]; congr 1; push_cast; ring
private lemma cpow_q_neg_I_mul {q : ℕ} (hq : 2 ≤ q) (s : ℝ) :
    (q : ℂ) ^ (-Complex.I * (s : ℂ)) = eI (-(s * Real.log q)) := by
  rw [cpow_q_eq_exp hq]; congr 1; push_cast; ring
private lemma harishChandraC_ofReal_eq {q : ℕ} (hq : 2 ≤ q) (s : ℝ) :
    harishChandraC q (s : ℂ) = ((Real.sqrt q / ((q : ℝ) + 1) : ℝ) : ℂ) *
      (((Real.sqrt q : ℂ) * eI (s * Real.log q) -
        (((Real.sqrt q)⁻¹ : ℝ) : ℂ) * eI (-(s * Real.log q))) /
      (2 * Complex.I * (Real.sin (s * Real.log q) : ℂ))) := by
  have hq0 := q_pos hq; have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
  have hsq0 : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
  rw [harishChandraC_def, cpow_q_half_add_neg_half hq,
    show (1 : ℂ) / ((((q : ℝ) + 1) / Real.sqrt q : ℝ) : ℂ) =
      ((Real.sqrt q / ((q : ℝ) + 1) : ℝ) : ℂ) by push_cast; field_simp [hsq0, hq1],
    cpow_q_I_mul hq, cpow_q_neg_I_mul hq, eI_sub_neg]
  congr 2
  have ha : (q : ℂ) ^ (1 / 2 + Complex.I * (s : ℂ)) = (Real.sqrt q : ℂ) * eI (s * Real.log q) := by
    rw [cpow_q_eq_exp hq, add_mul, Complex.exp_add, ← cpow_q_eq_exp hq,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, cpow_q_ofReal hq, q_rpow_half]
    congr 2; push_cast; ring
  have hb : (q : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * (s : ℂ)) =
      (((Real.sqrt q)⁻¹ : ℝ) : ℂ) * eI (-(s * Real.log q)) := by
    rw [cpow_q_eq_exp hq, show (-(1 / 2 : ℂ) - Complex.I * (s : ℂ)) * (Real.log q : ℂ) =
        (-(1 / 2 : ℂ)) * (Real.log q : ℂ) + ((-(s * Real.log q) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_add, ← cpow_q_eq_exp hq,
      show -(1 / 2 : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) by norm_num, cpow_q_ofReal hq,
      q_rpow_neg_half hq]
  rw [ha, hb]

/-- For real `λ`, `sphericalEigenvalue q λ = (realSphericalEigenvalue q λ : ℂ)`. -/
theorem sphericalEigenvalue_ofReal {q : ℕ} (hq : 2 ≤ q) (lam : ℝ) :
    sphericalEigenvalue q (lam : ℂ) = (realSphericalEigenvalue q lam : ℂ) := by
  rw [sphericalEigenvalue_def, realSphericalEigenvalue_def, cpow_q_I_mul hq, cpow_q_neg_I_mul hq,
    eI_add_neg, cpow_q_half_add_neg_half hq]
  have hsq0 : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr (q_pos hq)).ne'
  have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
  push_cast; field_simp [hsq0, hq1]
/-- Positivity of the Plancherel denominator for `2 ≤ q`. -/
theorem plancherelDenom_pos {q : ℕ} (hq : 2 ≤ q) (θ : ℝ) :
    0 < (q : ℝ) ^ 2 + 1 - 2 * q * Real.cos (2 * θ) := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  nlinarith [Real.cos_le_one (2 * θ)]
/-- `plancherelDensity q λ = (‖harishChandraC q λ‖ ^ 2)⁻¹` whenever `sin(λ log q) ≠ 0`. -/
theorem plancherelDensity_eq_inv_normSq_harishChandraC {q : ℕ} (hq : 2 ≤ q) {lam : ℝ}
    (hsin : Real.sin (lam * Real.log q) ≠ 0) :
    plancherelDensity q lam = (‖harishChandraC q (lam : ℂ)‖ ^ 2)⁻¹ := by
  have hq0 := q_pos hq; have hq1 : (0 : ℝ) < q + 1 := by positivity
  have hsq0 : (0 : ℝ) < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsq : Real.sqrt q ^ 2 = (q : ℝ) := Real.sq_sqrt hq0.le; set θ : ℝ := lam * Real.log q
  have hnum : ‖(Real.sqrt q : ℂ) * eI θ - (((Real.sqrt q)⁻¹ : ℝ) : ℂ) * eI (-θ)‖ ^ 2 =
      ((q : ℝ) ^ 2 + 1 - 2 * q * Real.cos (2 * θ)) / q := by
    rw [Complex.sq_norm, Complex.normSq_apply, eI, eI, Complex.exp_ofReal_mul_I,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.neg_re, Complex.neg_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one,
      Complex.ofReal_neg]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    rw [Real.cos_two_mul' θ]; field_simp [hsq0.ne', hq0.ne']; rw [hsq]
    linear_combination ((q : ℝ) + (q : ℝ) ^ 3) * hcs
  have hden : ‖(2 : ℂ) * Complex.I * (Real.sin θ : ℂ)‖ ^ 2 = 4 * Real.sin θ ^ 2 := by
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      show ‖(2 : ℂ)‖ = 2 by norm_num, mul_one, mul_pow, sq_abs]; ring
  have hpref : ‖((Real.sqrt q / ((q : ℝ) + 1) : ℝ) : ℂ)‖ ^ 2 = (q : ℝ) / ((q : ℝ) + 1) ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, hsq]
  have hc : ‖harishChandraC q (lam : ℂ)‖ ^ 2 =
      ((q : ℝ) ^ 2 + 1 - 2 * q * Real.cos (2 * θ)) / (4 * (q + 1 : ℝ) ^ 2 * Real.sin θ ^ 2) := by
    rw [harishChandraC_ofReal_eq hq lam, norm_mul, mul_pow, hpref, norm_div, div_pow, hnum, hden]
    field_simp [hq0.ne', hq1.ne', hsin]
  rw [hc, inv_div, plancherelDensity_def]; simp only [θ, mul_assoc]
/-- Alternative trigonometric form of `plancherelDensity` in terms of `sin²` and `cos²`. -/
theorem plancherelDensity_eq_sin_cos (q : ℕ) (lam : ℝ) :
    plancherelDensity q lam = 4 * (q + 1 : ℝ) ^ 2 * (Real.sin (lam * Real.log q)) ^ 2 /
      (((q : ℝ) + 1) ^ 2 * (Real.sin (lam * Real.log q)) ^ 2 +
        ((q : ℝ) - 1) ^ 2 * (Real.cos (lam * Real.log q)) ^ 2) := by
  rw [plancherelDensity_def]; congr 1
  rw [show 2 * lam * Real.log q = 2 * (lam * Real.log q) by ring, Real.cos_two_mul']
  nlinarith [Real.sin_sq_add_cos_sq (lam * Real.log q)]
/-- Nonnegativity of `plancherelDensity q lam` for `2 ≤ q`. -/
theorem plancherelDensity_nonneg {q : ℕ} (hq : 2 ≤ q) (lam : ℝ) : 0 ≤ plancherelDensity q lam := by
  rw [plancherelDensity_def]; exact div_nonneg (by positivity)
    (by simpa [mul_assoc] using (plancherelDenom_pos hq (lam * Real.log q)).le)

/-- Harish-Chandra expansion: for `2 ≤ q` and `sin(λ log q) ≠ 0`,
`(sphericalFun q λ n : ℂ) = c(λ) q^{(-1/2 + i λ) n} + c(-λ) q^{(-1/2 - i λ) n}`. -/
theorem sphericalFun_eq_harishChandra {q : ℕ} (hq : 2 ≤ q) {lam : ℝ}
    (hsin : Real.sin (lam * Real.log q) ≠ 0) (n : ℕ) :
    (sphericalFun q lam n : ℂ) =
      harishChandraC q (lam : ℂ) * (q : ℂ) ^ ((-1 / 2 + Complex.I * (lam : ℂ)) * (n : ℂ)) +
      harishChandraC q (-(lam : ℂ)) * (q : ℂ) ^ ((-1 / 2 - Complex.I * (lam : ℂ)) * (n : ℂ)) := by
  have hq0 := q_pos hq; have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
  have hsq0 : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
  set θ : ℝ := lam * Real.log q; set P : ℝ := (q : ℝ) ^ (-(n : ℝ) / 2)
  have hqn : (q : ℂ) ^ (-(n : ℂ) / 2) = (P : ℂ) := by
    rw [show -(n : ℂ) / 2 = ((-(n : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring, cpow_q_ofReal hq]
  have hpow : ∀ s : ℝ, (q : ℂ) ^ ((-1 / 2 + Complex.I * (s : ℂ)) * (n : ℂ)) =
      (P : ℂ) * eI (n * (s * Real.log q)) := fun s => by
    rw [cpow_q_eq_exp hq, show (-1 / 2 + Complex.I * (s : ℂ)) * (n : ℂ) * (Real.log q : ℂ) =
        (-(n : ℂ) / 2) * (Real.log q : ℂ) + (((n : ℝ) * (s * Real.log q) : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_add, ← cpow_q_eq_exp hq, hqn]
  have hpow_m : (q : ℂ) ^ ((-1 / 2 - Complex.I * (lam : ℂ)) * (n : ℂ)) =
      (P : ℂ) * eI (-(n * θ)) := by
    simpa only [θ, neg_mul, mul_neg, Complex.ofReal_neg, ← sub_eq_add_neg] using hpow (-lam)
  rw [hpow lam, hpow_m, harishChandraC_ofReal_eq hq lam,
    show -(lam : ℂ) = ((-lam : ℝ) : ℂ) by push_cast; ring, harishChandraC_ofReal_eq hq (-lam)]
  simp only [neg_mul, Real.sin_neg, Complex.ofReal_neg, neg_neg]
  change (sphericalFun q lam n : ℂ) = _; rw [sphericalFun_def, ite_eq_right hsin]
  have hcomb :
      ((Real.sqrt q : ℂ) * eI θ - (((Real.sqrt q)⁻¹ : ℝ) : ℂ) * eI (-θ)) * eI (n * θ) -
      ((Real.sqrt q : ℂ) * eI (-θ) - (((Real.sqrt q)⁻¹ : ℝ) : ℂ) * eI θ) * eI (-(n * θ)) =
      2 * Complex.I * ((Real.sqrt q : ℂ) * (Real.sin (((n + 1 : ℕ) : ℝ) * θ) : ℂ) -
        (((Real.sqrt q)⁻¹ : ℝ) : ℂ) * (Real.sin (((n - 1 : ℤ) : ℝ) * θ) : ℂ)) := by
    calc
      _ = (Real.sqrt q : ℂ) * (eI θ * eI (n * θ) - eI (-θ) * eI (-(n * θ))) -
          (((Real.sqrt q)⁻¹ : ℝ) : ℂ) * (eI (-θ) * eI (n * θ) - eI θ * eI (-(n * θ))) := by ring
      _ = (Real.sqrt q : ℂ) * (eI (((n + 1 : ℕ) : ℝ) * θ) - eI (-(((n + 1 : ℕ) : ℝ) * θ))) -
          (((Real.sqrt q)⁻¹ : ℝ) : ℂ) *
            (eI (((n - 1 : ℤ) : ℝ) * θ) - eI (-(((n - 1 : ℤ) : ℝ) * θ))) := by
        simp only [eI_add]; congr 2 <;> congr 1 <;> congr 1 <;> push_cast <;> ring
      _ = _ := by rw [eI_sub_neg, eI_sub_neg]; ring
  have h2I : (2 : ℂ) * Complex.I * (Real.sin θ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (by exact_mod_cast hsin)
  have hstep :
      (((Real.sqrt q / ((q : ℝ) + 1) : ℝ) : ℂ) *
          (((Real.sqrt q : ℂ) * eI θ - (((Real.sqrt q)⁻¹ : ℝ) : ℂ) * eI (-θ)) /
            (2 * Complex.I * (Real.sin θ : ℂ))) * ((P : ℂ) * eI (n * θ)) +
        ((Real.sqrt q / ((q : ℝ) + 1) : ℝ) : ℂ) *
          (((Real.sqrt q : ℂ) * eI (-θ) - (((Real.sqrt q)⁻¹ : ℝ) : ℂ) * eI θ) /
            (2 * Complex.I * -(Real.sin θ : ℂ))) * ((P : ℂ) * eI (-(n * θ)))) =
      (P : ℂ) * ((Real.sqrt q / ((q : ℝ) + 1) : ℝ) : ℂ) *
        ((((Real.sqrt q : ℂ) * eI θ - (((Real.sqrt q)⁻¹ : ℝ) : ℂ) * eI (-θ)) * eI (n * θ) -
          ((Real.sqrt q : ℂ) * eI (-θ) - (((Real.sqrt q)⁻¹ : ℝ) : ℂ) * eI θ) * eI (-(n * θ))) /
          (2 * Complex.I * (Real.sin θ : ℂ))) := by field_simp [h2I]; ring
  rw [hstep, hcomb, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
  have hreal : P * ((q : ℝ) / ((q : ℝ) + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * θ) / Real.sin θ -
        1 / ((q : ℝ) + 1) * Real.sin (((n - 1 : ℤ) : ℝ) * θ) / Real.sin θ) =
      P * (Real.sqrt q / ((q : ℝ) + 1)) * ((Real.sqrt q * Real.sin (((n + 1 : ℕ) : ℝ) * θ) -
        (Real.sqrt q)⁻¹ * Real.sin (((n - 1 : ℤ) : ℝ) * θ)) / Real.sin θ) := by
    field_simp [hsq0, hq1, hsin]; rw [Real.sq_sqrt hq0.le]; ring
  have hrealC :
      ((P * ((q : ℝ) / ((q : ℝ) + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * θ) / Real.sin θ -
        1 / ((q : ℝ) + 1) * Real.sin (((n - 1 : ℤ) : ℝ) * θ) / Real.sin θ) : ℝ) : ℂ) =
      (P : ℂ) * ((Real.sqrt q / ((q : ℝ) + 1) : ℝ) : ℂ) *
        (((Real.sqrt q : ℂ) * (Real.sin (((n + 1 : ℕ) : ℝ) * θ) : ℂ) -
          (((Real.sqrt q)⁻¹ : ℝ) : ℂ) * (Real.sin (((n - 1 : ℤ) : ℝ) * θ) : ℂ)) /
          (Real.sin θ : ℂ)) := by exact_mod_cast hreal
  simpa only [P, θ, mul_assoc] using hrealC

/-! ### Positive-Coefficient Cosine Expansion, Recurrence, and Sharp Bounds -/

private lemma sin_mul_sum_cos (θ : ℝ) (m : ℕ) :
    Real.sin θ * (∑ j ∈ Finset.range (m + 1), Real.cos (((m : ℝ) - 2 * (j : ℝ)) * θ)) =
      Real.sin (((m + 1 : ℕ) : ℝ) * θ) := by
  have htel : ∀ j : ℕ, 2 * Real.sin θ * Real.cos (((m : ℝ) - 2 * (j : ℝ)) * θ) =
      Real.sin (((m : ℝ) + 1 - 2 * (j : ℝ)) * θ) -
        Real.sin (((m : ℝ) + 1 - 2 * ((j + 1 : ℕ) : ℝ)) * θ) := fun j => by
    have h1 := Real.sin_add (((m : ℝ) - 2 * (j : ℝ)) * θ) θ
    have h2 := Real.sin_sub (((m : ℝ) - 2 * (j : ℝ)) * θ) θ
    rw [show ((m : ℝ) - 2 * (j : ℝ)) * θ + θ = ((m : ℝ) + 1 - 2 * (j : ℝ)) * θ by ring] at h1
    rw [show ((m : ℝ) - 2 * (j : ℝ)) * θ - θ =
      ((m : ℝ) + 1 - 2 * ((j + 1 : ℕ) : ℝ)) * θ by push_cast; ring] at h2; linarith
  have hsum : 2 * (Real.sin θ * (∑ j ∈ Finset.range (m + 1),
      Real.cos (((m : ℝ) - 2 * (j : ℝ)) * θ))) = 2 * Real.sin (((m + 1 : ℕ) : ℝ) * θ) := by
    rw [← mul_assoc, Finset.mul_sum]; simp_rw [htel]
    rw [Finset.sum_range_sub' (fun j : ℕ => Real.sin (((m : ℝ) + 1 - 2 * (j : ℝ)) * θ)) (m + 1),
      show ((m : ℝ) + 1 - 2 * ((0 : ℕ) : ℝ)) * θ = ((m + 1 : ℕ) : ℝ) * θ by push_cast; ring,
      show ((m : ℝ) + 1 - 2 * ((m + 1 : ℕ) : ℝ)) * θ = -(((m + 1 : ℕ) : ℝ) * θ) by
        push_cast; ring, Real.sin_neg]; ring
  linarith

/-- Positive-coefficient cosine expansion of `sphericalFun q lam (n + 1)` for all `lam : ℝ`. -/
theorem sphericalFun_succ_eq_sum_cos (q : ℕ) (lam : ℝ) (n : ℕ) :
    sphericalFun q lam (n + 1) = (q : ℝ) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
      ((q : ℝ) / (q + 1) * (2 * Real.cos (((n + 1 : ℕ) : ℝ) * (lam * Real.log q))) +
        ((q : ℝ) - 1) / (q + 1) *
          ∑ j ∈ Finset.range n,
            Real.cos ((((n - 1 : ℤ) : ℝ) - 2 * (j : ℝ)) * (lam * Real.log q))) := by
  set θ : ℝ := lam * Real.log q; have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
  by_cases hsin : Real.sin θ = 0
  · rw [sphericalFun_def, ite_eq_left hsin]
    have hcos_pm : Real.cos θ = 1 ∨ Real.cos θ = -1 :=
      sq_eq_one_iff.mp (by nlinarith [Real.sin_sq_add_cos_sq θ, hsin])
    have hcos_nat : ∀ m : ℕ, Real.cos ((m : ℝ) * θ) = (Real.cos θ) ^ m := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [show ((m + 1 : ℕ) : ℝ) * θ = (m : ℝ) * θ + θ by push_cast; ring,
          Real.cos_add, hsin, mul_zero, sub_zero, ih, pow_succ]
    have hcos_int : ∀ k : ℤ, Real.cos ((k : ℝ) * θ) = (Real.cos θ) ^ k.natAbs := fun k => by
      rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩
      · simpa using hcos_nat m
      · simpa [neg_mul, Real.cos_neg] using hcos_nat m
    have hsum_cos : (∑ j ∈ Finset.range n, Real.cos ((((n - 1 : ℤ) : ℝ) - 2 * (j : ℝ)) * θ)) =
        (n : ℝ) * (Real.cos θ) ^ (n + 1) := by
      have hterm : ∀ j ∈ Finset.range n,
          Real.cos ((((n - 1 : ℤ) : ℝ) - 2 * (j : ℝ)) * θ) = (Real.cos θ) ^ (n + 1) := by
        intro j _
        rw [show (((n - 1 : ℤ) : ℝ) - 2 * (j : ℝ)) * θ =
          (((n - 1 - 2 * (j : ℤ) : ℤ) : ℝ)) * θ by push_cast; ring, hcos_int]
        rcases hcos_pm with hc | hc
        · simp [hc]
        · rw [hc]; have hmod : (n - 1 - 2 * (j : ℤ)).natAbs % 2 = (n + 1) % 2 := by omega
          rcases Nat.even_or_odd (n + 1) with he | ho
          · rw [(Nat.even_iff.mpr (by rw [hmod, ← Nat.even_iff]; exact he)).neg_one_pow,
              he.neg_one_pow]
          · rw [(Nat.odd_iff.mpr (by rw [hmod, ← Nat.odd_iff]; exact ho)).neg_one_pow,
              ho.neg_one_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hsum_cos, hcos_nat (n + 1)]; field_simp [hq1]; push_cast; ring
  · rw [sphericalFun_def, ite_eq_right hsin]; congr 1
    have hsplit_n1 : Real.sin (((n + 1 + 1 : ℕ) : ℝ) * θ) / Real.sin θ =
        2 * Real.cos (((n + 1 : ℕ) : ℝ) * θ) +
          ∑ j ∈ Finset.range n, Real.cos ((((n - 1 : ℤ) : ℝ) - 2 * (j : ℝ)) * θ) := by
      rw [div_eq_iff hsin, mul_comm _ (Real.sin θ), ← sin_mul_sum_cos θ (n + 1)]
      congr 1; rw [Finset.sum_range_succ, Finset.sum_range_succ']
      rw [show Real.cos ((((n + 1 : ℕ) : ℝ) - 2 * ((n + 1 : ℕ) : ℝ)) * θ) =
            Real.cos (((n + 1 : ℕ) : ℝ) * θ) by
            rw [show (((n + 1 : ℕ) : ℝ) - 2 * ((n + 1 : ℕ) : ℝ)) * θ =
              -(((n + 1 : ℕ) : ℝ) * θ) by ring, Real.cos_neg],
        show Real.cos ((((n + 1 : ℕ) : ℝ) - 2 * ((0 : ℕ) : ℝ)) * θ) =
            Real.cos (((n + 1 : ℕ) : ℝ) * θ) by congr 1; push_cast; ring,
        Finset.sum_congr rfl fun j _ =>
          show Real.cos ((((n + 1 : ℕ) : ℝ) - 2 * ((j + 1 : ℕ) : ℝ)) * θ) =
            Real.cos ((((n - 1 : ℤ) : ℝ) - 2 * (j : ℝ)) * θ) by congr 1; push_cast; ring]; ring
    have hsplit_nm1 : Real.sin ((((n + 1 : ℕ) - 1 : ℤ) : ℝ) * θ) / Real.sin θ =
        ∑ j ∈ Finset.range n, Real.cos ((((n - 1 : ℤ) : ℝ) - 2 * (j : ℝ)) * θ) := by
      cases n with
      | zero => simp
      | succ m =>
        rw [div_eq_iff hsin, mul_comm _ (Real.sin θ),
          show Real.sin ((((m + 1 + 1 : ℕ) - 1 : ℤ) : ℝ) * θ) =
            Real.sin (((m + 1 : ℕ) : ℝ) * θ) by congr 1; push_cast; ring, ← sin_mul_sum_cos θ m]
        congr 1; exact Finset.sum_congr rfl fun j _ => by congr 1; push_cast; ring
    rw [mul_div_assoc, mul_div_assoc,
      show ((n + 1 + 1 : ℕ) : ℝ) * lam * Real.log q = ((n + 1 + 1 : ℕ) : ℝ) * θ by
        simp only [θ, mul_assoc],
      show (((n + 1 : ℕ) - 1 : ℤ) : ℝ) * lam * Real.log q = (((n + 1 : ℕ) - 1 : ℤ) : ℝ) * θ by
        simp only [θ, mul_assoc], hsplit_n1, hsplit_nm1]; field_simp [hq1]; ring

/-- Continuity of `λ ↦ sphericalFun q λ n` on `ℝ`. -/
@[fun_prop] theorem continuous_sphericalFun (q : ℕ) (n : ℕ) :
    Continuous (fun lam : ℝ => sphericalFun q lam n) := by
  cases n with
  | zero => simp_rw [sphericalFun_zero_dist]; exact continuous_const
  | succ m =>
    rw [show (fun lam : ℝ => sphericalFun q lam (m + 1)) = _ from
      funext fun lam => sphericalFun_succ_eq_sum_cos q lam m]; fun_prop

/-- Sharp uniform bound on real spherical functions: `|φ_λ(n)| ≤ φ_0(n)` for `1 ≤ q`. -/
theorem abs_sphericalFun_le {q : ℕ} (hq : 1 ≤ q) (lam : ℝ) (n : ℕ) :
    |sphericalFun q lam n| ≤ sphericalFun q 0 n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [sphericalFun_succ_eq_sum_cos q lam m, sphericalFun_zero_param]
    have hq1 : (0 : ℝ) < q + 1 := by positivity
    have hqm1 : (0 : ℝ) ≤ (q : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hq)
    have hpow : 0 ≤ (q : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg q) _
    rw [abs_mul, abs_of_nonneg hpow]; refine mul_le_mul_of_nonneg_left ?_ hpow
    have h1 : |(q : ℝ) / (q + 1) * (2 * Real.cos (((m + 1 : ℕ) : ℝ) * (lam * Real.log q)))| ≤
        (q : ℝ) / (q + 1) * 2 := by
      have hqdiv : (0 : ℝ) ≤ (q : ℝ) / (q + 1) := by positivity
      rw [abs_mul, abs_mul, abs_of_nonneg hqdiv, abs_of_nonneg two_pos.le]
      nlinarith [Real.abs_cos_le_one (((m + 1 : ℕ) : ℝ) * (lam * Real.log q)), hqdiv]
    have h2 : |((q : ℝ) - 1) / (q + 1) * ∑ j ∈ Finset.range m,
        Real.cos ((((m - 1 : ℤ) : ℝ) - 2 * (j : ℝ)) * (lam * Real.log q))| ≤
        ((q : ℝ) - 1) / (q + 1) * m := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hqm1 hq1.le)]
      exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun _ _ => Real.abs_cos_le_one _).trans_eq (by simp)))
        (div_nonneg hqm1 hq1.le)
    have hident : (q : ℝ) / (q + 1) * 2 + ((q : ℝ) - 1) / (q + 1) * m =
        1 + ((q : ℝ) - 1) / (q + 1) * ((m + 1 : ℕ) : ℝ) := by field_simp [hq1.ne']; push_cast; ring
    exact (abs_add_le _ _).trans (by linarith)

/-- At `n = 1`, `sphericalFun q lam 1 = realSphericalEigenvalue q lam` for `1 ≤ q`. -/
theorem sphericalFun_one {q : ℕ} (hq : 1 ≤ q) (lam : ℝ) :
    sphericalFun q lam 1 = realSphericalEigenvalue q lam := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hsq0 : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
  have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
  rw [sphericalFun_succ_eq_sum_cos q lam 0, realSphericalEigenvalue_def,
    show -((0 + 1 : ℕ) : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hq0.le, q_rpow_half]
  simp only [zero_add, Nat.cast_one, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero,
    one_mul]; field_simp [hsq0, hq1]; rw [Real.sq_sqrt hq0.le]

/-- Radial mean-operator eigenvalue recurrence for `sphericalFun`: for `1 ≤ q` and `1 ≤ n`,
`(q / (q + 1)) φ_λ(n + 1) + (1 / (q + 1)) φ_λ(n - 1) = γ(λ) φ_λ(n)`. -/
theorem sphericalFun_recurrence {q : ℕ} (hq : 1 ≤ q) (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (q : ℝ) / (q + 1) * sphericalFun q lam (n + 1) +
      1 / ((q : ℝ) + 1) * sphericalFun q lam (n - 1) =
      realSphericalEigenvalue q lam * sphericalFun q lam n := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
  have hsq0 : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
  have hsq : Real.sqrt q ^ 2 = (q : ℝ) := Real.sq_sqrt hq0.le; set θ : ℝ := lam * Real.log q
  have hcast_sub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simpa [Nat.cast_one] using Nat.cast_sub (R := ℝ) hn
  have hpow_succ : (q : ℝ) ^ (-((n + 1 : ℕ) : ℝ) / 2) =
      (q : ℝ) ^ (-(n : ℝ) / 2) * (Real.sqrt q)⁻¹ := by
    rw [show -((n + 1 : ℕ) : ℝ) / 2 = -(n : ℝ) / 2 + -(1 / 2 : ℝ) by push_cast; ring,
      Real.rpow_add hq0, Real.rpow_neg hq0.le, q_rpow_half]
  have hpow_pred : (q : ℝ) ^ (-((n - 1 : ℕ) : ℝ) / 2) = (q : ℝ) ^ (-(n : ℝ) / 2) * Real.sqrt q := by
    rw [hcast_sub, show -((n : ℝ) - 1) / 2 = -(n : ℝ) / 2 + (1 / 2 : ℝ) by ring,
      Real.rpow_add hq0, q_rpow_half]
  by_cases hsin : Real.sin θ = 0
  · rw [sphericalFun_def, sphericalFun_def, sphericalFun_def, ite_eq_left hsin, ite_eq_left hsin,
      ite_eq_left hsin, realSphericalEigenvalue_def, hpow_succ, hpow_pred]
    have hcos_sq : Real.cos θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, hsin]
    have hpow_c2 : Real.cos θ ^ (n - 1) = Real.cos θ ^ n * Real.cos θ := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [Nat.succ_sub_one, pow_succ, mul_assoc, ← sq, hcos_sq, mul_one]
    rw [pow_succ (Real.cos θ) n, hpow_c2, hcast_sub]
    simp only [θ]; field_simp [hsq0, hq1]; push_cast; rw [hsq]; ring
  · rw [sphericalFun_def, sphericalFun_def, sphericalFun_def, ite_eq_right hsin, ite_eq_right hsin,
      ite_eq_right hsin, realSphericalEigenvalue_def, hpow_succ, hpow_pred]
    have hsin_add : ∀ k : ℤ, Real.sin (((k + 1 : ℤ) : ℝ) * θ) + Real.sin (((k - 1 : ℤ) : ℝ) * θ) =
        2 * Real.cos θ * Real.sin ((k : ℝ) * θ) := fun k => by
      have ha := Real.sin_add ((k : ℝ) * θ) θ; have hb := Real.sin_sub ((k : ℝ) * θ) θ
      rw [show (k : ℝ) * θ + θ = ((k + 1 : ℤ) : ℝ) * θ by push_cast; ring] at ha
      rw [show (k : ℝ) * θ - θ = ((k - 1 : ℤ) : ℝ) * θ by push_cast; ring] at hb; linarith
    have hs1 := hsin_add (n + 1 : ℤ); have hs2 := hsin_add (n - 1 : ℤ)
    have he7 : (((n + 1 : ℤ) - 1 : ℤ) : ℝ) * θ = (((n - 1 : ℤ) + 1 : ℤ) : ℝ) * θ := by
      push_cast; ring
    rw [show (((n + 1 + 1 : ℕ) : ℝ) * lam * Real.log q) = (((n + 1 : ℤ) + 1 : ℤ) : ℝ) * θ by
          simp only [θ]; push_cast; ring,
      show ((((n + 1 : ℕ) - 1 : ℤ) : ℝ) * lam * Real.log q) = (((n + 1 : ℤ) - 1 : ℤ) : ℝ) * θ by
          simp only [θ]; push_cast; ring,
      show ((((n - 1 : ℕ) + 1 : ℕ) : ℝ) * lam * Real.log q) = (((n - 1 : ℤ) + 1 : ℤ) : ℝ) * θ by
          simp only [θ]; push_cast; rw [hcast_sub]; ring,
      show ((((n - 1 : ℕ) - 1 : ℤ) : ℝ) * lam * Real.log q) = (((n - 1 : ℤ) - 1 : ℤ) : ℝ) * θ by
          simp only [θ, Int.cast_sub, Int.cast_natCast, Int.cast_one, hcast_sub]; ring,
      show (((n + 1 : ℕ) : ℝ) * lam * Real.log q) = ((n + 1 : ℤ) : ℝ) * θ by
          simp only [θ]; push_cast; ring,
      show (((n - 1 : ℤ) : ℝ) * lam * Real.log q) = ((n - 1 : ℤ) : ℝ) * θ by simp only [θ]; ring,
      he7, show Real.sin ((((n + 1 : ℤ) + 1 : ℤ) : ℝ) * θ) =
        2 * Real.cos θ * Real.sin (((n + 1 : ℤ) : ℝ) * θ) -
          Real.sin ((((n - 1 : ℤ) + 1 : ℤ) : ℝ) * θ) by rw [← he7]; linarith [hs1],
      show Real.sin ((((n - 1 : ℤ) - 1 : ℤ) : ℝ) * θ) =
        2 * Real.cos θ * Real.sin (((n - 1 : ℤ) : ℝ) * θ) -
          Real.sin ((((n - 1 : ℤ) + 1 : ℤ) : ℝ) * θ) by linarith [hs2]]
    simp only [θ] at hsin ⊢; field_simp [hsq0, hq1, hsin]; rw [hsq]; ring

/-- Positive-coefficient exponential-sum representation of `imaginarySphericalFun q δ (n + 1)`. -/
theorem imaginarySphericalFun_succ_eq_sum {q : ℕ} (hq : 2 ≤ q) (δ : ℝ) (n : ℕ) :
    imaginarySphericalFun q δ (n + 1) = (q : ℝ) ^ (-((n + 1 : ℕ) : ℝ) / 2) *
      ((q : ℝ) / (q + 1) *
          ((q : ℝ) ^ (((n + 1 : ℕ) : ℝ) * δ) + (q : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * δ))) +
        ((q : ℝ) - 1) / (q + 1) *
          ∑ j ∈ Finset.range n, (q : ℝ) ^ ((((n - 1 : ℤ) : ℝ) - 2 * (j : ℝ)) * δ)) := by
  have hq0 := q_pos hq; have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
  by_cases hδ : δ = 0
  · subst hδ; rw [imaginarySphericalFun_zero_param, sphericalFun_zero_param]
    simp only [mul_zero, neg_zero, Real.rpow_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_one]; congr 1; field_simp [hq1]; push_cast; ring
  · rw [imaginarySphericalFun_def, ite_eq_right hδ]; congr 1
    set x : ℝ := (q : ℝ) ^ δ; have hxpos : 0 < x := Real.rpow_pos_of_pos hq0 δ
    have hxinv : (q : ℝ) ^ (-δ) = x⁻¹ := Real.rpow_neg hq0.le δ
    have hdiff : x - x⁻¹ ≠ 0 := by rw [← hxinv]; exact rpow_sub_rpow_neg_ne_zero hq hδ
    have hsq0 : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq0).ne'
    have htel : (x - x⁻¹) *
        (∑ j ∈ Finset.range n, (q : ℝ) ^ ((((n - 1 : ℤ) : ℝ) - 2 * (j : ℝ)) * δ)) =
        (q : ℝ) ^ ((n : ℝ) * δ) - (q : ℝ) ^ (-((n : ℝ) * δ)) := by
      rw [Finset.mul_sum]
      simp_rw [show ∀ j : ℕ, (x - x⁻¹) * (q : ℝ) ^ ((((n - 1 : ℤ) : ℝ) - 2 * (j : ℝ)) * δ) =
        (q : ℝ) ^ (((n : ℝ) - 2 * (j : ℝ)) * δ) - (q : ℝ) ^ (((n : ℝ) - 2 * ((j + 1 : ℕ) : ℝ)) * δ)
        from fun j => by
          rw [sub_mul, show x = (q : ℝ) ^ δ from rfl, ← hxinv, ← Real.rpow_add hq0,
            ← Real.rpow_add hq0]; congr 2 <;> push_cast <;> ring]
      rw [Finset.sum_range_sub' (fun j : ℕ => (q : ℝ) ^ (((n : ℝ) - 2 * (j : ℝ)) * δ)) n]
      congr 2 <;> push_cast <;> ring
    have hx_n1 : (q : ℝ) ^ (((n + 1 : ℕ) : ℝ) * δ) = x * (q : ℝ) ^ ((n : ℝ) * δ) := by
      rw [show x = (q : ℝ) ^ δ from rfl, ← Real.rpow_add hq0]; congr 1; push_cast; ring
    have hxi_n1 : (q : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * δ)) = x⁻¹ * (q : ℝ) ^ (-((n : ℝ) * δ)) := by
      rw [← hxinv, ← Real.rpow_add hq0]; congr 1; push_cast; ring
    rw [q_rpow_half_add hq, show -(1 / 2 : ℝ) - δ = -(1 / 2 : ℝ) + (-δ) by ring,
      q_rpow_neg_half_add hq, sub_eq_add_neg (1 / 2 : ℝ), q_rpow_half_add hq,
      q_rpow_neg_half_add hq, hxinv, show x⁻¹ - x = -(x - x⁻¹) by ring]
    apply mul_left_cancel₀ hdiff
    have hmul_rhs :
        (x - x⁻¹) * ((q : ℝ) / (q + 1) * ((q : ℝ) ^ (((n + 1 : ℕ) : ℝ) * δ) +
            (q : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * δ))) + ((q : ℝ) - 1) / (q + 1) *
            ∑ j ∈ Finset.range n, (q : ℝ) ^ ((((n - 1 : ℤ) : ℝ) - 2 * (j : ℝ)) * δ)) =
        (q : ℝ) / (q + 1) * ((x - x⁻¹) * ((q : ℝ) ^ (((n + 1 : ℕ) : ℝ) * δ) +
            (q : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * δ)))) +
          ((q : ℝ) - 1) / (q + 1) * ((q : ℝ) ^ ((n : ℝ) * δ) - (q : ℝ) ^ (-((n : ℝ) * δ))) := by
      rw [mul_add, mul_left_comm (x - x⁻¹) ((q : ℝ) / (q + 1)),
        mul_left_comm (x - x⁻¹) (((q : ℝ) - 1) / (q + 1)), htel]
    rw [hmul_rhs, show (q : ℝ) ^ (-((n + 1 : ℕ) : ℝ) * δ) = (q : ℝ) ^ (-(((n + 1 : ℕ) : ℝ) * δ)) by
      congr 1; ring, hx_n1, hxi_n1]
    have hxsq : x ^ 2 - 1 ≠ 0 := fun h => hdiff <| by
      apply mul_left_cancel₀ hxpos.ne'; rw [mul_sub, mul_inv_cancel₀ hxpos.ne', mul_zero, ← sq]
      exact h
    field_simp [hq1, hdiff, hsq0, hxpos.ne', hxsq]; rw [Real.sq_sqrt hq0.le]; ring

/-- Strict positivity of `imaginarySphericalFun q δ n` for `2 ≤ q`, `δ : ℝ`, `n : ℕ`. -/
theorem imaginarySphericalFun_pos {q : ℕ} (hq : 2 ≤ q) (δ : ℝ) (n : ℕ) :
    0 < imaginarySphericalFun q δ n := by
  cases n with
  | zero => rw [imaginarySphericalFun_zero_dist hq]; exact zero_lt_one
  | succ m =>
    rw [imaginarySphericalFun_succ_eq_sum hq δ m]; have hq0 := q_pos hq
    exact mul_pos (Real.rpow_pos_of_pos hq0 _) (add_pos_of_pos_of_nonneg
      (mul_pos (by positivity) (add_pos (Real.rpow_pos_of_pos hq0 _) (Real.rpow_pos_of_pos hq0 _)))
      (mul_nonneg (div_nonneg (qm1_pos hq).le (by positivity))
        (Finset.sum_nonneg fun _ _ => (Real.rpow_pos_of_pos hq0 _).le)))

/-- Two-sided exponential bounds for `imaginarySphericalFun q δ n` when `2 ≤ q` and `δ ≠ 0`. -/
theorem imaginarySphericalFun_bounds {q : ℕ} (hq : 2 ≤ q) {δ : ℝ} (hδ : δ ≠ 0) (n : ℕ) :
    ((q : ℝ) / (q + 1)) * (q : ℝ) ^ ((-1 / 2 + |δ|) * (n : ℝ)) ≤ imaginarySphericalFun q δ n ∧
      imaginarySphericalFun q δ n ≤ (2 * (q : ℝ) ^ (2 * |δ|) / ((q : ℝ) ^ (2 * |δ|) - 1)) *
        (q : ℝ) ^ ((-1 / 2 + |δ|) * (n : ℝ)) := by
  have hq0 := q_pos hq; have hq1_lt := one_lt_q hq
  have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have h2d : 1 < (q : ℝ) ^ (2 * |δ|) := Real.one_lt_rpow hq1_lt (by linarith [abs_pos.mpr hδ])
  have hden_pos : 0 < (q : ℝ) ^ (2 * |δ|) - 1 := by linarith
  have heven : imaginarySphericalFun q δ n = imaginarySphericalFun q |δ| n := by
    rcases le_or_gt 0 δ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, imaginarySphericalFun_neg]
  rw [heven]
  cases n with
  | zero =>
    rw [imaginarySphericalFun_zero_dist hq]; simp only [Nat.cast_zero, mul_zero, Real.rpow_zero,
      mul_one]; exact ⟨(div_le_one hq1).mpr (by linarith), (one_le_div hden_pos).mpr (by linarith)⟩
  | succ m =>
    rw [imaginarySphericalFun_succ_eq_sum hq |δ| m,
      show (q : ℝ) ^ ((-1 / 2 + |δ|) * ((m + 1 : ℕ) : ℝ)) =
        (q : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2) * (q : ℝ) ^ (((m + 1 : ℕ) : ℝ) * |δ|) by
        rw [← Real.rpow_add hq0]; congr 1; ring]
    have hpow_pos : 0 < (q : ℝ) ^ (-((m + 1 : ℕ) : ℝ) / 2) := Real.rpow_pos_of_pos hq0 _
    constructor
    · rw [mul_left_comm ((q : ℝ) / (q + 1))]; refine mul_le_mul_of_nonneg_left ?_ hpow_pos.le
      have h1 : 0 ≤ (q : ℝ) / (q + 1) * (q : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * |δ|)) := by positivity
      have h2 : 0 ≤ ((q : ℝ) - 1) / (q + 1) * ∑ j ∈ Finset.range m,
          (q : ℝ) ^ ((((m - 1 : ℤ) : ℝ) - 2 * (j : ℝ)) * |δ|) := mul_nonneg
        (div_nonneg (qm1_pos hq).le hq1.le)
        (Finset.sum_nonneg fun _ _ => (Real.rpow_pos_of_pos hq0 _).le)
      linarith [mul_add ((q : ℝ) / (q + 1)) ((q : ℝ) ^ (((m + 1 : ℕ) : ℝ) * |δ|))
        ((q : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * |δ|)))]
    · rw [mul_left_comm (2 * (q : ℝ) ^ (2 * |δ|) / ((q : ℝ) ^ (2 * |δ|) - 1))]
      refine mul_le_mul_of_nonneg_left ?_ hpow_pos.le
      set r : ℝ := (q : ℝ) ^ (-(2 * |δ|)); have hr0 : 0 ≤ r := (Real.rpow_pos_of_pos hq0 _).le
      have hr1 : r < 1 := by simpa [r, Real.rpow_neg hq0.le] using inv_lt_one_of_one_lt₀ h2d
      have hsum_le : (∑ j ∈ Finset.range m, (q : ℝ) ^ ((((m - 1 : ℤ) : ℝ) - 2 * (j : ℝ)) * |δ|)) ≤
          (q : ℝ) ^ (((m + 1 : ℕ) : ℝ) * |δ|) * (r / (1 - r)) := by
        simp_rw [show ∀ j : ℕ, (q : ℝ) ^ ((((m - 1 : ℤ) : ℝ) - 2 * (j : ℝ)) * |δ|) =
            (q : ℝ) ^ (((m + 1 : ℕ) : ℝ) * |δ|) * r ^ (j + 1) from fun j => by
          rw [show r ^ (j + 1) = (q : ℝ) ^ (((j + 1 : ℕ) : ℝ) * -(2 * |δ|)) by
                simp only [r, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le, mul_comm],
            ← Real.rpow_add hq0]; congr 1; push_cast; ring, ← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos hq0 _).le
        have h1r : 0 < 1 - r := by linarith
        have hgeom : (∑ j ∈ Finset.range m, r ^ (j + 1)) = r * (1 - r ^ m) / (1 - r) := by
          simp_rw [pow_succ']; rw [← Finset.mul_sum, geom_sum_eq hr1.ne]
          have hr1_ne : r - 1 ≠ 0 := by linarith
          field_simp [h1r.ne', hr1_ne]; ring
        rw [hgeom]; exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg hr0 m]) h1r.le
      have hneg_le : (q : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * |δ|)) ≤
          (q : ℝ) ^ (((m + 1 : ℕ) : ℝ) * |δ|) :=
        Real.rpow_le_rpow_of_exponent_le hq1_lt.le (neg_le_self (by positivity))
      have hr_ratio : r / (1 - r) = 1 / ((q : ℝ) ^ (2 * |δ|) - 1) := by
        simp only [r, Real.rpow_neg hq0.le]
        have hq2d0 : (q : ℝ) ^ (2 * |δ|) ≠ 0 := by positivity
        field_simp [hq2d0, hden_pos.ne']
      have ht1 := (mul_le_mul ((div_le_one hq1).mpr (by linarith : (q : ℝ) ≤ q + 1))
        (add_le_add_right hneg_le _) (by positivity) zero_le_one).trans_eq (by ring :
        1 * ((q : ℝ) ^ (((m + 1 : ℕ) : ℝ) * |δ|) + (q : ℝ) ^ (((m + 1 : ℕ) : ℝ) * |δ|)) =
          2 * (q : ℝ) ^ (((m + 1 : ℕ) : ℝ) * |δ|))
      have ht2 := (mul_le_mul ((div_le_one hq1).mpr (by linarith : (q : ℝ) - 1 ≤ q + 1)) hsum_le
        (Finset.sum_nonneg fun _ _ => (Real.rpow_pos_of_pos hq0 _).le) zero_le_one).trans_eq
        (by rw [hr_ratio]; ring : 1 * ((q : ℝ) ^ (((m + 1 : ℕ) : ℝ) * |δ|) * (r / (1 - r))) =
          (1 / ((q : ℝ) ^ (2 * |δ|) - 1)) * (q : ℝ) ^ (((m + 1 : ℕ) : ℝ) * |δ|))
      refine (show _ ≤ (2 + 1 / ((q : ℝ) ^ (2 * |δ|) - 1)) * (q : ℝ) ^ (((m + 1 : ℕ) : ℝ) * |δ|) by
        linarith).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hq0 _).le)
      rw [show (2 : ℝ) + 1 / ((q : ℝ) ^ (2 * |δ|) - 1) = (2 * (q : ℝ) ^ (2 * |δ|) - 1) /
        ((q : ℝ) ^ (2 * |δ|) - 1) by field_simp [hden_pos.ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith) hden_pos.le

/-- Exact identity for the ground spherical ratio `(1 + n) q^{-n/2} / φ_0(n)`. -/
theorem sphericalFun_zero_ratio_eq {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    ((1 + (n : ℝ)) * (q : ℝ) ^ (-(n : ℝ) / 2)) / sphericalFun q 0 n = ((q : ℝ) + 1) / ((q : ℝ) - 1)
      - 2 * ((q : ℝ) + 1) / (((q : ℝ) - 1) * ((q : ℝ) + 1 + ((q : ℝ) - 1) * n)) := by
  rw [sphericalFun_zero_param]
  have hpow : (q : ℝ) ^ (-(n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (q_pos hq) _).ne'
  have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
  have hqm1 := (qm1_pos hq).ne'
  set D : ℝ := (q : ℝ) + 1 + ((q : ℝ) - 1) * (n : ℝ)
  have hD : D ≠ 0 := by have := qm1_pos hq; positivity
  rw [show 1 + ((q : ℝ) - 1) / (q + 1) * (n : ℝ) = D / ((q : ℝ) + 1) by
    simp only [D]; field_simp [hq1]]
  field_simp [hpow, hq1, hqm1, hD]; simp only [D]; ring

/-- Asymptotic limit of the ground spherical ratio `(1 + n) q^{-n/2} / φ_0(n)` as `n → ∞`. -/
theorem sphericalFun_zero_ratio_tendsto {q : ℕ} (hq : 2 ≤ q) :
    Tendsto (fun n : ℕ => ((1 + (n : ℝ)) * (q : ℝ) ^ (-(n : ℝ) / 2)) / sphericalFun q 0 n)
      atTop (𝓝 (((q : ℝ) + 1) / ((q : ℝ) - 1))) := by
  simp_rw [sphericalFun_zero_ratio_eq hq]; have hqm1 := qm1_pos hq
  simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
    (Filter.Tendsto.const_mul_atTop hqm1 (Filter.tendsto_atTop_add_const_left atTop ((q : ℝ) + 1)
      (Filter.Tendsto.const_mul_atTop hqm1 tendsto_natCast_atTop_atTop))))

/-- Two-sided comparison between `(1 + n) q^{-n/2}` and `sphericalFun q 0 n` for `2 ≤ q`. -/
theorem sphericalFun_zero_comparison {q : ℕ} (hq : 2 ≤ q) (n : ℕ) :
    sphericalFun q 0 n ≤ (1 + (n : ℝ)) * (q : ℝ) ^ (-(n : ℝ) / 2) ∧
      (1 + (n : ℝ)) * (q : ℝ) ^ (-(n : ℝ) / 2) ≤
        ((q : ℝ) + 1) / ((q : ℝ) - 1) * sphericalFun q 0 n := by
  rw [sphericalFun_zero_param]
  have hpow : 0 < (q : ℝ) ^ (-(n : ℝ) / 2) := Real.rpow_pos_of_pos (q_pos hq) _
  have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hqm1 := qm1_pos hq
  constructor
  · rw [mul_comm (1 + (n : ℝ))]; refine mul_le_mul_of_nonneg_left ?_ hpow.le
    nlinarith [(div_le_one hq1).mpr (by linarith : (q : ℝ) - 1 ≤ q + 1),
      Nat.cast_nonneg (α := ℝ) n]
  · rw [show ((q : ℝ) + 1) / ((q : ℝ) - 1) * ((q : ℝ) ^ (-(n : ℝ) / 2) *
        (1 + ((q : ℝ) - 1) / (q + 1) * n)) =
      (q : ℝ) ^ (-(n : ℝ) / 2) * (((q : ℝ) + 1) / ((q : ℝ) - 1) + n) by
        field_simp [hq1.ne', hqm1.ne'], mul_comm (1 + (n : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ hpow.le
    linarith [(one_le_div hqm1).mpr (by linarith : (q : ℝ) - 1 ≤ q + 1)]

/-! ### Modified Bessel Auxiliary Estimates and CMS Heat Kernel Profile -/

private lemma besselI_nat_nonneg (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.besselI (m : ℝ) x := by
  rcases hx.eq_or_lt with rfl | hpos
  · rw [Real.besselI_zero]; split_ifs <;> norm_num
  · exact (Real.besselI_pos (by linarith [Nat.cast_nonneg (α := ℝ) m]) hpos).le

private lemma besselI_nat_le_exp (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.besselI (m : ℝ) x ≤ Real.exp x := by
  have h := Real.integral_exp_mul_cos_mul_cos x m
  have hle : ∫ θ in (-Real.pi)..Real.pi, Real.exp (x * Real.cos θ) * Real.cos (m * θ) ≤
      ∫ _θ in (-Real.pi)..Real.pi, Real.exp x :=
    intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      ((by fun_prop : Continuous fun θ : ℝ => Real.exp (x * Real.cos θ) * Real.cos (m * θ))
        |>.intervalIntegrable _ _) intervalIntegrable_const fun θ _ =>
      (mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)).trans
        (Real.exp_le_exp.mpr (by nlinarith [Real.cos_le_one θ]))
  rw [h, intervalIntegral.integral_const, smul_eq_mul,
    show Real.pi - -Real.pi = 2 * Real.pi by ring] at hle; nlinarith [Real.two_pi_pos]

/-- Two-step order monotonicity of modified Bessel functions: `I_{m + 2}(x) ≤ I_m(x)` (`0 ≤ x`). -/
theorem besselI_nat_add_two_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.besselI ((m + 2 : ℕ) : ℝ) x ≤ Real.besselI (m : ℝ) x := by
  rcases hx.eq_or_lt with rfl | hpos
  · rw [Real.besselI_zero, Real.besselI_zero, ite_eq_right (by positivity : ((m + 2 : ℕ) : ℝ) ≠ 0)]
    split_ifs <;> norm_num
  · have hrec := Real.besselI_sub_besselI ((m + 1 : ℕ) : ℝ) hpos.ne'
    rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring,
      show ((m + 1 : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) by push_cast; ring] at hrec
    linarith [mul_nonneg (by positivity : 0 ≤ 2 * ((m + 1 : ℕ) : ℝ) / x)
      (besselI_nat_nonneg (m + 1) hpos.le)]

/-- Iterated two-step monotonicity `I_{m + 2 k}(x) ≤ I_m(x)` for `0 ≤ x`. -/
theorem besselI_nat_add_two_mul_le (m k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Real.besselI ((m + 2 * k : ℕ) : ℝ) x ≤ Real.besselI (m : ℝ) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show m + 2 * (k + 1) = (m + 2 * k) + 2 by omega]
    exact (besselI_nat_add_two_le (m + 2 * k) hx).trans ih

/-- Effective diffusivity `u = γ(0) t = (2 √q / (q + 1)) t` in the CMS Bessel representation. -/
@[expose] def treeDiffusivity (q : ℕ) (t : ℝ) : ℝ := realSphericalEigenvalue q 0 * t
/-- Definitional expansion of `treeDiffusivity`. -/
theorem treeDiffusivity_def (q : ℕ) (t : ℝ) :
    treeDiffusivity q t = realSphericalEigenvalue q 0 * t := rfl
/-- Positivity of `treeDiffusivity q t` for `1 ≤ q` and `0 < t`. -/
theorem treeDiffusivity_pos {q : ℕ} (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t) :
    0 < treeDiffusivity q t := by
  rw [treeDiffusivity_def, realSphericalEigenvalue_zero]
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  exact mul_pos (div_pos (mul_pos two_pos (Real.sqrt_pos.mpr hq0)) (by positivity)) ht

/-- The CMS continuous-time heat kernel profile `h_t(n)` on a `(q + 1)`-regular homogeneous tree:
`h_t(n) = 2 e^{-t} q^{-n/2} ∑_{k=0}^∞ q^{-k} ((n + 2 k + 1) / (γ(0) t)) I_{n + 2 k + 1}(γ(0) t)`. -/
@[expose] def treeHeatKernelProfile (q : ℕ) (t : ℝ) (n : ℕ) : ℝ :=
  (2 * Real.exp (-t)) * (q : ℝ) ^ (-(n : ℝ) / 2) *
    ∑' k : ℕ, (q : ℝ) ^ (-(k : ℝ)) * (((n + 2 * k + 1 : ℕ) : ℝ) / treeDiffusivity q t) *
      Real.besselI ((n + 2 * k + 1 : ℕ) : ℝ) (treeDiffusivity q t)
/-- Definitional expansion of `treeHeatKernelProfile`. -/
theorem treeHeatKernelProfile_def (q : ℕ) (t : ℝ) (n : ℕ) :
    treeHeatKernelProfile q t n = (2 * Real.exp (-t)) * (q : ℝ) ^ (-(n : ℝ) / 2) *
      ∑' k : ℕ, (q : ℝ) ^ (-(k : ℝ)) * (((n + 2 * k + 1 : ℕ) : ℝ) / treeDiffusivity q t) *
        Real.besselI ((n + 2 * k + 1 : ℕ) : ℝ) (treeDiffusivity q t) := rfl

private lemma exp_neg_t_eq (q : ℕ) (t : ℝ) :
    Real.exp (-t) =
      Real.exp (-(1 - realSphericalEigenvalue q 0) * t) * Real.exp (-treeDiffusivity q t) := by
  rw [← Real.exp_add, treeDiffusivity_def]; congr 1; ring

private lemma summable_q_neg_mul_linear {q : ℕ} (hq : 2 ≤ q) (a b : ℝ) :
    Summable fun k : ℕ => (q : ℝ) ^ (-(k : ℝ)) * (a + b * (k : ℝ)) := by
  have hinv_nn : (0 : ℝ) ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr (q_pos hq).le
  have hinv_lt : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_q hq)
  have h2 : Summable fun k : ℕ => ((q : ℝ)⁻¹) ^ k * (b * (k : ℝ)) :=
    ((hasSum_coe_mul_geometric_of_norm_lt_one
      (by rw [Real.norm_of_nonneg hinv_nn]; exact hinv_lt)).summable.mul_left b).congr
        fun k => by ring
  exact (((summable_geometric_of_lt_one hinv_nn hinv_lt).mul_right a).add h2).congr
    fun k => by rw [q_rpow_neg_nat hq, mul_add]

/-- Summability of the CMS Bessel series defining `treeHeatKernelProfile`. -/
theorem summable_treeHeatKernelProfile_series {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Summable fun k : ℕ => (q : ℝ) ^ (-(k : ℝ)) *
      (((n + 2 * k + 1 : ℕ) : ℝ) / treeDiffusivity q t) *
        Real.besselI ((n + 2 * k + 1 : ℕ) : ℝ) (treeDiffusivity q t) := by
  have hu : 0 < treeDiffusivity q t := treeDiffusivity_pos (by omega) ht
  refine ((summable_q_neg_mul_linear hq ((n : ℝ) + 1) 2).mul_left
    ((Real.exp (treeDiffusivity q t)) / treeDiffusivity q t)).of_nonneg_of_le (fun k =>
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (q_pos hq).le _) (by positivity))
        (besselI_nat_nonneg _ hu.le)) (fun k =>
    (mul_le_mul_of_nonneg_left (besselI_nat_le_exp (n + 2 * k + 1) hu.le)
      (mul_nonneg (Real.rpow_nonneg (q_pos hq).le _) (by positivity))).trans_eq
      (by push_cast; ring))

/-- **CMS (ii) Bessel difference series** ( (i)). -/
theorem treeHeatKernelProfile_eq_besselDiff {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    treeHeatKernelProfile q t n = Real.exp (-t) * (q : ℝ) ^ (-(n : ℝ) / 2) *
      ∑' k : ℕ, (q : ℝ) ^ (-(k : ℝ)) *
        (Real.besselI ((n + 2 * k : ℕ) : ℝ) (treeDiffusivity q t) -
          Real.besselI ((n + 2 * k + 2 : ℕ) : ℝ) (treeDiffusivity q t)) := by
  have hu : 0 < treeDiffusivity q t := treeDiffusivity_pos (by omega) ht
  rw [treeHeatKernelProfile_def,
    show (2 * Real.exp (-t)) * (q : ℝ) ^ (-(n : ℝ) / 2) =
      Real.exp (-t) * (q : ℝ) ^ (-(n : ℝ) / 2) * 2 by ring, mul_assoc, ← tsum_mul_left]
  congr 1; refine tsum_congr fun k => ?_
  have hrec := Real.besselI_sub_besselI ((n + 2 * k + 1 : ℕ) : ℝ) hu.ne'
  rw [show ((n + 2 * k + 1 : ℕ) : ℝ) - 1 = ((n + 2 * k : ℕ) : ℝ) by push_cast; ring,
    show ((n + 2 * k + 1 : ℕ) : ℝ) + 1 = ((n + 2 * k + 2 : ℕ) : ℝ) by push_cast; ring] at hrec
  rw [hrec]; ring

/-- **CMS (i) 1D lattice heat kernel difference series** ( (i)), expressed via
`TauCeti.Probability.contSrw1D` (which coincides with `Lattice.heatKernel (1 / 2)`). -/
theorem treeHeatKernelProfile_eq_contSrw1D_diff {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t)
    (n : ℕ) :
    treeHeatKernelProfile q t n = Real.exp (-(1 - realSphericalEigenvalue q 0) * t) *
      (q : ℝ) ^ (-(n : ℝ) / 2) * ∑' k : ℕ, (q : ℝ) ^ (-(k : ℝ)) *
        (TauCeti.Probability.contSrw1D (treeDiffusivity q t) (n + 2 * k : ℕ) -
          TauCeti.Probability.contSrw1D (treeDiffusivity q t) (n + 2 * k + 2 : ℕ)) := by
  rw [treeHeatKernelProfile_eq_besselDiff hq ht n, exp_neg_t_eq q t,
    mul_right_comm _ (Real.exp (-treeDiffusivity q t)), mul_assoc, ← tsum_mul_left]
  congr 1; refine tsum_congr fun k => ?_
  rw [TauCeti.Probability.contSrw1D_eq_exp_mul_besselI,
    TauCeti.Probability.contSrw1D_eq_exp_mul_besselI]; simp only [Int.natAbs_natCast]; ring

/-- **CMS (ii) 1D lattice heat kernel series** ( (ii)) in `contSrw1D` form. -/
theorem treeHeatKernelProfile_eq_contSrw1D_series {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t)
    (n : ℕ) :
    treeHeatKernelProfile q t n =
      (2 * Real.exp (-(1 - realSphericalEigenvalue q 0) * t) / treeDiffusivity q t) *
        (q : ℝ) ^ (-(n : ℝ) / 2) * ∑' k : ℕ, (q : ℝ) ^ (-(k : ℝ)) * ((n + 2 * k + 1 : ℕ) : ℝ) *
          TauCeti.Probability.contSrw1D (treeDiffusivity q t) (n + 2 * k + 1 : ℕ) := by
  have hu : 0 < treeDiffusivity q t := treeDiffusivity_pos (by omega) ht
  rw [treeHeatKernelProfile_def,
    show (2 * Real.exp (-t)) * (q : ℝ) ^ (-(n : ℝ) / 2) =
      (2 * Real.exp (-(1 - realSphericalEigenvalue q 0) * t) / treeDiffusivity q t) *
        (q : ℝ) ^ (-(n : ℝ) / 2) * (treeDiffusivity q t * Real.exp (-treeDiffusivity q t)) by
        rw [exp_neg_t_eq q t]; field_simp [hu.ne'], mul_assoc, ← tsum_mul_left]
  congr 1; refine tsum_congr fun k => ?_
  rw [TauCeti.Probability.contSrw1D_eq_exp_mul_besselI]; simp only [Int.natAbs_natCast]
  field_simp [hu.ne']

/-- Strict positivity of `treeHeatKernelProfile q t n` for `2 ≤ q` and `0 < t`. -/
theorem treeHeatKernelProfile_pos {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    0 < treeHeatKernelProfile q t n := by
  rw [treeHeatKernelProfile_def]
  have hq0 := q_pos hq; have hu : 0 < treeDiffusivity q t := treeDiffusivity_pos (by omega) ht
  refine mul_pos (mul_pos (mul_pos two_pos (Real.exp_pos (-t))) (Real.rpow_pos_of_pos hq0 _)) ?_
  have h0 : 0 < (q : ℝ) ^ (-((0 : ℕ) : ℝ)) * (((n + 2 * 0 + 1 : ℕ) : ℝ) / treeDiffusivity q t) *
      Real.besselI ((n + 2 * 0 + 1 : ℕ) : ℝ) (treeDiffusivity q t) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hq0 _) (by positivity))
      (Real.besselI_pos (by linarith [Nat.cast_nonneg (α := ℝ) (n + 2 * 0 + 1)]) hu)
  exact lt_of_lt_of_le h0 ((summable_treeHeatKernelProfile_series hq ht n).le_tsum 0 fun k _ =>
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hq0.le _) (by positivity))
      (besselI_nat_nonneg _ hu.le))

/-! ### CMS (i) Spectral Integral Representation -/

private lemma fourier_kernel_hasSum {q : ℕ} (hq : 2 ≤ q) (n : ℕ) (θ : ℝ) :
    HasSum (fun k : ℕ => (q : ℝ) ^ (-(k : ℝ)) *
        (Real.cos (((n + 2 * k : ℕ) : ℝ) * θ) - Real.cos (((n + 2 * k + 2 : ℕ) : ℝ) * θ)))
      ((q : ℝ) / (2 * ((q : ℝ) + 1)) * (q : ℝ) ^ ((n : ℝ) / 2) *
        sphericalFun q (θ / Real.log q) n * plancherelDensity q (θ / Real.log q)) := by
  have hq0 := q_pos hq; have hlog := (log_q_pos hq).ne'
  have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
  set rC : ℂ := (((q : ℝ)⁻¹ : ℝ) : ℂ); set z : ℂ := rC * eI (2 * θ)
  have hznorm : ‖z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq0),
      Complex.norm_exp_ofReal_mul_I, mul_one]; exact inv_lt_one_of_one_lt₀ (one_lt_q hq)
  set w : ℂ := eI ((n : ℝ) * θ) - eI (((n + 2 : ℕ) : ℝ) * θ)
  have hre : HasSum (fun k : ℕ => (w * z ^ k).re) (w * (1 - z)⁻¹).re :=
    Complex.reCLM.hasSum ((hasSum_geometric_of_norm_lt_one hznorm).mul_left w)
  have hterm : ∀ k : ℕ, (q : ℝ) ^ (-(k : ℝ)) * (Real.cos (((n + 2 * k : ℕ) : ℝ) * θ) -
      Real.cos (((n + 2 * k + 2 : ℕ) : ℝ) * θ)) = (w * z ^ k).re := fun k => by
    have hzk : z ^ k = (((q : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) * eI (((2 * k : ℕ) : ℝ) * θ) := by
      rw [mul_pow, ← Complex.exp_natCast_mul]; congr 1
      · simp only [rC, ← Complex.ofReal_pow, q_rpow_neg_nat hq]
      · congr 1; push_cast; ring
    have hexpand : w * z ^ k = (((q : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ) *
        (eI (((n + 2 * k : ℕ) : ℝ) * θ) - eI (((n + 2 * k + 2 : ℕ) : ℝ) * θ)) := by
      rw [hzk]; simp only [w, sub_mul, mul_left_comm _ ((((q : ℝ) ^ (-(k : ℝ)) : ℝ) : ℂ)), eI_add]
      congr 2 <;> congr 1 <;> push_cast <;> ring
    rw [hexpand, Complex.re_ofReal_mul, Complex.sub_re,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
  have hrhs : (w * (1 - z)⁻¹).re = (q : ℝ) / (2 * ((q : ℝ) + 1)) * (q : ℝ) ^ ((n : ℝ) / 2) *
        sphericalFun q (θ / Real.log q) n * plancherelDensity q (θ / Real.log q) := by
    have hdiv : θ / Real.log q * Real.log q = θ := div_mul_cancel₀ θ hlog
    have hden_pos := plancherelDenom_pos hq θ
    have h1mz : Complex.normSq (1 - z) =
        ((q : ℝ) ^ 2 + 1 - 2 * q * Real.cos (2 * θ)) / (q : ℝ) ^ 2 := by
      rw [Complex.normSq_apply]
      simp only [z, rC, eI, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
        Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
      field_simp [hq0.ne']; nlinarith [Real.sin_sq_add_cos_sq (2 * θ)]
    rw [Complex.inv_def, ← mul_assoc, mul_comm (w * starRingEnd ℂ (1 - z)),
      Complex.re_ofReal_mul, inv_mul_eq_div, h1mz]
    have hnum : (w * starRingEnd ℂ (1 - z)).re = 2 * Real.sin θ *
        (Real.sin (((n + 1 : ℕ) : ℝ) * θ) - (q : ℝ)⁻¹ * Real.sin (((n - 1 : ℤ) : ℝ) * θ)) := by
      have hprod : w * starRingEnd ℂ (1 - z) = (eI ((n : ℝ) * θ) - eI (((n + 2 : ℕ) : ℝ) * θ)) -
          rC * (eI (((n - 2 : ℤ) : ℝ) * θ) - eI ((n : ℝ) * θ)) := by
        simp only [z, rC, map_sub, map_one, map_mul, Complex.conj_ofReal, eI_conj, w]
        have h1 : eI ((n : ℝ) * θ) * eI (-(2 * θ)) = eI (((n - 2 : ℤ) : ℝ) * θ) := by
          rw [eI_add]; congr 1; push_cast; ring
        have h2 : eI (((n + 2 : ℕ) : ℝ) * θ) * eI (-(2 * θ)) = eI ((n : ℝ) * θ) := by
          rw [eI_add]; congr 1; push_cast; ring
        linear_combination -(((q : ℝ)⁻¹ : ℝ) : ℂ) * (h1 - h2)
      rw [hprod, Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.sub_re,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re]
      have hcd : ∀ α : ℝ, Real.cos (α - θ) - Real.cos (α + θ) = 2 * Real.sin θ * Real.sin α :=
        fun α => by linarith [Real.cos_sub α θ, Real.cos_add α θ]
      rw [show Real.cos ((n : ℝ) * θ) - Real.cos (((n + 2 : ℕ) : ℝ) * θ) =
            2 * Real.sin θ * Real.sin (((n + 1 : ℕ) : ℝ) * θ) by
            rw [← hcd (((n + 1 : ℕ) : ℝ) * θ)]; congr 2 <;> push_cast <;> ring,
        show Real.cos (((n - 2 : ℤ) : ℝ) * θ) - Real.cos ((n : ℝ) * θ) =
            2 * Real.sin θ * Real.sin (((n - 1 : ℤ) : ℝ) * θ) by
            rw [← hcd (((n - 1 : ℤ) : ℝ) * θ)]; congr 2 <;> push_cast <;> ring]; ring
    rw [hnum, plancherelDensity_def,
      show 2 * (θ / Real.log q) * Real.log q = 2 * θ by rw [mul_assoc, hdiv], hdiv]
    by_cases hsin : Real.sin θ = 0
    · simp [hsin]
    · rw [sphericalFun_def, hdiv, ite_eq_right hsin,
        show ((n + 1 : ℕ) : ℝ) * (θ / Real.log q) * Real.log q = ((n + 1 : ℕ) : ℝ) * θ by
          rw [mul_assoc, hdiv],
        show ((n - 1 : ℤ) : ℝ) * (θ / Real.log q) * Real.log q = ((n - 1 : ℤ) : ℝ) * θ by
          rw [mul_assoc, hdiv]]
      have hpow : (q : ℝ) ^ ((n : ℝ) / 2) * (q : ℝ) ^ (-(n : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hq0, show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero]
      calc
        _ = 1 * ((q : ℝ) / (2 * ((q : ℝ) + 1)) *
              (((q : ℝ) / ((q : ℝ) + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * θ) / Real.sin θ -
                1 / ((q : ℝ) + 1) * Real.sin (((n - 1 : ℤ) : ℝ) * θ) / Real.sin θ) *
              (4 * ((q : ℝ) + 1) ^ 2 * Real.sin θ ^ 2 /
                ((q : ℝ) ^ 2 + 1 - 2 * q * Real.cos (2 * θ))))) := by
            field_simp [hq0.ne', hq1, hsin, hden_pos.ne']; ring
        _ = _ := by rw [← hpow]; ring
  rw [← hrhs]; exact hre.congr_fun hterm

private lemma integral_zero_pi_exp_cos_mul_cos (u : ℝ) (m : ℕ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.exp (u * Real.cos θ) * Real.cos ((m : ℝ) * θ) =
      Real.pi * Real.besselI (m : ℝ) u := by
  have hfull := Real.integral_exp_mul_cos_mul_cos u m
  have heven : ∫ θ in (-Real.pi)..(0 : ℝ), Real.exp (u * Real.cos θ) * Real.cos ((m : ℝ) * θ) =
      ∫ θ in (0 : ℝ)..Real.pi, Real.exp (u * Real.cos θ) * Real.cos ((m : ℝ) * θ) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi)
      (fun θ => Real.exp (u * Real.cos θ) * Real.cos ((m : ℝ) * θ))
    rw [neg_zero] at hcomp; rw [← hcomp]
    exact intervalIntegral.integral_congr fun θ _ => by simp [Real.cos_neg]
  have hcont : Continuous fun θ : ℝ => Real.exp (u * Real.cos θ) * Real.cos ((m : ℝ) * θ) := by
    fun_prop
  linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable (-Real.pi) 0) (hcont.intervalIntegrable 0 Real.pi)]

private lemma intervalIntegral_tsum_of_bound {a b : ℝ} (hab : a ≤ b) {F : ℕ → ℝ → ℝ}
    {M : ℕ → ℝ} (hcont : ∀ k, Continuous (F k))
    (hbound : ∀ k, ∀ x ∈ Set.Ioc a b, ‖F k x‖ ≤ M k) (hsum : Summable M) :
    (∫ x in a..b, ∑' k : ℕ, F k x) = ∑' k : ℕ, ∫ x in a..b, F k x := by
  rw [intervalIntegral.integral_of_le hab]; simp_rw [intervalIntegral.integral_of_le hab]
  refine (MeasureTheory.integral_tsum_of_summable_integral_norm
    (fun k => (hcont k).integrableOn_Ioc) ?_).symm
  refine (hsum.mul_left (b - a)).of_nonneg_of_le
    (fun k => MeasureTheory.integral_nonneg fun _ => norm_nonneg _) (fun k =>
      (MeasureTheory.setIntegral_mono_on ((hcont k).norm.integrableOn_Ioc)
        (MeasureTheory.integrableOn_const (hs := measure_Ioc_lt_top.ne))
        measurableSet_Ioc (hbound k)).trans_eq (by
          rw [MeasureTheory.setIntegral_const, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hab), smul_eq_mul]))

private lemma spectral_integral_exp_eq_besselDiff {q : ℕ} (hq : 2 ≤ q) (u : ℝ) (n : ℕ) :
    ((q : ℝ) * Real.log q / (2 * Real.pi * (q + 1))) *
      ∫ lam in (0 : ℝ)..(Real.pi / Real.log q), Real.exp (u * Real.cos (lam * Real.log q)) *
          sphericalFun q lam n * plancherelDensity q lam =
    (q : ℝ) ^ (-(n : ℝ) / 2) * ∑' k : ℕ, (q : ℝ) ^ (-(k : ℝ)) *
      (Real.besselI ((n + 2 * k : ℕ) : ℝ) u - Real.besselI ((n + 2 * k + 2 : ℕ) : ℝ) u) := by
  have hq0 := q_pos hq; have hlog := log_q_pos hq; have hpi := Real.pi_pos
  have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hcov : (∫ lam in (0 : ℝ)..(Real.pi / Real.log q),
        Real.exp (u * Real.cos (lam * Real.log q)) * sphericalFun q lam n *
          plancherelDensity q lam) = (Real.log q)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
        Real.exp (u * Real.cos θ) * sphericalFun q (θ / Real.log q) n *
          plancherelDensity q (θ / Real.log q) := by
    have hcomp := intervalIntegral.integral_comp_div (f := fun lam : ℝ =>
      Real.exp (u * Real.cos (lam * Real.log q)) * sphericalFun q lam n * plancherelDensity q lam)
      (a := (0 : ℝ)) (b := Real.pi) hlog.ne'
    rw [zero_div, smul_eq_mul] at hcomp
    have hcongr : (∫ θ in (0 : ℝ)..Real.pi, Real.exp (u * Real.cos (θ / Real.log q * Real.log q)) *
          sphericalFun q (θ / Real.log q) n * plancherelDensity q (θ / Real.log q)) =
        ∫ θ in (0 : ℝ)..Real.pi, Real.exp (u * Real.cos θ) *
          sphericalFun q (θ / Real.log q) n * plancherelDensity q (θ / Real.log q) :=
      intervalIntegral.integral_congr fun θ _ => by rw [div_mul_cancel₀ θ hlog.ne']
    rw [← hcongr, hcomp, inv_mul_cancel_left₀ hlog.ne']
  set F : ℕ → ℝ → ℝ := fun k θ => Real.exp (u * Real.cos θ) * ((q : ℝ) ^ (-(k : ℝ)) *
      (Real.cos (((n + 2 * k : ℕ) : ℝ) * θ) - Real.cos (((n + 2 * k + 2 : ℕ) : ℝ) * θ)))
  have htsum_int : (∫ θ in (0 : ℝ)..Real.pi, ∑' k : ℕ, F k θ) =
      ∑' k : ℕ, ∫ θ in (0 : ℝ)..Real.pi, F k θ := by
    refine intervalIntegral_tsum_of_bound hpi.le (fun k => by simp only [F]; fun_prop)
      (M := fun k => (2 * Real.exp |u|) * ((q : ℝ)⁻¹) ^ k) (fun k θ _ => ?_)
      ((summable_geometric_of_lt_one (inv_nonneg.mpr hq0.le)
        (inv_lt_one_of_one_lt₀ (one_lt_q hq))).mul_left _)
    simp only [F, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    rw [abs_of_pos (Real.rpow_pos_of_pos hq0 _), q_rpow_neg_nat hq]
    have h1 : Real.exp (u * Real.cos θ) ≤ Real.exp |u| := Real.exp_le_exp.mpr ((le_abs_self _).trans
      (by rw [abs_mul]; exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
        (abs_nonneg _)).trans_eq (mul_one _)))
    have h3 : |Real.cos (((n + 2 * k : ℕ) : ℝ) * θ) -
        Real.cos (((n + 2 * k + 2 : ℕ) : ℝ) * θ)| ≤ 2 := (abs_sub _ _).trans
      ((add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)).trans_eq (by norm_num))
    exact (mul_le_mul h1 (mul_le_mul_of_nonneg_left h3 (by positivity))
      (by positivity) (Real.exp_pos _).le).trans_eq (by ring)
  have hF_eval : ∀ k : ℕ, ∫ θ in (0 : ℝ)..Real.pi, F k θ = Real.pi * ((q : ℝ) ^ (-(k : ℝ)) *
      (Real.besselI ((n + 2 * k : ℕ) : ℝ) u - Real.besselI ((n + 2 * k + 2 : ℕ) : ℝ) u)) :=
    fun k => by
      have hrw : ∀ θ, F k θ = (q : ℝ) ^ (-(k : ℝ)) *
          (Real.exp (u * Real.cos θ) * Real.cos (((n + 2 * k : ℕ) : ℝ) * θ) -
            Real.exp (u * Real.cos θ) * Real.cos (((n + 2 * k + 2 : ℕ) : ℝ) * θ)) :=
        fun θ => by simp only [F]; ring
      simp_rw [hrw, intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_sub
          ((by fun_prop : Continuous fun θ => Real.exp (u * Real.cos θ) *
            Real.cos (((n + 2 * k : ℕ) : ℝ) * θ)).intervalIntegrable _ _)
          ((by fun_prop : Continuous fun θ => Real.exp (u * Real.cos θ) *
            Real.cos (((n + 2 * k + 2 : ℕ) : ℝ) * θ)).intervalIntegrable _ _),
        integral_zero_pi_exp_cos_mul_cos, integral_zero_pi_exp_cos_mul_cos]; ring
  have hmul_int : (∫ θ in (0 : ℝ)..Real.pi, ∑' k : ℕ, F k θ) =
      ((q : ℝ) / (2 * ((q : ℝ) + 1)) * (q : ℝ) ^ ((n : ℝ) / 2)) *
        ∫ θ in (0 : ℝ)..Real.pi, Real.exp (u * Real.cos θ) *
          sphericalFun q (θ / Real.log q) n * plancherelDensity q (θ / Real.log q) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ => by
      simpa only [F] using
        ((fourier_kernel_hasSum hq n θ).mul_left (Real.exp (u * Real.cos θ))).tsum_eq.trans
          (by ring)
  have hcoeff_ne : (q : ℝ) / (2 * ((q : ℝ) + 1)) * (q : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := by positivity
  have hint_eq : (∫ θ in (0 : ℝ)..Real.pi, Real.exp (u * Real.cos θ) *
        sphericalFun q (θ / Real.log q) n * plancherelDensity q (θ / Real.log q)) =
      (Real.pi / ((q : ℝ) / (2 * ((q : ℝ) + 1)) * (q : ℝ) ^ ((n : ℝ) / 2))) *
        ∑' k : ℕ, (q : ℝ) ^ (-(k : ℝ)) *
          (Real.besselI ((n + 2 * k : ℕ) : ℝ) u - Real.besselI ((n + 2 * k + 2 : ℕ) : ℝ) u) := by
    rw [div_mul_eq_mul_div, eq_div_iff hcoeff_ne, mul_comm, ← hmul_int, htsum_int, ← tsum_mul_left]
    exact tsum_congr hF_eval
  rw [hcov, hint_eq, show (q : ℝ) ^ (-(n : ℝ) / 2) = ((q : ℝ) ^ ((n : ℝ) / 2))⁻¹ by
    rw [← Real.rpow_neg hq0.le, neg_div]]
  have hpow_ne : (q : ℝ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hq0 _).ne'
  field_simp [hq0.ne', hlog.ne', hpi.ne', hq1.ne', hpow_ne]

/-- **CMS (i) Exact spectral integral representation**. -/
theorem treeHeatKernelProfile_eq_spectralIntegral {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t)
    (n : ℕ) :
    treeHeatKernelProfile q t n = ((q : ℝ) * Real.log q / (2 * Real.pi * (q + 1))) *
      ∫ lam in (0 : ℝ)..(Real.pi / Real.log q),
        Real.exp (-t * (1 - realSphericalEigenvalue q lam)) *
          sphericalFun q lam n * plancherelDensity q lam := by
  have hcongr : (∫ lam in (0 : ℝ)..(Real.pi / Real.log q),
        Real.exp (-t * (1 - realSphericalEigenvalue q lam)) *
          sphericalFun q lam n * plancherelDensity q lam) =
      Real.exp (-t) * ∫ lam in (0 : ℝ)..(Real.pi / Real.log q),
          Real.exp (treeDiffusivity q t * Real.cos (lam * Real.log q)) *
            sphericalFun q lam n * plancherelDensity q lam := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun lam _ => ?_
    rw [realSphericalEigenvalue_def, treeDiffusivity_def, realSphericalEigenvalue_zero,
      show Real.exp (-t * (1 - 2 * Real.sqrt q / (q + 1) * Real.cos (lam * Real.log q))) =
        Real.exp (-t) * Real.exp (2 * Real.sqrt q / (q + 1) * t * Real.cos (lam * Real.log q)) by
        rw [← Real.exp_add]; congr 1; ring]; ring
  rw [treeHeatKernelProfile_eq_besselDiff hq ht n, hcongr, mul_left_comm _ (Real.exp (-t)),
    spectral_integral_exp_eq_besselDiff hq (treeDiffusivity q t) n, mul_assoc]

/-! ### CMS (iii) Two-Sided Upper and Lower Estimates -/

/-- **CMS (iii) Two-sided estimates in `Real.besselI` form** ( (iii)). -/
theorem treeHeatKernelProfile_two_sided_bounds {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t) (n : ℕ) :
    ((q + 1 : ℝ) / Real.sqrt q) * (Real.exp (-t) / t) * ((1 + (n : ℝ)) * (q : ℝ) ^ (-(n : ℝ) / 2)) *
        Real.besselI ((n + 1 : ℕ) : ℝ) (treeDiffusivity q t) ≤
      treeHeatKernelProfile q t n ∧
    treeHeatKernelProfile q t n ≤
      ((q : ℝ) * ((q : ℝ) + 1) ^ 2 / (Real.sqrt q * ((q : ℝ) - 1) ^ 2)) *
        (Real.exp (-t) / t) * ((1 + (n : ℝ)) * (q : ℝ) ^ (-(n : ℝ) / 2)) *
        Real.besselI ((n + 1 : ℕ) : ℝ) (treeDiffusivity q t) := by
  have hq0 := q_pos hq; have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hqm1 := qm1_pos hq; have hsq0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hu : 0 < treeDiffusivity q t := treeDiffusivity_pos (by omega) ht
  have hsum := summable_treeHeatKernelProfile_series hq ht n
  have hpref : 2 * Real.exp (-t) / treeDiffusivity q t =
      ((q + 1 : ℝ) / Real.sqrt q) * (Real.exp (-t) / t) := by
    rw [treeDiffusivity_def, realSphericalEigenvalue_zero]; field_simp [hsq0.ne', hq1.ne', ht.ne']
  have hcoeff_nn : 0 ≤ (2 * Real.exp (-t)) * (q : ℝ) ^ (-(n : ℝ) / 2) :=
    mul_nonneg (mul_nonneg two_pos.le (Real.exp_pos (-t)).le) (Real.rpow_nonneg hq0.le _)
  rw [treeHeatKernelProfile_def]
  constructor
  · have hk0 := hsum.le_tsum 0 fun k _ =>
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hq0.le _) (by positivity))
        (besselI_nat_nonneg _ hu.le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hk0 hcoeff_nn)
    simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_zero, add_zero, one_mul]
    rw [show ((q + 1 : ℝ) / Real.sqrt q) * (Real.exp (-t) / t) *
        ((1 + (n : ℝ)) * (q : ℝ) ^ (-(n : ℝ) / 2)) *
        Real.besselI ((n + 1 : ℕ) : ℝ) (treeDiffusivity q t) =
      (2 * Real.exp (-t)) * (q : ℝ) ^ (-(n : ℝ) / 2) * (((n + 1 : ℕ) : ℝ) / treeDiffusivity q t *
          Real.besselI ((n + 1 : ℕ) : ℝ) (treeDiffusivity q t)) by rw [← hpref]; push_cast; ring]
  · have hinv_nn : (0 : ℝ) ≤ (q : ℝ)⁻¹ := inv_nonneg.mpr hq0.le
    have hinv_lt : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_q hq)
    have hlin_val : (1 - (q : ℝ)⁻¹)⁻¹ + 2 * ((q : ℝ)⁻¹ / (1 - (q : ℝ)⁻¹) ^ 2) =
        (q : ℝ) * ((q : ℝ) + 1) / ((q : ℝ) - 1) ^ 2 := by
      rw [show 1 - (q : ℝ)⁻¹ = ((q : ℝ) - 1) / (q : ℝ) by field_simp [hq0.ne']]
      field_simp [hq0.ne', hqm1.ne']; ring
    have hmaj_sum : HasSum (fun k : ℕ => ((1 + 2 * (k : ℝ)) * ((q : ℝ)⁻¹) ^ k))
        ((q : ℝ) * ((q : ℝ) + 1) / ((q : ℝ) - 1) ^ 2) := by
      have hgeom := hasSum_geometric_of_lt_one hinv_nn hinv_lt
      have hgeom_lin := hasSum_coe_mul_geometric_of_norm_lt_one
        (by rw [Real.norm_of_nonneg hinv_nn]; exact hinv_lt)
      rw [← hlin_val]
      exact (hgeom.add (hgeom_lin.mul_left 2)).congr_fun fun k => by ring
    have hterm_le : ∀ k : ℕ, (q : ℝ) ^ (-(k : ℝ)) *
          (((n + 2 * k + 1 : ℕ) : ℝ) / treeDiffusivity q t) *
          Real.besselI ((n + 2 * k + 1 : ℕ) : ℝ) (treeDiffusivity q t) ≤
        ((((n + 1 : ℕ) : ℝ) / treeDiffusivity q t) *
          Real.besselI ((n + 1 : ℕ) : ℝ) (treeDiffusivity q t)) *
          ((1 + 2 * (k : ℝ)) * ((q : ℝ)⁻¹) ^ k) := fun k => by
      have hbes : Real.besselI ((n + 2 * k + 1 : ℕ) : ℝ) (treeDiffusivity q t) ≤
          Real.besselI ((n + 1 : ℕ) : ℝ) (treeDiffusivity q t) := by
        rw [show n + 2 * k + 1 = (n + 1) + 2 * k by omega]
        exact besselI_nat_add_two_mul_le (n + 1) k hu.le
      have hlin : ((n + 2 * k + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (1 + 2 * (k : ℝ)) := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) k]
      rw [q_rpow_neg_nat hq]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlin hu.le)
        (by positivity)) hbes (besselI_nat_nonneg _ hu.le) (by positivity)).trans_eq (by ring)
    have hmaj := hmaj_sum.mul_left ((((n + 1 : ℕ) : ℝ) / treeDiffusivity q t) *
      Real.besselI ((n + 1 : ℕ) : ℝ) (treeDiffusivity q t))
    refine (mul_le_mul_of_nonneg_left
      ((hsum.tsum_le_tsum hterm_le hmaj.summable).trans_eq hmaj.tsum_eq) hcoeff_nn).trans_eq ?_
    rw [show (2 * Real.exp (-t)) * (q : ℝ) ^ (-(n : ℝ) / 2) *
        (((((n + 1 : ℕ) : ℝ) / treeDiffusivity q t) *
            Real.besselI ((n + 1 : ℕ) : ℝ) (treeDiffusivity q t)) *
          ((q : ℝ) * ((q : ℝ) + 1) / ((q : ℝ) - 1) ^ 2)) =
      (2 * Real.exp (-t) / treeDiffusivity q t) * ((q : ℝ) * ((q : ℝ) + 1) / ((q : ℝ) - 1) ^ 2) *
        ((1 + (n : ℝ)) * (q : ℝ) ^ (-(n : ℝ) / 2)) *
        Real.besselI ((n + 1 : ℕ) : ℝ) (treeDiffusivity q t) by push_cast; ring, hpref]
    field_simp [hsq0.ne', hqm1.ne', ht.ne']

/-- **CMS (iii) Two-sided estimates in 1D lattice heat kernel (`contSrw1D` /
`Lattice.heatKernel (1 / 2)`) form** ( (iii) and `\cite[Prop. 2.5]{CMS}`). -/
theorem treeHeatKernelProfile_two_sided_bounds_contSrw1D {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t)
    (n : ℕ) :
    ((q + 1 : ℝ) / Real.sqrt q) * (Real.exp (-(1 - realSphericalEigenvalue q 0) * t) / t) *
        sphericalFun q 0 n * TauCeti.Probability.contSrw1D (treeDiffusivity q t) (n + 1 : ℕ) ≤
      treeHeatKernelProfile q t n ∧
    treeHeatKernelProfile q t n ≤
      (Real.sqrt q * ((q : ℝ) + 1) ^ 3 / ((q : ℝ) - 1) ^ 3) *
        (Real.exp (-(1 - realSphericalEigenvalue q 0) * t) / t) *
        sphericalFun q 0 n * TauCeti.Probability.contSrw1D (treeDiffusivity q t) (n + 1 : ℕ) := by
  have hq0 := q_pos hq; have hqm1 := qm1_pos hq
  have hsq0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hu : 0 < treeDiffusivity q t := treeDiffusivity_pos (by omega) ht
  have ⟨hlb, hub⟩ := treeHeatKernelProfile_two_sided_bounds hq ht n
  have ⟨hphi_le, hle_phi⟩ := sphericalFun_zero_comparison hq n
  have hcont : Real.exp (-(1 - realSphericalEigenvalue q 0) * t) / t *
        TauCeti.Probability.contSrw1D (treeDiffusivity q t) (n + 1 : ℕ) =
      Real.exp (-t) / t * Real.besselI ((n + 1 : ℕ) : ℝ) (treeDiffusivity q t) := by
    rw [TauCeti.Probability.contSrw1D_eq_exp_mul_besselI, Int.natAbs_natCast, exp_neg_t_eq q t]
    ring
  have hbes_nn := besselI_nat_nonneg (n + 1) hu.le
  constructor
  · calc
      _ = ((q + 1 : ℝ) / Real.sqrt q) * (Real.exp (-t) / t) *
            sphericalFun q 0 n * Real.besselI ((n + 1 : ℕ) : ℝ) (treeDiffusivity q t) := by
          linear_combination ((q + 1 : ℝ) / Real.sqrt q) * sphericalFun q 0 n * hcont
      _ ≤ _ := (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hphi_le (by positivity)) hbes_nn).trans hlb
  · have hconst : ((q : ℝ) * ((q : ℝ) + 1) ^ 2 / (Real.sqrt q * ((q : ℝ) - 1) ^ 2)) *
        (((q : ℝ) + 1) / ((q : ℝ) - 1)) = Real.sqrt q * ((q : ℝ) + 1) ^ 3 / ((q : ℝ) - 1) ^ 3 := by
      field_simp [hsq0.ne', hqm1.ne']; rw [Real.sq_sqrt hq0.le]
    calc
      treeHeatKernelProfile q t n
        ≤ ((q : ℝ) * ((q : ℝ) + 1) ^ 2 / (Real.sqrt q * ((q : ℝ) - 1) ^ 2)) *
            (Real.exp (-t) / t) * (((q : ℝ) + 1) / ((q : ℝ) - 1) * sphericalFun q 0 n) *
            Real.besselI ((n + 1 : ℕ) : ℝ) (treeDiffusivity q t) :=
          hub.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hle_phi (by positivity)) hbes_nn)
      _ = _ := by
          linear_combination ((Real.exp (-t) / t * Real.besselI ((n + 1 : ℕ) : ℝ)
            (treeDiffusivity q t)) * sphericalFun q 0 n) * hconst -
            (Real.sqrt q * ((q : ℝ) + 1) ^ 3 / ((q : ℝ) - 1) ^ 3 * sphericalFun q 0 n) * hcont

/-! ### Spatial Antitonicity of `treeHeatKernelProfile` -/

private def treeDiffCoeff (q : ℕ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, 0 => ((q : ℝ) / ((q : ℝ) + 1)) * treeDiffCoeff q m 1
  | m + 1, n + 1 => (1 / ((q : ℝ) + 1)) * treeDiffCoeff q m n +
      (1 / ((q : ℝ) + 1)) * treeDiffCoeff q m (n + 1) +
      ((q : ℝ) / ((q : ℝ) + 1)) * treeDiffCoeff q m (n + 2)

private lemma treeDiffCoeff_nonneg (q : ℕ) (m n : ℕ) : 0 ≤ treeDiffCoeff q m n := by
  induction m generalizing n with
  | zero => cases n <;> simp [treeDiffCoeff]
  | succ m ih =>
    cases n with
    | zero => exact mul_nonneg (by positivity) (ih 1)
    | succ n => exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (ih n))
        (mul_nonneg (by positivity) (ih (n + 1)))) (mul_nonneg (by positivity) (ih (n + 2)))
private lemma continuous_plancherelDensity {q : ℕ} (hq : 2 ≤ q) :
    Continuous (plancherelDensity q) := by
  rw [show plancherelDensity q = _ from funext (plancherelDensity_def q)]
  exact Continuous.div (by fun_prop) (by fun_prop) fun lam => by
    simpa [mul_assoc] using (plancherelDenom_pos hq (lam * Real.log q)).ne'
private lemma continuous_realSphericalEigenvalue (q : ℕ) :
    Continuous (realSphericalEigenvalue q) := by
  rw [show realSphericalEigenvalue q = _ from funext (realSphericalEigenvalue_def q)]; fun_prop
private lemma spectral_orthogonality_zero {q : ℕ} (hq : 2 ≤ q) (k : ℕ) :
    ((q : ℝ) * Real.log q / (2 * Real.pi * (q + 1))) *
      ∫ lam in (0 : ℝ)..(Real.pi / Real.log q),
        sphericalFun q lam k * plancherelDensity q lam = if k = 0 then 1 else 0 := by
  have h := spectral_integral_exp_eq_besselDiff hq 0 k
  simp only [zero_mul, Real.exp_zero, one_mul, Real.besselI_zero, Nat.cast_eq_zero] at h; rw [h]
  by_cases hk : k = 0
  · subst hk
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, one_mul, zero_add, ↓reduceIte]
    rw [tsum_eq_single 0]
    · simp
    · intro r hr; rw [ite_eq_right (by omega : 2 * r ≠ 0), ite_eq_right (by omega : 2 * r + 2 ≠ 0),
        sub_self, mul_zero]
  · rw [ite_eq_right hk,
      show (fun r : ℕ => (q : ℝ) ^ (-(r : ℝ)) * ((if k + 2 * r = 0 then (1 : ℝ) else 0) -
          if k + 2 * r + 2 = 0 then (1 : ℝ) else 0)) = fun _ => 0 from funext fun r => by
        rw [ite_eq_right (by omega : k + 2 * r ≠ 0), ite_eq_right (by omega : k + 2 * r + 2 ≠ 0),
          sub_self, mul_zero], tsum_zero, mul_zero]
private lemma treeDiffCoeff_eq_spectralIntegral {q : ℕ} (hq : 2 ≤ q) (m n : ℕ) :
    treeDiffCoeff q m n = ((q : ℝ) * Real.log q / (2 * Real.pi * (q + 1))) *
      ∫ lam in (0 : ℝ)..(Real.pi / Real.log q),
        (1 / ((q : ℝ) + 1) + realSphericalEigenvalue q lam) ^ m *
          (sphericalFun q lam n - sphericalFun q lam (n + 1)) * plancherelDensity q lam := by
  have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hpl := continuous_plancherelDensity hq; have hre := continuous_realSphericalEigenvalue q
  induction m generalizing n with
  | zero =>
    simp only [pow_zero, one_mul, sub_mul]
    have hc : ∀ k, Continuous fun lam : ℝ => sphericalFun q lam k * plancherelDensity q lam :=
      fun k => (continuous_sphericalFun q k).mul hpl
    rw [intervalIntegral.integral_sub ((hc n).intervalIntegrable _ _)
        ((hc (n + 1)).intervalIntegrable _ _),
      mul_sub, spectral_orthogonality_zero hq n, spectral_orthogonality_zero hq (n + 1)]
    cases n <;> simp [treeDiffCoeff]
  | succ m ih =>
    have hcont : ∀ k : ℕ, Continuous (fun lam : ℝ =>
        (1 / ((q : ℝ) + 1) + realSphericalEigenvalue q lam) ^ m *
          (sphericalFun q lam k - sphericalFun q lam (k + 1)) * plancherelDensity q lam) :=
      fun k => ((continuous_const.add hre).pow m).mul
        ((continuous_sphericalFun q k).sub (continuous_sphericalFun q (k + 1))) |>.mul hpl
    cases n with
    | zero =>
      simp only [treeDiffCoeff, ih 1]
      rw [← mul_assoc, mul_comm ((q : ℝ) / ((q : ℝ) + 1)), mul_assoc,
        ← intervalIntegral.integral_const_mul]
      congr 1; refine intervalIntegral.integral_congr fun lam _ => ?_
      have hrec1 := sphericalFun_recurrence (by omega : 1 ≤ q) lam (n := 1) le_rfl
      simp only [Nat.sub_self, sphericalFun_zero_dist, mul_one] at hrec1
      have hphi1 := sphericalFun_one (by omega : 1 ≤ q) lam
      have h1 : (q : ℝ) / ((q : ℝ) + 1) + 1 / ((q : ℝ) + 1) = 1 := by field_simp [hq1.ne']
      rw [sphericalFun_zero_dist, pow_succ]
      linear_combination -(1 / ((q : ℝ) + 1) + realSphericalEigenvalue q lam) ^ m *
        plancherelDensity q lam * (hrec1 - hphi1 - sphericalFun q lam 1 * h1)
    | succ n =>
      simp only [treeDiffCoeff, ih n, ih (n + 1), ih (n + 2)]
      set C : ℝ := (q : ℝ) * Real.log q / (2 * Real.pi * (q + 1))
      set f : ℕ → ℝ → ℝ := fun k lam => (1 / ((q : ℝ) + 1) + realSphericalEigenvalue q lam) ^ m *
        (sphericalFun q lam k - sphericalFun q lam (k + 1)) * plancherelDensity q lam
      have hf : ∀ (a : ℝ) (k : ℕ), IntervalIntegrable (fun lam => a * f k lam) volume
          0 (Real.pi / Real.log q) := fun a k => ((hcont k).const_mul a).intervalIntegrable _ _
      have hlin :
          1 / ((q : ℝ) + 1) * (C * ∫ lam in (0 : ℝ)..(Real.pi / Real.log q), f n lam) +
          1 / ((q : ℝ) + 1) * (C * ∫ lam in (0 : ℝ)..(Real.pi / Real.log q), f (n + 1) lam) +
          (q : ℝ) / ((q : ℝ) + 1) * (C * ∫ lam in (0 : ℝ)..(Real.pi / Real.log q), f (n + 2) lam) =
          C * ∫ lam in (0 : ℝ)..(Real.pi / Real.log q), (1 / ((q : ℝ) + 1) * f n lam +
            1 / ((q : ℝ) + 1) * f (n + 1) lam + (q : ℝ) / ((q : ℝ) + 1) * f (n + 2) lam) := by
        rw [intervalIntegral.integral_add ((hf _ n).add (hf _ (n + 1))) (hf _ (n + 2)),
          intervalIntegral.integral_add (hf _ n) (hf _ (n + 1)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]; ring
      rw [hlin]; congr 1; refine intervalIntegral.integral_congr fun lam _ => ?_
      have hrec1 := sphericalFun_recurrence (by omega : 1 ≤ q) lam (n := n + 1) (by omega)
      have hrec2 := sphericalFun_recurrence (by omega : 1 ≤ q) lam (n := n + 2) (by omega)
      rw [show n + 1 - 1 = n by omega, show n + 1 + 1 = n + 2 by omega] at hrec1
      rw [show n + 2 - 1 = n + 1 by omega, show n + 2 + 1 = n + 3 by omega] at hrec2
      simp only [f]; rw [pow_succ]
      linear_combination -(1 / ((q : ℝ) + 1) + realSphericalEigenvalue q lam) ^ m *
        plancherelDensity q lam * (hrec2 - hrec1)

/-- **Spatial antitonicity of `treeHeatKernelProfile`**: for `2 ≤ q` and `0 < t`,
`n ↦ treeHeatKernelProfile q t n` is antitone (non-increasing in `n`). -/
theorem treeHeatKernelProfile_antitone {q : ℕ} (hq : 2 ≤ q) {t : ℝ} (ht : 0 < t) :
    Antitone (treeHeatKernelProfile q t) := by
  refine antitone_nat_of_succ_le fun n => sub_nonneg.mp ?_
  have hq0 := q_pos hq; have hlog := log_q_pos hq; have hqm1 := qm1_pos hq
  have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hpl := continuous_plancherelDensity hq; have hre := continuous_realSphericalEigenvalue q
  rw [treeHeatKernelProfile_eq_spectralIntegral hq ht n,
    treeHeatKernelProfile_eq_spectralIntegral hq ht (n + 1)]
  set C : ℝ := (q : ℝ) * Real.log q / (2 * Real.pi * (q + 1))
  set shift : ℝ := 1 + 1 / ((q : ℝ) + 1)
  have hcont_k : ∀ k : ℕ, Continuous (fun lam : ℝ =>
      Real.exp (-t * (1 - realSphericalEigenvalue q lam)) *
        sphericalFun q lam k * plancherelDensity q lam) := fun k =>
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub hre))).mul
      (continuous_sphericalFun q k) |>.mul hpl
  rw [← mul_sub, ← intervalIntegral.integral_sub
    ((hcont_k n).intervalIntegrable _ _) ((hcont_k (n + 1)).intervalIntegrable _ _)]
  set H : ℕ → ℝ → ℝ := fun m lam => (t ^ m / (m.factorial : ℝ)) *
    ((1 / ((q : ℝ) + 1) + realSphericalEigenvalue q lam) ^ m *
      (sphericalFun q lam n - sphericalFun q lam (n + 1)) * plancherelDensity q lam)
  have hgam_b : ∀ lam : ℝ, |1 / ((q : ℝ) + 1) + realSphericalEigenvalue q lam| ≤ 2 := fun lam => by
    rw [realSphericalEigenvalue_def]
    have h1 : |1 / ((q : ℝ) + 1)| ≤ 1 := by
      rw [abs_of_pos (by positivity), div_le_one hq1]; linarith
    have hgam : 2 * Real.sqrt q / ((q : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hq1]; nlinarith [sq_nonneg (Real.sqrt q - 1), Real.sq_sqrt hq0.le]
    have h2 : |(2 * Real.sqrt q / ((q : ℝ) + 1)) * Real.cos (lam * Real.log q)| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans hgam
    exact (abs_add_le _ _).trans (by linarith)
  have hphi0_nn : ∀ k : ℕ, 0 ≤ sphericalFun q 0 k := fun k => by
    rw [sphericalFun_zero_param]
    exact mul_nonneg (Real.rpow_nonneg hq0.le _)
      (add_nonneg zero_le_one (mul_nonneg (div_nonneg hqm1.le hq1.le) (Nat.cast_nonneg k)))
  set K : ℝ := (sphericalFun q 0 n + sphericalFun q 0 (n + 1)) *
    (4 * ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2)
  have hK : ∀ lam : ℝ, |sphericalFun q lam n - sphericalFun q lam (n + 1)| *
      |plancherelDensity q lam| ≤ K := fun lam => by
    have hpl_le : plancherelDensity q lam ≤ 4 * ((q : ℝ) + 1) ^ 2 / ((q : ℝ) - 1) ^ 2 := by
      rw [plancherelDensity_def]
      exact (div_le_div_of_nonneg_right
        (by nlinarith [Real.sin_sq_le_one (lam * Real.log q)])
        (by simpa [mul_assoc] using (plancherelDenom_pos hq (lam * Real.log q)).le)).trans
        (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hqm1)
          (by nlinarith [Real.cos_le_one (2 * lam * Real.log q)]))
    rw [abs_of_nonneg (plancherelDensity_nonneg hq lam)]
    exact mul_le_mul ((abs_sub _ _).trans (add_le_add (abs_sphericalFun_le (by omega) lam n)
      (abs_sphericalFun_le (by omega) lam (n + 1)))) hpl_le (plancherelDensity_nonneg hq lam)
      (add_nonneg (hphi0_nn n) (hphi0_nn (n + 1)))
  have hH_pt : ∀ lam : ℝ, Real.exp (-t * (1 - realSphericalEigenvalue q lam)) *
        sphericalFun q lam n * plancherelDensity q lam -
      Real.exp (-t * (1 - realSphericalEigenvalue q lam)) * sphericalFun q lam (n + 1) *
        plancherelDensity q lam = Real.exp (-shift * t) * ∑' m : ℕ, H m lam := fun lam => by
    have hexp : Real.exp (-t * (1 - realSphericalEigenvalue q lam)) = Real.exp (-shift * t) *
        Real.exp (t * (1 / ((q : ℝ) + 1) + realSphericalEigenvalue q lam)) := by
      rw [← Real.exp_add]; congr 1; simp only [shift]; ring
    have hser : HasSum (fun m : ℕ =>
        (t * (1 / ((q : ℝ) + 1) + realSphericalEigenvalue q lam)) ^ m / (m.factorial : ℝ))
        (Real.exp (t * (1 / ((q : ℝ) + 1) + realSphericalEigenvalue q lam))) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp
        (t * (1 / ((q : ℝ) + 1) + realSphericalEigenvalue q lam))
    rw [((hser.mul_right ((sphericalFun q lam n - sphericalFun q lam (n + 1)) *
      plancherelDensity q lam)).congr_fun fun m => by simp only [H, mul_pow]; ring).tsum_eq, hexp]
    ring
  have htsum_int : (∫ lam in (0 : ℝ)..(Real.pi / Real.log q), ∑' m : ℕ, H m lam) =
      ∑' m : ℕ, ∫ lam in (0 : ℝ)..(Real.pi / Real.log q), H m lam := by
    refine intervalIntegral_tsum_of_bound (div_pos Real.pi_pos hlog).le
      (fun m => continuous_const.mul (((continuous_const.add hre).pow m).mul
        ((continuous_sphericalFun q n).sub (continuous_sphericalFun q (n + 1))) |>.mul hpl))
      (M := fun m => K * ((2 * t) ^ m / (m.factorial : ℝ))) (fun m lam _ => ?_)
      ((Real.summable_pow_div_factorial (2 * t)).mul_left K)
    simp only [H, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_nonneg (div_nonneg (pow_nonneg ht.le m) (Nat.cast_nonneg _))]
    rw [mul_assoc (|1 / ((q : ℝ) + 1) + realSphericalEigenvalue q lam| ^ m)]
    exact (mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hgam_b lam) m) (hK lam)
        (by positivity) (by positivity))
      (div_nonneg (pow_nonneg ht.le m) (Nat.cast_nonneg _))).trans_eq (by rw [mul_pow]; ring)
  simp_rw [hH_pt]
  rw [intervalIntegral.integral_const_mul, htsum_int,
    mul_left_comm C (Real.exp (-shift * t)), ← tsum_mul_left]
  refine mul_nonneg (Real.exp_pos _).le (tsum_nonneg fun m => ?_)
  have hm : C * ∫ lam in (0 : ℝ)..(Real.pi / Real.log q), H m lam =
      (t ^ m / (m.factorial : ℝ)) * treeDiffCoeff q m n := by
    rw [treeDiffCoeff_eq_spectralIntegral hq m n]
    simp only [H, intervalIntegral.integral_const_mul]; ring
  rw [hm]; exact mul_nonneg (div_nonneg (pow_nonneg ht.le m) (Nat.cast_nonneg _))
    (treeDiffCoeff_nonneg q m n)

/-! ### Non-Vacuity Witnesses -/
/-- Concrete witness for `q = 2`: `realSphericalEigenvalue 2 0 = 2 √2 / 3`. -/
theorem realSphericalEigenvalue_two_zero : realSphericalEigenvalue 2 0 = 2 * Real.sqrt 2 / 3 := by
  rw [realSphericalEigenvalue_zero]; norm_num
/-- Concrete witness for `q = 2, t = 1, n = 0`: strict positivity of `treeHeatKernelProfile`. -/
theorem treeHeatKernelProfile_two_one_zero_pos : 0 < treeHeatKernelProfile 2 1 0 :=
  treeHeatKernelProfile_pos (by decide) one_pos 0
end ProbabilityTheory
