/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.DiscreteStability.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# Euler Homogeneity and Homogeneous Dynamical Green's Gauges

Building on `PaperLib.Dynamics.DiscreteStability.Basic`, this module develops global dynamics
of positively homogeneous maps on cones and the nonnegative orthant, proved unconditionally under
standard Lean axioms:

1. **$\ell^1$ gauge, nonnegative orthant, and simplex criterion (`PaperLib.Dynamics.l1Norm`,
   `PaperLib.Dynamics.nonnegOrthant`, `PaperLib.Dynamics.IsPosHomogeneousOn`,
   `PaperLib.Dynamics.simplexCrit`)**: $\ell^1$ gauge and norm equivalence on `Fin n → ℝ`,
   degree-$d$ positive homogeneity, vanishing at $0$, and two-sided degree-$d$ bounds ($d > 0$)
   via the unit $\ell^1$-simplex.
2. **Euler homogeneity and non-attraction
   (`PaperLib.Dynamics.hasFDerivAt_smul_eq_of_isPosHomogeneous`,
   `PaperLib.Dynamics.mem_complexifiedSpectrum_of_isFixedPt_of_isPosHomogeneous`,
   `PaperLib.Dynamics.not_isDiscreteAttractingPt_of_isPosHomogeneous`,
   `PaperLib.Dynamics.isDiscreteNonhyperbolicPt_of_isFixedPt_of_isPosHomogeneous_one`)**:
   Euler's identity $D F(x)(x) = d \, F(x)$, spectral inclusion
   $d \in \sigma_{\mathbb{C}}(D F(x)_{\mathbb{C}})$, and non-attraction for $d \ge 1$.
3. **Homogeneous degree-$d$ Green's gauge (`PaperLib.Dynamics.homogGreenGauge`)**: for any real
   degree $d > 1$, the logarithmic telescoping gauge
   $\Phi_{d, F}(x) = \lim_{m \to \infty} \|F^m(x)\|_1^{d^{-m}}$, uniform convergence, two-sided
   linear bounds $a^{1/(d-1)} \|x\|_1 \le \Phi_{d, F}(x) \le b^{1/(d-1)} \|x\|_1$, continuity,
   degree-$1$ homogeneity, $\Phi_{d, F}(F(x)) = \Phi_{d, F}(x)^d$, basin trichotomy, compact
   invariant $\Sigma_1$, envelope monotonicity, comparison, and sub- and super-solution criteria.

## Main definitions

* `PaperLib.Dynamics.l1Norm`, `PaperLib.Dynamics.nonnegOrthant`,
  `PaperLib.Dynamics.IsPosHomogeneousOn`, `PaperLib.Dynamics.homogGreenGauge`.

## Main results

* `PaperLib.Dynamics.norm_le_l1Norm`, `PaperLib.Dynamics.l1Norm_le_mul_norm`,
  `PaperLib.Dynamics.l1Norm_euclidean_bounds`,
  `PaperLib.Dynamics.apply_zero_of_continuousOn_nonnegOrthant`, `PaperLib.Dynamics.simplexCrit`.
* `PaperLib.Dynamics.hasFDerivAt_smul_eq_of_isPosHomogeneousReal`,
  `PaperLib.Dynamics.hasFDerivAt_smul_eq_of_isPosHomogeneous`,
  `PaperLib.Dynamics.real_mem_complexifiedSpectrum_of_apply_eq_smul`,
  `PaperLib.Dynamics.mem_complexifiedSpectrum_of_isFixedPt_of_isPosHomogeneousReal`,
  `PaperLib.Dynamics.mem_complexifiedSpectrum_of_isFixedPt_of_isPosHomogeneous`,
  `PaperLib.Dynamics.not_isDiscreteAttractingPt_of_isPosHomogeneousReal`,
  `PaperLib.Dynamics.not_isDiscreteAttractingPt_of_isPosHomogeneous`,
  `PaperLib.Dynamics.isDiscreteNonhyperbolicPt_of_isFixedPt_of_isPosHomogeneous_one`.
* `PaperLib.Dynamics.tendsto_l1Norm_rpow_homogGreenGauge`,
  `PaperLib.Dynamics.dist_rescaledLog_le_of_le`,
  `PaperLib.Dynamics.tendstoUniformlyOn_rescaledLog`,
  `PaperLib.Dynamics.homogGreenGauge_bounds`, `PaperLib.Dynamics.homogGreenGauge_pos`,
  `PaperLib.Dynamics.continuousOn_homogGreenGauge`, `PaperLib.Dynamics.homogGreenGauge_smul`,
  `PaperLib.Dynamics.homogGreenGauge_apply`, `PaperLib.Dynamics.homogGreenGauge_iterate`,
  `PaperLib.Dynamics.tendsto_zero_iff_homogGreenGauge_lt_one`,
  `PaperLib.Dynamics.tendsto_norm_atTop_iff_one_lt_homogGreenGauge`,
  `PaperLib.Dynamics.isCompact_homogGreenGauge_eq_one`,
  `PaperLib.Dynamics.mapsTo_homogGreenGauge_eq_one`,
  `PaperLib.Dynamics.homogGreenGauge_eq_one_iff_not_tendsto`,
  `PaperLib.Dynamics.homogGreenGauge_apply_eq_one_iff`,
  `PaperLib.Dynamics.l1Norm_iterate_bounds_of_homogGreenGauge_eq_one`,
  `PaperLib.Dynamics.homogGreenGauge_eq_one_of_isPeriodicPt`,
  `PaperLib.Dynamics.homogGreenGauge_smul_eq_one_iff`,
  `PaperLib.Dynamics.envelope_lower_mono`, `PaperLib.Dynamics.envelope_upper_antitone`,
  `PaperLib.Dynamics.envelope_sandwich`, `PaperLib.Dynamics.homogGreenGauge_mono_of_monoOn`,
  `PaperLib.Dynamics.homogGreenGauge_lt_of_lt_of_monoOn`,
  `PaperLib.Dynamics.homogGreenGauge_le_of_le_fun`,
  `PaperLib.Dynamics.homogGreenGauge_le_of_apply_le_smul`,
  `PaperLib.Dynamics.tendsto_zero_of_apply_le_smul_lt_one`,
  `PaperLib.Dynamics.le_homogGreenGauge_of_smul_le_apply`,
  `PaperLib.Dynamics.tendsto_norm_atTop_of_one_lt_smul_le_apply`.

## References

* B. Lemmens and R. Nussbaum, *Nonlinear Perron–Frobenius Theory*, Cambridge Tracts in
  Mathematics **189**, Cambridge University Press, 2012, doi:10.1017/cbo9781139026079.
* S. Wiggins, *Introduction to Applied Nonlinear Dynamical Systems and Chaos*, Texts in Applied
  Mathematics **2**, Springer, 2003, doi:10.1007/b97481.
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Encyclopedia of Mathematics and its Applications **54**, Cambridge University Press, 1995,
  doi:10.1017/cbo9780511809187.
* Florian Bridoux, Maximilien Gadouleau, David C. Kutner, Adrien Richard, *Period Piece:
  NEXPTIME-complete problems on digraphs via Boolean network dynamics*, arXiv:2610.16561 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Topology

namespace PaperLib.Dynamics

open _root_.Dynamics

/-! ### Section 1: $\ell^1$ gauge, nonnegative orthant, and simplex criterion -/

section GaugeAndOrthant

/-- The $\ell^1$ gauge $\|x\|_1 = \sum_{i=1}^n |x_i|$ on `Fin n → ℝ`. -/
@[expose] def l1Norm {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ i, |x i|

/-- Definitional equality for `PaperLib.Dynamics.l1Norm`. -/
lemma l1Norm_def {n : ℕ} (x : Fin n → ℝ) : l1Norm x = ∑ i, |x i| := rfl

/-- The $\ell^1$ gauge is everywhere nonnegative. -/
theorem l1Norm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)

/-- The $\ell^1$ gauge of $0$ vanishes. -/
@[simp, grind =] theorem l1Norm_zero {n : ℕ} : l1Norm (0 : Fin n → ℝ) = 0 := by simp [l1Norm_def]

/-- The $\ell^1$ gauge vanishes if and only if the vector is zero. -/
@[simp, grind =] theorem l1Norm_eq_zero_iff {n : ℕ} {x : Fin n → ℝ} : l1Norm x = 0 ↔ x = 0 := by
  rw [l1Norm_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ abs_nonneg (x i))]; simp [funext_iff]

/-- Every nonzero vector has strictly positive $\ell^1$ gauge. -/
theorem l1Norm_pos_of_ne_zero {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < l1Norm x :=
  lt_of_le_of_ne (l1Norm_nonneg x) (fun h ↦ hx (l1Norm_eq_zero_iff.mp h.symm))

/-- Positive scaling of `l1Norm` under scalar multiplication. -/
theorem l1Norm_smul {n : ℕ} (c : ℝ) (x : Fin n → ℝ) : l1Norm (c • x) = |c| * l1Norm x := by
  simp [l1Norm_def, abs_mul, Finset.mul_sum]

/-- Coordinatewise monotonicity of `l1Norm` for vectors with nonnegative coordinates. -/
theorem l1Norm_mono_of_nonneg {n : ℕ} {x y : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (hxy : x ≤ y) :
    l1Norm x ≤ l1Norm y := Finset.sum_le_sum fun i _ ↦ by
  simpa only [abs_of_nonneg (hx i), abs_of_nonneg ((hx i).trans (hxy i))] using hxy i

/-- The canonical sup norm on `Fin n → ℝ` is bounded above by `l1Norm`. -/
theorem norm_le_l1Norm {n : ℕ} (x : Fin n → ℝ) : ‖x‖ ≤ l1Norm x := by
  refine (pi_norm_le_iff_of_nonneg (l1Norm_nonneg x)).mpr fun i ↦ ?_
  rw [l1Norm_def, Real.norm_eq_abs]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (x j)) (Finset.mem_univ i)

/-- The $\ell^1$ gauge on `Fin n → ℝ` is bounded above by $n \|x\|$. -/
theorem l1Norm_le_mul_norm {n : ℕ} (x : Fin n → ℝ) : l1Norm x ≤ (n : ℝ) * ‖x‖ := by
  calc l1Norm x = ∑ i : Fin n, ‖x i‖ := by simp [l1Norm_def, Real.norm_eq_abs]
    _ ≤ ∑ _i : Fin n, ‖x‖ := Finset.sum_le_sum fun i _ ↦ norm_le_pi_norm x i
    _ = (n : ℝ) * ‖x‖ := by simp

/-- Equivalence chain between sup norm, Euclidean $\ell^2$ norm, and `l1Norm` on `Fin n → ℝ`:
$\|x\|_\infty \le \|x\|_2 \le \|x\|_1 \le \sqrt{n} \|x\|_2 \le n \|x\|_\infty$. -/
theorem l1Norm_euclidean_bounds {n : ℕ} (x : Fin n → ℝ) :
    let norm2 : ℝ := Real.sqrt (∑ i : Fin n, x i ^ 2)
    ‖x‖ ≤ norm2 ∧ norm2 ≤ l1Norm x ∧ l1Norm x ≤ Real.sqrt (n : ℝ) * norm2 ∧
      Real.sqrt (n : ℝ) * norm2 ≤ (n : ℝ) * ‖x‖ := by
  intro norm2
  have hsq_sum : 0 ≤ ∑ i : Fin n, x i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
  have hnorm_le_n2 : ‖x‖ ≤ norm2 := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i))
  have hn2_le_l1 : norm2 ≤ l1Norm x := by
    refine Real.sqrt_le_iff.mpr ⟨l1Norm_nonneg x, ?_⟩
    calc ∑ i : Fin n, x i ^ 2 = ∑ i : Fin n, |x i| ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ (sq_abs (x i)).symm
      _ ≤ (∑ i : Fin n, |x i|) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (x i)
  have hl1_le_sqrt : l1Norm x ≤ Real.sqrt (n : ℝ) * norm2 := by
    have hcs : (∑ i : Fin n, (1 : ℝ) * |x i|) ^ 2 ≤
        (∑ _i : Fin n, (1 : ℝ) ^ 2) * ∑ i : Fin n, |x i| ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) fun i ↦ |x i|
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← l1Norm_def, sq_abs] at hcs
    have hsq := Real.sqrt_le_sqrt hcs
    rwa [Real.sqrt_sq (l1Norm_nonneg x), Real.sqrt_mul (Nat.cast_nonneg n)] at hsq
  have hsqrt_le_sup : Real.sqrt (n : ℝ) * norm2 ≤ (n : ℝ) * ‖x‖ := by
    have hsum_bd : ∑ i : Fin n, x i ^ 2 ≤ (n : ℝ) * ‖x‖ ^ 2 := by
      have hterm : ∀ i : Fin n, x i ^ 2 ≤ ‖x‖ ^ 2 := fun i ↦ by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i) 2
      calc ∑ i : Fin n, x i ^ 2 ≤ ∑ _i : Fin n, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (n : ℝ) * ‖x‖ ^ 2 := by simp
    have hle : norm2 ≤ Real.sqrt (n : ℝ) * ‖x‖ := by
      have hsq := Real.sqrt_le_sqrt hsum_bd
      rwa [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (norm_nonneg x)] at hsq
    calc Real.sqrt (n : ℝ) * norm2
        ≤ Real.sqrt (n : ℝ) * (Real.sqrt (n : ℝ) * ‖x‖) :=
            mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)
      _ = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * ‖x‖ := by ring
      _ = (n : ℝ) * ‖x‖ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]
  exact ⟨hnorm_le_n2, hn2_le_l1, hl1_le_sqrt, hsqrt_le_sup⟩

/-- The $\ell^1$ gauge is continuous on `Fin n → ℝ`. -/
theorem continuous_l1Norm {n : ℕ} : Continuous (l1Norm (n := n)) :=
  continuous_finsetSum _ fun i _ ↦ (continuous_apply i).abs

/-- The nonnegative orthant $\mathbb{R}_+^n = \{x \in \mathbb{R}^n \mid \forall i, 0 \le x_i\}$. -/
@[expose] def nonnegOrthant (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ x i}

/-- Definitional equality for `PaperLib.Dynamics.nonnegOrthant`. -/
lemma nonnegOrthant_def (n : ℕ) : nonnegOrthant n = {x : Fin n → ℝ | ∀ i, 0 ≤ x i} := rfl

/-- Membership characterization for `PaperLib.Dynamics.nonnegOrthant`. -/
theorem mem_nonnegOrthant_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ nonnegOrthant n ↔ ∀ i, 0 ≤ x i := Iff.rfl

/-- The origin belongs to the nonnegative orthant. -/
theorem zero_mem_nonnegOrthant (n : ℕ) : (0 : Fin n → ℝ) ∈ nonnegOrthant n := fun _ ↦ le_rfl

/-- The nonnegative orthant is closed under nonnegative scalar multiplication. -/
theorem smul_mem_nonnegOrthant {n : ℕ} {t : ℝ} {x : Fin n → ℝ} (ht : 0 ≤ t)
    (hx : x ∈ nonnegOrthant n) : t • x ∈ nonnegOrthant n := fun i ↦ mul_nonneg ht (hx i)

/-- On the nonnegative orthant, `l1Norm x` equals $\sum_i x_i$. -/
theorem l1Norm_eq_sum_of_mem_nonnegOrthant {n : ℕ} {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) :
    l1Norm x = ∑ i, x i := Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hx i)

/-- The nonnegative orthant is closed in `Fin n → ℝ`. -/
theorem isClosed_nonnegOrthant (n : ℕ) : IsClosed (nonnegOrthant n) := by
  rw [show nonnegOrthant n = ⋂ i : Fin n, {x : Fin n → ℝ | 0 ≤ x i} by
    ext x; simp [mem_nonnegOrthant_iff]]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)

/-- Positive homogeneity of degree $d \in \mathbb{R}$ on $C \subseteq E$:
$F(t x) = t^d F(x)$ for $t > 0$ and $x \in C$. -/
@[expose] def IsPosHomogeneousOn {E : Type*} [SMul ℝ E] (d : ℝ) (C : Set E) (F : E → E) : Prop :=
  ∀ ⦃t : ℝ⦄, 0 < t → ∀ ⦃x : E⦄, x ∈ C → F (t • x) = (t ^ d) • F x

/-- Definitional equality for `PaperLib.Dynamics.IsPosHomogeneousOn`. -/
lemma isPosHomogeneousOn_def {E : Type*} [SMul ℝ E] (d : ℝ) (C : Set E) (F : E → E) :
    IsPosHomogeneousOn d C F =
      (∀ ⦃t : ℝ⦄, 0 < t → ∀ ⦃x : E⦄, x ∈ C → F (t • x) = (t ^ d) • F x) := rfl

/-- Characterization of `PaperLib.Dynamics.IsPosHomogeneousOn`. -/
lemma isPosHomogeneousOn_iff {E : Type*} [SMul ℝ E] {d : ℝ} {C : Set E}
    {F : E → E} : IsPosHomogeneousOn d C F ↔
      ∀ ⦃t : ℝ⦄, 0 < t → ∀ ⦃x : E⦄, x ∈ C → F (t • x) = (t ^ d) • F x := Iff.rfl

/-- Any continuous positively homogeneous map of degree $d > 0$ on $\mathbb{R}_+^n$ vanishes
at $0$. -/
theorem apply_zero_of_continuousOn_nonnegOrthant {n : ℕ} {d : ℝ} (hd : 0 < d)
    {F : (Fin n → ℝ) → (Fin n → ℝ)} (hcont : ContinuousOn F (nonnegOrthant n))
    (hhom : IsPosHomogeneousOn d (nonnegOrthant n) F) : F 0 = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Subsingleton.elim (F 0) 0
  · let u₀ : Fin n → ℝ := Pi.single ⟨0, hn⟩ (1 : ℝ)
    have hu₀ : u₀ ∈ nonnegOrthant n := fun i ↦ by by_cases hi : i = ⟨0, hn⟩ <;> simp [u₀, hi]
    have htend : Tendsto (fun t : ℝ ↦ t • u₀) (𝓝[>] 0) (𝓝[nonnegOrthant n] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨by
        have hc : Continuous (fun t : ℝ ↦ t • u₀) := continuous_id.smul continuous_const
        simpa only [zero_smul] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun t ht ↦ smul_mem_nonnegOrthant ht.le hu₀⟩
    have h1 := (hcont 0 (zero_mem_nonnegOrthant n)).tendsto.comp htend
    have h2 : Tendsto (fun t : ℝ ↦ F (t • u₀)) (𝓝[>] 0) (𝓝 0) := by
      have hc2 : Continuous (fun t : ℝ ↦ (t ^ d) • F u₀) :=
        (continuous_id.rpow_const fun _ ↦ Or.inr hd.le).smul continuous_const
      have heq : (fun t : ℝ ↦ F (t • u₀)) =ᶠ[𝓝[>] 0] fun t : ℝ ↦ (t ^ d) • F u₀ :=
        eventually_nhdsWithin_of_forall fun t ht ↦ hhom ht hu₀
      refine Tendsto.congr' heq.symm ?_
      simpa only [Real.zero_rpow hd.ne', zero_smul] using
        (hc2.tendsto 0).mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique h1 h2

private lemma l1Norm_apply_eq_rpow_mul_simplex {n : ℕ} {d : ℝ}
    {F : (Fin n → ℝ) → (Fin n → ℝ)} (hhom : IsPosHomogeneousOn d (nonnegOrthant n) F)
    {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) (hx0 : x ≠ 0) :
    (l1Norm x)⁻¹ • x ∈ nonnegOrthant n ∧ l1Norm ((l1Norm x)⁻¹ • x) = 1 ∧
      l1Norm (F x) = l1Norm (F ((l1Norm x)⁻¹ • x)) * l1Norm x ^ d := by
  have hpos := l1Norm_pos_of_ne_zero hx0
  have hu_orth := smul_mem_nonnegOrthant (inv_nonneg.mpr hpos.le) hx
  have hFx : F x = (l1Norm x ^ d) • F ((l1Norm x)⁻¹ • x) := by
    conv_lhs => rw [show x = l1Norm x • ((l1Norm x)⁻¹ • x) by
      simp [smul_smul, mul_inv_cancel₀ hpos.ne']]
    exact hhom hpos hu_orth
  refine ⟨hu_orth, by rw [l1Norm_smul, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne'],
    by rw [hFx, l1Norm_smul, abs_of_nonneg (Real.rpow_nonneg hpos.le d), mul_comm]⟩

/-- **Simplex Criterion on $\mathbb{R}_+^n$.** For continuous degree-$d$ ($d > 0$) positively
homogeneous $F \colon \mathbb{R}_+^n \to \mathbb{R}^n$, there exists $b \ge 0$ with
$\|F(x)\|_1 \le b \|x\|_1^d$, and $\exists a > 0$ with $a \|x\|_1^d \le \|F(x)\|_1$ iff
$F(x) \neq 0$ for all $x \in \mathbb{R}_+^n \setminus \{0\}$. -/
theorem simplexCrit {n : ℕ} {d : ℝ} (hd : 0 < d)
    {F : (Fin n → ℝ) → (Fin n → ℝ)} (hcont : ContinuousOn F (nonnegOrthant n))
    (hhom : IsPosHomogeneousOn d (nonnegOrthant n) F) :
    (∃ b ≥ 0, ∀ x ∈ nonnegOrthant n, l1Norm (F x) ≤ b * l1Norm x ^ d) ∧
      ((∃ a > 0, ∀ x ∈ nonnegOrthant n, a * l1Norm x ^ d ≤ l1Norm (F x)) ↔
        ∀ x ∈ nonnegOrthant n, x ≠ 0 → F x ≠ 0) := by
  have hF0 := apply_zero_of_continuousOn_nonnegOrthant hd hcont hhom
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨⟨0, le_rfl, fun x _ ↦ by simp [l1Norm_def]⟩, ?_⟩
    exact ⟨fun _ x _ hx0 ↦ absurd (Subsingleton.elim x 0) hx0, fun _ ↦
      ⟨1, one_pos, fun x _ ↦ by simp [l1Norm_def, Real.zero_rpow hd.ne']⟩⟩
  · let S : Set (Fin n → ℝ) := {u ∈ nonnegOrthant n | l1Norm u = 1}
    have hS_closed : IsClosed S := (isClosed_nonnegOrthant n).inter
      (isClosed_eq continuous_l1Norm
        (continuous_const : Continuous fun _ : Fin n → ℝ ↦ (1 : ℝ)))
    have hS_sub : S ⊆ Metric.closedBall 0 1 := fun u hu ↦ by
      dsimp only [S] at hu; rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_l1Norm u).trans_eq hu.2
    have hS_compact : IsCompact S :=
      (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset hS_closed hS_sub
    let e₀ : Fin n → ℝ := Pi.single ⟨0, hn⟩ (1 : ℝ)
    have he₀ : e₀ ∈ nonnegOrthant n := fun i ↦ by by_cases hi : i = ⟨0, hn⟩ <;> simp [e₀, hi]
    have hS_ne : S.Nonempty := ⟨e₀, he₀, by simp [l1Norm_eq_sum_of_mem_nonnegOrthant he₀, e₀]⟩
    have hcont_norm : ContinuousOn (fun u ↦ l1Norm (F u)) S :=
      continuous_l1Norm.comp_continuousOn (hcont.mono fun _ hu ↦ hu.1)
    obtain ⟨u_max, _, hu_max⟩ := hS_compact.exists_isMaxOn hS_ne hcont_norm
    obtain ⟨u_min, hu_min_mem, hu_min⟩ := hS_compact.exists_isMinOn hS_ne hcont_norm
    refine ⟨⟨l1Norm (F u_max), l1Norm_nonneg _, fun x hx ↦ ?_⟩, ?_⟩
    · by_cases hx0 : x = 0
      · simp [hx0, hF0, Real.zero_rpow hd.ne']
      · obtain ⟨hu_o, hu_n, hEq⟩ := l1Norm_apply_eq_rpow_mul_simplex hhom hx hx0
        rw [hEq]
        exact mul_le_mul_of_nonneg_right (hu_max ⟨hu_o, hu_n⟩)
          (Real.rpow_nonneg (l1Norm_nonneg _) _)
    constructor
    · rintro ⟨a, ha_pos, ha_le⟩ x hx hx0 hFx0
      exact (mul_pos ha_pos (Real.rpow_pos_of_pos (l1Norm_pos_of_ne_zero hx0) d)).not_ge
        (by simpa [hFx0] using ha_le x hx)
    · intro hne
      have hu_min_ne : u_min ≠ 0 := fun h0 ↦ by have h1 := hu_min_mem.2; simp [h0] at h1
      refine ⟨l1Norm (F u_min), l1Norm_pos_of_ne_zero (hne u_min hu_min_mem.1 hu_min_ne),
        fun x hx ↦ ?_⟩
      by_cases hx0 : x = 0
      · simp [hx0, hF0, Real.zero_rpow hd.ne']
      · obtain ⟨hu_o, hu_n, hEq⟩ := l1Norm_apply_eq_rpow_mul_simplex hhom hx hx0
        rw [hEq]
        exact mul_le_mul_of_nonneg_right (hu_min ⟨hu_o, hu_n⟩)
          (Real.rpow_nonneg (l1Norm_nonneg _) _)

end GaugeAndOrthant

/-! ### Section 2: Euler homogeneity and fixed-point non-attraction -/

section EulerHomogeneity

/-- **Euler's Homogeneity Identity (real degree).** -/
theorem hasFDerivAt_smul_eq_of_isPosHomogeneousReal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → E} {L : E →L[ℝ] E} {x : E} {d : ℝ} (hF : HasFDerivAt F L x)
    (hhom : ∀ᶠ t in 𝓝 (1 : ℝ), F (t • x) = (t ^ d) • F x) : L x = d • F x := by
  have hray : HasDerivAt (fun t : ℝ ↦ t • x) ((1 : ℝ) • x) 1 :=
    (hasDerivAt_id (1 : ℝ)).smul_const x
  rw [one_smul] at hray
  have hF1 : HasFDerivAt F L ((1 : ℝ) • x) := by rwa [one_smul]
  have hrpow : HasDerivAt (fun t : ℝ ↦ (t ^ d) • F x) ((d * (1 : ℝ) ^ (d - 1)) • F x) 1 :=
    (Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)).smul_const (F x)
  rw [Real.one_rpow, mul_one] at hrpow
  exact (hF1.comp_hasDerivAt 1 hray).unique (hrpow.congr_of_eventuallyEq hhom)

/-- **Euler's Homogeneity Identity (natural degree).** -/
theorem hasFDerivAt_smul_eq_of_isPosHomogeneous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {L : E →L[ℝ] E} {x : E} {d : ℕ} (hF : HasFDerivAt F L x)
    (hhom : ∀ᶠ t in 𝓝 (1 : ℝ), F (t • x) = t ^ d • F x) : L x = (d : ℝ) • F x :=
  hasFDerivAt_smul_eq_of_isPosHomogeneousReal hF <| by
    filter_upwards [hhom, Ioi_mem_nhds zero_lt_one] with t ht _; rw [ht, Real.rpow_natCast]

/-- Any real eigenvalue $r$ of a finite-dimensional real linear endomorphism $L$ with a nonzero
eigenvector belongs to `complexifiedSpectrum L`. -/
theorem real_mem_complexifiedSpectrum_of_apply_eq_smul {V : Type*} [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] {L : V →ₗ[ℝ] V} {r : ℝ} {v : V}
    (hv : v ≠ 0) (hLv : L v = r • v) : (r : ℂ) ∈ complexifiedSpectrum L := by
  rw [mem_complexifiedSpectrum_iff_aeval_charpoly]
  have hr : r ∈ spectrum ℝ L := by
    rw [← Module.End.hasEigenvalue_iff_mem_spectrum, Module.End.hasEigenvalue_iff,
      Submodule.ne_bot_iff]
    exact ⟨v, by simp [hLv], hv⟩
  rw [Module.End.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def] at hr
  have haeval : Polynomial.aeval (r : ℂ) L.charpoly = ((L.charpoly.eval r : ℝ) : ℂ) := by
    rw [← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply, Complex.coe_algebraMap,
      Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]
  rw [haeval, hr, Complex.ofReal_zero]

section FiniteDimensionalEuler

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Spectral Inclusion at Nonzero Fixed Points (real degree).** -/
theorem mem_complexifiedSpectrum_of_isFixedPt_of_isPosHomogeneousReal {F : E → E} {x : E} {d : ℝ}
    (hx : x ≠ 0) (hfp : Function.IsFixedPt F x) (hdiff : DifferentiableAt ℝ F x)
    (hhom : ∀ᶠ t in 𝓝 (1 : ℝ), F (t • x) = (t ^ d) • F x) :
    (d : ℂ) ∈ complexifiedSpectrum (fderiv ℝ F x).toLinearMap := by
  have heuler := hasFDerivAt_smul_eq_of_isPosHomogeneousReal hdiff.hasFDerivAt hhom
  rw [hfp.eq] at heuler; exact real_mem_complexifiedSpectrum_of_apply_eq_smul hx heuler

/-- **Spectral Inclusion at Nonzero Fixed Points (natural degree).** -/
theorem mem_complexifiedSpectrum_of_isFixedPt_of_isPosHomogeneous {F : E → E} {x : E} {d : ℕ}
    (hx : x ≠ 0) (hfp : Function.IsFixedPt F x) (hdiff : DifferentiableAt ℝ F x)
    (hhom : ∀ᶠ t in 𝓝 (1 : ℝ), F (t • x) = t ^ d • F x) :
    (d : ℂ) ∈ complexifiedSpectrum (fderiv ℝ F x).toLinearMap := by
  have heuler := hasFDerivAt_smul_eq_of_isPosHomogeneous hdiff.hasFDerivAt hhom
  rw [hfp.eq] at heuler; simpa using real_mem_complexifiedSpectrum_of_apply_eq_smul hx heuler

/-- **Non-Attraction for Degree $d \ge 1$ (real degree).** -/
theorem not_isDiscreteAttractingPt_of_isPosHomogeneousReal {F : E → E} {x : E} {d : ℝ}
    (hd : 1 ≤ d) (hx : x ≠ 0) (hfp : Function.IsFixedPt F x) (hdiff : DifferentiableAt ℝ F x)
    (hhom : ∀ᶠ t in 𝓝 (1 : ℝ), F (t • x) = (t ^ d) • F x) : ¬ IsDiscreteAttractingPt F x := by
  intro ha
  have hnorm : 1 ≤ ‖(d : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hd)]; exact hd
  exact not_isDiscreteAttracting_of_mem_complexifiedSpectrum
    (mem_complexifiedSpectrum_of_isFixedPt_of_isPosHomogeneousReal hx hfp hdiff hhom) hnorm
    ha.isDiscreteAttracting

/-- **Non-Attraction for Degree $d \ge 1$ (natural degree).** -/
theorem not_isDiscreteAttractingPt_of_isPosHomogeneous {F : E → E} {x : E} {d : ℕ}
    (hd : 1 ≤ d) (hx : x ≠ 0) (hfp : Function.IsFixedPt F x) (hdiff : DifferentiableAt ℝ F x)
    (hhom : ∀ᶠ t in 𝓝 (1 : ℝ), F (t • x) = t ^ d • F x) : ¬ IsDiscreteAttractingPt F x := by
  intro ha
  have hnorm : 1 ≤ ‖(d : ℂ)‖ := by rw [Complex.norm_natCast]; exact_mod_cast hd
  exact not_isDiscreteAttracting_of_mem_complexifiedSpectrum
    (mem_complexifiedSpectrum_of_isFixedPt_of_isPosHomogeneous hx hfp hdiff hhom) hnorm
    ha.isDiscreteAttracting

/-- **Degree-1 Nonhyperbolicity.** -/
theorem isDiscreteNonhyperbolicPt_of_isFixedPt_of_isPosHomogeneous_one {F : E → E} {x : E}
    (hx : x ≠ 0) (hfp : Function.IsFixedPt F x) (hdiff : DifferentiableAt ℝ F x)
    (hhom : ∀ᶠ t in 𝓝 (1 : ℝ), F (t • x) = t • F x) :
    IsDiscreteNonhyperbolicPt F x :=
  ⟨hfp, hdiff, (1 : ℂ), by
    simpa using mem_complexifiedSpectrum_of_isFixedPt_of_isPosHomogeneous (d := 1) hx hfp hdiff
      (by simpa only [pow_one] using hhom),
    by simp⟩

end FiniteDimensionalEuler

end EulerHomogeneity

/-! ### Section 3: Homogeneous degree-$d$ dynamical Green's gauge ($d > 1$) -/

section HomogeneousGreenGauge

/-- The homogeneous dynamical Green's gauge
$\Phi_{d, F}(x) = \lim_{m \to \infty} \|F^m(x)\|_1^{d^{-m}}$ of a degree-$d$ map $F$ ($d > 1$) on
$\mathbb{R}_+^n$, defined via the logarithmic telescoping series. -/
@[expose] noncomputable def homogGreenGauge {n : ℕ} (d : ℝ) (F : (Fin n → ℝ) → (Fin n → ℝ))
    (x : Fin n → ℝ) : ℝ :=
  if x = 0 then 0 else Real.exp (Real.log (l1Norm x) + ∑' m : ℕ, d⁻¹ ^ (m + 1) *
    (Real.log (l1Norm (F^[m + 1] x)) - d * Real.log (l1Norm (F^[m] x))))

/-- Definitional equality for `PaperLib.Dynamics.homogGreenGauge`. -/
lemma homogGreenGauge_def {n : ℕ} (d : ℝ) (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    homogGreenGauge d F x = if x = 0 then 0 else Real.exp (Real.log (l1Norm x) +
      ∑' m : ℕ, d⁻¹ ^ (m + 1) *
        (Real.log (l1Norm (F^[m + 1] x)) - d * Real.log (l1Norm (F^[m] x)))) := rfl

/-- The homogeneous dynamical Green's gauge vanishes at $0$. -/
@[simp, grind =] theorem homogGreenGauge_zero {n : ℕ} (d : ℝ) (F : (Fin n → ℝ) → (Fin n → ℝ)) :
    homogGreenGauge d F 0 = 0 := by simp [homogGreenGauge_def]

/-- Evaluation of `PaperLib.Dynamics.homogGreenGauge` at a nonzero vector $x \neq 0$. -/
theorem homogGreenGauge_of_ne_zero {n : ℕ} (d : ℝ) (F : (Fin n → ℝ) → (Fin n → ℝ))
    {x : Fin n → ℝ} (hx : x ≠ 0) :
    homogGreenGauge d F x = Real.exp (Real.log (l1Norm x) + ∑' m : ℕ, d⁻¹ ^ (m + 1) *
      (Real.log (l1Norm (F^[m + 1] x)) - d * Real.log (l1Norm (F^[m] x)))) := by
  simp [homogGreenGauge_def, hx]

/-- Nonnegativity of `homogGreenGauge` everywhere. -/
theorem homogGreenGauge_nonneg {n : ℕ} (d : ℝ) (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    0 ≤ homogGreenGauge d F x := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · rw [homogGreenGauge_of_ne_zero d F hx0]; exact (Real.exp_pos _).le

private lemma apply_zero_of_l1Norm_le {n : ℕ} {d : ℝ} (hd : 1 < d)
    {F : (Fin n → ℝ) → (Fin n → ℝ)} {b : ℝ}
    (hb : l1Norm (F 0) ≤ b * l1Norm (0 : Fin n → ℝ) ^ d) : F 0 = 0 :=
  l1Norm_eq_zero_iff.mp (le_antisymm
    (by simpa [Real.zero_rpow (zero_lt_one.trans hd).ne'] using hb) (l1Norm_nonneg _))

private lemma iterate_zero_of_apply_zero {X : Type*} {F : X → X} {z : X} (hz : F z = z) :
    ∀ m : ℕ, F^[m] z = z
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply', iterate_zero_of_apply_zero hz m, hz]

private lemma rpow_pow_inv_succ {d : ℝ} (hd : 1 < d) (y : ℝ) (hy : 0 ≤ y) (m : ℕ) :
    (y ^ d) ^ (d⁻¹ ^ (m + 1)) = y ^ (d⁻¹ ^ m) := by
  have hd0 : d ≠ 0 := (zero_lt_one.trans hd).ne'
  rw [← Real.rpow_mul hy]; congr 1
  rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hd0, one_mul]

private lemma rpow_inv_succ_rpow {d : ℝ} (hd : 1 < d) (y : ℝ) (hy : 0 ≤ y) (m : ℕ) :
    (y ^ (d⁻¹ ^ (m + 1))) ^ d = y ^ (d⁻¹ ^ m) := by
  have hd0 : d ≠ 0 := (zero_lt_one.trans hd).ne'
  rw [← Real.rpow_mul hy]; congr 1
  rw [pow_succ, mul_assoc, inv_mul_cancel₀ hd0, mul_one]

private lemma rpow_pow_inv_cancel {d : ℝ} (hd : 1 < d) (y : ℝ) (hy : 0 ≤ y) (m : ℕ) :
    (y ^ (d ^ m)) ^ (d⁻¹ ^ m) = y := by
  have hd0 : d ≠ 0 := (zero_lt_one.trans hd).ne'
  rw [← Real.rpow_mul hy, ← mul_pow, mul_inv_cancel₀ hd0, one_pow, Real.rpow_one]

private lemma tendsto_rpow_inv_one {d : ℝ} (hd : 1 < d) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℕ ↦ c ^ (d⁻¹ ^ m)) atTop (𝓝 1) := by
  have hd0 : 0 ≤ d⁻¹ := inv_nonneg.mpr (zero_lt_one.trans hd).le
  have hd1 : d⁻¹ < 1 := inv_lt_one_of_one_lt₀ hd
  have h := (Real.continuousAt_const_rpow hc.ne').tendsto.comp
    (tendsto_pow_atTop_nhds_zero_of_lt_one hd0 hd1)
  simpa only [Function.comp_def, Real.rpow_zero] using h

private lemma l1Norm_iterate_pos {n : ℕ} {d : ℝ} {F : (Fin n → ℝ) → (Fin n → ℝ)} {a b : ℝ}
    (hmaps : Set.MapsTo F (nonnegOrthant n) (nonnegOrthant n)) (ha : 0 < a)
    (hbounds : ∀ x ∈ nonnegOrthant n,
      a * l1Norm x ^ d ≤ l1Norm (F x) ∧ l1Norm (F x) ≤ b * l1Norm x ^ d)
    {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) (hx0 : x ≠ 0) : ∀ m : ℕ, 0 < l1Norm (F^[m] x)
  | 0 => l1Norm_pos_of_ne_zero hx0
  | m + 1 => by
    rw [Function.iterate_succ_apply']
    exact (mul_pos ha
      (Real.rpow_pos_of_pos (l1Norm_iterate_pos hmaps ha hbounds hx hx0 m) d)).trans_le
      (hbounds (F^[m] x) (hmaps.iterate m hx)).1

private lemma pos_of_l1Norm_le_mul_rpow {n : ℕ} {d : ℝ} {F : (Fin n → ℝ) → (Fin n → ℝ)} {a b : ℝ}
    (hmaps : Set.MapsTo F (nonnegOrthant n) (nonnegOrthant n)) (ha : 0 < a)
    (hbounds : ∀ x ∈ nonnegOrthant n,
      a * l1Norm x ^ d ≤ l1Norm (F x) ∧ l1Norm (F x) ≤ b * l1Norm x ^ d)
    {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) (hx0 : x ≠ 0) : 0 < b := by
  have hFx : 0 < l1Norm (F x) := by
    simpa only [Function.iterate_one] using l1Norm_iterate_pos hmaps ha hbounds hx hx0 1
  exact (mul_pos_iff_of_pos_right (Real.rpow_pos_of_pos (l1Norm_pos_of_ne_zero hx0) d)).mp
    (hFx.trans_le (hbounds x hx).2)

private lemma log_term_bounds {n : ℕ} {d : ℝ} {F : (Fin n → ℝ) → (Fin n → ℝ)} {a b : ℝ}
    (hmaps : Set.MapsTo F (nonnegOrthant n) (nonnegOrthant n)) (ha : 0 < a)
    (hbounds : ∀ x ∈ nonnegOrthant n,
      a * l1Norm x ^ d ≤ l1Norm (F x) ∧ l1Norm (F x) ≤ b * l1Norm x ^ d)
    {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) (hx0 : x ≠ 0) (m : ℕ) :
    Real.log a ≤ Real.log (l1Norm (F^[m + 1] x)) - d * Real.log (l1Norm (F^[m] x)) ∧
      Real.log (l1Norm (F^[m + 1] x)) - d * Real.log (l1Norm (F^[m] x)) ≤ Real.log b := by
  have hm := l1Norm_iterate_pos hmaps ha hbounds hx hx0 m
  have hms := l1Norm_iterate_pos hmaps ha hbounds hx hx0 (m + 1)
  obtain ⟨hlow, hupp⟩ := hbounds (F^[m] x) (hmaps.iterate m hx)
  rw [← Function.iterate_succ_apply' F m x] at hlow hupp
  have hb := (mul_pos_iff_of_pos_right (Real.rpow_pos_of_pos hm d)).mp (hms.trans_le hupp)
  have hpow : d * Real.log (l1Norm (F^[m] x)) = Real.log (l1Norm (F^[m] x) ^ d) :=
    (Real.log_rpow hm d).symm
  have hl := Real.log_le_log (mul_pos ha (Real.rpow_pos_of_pos hm d)) hlow
  have hu := Real.log_le_log hms hupp
  rw [Real.log_mul ha.ne' (Real.rpow_pos_of_pos hm d).ne', ← hpow] at hl
  rw [Real.log_mul hb.ne' (Real.rpow_pos_of_pos hm d).ne', ← hpow] at hu
  exact ⟨by linarith, by linarith⟩

private lemma abs_log_term_le {n : ℕ} {d : ℝ} (hd : 1 < d) {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {a b : ℝ} (hmaps : Set.MapsTo F (nonnegOrthant n) (nonnegOrthant n)) (ha : 0 < a)
    (hbounds : ∀ x ∈ nonnegOrthant n,
      a * l1Norm x ^ d ≤ l1Norm (F x) ∧ l1Norm (F x) ≤ b * l1Norm x ^ d)
    {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) (hx0 : x ≠ 0) (m : ℕ) :
    ‖d⁻¹ ^ (m + 1) *
        (Real.log (l1Norm (F^[m + 1] x)) - d * Real.log (l1Norm (F^[m] x)))‖ ≤
      max |Real.log a| |Real.log b| * d⁻¹ ^ (m + 1) := by
  obtain ⟨h1, h2⟩ := log_term_bounds hmaps ha hbounds hx hx0 m
  have habs := abs_le.mpr ⟨(neg_le.mpr (le_max_of_le_left (neg_le_abs _))).trans h1,
    h2.trans (le_max_of_le_right (le_abs_self _))⟩
  have hd0 : 0 ≤ d⁻¹ := inv_nonneg.mpr (zero_lt_one.trans hd).le
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hd0 _), mul_comm]
  exact mul_le_mul_of_nonneg_right habs (pow_nonneg hd0 _)

private lemma summable_inv_succ {d : ℝ} (hd : 1 < d) : Summable (fun m : ℕ ↦ d⁻¹ ^ (m + 1)) := by
  have hd0 : 0 ≤ d⁻¹ := inv_nonneg.mpr (zero_lt_one.trans hd).le
  have hd1 : d⁻¹ < 1 := inv_lt_one_of_one_lt₀ hd
  rw [show (fun m : ℕ ↦ d⁻¹ ^ (m + 1)) = fun m : ℕ ↦ d⁻¹ * d⁻¹ ^ m by ext m; ring]
  exact (summable_geometric_of_lt_one hd0 hd1).mul_left d⁻¹

private lemma tsum_inv_succ {d : ℝ} (hd : 1 < d) :
    (∑' m : ℕ, d⁻¹ ^ (m + 1)) = (d - 1)⁻¹ := by
  have hd0 : 0 ≤ d⁻¹ := inv_nonneg.mpr (zero_lt_one.trans hd).le
  have hd1 : d⁻¹ < 1 := inv_lt_one_of_one_lt₀ hd
  have hne0 : d ≠ 0 := (zero_lt_one.trans hd).ne'
  have hne1 : d - 1 ≠ 0 := sub_ne_zero.mpr hd.ne'
  rw [show (fun m : ℕ ↦ d⁻¹ ^ (m + 1)) = fun m : ℕ ↦ d⁻¹ * d⁻¹ ^ m by ext m; ring,
    tsum_mul_left, tsum_geometric_of_lt_one hd0 hd1]
  field_simp

private lemma summable_log_term {n : ℕ} {d : ℝ} (hd : 1 < d) {F : (Fin n → ℝ) → (Fin n → ℝ)}
    {a b : ℝ} (hmaps : Set.MapsTo F (nonnegOrthant n) (nonnegOrthant n)) (ha : 0 < a)
    (hbounds : ∀ x ∈ nonnegOrthant n,
      a * l1Norm x ^ d ≤ l1Norm (F x) ∧ l1Norm (F x) ≤ b * l1Norm x ^ d)
    {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) (hx0 : x ≠ 0) :
    Summable (fun m : ℕ ↦ d⁻¹ ^ (m + 1) *
      (Real.log (l1Norm (F^[m + 1] x)) - d * Real.log (l1Norm (F^[m] x)))) :=
  Summable.of_norm_bounded ((summable_inv_succ hd).mul_left _)
    (abs_log_term_le hd hmaps ha hbounds hx hx0)

private lemma partial_sum_log_term {n : ℕ} {d : ℝ} (hd : d ≠ 0)
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    ∀ k : ℕ, Real.log (l1Norm x) +
      ∑ m ∈ Finset.range k, d⁻¹ ^ (m + 1) *
        (Real.log (l1Norm (F^[m + 1] x)) - d * Real.log (l1Norm (F^[m] x))) =
      d⁻¹ ^ k * Real.log (l1Norm (F^[k] x))
  | 0 => by simp
  | k + 1 => by
    rw [Finset.sum_range_succ, ← add_assoc, partial_sum_log_term hd F x k]
    have hmul : d⁻¹ ^ (k + 1) * d = d⁻¹ ^ k := by
      rw [pow_succ, mul_assoc, inv_mul_cancel₀ hd, mul_one]
    calc d⁻¹ ^ k * Real.log (l1Norm (F^[k] x)) + d⁻¹ ^ (k + 1) *
          (Real.log (l1Norm (F^[k + 1] x)) - d * Real.log (l1Norm (F^[k] x)))
        = d⁻¹ ^ (k + 1) * Real.log (l1Norm (F^[k + 1] x)) +
            (d⁻¹ ^ k - d⁻¹ ^ (k + 1) * d) * Real.log (l1Norm (F^[k] x)) := by ring
      _ = d⁻¹ ^ (k + 1) * Real.log (l1Norm (F^[k + 1] x)) := by
          rw [hmul, sub_self, zero_mul, add_zero]

private lemma sum_Ico_inv_succ_eq {d : ℝ} (hd : 1 < d) (m : ℕ) : ∀ k : ℕ, m ≤ k →
    ∑ j ∈ Finset.Ico m k, d⁻¹ ^ (j + 1) = (d⁻¹ ^ m - d⁻¹ ^ k) / (d - 1)
  | 0, h => by obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h; simp
  | k + 1, h => by
    have hne0 : d ≠ 0 := (zero_lt_one.trans hd).ne'
    have hne1 : d - 1 ≠ 0 := sub_ne_zero.mpr hd.ne'
    rcases eq_or_lt_of_le h with rfl | hlt
    · simp
    · rw [Finset.sum_Ico_succ_top (Nat.lt_succ_iff.mp hlt),
        sum_Ico_inv_succ_eq hd m k (Nat.lt_succ_iff.mp hlt)]
      rw [pow_succ']
      field_simp
      ring

section GaugeMainTheorems

variable {n : ℕ} {d : ℝ} {F : (Fin n → ℝ) → (Fin n → ℝ)} {a b : ℝ}
  (hd : 1 < d) (hmaps : Set.MapsTo F (nonnegOrthant n) (nonnegOrthant n)) (ha : 0 < a)
  (hbounds : ∀ x ∈ nonnegOrthant n,
    a * l1Norm x ^ d ≤ l1Norm (F x) ∧ l1Norm (F x) ≤ b * l1Norm x ^ d)

include hd hmaps ha hbounds in
/-- For every $x \in \mathbb{R}_+^n$, $\|F^m(x)\|_1^{d^{-m}} \to \Phi_{d, F}(x)$ as
$m \to \infty$. -/
theorem tendsto_l1Norm_rpow_homogGreenGauge {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) :
    Tendsto (fun m : ℕ ↦ l1Norm (F^[m] x) ^ (d⁻¹ ^ m)) atTop
      (𝓝 (homogGreenGauge d F x)) := by
  have hd0 : d ≠ 0 := (zero_lt_one.trans hd).ne'
  by_cases hx0 : x = 0
  · subst hx0
    have hF0 := apply_zero_of_l1Norm_le hd (hbounds 0 (zero_mem_nonnegOrthant n)).2
    have hseq : (fun m : ℕ ↦ l1Norm (F^[m] 0) ^ (d⁻¹ ^ m)) = fun _ ↦ 0 := by
      ext m; rw [iterate_zero_of_apply_zero hF0 m, l1Norm_zero,
        Real.zero_rpow (pow_ne_zero m (inv_ne_zero hd0))]
    rw [hseq, homogGreenGauge_zero]; exact tendsto_const_nhds
  · have htend : Tendsto (fun k : ℕ ↦ Real.exp (Real.log (l1Norm x) +
        ∑ m ∈ Finset.range k, d⁻¹ ^ (m + 1) *
          (Real.log (l1Norm (F^[m + 1] x)) - d * Real.log (l1Norm (F^[m] x))))) atTop
        (𝓝 (homogGreenGauge d F x)) := by
      rw [homogGreenGauge_of_ne_zero d F hx0]
      exact (Real.continuous_exp.tendsto _).comp
        ((summable_log_term hd hmaps ha hbounds hx hx0).hasSum.tendsto_sum_nat.const_add _)
    refine htend.congr fun k ↦ ?_
    rw [partial_sum_log_term hd0 F x k,
      Real.rpow_def_of_pos (l1Norm_iterate_pos hmaps ha hbounds hx hx0 k), mul_comm]

include hd hmaps ha hbounds in
/-- Quantitative rescaled logarithmic Cauchy tail estimate on $\mathbb{R}_+^n \setminus \{0\}$. -/
theorem dist_rescaledLog_le_of_le {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) (hx0 : x ≠ 0)
    {m k : ℕ} (hmk : m ≤ k) :
    |d⁻¹ ^ k * Real.log (l1Norm (F^[k] x)) -
        d⁻¹ ^ m * Real.log (l1Norm (F^[m] x))| ≤
      max |Real.log a| |Real.log b| / (d - 1) * d⁻¹ ^ m := by
  have hd0 : d ≠ 0 := (zero_lt_one.trans hd).ne'
  have hd_pos : 0 < d⁻¹ := inv_pos.mpr (zero_lt_one.trans hd)
  let term : ℕ → ℝ := fun j ↦ d⁻¹ ^ (j + 1) *
    (Real.log (l1Norm (F^[j + 1] x)) - d * Real.log (l1Norm (F^[j] x)))
  have hdiff : d⁻¹ ^ k * Real.log (l1Norm (F^[k] x)) -
      d⁻¹ ^ m * Real.log (l1Norm (F^[m] x)) = ∑ j ∈ Finset.Ico m k, term j := by
    rw [← partial_sum_log_term hd0 F x k, ← partial_sum_log_term hd0 F x m,
      add_sub_add_left_eq_sub, Finset.sum_Ico_eq_sub _ hmk]
  have hgeo : ∑ j ∈ Finset.Ico m k, d⁻¹ ^ (j + 1) ≤ d⁻¹ ^ m / (d - 1) := by
    rw [sum_Ico_inv_succ_eq hd m k hmk]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hd_pos.le k]) (sub_pos.mpr hd).le
  have hsum_le : ∑ j ∈ Finset.Ico m k, |term j| ≤
      ∑ j ∈ Finset.Ico m k, max |Real.log a| |Real.log b| * d⁻¹ ^ (j + 1) :=
    Finset.sum_le_sum fun j _ ↦ by
      simpa only [Real.norm_eq_abs] using abs_log_term_le hd hmaps ha hbounds hx hx0 j
  rw [hdiff]; refine (Finset.abs_sum_le_sum_abs _ _).trans (hsum_le.trans ?_)
  rw [← Finset.mul_sum]
  calc max |Real.log a| |Real.log b| * ∑ j ∈ Finset.Ico m k, d⁻¹ ^ (j + 1)
      ≤ max |Real.log a| |Real.log b| * (d⁻¹ ^ m / (d - 1)) :=
          mul_le_mul_of_nonneg_left hgeo (le_max_of_le_left (abs_nonneg _))
    _ = max |Real.log a| |Real.log b| / (d - 1) * d⁻¹ ^ m := by ring

include hd hmaps ha hbounds in
/-- Uniform convergence of $m \mapsto d^{-m} \log \|F^m(x)\|_1$ on
$\mathbb{R}_+^n \setminus \{0\}$. -/
theorem tendstoUniformlyOn_rescaledLog :
    TendstoUniformlyOn (fun m : ℕ ↦ fun x : Fin n → ℝ ↦ d⁻¹ ^ m * Real.log (l1Norm (F^[m] x)))
      (fun x : Fin n → ℝ ↦ Real.log (l1Norm x) + ∑' m : ℕ, d⁻¹ ^ (m + 1) *
        (Real.log (l1Norm (F^[m + 1] x)) - d * Real.log (l1Norm (F^[m] x))))
      atTop (nonnegOrthant n \ {0}) := by
  have hd0 : d ≠ 0 := (zero_lt_one.trans hd).ne'
  let term : ℕ → (Fin n → ℝ) → ℝ := fun m x ↦ d⁻¹ ^ (m + 1) *
    (Real.log (l1Norm (F^[m + 1] x)) - d * Real.log (l1Norm (F^[m] x)))
  have hunif : TendstoUniformlyOn (fun N : ℕ ↦ fun x : Fin n → ℝ ↦ ∑ m ∈ Finset.range N, term m x)
      (fun x ↦ ∑' m, term m x) atTop (nonnegOrthant n \ {0}) :=
    tendstoUniformlyOn_tsum_nat_eventually
      ((summable_inv_succ hd).mul_left (max |Real.log a| |Real.log b|))
      (Eventually.of_forall fun m x hx ↦ abs_log_term_le hd hmaps ha hbounds hx.1 hx.2 m)
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε; filter_upwards [hunif ε hε] with N hN x hx
  rw [← partial_sum_log_term hd0 F x N]
  simpa only [dist_eq_norm, add_sub_add_left_eq_sub] using hN x hx

include hd hmaps ha hbounds in
/-- Two-sided linear $\ell^1$ bounds
$a^{(d - 1)^{-1}} \|x\|_1 \le \Phi_{d, F}(x) \le b^{(d - 1)^{-1}} \|x\|_1$ on $\mathbb{R}_+^n$.
-/
theorem homogGreenGauge_bounds {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) :
    a ^ (d - 1)⁻¹ * l1Norm x ≤ homogGreenGauge d F x ∧
      homogGreenGauge d F x ≤ b ^ (d - 1)⁻¹ * l1Norm x := by
  by_cases hx0 : x = 0
  · simp [hx0]
  · have hsum := summable_log_term hd hmaps ha hbounds hx hx0
    have hd_nn : 0 ≤ d⁻¹ := inv_nonneg.mpr (zero_lt_one.trans hd).le
    have hlow : (d - 1)⁻¹ * Real.log a ≤ ∑' m : ℕ, d⁻¹ ^ (m + 1) *
        (Real.log (l1Norm (F^[m + 1] x)) - d * Real.log (l1Norm (F^[m] x))) := by
      simpa only [tsum_mul_right, tsum_inv_succ hd] using
        ((summable_inv_succ hd).mul_right (Real.log a)).tsum_le_tsum
          (fun m ↦ mul_le_mul_of_nonneg_left
            (log_term_bounds hmaps ha hbounds hx hx0 m).1 (pow_nonneg hd_nn _)) hsum
    have hupp : ∑' m : ℕ, d⁻¹ ^ (m + 1) *
        (Real.log (l1Norm (F^[m + 1] x)) - d * Real.log (l1Norm (F^[m] x))) ≤
        (d - 1)⁻¹ * Real.log b := by
      simpa only [tsum_mul_right, tsum_inv_succ hd] using hsum.tsum_le_tsum
        (fun m ↦ mul_le_mul_of_nonneg_left
          (log_term_bounds hmaps ha hbounds hx hx0 m).2 (pow_nonneg hd_nn _))
        ((summable_inv_succ hd).mul_right (Real.log b))
    have hx_pos := l1Norm_pos_of_ne_zero hx0
    have hb_pos := pos_of_l1Norm_le_mul_rpow hmaps ha hbounds hx hx0
    have ha_pow : 0 < a ^ (d - 1)⁻¹ := Real.rpow_pos_of_pos ha _
    have hb_pow : 0 < b ^ (d - 1)⁻¹ := Real.rpow_pos_of_pos hb_pos _
    rw [homogGreenGauge_of_ne_zero d F hx0]
    refine ⟨?_, ?_⟩
    · rw [← Real.exp_log (mul_pos ha_pow hx_pos), Real.log_mul ha_pow.ne' hx_pos.ne',
        Real.log_rpow ha _, add_comm ((d - 1)⁻¹ * Real.log a)]
      exact Real.exp_le_exp.mpr (add_le_add (le_refl (Real.log (l1Norm x))) hlow)
    · rw [← Real.exp_log (mul_pos hb_pow hx_pos), Real.log_mul hb_pow.ne' hx_pos.ne',
        Real.log_rpow hb_pos _, add_comm ((d - 1)⁻¹ * Real.log b)]
      exact Real.exp_le_exp.mpr (add_le_add (le_refl (Real.log (l1Norm x))) hupp)

include hd hmaps ha hbounds in
/-- Strict positivity of `homogGreenGauge` at every nonzero vector $x \in \mathbb{R}_+^n$ under the
non-degeneracy / two-sided degree-$d$ $\ell^1$ bounds. -/
theorem homogGreenGauge_pos {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) (hx0 : x ≠ 0) :
    0 < homogGreenGauge d F x :=
  (mul_pos (Real.rpow_pos_of_pos ha _) (l1Norm_pos_of_ne_zero hx0)).trans_le
    (homogGreenGauge_bounds hd hmaps ha hbounds hx).1

include hd hmaps ha hbounds in
/-- Continuity of the Green's gauge $\Phi_{d, F}$ on all of $\mathbb{R}_+^n$. -/
theorem continuousOn_homogGreenGauge (hcont : ContinuousOn F (nonnegOrthant n)) :
    ContinuousOn (homogGreenGauge d F) (nonnegOrthant n) := by
  have hcont_iter (m : ℕ) : ContinuousOn (fun x ↦ F^[m] x) (nonnegOrthant n) := by
    induction m with
    | zero => exact continuousOn_id
    | succ m ih =>
      simpa only [Function.comp_def, ← Function.iterate_succ_apply'] using
        hcont.comp ih fun x hx ↦ hmaps.iterate m hx
  let s : Set (Fin n → ℝ) := nonnegOrthant n \ {0}
  have hcont_tsum : ContinuousOn (fun x ↦ ∑' m : ℕ, d⁻¹ ^ (m + 1) *
      (Real.log (l1Norm (F^[m + 1] x)) - d * Real.log (l1Norm (F^[m] x)))) s := by
    refine continuousOn_tsum (u := fun m : ℕ ↦ max |Real.log a| |Real.log b| * d⁻¹ ^ (m + 1))
      (fun m ↦ ?_) ((summable_inv_succ hd).mul_left _)
      (fun m x hx ↦ abs_log_term_le hd hmaps ha hbounds hx.1 hx.2 m)
    exact continuousOn_const.mul
      (((continuous_l1Norm.comp_continuousOn ((hcont_iter (m + 1)).mono Set.sdiff_subset)).log
          fun x hx ↦ (l1Norm_iterate_pos hmaps ha hbounds hx.1 hx.2 (m + 1)).ne').sub
        (continuousOn_const.mul
          ((continuous_l1Norm.comp_continuousOn ((hcont_iter m).mono Set.sdiff_subset)).log
            fun x hx ↦ (l1Norm_iterate_pos hmaps ha hbounds hx.1 hx.2 m).ne')))
  have hcont_s : ContinuousOn (homogGreenGauge d F) s :=
    (Real.continuous_exp.comp_continuousOn
      (((continuous_l1Norm.continuousOn.mono Set.sdiff_subset).log
        fun x hx ↦ (l1Norm_pos_of_ne_zero hx.2).ne').add hcont_tsum)).congr
      fun x hx ↦ homogGreenGauge_of_ne_zero d F hx.2
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0; rw [ContinuousWithinAt, homogGreenGauge_zero]
    have hb : Tendsto (fun y : Fin n → ℝ ↦ b ^ (d - 1)⁻¹ * l1Norm y)
        (𝓝[nonnegOrthant n] 0) (𝓝 0) := by
      have hcb : Continuous (fun y : Fin n → ℝ ↦ b ^ (d - 1)⁻¹ * l1Norm y) :=
        continuous_const.mul continuous_l1Norm
      simpa only [l1Norm_zero, mul_zero] using (hcb.tendsto 0).mono_left nhdsWithin_le_nhds
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb
      (eventually_nhdsWithin_of_forall fun y _ ↦ homogGreenGauge_nonneg d F y)
      (eventually_nhdsWithin_of_forall fun y hy ↦ (homogGreenGauge_bounds hd hmaps ha hbounds hy).2)
  · exact (hcont_s x ⟨hx, hx0⟩).mono_of_mem_nhdsWithin <| mem_nhdsWithin.mpr
      ⟨({0} : Set (Fin n → ℝ))ᶜ, isClosed_singleton.isOpen_compl, hx0, fun _ hy ↦ ⟨hy.2, hy.1⟩⟩

include hd hmaps ha hbounds in
/-- Degree-$1$ positive homogeneity of the Green's gauge: $\Phi_{d, F}(t x) = t \, \Phi_{d, F}(x)$.
-/
theorem homogGreenGauge_smul (hhom : IsPosHomogeneousOn d (nonnegOrthant n) F)
    {t : ℝ} (ht : 0 ≤ t) {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) :
    homogGreenGauge d F (t • x) = t * homogGreenGauge d F x := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · have hiter : ∀ m : ℕ, F^[m] (t • x) = (t ^ (d ^ m)) • F^[m] x := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih,
          hhom (Real.rpow_pos_of_pos ht_pos _) (hmaps.iterate m hx),
          Function.iterate_succ_apply', ← Real.rpow_mul ht_pos.le, ← pow_succ]
    have hlim_tx :=
      tendsto_l1Norm_rpow_homogGreenGauge hd hmaps ha hbounds (smul_mem_nonnegOrthant ht hx)
    have hlim_x := (tendsto_l1Norm_rpow_homogGreenGauge hd hmaps ha hbounds hx).const_mul t
    have heq : (fun m : ℕ ↦ l1Norm (F^[m] (t • x)) ^ (d⁻¹ ^ m)) =
        fun m : ℕ ↦ t * l1Norm (F^[m] x) ^ (d⁻¹ ^ m) := by
      ext m; rw [hiter m, l1Norm_smul, abs_of_pos (Real.rpow_pos_of_pos ht_pos _),
        Real.mul_rpow (Real.rpow_nonneg ht _) (l1Norm_nonneg _), rpow_pow_inv_cancel hd t ht m]
    rw [heq] at hlim_tx; exact tendsto_nhds_unique hlim_tx hlim_x

include hd hmaps ha hbounds in
/-- Functional equation $\Phi_{d, F}(F(x)) = \Phi_{d, F}(x)^d$ on $\mathbb{R}_+^n$. -/
theorem homogGreenGauge_apply {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) :
    homogGreenGauge d F (F x) = homogGreenGauge d F x ^ d := by
  have hlim1 := tendsto_l1Norm_rpow_homogGreenGauge hd hmaps ha hbounds (hmaps hx)
  have hlim2 : Tendsto (fun m : ℕ ↦ (l1Norm (F^[m + 1] x) ^ (d⁻¹ ^ (m + 1))) ^ d) atTop
      (𝓝 (homogGreenGauge d F x ^ d)) :=
    ((Real.continuous_rpow_const (zero_lt_one.trans hd).le).tendsto _).comp
      ((tendsto_l1Norm_rpow_homogGreenGauge hd hmaps ha hbounds hx).comp (tendsto_add_atTop_nat 1))
  have heq : (fun m : ℕ ↦ l1Norm (F^[m] (F x)) ^ (d⁻¹ ^ m)) =
      fun m : ℕ ↦ (l1Norm (F^[m + 1] x) ^ (d⁻¹ ^ (m + 1))) ^ d := by
    ext m; rw [← Function.iterate_succ_apply F m x]
    exact (rpow_inv_succ_rpow hd (l1Norm (F^[m + 1] x)) (l1Norm_nonneg _) m).symm
  rw [heq] at hlim1; exact tendsto_nhds_unique hlim1 hlim2

include hd hmaps ha hbounds in
/-- Iterate functional equation $\Phi_{d, F}(F^k(x)) = \Phi_{d, F}(x)^{d^k}$ on $\mathbb{R}_+^n$.
-/
theorem homogGreenGauge_iterate {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) :
    ∀ k : ℕ, homogGreenGauge d F (F^[k] x) = homogGreenGauge d F x ^ (d ^ k)
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply',
      homogGreenGauge_apply hd hmaps ha hbounds (hmaps.iterate k hx),
      homogGreenGauge_iterate hx k, ← Real.rpow_mul (homogGreenGauge_nonneg d F x), ← pow_succ]

private lemma l1Norm_iterate_sandwich {n : ℕ} {d : ℝ} {F : (Fin n → ℝ) → (Fin n → ℝ)} {a b : ℝ}
    (hd : 1 < d) (hmaps : Set.MapsTo F (nonnegOrthant n) (nonnegOrthant n)) (ha : 0 < a)
    (hbounds : ∀ x ∈ nonnegOrthant n,
      a * l1Norm x ^ d ≤ l1Norm (F x) ∧ l1Norm (F x) ≤ b * l1Norm x ^ d)
    {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) (m : ℕ) :
    a ^ (d - 1)⁻¹ * l1Norm (F^[m] x) ≤ homogGreenGauge d F x ^ (d ^ m) ∧
      homogGreenGauge d F x ^ (d ^ m) ≤ b ^ (d - 1)⁻¹ * l1Norm (F^[m] x) := by
  rw [← homogGreenGauge_iterate hd hmaps ha hbounds hx m]
  exact homogGreenGauge_bounds hd hmaps ha hbounds (hmaps.iterate m hx)

include hd hmaps ha hbounds in
/-- Forward-orbit attraction to $0$ is characterized by $\Phi_{d, F}(x) < 1$. -/
theorem tendsto_zero_iff_homogGreenGauge_lt_one {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) :
    Tendsto (fun m : ℕ ↦ F^[m] x) atTop (𝓝 0) ↔ homogGreenGauge d F x < 1 := by
  have hnonneg := homogGreenGauge_nonneg d F x
  have ha_pow : 0 < a ^ (d - 1)⁻¹ := Real.rpow_pos_of_pos ha _
  constructor
  · intro hlim
    have hnorm : Tendsto (fun m : ℕ ↦ b ^ (d - 1)⁻¹ * l1Norm (F^[m] x)) atTop (𝓝 0) := by
      have hcb : Continuous (fun y : Fin n → ℝ ↦ b ^ (d - 1)⁻¹ * l1Norm y) :=
        continuous_const.mul continuous_l1Norm
      simpa only [Function.comp_def, l1Norm_zero, mul_zero] using (hcb.tendsto 0).comp hlim
    have hpow := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm
      (Eventually.of_forall fun m ↦ Real.rpow_nonneg hnonneg _)
      (Eventually.of_forall fun m ↦ (l1Norm_iterate_sandwich hd hmaps ha hbounds hx m).2)
    by_contra hge
    exact absurd (le_of_tendsto_of_tendsto' tendsto_const_nhds hpow
      fun m ↦ Real.one_le_rpow (not_lt.mp hge) (pow_nonneg (zero_lt_one.trans hd).le m))
      (by norm_num)
  · intro hlt
    have hpow : Tendsto (fun m : ℕ ↦ homogGreenGauge d F x ^ (d ^ m)) atTop (𝓝 0) :=
      (tendsto_rpow_atTop_of_base_lt_one (homogGreenGauge d F x) (by linarith) hlt).comp
        (tendsto_pow_atTop_atTop_of_one_lt hd)
    have hdiv : Tendsto (fun m : ℕ ↦ homogGreenGauge d F x ^ (d ^ m) / a ^ (d - 1)⁻¹) atTop
        (𝓝 0) := by
      simpa only [zero_div] using hpow.div_const _
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
        (Eventually.of_forall fun m ↦ norm_nonneg _) (Eventually.of_forall fun m ↦
          (norm_le_l1Norm _).trans
            ((le_div_iff₀' ha_pow).mpr (l1Norm_iterate_sandwich hd hmaps ha hbounds hx m).1)))

include hd hmaps ha hbounds in
/-- Norm escape to $\infty$ along the forward orbit is characterized by $1 < \Phi_{d, F}(x)$. -/
theorem tendsto_norm_atTop_iff_one_lt_homogGreenGauge {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) :
    Tendsto (fun m : ℕ ↦ ‖F^[m] x‖) atTop atTop ↔ 1 < homogGreenGauge d F x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have h0 : (fun m : ℕ ↦ ‖F^[m] x‖) = fun _ ↦ 0 := by
      ext m; exact norm_eq_zero.mpr (Subsingleton.elim _ _)
    rw [h0, Subsingleton.elim x 0, homogGreenGauge_zero]
    exact ⟨fun h ↦ absurd h (not_tendsto_atTop_of_tendsto_nhds tendsto_const_nhds),
      fun h ↦ absurd h (by norm_num)⟩
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hnonneg := homogGreenGauge_nonneg d F x
  have ha_pow : 0 < a ^ (d - 1)⁻¹ := Real.rpow_pos_of_pos ha _
  constructor
  · intro hlim
    have hpow := tendsto_atTop_mono (fun m ↦ (l1Norm_iterate_sandwich hd hmaps ha hbounds hx m).1)
      ((tendsto_atTop_mono (fun m ↦ norm_le_l1Norm (F^[m] x)) hlim).const_mul_atTop ha_pow)
    by_contra hle; obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hpow 2
    linarith [hN N le_rfl,
      Real.rpow_le_one hnonneg (not_lt.mp hle) (pow_nonneg (zero_lt_one.trans hd).le N)]
  · intro hgt
    have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, homogGreenGauge_zero] at hgt; norm_num at hgt
    have hb := pos_of_l1Norm_le_mul_rpow hmaps ha hbounds hx hx0
    have hb_pow : 0 < b ^ (d - 1)⁻¹ := Real.rpow_pos_of_pos hb _
    have hpow := (tendsto_rpow_atTop_of_base_gt_one (homogGreenGauge d F x) hgt).comp
      (tendsto_pow_atTop_atTop_of_one_lt hd)
    have hl1 := tendsto_atTop_mono (fun m ↦ (div_le_iff₀' hb_pow).mpr
      (l1Norm_iterate_sandwich hd hmaps ha hbounds hx m).2) (hpow.atTop_div_const hb_pow)
    exact tendsto_atTop_mono (fun m ↦ (div_le_iff₀' hnr).mpr (l1Norm_le_mul_norm _))
      (hl1.atTop_div_const hnr)

include hd hmaps ha hbounds in
/-- Compactness of $\Sigma_1 = \{x \in \mathbb{R}_+^n \mid \Phi_{d, F}(x) = 1\}$. -/
theorem isCompact_homogGreenGauge_eq_one (hcont : ContinuousOn F (nonnegOrthant n)) :
    IsCompact {x ∈ nonnegOrthant n | homogGreenGauge d F x = 1} := by
  have ha_pow : 0 < a ^ (d - 1)⁻¹ := Real.rpow_pos_of_pos ha _
  have hclosed :=
    (continuousOn_homogGreenGauge hd hmaps ha hbounds hcont).preimage_isClosed_of_isClosed
      (isClosed_nonnegOrthant n) (isClosed_singleton (x := (1 : ℝ)))
  have hsub : {x ∈ nonnegOrthant n | homogGreenGauge d F x = 1} ⊆
      Metric.closedBall 0 (1 / a ^ (d - 1)⁻¹) :=
    fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hlow := (homogGreenGauge_bounds hd hmaps ha hbounds hx.1).1
      rw [hx.2] at hlow; exact (norm_le_l1Norm x).trans ((le_div_iff₀' ha_pow).mpr hlow)
  exact (isCompact_closedBall (0 : Fin n → ℝ) (1 / a ^ (d - 1)⁻¹)).of_isClosed_subset hclosed hsub

include hd hmaps ha hbounds in
/-- Forward invariance of $\Sigma_1 = \{x \in \mathbb{R}_+^n \mid \Phi_{d, F}(x) = 1\}$. -/
theorem mapsTo_homogGreenGauge_eq_one :
    Set.MapsTo F {x ∈ nonnegOrthant n | homogGreenGauge d F x = 1}
      {x ∈ nonnegOrthant n | homogGreenGauge d F x = 1} := fun x hx ↦
  ⟨hmaps hx.1, by rw [homogGreenGauge_apply hd hmaps ha hbounds hx.1, hx.2, Real.one_rpow]⟩

include hd hmaps ha hbounds in
/-- Non-convergent, non-escaping orbits on $\mathbb{R}_+^n$ coincide with $\{\Phi_{d, F} = 1\}$. -/
theorem homogGreenGauge_eq_one_iff_not_tendsto {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) :
    homogGreenGauge d F x = 1 ↔
      ¬ Tendsto (fun m : ℕ ↦ F^[m] x) atTop (𝓝 0) ∧
        ¬ Tendsto (fun m : ℕ ↦ ‖F^[m] x‖) atTop atTop := by
  rw [tendsto_zero_iff_homogGreenGauge_lt_one hd hmaps ha hbounds hx,
    tendsto_norm_atTop_iff_one_lt_homogGreenGauge hd hmaps ha hbounds hx]
  exact ⟨fun h ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ le_antisymm (not_lt.mp h2) (not_lt.mp h1)⟩

include hd hmaps ha hbounds in
/-- Complete invariance on $\mathbb{R}_+^n$: $\Phi_{d, F}(F(x)) = 1 \iff \Phi_{d, F}(x) = 1$. -/
theorem homogGreenGauge_apply_eq_one_iff {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) :
    homogGreenGauge d F (F x) = 1 ↔ homogGreenGauge d F x = 1 := by
  rw [homogGreenGauge_apply hd hmaps ha hbounds hx]
  have hnonneg := homogGreenGauge_nonneg d F x
  have hd0 : d ≠ 0 := (zero_lt_one.trans hd).ne'
  refine ⟨fun hrpow ↦ ?_, fun h1 ↦ by rw [h1, Real.one_rpow]⟩
  rcases lt_trichotomy (homogGreenGauge d F x) 1 with hlt | heq | hgt
  · exfalso
    rcases eq_or_lt_of_le hnonneg with h0 | hpos
    · rw [← h0, Real.zero_rpow hd0] at hrpow; norm_num at hrpow
    · have hlt1 : homogGreenGauge d F x ^ d < 1 := Real.rpow_lt_one hnonneg hlt (by linarith)
      linarith
  · exact heq
  · exfalso
    have hgt1 : 1 < homogGreenGauge d F x ^ d := Real.one_lt_rpow hgt (by linarith)
    linarith

include hd hmaps ha hbounds in
/-- Along any orbit in $\Sigma_1$, $1 / b^{(d-1)^{-1}} \le \|F^m(x)\|_1 \le 1 / a^{(d-1)^{-1}}$
for all $m \in \mathbb{N}$. -/
theorem l1Norm_iterate_bounds_of_homogGreenGauge_eq_one {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n)
    (h1 : homogGreenGauge d F x = 1) (m : ℕ) :
    1 / b ^ (d - 1)⁻¹ ≤ l1Norm (F^[m] x) ∧ l1Norm (F^[m] x) ≤ 1 / a ^ (d - 1)⁻¹ := by
  have hsand := l1Norm_iterate_sandwich hd hmaps ha hbounds hx m
  rw [h1, Real.one_rpow] at hsand
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at h1
  have ha_pow : 0 < a ^ (d - 1)⁻¹ := Real.rpow_pos_of_pos ha _
  have hb_pow : 0 < b ^ (d - 1)⁻¹ :=
    Real.rpow_pos_of_pos (pos_of_l1Norm_le_mul_rpow hmaps ha hbounds hx hx0) _
  exact ⟨(div_le_iff₀' hb_pow).mpr hsand.2, (le_div_iff₀' ha_pow).mpr hsand.1⟩

include hd hmaps ha hbounds in
/-- Every nonzero periodic (in particular, fixed) point in $\mathbb{R}_+^n$ has
$\Phi_{d, F}(x) = 1$. -/
theorem homogGreenGauge_eq_one_of_isPeriodicPt {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n)
    (hx0 : x ≠ 0) {k : ℕ} (hk : 0 < k) (hper : Function.IsPeriodicPt F k x) :
    homogGreenGauge d F x = 1 := by
  have hpow : homogGreenGauge d F x ^ (d ^ k) = homogGreenGauge d F x := by
    rw [← homogGreenGauge_iterate hd hmaps ha hbounds hx k, hper.eq]
  have hpos := homogGreenGauge_pos hd hmaps ha hbounds hx hx0
  have hdk : 1 < d ^ k := one_lt_pow₀ hd hk.ne'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt2 := Real.rpow_lt_rpow_of_exponent_gt hpos hlt hdk
    rw [Real.rpow_one] at hlt2; linarith
  · have hgt2 := Real.rpow_lt_rpow_of_exponent_lt hgt hdk
    rw [Real.rpow_one] at hgt2; linarith

include hd hmaps ha hbounds in
/-- Unique ray intersection: for $x \in \mathbb{R}_+^n \setminus \{0\}$ and $t > 0$,
$\Phi_{d, F}(t x) = 1 \iff t = \Phi_{d, F}(x)^{-1}$. -/
theorem homogGreenGauge_smul_eq_one_iff (hhom : IsPosHomogeneousOn d (nonnegOrthant n) F)
    {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) (hx0 : x ≠ 0) {t : ℝ} (ht : 0 < t) :
    homogGreenGauge d F (t • x) = 1 ↔ t = (homogGreenGauge d F x)⁻¹ := by
  rw [homogGreenGauge_smul hd hmaps ha hbounds hhom ht.le hx]
  exact ⟨fun h ↦ eq_inv_of_mul_eq_one_left h,
    fun h ↦ by rw [h, inv_mul_cancel₀ (homogGreenGauge_pos hd hmaps ha hbounds hx hx0).ne']⟩

include hd hmaps ha hbounds in
/-- Monotonicity of the lower approximating envelope
$m \mapsto (a^{(d-1)^{-1}} \|F^m(x)\|_1)^{d^{-m}}$. -/
theorem envelope_lower_mono {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) :
    Monotone (fun m : ℕ ↦ (a ^ (d - 1)⁻¹ * l1Norm (F^[m] x)) ^ (d⁻¹ ^ m)) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  have hlow := (hbounds (F^[m] x) (hmaps.iterate m hx)).1
  rw [← Function.iterate_succ_apply' F m x] at hlow
  have ha_pow_nn : 0 ≤ a ^ (d - 1)⁻¹ := (Real.rpow_pos_of_pos ha _).le
  have h1d : (d - 1)⁻¹ * d = (d - 1)⁻¹ + 1 := by
    have hne : d - 1 ≠ 0 := sub_ne_zero.mpr hd.ne'
    field_simp; ring
  have hpow_id : (a ^ (d - 1)⁻¹) ^ d = a ^ (d - 1)⁻¹ * a := by
    rw [← Real.rpow_mul ha.le, h1d, Real.rpow_add ha, Real.rpow_one]
  have hle_d : (a ^ (d - 1)⁻¹ * l1Norm (F^[m] x)) ^ d ≤ a ^ (d - 1)⁻¹ * l1Norm (F^[m + 1] x) := by
    rw [Real.mul_rpow ha_pow_nn (l1Norm_nonneg _), hpow_id, mul_assoc]
    exact mul_le_mul_of_nonneg_left hlow ha_pow_nn
  have hr := Real.rpow_le_rpow
    (Real.rpow_nonneg (mul_nonneg ha_pow_nn (l1Norm_nonneg _)) d) hle_d
    (pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans hd).le) (m + 1))
  rwa [rpow_pow_inv_succ hd (a ^ (d - 1)⁻¹ * l1Norm (F^[m] x))
    (mul_nonneg ha_pow_nn (l1Norm_nonneg _)) m] at hr

include hd hmaps ha hbounds in
/-- Antitonicity of the upper approximating envelope
$m \mapsto (b^{(d-1)^{-1}} \|F^m(x)\|_1)^{d^{-m}}$. -/
theorem envelope_upper_antitone {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) :
    Antitone (fun m : ℕ ↦ (b ^ (d - 1)⁻¹ * l1Norm (F^[m] x)) ^ (d⁻¹ ^ m)) := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  have hd0 : d ≠ 0 := (zero_lt_one.trans hd).ne'
  by_cases hx0 : x = 0
  · subst hx0; have hF0 := apply_zero_of_l1Norm_le hd (hbounds 0 (zero_mem_nonnegOrthant n)).2
    simp [iterate_zero_of_apply_zero hF0, Real.zero_rpow (inv_ne_zero (pow_ne_zero _ hd0))]
  · have hb_pos := pos_of_l1Norm_le_mul_rpow hmaps ha hbounds hx hx0
    have hb_pow_nn : 0 ≤ b ^ (d - 1)⁻¹ := (Real.rpow_pos_of_pos hb_pos _).le
    have hupp := (hbounds (F^[m] x) (hmaps.iterate m hx)).2
    rw [← Function.iterate_succ_apply' F m x] at hupp
    have h1d : (d - 1)⁻¹ * d = (d - 1)⁻¹ + 1 := by
      have hne : d - 1 ≠ 0 := sub_ne_zero.mpr hd.ne'
      field_simp; ring
    have hpow_id : (b ^ (d - 1)⁻¹) ^ d = b ^ (d - 1)⁻¹ * b := by
      rw [← Real.rpow_mul hb_pos.le, h1d, Real.rpow_add hb_pos, Real.rpow_one]
    have hle_d : b ^ (d - 1)⁻¹ * l1Norm (F^[m + 1] x) ≤ (b ^ (d - 1)⁻¹ * l1Norm (F^[m] x)) ^ d := by
      rw [Real.mul_rpow hb_pow_nn (l1Norm_nonneg _), hpow_id, mul_assoc]
      exact mul_le_mul_of_nonneg_left hupp hb_pow_nn
    have hr := Real.rpow_le_rpow (mul_nonneg hb_pow_nn (l1Norm_nonneg _)) hle_d
      (pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans hd).le) (m + 1))
    rwa [rpow_pow_inv_succ hd (b ^ (d - 1)⁻¹ * l1Norm (F^[m] x))
      (mul_nonneg hb_pow_nn (l1Norm_nonneg _)) m] at hr

include hd hmaps ha hbounds in
/-- Two-sided envelope sandwich around $\Phi_{d, F}(x)$ for every $m \in \mathbb{N}$. -/
theorem envelope_sandwich {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) (m : ℕ) :
    a ^ (d - 1)⁻¹ * l1Norm x ≤ (a ^ (d - 1)⁻¹ * l1Norm (F^[m] x)) ^ (d⁻¹ ^ m) ∧
      (a ^ (d - 1)⁻¹ * l1Norm (F^[m] x)) ^ (d⁻¹ ^ m) ≤ homogGreenGauge d F x ∧
      homogGreenGauge d F x ≤ (b ^ (d - 1)⁻¹ * l1Norm (F^[m] x)) ^ (d⁻¹ ^ m) ∧
      (b ^ (d - 1)⁻¹ * l1Norm (F^[m] x)) ^ (d⁻¹ ^ m) ≤ b ^ (d - 1)⁻¹ * l1Norm x := by
  have hd0 : d ≠ 0 := (zero_lt_one.trans hd).ne'
  have ha_pow : 0 < a ^ (d - 1)⁻¹ := Real.rpow_pos_of_pos ha _
  have hlow_lim : Tendsto (fun k : ℕ ↦ (a ^ (d - 1)⁻¹ * l1Norm (F^[k] x)) ^ (d⁻¹ ^ k)) atTop
      (𝓝 (homogGreenGauge d F x)) := by
    have hm := (tendsto_rpow_inv_one hd ha_pow).mul
      (tendsto_l1Norm_rpow_homogGreenGauge hd hmaps ha hbounds hx)
    rw [one_mul] at hm; exact hm.congr fun k ↦ (Real.mul_rpow ha_pow.le (l1Norm_nonneg _)).symm
  have hupp_g : homogGreenGauge d F x ≤ (b ^ (d - 1)⁻¹ * l1Norm (F^[m] x)) ^ (d⁻¹ ^ m) := by
    by_cases hx0 : x = 0
    · subst hx0; have hF0 := apply_zero_of_l1Norm_le hd (hbounds 0 (zero_mem_nonnegOrthant n)).2
      simp [iterate_zero_of_apply_zero hF0, Real.zero_rpow (inv_ne_zero (pow_ne_zero _ hd0))]
    · have hb_pos := pos_of_l1Norm_le_mul_rpow hmaps ha hbounds hx hx0
      have hb_pow : 0 < b ^ (d - 1)⁻¹ := Real.rpow_pos_of_pos hb_pos _
      have hupp_lim : Tendsto (fun k : ℕ ↦ (b ^ (d - 1)⁻¹ * l1Norm (F^[k] x)) ^ (d⁻¹ ^ k)) atTop
          (𝓝 (homogGreenGauge d F x)) := by
        have hm := (tendsto_rpow_inv_one hd hb_pow).mul
          (tendsto_l1Norm_rpow_homogGreenGauge hd hmaps ha hbounds hx)
        rw [one_mul] at hm
        exact hm.congr fun k ↦ (Real.mul_rpow hb_pow.le (l1Norm_nonneg _)).symm
      exact (envelope_upper_antitone hd hmaps ha hbounds hx).le_of_tendsto hupp_lim m
  exact ⟨by simpa using envelope_lower_mono hd hmaps ha hbounds hx (Nat.zero_le m),
    (envelope_lower_mono hd hmaps ha hbounds hx).ge_of_tendsto hlow_lim m, hupp_g,
    by simpa using envelope_upper_antitone hd hmaps ha hbounds hx (Nat.zero_le m)⟩

include hd hmaps ha hbounds in
/-- Coordinatewise monotonicity of $\Phi_{d, F}$ when $F$ is coordinatewise monotone on
$\mathbb{R}_+^n$. -/
theorem homogGreenGauge_mono_of_monoOn (hmono : MonotoneOn F (nonnegOrthant n))
    {x y : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) (hy : y ∈ nonnegOrthant n) (hxy : x ≤ y) :
    homogGreenGauge d F x ≤ homogGreenGauge d F y := by
  have hiter : ∀ m : ℕ, F^[m] x ≤ F^[m] y := fun m ↦ by
    induction m with
    | zero => exact hxy
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hmono (hmaps.iterate m hx) (hmaps.iterate m hy) ih
  refine le_of_tendsto_of_tendsto
    (tendsto_l1Norm_rpow_homogGreenGauge hd hmaps ha hbounds hx)
    (tendsto_l1Norm_rpow_homogGreenGauge hd hmaps ha hbounds hy)
    (Eventually.of_forall fun m ↦ ?_)
  exact Real.rpow_le_rpow (l1Norm_nonneg _)
    (l1Norm_mono_of_nonneg (hmaps.iterate m hx) (hiter m))
    (pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans hd).le) _)

include hd hmaps ha hbounds in
/-- Strict coordinatewise monotonicity of $\Phi_{d, F}$ ($n \ge 1$): if $x_i < y_i$ for all $i$,
then $\Phi_{d, F}(x) < \Phi_{d, F}(y)$. -/
theorem homogGreenGauge_lt_of_lt_of_monoOn (hn : 1 ≤ n)
    (hhom : IsPosHomogeneousOn d (nonnegOrthant n) F) (hmono : MonotoneOn F (nonnegOrthant n))
    {x y : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) (hy : y ∈ nonnegOrthant n)
    (hxy : ∀ i, x i < y i) : homogGreenGauge d F x < homogGreenGauge d F y := by
  by_cases hx0 : x = 0
  · subst hx0; have hy0 : y ≠ 0 := fun h0 ↦ by have h := hxy ⟨0, hn⟩; simp [h0] at h
    rw [homogGreenGauge_zero]; exact homogGreenGauge_pos hd hmaps ha hbounds hy hy0
  · let S : Finset (Fin n) := Finset.univ.filter fun i ↦ 0 < x i
    have hS_ne : S.Nonempty := by
      by_contra hS_empty; rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
      refine hx0 (funext fun i ↦ ?_)
      have hnot : i ∉ S := by simp [hS_empty]
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm hnot (hx i)
    let t : ℝ := S.inf' hS_ne fun i ↦ y i / x i
    have ht_gt : 1 < t := (Finset.lt_inf'_iff _).mpr fun i hi ↦
      (one_lt_div (Finset.mem_filter.mp hi).2).mpr (hxy i)
    have ht_le : t • x ≤ y := fun i ↦ by
      by_cases hi : i ∈ S
      · simpa only [Pi.smul_apply, smul_eq_mul] using
          (le_div_iff₀ (Finset.mem_filter.mp hi).2).mp (Finset.inf'_le (fun j ↦ y j / x j) hi)
      · have hxi0 : x i = 0 := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
          exact le_antisymm hi (hx i)
        simpa [hxi0] using hy i
    have hle := homogGreenGauge_mono_of_monoOn hd hmaps ha hbounds hmono
      (smul_mem_nonnegOrthant (zero_le_one.trans ht_gt.le) hx) hy ht_le
    rw [homogGreenGauge_smul hd hmaps ha hbounds hhom (zero_le_one.trans ht_gt.le) hx] at hle
    exact ((lt_mul_iff_one_lt_left (homogGreenGauge_pos hd hmaps ha hbounds hx hx0)).mpr
      ht_gt).trans_le hle

include hd hmaps ha hbounds in
/-- Sub-solution bound: $F(x) \le c x \implies \Phi_{d, F}(x) \le c^{(d - 1)^{-1}}$ for
$x \in \mathbb{R}_+^n \setminus \{0\}$. -/
theorem homogGreenGauge_le_of_apply_le_smul
    (hhom : IsPosHomogeneousOn d (nonnegOrthant n) F) (hmono : MonotoneOn F (nonnegOrthant n))
    {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) (hx0 : x ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (hsub : F x ≤ c • x) : homogGreenGauge d F x ≤ c ^ (d - 1)⁻¹ := by
  have hle := homogGreenGauge_mono_of_monoOn hd hmaps ha hbounds hmono (hmaps hx)
    (smul_mem_nonnegOrthant hc hx) hsub
  rw [homogGreenGauge_apply hd hmaps ha hbounds hx,
    homogGreenGauge_smul hd hmaps ha hbounds hhom hc hx] at hle
  have hpos := homogGreenGauge_pos hd hmaps ha hbounds hx hx0
  have hd_sub_pos : 0 < d - 1 := sub_pos.mpr hd
  have hmul : homogGreenGauge d F x ^ (d - 1) * homogGreenGauge d F x ≤
      c * homogGreenGauge d F x := by
    rw [← Real.rpow_add_one hpos.ne' (d - 1), sub_add_cancel]; exact hle
  have hpow : homogGreenGauge d F x ^ (d - 1) ≤ c :=
    (mul_le_mul_iff_left₀ hpos).mp hmul
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg hpos.le _) hpow (inv_pos.mpr hd_sub_pos).le
  rwa [← Real.rpow_mul hpos.le, mul_inv_cancel₀ hd_sub_pos.ne', Real.rpow_one] at hr

include hd hmaps ha hbounds in
/-- Sub-solution attraction: $F(x) \le c x$ with $0 \le c < 1$ implies $F^m(x) \to 0$. -/
theorem tendsto_zero_of_apply_le_smul_lt_one
    (hhom : IsPosHomogeneousOn d (nonnegOrthant n) F) (hmono : MonotoneOn F (nonnegOrthant n))
    {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hsub : F x ≤ c • x) : Tendsto (fun m : ℕ ↦ F^[m] x) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_homogGreenGauge_lt_one hd hmaps ha hbounds hx]
  by_cases hx0 : x = 0
  · simp [hx0]
  · exact (homogGreenGauge_le_of_apply_le_smul hd hmaps ha hbounds hhom hmono hx hx0 hc0
      hsub).trans_lt (Real.rpow_lt_one hc0 hc1 (inv_pos.mpr (sub_pos.mpr hd)))

include hd hmaps ha hbounds in
/-- Super-solution bound: $c x \le F(x) \implies c^{(d - 1)^{-1}} \le \Phi_{d, F}(x)$ for
$x \in \mathbb{R}_+^n \setminus \{0\}$. -/
theorem le_homogGreenGauge_of_smul_le_apply
    (hhom : IsPosHomogeneousOn d (nonnegOrthant n) F) (hmono : MonotoneOn F (nonnegOrthant n))
    {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) (hx0 : x ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (hsup : c • x ≤ F x) : c ^ (d - 1)⁻¹ ≤ homogGreenGauge d F x := by
  have hle := homogGreenGauge_mono_of_monoOn hd hmaps ha hbounds hmono
    (smul_mem_nonnegOrthant hc hx) (hmaps hx) hsup
  rw [homogGreenGauge_apply hd hmaps ha hbounds hx,
    homogGreenGauge_smul hd hmaps ha hbounds hhom hc hx] at hle
  have hpos := homogGreenGauge_pos hd hmaps ha hbounds hx hx0
  have hd_sub_pos : 0 < d - 1 := sub_pos.mpr hd
  have hmul : c * homogGreenGauge d F x ≤
      homogGreenGauge d F x ^ (d - 1) * homogGreenGauge d F x := by
    rw [← Real.rpow_add_one hpos.ne' (d - 1), sub_add_cancel]; exact hle
  have hpow : c ≤ homogGreenGauge d F x ^ (d - 1) :=
    (mul_le_mul_iff_left₀ hpos).mp hmul
  have hr := Real.rpow_le_rpow hc hpow (inv_pos.mpr hd_sub_pos).le
  rwa [← Real.rpow_mul hpos.le, mul_inv_cancel₀ hd_sub_pos.ne', Real.rpow_one] at hr

include hd hmaps ha hbounds in
/-- Super-solution escape: $c x \le F(x)$ with $1 < c$ ($x \neq 0$) implies
$\|F^m(x)\| \to \infty$. -/
theorem tendsto_norm_atTop_of_one_lt_smul_le_apply
    (hhom : IsPosHomogeneousOn d (nonnegOrthant n) F) (hmono : MonotoneOn F (nonnegOrthant n))
    {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) (hx0 : x ≠ 0) {c : ℝ} (hc1 : 1 < c)
    (hsup : c • x ≤ F x) : Tendsto (fun m : ℕ ↦ ‖F^[m] x‖) atTop atTop := by
  rw [tendsto_norm_atTop_iff_one_lt_homogGreenGauge hd hmaps ha hbounds hx]
  exact (Real.one_lt_rpow hc1 (inv_pos.mpr (sub_pos.mpr hd))).trans_le
    (le_homogGreenGauge_of_smul_le_apply hd hmaps ha hbounds hhom hmono hx hx0
      (zero_le_one.trans hc1.le) hsup)

end GaugeMainTheorems

/-- Orbit antitonicity for a sub-solution $F(x) \le x$ under a monotone map. -/
theorem antitone_iterate_of_apply_le {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hmaps : Set.MapsTo F (nonnegOrthant n) (nonnegOrthant n))
    (hmono : MonotoneOn F (nonnegOrthant n)) {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n)
    (hsub : F x ≤ x) : Antitone (fun m : ℕ ↦ F^[m] x) :=
  antitone_nat_of_succ_le fun m ↦ by
    induction m with
    | zero => exact hsub
    | succ m ih =>
      have h1 := Function.iterate_succ_apply' F (m + 1) x
      have h2 := Function.iterate_succ_apply' F m x
      rw [h1]; nth_rw 2 [h2]; exact hmono (hmaps.iterate (m + 1) hx) (hmaps.iterate m hx) ih

/-- Orbit monotonicity for a super-solution $x \le F(x)$ under a monotone map. -/
theorem monotone_iterate_of_le_apply {n : ℕ} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hmaps : Set.MapsTo F (nonnegOrthant n) (nonnegOrthant n))
    (hmono : MonotoneOn F (nonnegOrthant n)) {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n)
    (hsup : x ≤ F x) : Monotone (fun m : ℕ ↦ F^[m] x) :=
  monotone_nat_of_le_succ fun m ↦ by
    induction m with
    | zero => exact hsup
    | succ m ih =>
      have h1 := Function.iterate_succ_apply' F (m + 1) x
      have h2 := Function.iterate_succ_apply' F m x
      rw [h1]; nth_rw 1 [h2]; exact hmono (hmaps.iterate m hx) (hmaps.iterate (m + 1) hx) ih

/-- **Operator Comparison Principle.** If $F \le G$ on $\mathbb{R}_+^n$ and at least one of $F$
or $G$ is coordinatewise monotone on $\mathbb{R}_+^n$, then $\Phi_{d, F} \le \Phi_{d, G}$ on
$\mathbb{R}_+^n$. -/
theorem homogGreenGauge_le_of_le_fun {n : ℕ} {d : ℝ} (hd : 1 < d)
    {F G : (Fin n → ℝ) → (Fin n → ℝ)} {aF bF aG bG : ℝ}
    (hmapsF : Set.MapsTo F (nonnegOrthant n) (nonnegOrthant n)) (haF : 0 < aF)
    (hboundsF : ∀ x ∈ nonnegOrthant n,
      aF * l1Norm x ^ d ≤ l1Norm (F x) ∧ l1Norm (F x) ≤ bF * l1Norm x ^ d)
    (hmapsG : Set.MapsTo G (nonnegOrthant n) (nonnegOrthant n)) (haG : 0 < aG)
    (hboundsG : ∀ x ∈ nonnegOrthant n,
      aG * l1Norm x ^ d ≤ l1Norm (G x) ∧ l1Norm (G x) ≤ bG * l1Norm x ^ d)
    (hle : ∀ x ∈ nonnegOrthant n, F x ≤ G x)
    (hmono : MonotoneOn F (nonnegOrthant n) ∨ MonotoneOn G (nonnegOrthant n))
    {x : Fin n → ℝ} (hx : x ∈ nonnegOrthant n) :
    homogGreenGauge d F x ≤ homogGreenGauge d G x := by
  have hiter : ∀ m : ℕ, F^[m] x ≤ G^[m] x := fun m ↦ by
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      rcases hmono with hF | hG
      · exact (hF (hmapsF.iterate m hx) (hmapsG.iterate m hx) ih).trans
          (hle (G^[m] x) (hmapsG.iterate m hx))
      · exact (hle (F^[m] x) (hmapsF.iterate m hx)).trans
          (hG (hmapsF.iterate m hx) (hmapsG.iterate m hx) ih)
  refine le_of_tendsto_of_tendsto
    (tendsto_l1Norm_rpow_homogGreenGauge hd hmapsF haF hboundsF hx)
    (tendsto_l1Norm_rpow_homogGreenGauge hd hmapsG haG hboundsG hx)
    (Eventually.of_forall fun m ↦ ?_)
  exact Real.rpow_le_rpow (l1Norm_nonneg _)
    (l1Norm_mono_of_nonneg (hmapsF.iterate m hx) (hiter m))
    (pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans hd).le) _)

end HomogeneousGreenGauge

/-! ### Section 4: Non-vacuity checks -/

section NonVacuity

-- Unconditional joint-hypothesis non-vacuity check for `simplexCrit`, `homogGreenGauge_bounds`,
-- `homogGreenGauge_pos`, and `homogGreenGauge_apply` on `Fin 2 → ℝ` in degree `d = 2`.
example :
    let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x i ↦ x i ^ 2
    let x : Fin 2 → ℝ := ![1, 1]
    (∀ y ∈ nonnegOrthant 2, (1 / 2 : ℝ) * l1Norm y ^ (2 : ℝ) ≤ l1Norm (F y) ∧
        l1Norm (F y) ≤ 1 * l1Norm y ^ (2 : ℝ)) ∧
      0 < homogGreenGauge 2 F x ∧
      homogGreenGauge 2 F (F x) = homogGreenGauge 2 F x ^ (2 : ℝ) := by
  intro F x
  have hmaps : Set.MapsTo F (nonnegOrthant 2) (nonnegOrthant 2) := fun _ _ _ ↦ sq_nonneg _
  have hbounds : ∀ y ∈ nonnegOrthant 2,
      (1 / 2 : ℝ) * l1Norm y ^ (2 : ℝ) ≤ l1Norm (F y) ∧
        l1Norm (F y) ≤ 1 * l1Norm y ^ (2 : ℝ) := fun y hy ↦ by
    have hy0 := hy 0; have hy1 := hy 1
    rw [l1Norm_eq_sum_of_mem_nonnegOrthant hy,
      l1Norm_eq_sum_of_mem_nonnegOrthant (hmaps hy), Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [F, Real.rpow_two]
    constructor <;> nlinarith [sq_nonneg (y 0 - y 1), mul_nonneg hy0 hy1]
  have hx : x ∈ nonnegOrthant 2 := fun i ↦ by fin_cases i <;> norm_num [x]
  have hx0 : x ≠ 0 := fun h ↦ by simpa [x] using congrFun h 0
  exact ⟨hbounds,
    homogGreenGauge_pos (by norm_num) hmaps (by norm_num) hbounds hx hx0,
    homogGreenGauge_apply (by norm_num) hmaps (by norm_num) hbounds hx⟩

-- Unconditional joint-hypothesis non-vacuity check for
-- `isDiscreteNonhyperbolicPt_of_isFixedPt_of_isPosHomogeneous_one` and
-- `not_isDiscreteAttractingPt_of_isPosHomogeneousReal`.
example :
    let x : Fin 2 → ℝ := ![1, 0]
    IsDiscreteNonhyperbolicPt (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) x ∧
      ¬ IsDiscreteAttractingPt (id : (Fin 2 → ℝ) → (Fin 2 → ℝ)) x := by
  intro x
  have hx0 : x ≠ 0 := fun h ↦ by simpa [x] using congrFun h 0
  refine ⟨isDiscreteNonhyperbolicPt_of_isFixedPt_of_isPosHomogeneous_one hx0 rfl
      differentiableAt_id (Eventually.of_forall fun t ↦ rfl),
    not_isDiscreteAttractingPt_of_isPosHomogeneousReal le_rfl hx0 rfl differentiableAt_id
      (Eventually.of_forall fun t ↦ by simp)⟩

end NonVacuity

end PaperLib.Dynamics
