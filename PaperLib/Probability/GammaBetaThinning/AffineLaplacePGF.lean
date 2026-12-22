module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable
import TauCeti.Probability.Distributions.NegativeBinomial.Transforms

/-!
# Contracting Affine Sequences and Multivariate Complex PGF Inversion

Reusable analytical and complex-probabilistic machinery supporting observation-driven state-space
and count processes:

1. **Contracting affine sequences**: pointwise and uniform upper boundedness
   (`le_max_of_contracting_affine_rec`, `bddAbove_of_contracting_affine_rec`), asymptotic
   convergence (`tendsto_of_contracting_affine_rec`, `tendsto_linear_decay_add`), and positive
   invariant interval enclosure (`mem_Icc_of_linear_decay_add`, `pos_of_linear_decay_add`).
2. **Multivariate complex probability generating functions and roots-of-unity inversion**:
   `complexJointPGF`, closed unit-polydisk summability and domination (`summable_complexJointPGF`,
   `norm_complexJointPGF_le`, `complexJointPGF_eq_integral_map`), Cauchy convergence and uniqueness
   on the polydisk torus `(1/2 S^1)^k` (`cauchySeq_of_tendsto_complexJointPGF`,
   `tendsto_of_tendsto_complexJointPGF`, `pmf_eq_of_complexJointPGF_eq`), and Scheffé
   total variation convergence under a uniform first-moment bound
   (`tendsto_pmf_and_tv_of_tendsto_complexJointPGF`).

## Main declarations

- `ProbabilityTheory.le_max_of_contracting_affine_rec`,
  `ProbabilityTheory.bddAbove_of_contracting_affine_rec`,
  `ProbabilityTheory.tendsto_of_contracting_affine_rec`,
  `ProbabilityTheory.tendsto_linear_decay_add`,
  `ProbabilityTheory.mem_Icc_of_linear_decay_add`,
  `ProbabilityTheory.pos_of_linear_decay_add`.
- `ProbabilityTheory.complexJointPGF`, `ProbabilityTheory.complexJointPGF_def`,
  `ProbabilityTheory.complexJointPGF_zero`, `ProbabilityTheory.complexJointPGF_one`,
  `ProbabilityTheory.complexJointPGF_single`, `ProbabilityTheory.summable_complexJointPGF`,
  `ProbabilityTheory.norm_complexJointPGF_le`,
  `ProbabilityTheory.complexJointPGF_eq_integral_map`,
  `ProbabilityTheory.cauchySeq_of_tendsto_complexJointPGF`,
  `ProbabilityTheory.tendsto_of_tendsto_complexJointPGF`,
  `ProbabilityTheory.pmf_eq_of_complexJointPGF_eq`,
  `ProbabilityTheory.tendsto_pmf_and_tv_of_tendsto_complexJointPGF`.

## References

* Jae Youn Ahn, Himchan Jeong, Yang Lu, Mario V. Wüthrich, *A Classification of
  Observation-Driven State-Space Count Models for Panel Data*, arXiv:2308.16058 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Contracting Affine Sequences -/

section ContractingAffine

/-- Pointwise uniform upper bound for a contracting affine sub-recurrence. -/
theorem le_max_of_contracting_affine_rec {v : ℕ → ℝ} {ρ C : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hrec : ∀ n, v (n + 1) ≤ ρ * v n + C) (n : ℕ) :
    v n ≤ max (v 0) (C / (1 - ρ)) := by
  set M : ℝ := max (v 0) (C / (1 - ρ))
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hCM : C ≤ M - ρ * M := by
    have hdiv : C ≤ M * (1 - ρ) := (div_le_iff₀ h1ρ).mp (le_max_right _ _)
    linarith
  induction n with
  | zero => exact le_max_left _ _
  | succ k ih =>
    have hmul : ρ * v k ≤ ρ * M := mul_le_mul_of_nonneg_left ih hρ0
    linarith [hrec k]

/-- A sequence satisfying `v (n + 1) ≤ ρ * v n + C` with `0 ≤ ρ < 1` is bounded above by
`max (v 0) (C / (1 - ρ))`. -/
theorem bddAbove_of_contracting_affine_rec {v : ℕ → ℝ} {ρ C : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hrec : ∀ n, v (n + 1) ≤ ρ * v n + C) :
    BddAbove (Set.range v) :=
  ⟨max (v 0) (C / (1 - ρ)), by
    rintro _ ⟨n, rfl⟩
    exact le_max_of_contracting_affine_rec hρ0 hρ1 hrec n⟩

/-- If `0 ≤ ρ < 1`, `v (n + 1) = ρ * v n + c n`, and `c n → cInf`, then `v n → cInf / (1 - ρ)`. -/
theorem tendsto_of_contracting_affine_rec {v c : ℕ → ℝ} {ρ cInf : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hrec : ∀ n, v (n + 1) = ρ * v n + c n)
    (hc : Tendsto c atTop (𝓝 cInf)) :
    Tendsto v atTop (𝓝 (cInf / (1 - ρ))) := by
  set vInf : ℝ := cInf / (1 - ρ)
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hvInf : vInf = ρ * vInf + cInf := by
    dsimp [vInf]
    field_simp [h1ρ.ne']
    ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := (1 - ρ) * ε / 2
  have hη : 0 < η := by positivity
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hc η hη
  have htail : ∀ k : ℕ, |v (N₀ + k) - vInf| ≤
      ρ ^ k * |v N₀ - vInf| + (1 - ρ ^ k) / (1 - ρ) * η := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have hstep : v (N₀ + (m + 1)) - vInf =
          ρ * (v (N₀ + m) - vInf) + (c (N₀ + m) - cInf) := by
        rw [← add_assoc, hrec (N₀ + m)]
        linarith
      have hcm : |c (N₀ + m) - cInf| ≤ η :=
        (Real.dist_eq _ _ ▸ hN₀ (N₀ + m) (Nat.le_add_right N₀ m)).le
      calc
        |v (N₀ + (m + 1)) - vInf|
          = |ρ * (v (N₀ + m) - vInf) + (c (N₀ + m) - cInf)| := by rw [hstep]
        _ ≤ |ρ * (v (N₀ + m) - vInf)| + |c (N₀ + m) - cInf| := abs_add_le _ _
        _ = ρ * |v (N₀ + m) - vInf| + |c (N₀ + m) - cInf| := by
            rw [abs_mul, abs_of_nonneg hρ0]
        _ ≤ ρ * (ρ ^ m * |v N₀ - vInf| + (1 - ρ ^ m) / (1 - ρ) * η) + η := by
            gcongr
        _ = ρ ^ (m + 1) * |v N₀ - vInf| + (1 - ρ ^ (m + 1)) / (1 - ρ) * η := by
            field_simp [h1ρ.ne']
            ring
  have hpow : Tendsto (fun k : ℕ => ρ ^ k * |v N₀ - vInf|) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).mul_const |v N₀ - vInf|
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hpow (ε / 2) (by positivity)
  refine ⟨N₀ + K, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hk_lt : ρ ^ (K + k) * |v N₀ - vInf| < ε / 2 := by
    have hdk := hK (K + k) (Nat.le_add_right K k)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hρ0 _) (abs_nonneg _))] at hdk
    exact hdk
  have hgeom_le : (1 - ρ ^ (K + k)) / (1 - ρ) * η ≤ ε / 2 := by
    have h1 : (1 - ρ ^ (K + k)) / (1 - ρ) ≤ 1 / (1 - ρ) := by
      gcongr
      exact sub_le_self 1 (pow_nonneg hρ0 _)
    calc
      (1 - ρ ^ (K + k)) / (1 - ρ) * η ≤ (1 / (1 - ρ)) * η :=
        mul_le_mul_of_nonneg_right h1 hη.le
      _ = ε / 2 := by
        dsimp [η]
        field_simp [h1ρ.ne']
  rw [add_assoc]
  rw [Real.dist_eq]
  linarith [htail (K + k)]

/-- A deterministic linear-decay sequence `β (n + 1) = q * β n + lam` with `0 ≤ q < 1` converges
to `lam / (1 - q)`. -/
theorem tendsto_linear_decay_add {β : ℕ → ℝ} {q lam : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hrec : ∀ n, β (n + 1) = q * β n + lam) :
    Tendsto β atTop (𝓝 (lam / (1 - q))) :=
  tendsto_of_contracting_affine_rec hq0 hq1 hrec tendsto_const_nhds

/-- Every term of a linear-decay sequence `β (n + 1) = q * β n + lam` (`0 ≤ q < 1`) remains
inside `[min (β 0) (lam / (1 - q)), max (β 0) (lam / (1 - q))]`. -/
theorem mem_Icc_of_linear_decay_add {β : ℕ → ℝ} {q lam : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hrec : ∀ n, β (n + 1) = q * β n + lam) (n : ℕ) :
    min (β 0) (lam / (1 - q)) ≤ β n ∧ β n ≤ max (β 0) (lam / (1 - q)) := by
  set m : ℝ := min (β 0) (lam / (1 - q))
  set M : ℝ := max (β 0) (lam / (1 - q))
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hm : m - q * m ≤ lam := by
    have hdiv : m * (1 - q) ≤ lam := (le_div_iff₀ h1q).mp (min_le_right _ _)
    linarith
  have hM : lam ≤ M - q * M := by
    have hdiv : lam ≤ M * (1 - q) := (div_le_iff₀ h1q).mp (le_max_right _ _)
    linarith
  induction n with
  | zero => exact ⟨min_le_left _ _, le_max_left _ _⟩
  | succ k ih =>
    have hlo : q * m ≤ q * β k := mul_le_mul_of_nonneg_left ih.1 hq0
    have hhi : q * β k ≤ q * M := mul_le_mul_of_nonneg_left ih.2 hq0
    exact ⟨by linarith [hrec k], by linarith [hrec k]⟩

/-- Every term of a positive linear-decay sequence `β (n + 1) = q * β n + lam` (`0 ≤ q < 1`,
`0 < β 0`, `0 < lam`) is strictly positive. -/
theorem pos_of_linear_decay_add {β : ℕ → ℝ} {q lam : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hβ0 : 0 < β 0) (hlam : 0 < lam)
    (hrec : ∀ n, β (n + 1) = q * β n + lam) (n : ℕ) :
    0 < β n := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hmin : 0 < min (β 0) (lam / (1 - q)) := lt_min hβ0 (div_pos hlam h1q)
  exact hmin.trans_le (mem_Icc_of_linear_decay_add hq0 hq1 hrec n).1

end ContractingAffine

/-! ### 2. Multivariate Complex PGF Coefficient Extraction via Roots of Unity -/

section MultivariateComplexPGF

/-- Multivariate complex probability generating function of a real weight family
`p : (Fin k → ℕ) → ℝ` evaluated at `z : Fin k → ℂ`. -/
def complexJointPGF (k : ℕ) (p : (Fin k → ℕ) → ℝ) (z : Fin k → ℂ) : ℂ :=
  ∑' y : Fin k → ℕ, (p y : ℂ) * ∏ j : Fin k, z j ^ y j

/-- Definitional unfolding of `complexJointPGF`. -/
theorem complexJointPGF_def (k : ℕ) (p : (Fin k → ℕ) → ℝ) (z : Fin k → ℂ) :
    complexJointPGF k p z = ∑' y : Fin k → ℕ, (p y : ℂ) * ∏ j : Fin k, z j ^ y j :=
  rfl

/-- The complex joint PGF of the zero weight function vanishes identically. -/
@[simp, grind =]
theorem complexJointPGF_zero (k : ℕ) (z : Fin k → ℂ) :
    complexJointPGF k 0 z = 0 := by
  simp [complexJointPGF_def]

/-- Evaluating `complexJointPGF` at `(1, ..., 1)` yields the total mass as a complex number. -/
@[simp, grind =]
theorem complexJointPGF_one (k : ℕ) (p : (Fin k → ℕ) → ℝ) :
    complexJointPGF k p (fun _ => 1) = ((∑' y, p y : ℝ) : ℂ) := by
  simp [complexJointPGF_def, Complex.ofReal_tsum]

/-- Evaluating `complexJointPGF` on a point mass `Pi.single y₀ c` yields the monomial
`(c : ℂ) * ∏ j, z j ^ y₀ j`. -/
@[simp, grind =]
theorem complexJointPGF_single (k : ℕ) (y₀ : Fin k → ℕ) (c : ℝ) (z : Fin k → ℂ) :
    complexJointPGF k (Pi.single y₀ c) z = (c : ℂ) * ∏ j : Fin k, z j ^ y₀ j := by
  rw [complexJointPGF_def, tsum_eq_single y₀]
  · simp
  · intro y hy
    simp [Pi.single_eq_of_ne hy]

/-- On the closed unit polydisk `∀ j, ‖z j‖ ≤ 1`, the defining series of `complexJointPGF` is
summable whenever `p` is nonnegative and summable. -/
theorem summable_complexJointPGF {k : ℕ} {p : (Fin k → ℕ) → ℝ}
    (hp_nonneg : ∀ y, 0 ≤ p y) (hp_sum : Summable p) {z : Fin k → ℂ} (hz : ∀ j, ‖z j‖ ≤ 1) :
    Summable (fun y : Fin k → ℕ => (p y : ℂ) * ∏ j : Fin k, z j ^ y j) := by
  refine hp_sum.of_norm_bounded fun y => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nonneg y), norm_prod]
  have hprod : ∏ j : Fin k, ‖z j ^ y j‖ ≤ 1 := by
    refine Finset.prod_le_one₀ (fun j _ => norm_nonneg _) fun j _ => ?_
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hz j)
  exact mul_le_of_le_one_right (hp_nonneg y) hprod

/-- On the closed unit polydisk `∀ j, ‖z j‖ ≤ 1`, `‖complexJointPGF k p z‖ ≤ ∑' y, p y`. -/
theorem norm_complexJointPGF_le {k : ℕ} {p : (Fin k → ℕ) → ℝ}
    (hp_nonneg : ∀ y, 0 ≤ p y) (hp_sum : Summable p) {z : Fin k → ℂ} (hz : ∀ j, ‖z j‖ ≤ 1) :
    ‖complexJointPGF k p z‖ ≤ ∑' y, p y := by
  rw [complexJointPGF_def]
  refine (norm_tsum_le_tsum_norm (summable_complexJointPGF hp_nonneg hp_sum hz).norm).trans ?_
  refine (summable_complexJointPGF hp_nonneg hp_sum hz).norm.tsum_le_tsum (fun y => ?_) hp_sum
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp_nonneg y), norm_prod]
  refine mul_le_of_le_one_right (hp_nonneg y)
    (Finset.prod_le_one₀ (fun j _ => norm_nonneg _) ?_)
  intro j _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hz j)

/-- Bridge between `complexJointPGF` of the singleton masses of `P.map X` and the Bochner
expectation `∫ ω, ∏ j, z j ^ X ω j ∂P`. -/
theorem complexJointPGF_eq_integral_map {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {k : ℕ} {X : Ω → Fin k → ℕ} (hX : Measurable X) (z : Fin k → ℂ) :
    complexJointPGF k (fun y => (P.map X).real {y}) z =
      ∫ ω, ∏ j : Fin k, z j ^ X ω j ∂P := by
  have hmeas_fn : Measurable (fun y : Fin k → ℕ => ∏ j : Fin k, z j ^ y j) :=
    measurable_of_countable _
  rw [← integral_map hX.aemeasurable hmeas_fn.aestronglyMeasurable]
  conv_rhs => rw [← Measure.sum_smul_dirac (P.map X)]
  rw [integral_sum_dirac (fun y => measure_ne_top _ _), complexJointPGF_def]
  simp only [Complex.real_smul, measureReal_def]

private def rootUnity (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / N)

private def rootUnityInv (N : ℕ) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I / N))

private lemma norm_rootUnity (N : ℕ) : ‖rootUnity N‖ = 1 := by
  rw [rootUnity, Complex.norm_exp]
  have hre : (2 * Real.pi * Complex.I / (N : ℂ)).re = 0 := by
    have hmul : (2 * Real.pi * Complex.I / (N : ℂ)) =
        (((2 * Real.pi / N : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [hmul, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
  rw [hre, Real.exp_zero]

private lemma rootUnity_pow_eq_one_iff {N : ℕ} (hN : 0 < N) (d : ℕ) :
    rootUnity N ^ d = 1 ↔ N ∣ d := by
  rw [rootUnity, ← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero]
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hdiv : ((d : ℝ) / N : ℂ) = (n : ℂ) := by
      have hmul : (2 * Real.pi * Complex.I) * ((d : ℝ) / N : ℂ) =
          (2 * Real.pi * Complex.I) * (n : ℂ) := by
        calc
          (2 * Real.pi * Complex.I) * ((d : ℝ) / N : ℂ)
            = (d : ℕ) * (2 * Real.pi * Complex.I / N) := by push_cast; ring
          _ = n * (2 * Real.pi * Complex.I) := hn
          _ = (2 * Real.pi * Complex.I) * (n : ℂ) := by ring
      exact mul_left_cancel₀ hpi hmul
    have hreal : (d : ℝ) = (n : ℝ) * N := by
      have h1 : (d : ℝ) / N = (n : ℝ) := by exact_mod_cast hdiv
      exact (div_eq_iff (Nat.cast_ne_zero.mpr hN.ne')).mp h1
    have hint : (d : ℤ) = n * N := by exact_mod_cast hreal
    have hn0 : 0 ≤ n := by nlinarith
    refine ⟨n.toNat, ?_⟩
    zify
    rw [Int.toNat_of_nonneg hn0, hint, mul_comm]
  · rintro ⟨q, rfl⟩
    refine ⟨q, ?_⟩
    have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    push_cast
    field_simp [hNne]

private lemma sum_rootUnity_pow {N : ℕ} (hN : 0 < N) (d : ℕ) :
    (∑ a ∈ Finset.range N, (rootUnity N ^ d) ^ a) = if N ∣ d then (N : ℂ) else 0 := by
  split_ifs with hd
  · have h1 : rootUnity N ^ d = 1 := (rootUnity_pow_eq_one_iff hN d).mpr hd
    simp [h1]
  · have hne : rootUnity N ^ d ≠ 1 := mt (rootUnity_pow_eq_one_iff hN d).mp hd
    rw [geom_sum_eq hne]
    have hpow : (rootUnity N ^ d) ^ N = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, (rootUnity_pow_eq_one_iff hN N).mpr dvd_rfl, one_pow]
    simp [hpow]

private lemma rootUnityInv_mul_rootUnity (N : ℕ) :
    rootUnityInv N * rootUnity N = 1 := by
  rw [rootUnityInv, rootUnity, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private lemma sum_rootUnity_diff {N : ℕ} (hN : 0 < N) (y y' : ℕ) :
    (∑ a ∈ Finset.range N, rootUnityInv N ^ (a * y) * rootUnity N ^ (a * y')) =
      if (N : ℤ) ∣ (y' : ℤ) - (y : ℤ) then (N : ℂ) else 0 := by
  rcases le_total y y' with hy | hy
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hy
    have hterm : ∀ a : ℕ, rootUnityInv N ^ (a * y) * rootUnity N ^ (a * (y + d)) =
        (rootUnity N ^ d) ^ a := by
      intro a
      calc
        rootUnityInv N ^ (a * y) * rootUnity N ^ (a * (y + d))
          = (rootUnityInv N * rootUnity N) ^ (a * y) * (rootUnity N ^ d) ^ a := by
            rw [mul_add, pow_add, ← mul_assoc, ← mul_pow, ← pow_mul, mul_comm d a, pow_mul]
        _ = (rootUnity N ^ d) ^ a := by rw [rootUnityInv_mul_rootUnity, one_pow, one_mul]
    simp_rw [hterm, sum_rootUnity_pow hN d]
    have hsub : ((y + d : ℕ) : ℤ) - (y : ℤ) = (d : ℤ) := by
      push_cast
      ring
    rw [hsub]
    by_cases h : N ∣ d
    · rw [ite_eq_left h, ite_eq_left (Int.ofNat_dvd.mpr h)]
    · rw [ite_eq_right h, ite_eq_right (mt Int.ofNat_dvd.mp h)]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hy
    have hinv : ∀ a : ℕ, rootUnityInv N ^ (a * (y' + d)) * rootUnity N ^ (a * y') =
        star ((rootUnity N ^ d) ^ a) := by
      intro a
      have hstar : star (rootUnity N) = rootUnityInv N := by
        rw [Complex.star_def, rootUnity, rootUnityInv, ← Complex.exp_conj]
        congr 1
        have hmul : (2 * Real.pi * Complex.I / (N : ℂ)) =
            (((2 * Real.pi / N : ℝ) : ℂ) * Complex.I) := by
          push_cast
          ring
        rw [hmul, map_mul, Complex.conj_ofReal, Complex.conj_I]
        ring
      calc
        rootUnityInv N ^ (a * (y' + d)) * rootUnity N ^ (a * y')
          = (rootUnityInv N * rootUnity N) ^ (a * y') * (rootUnityInv N ^ d) ^ a := by
            rw [mul_add, pow_add, mul_right_comm, ← mul_pow, ← pow_mul, mul_comm d a, pow_mul]
        _ = (rootUnityInv N ^ d) ^ a := by rw [rootUnityInv_mul_rootUnity, one_pow, one_mul]
        _ = star ((rootUnity N ^ d) ^ a) := by rw [← hstar, ← star_pow, ← star_pow]
    simp_rw [hinv]
    rw [← star_sum, sum_rootUnity_pow hN d]
    have hneg : (y' : ℤ) - ((y' + d : ℕ) : ℤ) = -(d : ℤ) := by
      push_cast
      ring
    rw [hneg]
    by_cases h : N ∣ d
    · rw [ite_eq_left h, ite_eq_left (dvd_neg.mpr (Int.ofNat_dvd.mpr h)), Complex.star_def,
        Complex.conj_natCast]
    · rw [ite_eq_right h, ite_eq_right (mt (Int.ofNat_dvd.mp ∘ dvd_neg.mp) h), star_zero]

private def rootUnityAvg (k N : ℕ) (p : (Fin k → ℕ) → ℝ) (y : Fin k → ℕ) : ℂ :=
  ((2 : ℝ) ^ (∑ j : Fin k, y j) : ℂ) / (N : ℂ) ^ k *
    ∑ m : Fin k → Fin N, (∏ j : Fin k, rootUnityInv N ^ ((m j).val * y j)) *
      complexJointPGF k p (fun j => (1 / 2 : ℂ) * rootUnity N ^ (m j).val)

private lemma norm_rootUnity_term_le {k N : ℕ} (y y' : Fin k → ℕ) (hyN : ∀ j, y j < N)
    (hy' : y' ≠ y) (hall : ∀ j : Fin k, (N : ℤ) ∣ (y' j : ℤ) - (y j : ℤ)) :
    (1 / 2 : ℝ) ^ (∑ j : Fin k, y' j) ≤ (1 / 2 : ℝ) ^ N := by
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin k, y' j₀ ≠ y j₀ := by
    by_contra hcon
    push Not at hcon
    exact hy' (funext hcon)
  have hN_pos : 0 < N := lt_of_le_of_lt (Nat.zero_le _) (hyN j₀)
  have hN_posZ : (0 : ℤ) < N := Int.natCast_pos.mpr hN_pos
  have hgeN : N ≤ y' j₀ := by
    by_contra hlt
    push Not at hlt
    obtain ⟨q, hq⟩ := hall j₀
    have hlt1 : (y' j₀ : ℤ) - (y j₀ : ℤ) < (N : ℤ) := by omega
    have hlt2 : -(N : ℤ) < (y' j₀ : ℤ) - (y j₀ : ℤ) := by
      have := hyN j₀
      omega
    have hq0 : q = 0 := by
      have hqlt : q < 1 := by
        by_contra! hge
        have : (N : ℤ) ≤ (N : ℤ) * q := le_mul_of_one_le_right hN_posZ.le hge
        omega
      have hqgt : -1 < q := by
        by_contra! hle
        have : (N : ℤ) * q ≤ -(N : ℤ) := by nlinarith
        omega
      omega
    rw [hq0, mul_zero] at hq
    exact hj₀ (by omega)
  have hsum_ge : N ≤ ∑ j : Fin k, y' j :=
    hgeN.trans (Finset.single_le_sum (fun j _ => Nat.zero_le (y' j)) (Finset.mem_univ j₀))
  exact pow_le_pow_of_le_one (by positivity) (by norm_num) hsum_ge

private lemma norm_rootUnityAvg_sub_le {k N : ℕ} (hN : 0 < N)
    {p : (Fin k → ℕ) → ℝ} (hp_nonneg : ∀ y', 0 ≤ p y') (hp_sum : HasSum p 1)
    {y : Fin k → ℕ} (hyN : ∀ j, y j < N) :
    ‖rootUnityAvg k N p y - (p y : ℂ)‖ ≤ (2 : ℝ) ^ (∑ j : Fin k, y j) * (1 / 2 : ℝ) ^ N := by
  have hz_norm : ∀ m : Fin k → Fin N, ∀ j : Fin k,
      ‖(1 / 2 : ℂ) * rootUnity N ^ (m j).val‖ ≤ 1 := by
    intro m j
    rw [norm_mul, norm_pow, norm_rootUnity, one_pow, mul_one]
    norm_num
  have hsum_pgf : ∀ m : Fin k → Fin N,
      Summable (fun y' : Fin k → ℕ =>
        (p y' : ℂ) * ∏ j : Fin k, ((1 / 2 : ℂ) * rootUnity N ^ (m j).val) ^ y' j) :=
    fun m => summable_complexJointPGF hp_nonneg hp_sum.summable (hz_norm m)
  have hswap :
      (∑ m : Fin k → Fin N, (∏ j : Fin k, rootUnityInv N ^ ((m j).val * y j)) *
        complexJointPGF k p (fun j => (1 / 2 : ℂ) * rootUnity N ^ (m j).val)) =
      ∑' y' : Fin k → ℕ, (p y' : ℂ) * ((1 / 2 : ℂ) ^ (∑ j : Fin k, y' j)) *
        ∏ j : Fin k, ∑ a ∈ Finset.range N,
          rootUnityInv N ^ (a * y j) * rootUnity N ^ (a * y' j) := by
    simp_rw [complexJointPGF_def, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun m _ => (hsum_pgf m).mul_left _)]
    refine tsum_congr fun y' => ?_
    have hprod_split : ∀ m : Fin k → Fin N,
        (∏ j : Fin k, rootUnityInv N ^ ((m j).val * y j)) *
          ((p y' : ℂ) * ∏ j : Fin k, ((1 / 2 : ℂ) * rootUnity N ^ (m j).val) ^ y' j) =
        (p y' : ℂ) * ((1 / 2 : ℂ) ^ (∑ j : Fin k, y' j)) *
          ∏ j : Fin k, (rootUnityInv N ^ ((m j).val * y j) * rootUnity N ^ ((m j).val * y' j)) := by
      intro m
      simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← pow_mul,
        Finset.prod_pow_eq_pow_sum]
      ring
    simp_rw [hprod_split, ← Finset.mul_sum]
    congr 1
    have hpi :
        (∑ m : Fin k → Fin N, ∏ j : Fin k,
          (rootUnityInv N ^ ((m j).val * y j) * rootUnity N ^ ((m j).val * y' j))) =
        ∏ j : Fin k, ∑ a : Fin N,
          (rootUnityInv N ^ (a.val * y j) * rootUnity N ^ (a.val * y' j)) := by
      simpa using (Finset.sum_prod_piFinset (Finset.univ : Finset (Fin N))
        (fun j a => rootUnityInv N ^ (a.val * y j) * rootUnity N ^ (a.val * y' j)))
    rw [hpi]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    simp [ha]
  have havg_eq : rootUnityAvg k N p y =
      ∑' y' : Fin k → ℕ,
        (if ∀ j : Fin k, (N : ℤ) ∣ (y' j : ℤ) - (y j : ℤ)
         then (p y' : ℂ) * ((2 : ℝ) ^ (∑ j : Fin k, y j) : ℂ) *
           ((1 / 2 : ℝ) ^ (∑ j : Fin k, y' j) : ℂ)
         else 0) := by
    rw [rootUnityAvg, hswap, ← tsum_mul_left]
    refine tsum_congr fun y' => ?_
    simp_rw [sum_rootUnity_diff hN]
    by_cases hall : ∀ j : Fin k, (N : ℤ) ∣ (y' j : ℤ) - (y j : ℤ)
    · rw [ite_eq_left hall]
      have hprod_N : (∏ j : Fin k,
          (if (N : ℤ) ∣ (y' j : ℤ) - (y j : ℤ) then (N : ℂ) else 0)) = (N : ℂ) ^ k := by
        simp [hall]
      have hNne : (N : ℂ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hN.ne')
      rw [hprod_N]
      push_cast
      field_simp [hNne]
    · rw [ite_eq_right hall]
      push Not at hall
      obtain ⟨j₀, hj₀⟩ := hall
      have hprod_0 : (∏ j : Fin k,
          (if (N : ℤ) ∣ (y' j : ℤ) - (y j : ℤ) then (N : ℂ) else 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
      simp [hprod_0]
  have h2 : ‖((2 : ℝ) : ℂ)‖ = 2 := by norm_num
  have hhalf : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by norm_num
  have hsum_term : Summable (fun y' : Fin k → ℕ =>
      if ∀ j : Fin k, (N : ℤ) ∣ (y' j : ℤ) - (y j : ℤ)
      then (p y' : ℂ) * ((2 : ℝ) ^ (∑ j : Fin k, y j) : ℂ) *
        ((1 / 2 : ℝ) ^ (∑ j : Fin k, y' j) : ℂ)
      else 0) := by
    refine (hp_sum.summable.mul_right ((2 : ℝ) ^ (∑ j : Fin k, y j))).of_norm_bounded fun y' => ?_
    have hy'0 : 0 ≤ p y' := hp_nonneg y'
    split_ifs
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy'0,
        norm_pow, norm_pow, h2, hhalf]
      have hpow1 : (1 / 2 : ℝ) ^ (∑ j : Fin k, y' j) ≤ 1 :=
        pow_le_one₀ (by positivity) (by norm_num)
      exact mul_le_of_le_one_right (by positivity) hpow1
    · rw [norm_zero]
      positivity
  have hsub : rootUnityAvg k N p y - (p y : ℂ) =
      ∑' y' : Fin k → ℕ,
        (if y' = y then 0 else
          if ∀ j : Fin k, (N : ℤ) ∣ (y' j : ℤ) - (y j : ℤ)
          then (p y' : ℂ) * ((2 : ℝ) ^ (∑ j : Fin k, y j) : ℂ) *
            ((1 / 2 : ℝ) ^ (∑ j : Fin k, y' j) : ℂ)
          else 0) := by
    rw [havg_eq, hsum_term.tsum_eq_add_tsum_ite y]
    have hy_self : ∀ j : Fin k, (N : ℤ) ∣ (y j : ℤ) - (y j : ℤ) := fun j => by simp
    have hy_val : (p y : ℂ) * ((2 : ℝ) ^ (∑ j : Fin k, y j) : ℂ) *
        ((1 / 2 : ℝ) ^ (∑ j : Fin k, y j) : ℂ) = (p y : ℂ) := by
      push_cast
      rw [mul_assoc, ← mul_pow]
      norm_num
    rw [ite_eq_left hy_self, hy_val, add_sub_cancel_left]
  rw [hsub]
  have hterm_le : ∀ y' : Fin k → ℕ,
      ‖if y' = y then (0 : ℂ) else
        if ∀ j : Fin k, (N : ℤ) ∣ (y' j : ℤ) - (y j : ℤ)
        then (p y' : ℂ) * ((2 : ℝ) ^ (∑ j : Fin k, y j) : ℂ) *
          ((1 / 2 : ℝ) ^ (∑ j : Fin k, y' j) : ℂ)
        else 0‖ ≤
      p y' * ((2 : ℝ) ^ (∑ j : Fin k, y j) * (1 / 2 : ℝ) ^ N) := by
    intro y'
    have hy'0 : 0 ≤ p y' := hp_nonneg y'
    split_ifs with hne hall
    · rw [norm_zero]
      positivity
    · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hy'0,
        norm_pow, norm_pow, h2, hhalf]
      have hpow_le := norm_rootUnity_term_le y y' hyN hne hall
      calc
        p y' * (2 : ℝ) ^ (∑ j : Fin k, y j) * (1 / 2 : ℝ) ^ (∑ j : Fin k, y' j)
          ≤ p y' * (2 : ℝ) ^ (∑ j : Fin k, y j) * (1 / 2 : ℝ) ^ N := by gcongr
        _ = p y' * ((2 : ℝ) ^ (∑ j : Fin k, y j) * (1 / 2 : ℝ) ^ N) := by ring
    · rw [norm_zero]
      positivity
  have hbound : Summable (fun y' : Fin k → ℕ =>
      p y' * ((2 : ℝ) ^ (∑ j : Fin k, y j) * (1 / 2 : ℝ) ^ N)) :=
    hp_sum.summable.mul_right _
  have hnorm_sum : Summable (fun y' : Fin k → ℕ =>
      ‖if y' = y then (0 : ℂ) else
        if ∀ j : Fin k, (N : ℤ) ∣ (y' j : ℤ) - (y j : ℤ)
        then (p y' : ℂ) * ((2 : ℝ) ^ (∑ j : Fin k, y j) : ℂ) *
          ((1 / 2 : ℝ) ^ (∑ j : Fin k, y' j) : ℂ)
        else 0‖) :=
    hbound.of_norm_bounded fun y' => by rw [norm_norm]; exact hterm_le y'
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
  refine (hnorm_sum.tsum_le_tsum hterm_le hbound).trans ?_
  rw [tsum_mul_right, hp_sum.tsum_eq, one_mul]

/-- If a sequence of probability mass functions on `Fin k → ℕ` has complex joint PGFs converging
pointwise on the polydisk torus `{z | ∀ j, ‖z j‖ = 1 / 2}`, then every coordinate mass `t ↦ p t y`
is a Cauchy sequence in `ℝ`. -/
theorem cauchySeq_of_tendsto_complexJointPGF {k : ℕ} {p : ℕ → (Fin k → ℕ) → ℝ}
    (hp_nonneg : ∀ t y, 0 ≤ p t y) (hp_sum : ∀ t, HasSum (p t) 1)
    {L : (Fin k → ℂ) → ℂ}
    (hL : ∀ z : Fin k → ℂ, (∀ j, ‖z j‖ = 1 / 2) →
      Tendsto (fun t => complexJointPGF k (p t) z) atTop (𝓝 (L z)))
    (y : Fin k → ℕ) :
    CauchySeq (fun t => p t y) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  set M : ℕ := Finset.univ.sup y + 1
  have hpow : Tendsto (fun N : ℕ => (2 : ℝ) ^ (∑ j : Fin k, y j) * (1 / 2 : ℝ) ^ N)
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ((2 : ℝ) ^ (∑ j : Fin k, y j))
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hpow (ε / 3) (by positivity)
  set N : ℕ := max M N₀
  have hN_pos : 0 < N := lt_of_lt_of_le (Nat.succ_pos _) (le_max_left M N₀)
  have hyN : ∀ j : Fin k, y j < N := fun j =>
    lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j))) (le_max_left M N₀)
  have herr : ∀ t, ‖rootUnityAvg k N (p t) y - (p t y : ℂ)‖ < ε / 3 := by
    intro t
    refine (norm_rootUnityAvg_sub_le hN_pos (hp_nonneg t) (hp_sum t) hyN).trans_lt ?_
    have hd := hN₀ N (le_max_right M N₀)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    exact hd
  have havg_tendsto : Tendsto (fun t => rootUnityAvg k N (p t) y) atTop
      (𝓝 (((2 : ℝ) ^ (∑ j : Fin k, y j) : ℂ) / (N : ℂ) ^ k *
        ∑ m : Fin k → Fin N, (∏ j : Fin k, rootUnityInv N ^ ((m j).val * y j)) *
          L (fun j => (1 / 2 : ℂ) * rootUnity N ^ (m j).val))) := by
    refine tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun m _ => ?_)
    refine tendsto_const_nhds.mul (hL _ fun j => ?_)
    rw [norm_mul, norm_pow, norm_rootUnity, one_pow, mul_one]
    norm_num
  obtain ⟨T, hT⟩ := Metric.cauchySeq_iff.mp havg_tendsto.cauchySeq (ε / 3) (by positivity)
  refine ⟨T, fun s hs t ht => ?_⟩
  rw [Real.dist_eq, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]
  have hst : ‖rootUnityAvg k N (p s) y - rootUnityAvg k N (p t) y‖ < ε / 3 := by
    simpa [dist_eq_norm] using hT s hs t ht
  calc
    ‖(p s y : ℂ) - (p t y : ℂ)‖
      = ‖((p s y : ℂ) - rootUnityAvg k N (p s) y) +
          (rootUnityAvg k N (p s) y - rootUnityAvg k N (p t) y) +
          (rootUnityAvg k N (p t) y - (p t y : ℂ))‖ := by
        congr 1
        ring
    _ ≤ ‖(p s y : ℂ) - rootUnityAvg k N (p s) y‖ +
          ‖rootUnityAvg k N (p s) y - rootUnityAvg k N (p t) y‖ +
          ‖rootUnityAvg k N (p t) y - (p t y : ℂ)‖ := by
        grw [norm_add_le, norm_add_le]
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [norm_sub_rev (p s y : ℂ)]
        exact add_lt_add (add_lt_add (herr s) hst) (herr t)
    _ = ε := by ring

/-- Pointwise convergence of a sequence of PMFs on `Fin k → ℕ` whose complex joint PGFs converge
pointwise on `{z | ∀ j, ‖z j‖ = 1 / 2}`. -/
theorem tendsto_of_tendsto_complexJointPGF {k : ℕ} {p : ℕ → (Fin k → ℕ) → ℝ}
    (hp_nonneg : ∀ t y, 0 ≤ p t y) (hp_sum : ∀ t, HasSum (p t) 1)
    {L : (Fin k → ℂ) → ℂ}
    (hL : ∀ z : Fin k → ℂ, (∀ j, ‖z j‖ = 1 / 2) →
      Tendsto (fun t => complexJointPGF k (p t) z) atTop (𝓝 (L z))) :
    ∃ pInf : (Fin k → ℕ) → ℝ,
      (∀ y, 0 ≤ pInf y) ∧ (∀ y, Tendsto (fun t => p t y) atTop (𝓝 (pInf y))) := by
  choose pInf hpInf using fun y =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_tendsto_complexJointPGF hp_nonneg hp_sum hL y)
  refine ⟨pInf, fun y => ?_, hpInf⟩
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds (hpInf y) fun t => hp_nonneg t y

/-- Uniqueness of probability mass functions on `Fin k → ℕ` from their complex joint PGF on
`{z | ∀ j, ‖z j‖ = 1 / 2}`. -/
theorem pmf_eq_of_complexJointPGF_eq {k : ℕ} {p₁ p₂ : (Fin k → ℕ) → ℝ}
    (hp₁ : ∀ y, 0 ≤ p₁ y) (hs₁ : HasSum p₁ 1)
    (hp₂ : ∀ y, 0 ≤ p₂ y) (hs₂ : HasSum p₂ 1)
    (hEq : ∀ z : Fin k → ℂ, (∀ j, ‖z j‖ = 1 / 2) →
      complexJointPGF k p₁ z = complexJointPGF k p₂ z) :
    p₁ = p₂ := by
  ext y
  have hpow : Tendsto (fun N : ℕ => 2 * ((2 : ℝ) ^ (∑ j : Fin k, y j) * (1 / 2 : ℝ) ^ N))
      atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ((2 : ℝ) ^ (∑ j : Fin k, y j))).const_mul 2
  have hle : ∀ᶠ N in atTop,
      |p₁ y - p₂ y| ≤ 2 * ((2 : ℝ) ^ (∑ j : Fin k, y j) * (1 / 2 : ℝ) ^ N) := by
    refine Filter.eventually_atTop.mpr ⟨Finset.univ.sup y + 1, fun N hN => ?_⟩
    have hN_pos : 0 < N := lt_of_lt_of_le (Nat.succ_pos _) hN
    have hyN : ∀ j : Fin k, y j < N := fun j =>
      lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j))) hN
    have havg_eq : rootUnityAvg k N p₁ y = rootUnityAvg k N p₂ y := by
      simp only [rootUnityAvg]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hEq _ fun j => ?_]
      rw [norm_mul, norm_pow, norm_rootUnity, one_pow, mul_one]
      norm_num
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]
    calc
      ‖(p₁ y : ℂ) - (p₂ y : ℂ)‖
        = ‖((p₁ y : ℂ) - rootUnityAvg k N p₁ y) + (rootUnityAvg k N p₂ y - (p₂ y : ℂ))‖ := by
          rw [havg_eq]
          ring_nf
      _ ≤ ‖(p₁ y : ℂ) - rootUnityAvg k N p₁ y‖ + ‖rootUnityAvg k N p₂ y - (p₂ y : ℂ)‖ :=
          norm_add_le _ _
      _ ≤ (2 : ℝ) ^ (∑ j : Fin k, y j) * (1 / 2 : ℝ) ^ N +
            (2 : ℝ) ^ (∑ j : Fin k, y j) * (1 / 2 : ℝ) ^ N := by
          rw [norm_sub_rev (p₁ y : ℂ)]
          exact add_le_add (norm_rootUnityAvg_sub_le hN_pos hp₁ hs₁ hyN)
            (norm_rootUnityAvg_sub_le hN_pos hp₂ hs₂ hyN)
      _ = 2 * ((2 : ℝ) ^ (∑ j : Fin k, y j) * (1 / 2 : ℝ) ^ N) := by ring
  have habs0 : |p₁ y - p₂ y| ≤ 0 := ge_of_tendsto hpow hle
  exact sub_eq_zero.mp (abs_nonpos_iff.mp habs0)

/-- Coordinate hypercube `{0, ..., R - 1}^k` in `Fin k → ℕ`. -/
def coordBox (k R : ℕ) : Finset (Fin k → ℕ) :=
  Fintype.piFinset fun _ : Fin k => Finset.range R

/-- Membership criterion for `coordBox`. -/
@[simp]
theorem mem_coordBox {k R : ℕ} {y : Fin k → ℕ} :
    y ∈ coordBox k R ↔ ∀ j : Fin k, y j < R := by
  simp [coordBox]

/-- Discrete Scheffé lemma on `Fin k → ℕ`: pointwise convergence of probability mass functions
implies $\ell^1$ (total variation) convergence. -/
theorem tendsto_tv_of_tendsto_pmf {k : ℕ} {p : ℕ → (Fin k → ℕ) → ℝ}
    {pInf : (Fin k → ℕ) → ℝ} (hp_nonneg : ∀ t y, 0 ≤ p t y) (hp_sum : ∀ t, HasSum (p t) 1)
    (hpInf_nonneg : ∀ y, 0 ≤ pInf y) (hpInf_hasSum : HasSum pInf 1)
    (hp_tendsto : ∀ y, Tendsto (fun t => p t y) atTop (𝓝 (pInf y))) :
    Tendsto (fun t => ∑' y, |p t y - pInf y|) atTop (𝓝 0) := by
  have hpInf_sum : Summable pInf := hpInf_hasSum.summable
  let g : ℕ → (Fin k → ℕ) → ℝ := fun t y => max (pInf y - p t y) 0
  have hg_tendsto : ∀ y, Tendsto (fun t => g t y) atTop (𝓝 0) := by
    intro y
    have hsub : Tendsto (fun t => max (pInf y - p t y) 0) atTop (𝓝 (max (pInf y - pInf y) 0)) :=
      (tendsto_const_nhds.sub (hp_tendsto y)).max tendsto_const_nhds
    simpa using hsub
  have hg_bound : ∀ t y, ‖g t y‖ ≤ pInf y := by
    intro t y
    have hg0 : 0 ≤ g t y := le_max_right _ _
    rw [Real.norm_of_nonneg hg0]
    exact max_le (sub_le_self _ (hp_nonneg t y)) (hpInf_nonneg y)
  have hg_sum : Tendsto (fun t => ∑' y, g t y) atTop (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence hpInf_sum hg_tendsto
      (Eventually.of_forall hg_bound)
  have hdiff_zero : ∀ t, ∑' y, (p t y - pInf y) = 0 := by
    intro t
    rw [(hp_sum t).summable.tsum_sub hpInf_sum, (hp_sum t).tsum_eq, hpInf_hasSum.tsum_eq, sub_self]
  have habs_eq : ∀ t, ∑' y, |p t y - pInf y| = 2 * ∑' y, g t y := by
    intro t
    have hpw : ∀ y, |p t y - pInf y| = (p t y - pInf y) + 2 * g t y := by
      intro y
      dsimp [g]
      rcases le_total (p t y) (pInf y) with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
        ring
      · rw [abs_of_nonneg (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
        ring
    simp_rw [hpw]
    have hg_s : Summable (g t) := hpInf_sum.of_norm_bounded (fun y => hg_bound t y)
    rw [Summable.tsum_add ((hp_sum t).summable.sub hpInf_sum) (hg_s.mul_left 2),
      tsum_mul_left, hdiff_zero t, zero_add]
  simp_rw [habs_eq]
  simpa using hg_sum.const_mul 2

/-- If a sequence of PMFs `p t` on `Fin k → ℕ` has complex joint PGFs converging pointwise on
`{z | ∀ j, ‖z j‖ = 1 / 2}` to the PGF of a known target PMF `pInf`, then `p t` converges to `pInf`
pointwise and in $\ell^1$ (total variation) with no auxiliary tightness hypothesis. -/
theorem tendsto_pmf_and_tv_of_tendsto_complexJointPGF_target {k : ℕ} {p : ℕ → (Fin k → ℕ) → ℝ}
    {pInf : (Fin k → ℕ) → ℝ} (hp_nonneg : ∀ t y, 0 ≤ p t y) (hp_sum : ∀ t, HasSum (p t) 1)
    (hpInf_nonneg : ∀ y, 0 ≤ pInf y) (hpInf_hasSum : HasSum pInf 1)
    (hL : ∀ z : Fin k → ℂ, (∀ j, ‖z j‖ = 1 / 2) →
      Tendsto (fun t => complexJointPGF k (p t) z) atTop (𝓝 (complexJointPGF k pInf z))) :
    (∀ y, Tendsto (fun t => p t y) atTop (𝓝 (pInf y))) ∧
      Tendsto (fun t => ∑' y, |p t y - pInf y|) atTop (𝓝 0) := by
  have hp_tendsto : ∀ y, Tendsto (fun t => p t y) atTop (𝓝 (pInf y)) := by
    intro y
    rw [Metric.tendsto_atTop]
    intro ε hε
    set M : ℕ := Finset.univ.sup y + 1
    have hpow : Tendsto (fun N : ℕ => (2 : ℝ) ^ (∑ j : Fin k, y j) * (1 / 2 : ℝ) ^ N)
        atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ((2 : ℝ) ^ (∑ j : Fin k, y j))
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hpow (ε / 3) (by positivity)
    set N : ℕ := max M N₀
    have hN_pos : 0 < N := lt_of_lt_of_le (Nat.succ_pos _) (le_max_left M N₀)
    have hyN : ∀ j : Fin k, y j < N := fun j =>
      lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ j))) (le_max_left M N₀)
    have herr : ∀ t, ‖rootUnityAvg k N (p t) y - (p t y : ℂ)‖ < ε / 3 := by
      intro t
      refine (norm_rootUnityAvg_sub_le hN_pos (hp_nonneg t) (hp_sum t) hyN).trans_lt ?_
      have hd := hN₀ N (le_max_right M N₀)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
      exact hd
    have herr_inf : ‖rootUnityAvg k N pInf y - (pInf y : ℂ)‖ < ε / 3 := by
      refine (norm_rootUnityAvg_sub_le hN_pos hpInf_nonneg hpInf_hasSum hyN).trans_lt ?_
      have hd := hN₀ N (le_max_right M N₀)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
      exact hd
    have havg_tendsto : Tendsto (fun t => rootUnityAvg k N (p t) y) atTop
        (𝓝 (rootUnityAvg k N pInf y)) := by
      refine tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun m _ => ?_)
      refine tendsto_const_nhds.mul (hL _ fun j => ?_)
      rw [norm_mul, norm_pow, norm_rootUnity, one_pow, mul_one]
      norm_num
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp havg_tendsto (ε / 3) (by positivity)
    refine ⟨T, fun t ht => ?_⟩
    rw [Real.dist_eq, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub]
    have htd : ‖rootUnityAvg k N (p t) y - rootUnityAvg k N pInf y‖ < ε / 3 := by
      simpa [dist_eq_norm] using hT t ht
    calc
      ‖(p t y : ℂ) - (pInf y : ℂ)‖
        = ‖((p t y : ℂ) - rootUnityAvg k N (p t) y) +
            (rootUnityAvg k N (p t) y - rootUnityAvg k N pInf y) +
            (rootUnityAvg k N pInf y - (pInf y : ℂ))‖ := by congr 1; ring
      _ ≤ ‖(p t y : ℂ) - rootUnityAvg k N (p t) y‖ +
            ‖rootUnityAvg k N (p t) y - rootUnityAvg k N pInf y‖ +
            ‖rootUnityAvg k N pInf y - (pInf y : ℂ)‖ := by grw [norm_add_le, norm_add_le]
      _ < ε / 3 + ε / 3 + ε / 3 := by
          rw [norm_sub_rev (p t y : ℂ)]
          exact add_lt_add (add_lt_add (herr t) htd) herr_inf
      _ = ε := by ring
  exact ⟨hp_tendsto,
    tendsto_tv_of_tendsto_pmf hp_nonneg hp_sum hpInf_nonneg hpInf_hasSum hp_tendsto⟩

/-- Tightness plus coordinatewise convergence of PMFs on `Fin k → ℕ` yields a limiting PMF,
total-variation convergence, and uniform/pointwise convergence of complex joint PGFs on the
closed unit polydisk. -/
theorem hasSum_one_and_tv_of_tight {k : ℕ} {p : ℕ → (Fin k → ℕ) → ℝ}
    {pInf : (Fin k → ℕ) → ℝ} (hp_nonneg : ∀ t y, 0 ≤ p t y) (hp_sum : ∀ t, HasSum (p t) 1)
    (hpInf_nonneg : ∀ y, 0 ≤ pInf y)
    (hp_tendsto : ∀ y, Tendsto (fun t => p t y) atTop (𝓝 (pInf y)))
    (htight : ∀ ε > 0, ∃ R : ℕ, ∀ t, 1 - ε ≤ ∑ y ∈ coordBox k R, p t y) :
    HasSum pInf 1 ∧
      Tendsto (fun t => ∑' y, |p t y - pInf y|) atTop (𝓝 0) ∧
      (∀ z : Fin k → ℂ, (∀ j, ‖z j‖ ≤ 1) →
        Tendsto (fun t => complexJointPGF k (p t) z) atTop (𝓝 (complexJointPGF k pInf z))) := by
  have hpInf_sum : Summable pInf := by
    refine summable_of_sum_le (c := 1) hpInf_nonneg fun F => ?_
    have hF_le : ∀ t, ∑ y ∈ F, p t y ≤ 1 := fun t =>
      (hp_sum t).tsum_eq ▸ (hp_sum t).summable.sum_le_tsum F (fun y _ => hp_nonneg t y)
    exact le_of_tendsto_of_tendsto' (tendsto_finsetSum F fun y _ => hp_tendsto y)
      tendsto_const_nhds hF_le
  have htsum_le : ∑' y, pInf y ≤ 1 := by
    refine hpInf_sum.tsum_le_of_sum_le fun F => ?_
    have hF_le : ∀ t, ∑ y ∈ F, p t y ≤ 1 := fun t =>
      (hp_sum t).tsum_eq ▸ (hp_sum t).summable.sum_le_tsum F (fun y _ => hp_nonneg t y)
    exact le_of_tendsto_of_tendsto' (tendsto_finsetSum F fun y _ => hp_tendsto y)
      tendsto_const_nhds hF_le
  have htsum_ge : 1 ≤ ∑' y, pInf y := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨R, hR⟩ := htight ε hε
    have hbox_ge : 1 - ε ≤ ∑ y ∈ coordBox k R, pInf y :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds
        (tendsto_finsetSum (coordBox k R) fun y _ => hp_tendsto y) hR
    have hbox_le : ∑ y ∈ coordBox k R, pInf y ≤ ∑' y, pInf y :=
      hpInf_sum.sum_le_tsum (coordBox k R) (fun y _ => hpInf_nonneg y)
    linarith
  have hpInf_hasSum : HasSum pInf 1 :=
    (le_antisymm htsum_le htsum_ge) ▸ hpInf_sum.hasSum
  have htv : Tendsto (fun t => ∑' y, |p t y - pInf y|) atTop (𝓝 0) :=
    tendsto_tv_of_tendsto_pmf hp_nonneg hp_sum hpInf_nonneg hpInf_hasSum hp_tendsto
  refine ⟨hpInf_hasSum, htv, fun z hz => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp htv ε hε
  refine ⟨T, fun t ht => ?_⟩
  rw [dist_eq_norm, complexJointPGF_def, complexJointPGF_def]
  have hsum_t := summable_complexJointPGF (hp_nonneg t) (hp_sum t).summable hz
  have hsum_inf := summable_complexJointPGF hpInf_nonneg hpInf_hasSum.summable hz
  rw [← hsum_t.tsum_sub hsum_inf]
  have hterm_norm : ∀ y,
      ‖(p t y : ℂ) * (∏ j : Fin k, z j ^ y j) - (pInf y : ℂ) * (∏ j : Fin k, z j ^ y j)‖ ≤
      |p t y - pInf y| := by
    intro y
    have hfac : (p t y : ℂ) * (∏ j : Fin k, z j ^ y j) -
        (pInf y : ℂ) * (∏ j : Fin k, z j ^ y j) =
        ((p t y - pInf y : ℝ) : ℂ) * ∏ j : Fin k, z j ^ y j := by
      push_cast
      ring
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod]
    have hprod1 : ∏ j : Fin k, ‖z j ^ y j‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => norm_nonneg _) fun j _ => by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (hz j)
    exact mul_le_of_le_one_right (abs_nonneg _) hprod1
  have habs_sum : Summable (fun y => |p t y - pInf y|) :=
    ((hp_sum t).summable.sub hpInf_sum).abs
  have hnorm_sum : Summable (fun y =>
      ‖(p t y : ℂ) * (∏ j : Fin k, z j ^ y j) - (pInf y : ℂ) * (∏ j : Fin k, z j ^ y j)‖) :=
    habs_sum.of_norm_bounded fun y => by rw [norm_norm]; exact hterm_norm y
  have hle_tv :
      ‖∑' y : Fin k → ℕ,
        ((p t y : ℂ) * (∏ j : Fin k, z j ^ y j) - (pInf y : ℂ) * (∏ j : Fin k, z j ^ y j))‖ ≤
      ∑' y, |p t y - pInf y| :=
    (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_tsum hterm_norm habs_sum)
  have htv_lt : ∑' y, |p t y - pInf y| < ε := by
    have hd := hT t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun y => abs_nonneg _)] at hd
    exact hd
  exact hle_tv.trans_lt htv_lt

/-- If a sequence of PMFs on `Fin k → ℕ` has complex joint PGFs converging pointwise on
`{z | ∀ j, ‖z j‖ = 1 / 2}` to `L z` and satisfies a uniform first-moment bound, then `p t`
converges pointwise and in total variation to a PMF `pInf` whose complex joint PGF equals `L`. -/
theorem tendsto_pmf_and_tv_of_tendsto_complexJointPGF {k : ℕ} {p : ℕ → (Fin k → ℕ) → ℝ}
    (hp_nonneg : ∀ t y, 0 ≤ p t y) (hp_sum : ∀ t, HasSum (p t) 1)
    (hp_mom : ∀ t j, Summable (fun y => p t y * (y j : ℝ)))
    {L : (Fin k → ℂ) → ℂ}
    (hL : ∀ z : Fin k → ℂ, (∀ j, ‖z j‖ = 1 / 2) →
      Tendsto (fun t => complexJointPGF k (p t) z) atTop (𝓝 (L z)))
    (hM : ∃ M : ℝ, ∀ t j, (∑' y, p t y * (y j : ℝ)) ≤ M) :
    ∃ pInf : (Fin k → ℕ) → ℝ,
      (∀ y, 0 ≤ pInf y) ∧ HasSum pInf 1 ∧
      (∀ y, Tendsto (fun t => p t y) atTop (𝓝 (pInf y))) ∧
      Tendsto (fun t => ∑' y, |p t y - pInf y|) atTop (𝓝 0) ∧
      (∀ z : Fin k → ℂ, (∀ j, ‖z j‖ = 1 / 2) → complexJointPGF k pInf z = L z) := by
  obtain ⟨pInf, hpInf_nonneg, hp_tendsto⟩ := tendsto_of_tendsto_complexJointPGF hp_nonneg hp_sum hL
  obtain ⟨M, hM⟩ := hM
  set M' : ℝ := max M 0
  have hM'0 : 0 ≤ M' := le_max_right M 0
  have hM' : ∀ t j, (∑' y, p t y * (y j : ℝ)) ≤ M' :=
    fun t j => (hM t j).trans (le_max_left M 0)
  have htight : ∀ ε > 0, ∃ R : ℕ, ∀ t, 1 - ε ≤ ∑ y ∈ coordBox k R, p t y := by
    intro ε hε
    refine ⟨Nat.ceil (2 * (k : ℝ) * M' / ε) + 1, fun t => ?_⟩
    set R : ℕ := Nat.ceil (2 * (k : ℝ) * M' / ε) + 1
    have hR_pos : (0 : ℝ) < R := by positivity
    let g : (Fin k → ℕ) → ℝ := fun y => if y ∈ coordBox k R then p t y else 0
    let h : (Fin k → ℕ) → ℝ := fun y => if y ∈ coordBox k R then 0 else p t y
    have hg_sum : Summable g :=
      summable_of_ne_finset_zero (s := coordBox k R) fun y hy => ite_eq_right hy
    have hg_tsum : ∑' y, g y = ∑ y ∈ coordBox k R, p t y := by
      rw [tsum_eq_sum (s := coordBox k R) (fun y hy => ite_eq_right hy)]
      exact Finset.sum_congr rfl fun y hy => ite_eq_left hy
    have hh_sum : Summable h := by
      have hh_eq : h = fun y => p t y - g y := by
        ext y
        dsimp [g, h]
        split_ifs <;> ring
      rw [hh_eq]
      exact (hp_sum t).summable.sub hg_sum
    have hsplit : ∑ y ∈ coordBox k R, p t y + ∑' y, h y = 1 := by
      rw [← hg_tsum, ← hg_sum.tsum_add hh_sum]
      have hgh : (fun y => g y + h y) = p t := by
        ext y
        dsimp [g, h]
        split_ifs <;> ring
      rw [hgh, (hp_sum t).tsum_eq]
    have hcoord_sum : Summable (fun y : Fin k → ℕ => ∑ j : Fin k, p t y * (y j : ℝ) / R) :=
      summable_sum fun j _ => (hp_mom t j).div_const R
    have hle_pw : ∀ y : Fin k → ℕ, h y ≤ ∑ j : Fin k, p t y * (y j : ℝ) / R := by
      intro y
      dsimp [h]
      split_ifs with hy
      · exact Finset.sum_nonneg fun j _ =>
          div_nonneg (mul_nonneg (hp_nonneg t y) (Nat.cast_nonneg _)) hR_pos.le
      · rw [mem_coordBox] at hy
        push Not at hy
        obtain ⟨j₀, hj₀⟩ := hy
        have h1_le : (1 : ℝ) ≤ (y j₀ : ℝ) / R :=
          (one_le_div hR_pos).mpr (Nat.cast_le.mpr hj₀)
        have hp_le : p t y ≤ p t y * (y j₀ : ℝ) / R := by
          calc
            p t y = p t y * 1 := (mul_one _).symm
            _ ≤ p t y * ((y j₀ : ℝ) / R) := mul_le_mul_of_nonneg_left h1_le (hp_nonneg t y)
            _ = p t y * (y j₀ : ℝ) / R := by ring
        exact hp_le.trans (Finset.single_le_sum
          (fun j _ => div_nonneg (mul_nonneg (hp_nonneg t y) (Nat.cast_nonneg _)) hR_pos.le)
          (Finset.mem_univ j₀))
    have htail_le : ∑' y, h y ≤ (k : ℝ) * M' / R := by
      calc
        ∑' y, h y ≤ ∑' y, ∑ j : Fin k, p t y * (y j : ℝ) / R :=
          hh_sum.tsum_le_tsum hle_pw hcoord_sum
        _ = ∑ j : Fin k, ∑' y, p t y * (y j : ℝ) / R :=
          Summable.tsum_finsetSum fun j _ => (hp_mom t j).div_const R
        _ = ∑ j : Fin k, (∑' y, p t y * (y j : ℝ)) / R := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp_rw [div_eq_mul_inv, tsum_mul_right]
        _ ≤ ∑ _j : Fin k, M' / R :=
          Finset.sum_le_sum fun j _ => div_le_div_of_nonneg_right (hM' t j) hR_pos.le
        _ = (k : ℝ) * M' / R := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
    have hR_ge : 2 * (k : ℝ) * M' / ε ≤ (R : ℝ) := by
      have h1 : 2 * (k : ℝ) * M' / ε ≤ Nat.ceil (2 * (k : ℝ) * M' / ε) := Nat.le_ceil _
      have h2 : ((Nat.ceil (2 * (k : ℝ) * M' / ε) : ℕ) : ℝ) ≤ (R : ℝ) :=
        Nat.cast_le.mpr (Nat.le_succ _)
      exact h1.trans h2
    have hmul_le : 2 * (k : ℝ) * M' ≤ ε * (R : ℝ) := by
      have := (div_le_iff₀ hε).mp hR_ge
      linarith
    have hkm_nonneg : 0 ≤ (k : ℝ) * M' := mul_nonneg (Nat.cast_nonneg k) hM'0
    have hkm_le : (k : ℝ) * M' / R ≤ ε := (div_le_iff₀ hR_pos).mpr (by linarith)
    linarith
  obtain ⟨hpInf_sum, htv, hpgf⟩ :=
    hasSum_one_and_tv_of_tight hp_nonneg hp_sum hpInf_nonneg hp_tendsto htight
  refine ⟨pInf, hpInf_nonneg, hpInf_sum, hp_tendsto, htv, fun z hz => ?_⟩
  have hz1 : ∀ j, ‖z j‖ ≤ 1 := fun j => (hz j).le.trans (by norm_num)
  exact tendsto_nhds_unique (hpgf z hz1) (hL z hz)

end MultivariateComplexPGF

end ProbabilityTheory

