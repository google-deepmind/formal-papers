module

public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Euclidean $\ell_p$ Quasi-Norms and Gaussian Soft-Thresholding Risk

This module develops the Euclidean $\ell_p$ quasi-norm and truncated quadratic envelopes on
`EuclideanSpace ℝ ι`, together with Johnstone's univariate Gaussian soft-thresholding risk bounds
for $S_\lambda(y) = \max(y - \lambda, 0) - \max(-y - \lambda, 0)$.

## Main declarations

- `EuclideanSpace.lpQuasiNorm`, `EuclideanSpace.lpQuasiBall`: Euclidean $\ell_p$ quasi-norm
  ($p = 0$ support count via `Set.ncard`, $p \ne 0$ $p$-th power sum) and closed $\ell_p$ balls.
- `EuclideanSpace.norm_le_lpQuasiNorm`, `EuclideanSpace.sum_min_sq_le_of_mem_lpQuasiBall`,
  `EuclideanSpace.sSup_sum_min_sq_lpQuasiBall_zero`: $\ell_2 \le \ell_p$ norm monotonicity for
  $0 < p \le 2$ and truncated quadratic envelopes over weak- and hard-sparsity balls.
- `Real.softThreshold_mul`, `ProbabilityTheory.softThresholdGaussianRisk`,
  `ProbabilityTheory.integral_sq_softThreshold_sub_gaussianReal`,
  `ProbabilityTheory.softThresholdGaussianRisk_zero_right_le_exp`,
  `ProbabilityTheory.softThresholdGaussianRisk_le_one_add_sq`,
  `ProbabilityTheory.softThresholdGaussianRisk_le_zero_right_add_sq`,
  `ProbabilityTheory.softThresholdGaussianRisk_le_exp_add_min_add_min`: scale equivariance and
  Johnstone's univariate Gaussian risk bounds for soft thresholding.

## References

* Reese Pathak, Cong Ma, *On the design-dependent suboptimality of the Lasso*, arXiv:2402.00382
  (2024) (source licensed under CC0 1.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal RealInnerProductSpace

/-! ### 1. Euclidean $\ell_p$ quasi-norm and truncated quadratic suprema -/

namespace EuclideanSpace

section LpQuasiNorm

variable {ι : Type*} [Fintype ι]

/-- Euclidean $\ell_p$ quasi-norm on `EuclideanSpace ℝ ι`: for $p = 0$ the cardinality
`{i : ι | x i ≠ 0}.ncard` of the support of `x`, and for $p \ne 0$ the power expression
`(\sum_i |x_i|^p)^{1/p}`. -/
noncomputable def lpQuasiNorm (p : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  if p = 0 then ({i : ι | x i ≠ 0}.ncard : ℝ) else (∑ i : ι, |x i| ^ p) ^ (1 / p)

/-- Definitional unfolding of `EuclideanSpace.lpQuasiNorm`. -/
lemma lpQuasiNorm_def (p : ℝ) (x : EuclideanSpace ℝ ι) :
    lpQuasiNorm p x =
      if p = 0 then ({i : ι | x i ≠ 0}.ncard : ℝ) else (∑ i : ι, |x i| ^ p) ^ (1 / p) := rfl

/-- Closed $\ell_p$ quasi-ball `{x : EuclideanSpace ℝ ι | lpQuasiNorm p x ≤ R}` of radius `R`. -/
def lpQuasiBall (p R : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {x | lpQuasiNorm p x ≤ R}

/-- Definitional unfolding of `EuclideanSpace.lpQuasiBall`. -/
lemma lpQuasiBall_def (p R : ℝ) :
    lpQuasiBall (ι := ι) p R = {x | lpQuasiNorm p x ≤ R} := rfl

/-- Membership characterization for `EuclideanSpace.lpQuasiBall`. -/
@[simp, grind =]
lemma mem_lpQuasiBall {p R : ℝ} {x : EuclideanSpace ℝ ι} :
    x ∈ lpQuasiBall p R ↔ lpQuasiNorm p x ≤ R := Iff.rfl

/-- At $p = 0$, `lpQuasiNorm 0 x` is the support cardinality `{i : ι | x i ≠ 0}.ncard`. -/
@[simp, grind =]
lemma lpQuasiNorm_zero (x : EuclideanSpace ℝ ι) :
    lpQuasiNorm 0 x = ({i : ι | x i ≠ 0}.ncard : ℝ) := by
  rw [lpQuasiNorm_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Under a decidable nonvanishing predicate on coordinates, `lpQuasiNorm 0 x` equals the
cardinality of `Finset.univ.filter (fun i ↦ x i ≠ 0)`. -/
theorem lpQuasiNorm_zero_eq_card_filter (x : EuclideanSpace ℝ ι)
    [DecidablePred fun i : ι ↦ x i ≠ 0] :
    lpQuasiNorm 0 x = ((Finset.univ.filter fun i : ι ↦ x i ≠ 0).card : ℝ) := by
  rw [lpQuasiNorm_zero]
  have hset : {i : ι | x i ≠ 0} = ↑(Finset.univ.filter fun i : ι ↦ x i ≠ 0) := by ext i; simp
  rw [hset, Set.ncard_coe_finset]

/-- For $p \ne 0$, `lpQuasiNorm p x` equals `(\sum_i |x_i|^p)^{1/p}`. -/
@[grind =]
lemma lpQuasiNorm_of_ne_zero {p : ℝ} (hp : p ≠ 0) (x : EuclideanSpace ℝ ι) :
    lpQuasiNorm p x = (∑ i : ι, |x i| ^ p) ^ (1 / p) := by
  rw [lpQuasiNorm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp]

/-- `EuclideanSpace.lpQuasiNorm` is nonnegative for every $p \in \mathbb{R}$ and
$x \in \mathbb{R}^\iota$. -/
@[simp]
theorem lpQuasiNorm_nonneg (p : ℝ) (x : EuclideanSpace ℝ ι) : 0 ≤ lpQuasiNorm p x := by
  rw [lpQuasiNorm_def]
  split_ifs
  · exact Nat.cast_nonneg _
  · exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p) _

/-- For $0 \le p$, the zero vector has $\ell_p$ quasi-norm $0$. -/
theorem lpQuasiNorm_zero_right {p : ℝ} (hp : 0 ≤ p) :
    lpQuasiNorm p (0 : EuclideanSpace ℝ ι) = 0 := by
  rcases hp.eq_or_lt with rfl | hp_pos
  · simp
  · rw [lpQuasiNorm_of_ne_zero hp_pos.ne']
    have hsum : (∑ i : ι, |(0 : EuclideanSpace ℝ ι) i| ^ p) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [Real.zero_rpow hp_pos.ne']
    rw [hsum, Real.zero_rpow (one_div_ne_zero hp_pos.ne')]

/-- For $0 \le p$ and $0 \le R$, the zero vector belongs to `lpQuasiBall p R`. -/
theorem zero_mem_lpQuasiBall {p R : ℝ} (hp : 0 ≤ p) (hR : 0 ≤ R) :
    (0 : EuclideanSpace ℝ ι) ∈ lpQuasiBall (ι := ι) p R := by
  rw [mem_lpQuasiBall, lpQuasiNorm_zero_right hp]
  exact hR

/-- `EuclideanSpace.lpQuasiNorm` is invariant under negation for every $p \in \mathbb{R}$. -/
@[simp, grind =]
theorem lpQuasiNorm_neg (p : ℝ) (x : EuclideanSpace ℝ ι) :
    lpQuasiNorm p (-x) = lpQuasiNorm p x := by
  rw [lpQuasiNorm_def, lpQuasiNorm_def]
  split_ifs
  · congr 2; ext i; simp
  · congr 1
    have hsum : (∑ i : ι, |(-x) i| ^ p) = ∑ i : ι, |x i| ^ p :=
      Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hsum]

/-- Positive homogeneity of `lpQuasiNorm` for $0 < p$:
`lpQuasiNorm p (c • x) = |c| * lpQuasiNorm p x`. -/
theorem lpQuasiNorm_smul {p : ℝ} (hp : 0 < p) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    lpQuasiNorm p (c • x) = |c| * lpQuasiNorm p x := by
  rw [lpQuasiNorm_of_ne_zero hp.ne', lpQuasiNorm_of_ne_zero hp.ne']
  have hsum : (∑ i : ι, |(c • x) i| ^ p) = |c| ^ p * ∑ i : ι, |x i| ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change |c * x i| ^ p = |c| ^ p * |x i| ^ p
    rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (x i))]
  have hnn : 0 ≤ ∑ i : ι, |x i| ^ p :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p) hnn,
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Power-sum characterization of `lpQuasiBall p R` for $0 < p$ and $0 \le R$:
`x ∈ lpQuasiBall p R ↔ ∑ i, |x i| ^ p ≤ R ^ p`. -/
theorem mem_lpQuasiBall_iff_sum_rpow_le {p R : ℝ} (hp : 0 < p) (hR : 0 ≤ R)
    {x : EuclideanSpace ℝ ι} :
    x ∈ lpQuasiBall p R ↔ ∑ i : ι, |x i| ^ p ≤ R ^ p := by
  rw [mem_lpQuasiBall, lpQuasiNorm_of_ne_zero hp.ne']
  have hnn : 0 ≤ ∑ i : ι, |x i| ^ p :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hR_eq : R = (R ^ p) ^ (1 / p) := by
    rw [← Real.rpow_mul hR, mul_one_div_cancel hp.ne', Real.rpow_one]
  conv_lhs => rw [hR_eq]
  exact Real.rpow_le_rpow_iff hnn (Real.rpow_nonneg hR p) (one_div_pos.mpr hp)

/-- Monotonicity of $\ell_p$ quasi-norms relative to the Euclidean $\ell_2$ norm: for
$p \in (0, 2]$ and every $x \in \mathbb{R}^\iota$, `‖x‖ ≤ lpQuasiNorm p x`. -/
theorem norm_le_lpQuasiNorm {p : ℝ} (hp : p ∈ Set.Ioc 0 2) (x : EuclideanSpace ℝ ι) :
    ‖x‖ ≤ lpQuasiNorm p x := by
  obtain ⟨hp0, hp2⟩ := hp
  by_cases hx : x = 0
  · subst hx
    rw [norm_zero, lpQuasiNorm_zero_right hp0.le]
  · have hex : ∃ i₀ : ι, x i₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (PiLp.ext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    set S : ℝ := ∑ i : ι, |x i| ^ p
    have hS_pos : 0 < S :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (abs_pos.mpr hi₀) p)
        (Finset.single_le_sum (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ i₀))
    set L : ℝ := lpQuasiNorm p x
    have hL_def : L = S ^ (1 / p) := lpQuasiNorm_of_ne_zero hp0.ne' x
    have hL_pos : 0 < L := by
      rw [hL_def]
      exact Real.rpow_pos_of_pos hS_pos (1 / p)
    have hLp : L ^ p = S := by
      rw [hL_def, ← Real.rpow_mul hS_pos.le, one_div_mul_cancel hp0.ne', Real.rpow_one]
    have hcoord_le : ∀ i : ι, |x i| ≤ L := fun i ↦ by
      have hi_pow : |x i| ^ p ≤ L ^ p := by
        rw [hLp]
        exact Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) p) (Finset.mem_univ i)
      exact (Real.rpow_le_rpow_iff (abs_nonneg _) hL_pos.le hp0).mp hi_pow
    have hterm : ∀ i : ι, (|x i| / L) ^ 2 ≤ (|x i| / L) ^ p := fun i ↦ by
      by_cases hxi : x i = 0
      · simp [hxi, Real.zero_rpow hp0.ne']
      · have hpos : 0 < |x i| / L := div_pos (abs_pos.mpr hxi) hL_pos
        have hle1 : |x i| / L ≤ 1 := (div_le_one hL_pos).mpr (hcoord_le i)
        simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_ge hpos hle1 hp2
    have hsum_norm : (∑ i : ι, (|x i| / L) ^ 2) ≤ 1 := by
      calc
        (∑ i : ι, (|x i| / L) ^ 2)
            ≤ ∑ i : ι, (|x i| / L) ^ p := Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (∑ i : ι, |x i| ^ p) / L ^ p := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            exact Real.div_rpow (abs_nonneg _) hL_pos.le p
        _ = 1 := by rw [hLp, div_self hS_pos.ne']
    have hnorm_sq : ‖x‖ ^ 2 ≤ L ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hmul := mul_le_mul_of_nonneg_right hsum_norm (sq_nonneg L)
      rw [one_mul, Finset.sum_mul] at hmul
      refine (le_of_eq ?_).trans hmul
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_pow, sq_abs, div_mul_cancel₀ _ (pow_ne_zero 2 hL_pos.ne')]
    exact (sq_le_sq₀ (norm_nonneg x) hL_pos.le).mp hnorm_sq

/-- Truncated quadratic envelope over `lpQuasiBall p R` for $p \in (0, 2]$, $0 < R$, and
$0 < \zeta$: every $x \in B_p(R)$ satisfies `∑ i, min (x i ^ 2) (ζ ^ 2)` is bounded by
`R ^ 2 * min ((ζ / R) ^ 2 * Fintype.card ι) (min ((ζ / R) ^ (2 - p)) 1)`. -/
theorem sum_min_sq_le_of_mem_lpQuasiBall_of_mem_Ioc_two {p R ζ : ℝ} (hp : p ∈ Set.Ioc 0 2)
    (hR : 0 < R) (hζ : 0 < ζ) {x : EuclideanSpace ℝ ι} (hx : x ∈ lpQuasiBall p R) :
    (∑ i : ι, min (x i ^ 2) (ζ ^ 2)) ≤
      R ^ 2 * min ((ζ / R) ^ 2 * Fintype.card ι) (min ((ζ / R) ^ (2 - p)) 1) := by
  obtain ⟨hp0, hp2⟩ := hp
  rw [mul_min_of_nonneg _ _ (sq_nonneg R), mul_min_of_nonneg _ _ (sq_nonneg R)]
  refine le_min ?_ (le_min ?_ ?_)
  · calc
      (∑ i : ι, min (x i ^ 2) (ζ ^ 2))
          ≤ ∑ _i : ι, ζ ^ 2 := Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
      _ = R ^ 2 * ((ζ / R) ^ 2 * Fintype.card ι) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_pow]
          field_simp [hR.ne']
  · have hpt : ∀ i : ι, min (x i ^ 2) (ζ ^ 2) ≤ |x i| ^ p * ζ ^ (2 - p) := fun i ↦ by
      by_cases hxi0 : x i = 0
      · rw [hxi0, sq, mul_zero, min_eq_left (sq_nonneg ζ), abs_zero, Real.zero_rpow hp0.ne',
          zero_mul]
      · rcases le_or_gt |x i| ζ with hle | hgt
        · have hmin : min (x i ^ 2) (ζ ^ 2) = |x i| ^ 2 := by
            rw [← sq_abs (x i)]
            exact min_eq_left (sq_le_sq.mpr (by rwa [abs_abs, abs_of_pos hζ]))
          rw [hmin]
          have hpow : |x i| ^ (2 - p) ≤ ζ ^ (2 - p) :=
            Real.rpow_le_rpow (abs_nonneg _) hle (sub_nonneg.mpr hp2)
          calc
            |x i| ^ 2 = |x i| ^ p * |x i| ^ (2 - p) := by
              rw [← Real.rpow_two, ← Real.rpow_add (abs_pos.mpr hxi0), add_sub_cancel]
            _ ≤ |x i| ^ p * ζ ^ (2 - p) :=
              mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (abs_nonneg _) p)
        · have hmin : min (x i ^ 2) (ζ ^ 2) = ζ ^ 2 := by
            rw [← sq_abs (x i)]
            exact min_eq_right (sq_le_sq.mpr (by rw [abs_of_pos hζ, abs_abs]; exact hgt.le))
          rw [hmin]
          have hpow : ζ ^ p ≤ |x i| ^ p := Real.rpow_le_rpow hζ.le hgt.le hp0.le
          calc
            ζ ^ 2 = ζ ^ p * ζ ^ (2 - p) := by
              rw [← Real.rpow_two, ← Real.rpow_add hζ, add_sub_cancel]
            _ ≤ |x i| ^ p * ζ ^ (2 - p) :=
              mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hζ.le _)
    have hsum_p : ∑ i : ι, |x i| ^ p ≤ R ^ p :=
      (mem_lpQuasiBall_iff_sum_rpow_le hp0 hR.le).mp hx
    calc
      (∑ i : ι, min (x i ^ 2) (ζ ^ 2))
          ≤ ∑ i : ι, |x i| ^ p * ζ ^ (2 - p) := Finset.sum_le_sum fun i _ ↦ hpt i
      _ = (∑ i : ι, |x i| ^ p) * ζ ^ (2 - p) := (Finset.sum_mul _ _ _).symm
      _ ≤ R ^ p * ζ ^ (2 - p) :=
          mul_le_mul_of_nonneg_right hsum_p (Real.rpow_nonneg hζ.le _)
      _ = R ^ 2 * (ζ / R) ^ (2 - p) := by
          rw [Real.div_rpow hζ.le hR.le, mul_div_assoc', ← Real.rpow_two R,
            eq_div_iff (Real.rpow_pos_of_pos hR _).ne', mul_right_comm, ← Real.rpow_add hR,
            add_sub_cancel]
  · have hnorm : ‖x‖ ≤ R := (norm_le_lpQuasiNorm ⟨hp0, hp2⟩ x).trans hx
    calc
      (∑ i : ι, min (x i ^ 2) (ζ ^ 2))
          ≤ ∑ i : ι, x i ^ 2 := Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
      _ = ‖x‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq x).symm
      _ ≤ R ^ 2 := (sq_le_sq₀ (norm_nonneg x) hR.le).mpr hnorm
      _ = R ^ 2 * 1 := (mul_one _).symm

/-- Weak-sparsity ($p \in (0, 1]$) specialization of the truncated quadratic envelope on
`lpQuasiBall p R`. -/
theorem sum_min_sq_le_of_mem_lpQuasiBall {p R ζ : ℝ} (hp : p ∈ Set.Ioc 0 1)
    (hR : 0 < R) (hζ : 0 < ζ) {x : EuclideanSpace ℝ ι} (hx : x ∈ lpQuasiBall p R) :
    (∑ i : ι, min (x i ^ 2) (ζ ^ 2)) ≤
      R ^ 2 * min ((ζ / R) ^ 2 * Fintype.card ι) (min ((ζ / R) ^ (2 - p)) 1) :=
  sum_min_sq_le_of_mem_lpQuasiBall_of_mem_Ioc_two ⟨hp.1, hp.2.trans (by norm_num)⟩ hR hζ hx

/-- Hard-sparsity ($p = 0$) truncated quadratic upper bound: for every $s \in \mathbb{N}$,
$\zeta \in \mathbb{R}$, and $x \in B_0(s)$, `∑ i, min (x i ^ 2) (ζ ^ 2) ≤ ζ ^ 2 * s`. -/
theorem sum_min_sq_le_of_mem_lpQuasiBall_zero {s : ℕ} (ζ : ℝ) {x : EuclideanSpace ℝ ι}
    (hx : x ∈ lpQuasiBall 0 s) :
    (∑ i : ι, min (x i ^ 2) (ζ ^ 2)) ≤ ζ ^ 2 * s := by
  classical
  let S : Finset ι := Finset.univ.filter fun i : ι ↦ x i ≠ 0
  have hcard : (S.card : ℝ) ≤ s := by
    rw [mem_lpQuasiBall, lpQuasiNorm_zero_eq_card_filter] at hx
    exact hx
  have hsub : (∑ i : ι, min (x i ^ 2) (ζ ^ 2)) = ∑ i ∈ S, min (x i ^ 2) (ζ ^ 2) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_
    have hxi : x i = 0 := by simpa [S] using hi
    rw [hxi, sq, mul_zero, min_eq_left (sq_nonneg ζ)]
  rw [hsub]
  calc
    (∑ i ∈ S, min (x i ^ 2) (ζ ^ 2))
        ≤ ∑ _i ∈ S, ζ ^ 2 := Finset.sum_le_sum fun _ _ ↦ min_le_right _ _
    _ = ζ ^ 2 * S.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ζ ^ 2 * s := mul_le_mul_of_nonneg_left hcard (sq_nonneg ζ)

/-- Hard-sparsity attainment: whenever $s \le |\iota|$, there exists $x \in B_0(s)$ attaining
`∑ i, min (x i ^ 2) (ζ ^ 2) = ζ ^ 2 * s`. -/
theorem exists_mem_lpQuasiBall_zero_sum_min_sq_eq {s : ℕ} (hs : s ≤ Fintype.card ι) (ζ : ℝ) :
    ∃ x ∈ lpQuasiBall (ι := ι) 0 s, (∑ i : ι, min (x i ^ 2) (ζ ^ 2)) = ζ ^ 2 * s := by
  classical
  obtain ⟨S, -, hS_card⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (by simpa using hs)
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ if i ∈ S then ζ else 0)
  have hx_mem : x ∈ lpQuasiBall 0 s := by
    rw [mem_lpQuasiBall, lpQuasiNorm_zero_eq_card_filter]
    have hsub : (Finset.univ.filter fun i : ι ↦ x i ≠ 0) ⊆ S := fun i hi ↦ by
      by_contra hiS; exact (Finset.mem_filter.mp hi).2 (by simp [x, hiS])
    exact_mod_cast (Finset.card_le_card hsub).trans_eq hS_card
  refine ⟨x, hx_mem, ?_⟩
  have hsum : (∑ i : ι, min (x i ^ 2) (ζ ^ 2)) = ∑ i ∈ S, ζ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hxi : x i = ζ := by simp [x, hi]
      rw [hxi, min_self]
    · intro i _ hi
      have hxi : x i = 0 := by simp [x, hi]
      rw [hxi, sq, mul_zero, min_eq_left (sq_nonneg ζ)]
  rw [hsum, Finset.sum_const, nsmul_eq_mul, hS_card, mul_comm]

/-- Exact truncated quadratic supremum over the hard-sparsity ball `lpQuasiBall 0 s`: for
$1 \le |\iota|$ and $s \in \{1, \dots, |\iota|\}$,
`sSup ((fun x ↦ ∑ i, min (x i ^ 2) (ζ ^ 2)) '' lpQuasiBall 0 s) = ζ ^ 2 * s`. -/
theorem sSup_sum_min_sq_lpQuasiBall_zero (_hι : 1 ≤ Fintype.card ι) {s : ℕ}
    (hs : s ∈ Finset.Icc 1 (Fintype.card ι)) (ζ : ℝ) :
    sSup ((fun x : EuclideanSpace ℝ ι ↦ ∑ i : ι, min (x i ^ 2) (ζ ^ 2)) '' lpQuasiBall 0 s) =
      ζ ^ 2 * s := by
  obtain ⟨x₀, hx₀, heq⟩ := exists_mem_lpQuasiBall_zero_sum_min_sq_eq (Finset.mem_Icc.mp hs).2 ζ
  refine IsGreatest.csSup_eq ⟨⟨x₀, hx₀, heq⟩, fun _ ⟨x, hx, h⟩ ↦
    h ▸ sum_min_sq_le_of_mem_lpQuasiBall_zero ζ hx⟩

end LpQuasiNorm

end EuclideanSpace

/-! ### 2. Johnstone's univariate Gaussian soft-thresholding risk -/

namespace Real

/-- Nonnegative scale equivariance of scalar soft thresholding: for $0 \le c$ and all
$\lambda, y \in \mathbb{R}$, $S_{c \lambda}(c y) = c S_\lambda(y)$. -/
theorem softThreshold_mul {c : ℝ} (hc : 0 ≤ c) (lam y : ℝ) :
    softThreshold (c * lam) (c * y) = c * softThreshold lam y := by
  rw [softThreshold_def, softThreshold_def]
  have h1 : max (c * y - c * lam) 0 = c * max (y - lam) 0 := by
    rw [show c * y - c * lam = c * (y - lam) by ring, ← mul_zero c, ← mul_max_of_nonneg _ _ hc,
      mul_zero]
  have h2 : max (-(c * y) - c * lam) 0 = c * max (-y - lam) 0 := by
    rw [show -(c * y) - c * lam = c * (-y - lam) by ring, ← mul_zero c,
      ← mul_max_of_nonneg _ _ hc, mul_zero]
  rw [h1, h2, ← mul_sub]

end Real

namespace ProbabilityTheory

section SoftThresholdGaussianRisk

/-- Univariate unit-variance Gaussian squared-error risk
$r_S(\lambda, \mu) = \int (S_\lambda(y) - \mu)^2 \, d\mathcal{N}(\mu, 1)(y)$ of scalar soft
thresholding at threshold `lam` and mean `μ`. -/
noncomputable def softThresholdGaussianRisk (lam μ : ℝ) : ℝ :=
  ∫ y, (Real.softThreshold lam y - μ) ^ 2 ∂gaussianReal μ 1

/-- Definitional unfolding of `ProbabilityTheory.softThresholdGaussianRisk`. -/
lemma softThresholdGaussianRisk_def (lam μ : ℝ) :
    softThresholdGaussianRisk lam μ =
      ∫ y, (Real.softThreshold lam y - μ) ^ 2 ∂gaussianReal μ 1 := rfl

/-- Squared soft-thresholding error $y \mapsto (S_\lambda(y) - c)^2$ is integrable under every
univariate Gaussian measure `gaussianReal m v`. -/
theorem integrable_sq_softThreshold_sub_gaussianReal (lam c m : ℝ) (v : ℝ≥0) :
    Integrable (fun y : ℝ ↦ (Real.softThreshold lam y - c) ^ 2) (gaussianReal m v) := by
  set C : ℝ := 2 * |lam| + |c|
  have hsq : Integrable (fun y : ℝ ↦ y ^ 2) (gaussianReal m v) :=
    (memLp_id_gaussianReal' (μ := m) (v := v) 2 ENNReal.ofNat_ne_top).integrable_sq
  have hdom : Integrable (fun y : ℝ ↦ 8 * y ^ 2 + 2 * C ^ 2) (gaussianReal m v) :=
    (hsq.const_mul 8).add (integrable_const (2 * C ^ 2))
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hst : |Real.softThreshold lam y| ≤ 2 * |y| + 2 * |lam| := by
    rw [Real.softThreshold_def]
    have h1 : |max (y - lam) 0| ≤ |y| + |lam| := by
      rcases le_total 0 (y - lam) with h | h
      · rw [max_eq_left h, abs_of_nonneg h]
        exact (le_abs_self (y - lam)).trans (abs_sub y lam)
      · rw [max_eq_right h, abs_zero]; positivity
    have h2 : |max (-y - lam) 0| ≤ |y| + |lam| := by
      rcases le_total 0 (-y - lam) with h | h
      · rw [max_eq_left h, abs_of_nonneg h]
        have := (le_abs_self (-y - lam)).trans (abs_sub (-y) lam)
        rwa [abs_neg] at this
      · rw [max_eq_right h, abs_zero]; positivity
    linarith [abs_sub (max (y - lam) 0) (max (-y - lam) 0)]
  have habs : |Real.softThreshold lam y - c| ≤ 2 * |y| + C := by
    linarith [abs_sub (Real.softThreshold lam y) c]
  have hC_nn : 0 ≤ C := by positivity
  have hquad : (2 * |y| + C) ^ 2 ≤ 8 * y ^ 2 + 2 * C ^ 2 := by
    have hdiff : 8 * y ^ 2 + 2 * C ^ 2 - (2 * |y| + C) ^ 2 = (2 * |y| - C) ^ 2 := by
      rw [show 8 * y ^ 2 = 8 * |y| ^ 2 by rw [sq_abs]]; ring
    linarith [sq_nonneg (2 * |y| - C)]
  have hsq_le : (Real.softThreshold lam y - c) ^ 2 ≤ (2 * |y| + C) ^ 2 := by
    rw [← sq_abs (Real.softThreshold lam y - c)]
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr habs
  exact hsq_le.trans hquad

/-- Location-shift representation of `softThresholdGaussianRisk` against the standard normal law
`gaussianReal 0 1`. -/
theorem softThresholdGaussianRisk_eq_integral_zero_one (lam μ : ℝ) :
    softThresholdGaussianRisk lam μ =
      ∫ z, (Real.softThreshold lam (μ + z) - μ) ^ 2 ∂gaussianReal 0 1 := by
  have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ μ + z) = gaussianReal μ 1 := by
    simpa using gaussianReal_map_const_add (μ := 0) (v := 1) μ
  rw [softThresholdGaussianRisk_def, ← hmap, integral_map (by fun_prop) (by fun_prop)]

/-- `ProbabilityTheory.softThresholdGaussianRisk` is nonnegative everywhere. -/
theorem softThresholdGaussianRisk_nonneg (lam μ : ℝ) :
    0 ≤ softThresholdGaussianRisk lam μ :=
  integral_nonneg fun _ ↦ sq_nonneg _

/-- Reflection symmetry in the mean:
`softThresholdGaussianRisk lam (-μ) = softThresholdGaussianRisk lam μ`. -/
@[simp, grind =]
theorem softThresholdGaussianRisk_neg_right (lam μ : ℝ) :
    softThresholdGaussianRisk lam (-μ) = softThresholdGaussianRisk lam μ := by
  rw [softThresholdGaussianRisk_eq_integral_zero_one,
    softThresholdGaussianRisk_eq_integral_zero_one]
  have hsym : (gaussianReal 0 1).map (fun z : ℝ ↦ -z) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  conv_lhs => rw [← hsym]
  rw [integral_map (by fun_prop) (by fun_prop)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [show -μ + -z = -(μ + z) by ring, Real.softThreshold_neg]; ring

/-- At zero threshold $\lambda = 0$, soft thresholding reduces to the identity estimator $y$ and
has exact unit Gaussian risk `softThresholdGaussianRisk 0 μ = 1`. -/
@[simp, grind =]
theorem softThresholdGaussianRisk_zero_left (μ : ℝ) :
    softThresholdGaussianRisk 0 μ = 1 := by
  rw [softThresholdGaussianRisk_eq_integral_zero_one]
  have hcongr : (fun z : ℝ ↦ (Real.softThreshold 0 (μ + z) - μ) ^ 2) = fun z ↦ z ^ 2 := by
    ext z; rw [Real.softThreshold_zero_left]; ring
  rw [hcongr, TauCeti.Probability.integral_sq_gaussianReal 0 1]; norm_num

/-- General-variance Gaussian scale equivariance: for `v : ℝ≥0` with `0 < (v : ℝ)`,
`∫ y, (Real.softThreshold η y - μ) ^ 2 ∂gaussianReal μ v` equals
`(v : ℝ) * softThresholdGaussianRisk (η / Real.sqrt v) (μ / Real.sqrt v)`. -/
theorem integral_sq_softThreshold_sub_gaussianReal {v : ℝ≥0} (hv : 0 < (v : ℝ)) (η μ : ℝ) :
    (∫ y, (Real.softThreshold η y - μ) ^ 2 ∂gaussianReal μ v) =
      (v : ℝ) * softThresholdGaussianRisk (η / Real.sqrt v) (μ / Real.sqrt v) := by
  set σ : ℝ := Real.sqrt v
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hv
  have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ μ + σ * z) = gaussianReal μ v := by
    rw [TauCeti.Probability.gaussianReal_map_const_add_const_mul]
    congr 1
    · ring
    · apply NNReal.coe_injective
      simp [σ, Real.sq_sqrt hv.le]
  rw [← hmap, integral_map (by fun_prop) (by fun_prop),
    softThresholdGaussianRisk_eq_integral_zero_one, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  have hscale : Real.softThreshold η (μ + σ * z) - μ =
      σ * (Real.softThreshold (η / σ) (μ / σ + z) - μ / σ) := by
    have h1 : η = σ * (η / σ) := (mul_div_cancel₀ η hσ_pos.ne').symm
    have h2 : μ + σ * z = σ * (μ / σ + z) := by field_simp [hσ_pos.ne']
    conv_lhs => rw [h1, h2]
    rw [Real.softThreshold_mul hσ_pos.le, mul_sub, mul_div_cancel₀ μ hσ_pos.ne']
  rw [hscale, mul_pow, Real.sq_sqrt hv.le]

/-- Null-signal Gaussian risk bound: for $0 \le \lambda$,
`softThresholdGaussianRisk lam 0 ≤ Real.exp (-lam ^ 2 / 2)`. -/
theorem softThresholdGaussianRisk_zero_right_le_exp {lam : ℝ} (hlam : 0 ≤ lam) :
    softThresholdGaussianRisk lam 0 ≤ Real.exp (-lam ^ 2 / 2) := by
  let g : ℝ → ℝ := fun u ↦ gaussianPDFReal 0 1 u * (Real.softThreshold lam u) ^ 2
  have hg_int : Integrable g volume := by
    have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero
      (g := fun u ↦ (Real.softThreshold lam u - 0) ^ 2)).mp
      (integrable_sq_softThreshold_sub_gaussianReal lam 0 0 1)
    simpa [g, smul_eq_mul] using h
  let g0 : ℝ → ℝ := fun t ↦ gaussianPDFReal 0 1 t * t ^ 2
  have hg0_int : Integrable g0 volume := by
    have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      (μ := 0) (v := 1) one_ne_zero
      (g := fun t ↦ (Real.softThreshold 0 t - 0) ^ 2)).mp
      (integrable_sq_softThreshold_sub_gaussianReal 0 0 0 1)
    simpa [g0, smul_eq_mul] using h
  have hrisk : softThresholdGaussianRisk lam 0 = ∫ u, g u := by
    rw [softThresholdGaussianRisk_def, integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp [g, smul_eq_mul]
  have hrisk0 : ∫ t, g0 t = 1 := by
    have h : softThresholdGaussianRisk 0 0 = ∫ t, g0 t := by
      rw [softThresholdGaussianRisk_def, integral_gaussianReal_eq_integral_smul one_ne_zero]
      simp [g0, smul_eq_mul]
    linarith [softThresholdGaussianRisk_zero_left 0]
  have heven : ∫ u, g u = 2 * ∫ u in Ioi 0, g u := by
    have habs : (fun u : ℝ ↦ g |u|) = g := by
      ext u
      simp only [g]
      have hpdf : gaussianPDFReal 0 1 |u| = gaussianPDFReal 0 1 u := by
        rcases le_total 0 u with hu | hu
        · rw [abs_of_nonneg hu]
        · rw [abs_of_nonpos hu, TauCeti.Probability.gaussianPDFReal_zero_neg]
      have hst : (Real.softThreshold lam |u|) ^ 2 = (Real.softThreshold lam u) ^ 2 := by
        rcases le_total 0 u with hu | hu
        · rw [abs_of_nonneg hu]
        · rw [abs_of_nonpos hu, Real.softThreshold_neg, neg_sq]
      rw [hpdf, hst]
    rw [← habs, integral_comp_abs (f := g), habs]
  have heven0 : ∫ t, g0 t = 2 * ∫ t in Ioi 0, g0 t := by
    have habs0 : (fun t : ℝ ↦ g0 |t|) = g0 := by
      ext t
      simp only [g0, sq_abs]
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]
      · rw [abs_of_nonpos ht, TauCeti.Probability.gaussianPDFReal_zero_neg]
    rw [← habs0, integral_comp_abs (f := g0), habs0]
  have hind_eq : (∫ u in Ioi 0, g u) = ∫ u, (Ioi lam).indicator g u := by
    rw [← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
    by_cases h1 : lam < u
    · have h0 : 0 < u := lt_of_le_of_lt hlam h1
      simp [Ioi, h0, h1]
    · by_cases h0 : 0 < u
      · have habs : |u| ≤ lam := by
          rw [abs_of_pos h0]
          exact not_lt.mp h1
        simp [Ioi, h0, h1, g, Real.softThreshold_of_abs_le habs]
      · simp [Ioi, h0, h1]
  have hshift : (∫ u, (Ioi lam).indicator g u) =
      ∫ t in Ioi 0, gaussianPDFReal 0 1 (t + lam) * t ^ 2 := by
    rw [← integral_add_right_eq_self (fun u ↦ (Ioi lam).indicator g u) lam,
      ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases ht : 0 < t
    · have ht_lam : lam < t + lam := by linarith
      simp only [mem_Ioi, ht, ht_lam, indicator_of_mem, g]
      rw [Real.softThreshold_of_ge hlam ht_lam.le, add_sub_cancel_right]
    · have ht_lam : ¬ (lam < t + lam) := by linarith
      simp [mem_Ioi, ht, ht_lam]
  have hbound : (∫ t in Ioi 0, gaussianPDFReal 0 1 (t + lam) * t ^ 2) ≤
      Real.exp (-lam ^ 2 / 2) * ∫ t in Ioi 0, g0 t := by
    rw [← integral_const_mul]
    have hshift_int : IntegrableOn (fun t ↦ gaussianPDFReal 0 1 (t + lam) * t ^ 2) (Ioi 0) := by
      rw [← integrable_indicator_iff measurableSet_Ioi]
      have hfun : (Ioi 0).indicator (fun t ↦ gaussianPDFReal 0 1 (t + lam) * t ^ 2) =
          fun t ↦ (Ioi lam).indicator g (t + lam) := by
        ext t
        by_cases ht : 0 < t
        · have ht_lam : lam < t + lam := by linarith
          simp only [mem_Ioi, ht, ht_lam, indicator_of_mem, g]
          rw [Real.softThreshold_of_ge hlam ht_lam.le, add_sub_cancel_right]
        · have ht_lam : ¬ (lam < t + lam) := by linarith
          simp [mem_Ioi, ht, ht_lam]
      rw [hfun]
      exact (hg_int.indicator measurableSet_Ioi).comp_add_right lam
    refine setIntegral_mono_on hshift_int (hg0_int.integrableOn.const_mul _) measurableSet_Ioi
      fun t ht ↦ ?_
    rw [mem_Ioi] at ht
    simp only [g0, TauCeti.Probability.gaussianPDFReal_zero_one]
    have hexp : Real.exp (-((t + lam) ^ 2 / 2)) ≤
        Real.exp (-lam ^ 2 / 2) * Real.exp (-(t ^ 2 / 2)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hc : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * t ^ 2 := by positivity
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((t + lam) ^ 2 / 2)) * t ^ 2
          = ((Real.sqrt (2 * Real.pi))⁻¹ * t ^ 2) * Real.exp (-((t + lam) ^ 2 / 2)) := by ring
      _ ≤ ((Real.sqrt (2 * Real.pi))⁻¹ * t ^ 2) *
            (Real.exp (-lam ^ 2 / 2) * Real.exp (-(t ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left hexp hc
      _ = Real.exp (-lam ^ 2 / 2) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)) * t ^ 2) := by ring
  calc
    softThresholdGaussianRisk lam 0
        = 2 * ∫ t in Ioi 0, gaussianPDFReal 0 1 (t + lam) * t ^ 2 := by
          rw [hrisk, heven, hind_eq, hshift]
    _ ≤ 2 * (Real.exp (-lam ^ 2 / 2) * ∫ t in Ioi 0, g0 t) := by gcongr
    _ = Real.exp (-lam ^ 2 / 2) * (2 * ∫ t in Ioi 0, g0 t) := by ring
    _ = Real.exp (-lam ^ 2 / 2) := by rw [← heven0, hrisk0, mul_one]

/-- Johnstone's uniform risk bound $r_S(\lambda, \mu) \le 1 + \lambda^2$ for $0 \le \lambda$ and
all $\mu \in \mathbb{R}$. -/
theorem softThresholdGaussianRisk_le_one_add_sq {lam : ℝ} (hlam : 0 ≤ lam) (μ : ℝ) :
    softThresholdGaussianRisk lam μ ≤ 1 + lam ^ 2 := by
  have hf1 : Integrable (fun z : ℝ ↦ (Real.softThreshold lam (μ + z) - μ) ^ 2)
      (gaussianReal 0 1) := by
    have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ μ + z) = gaussianReal μ 1 := by
      simpa using gaussianReal_map_const_add (μ := 0) (v := 1) μ
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mp
      (hmap.symm ▸ integrable_sq_softThreshold_sub_gaussianReal lam μ μ 1)
  have hf2 : Integrable (fun z : ℝ ↦ (Real.softThreshold lam (μ - z) - μ) ^ 2)
      (gaussianReal 0 1) := by
    have hmap2 : (gaussianReal 0 1).map (fun z : ℝ ↦ μ - z) = gaussianReal μ 1 := by
      have hsym : (gaussianReal 0 1).map (fun z : ℝ ↦ -z) = gaussianReal 0 1 := by
        simpa using gaussianReal_map_neg (μ := 0) (v := 1)
      have hcomp : (fun z : ℝ ↦ μ - z) = (fun z : ℝ ↦ μ + z) ∘ (fun z : ℝ ↦ -z) :=
        funext fun z ↦ by simp [sub_eq_add_neg]
      rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hsym]
      simpa using gaussianReal_map_const_add (μ := 0) (v := 1) μ
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mp
      (hmap2.symm ▸ integrable_sq_softThreshold_sub_gaussianReal lam μ μ 1)
  have heq_neg : (∫ z, (Real.softThreshold lam (μ - z) - μ) ^ 2 ∂gaussianReal 0 1) =
      softThresholdGaussianRisk lam μ := by
    have hsym : (gaussianReal 0 1).map (fun z : ℝ ↦ -z) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    rw [softThresholdGaussianRisk_eq_integral_zero_one]
    conv_rhs => rw [← hsym]
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp [sub_eq_add_neg]
  have hpt : ∀ z : ℝ,
      (Real.softThreshold lam (μ + z) - μ) ^ 2 + (Real.softThreshold lam (μ - z) - μ) ^ 2 ≤
        2 * z ^ 2 + 2 * lam ^ 2 := fun z ↦ by
    set r : ℝ → ℝ := fun x ↦ x - Real.softThreshold lam x
    have hr_sq : ∀ x : ℝ, (r x) ^ 2 ≤ lam ^ 2 := fun x ↦ by
      have habs : |r x| ≤ lam := by
        simpa only [r, abs_sub_comm] using Real.abs_softThreshold_sub_self_le hlam x
      exact (sq_le_sq.mpr (habs.trans_eq (abs_of_nonneg hlam).symm))
    have hcross : 0 ≤ z * (r (μ + z) - r (μ - z)) := by
      rcases le_total 0 z with hz | hz
      · exact mul_nonneg hz
          (sub_nonneg.mpr (Real.monotone_sub_softThreshold hlam (by linarith)))
      · exact mul_nonneg_of_nonpos_of_nonpos hz
          (sub_nonpos.mpr (Real.monotone_sub_softThreshold hlam (by linarith)))
    have hid :
        (Real.softThreshold lam (μ + z) - μ) ^ 2 + (Real.softThreshold lam (μ - z) - μ) ^ 2 =
          2 * z ^ 2 + (r (μ + z)) ^ 2 + (r (μ - z)) ^ 2 - 2 * (z * (r (μ + z) - r (μ - z))) := by
      dsimp only [r]; ring
    linarith [hr_sq (μ + z), hr_sq (μ - z)]
  have hint_sq : Integrable (fun z : ℝ ↦ 2 * z ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).integrable_sq.const_mul 2
  have hint_le :
      (∫ z, (Real.softThreshold lam (μ + z) - μ) ^ 2 +
          (Real.softThreshold lam (μ - z) - μ) ^ 2 ∂gaussianReal 0 1) ≤
        ∫ z, 2 * z ^ 2 + 2 * lam ^ 2 ∂gaussianReal 0 1 :=
    integral_mono (hf1.add hf2) (hint_sq.add (integrable_const _)) hpt
  have hrhs : (∫ z, 2 * z ^ 2 + 2 * lam ^ 2 ∂gaussianReal 0 1) = 2 + 2 * lam ^ 2 := by
    rw [integral_add hint_sq (integrable_const _), integral_const_mul,
      TauCeti.Probability.integral_sq_gaussianReal 0 1, integral_const, probReal_univ, one_smul]
    norm_num
  rw [integral_add hf1 hf2, ← softThresholdGaussianRisk_eq_integral_zero_one, heq_neg, hrhs]
    at hint_le
  linarith

/-- Johnstone's near-zero signal risk bound
$r_S(\lambda, \mu) \le r_S(\lambda, 0) + \mu^2$ for $0 \le \lambda$ and all $\mu \in \mathbb{R}$. -/
theorem softThresholdGaussianRisk_le_zero_right_add_sq {lam : ℝ} (hlam : 0 ≤ lam) (μ : ℝ) :
    softThresholdGaussianRisk lam μ ≤ softThresholdGaussianRisk lam 0 + μ ^ 2 := by
  have hnonneg_pt : ∀ t z : ℝ, 0 ≤ t →
      (Real.softThreshold lam (t + z) - t) ^ 2 ≤ (Real.softThreshold lam z) ^ 2 + t ^ 2 := by
    intro t z ht
    rcases le_or_gt (t + z) (-lam) with hlow | hgt_low
    · have hz_low : z ≤ -lam := by linarith
      rw [Real.softThreshold_of_le_neg hlam hlow, Real.softThreshold_of_le_neg hlam hz_low]
      have hsimp : (t + z + lam - t) ^ 2 = (z + lam) ^ 2 := by ring
      linarith [sq_nonneg t]
    · rcases le_or_gt (t + z) lam with hmid | hhigh
      · have habs : |t + z| ≤ lam := abs_le.mpr ⟨hgt_low.le, hmid⟩
        rw [Real.softThreshold_of_abs_le habs, zero_sub, neg_sq]
        linarith [sq_nonneg (Real.softThreshold lam z)]
      · rw [Real.softThreshold_of_ge hlam hhigh.le]
        have hsimp : (t + z - lam - t) ^ 2 = (z - lam) ^ 2 := by ring
        rw [hsimp]
        rcases le_or_gt lam z with hz_ge | hz_lt
        · rw [Real.softThreshold_of_ge hlam hz_ge]
          linarith [sq_nonneg t]
        · have hle_t : lam - z ≤ t := by linarith
          have h0_le : 0 ≤ lam - z := by linarith
          have hsq : (z - lam) ^ 2 ≤ t ^ 2 := by
            rw [show (z - lam) ^ 2 = (lam - z) ^ 2 by ring]
            exact (sq_le_sq₀ h0_le ht).mpr hle_t
          linarith [sq_nonneg (Real.softThreshold lam z)]
  have hpt : ∀ z : ℝ,
      (Real.softThreshold lam (μ + z) - μ) ^ 2 ≤ (Real.softThreshold lam z) ^ 2 + μ ^ 2 := by
    intro z
    rcases le_total 0 μ with hμ | hμ
    · exact hnonneg_pt μ z hμ
    · have hstep := hnonneg_pt (-μ) (-z) (by linarith)
      have hlhs : (Real.softThreshold lam (-μ + -z) - -μ) ^ 2 =
          (Real.softThreshold lam (μ + z) - μ) ^ 2 := by
        rw [show -μ + -z = -(μ + z) by ring, Real.softThreshold_neg]; ring
      have hrhs : (Real.softThreshold lam (-z)) ^ 2 + (-μ) ^ 2 =
          (Real.softThreshold lam z) ^ 2 + μ ^ 2 := by
        rw [Real.softThreshold_neg, neg_sq, neg_sq]
      linarith
  rw [softThresholdGaussianRisk_eq_integral_zero_one,
    softThresholdGaussianRisk_eq_integral_zero_one]
  have hf : Integrable (fun z : ℝ ↦ (Real.softThreshold lam (μ + z) - μ) ^ 2)
      (gaussianReal 0 1) := by
    have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ μ + z) = gaussianReal μ 1 := by
      simpa using gaussianReal_map_const_add (μ := 0) (v := 1) μ
    exact (integrable_map_measure (by fun_prop) (by fun_prop)).mp
      (hmap.symm ▸ integrable_sq_softThreshold_sub_gaussianReal lam μ μ 1)
  have hf0 : Integrable (fun z : ℝ ↦ (Real.softThreshold lam z) ^ 2) (gaussianReal 0 1) := by
    simpa using integrable_sq_softThreshold_sub_gaussianReal lam 0 0 1
  have hint := integral_mono hf (hf0.add (integrable_const (μ ^ 2))) hpt
  change (∫ z, (Real.softThreshold lam (μ + z) - μ) ^ 2 ∂gaussianReal 0 1) ≤
    ∫ z, (Real.softThreshold lam z) ^ 2 + μ ^ 2 ∂gaussianReal 0 1 at hint
  rw [integral_add hf0 (integrable_const (μ ^ 2)), integral_const, probReal_univ, one_smul] at hint
  simpa using hint

/-- Combined exponential-plus-clipped-quadratic risk bound: for $0 \le \lambda$ and all
$\mu \in \mathbb{R}$,
`softThresholdGaussianRisk lam μ ≤ Real.exp (-lam ^ 2 / 2) + min (μ ^ 2) (1 + lam ^ 2)`. -/
theorem softThresholdGaussianRisk_le_exp_add_min {lam : ℝ} (hlam : 0 ≤ lam) (μ : ℝ) :
    softThresholdGaussianRisk lam μ ≤ Real.exp (-lam ^ 2 / 2) + min (μ ^ 2) (1 + lam ^ 2) := by
  rw [add_min]
  exact le_min (by linarith [softThresholdGaussianRisk_le_zero_right_add_sq hlam μ,
      softThresholdGaussianRisk_zero_right_le_exp hlam])
    (by linarith [softThresholdGaussianRisk_le_one_add_sq hlam μ, Real.exp_pos (-lam ^ 2 / 2)])

/-- Johnstone's three-term oracle risk decomposition: for $0 \le \lambda$ and all
$\mu \in \mathbb{R}$, `softThresholdGaussianRisk lam μ` is at most
`Real.exp (-lam ^ 2 / 2) + min 1 (μ ^ 2) + min (lam ^ 2) (μ ^ 2)`. -/
theorem softThresholdGaussianRisk_le_exp_add_min_add_min {lam : ℝ} (hlam : 0 ≤ lam) (μ : ℝ) :
    softThresholdGaussianRisk lam μ ≤
      Real.exp (-lam ^ 2 / 2) + min 1 (μ ^ 2) + min (lam ^ 2) (μ ^ 2) := by
  have hsplit : min (μ ^ 2) (1 + lam ^ 2) ≤ min 1 (μ ^ 2) + min (lam ^ 2) (μ ^ 2) := by
    rcases le_total (μ ^ 2) 1 with h1 | h1
    · rw [min_eq_right h1]
      linarith [min_le_left (μ ^ 2) (1 + lam ^ 2), le_min (sq_nonneg lam) (sq_nonneg μ)]
    · rw [min_eq_left h1]
      rcases le_total (μ ^ 2) (lam ^ 2) with h2 | h2
      · rw [min_eq_right h2]; linarith [min_le_left (μ ^ 2) (1 + lam ^ 2)]
      · rw [min_eq_left h2]; exact min_le_right _ _
  linarith [softThresholdGaussianRisk_le_exp_add_min hlam μ]

end SoftThresholdGaussianRisk

end ProbabilityTheory
