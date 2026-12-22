module

public import PaperLib.Combinatorics.Analytic.Multivariate.CumulantDaffodil
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Function

import PaperLib.Combinatorics.Analytic.Multivariate.RankPeriodicity
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Cumulant Smoothness, Torus Regularity, and Strict Convexity

Openness and convexity of the logarithmic convergence domain, Boltzmann moment summability,
$C^\infty$ smoothness and cumulant derivative identities up to order three for multivariate
generating series, smoothness and complex directional derivatives on polydisc tori, and positive
definiteness, strict convexity, and global saddle-point optimality on the logarithmic convergence
domain under full support rank.

## Main declarations

- `MvPowerSeries.isOpen_logConvDomain`, `MvPowerSeries.convex_logConvDomain`: openness and
  convexity of `MvPowerSeries.logConvDomain`.
- `MvPowerSeries.summable_boltzmannWeight_mul_sum_pow`,
  `MvPowerSeries.summable_boltzmannWeight_mul_prod_nat`: Boltzmann polynomial moment summability on
  `MvPowerSeries.logConvDomain`.
- `MvPowerSeries.contDiffOn_evalReal_expVec`, `MvPowerSeries.contDiffOn_cumulantGF`,
  `MvPowerSeries.hasFDerivAt_cumulantGF`, `MvPowerSeries.iteratedDeriv_two_cumulantGF_line`,
  `MvPowerSeries.iteratedDeriv_three_cumulantGF_line`: $C^\infty$ smoothness and directional
  cumulant derivatives up to order three on `MvPowerSeries.logConvDomain`.
- `MvPowerSeries.evalRealGrad`, `MvPowerSeries.evalRealGrad_coe_mvPolynomial`,
  `MvPowerSeries.contDiff_evalComplex_torusPoint`,
  `MvPowerSeries.hasDerivAt_evalComplex_exp_mul`: real series gradient, torus smoothness, and
  complex directional derivative on the torus.
- `MvPowerSeries.posDef_cumulantHessian_of_hasFullRank_of_mem_logConvDomain`,
  `MvPowerSeries.strictConvexOn_cumulantGF_of_hasFullRank`,
  `MvPowerSeries.cumulantGF_sub_lt_of_cumulantGrad_eq_of_mem_logConvDomain`: positive definiteness
  of the cumulant Hessian, strict convexity of the cumulant generating function, and global
  saddle-point optimality on `MvPowerSeries.logConvDomain`.

## Formalization notes

None.

## References

* Emma Caizergues, François Durand, Marc Noy, Élie de Panafieu, Vlady Ravelomanana, *Probability
  of a Condorcet Winner for Large Electorates: An Analytic Combinatorics Approach*,
  arXiv:2505.06028 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace MvPowerSeries

/-!
### Section 1: Geometry of `logConvDomain` and Cumulant Derivatives
-/

private lemma exists_radius_pos_of_convergesNear {d : ℕ} {B : MvPowerSeries (Fin d) ℝ}
    {x : Fin d → ℝ} (hx : B.ConvergesNear x) :
    ∃ R : Fin d → ℝ, (∀ j : Fin d, |x j| < R j) ∧ (∀ j : Fin d, 0 < R j) ∧
      B.OnClosedPolydisc R := by
  rw [convergesNear_def] at hx; rcases hx with ⟨R, hlt, hconv⟩
  exact ⟨R, hlt, fun j ↦ (abs_nonneg (x j)).trans_lt (hlt j), hconv⟩

private lemma exists_shift_of_lt {d : ℕ} {x R : Fin d → ℝ}
    (hx : ∀ j, 0 ≤ x j) (hlt : ∀ j, x j < R j) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : Fin d, x j ≤ R j * Real.exp (-δ) := by
  have hR_pos : ∀ j, 0 < R j := fun j ↦ (hx j).trans_lt (hlt j)
  by_cases hd0 : d = 0
  · exact ⟨1, one_pos, fun j ↦ Fin.elim0 (hd0 ▸ j)⟩
  · have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩, by simp⟩
    let s : Finset ℝ := Finset.univ.image (fun j : Fin d ↦ x j / R j)
    have hs : s.Nonempty := hne.image _
    let M : ℝ := s.max' hs
    have hM_lt : M < 1 := (Finset.max'_lt_iff s hs).mpr fun y hy ↦ by
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩; exact (div_lt_one (hR_pos j)).mpr (hlt j)
    have hM_nn : 0 ≤ M := by
      let j₀ : Fin d := ⟨0, Nat.pos_of_ne_zero hd0⟩
      exact le_trans (div_nonneg (hx j₀) (hR_pos j₀).le)
        (Finset.le_max' s _ (Finset.mem_image_of_mem _ (Finset.mem_univ j₀)))
    let r₀ : ℝ := (1 + M) / 2
    have hr₀_pos : 0 < r₀ := by dsimp [r₀]; linarith
    have hr₀_lt : r₀ < 1 := by dsimp [r₀]; linarith
    refine ⟨-Real.log r₀, neg_pos.mpr (Real.log_neg hr₀_pos hr₀_lt), fun j ↦ ?_⟩
    rw [neg_neg, Real.exp_log hr₀_pos, mul_comm]
    have hj : x j / R j ≤ M := Finset.le_max' s _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    exact (div_le_iff₀ (hR_pos j)).mp (hj.trans (by dsimp [r₀]; linarith))

private lemma exists_exp_shift_of_mem_logConvDomain {d : ℕ} {B : MvPowerSeries (Fin d) ℝ}
    {t : Fin d → ℝ} (ht : t ∈ B.logConvDomain) :
    ∃ (R : Fin d → ℝ) (δ : ℝ), 0 < δ ∧ (∀ j, Real.exp (t j + δ) < R j) ∧
      B.OnClosedPolydisc R := by
  rw [mem_logConvDomain_iff] at ht
  rcases exists_radius_pos_of_convergesNear ht with ⟨R, hlt, _, hconv⟩
  have hlt_exp : ∀ j, Real.exp (t j) < R j := fun j ↦ by
    simpa [Real.expVec_apply, abs_of_pos (Real.exp_pos _)] using hlt j
  obtain ⟨δ, hδ_pos, hxR⟩ := exists_shift_of_lt (fun j ↦ (Real.exp_pos (t j)).le) hlt_exp
  refine ⟨R, δ / 2, half_pos hδ_pos, fun j ↦ ?_, hconv⟩
  have hpos_R : 0 < R j := (Real.exp_pos (t j)).trans (hlt_exp j)
  have h1 : Real.exp (t j) * Real.exp (δ / 2) ≤ (R j * Real.exp (-δ)) * Real.exp (δ / 2) :=
    mul_le_mul_of_nonneg_right (hxR j) (Real.exp_pos _).le
  have hexp_lt : Real.exp (-δ + δ / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  calc Real.exp (t j + δ / 2) = Real.exp (t j) * Real.exp (δ / 2) := Real.exp_add _ _
    _ ≤ R j * (Real.exp (-δ) * Real.exp (δ / 2)) := by linarith
    _ = R j * Real.exp (-δ + δ / 2) := by rw [← Real.exp_add]
    _ < R j * 1 := mul_lt_mul_of_pos_left hexp_lt hpos_R
    _ = R j := mul_one _

/-- The logarithmic convergence domain `B.logConvDomain` is open in $\mathbb{R}^d$. -/
theorem isOpen_logConvDomain {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) :
    IsOpen B.logConvDomain := by
  rw [isOpen_iff_mem_nhds]; intro t ht; rw [mem_logConvDomain_iff] at ht
  rcases exists_radius_pos_of_convergesNear ht with ⟨R, hlt, _, hconv⟩
  have hlt_exp : ∀ j : Fin d, Real.exp (t j) < R j := fun j ↦ by
    simpa [Real.expVec_apply, abs_of_pos (Real.exp_pos (t j))] using hlt j
  have hopen : IsOpen (⋂ j : Fin d, {s : Fin d → ℝ | Real.exp (s j) < R j}) :=
    isOpen_iInter_of_finite fun j ↦
      isOpen_lt (Real.continuous_exp.comp (continuous_apply j)) continuous_const
  refine mem_nhds_iff.mpr ⟨_, fun s hs ↦ ?_, hopen, Set.mem_iInter.mpr hlt_exp⟩
  rw [mem_logConvDomain_iff, convergesNear_def]
  exact ⟨R, fun j ↦ by
    simpa [Real.expVec_apply, abs_of_pos (Real.exp_pos (s j))] using Set.mem_iInter.mp hs j, hconv⟩

/-- The logarithmic convergence domain `B.logConvDomain` is convex in $\mathbb{R}^d$. -/
theorem convex_logConvDomain {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) :
    Convex ℝ B.logConvDomain := by
  intro t₁ ht₁ t₂ ht₂ a b ha hb hab; rw [mem_logConvDomain_iff] at ht₁ ht₂ ⊢
  rcases exists_radius_pos_of_convergesNear ht₁ with ⟨R₁, hlt₁, hpos₁, hconv₁⟩
  rcases exists_radius_pos_of_convergesNear ht₂ with ⟨R₂, hlt₂, hpos₂, hconv₂⟩
  let R : Fin d → ℝ := fun j ↦ (R₁ j) ^ a * (R₂ j) ^ b
  have hR_pos : ∀ j : Fin d, 0 < R j :=
    fun j ↦ mul_pos (Real.rpow_pos_of_pos (hpos₁ j) a) (Real.rpow_pos_of_pos (hpos₂ j) b)
  rw [convergesNear_def]; refine ⟨R, fun j ↦ ?_, ?_⟩
  · simp only [Real.expVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      abs_of_pos (Real.exp_pos _)]
    rw [Real.exp_add, mul_comm a (t₁ j), mul_comm b (t₂ j), Real.exp_mul, Real.exp_mul]
    have h1_lt : Real.exp (t₁ j) < R₁ j := by
      simpa [Real.expVec_apply, abs_of_pos (Real.exp_pos _)] using hlt₁ j
    have h2_lt : Real.exp (t₂ j) < R₂ j := by
      simpa [Real.expVec_apply, abs_of_pos (Real.exp_pos _)] using hlt₂ j
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      subst ha0 hb1; simpa [R] using h2_lt
    · have h1_s := Real.rpow_lt_rpow (Real.exp_pos _).le h1_lt (lt_of_le_of_ne ha (Ne.symm ha0))
      have h2 := Real.rpow_le_rpow (Real.exp_pos _).le h2_lt.le hb
      exact (mul_lt_mul_of_pos_right h1_s (Real.rpow_pos_of_pos (Real.exp_pos _) b)).trans_le
        (mul_le_mul_of_nonneg_left h2 (Real.rpow_pos_of_pos (hpos₁ j) a).le)
  · rw [onClosedPolydisc_def] at hconv₁ hconv₂ ⊢
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      ((hconv₁.mul_left a).add (hconv₂.mul_left b))
    have hprod_eq : (∏ j : Fin d, |R j| ^ (n j)) =
        (∏ j : Fin d, (R₁ j) ^ (n j)) ^ a * (∏ j : Fin d, (R₂ j) ^ (n j)) ^ b := by
      rw [← Real.finsetProd_rpow _ _ (fun j _ ↦ pow_nonneg (hpos₁ j).le _),
        ← Real.finsetProd_rpow _ _ (fun j _ ↦ pow_nonneg (hpos₂ j).le _), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [abs_of_pos (hR_pos j)]
      simp only [R, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (hpos₁ j).le,
        ← Real.rpow_mul (hpos₂ j).le, mul_comm a (n j : ℝ), mul_comm b (n j : ℝ)]
    have hP1 : 0 ≤ ∏ j : Fin d, (R₁ j) ^ (n j) :=
      Finset.prod_nonneg fun j _ ↦ pow_nonneg (hpos₁ j).le _
    have hP2 : 0 ≤ ∏ j : Fin d, (R₂ j) ^ (n j) :=
      Finset.prod_nonneg fun j _ ↦ pow_nonneg (hpos₂ j).le _
    have hamgm := Real.geom_mean_le_arith_mean2_weighted ha hb hP1 hP2 hab
    calc |MvPowerSeries.coeff n B| * ∏ j : Fin d, |R j| ^ (n j)
        ≤ |MvPowerSeries.coeff n B| *
            (a * (∏ j : Fin d, (R₁ j) ^ (n j)) + b * (∏ j : Fin d, (R₂ j) ^ (n j))) := by
          rw [hprod_eq]; gcongr
      _ = a * (|MvPowerSeries.coeff n B| * ∏ j : Fin d, |R₁ j| ^ (n j)) +
            b * (|MvPowerSeries.coeff n B| * ∏ j : Fin d, |R₂ j| ^ (n j)) := by
          simp_rw [fun j ↦ abs_of_pos (hpos₁ j), fun j ↦ abs_of_pos (hpos₂ j)]; ring

private lemma summable_abs_coeff_mul_sum_pow_mul_prod {d : ℕ} (B : MvPowerSeries (Fin d) ℝ)
    {x R : Fin d → ℝ} (hx : ∀ j, 0 ≤ x j) (hlt : ∀ j, x j < R j) (hR : B.OnClosedPolydisc R)
    (k : ℕ) :
    Summable (fun n : Fin d →₀ ℕ ↦
      |MvPowerSeries.coeff n B| * (∑ j : Fin d, (n j : ℝ)) ^ k * ∏ j : Fin d, x j ^ (n j)) := by
  rw [onClosedPolydisc_def] at hR
  obtain ⟨δ, hδ_pos, hxR⟩ := exists_shift_of_lt hx hlt
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (mul_nonneg (abs_nonneg _)
      (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) _))
      (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hx j) _)) (fun n ↦ ?_)
    (hR.mul_left ((k.factorial : ℝ) / δ ^ k))
  have h1 : (∏ j : Fin d, x j ^ (n j)) ≤
      (∏ j : Fin d, |R j| ^ (n j)) * Real.exp (-δ * ∑ j : Fin d, (n j : ℝ)) := by
    have hR_nn : ∀ j, 0 ≤ R j := fun j ↦
      nonneg_of_mul_nonneg_left ((hx j).trans (hxR j)) (Real.exp_pos _)
    refine (Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (hx j) _)
      (fun j _ ↦ pow_le_pow_left₀ (hx j) (hxR j) _)).trans_eq ?_
    simp_rw [mul_pow, Finset.prod_mul_distrib, ← Real.exp_natCast_mul, ← Real.exp_sum,
      fun j ↦ abs_of_nonneg (hR_nn j)]
    congr 2; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : (∑ j : Fin d, (n j : ℝ)) ^ k * Real.exp (-δ * ∑ j : Fin d, (n j : ℝ)) ≤
      (k.factorial : ℝ) / δ ^ k := by
    set S : ℝ := ∑ j : Fin d, (n j : ℝ)
    have hS : 0 ≤ δ * S := mul_nonneg hδ_pos.le (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    have hle := (div_le_iff₀ (by positivity : (0 : ℝ) < k.factorial)).mp
      (Real.pow_div_factorial_le_exp (δ * S) hS k)
    rw [mul_pow] at hle; rw [le_div_iff₀ (pow_pos hδ_pos k), neg_mul, Real.exp_neg]
    calc S ^ k * (Real.exp (δ * S))⁻¹ * δ ^ k = (δ ^ k * S ^ k) * (Real.exp (δ * S))⁻¹ := by ring
      _ ≤ (Real.exp (δ * S) * k.factorial) * (Real.exp (δ * S))⁻¹ := by gcongr
      _ = k.factorial := by
          rw [mul_comm (Real.exp _), mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  calc |MvPowerSeries.coeff n B| * (∑ j : Fin d, (n j : ℝ)) ^ k * ∏ j : Fin d, x j ^ (n j)
      ≤ |MvPowerSeries.coeff n B| * (∑ j : Fin d, (n j : ℝ)) ^ k *
          ((∏ j : Fin d, |R j| ^ (n j)) * Real.exp (-δ * ∑ j : Fin d, (n j : ℝ))) := by gcongr
    _ = |MvPowerSeries.coeff n B| * (∏ j : Fin d, |R j| ^ (n j)) *
          ((∑ j : Fin d, (n j : ℝ)) ^ k * Real.exp (-δ * ∑ j : Fin d, (n j : ℝ))) := by ring
    _ ≤ (k.factorial : ℝ) / δ ^ k *
          (|MvPowerSeries.coeff n B| * ∏ j : Fin d, |R j| ^ (n j)) := by
        rw [mul_comm ((k.factorial : ℝ) / δ ^ k)]; gcongr

/-- Moment summability on `MvPowerSeries.logConvDomain`: for any series $B$ with non-negative
coefficients, any $t \in \Psi_B$, and any $k \in \mathbb{N}$, the $k$-th moment of $\sum_j n_j$
against the Boltzmann weight $w_t(n)$ is summable. -/
theorem summable_boltzmannWeight_mul_sum_pow {d : ℕ} {B : MvPowerSeries (Fin d) ℝ}
    [B.HasNonnegCoeffs] {t : Fin d → ℝ} (ht : t ∈ B.logConvDomain) (k : ℕ) :
    Summable (fun n : Fin d →₀ ℕ ↦ B.boltzmannWeight t n * (∑ j : Fin d, (n j : ℝ)) ^ k) := by
  rcases exists_radius_pos_of_convergesNear (mem_logConvDomain_iff.mp ht) with ⟨R, hlt, _, hconv⟩
  refine (summable_abs_coeff_mul_sum_pow_mul_prod B (fun j ↦ (Real.expVec_pos t j).le)
    (fun j ↦ by simpa [Real.expVec_apply, abs_of_pos (Real.exp_pos _)] using hlt j)
    hconv k).congr fun n ↦ ?_
  rw [boltzmannWeight_eq_coeff_mul_prod_exp, abs_of_nonneg (coeff_nonneg_of_hasNonnegCoeffs B n)]
  simp only [Real.expVec_apply]; ring

/-- Polynomial-coordinate moment summability for Boltzmann weights on
`MvPowerSeries.logConvDomain`. -/
theorem summable_boltzmannWeight_mul_prod_nat {d : ℕ} {B : MvPowerSeries (Fin d) ℝ}
    [B.HasNonnegCoeffs] {t : Fin d → ℝ} (ht : t ∈ B.logConvDomain) (p : Fin d →₀ ℕ) :
    Summable (fun n : Fin d →₀ ℕ ↦ B.boltzmannWeight t n * ∏ j : Fin d, (n j : ℝ) ^ (p j)) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by
    rw [boltzmannWeight_def]
    exact mul_nonneg (mul_nonneg (coeff_nonneg_of_hasNonnegCoeffs B _) (Real.exp_pos _).le)
      (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (Nat.cast_nonneg _) _)) (fun n ↦ ?_)
    (summable_boltzmannWeight_mul_sum_pow ht (∑ j : Fin d, p j))
  refine mul_le_mul_of_nonneg_left ?_ (by
    rw [boltzmannWeight_def]
    exact mul_nonneg (coeff_nonneg_of_hasNonnegCoeffs B n) (Real.exp_pos _).le)
  calc ∏ j : Fin d, (n j : ℝ) ^ (p j)
      ≤ ∏ j : Fin d, (∑ l : Fin d, (n l : ℝ)) ^ (p j) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (Nat.cast_nonneg _) _) fun j _ ↦
          pow_le_pow_left₀ (Nat.cast_nonneg _)
            (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ j)) (p j)
    _ = (∑ l : Fin d, (n l : ℝ)) ^ (∑ j : Fin d, p j) :=
        Finset.prod_pow_eq_pow_sum Finset.univ (fun j ↦ p j) (∑ l : Fin d, (n l : ℝ))

private lemma norm_iteratedFDeriv_exp_linear_le {d : ℕ} (n : Fin d →₀ ℕ) (t : Fin d → ℝ)
    (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun s : Fin d → ℝ ↦ Real.exp (∑ j : Fin d, (n j : ℝ) * s j)) t‖ ≤
      ((∑ j : Fin d, (n j : ℝ)) ^ k) * Real.exp (∑ j : Fin d, (n j : ℝ) * t j) := by
  let L : (Fin d → ℝ) →L[ℝ] ℝ := ∑ j : Fin d, (n j : ℝ) • ContinuousLinearMap.proj j
  have hL_apply : ∀ s : Fin d → ℝ, L s = ∑ j : Fin d, (n j : ℝ) * s j := fun s ↦ by
    simp [L, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hL_norm : ‖L‖ ≤ ∑ j : Fin d, (n j : ℝ) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun s ↦ by
        simpa [ContinuousLinearMap.proj_apply] using norm_le_pi_norm s j)
  rw [show (fun s : Fin d → ℝ ↦ Real.exp (∑ j : Fin d, (n j : ℝ) * s j)) = Real.exp ∘ L from
    funext fun s ↦ by simp [hL_apply]]
  refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_right_le L
    (Real.contDiff_exp (n := (⊤ : ℕ∞))) t (i := k) (mod_cast le_top)).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hL_apply]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg L) hL_norm k)
    (Real.exp_pos _).le).trans_eq (mul_comm _ _)

/-- Smoothness of the real generating function in logarithmic coordinates: for any real
$d$-variate power series $B$ (not necessarily having non-negative coefficients), the function
$t \mapsto B(e^t)$ is $C^\infty$ on `B.logConvDomain`. -/
theorem contDiffOn_evalReal_expVec {d : ℕ} (B : MvPowerSeries (Fin d) ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t : Fin d → ℝ ↦ B.evalReal (Real.expVec t)) B.logConvDomain := by
  rw [(isOpen_logConvDomain B).contDiffOn_iff]; intro t₀ ht₀
  obtain ⟨R, δ, hδ_pos, hR_shift, hconv⟩ := exists_exp_shift_of_mem_logConvDomain ht₀
  let U : Set (Fin d → ℝ) := ⋂ j : Fin d, {t : Fin d → ℝ | t j < t₀ j + δ}
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun j ↦ isOpen_lt (continuous_apply j) continuous_const
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp
    (hU_open.mem_nhds (Set.mem_iInter.mpr fun j ↦ lt_add_of_pos_right (t₀ j) hδ_pos))
  let b : ContDiffBump t₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hb_smooth : ContDiff ℝ (⊤ : ℕ∞) (b : (Fin d → ℝ) → ℝ) := b.contDiff
  have hexp_cd : ∀ n : Fin d →₀ ℕ,
      ContDiff ℝ (⊤ : ℕ∞) (fun y : Fin d → ℝ ↦ Real.exp (∑ j : Fin d, (n j : ℝ) * y j)) :=
    fun n ↦ Real.contDiff_exp.comp (ContDiff.sum fun j _ ↦ contDiff_const.mul
      (ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) j).contDiff)
  have hbound : ∀ k : ℕ, ∃ C ≥ 0, ∀ i ≤ k, ∀ s : Fin d → ℝ,
      ‖iteratedFDeriv ℝ i (b : (Fin d → ℝ) → ℝ) s‖ ≤ C := fun k ↦
    b.hasCompactSupport.exists_bound_iteratedFDeriv (by simpa using hb_smooth) k
  let Ck : ℕ → ℝ := fun k ↦ Classical.choose (hbound k)
  have hCk_nn : ∀ k, 0 ≤ Ck k := fun k ↦ (Classical.choose_spec (hbound k)).1
  have hCk_le : ∀ k i, i ≤ k → ∀ s, ‖iteratedFDeriv ℝ i (b : (Fin d → ℝ) → ℝ) s‖ ≤ Ck k :=
    fun k ↦ (Classical.choose_spec (hbound k)).2
  let f : (Fin d →₀ ℕ) → (Fin d → ℝ) → ℝ := fun n s ↦
    b s * (MvPowerSeries.coeff n B * Real.exp (∑ j : Fin d, (n j : ℝ) * s j))
  let v : ℕ → (Fin d →₀ ℕ) → ℝ := fun k n ↦
    (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * Ck k * (∑ j : Fin d, (n j : ℝ)) ^ (k - i)) *
      (|MvPowerSeries.coeff n B| * Real.exp (∑ j : Fin d, (n j : ℝ) * (t₀ j + δ)))
  have hv_sum : ∀ k : ℕ, (k : ℕ∞) ≤ (⊤ : ℕ∞) → Summable (v k) := fun k _ ↦ by
    have hterm : ∀ i ∈ Finset.range (k + 1), Summable (fun n : Fin d →₀ ℕ ↦
        ((k.choose i : ℝ) * Ck k * (∑ j : Fin d, (n j : ℝ)) ^ (k - i)) *
          (|MvPowerSeries.coeff n B| * Real.exp (∑ j : Fin d, (n j : ℝ) * (t₀ j + δ)))) := by
      intro i _
      refine ((summable_abs_coeff_mul_sum_pow_mul_prod B (fun j ↦ (Real.exp_pos _).le)
        hR_shift hconv (k - i)).mul_left ((k.choose i : ℝ) * Ck k)).congr fun n ↦ ?_
      simp only [Real.exp_sum, Real.exp_natCast_mul]; ring
    exact (summable_sum hterm).congr fun n ↦ by simp [v, Finset.sum_mul]
  have hf_le : ∀ (k : ℕ) (n : Fin d →₀ ℕ) (s : Fin d → ℝ),
      (k : ℕ∞) ≤ (⊤ : ℕ∞) → ‖iteratedFDeriv ℝ k (f n) s‖ ≤ v k n := by
    intro k n s _; by_cases hs : s ∈ Metric.ball t₀ r
    · have hsU := Set.mem_iInter.mp (hr_sub hs)
      let g : (Fin d → ℝ) → ℝ := fun y ↦
        MvPowerSeries.coeff n B * Real.exp (∑ j : Fin d, (n j : ℝ) * y j)
      refine (norm_iteratedFDeriv_mul_le hb_smooth (contDiff_const.mul (hexp_cd n)) s
        (mod_cast le_top)).trans ?_
      have hg_deriv : ∀ i : ℕ, ‖iteratedFDeriv ℝ i g s‖ ≤ (∑ j : Fin d, (n j : ℝ)) ^ i *
          (|MvPowerSeries.coeff n B| * Real.exp (∑ j : Fin d, (n j : ℝ) * (t₀ j + δ))) := by
        intro i
        have hexp_at : ContDiffAt ℝ i
            (fun y : Fin d → ℝ ↦ Real.exp (∑ j : Fin d, (n j : ℝ) * y j)) s :=
          (hexp_cd n).contDiffAt.of_le (mod_cast le_top)
        rw [show g = fun y ↦ MvPowerSeries.coeff n B •
            Real.exp (∑ j : Fin d, (n j : ℝ) * y j) from rfl,
          iteratedFDeriv_const_smul_apply' hexp_at, norm_smul, Real.norm_eq_abs]
        have hexp_le : Real.exp (∑ j : Fin d, (n j : ℝ) * s j) ≤
            Real.exp (∑ j : Fin d, (n j : ℝ) * (t₀ j + δ)) :=
          Real.exp_le_exp.mpr (Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hsU j).le (Nat.cast_nonneg _))
        calc |MvPowerSeries.coeff n B| *
              ‖iteratedFDeriv ℝ i (fun y : Fin d → ℝ ↦ Real.exp (∑ j, (n j : ℝ) * y j)) s‖
            ≤ |MvPowerSeries.coeff n B| *
                ((∑ j : Fin d, (n j : ℝ)) ^ i * Real.exp (∑ j : Fin d, (n j : ℝ) * s j)) :=
              mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_exp_linear_le n s i) (abs_nonneg _)
          _ ≤ |MvPowerSeries.coeff n B| * ((∑ j : Fin d, (n j : ℝ)) ^ i *
                Real.exp (∑ j : Fin d, (n j : ℝ) * (t₀ j + δ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_le
                (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) _)) (abs_nonneg _)
          _ = (∑ j : Fin d, (n j : ℝ)) ^ i * (|MvPowerSeries.coeff n B| *
                Real.exp (∑ j : Fin d, (n j : ℝ) * (t₀ j + δ))) := by ring
      simp only [v, Finset.sum_mul]; refine Finset.sum_le_sum fun i hi ↦ ?_
      have hb_le := hCk_le k i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) s
      have hg_le := hg_deriv (k - i)
      have hc_nn : 0 ≤ (k.choose i : ℝ) * Ck k := mul_nonneg (Nat.cast_nonneg _) (hCk_nn k)
      calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (b : (Fin d → ℝ) → ℝ) s‖ *
            ‖iteratedFDeriv ℝ (k - i) g s‖
          ≤ (k.choose i : ℝ) * Ck k * ((∑ j : Fin d, (n j : ℝ)) ^ (k - i) *
              (|MvPowerSeries.coeff n B| *
                Real.exp (∑ j : Fin d, (n j : ℝ) * (t₀ j + δ)))) := by gcongr
        _ = _ := by ring
    · have hdist : r / 2 < dist s t₀ := by
        have : r ≤ dist s t₀ := by simpa [Metric.mem_ball, not_lt] using hs
        linarith
      have hsub : (Metric.closedBall t₀ (r / 2))ᶜ ∈ nhds s :=
        Metric.isClosed_closedBall.isOpen_compl.mem_nhds
          (by simpa [Metric.mem_closedBall, not_le] using hdist)
      have hev : f n =ᶠ[nhds s] 0 := Filter.eventuallyEq_of_mem hsub fun y hy ↦ by
        have hbn : y ∉ Function.support (b : (Fin d → ℝ) → ℝ) := fun hmem ↦ by
          rw [b.support_eq] at hmem; exact hy (Metric.ball_subset_closedBall hmem)
        simp [f, Function.notMem_support.mp hbn]
      rw [(hev.iteratedFDeriv (𝕜 := ℝ) (n := k)).eq_of_nhds, iteratedFDeriv_zero]
      simp only [Pi.zero_apply, norm_zero, ge_iff_le]
      exact mul_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (hCk_nn k)) (pow_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) _)) (by positivity)
  have htsum_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s : Fin d → ℝ ↦ ∑' n : Fin d →₀ ℕ, f n s) :=
    contDiff_tsum (fun n ↦ hb_smooth.mul (contDiff_const.mul (hexp_cd n))) hv_sum hf_le
  refine htsum_cd.contDiffAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds t₀ (by linarith : 0 < r / 4)) fun s hs ↦ ?_)
  have hb1 : b s = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hs)
  rw [evalReal_def]
  exact tsum_congr fun n ↦ by simp [f, hb1, Real.exp_sum, Real.exp_natCast_mul, Real.expVec_apply]

/-- Smoothness of the cumulant generating function: for any nonzero series $B$ with non-negative
coefficients, $\Lambda_B(t) = \log B(e^t)$ is $C^\infty$ on `B.logConvDomain`. -/
theorem contDiffOn_cumulantGF {d : ℕ} {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    (hB : B ≠ 0) : ContDiffOn ℝ (⊤ : ℕ∞) B.cumulantGF B.logConvDomain := by
  have heq : B.cumulantGF = fun t ↦ Real.log (B.evalReal (Real.expVec t)) :=
    funext fun t ↦ cumulantGF_def B t
  rw [heq]
  exact (contDiffOn_evalReal_expVec B).log fun t ht ↦
    (evalReal_expVec_pos_of_ne_zero hB (mem_logConvDomain_iff.mp ht).onClosedPolydisc).ne'

private lemma hasFDerivAt_evalReal_expVec {d : ℕ} {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    {t : Fin d → ℝ} (ht : t ∈ B.logConvDomain) :
    HasFDerivAt (fun s : Fin d → ℝ ↦ B.evalReal (Real.expVec s))
      (∑ j : Fin d, (∑' n : Fin d →₀ ℕ, B.boltzmannWeight t n * (n j : ℝ)) •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) j) t := by
  obtain ⟨R, δ, hδ_pos, hR_shift, hconv⟩ := exists_exp_shift_of_mem_logConvDomain ht
  let S : Set (Fin d → ℝ) := ⋂ j : Fin d, {s : Fin d → ℝ | s j < t j + δ}
  have hS_open : IsOpen S :=
    isOpen_iInter_of_finite fun j ↦ isOpen_lt (continuous_apply j) continuous_const
  have hS_conv : Convex ℝ S := fun x hx y hy a b ha hb hab ↦ Set.mem_iInter.mpr fun j ↦ by
    have hx' : x j < t j + δ := Set.mem_iInter.mp hx j
    have hy' : y j < t j + δ := Set.mem_iInter.mp hy j
    change a * x j + b * y j < t j + δ
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy'
    · calc a * x j + b * y j < a * (t j + δ) + b * (t j + δ) :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx' ha_pos)
              (mul_le_mul_of_nonneg_left hy'.le hb)
        _ = (a + b) * (t j + δ) := by ring
        _ = t j + δ := by rw [hab, one_mul]
  let f : (Fin d →₀ ℕ) → (Fin d → ℝ) → ℝ := fun n s ↦ B.boltzmannWeight s n
  let f' : (Fin d →₀ ℕ) → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] ℝ := fun n s ↦
    B.boltzmannWeight s n • ∑ j : Fin d, (n j : ℝ) •
      ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) j
  let u : (Fin d →₀ ℕ) → ℝ := fun n ↦
    |MvPowerSeries.coeff n B| * (∑ j : Fin d, (n j : ℝ)) *
      Real.exp (∑ j : Fin d, (n j : ℝ) * (t j + δ))
  have hu : Summable u := by
    refine (summable_abs_coeff_mul_sum_pow_mul_prod B (fun j ↦ (Real.exp_pos _).le)
      hR_shift hconv 1).congr fun n ↦ ?_
    simp only [u, pow_one, Real.exp_sum, Real.exp_natCast_mul]
  have hf : ∀ n s, s ∈ S → HasFDerivAt (f n) (f' n s) s := fun n s _ ↦ by
    let L : (Fin d → ℝ) →L[ℝ] ℝ :=
      ∑ j : Fin d, (n j : ℝ) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) j
    have hL : HasFDerivAt (fun y : Fin d → ℝ ↦ ∑ j : Fin d, (n j : ℝ) * y j) L s := by
      rw [show (fun y : Fin d → ℝ ↦ ∑ j : Fin d, (n j : ℝ) * y j) = L from
        funext fun y ↦ by simp [L, ContinuousLinearMap.proj_apply, smul_eq_mul]]
      exact L.hasFDerivAt
    have hcomp :=
      ((Real.hasDerivAt_exp _).comp_hasFDerivAt s hL).const_mul (MvPowerSeries.coeff n B)
    convert hcomp using 1
    · ext v; exact boltzmannWeight_def B v n
    · ext v; simp [f', L, boltzmannWeight_def, ContinuousLinearMap.proj_apply, smul_eq_mul]; ring
  have hf' : ∀ n s, s ∈ S → ‖f' n s‖ ≤ u n := fun n s hs ↦ by
    have hs_exp : B.boltzmannWeight s n ≤
        |MvPowerSeries.coeff n B| * Real.exp (∑ j : Fin d, (n j : ℝ) * (t j + δ)) := by
      rw [boltzmannWeight_def, abs_of_nonneg (coeff_nonneg_of_hasNonnegCoeffs B n)]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_left ((Set.mem_iInter.mp hs j : s j < t j + δ)).le
          (Nat.cast_nonneg _))) (coeff_nonneg_of_hasNonnegCoeffs B n)
    have hL_norm : ‖∑ j : Fin d, (n j : ℝ) •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) j‖ ≤
        ∑ j : Fin d, (n j : ℝ) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _)
        (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ by
          simpa [ContinuousLinearMap.proj_apply] using norm_le_pi_norm y j)
    have hwnn : 0 ≤ B.boltzmannWeight s n := by
      rw [boltzmannWeight_def]
      exact mul_nonneg (coeff_nonneg_of_hasNonnegCoeffs B n) (Real.exp_pos _).le
    rw [show f' n s = B.boltzmannWeight s n • _ from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hwnn]
    calc B.boltzmannWeight s n * ‖∑ j : Fin d, (n j : ℝ) •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) j‖
        ≤ (|MvPowerSeries.coeff n B| * Real.exp (∑ j : Fin d, (n j : ℝ) * (t j + δ))) *
            ∑ j : Fin d, (n j : ℝ) := mul_le_mul hs_exp hL_norm (norm_nonneg _) (by positivity)
      _ = u n := by simp [u]; ring
  have ht_mem_S : t ∈ S := Set.mem_iInter.mpr fun j ↦ lt_add_of_pos_right (t j) hδ_pos
  have htsum_fderiv := hasFDerivAt_tsum_of_isPreconnected hu hS_open hS_conv.isPreconnected hf hf'
    ht_mem_S (summable_boltzmannWeight (mem_logConvDomain_iff.mp ht).onClosedPolydisc) ht_mem_S
  rw [show (fun s : Fin d → ℝ ↦ ∑' n : Fin d →₀ ℕ, f n s) =
      fun s : Fin d → ℝ ↦ B.evalReal (Real.expVec s) from
    funext fun s ↦ tsum_boltzmannWeight_eq_evalReal_expVec B s] at htsum_fderiv
  convert htsum_fderiv using 1; ext v
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hsum_op : Summable (fun n : Fin d →₀ ℕ ↦ f' n t) :=
    Summable.of_norm_bounded hu fun n ↦ hf' n t ht_mem_S
  have htsum_apply : (∑' n : Fin d →₀ ℕ, f' n t) v =
      ∑' n : Fin d →₀ ℕ, (B.boltzmannWeight t n * ∑ j : Fin d, (n j : ℝ) * v j) := by
    rw [← ContinuousLinearMap.apply_apply (f := ∑' n, f' n t) v,
      (ContinuousLinearMap.apply ℝ ℝ v).map_tsum hsum_op]
    exact tsum_congr fun n ↦ by simp [f', ContinuousLinearMap.proj_apply, smul_eq_mul]
  change _ = (∑' n : Fin d →₀ ℕ, f' n t) v
  rw [htsum_apply]
  have hj_sum : ∀ j : Fin d, Summable (fun n : Fin d →₀ ℕ ↦ B.boltzmannWeight t n * (n j : ℝ)) :=
    fun j ↦ (summable_boltzmannWeight_mul_prod_nat ht (Finsupp.single j 1)).congr fun n ↦ by
      rw [Finset.prod_eq_single j (fun l _ hl ↦ by simp [hl]) (by simp)]; simp
  have hswap : (∑' n : Fin d →₀ ℕ, B.boltzmannWeight t n * ∑ j : Fin d, (n j : ℝ) * v j) =
      ∑' n : Fin d →₀ ℕ, ∑ j : Fin d, (B.boltzmannWeight t n * (n j : ℝ)) * v j :=
    tsum_congr fun n ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hswap, Summable.tsum_finsetSum (fun j _ ↦ (hj_sum j).mul_right (v j))]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [tsum_mul_right, mul_comm]

/-- Fréchet derivative of the cumulant generating function: for a nonzero series $B$ with
non-negative coefficients and $t \in \Psi_B$, $D \Lambda_B(t)(u) = \sum_j \mu_j(t) u_j$. -/
theorem hasFDerivAt_cumulantGF {d : ℕ} {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs]
    (hB : B ≠ 0) {t : Fin d → ℝ} (ht : t ∈ B.logConvDomain) :
    HasFDerivAt B.cumulantGF
      (∑ j : Fin d, B.cumulantGrad t j •
        ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) j) t := by
  have hZ : B.evalReal (Real.expVec t) ≠ 0 :=
    (evalReal_expVec_pos_of_ne_zero hB (mem_logConvDomain_iff.mp ht).onClosedPolydisc).ne'
  rw [show B.cumulantGF = fun s ↦ Real.log (B.evalReal (Real.expVec s)) from
    funext fun s ↦ cumulantGF_def B s]
  convert (hasFDerivAt_evalReal_expVec ht).log hZ using 1
  ext v
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : B.cumulantGrad t j = (B.evalReal (Real.expVec t))⁻¹ *
      ∑' n : Fin d →₀ ℕ, B.boltzmannWeight t n * (n j : ℝ) := by
    simp only [cumulantGrad_apply, boltzmannProb_def, div_eq_mul_inv]
    rw [show (∑' n, B.boltzmannWeight t n * (B.evalReal (Real.expVec t))⁻¹ * (n j : ℝ)) =
        ∑' n, (B.boltzmannWeight t n * (n j : ℝ)) * (B.evalReal (Real.expVec t))⁻¹ from
      tsum_congr fun n ↦ by ring, tsum_mul_right, mul_comm]
  rw [hj]; ring

private lemma abs_sum_mul_le_sum_norm_mul {d : ℕ} {F : Type*} [NormedAddCommGroup F]
    (u : Fin d → F) (n : Fin d →₀ ℕ) :
    ∑ j : Fin d, (n j : ℝ) * ‖u j‖ ≤ (∑ j : Fin d, ‖u j‖) * ∑ j : Fin d, (n j : ℝ) := by
  calc ∑ j : Fin d, (n j : ℝ) * ‖u j‖
      ≤ ∑ j : Fin d, (∑ l : Fin d, (n l : ℝ)) * ‖u j‖ := Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ j)) (norm_nonneg _)
    _ = (∑ j : Fin d, ‖u j‖) * ∑ j : Fin d, (n j : ℝ) := by rw [← Finset.mul_sum, mul_comm]

private lemma summable_boltzmannProb_mul_sum_pow {d : ℕ} {B : MvPowerSeries (Fin d) ℝ}
    [B.HasNonnegCoeffs] {t : Fin d → ℝ} (ht : t ∈ B.logConvDomain) (k : ℕ) :
    Summable (fun n : Fin d →₀ ℕ ↦ B.boltzmannProb t n * (∑ j : Fin d, (n j : ℝ)) ^ k) :=
  ((summable_boltzmannWeight_mul_sum_pow ht k).div_const (B.evalReal (Real.expVec t))).congr
    fun n ↦ by rw [boltzmannProb_def, div_mul_eq_mul_div]

private lemma summable_boltzmannProb_mul_linear_pow {d : ℕ} {B : MvPowerSeries (Fin d) ℝ}
    [B.HasNonnegCoeffs] {t : Fin d → ℝ} (ht : t ∈ B.logConvDomain) (u : Fin d → ℝ) (k : ℕ) :
    Summable (fun n : Fin d →₀ ℕ ↦ B.boltzmannProb t n * (∑ j : Fin d, (n j : ℝ) * u j) ^ k) := by
  set U : ℝ := ∑ j : Fin d, |u j|
  refine Summable.of_norm_bounded ((summable_boltzmannProb_mul_sum_pow ht k).mul_left (U ^ k))
    fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (boltzmannProb_nonneg t n)]
  have hw_abs : |∑ j : Fin d, (n j : ℝ) * u j| ≤ U * ∑ j : Fin d, (n j : ℝ) :=
    ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]; rfl)).trans (abs_sum_mul_le_sum_norm_mul u n)
  calc B.boltzmannProb t n * |∑ j : Fin d, (n j : ℝ) * u j| ^ k
      ≤ B.boltzmannProb t n * (U * ∑ j : Fin d, (n j : ℝ)) ^ k := by
        gcongr; exact boltzmannProb_nonneg t n
    _ = U ^ k * (B.boltzmannProb t n * (∑ j : Fin d, (n j : ℝ)) ^ k) := by rw [mul_pow]; ring

private lemma hasDerivAt_tsum_boltzmann_exp_mul {d : ℕ} {B : MvPowerSeries (Fin d) ℝ}
    [B.HasNonnegCoeffs] {t : Fin d → ℝ} (ht : t ∈ B.logConvDomain) (u : Fin d → ℝ) :
    ∃ ε > 0, ∀ (k : ℕ) (s : ℝ), s ∈ Metric.ball (0 : ℝ) ε →
      HasDerivAt (fun y : ℝ ↦ ∑' n : Fin d →₀ ℕ,
          B.boltzmannProb t n * (∑ j : Fin d, (n j : ℝ) * u j) ^ k *
            Real.exp (y * ∑ j : Fin d, (n j : ℝ) * u j))
        (∑' n : Fin d →₀ ℕ,
          B.boltzmannProb t n * (∑ j : Fin d, (n j : ℝ) * u j) ^ (k + 1) *
            Real.exp (s * ∑ j : Fin d, (n j : ℝ) * u j)) s := by
  let w : (Fin d →₀ ℕ) → ℝ := fun n ↦ ∑ j : Fin d, (n j : ℝ) * u j
  let Z : ℝ := B.evalReal (Real.expVec t)
  obtain ⟨R, δ₁, hδ₁_pos, hR_shift, hconv⟩ := exists_exp_shift_of_mem_logConvDomain ht
  set U : ℝ := ∑ j : Fin d, |u j|
  have hU_nn : 0 ≤ U := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let ε : ℝ := δ₁ / (U + 1)
  have hε_pos : 0 < ε := div_pos hδ₁_pos (by positivity)
  refine ⟨ε, hε_pos, fun k s hs ↦ ?_⟩
  have hw_abs : ∀ n : Fin d →₀ ℕ, |w n| ≤ U * ∑ j : Fin d, (n j : ℝ) := fun n ↦
    ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]; rfl)).trans (abs_sum_mul_le_sum_norm_mul u n)
  let maj : (Fin d →₀ ℕ) → ℝ := fun n ↦
    (|Z⁻¹| * U ^ (k + 1)) * (|MvPowerSeries.coeff n B| * (∑ j : Fin d, (n j : ℝ)) ^ (k + 1) *
      ∏ j : Fin d, Real.exp (t j + δ₁) ^ (n j))
  have hmaj_sum : Summable maj :=
    (summable_abs_coeff_mul_sum_pow_mul_prod B (fun j ↦ (Real.exp_pos _).le) hR_shift hconv
      (k + 1)).mul_left (|Z⁻¹| * U ^ (k + 1))
  refine hasDerivAt_tsum_of_isPreconnected (g' := fun n y ↦
      B.boltzmannProb t n * (w n) ^ (k + 1) * Real.exp (y * w n))
    hmaj_sum Metric.isOpen_ball (convex_ball (0 : ℝ) ε).isPreconnected
    (fun n y _ ↦ by
      have hlin : HasDerivAt (fun z : ℝ ↦ z * w n) (w n) y := by
        simpa using (hasDerivAt_id y).mul_const (w n)
      convert hlin.exp.const_mul (B.boltzmannProb t n * (w n) ^ k) using 1
      ring)
    (fun n y hy ↦ by
      have hy_lt : |y| < ε := by simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hy
      have hSn : 0 ≤ ∑ j : Fin d, (n j : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have hy_le : y * w n ≤ δ₁ * ∑ j : Fin d, (n j : ℝ) :=
        (le_abs_self _).trans <| by
          rw [abs_mul]
          calc |y| * |w n| ≤ ε * (U * ∑ j : Fin d, (n j : ℝ)) :=
                mul_le_mul hy_lt.le (hw_abs n) (abs_nonneg _) hε_pos.le
            _ ≤ (δ₁ / (U + 1)) * ((U + 1) * ∑ j : Fin d, (n j : ℝ)) := by gcongr; linarith
            _ = δ₁ * ∑ j : Fin d, (n j : ℝ) := by field_simp [show U + 1 ≠ 0 by positivity]
      have hexp_le : Real.exp (∑ j : Fin d, (n j : ℝ) * t j) * Real.exp (y * w n) ≤
          ∏ j : Fin d, Real.exp (t j + δ₁) ^ (n j) := by
        rw [← Real.exp_add]
        have hdistrib : ∑ j : Fin d, (n j : ℝ) * (t j + δ₁) =
            (∑ j : Fin d, (n j : ℝ) * t j) + δ₁ * ∑ j : Fin d, (n j : ℝ) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        calc Real.exp ((∑ j : Fin d, (n j : ℝ) * t j) + y * w n)
            ≤ Real.exp (∑ j : Fin d, (n j : ℝ) * (t j + δ₁)) :=
              Real.exp_le_exp.mpr (by linarith [hy_le, hdistrib])
          _ = ∏ j : Fin d, Real.exp (t j + δ₁) ^ (n j) := by
              rw [Real.exp_sum]; exact Finset.prod_congr rfl fun j _ ↦ Real.exp_natCast_mul _ _
      rw [Real.norm_eq_abs, boltzmannProb_def, boltzmannWeight_def, div_eq_mul_inv]
      simp only [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
      have hw_le : |w n| ^ (k + 1) ≤ (U * ∑ j : Fin d, (n j : ℝ)) ^ (k + 1) :=
        pow_le_pow_left₀ (abs_nonneg _) (hw_abs n) (k + 1)
      calc |MvPowerSeries.coeff n B| * Real.exp (∑ j : Fin d, (n j : ℝ) * t j) * |Z⁻¹| *
            |w n| ^ (k + 1) * Real.exp (y * w n)
          = |Z⁻¹| * |MvPowerSeries.coeff n B| * |w n| ^ (k + 1) *
              (Real.exp (∑ j : Fin d, (n j : ℝ) * t j) * Real.exp (y * w n)) := by ring
        _ ≤ |Z⁻¹| * |MvPowerSeries.coeff n B| * (U * ∑ j : Fin d, (n j : ℝ)) ^ (k + 1) *
              ∏ j : Fin d, Real.exp (t j + δ₁) ^ (n j) := by gcongr
        _ = maj n := by dsimp [maj]; rw [mul_pow]; ring)
    (Metric.mem_ball_self hε_pos)
    (by
      refine Summable.of_norm_bounded ((summable_boltzmannWeight_mul_sum_pow ht k).mul_left
        (|Z⁻¹| * U ^ k)) fun n ↦ ?_
      simp only [zero_mul, Real.exp_zero, mul_one, Real.norm_eq_abs, abs_mul, abs_pow,
        boltzmannProb_def, div_eq_mul_inv]
      have hwnn : 0 ≤ B.boltzmannWeight t n := by
        rw [boltzmannWeight_def]
        exact mul_nonneg (coeff_nonneg_of_hasNonnegCoeffs B n) (Real.exp_pos _).le
      rw [abs_of_nonneg hwnn]
      have hw_le : |w n| ^ k ≤ U ^ k * (∑ j : Fin d, (n j : ℝ)) ^ k := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hw_abs n) k
      calc B.boltzmannWeight t n * |Z⁻¹| * |w n| ^ k
          ≤ B.boltzmannWeight t n * |Z⁻¹| * (U ^ k * (∑ j : Fin d, (n j : ℝ)) ^ k) := by gcongr
        _ = |Z⁻¹| * U ^ k * (B.boltzmannWeight t n * (∑ j : Fin d, (n j : ℝ)) ^ k) := by ring)
    hs

private lemma summable_boltzmannProb_mul_centered_prod2 {d : ℕ} {B : MvPowerSeries (Fin d) ℝ}
    [B.HasNonnegCoeffs] {t : Fin d → ℝ} (ht : t ∈ B.logConvDomain) (j k : Fin d) :
    Summable (fun n : Fin d →₀ ℕ ↦
      B.boltzmannProb t n * ((n j : ℝ) - B.cumulantGrad t j) *
        ((n k : ℝ) - B.cumulantGrad t k)) := by
  have hid : ∀ n : Fin d →₀ ℕ,
      B.boltzmannProb t n * ((n j : ℝ) - B.cumulantGrad t j) * ((n k : ℝ) - B.cumulantGrad t k) =
        B.boltzmannProb t n * (n j : ℝ) * (n k : ℝ) -
          B.cumulantGrad t k * (B.boltzmannProb t n * (n j : ℝ)) -
          B.cumulantGrad t j * (B.boltzmannProb t n * (n k : ℝ)) +
          (B.cumulantGrad t j * B.cumulantGrad t k) * B.boltzmannProb t n := fun n ↦ by ring
  have hp : ∀ p : Fin d →₀ ℕ,
      Summable (fun n : Fin d →₀ ℕ ↦ B.boltzmannProb t n * ∏ l : Fin d, (n l : ℝ) ^ (p l)) :=
    fun p ↦ ((summable_boltzmannWeight_mul_prod_nat ht p).div_const _).congr fun n ↦ by
      rw [boltzmannProb_def, div_mul_eq_mul_div]
  have h1 : ∀ a : Fin d, Summable (fun n : Fin d →₀ ℕ ↦ B.boltzmannProb t n * (n a : ℝ)) :=
    fun a ↦ (hp (Finsupp.single a 1)).congr fun n ↦ by
      rw [Finset.prod_eq_single a (fun l _ hl ↦ by simp [hl]) (by simp)]; simp
  have h2 : Summable (fun n : Fin d →₀ ℕ ↦ B.boltzmannProb t n * (n j : ℝ) * (n k : ℝ)) :=
    (hp (Finsupp.single j 1 + Finsupp.single k 1)).congr fun n ↦ by
      simp only [add_apply, pow_add, Finset.prod_mul_distrib]
      have hfa : ∀ a : Fin d,
          (∏ l : Fin d, (n l : ℝ) ^ ((Finsupp.single a 1 : Fin d →₀ ℕ) l)) = (n a : ℝ) :=
        fun a ↦ by rw [Finset.prod_eq_single a (fun l _ hl ↦ by simp [hl]) (by simp)]; simp
      rw [hfa j, hfa k, mul_assoc]
  have h0 : Summable (B.boltzmannProb t) := (hp 0).congr fun n ↦ by simp
  simp_rw [hid]
  exact ((h2.sub ((h1 j).mul_left _)).sub ((h1 k).mul_left _)).add (h0.mul_left _)

private lemma tsum_boltzmannProb_mul_centered_sq {d : ℕ} {B : MvPowerSeries (Fin d) ℝ}
    [B.HasNonnegCoeffs] {t : Fin d → ℝ} (ht : t ∈ B.logConvDomain) (u : Fin d → ℝ) :
    dotProduct u ((B.cumulantHessian t).mulVec u) =
      ∑' n : Fin d →₀ ℕ, B.boltzmannProb t n *
        (∑ j : Fin d, ((n j : ℝ) - B.cumulantGrad t j) * u j) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, cumulantHessian_apply]
  have hj_sum := summable_boltzmannProb_mul_centered_prod2 ht
  have hrow : ∀ j : Fin d,
      u j * ∑ k : Fin d, (∑' n : Fin d →₀ ℕ,
        B.boltzmannProb t n * ((n j : ℝ) - B.cumulantGrad t j) *
          ((n k : ℝ) - B.cumulantGrad t k)) * u k =
        ∑' n : Fin d →₀ ℕ, B.boltzmannProb t n * (((n j : ℝ) - B.cumulantGrad t j) * u j) *
          (∑ k : Fin d, ((n k : ℝ) - B.cumulantGrad t k) * u k) := fun j ↦ by
    rw [Finset.mul_sum]; simp_rw [← tsum_mul_right, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum fun k _ ↦ ((hj_sum j k).mul_right (u k)).mul_left (u j)]
    refine tsum_congr fun n ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hrow]
  rw [← Summable.tsum_finsetSum fun j _ ↦ ?_]
  · exact tsum_congr fun n ↦ by rw [← Finset.sum_mul, ← Finset.mul_sum, sq, mul_assoc]
  · refine (summable_sum fun k (_ : k ∈ Finset.univ) ↦
      ((hj_sum j k).mul_right (u k)).mul_left (u j)).congr fun n ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma six_mul_cumulantCubicPoly_eq_tsum_centered_cube {d : ℕ}
    {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs] {t : Fin d → ℝ}
    (ht : t ∈ B.logConvDomain) (u : Fin d → ℝ) :
    6 * B.cumulantCubicPoly t u =
      ∑' n : Fin d →₀ ℕ, B.boltzmannProb t n *
        (∑ j : Fin d, ((n j : ℝ) - B.cumulantGrad t j) * u j) ^ 3 := by
  simp only [cumulantCubicPoly_def, cumulantThirdMoment_def]
  have hsum_jkl : ∀ j k l : Fin d, Summable (fun n : Fin d →₀ ℕ ↦
      B.boltzmannProb t n * ((n j : ℝ) - B.cumulantGrad t j) *
        ((n k : ℝ) - B.cumulantGrad t k) * ((n l : ℝ) - B.cumulantGrad t l)) := fun j k l ↦ by
    set C := (|B.cumulantGrad t j| + 1) * (|B.cumulantGrad t k| + 1) * (|B.cumulantGrad t l| + 1)
    have hmaj : Summable (fun n : Fin d →₀ ℕ ↦
        C * (B.boltzmannProb t n * ((∑ i : Fin d, (n i : ℝ)) + 1) ^ 3)) := by
      have hs' : ∀ m ≤ 3, Summable (fun n : Fin d →₀ ℕ ↦
          B.boltzmannProb t n * (∑ i : Fin d, (n i : ℝ)) ^ m) :=
        fun m _ ↦ summable_boltzmannProb_mul_sum_pow ht m
      exact Summable.mul_left C (((((hs' 3 (by omega)).add ((hs' 2 (by omega)).mul_left 3)).add
        ((hs' 1 (by omega)).mul_left 3)).add (hs' 0 (by omega))).congr fun n ↦ by ring)
    refine Summable.of_norm_bounded hmaj fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (boltzmannProb_nonneg t n)]
    set S := ∑ i : Fin d, (n i : ℝ)
    have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hbd : ∀ a : Fin d, |(n a : ℝ) - B.cumulantGrad t a| ≤
        (|B.cumulantGrad t a| + 1) * (S + 1) := fun a ↦ by
      have h1 : (n a : ℝ) ≤ S :=
        Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ a)
      have h2 : |(n a : ℝ) - B.cumulantGrad t a| ≤ S + |B.cumulantGrad t a| :=
        (abs_sub _ _).trans (by rw [abs_of_nonneg (Nat.cast_nonneg _)]; linarith)
      nlinarith [abs_nonneg (B.cumulantGrad t a)]
    have hp0 : 0 ≤ B.boltzmannProb t n := boltzmannProb_nonneg t n
    have hc1 : 0 ≤ (|B.cumulantGrad t j| + 1) * (S + 1) := by positivity
    have hc2 : 0 ≤ (|B.cumulantGrad t k| + 1) * (S + 1) := by positivity
    have hstep : B.boltzmannProb t n * |(n j : ℝ) - B.cumulantGrad t j| *
          |(n k : ℝ) - B.cumulantGrad t k| * |(n l : ℝ) - B.cumulantGrad t l| ≤
        B.boltzmannProb t n * ((|B.cumulantGrad t j| + 1) * (S + 1)) *
          ((|B.cumulantGrad t k| + 1) * (S + 1)) *
          ((|B.cumulantGrad t l| + 1) * (S + 1)) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hbd j) hp0) (hbd k) (abs_nonneg _)
        (mul_nonneg hp0 hc1)) (hbd l) (abs_nonneg _) (mul_nonneg (mul_nonneg hp0 hc1) hc2)
    exact hstep.trans_eq (by dsimp [C, S]; ring)
  let g : Fin d → Fin d → Fin d → (Fin d →₀ ℕ) → ℝ := fun j k l n ↦
    (1 / 6 : ℝ) * (B.boltzmannProb t n * (((n j : ℝ) - B.cumulantGrad t j) * u j) *
      (((n k : ℝ) - B.cumulantGrad t k) * u k) * (((n l : ℝ) - B.cumulantGrad t l) * u l))
  have hterm_sum : ∀ j k l : Fin d, Summable (g j k l) := fun j k l ↦
    ((((hsum_jkl j k l).mul_right (u j)).mul_right (u k)).mul_right (u l) |>.mul_left
      (1 / 6 : ℝ)).congr fun n ↦ by dsimp [g]; ring
  have hterm : ∀ j k l : Fin d,
      (1 / 6 : ℝ) * (∑' n : Fin d →₀ ℕ, B.boltzmannProb t n *
        ((n j : ℝ) - B.cumulantGrad t j) * ((n k : ℝ) - B.cumulantGrad t k) *
        ((n l : ℝ) - B.cumulantGrad t l)) * u j * u k * u l = ∑' n : Fin d →₀ ℕ, g j k l n :=
    fun j k l ↦ by
      rw [← tsum_mul_left, ← tsum_mul_right, ← tsum_mul_right, ← tsum_mul_right]
      exact tsum_congr fun n ↦ by dsimp [g]; ring
  simp_rw [hterm]
  have hl_sum : ∀ j k : Fin d, (∑ l : Fin d, ∑' n, g j k l n) = ∑' n, ∑ l : Fin d, g j k l n :=
    fun j k ↦ (Summable.tsum_finsetSum fun l _ ↦ hterm_sum j k l).symm
  simp_rw [hl_sum]
  have hkl_sum : ∀ j : Fin d,
      (∑ k : Fin d, ∑' n, ∑ l : Fin d, g j k l n) = ∑' n, ∑ k : Fin d, ∑ l : Fin d, g j k l n :=
    fun j ↦ (Summable.tsum_finsetSum fun k _ ↦ summable_sum fun l _ ↦ hterm_sum j k l).symm
  simp_rw [hkl_sum]
  rw [← Summable.tsum_finsetSum fun j _ ↦ summable_sum fun k _ ↦ summable_sum
      fun l _ ↦ hterm_sum j k l, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  let a : Fin d → ℝ := fun i ↦ ((n i : ℝ) - B.cumulantGrad t i) * u i
  have h3 : (∑ i : Fin d, a i) ^ 3 = ∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, a j * (a k * a l) := by
    rw [pow_three]; simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hcub_n : (∑ j : Fin d, ∑ k : Fin d, ∑ l : Fin d, g j k l n) =
      (1 / 6 : ℝ) * (B.boltzmannProb t n * (∑ i : Fin d, a i) ^ 3) := by
    rw [h3]; simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ by dsimp [g, a]; ring
  rw [hcub_n]; dsimp [a]; ring

private lemma iteratedDeriv_two_three_cumulantGF_line {d : ℕ} {B : MvPowerSeries (Fin d) ℝ}
    [B.HasNonnegCoeffs] (hB : B ≠ 0) {t : Fin d → ℝ} (ht : t ∈ B.logConvDomain)
    (u : Fin d → ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ B.cumulantGF (t + s • u)) 0 =
        dotProduct u ((B.cumulantHessian t).mulVec u) ∧
      iteratedDeriv 3 (fun s : ℝ ↦ B.cumulantGF (t + s • u)) 0 =
        6 * B.cumulantCubicPoly t u := by
  let w : (Fin d →₀ ℕ) → ℝ := fun n ↦ ∑ j : Fin d, (n j : ℝ) * u j
  let Z : ℕ → ℝ → ℝ := fun k s ↦
    ∑' n : Fin d →₀ ℕ, B.boltzmannProb t n * (w n) ^ k * Real.exp (s * w n)
  obtain ⟨ε, hε_pos, hZ_deriv⟩ := hasDerivAt_tsum_boltzmann_exp_mul ht u
  have ht_conv := mem_logConvDomain_iff.mp ht
  have hZ0_one : Z 0 0 = 1 := by
    simp only [Z, pow_zero, mul_one, zero_mul, Real.exp_zero]
    exact tsum_boltzmannProb_eq_one hB ht_conv.onClosedPolydisc
  have hball : Metric.ball (0 : ℝ) ε ∈ nhds (0 : ℝ) := Metric.ball_mem_nhds 0 hε_pos
  have hZ_iterWithin : ∀ k m : ℕ, ∀ s ∈ Metric.ball (0 : ℝ) ε,
      iteratedDerivWithin m (Z k) (Metric.ball 0 ε) s = Z (k + m) s := by
    intro k m; induction m generalizing k with
    | zero => intro s _; simp
    | succ m ih =>
      intro s hs; rw [iteratedDerivWithin_succ']
      have heq : Set.EqOn (derivWithin (Z k) (Metric.ball 0 ε)) (Z (k + 1)) (Metric.ball 0 ε) :=
        fun y hy ↦ (hZ_deriv k y hy).hasDerivWithinAt.derivWithin
          (Metric.isOpen_ball.uniqueDiffWithinAt hy)
      rw [iteratedDerivWithin_congr heq hs, ih (k + 1) s hs]; ring_nf
  have hZ_cdAt : ∀ k : ℕ, ContDiffAt ℝ (3 : ℕ) (Z k) 0 := fun k ↦
    ((contDiffOn_of_differentiableOn_deriv (n := (⊤ : ℕ∞)) fun m _ s hs ↦
      ((hZ_deriv (k + m) s hs).differentiableAt.differentiableWithinAt.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hs))
          fun y hy ↦ hZ_iterWithin k m y hy) (hZ_iterWithin k m s hs))).contDiffAt hball).of_le
      (WithTop.coe_le_coe.mpr le_top)
  let g : ℝ → ℝ := fun s ↦ Real.log (Z 0 s)
  have hg_ev : (fun s : ℝ ↦ B.cumulantGF (t + s • u)) =ᶠ[nhds (0 : ℝ)]
      (fun s : ℝ ↦ B.cumulantGF t + g s) := by
    have hline_mem : ∀ᶠ s in nhds (0 : ℝ), t + s • u ∈ B.logConvDomain :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
        ((isOpen_logConvDomain B).mem_nhds (by simpa using ht))
    filter_upwards [hline_mem] with s hs
    have hshift := cumulantGF_add_sub hB ht_conv.onClosedPolydisc
      (mem_logConvDomain_iff.mp hs).onClosedPolydisc
    have hZ_eq : (∑' n : Fin d →₀ ℕ,
        B.boltzmannProb t n * Real.exp (∑ j : Fin d, (n j : ℝ) * (s • u) j)) = Z 0 s :=
      tsum_congr fun n ↦ by
        dsimp only [Z, w]; simp only [pow_zero, mul_one, Pi.smul_apply, smul_eq_mul]
        congr 2; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hZ_eq] at hshift; dsimp [g]; linarith
  have hg_eq : ∀ n : ℕ, 1 ≤ n →
      iteratedDeriv n (fun s : ℝ ↦ B.cumulantGF (t + s • u)) 0 = iteratedDeriv n g 0 :=
    fun n hn ↦ by rw [hg_ev.iteratedDeriv_eq (𝕜 := ℝ), iteratedDeriv_const_add (by omega)]
  have hZ_deriv_nhds : ∀ k : ℕ, deriv (Z k) =ᶠ[nhds (0 : ℝ)] Z (k + 1) := fun k ↦
    Filter.eventuallyEq_of_mem hball fun s hs ↦ (hZ_deriv k s hs).deriv
  have hZ_d1 : ∀ k : ℕ, deriv (Z k) 0 = Z (k + 1) 0 := fun k ↦ (hZ_deriv_nhds k).eq_of_nhds
  have hZ_d2 : ∀ k : ℕ, iteratedDeriv 2 (Z k) 0 = Z (k + 2) 0 := fun k ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      (hZ_deriv_nhds k).deriv_eq, hZ_d1 (k + 1)]
  have hZ_d3 : iteratedDeriv 3 (Z 0) 0 = Z 3 0 := by
    have hev2 : iteratedDeriv 2 (Z 0) =ᶠ[nhds (0 : ℝ)] Z 2 := by
      filter_upwards [hball] with s hs
      have hev_d : deriv (Z 0) =ᶠ[nhds s] Z 1 :=
        Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hs)
          fun y hy ↦ (hZ_deriv 0 y hy).deriv
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hev_d.deriv_eq]
      exact (hZ_deriv 1 s hs).deriv
    rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, hev2.deriv_eq, hZ_d1 2]
  have hlog_cd3 : ContDiffAt ℝ (3 : ℕ) Real.log (Z 0 0) :=
    (Real.contDiffAt_log.mpr (by rw [hZ0_one]; exact one_ne_zero)).of_le le_top
  have hZ_comp2 := iteratedDeriv_comp_two (g := Real.log) (f := Z 0)
    (hlog_cd3.of_le (by norm_num)) ((hZ_cdAt 0).of_le (by norm_num))
  have hZ_comp3 := iteratedDeriv_comp_three (g := Real.log) (f := Z 0) hlog_cd3 (hZ_cdAt 0)
  have hlog_d1 : deriv Real.log (Z 0 0) = 1 := by rw [hZ0_one, Real.deriv_log, inv_one]
  have hlog_d2 : iteratedDeriv 2 Real.log (Z 0 0) = -1 := by
    have hev : deriv Real.log =ᶠ[nhds (1 : ℝ)] fun x ↦ x⁻¹ :=
      Filter.eventuallyEq_of_mem (isOpen_ne.mem_nhds one_ne_zero) fun x _ ↦ Real.deriv_log x
    rw [hZ0_one, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      hev.deriv_eq, (hasDerivAt_inv one_ne_zero).deriv]; norm_num
  have hlog_d3 : iteratedDeriv 3 Real.log (Z 0 0) = 2 := by
    have hev : deriv (deriv Real.log) =ᶠ[nhds (1 : ℝ)] fun x : ℝ ↦ -(x ^ 2)⁻¹ := by
      filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with x (hx : 0 < x)
      have hev' : deriv Real.log =ᶠ[nhds x] fun y : ℝ ↦ y⁻¹ :=
        Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun y _ ↦ Real.deriv_log y
      rw [hev'.deriv_eq, (hasDerivAt_inv hx.ne').deriv]
    rw [hZ0_one, show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, show (2 : ℕ) = 1 + 1 from rfl,
      iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq]
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) 2 1 := by
      convert hasDerivAt_pow 2 (1 : ℝ) using 1; norm_num
    have hpow : HasDerivAt (fun x : ℝ ↦ -(x ^ 2)⁻¹) 2 1 := by
      convert (hsq.inv (by norm_num)).neg using 1; norm_num
    exact hpow.deriv
  have hm1 : Z 1 0 = ∑ j : Fin d, B.cumulantGrad t j * u j := by
    simp only [Z, pow_one, zero_mul, Real.exp_zero, mul_one]
    have hj : ∀ j : Fin d, Summable (fun n : Fin d →₀ ℕ ↦ B.boltzmannProb t n * (n j : ℝ) * u j) :=
      fun j ↦ (((summable_boltzmannWeight_mul_prod_nat ht
        (Finsupp.single j 1)).div_const (B.evalReal (Real.expVec t))).mul_right
        (u j)).congr fun n ↦ by
        rw [Finset.prod_eq_single j (fun l _ hl ↦ by simp [hl]) (by simp)]
        simp [boltzmannProb_def, div_mul_eq_mul_div, mul_assoc]
    have hswap : (∑' n : Fin d →₀ ℕ, B.boltzmannProb t n * ∑ j : Fin d, (n j : ℝ) * u j) =
        ∑' n : Fin d →₀ ℕ, ∑ j : Fin d, B.boltzmannProb t n * (n j : ℝ) * u j :=
      tsum_congr fun n ↦ by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hswap, Summable.tsum_finsetSum fun j _ ↦ hj j]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [tsum_mul_right, cumulantGrad_apply]
  have hs0 := summable_boltzmannProb_mul_linear_pow ht u 0
  have hs1 := summable_boltzmannProb_mul_linear_pow ht u 1
  have hs2 := summable_boltzmannProb_mul_linear_pow ht u 2
  have hs3 := summable_boltzmannProb_mul_linear_pow ht u 3
  have hcw_eq : ∀ n : Fin d →₀ ℕ,
      (∑ j : Fin d, ((n j : ℝ) - B.cumulantGrad t j) * u j) = w n - Z 1 0 := fun n ↦ by
    simp only [sub_mul, Finset.sum_sub_distrib, hm1, w]
  constructor
  · rw [hg_eq 2 (by norm_num)]
    change iteratedDeriv 2 (Real.log ∘ Z 0) 0 = _
    rw [hZ_comp2, hlog_d2, hlog_d1, hZ_d1 0, hZ_d2 0, tsum_boltzmannProb_mul_centered_sq ht u]
    have hZ2_eq : Z 2 0 - (Z 1 0) ^ 2 =
        ∑' n : Fin d →₀ ℕ, B.boltzmannProb t n * (w n - Z 1 0) ^ 2 := by
      have hexp : ∀ n : Fin d →₀ ℕ, B.boltzmannProb t n * (w n - Z 1 0) ^ 2 =
          B.boltzmannProb t n * (w n) ^ 2 - 2 * Z 1 0 * (B.boltzmannProb t n * (w n) ^ 1) +
            (Z 1 0) ^ 2 * (B.boltzmannProb t n * (w n) ^ 0) := fun n ↦ by ring
      simp_rw [hexp]
      rw [(hs2.sub (hs1.mul_left (2 * Z 1 0))).tsum_add (hs0.mul_left ((Z 1 0) ^ 2)),
        hs2.tsum_sub (hs1.mul_left (2 * Z 1 0)), tsum_mul_left, tsum_mul_left]
      have h0 : (∑' n : Fin d →₀ ℕ, B.boltzmannProb t n * (w n) ^ 0) = 1 := by
        simpa [Z] using hZ0_one
      have h1 : (∑' n : Fin d →₀ ℕ, B.boltzmannProb t n * (w n) ^ 1) = Z 1 0 := by simp [Z]
      have h2 : (∑' n : Fin d →₀ ℕ, B.boltzmannProb t n * (w n) ^ 2) = Z 2 0 := by simp [Z]
      rw [h2, h1, h0]; ring
    simp_rw [hcw_eq]; rw [← hZ2_eq]; ring
  · rw [hg_eq 3 (by norm_num)]
    change iteratedDeriv 3 (Real.log ∘ Z 0) 0 = _
    rw [hZ_comp3, hlog_d3, hlog_d2, hlog_d1, hZ_d1 0, hZ_d2 0, hZ_d3]
    have hZ3_eq : Z 3 0 - 3 * Z 2 0 * Z 1 0 + 2 * (Z 1 0) ^ 3 =
        ∑' n : Fin d →₀ ℕ, B.boltzmannProb t n * (w n - Z 1 0) ^ 3 := by
      have hexp : ∀ n : Fin d →₀ ℕ, B.boltzmannProb t n * (w n - Z 1 0) ^ 3 =
          B.boltzmannProb t n * (w n) ^ 3 - 3 * Z 1 0 * (B.boltzmannProb t n * (w n) ^ 2) +
            3 * (Z 1 0) ^ 2 * (B.boltzmannProb t n * (w n) ^ 1) -
            (Z 1 0) ^ 3 * (B.boltzmannProb t n * (w n) ^ 0) := fun n ↦ by ring
      simp_rw [hexp]
      rw [((hs3.sub (hs2.mul_left (3 * Z 1 0))).add (hs1.mul_left (3 * (Z 1 0) ^ 2))).tsum_sub
          (hs0.mul_left ((Z 1 0) ^ 3)),
        (hs3.sub (hs2.mul_left (3 * Z 1 0))).tsum_add (hs1.mul_left (3 * (Z 1 0) ^ 2)),
        hs3.tsum_sub (hs2.mul_left (3 * Z 1 0)), tsum_mul_left, tsum_mul_left, tsum_mul_left]
      have h0 : (∑' n : Fin d →₀ ℕ, B.boltzmannProb t n * (w n) ^ 0) = 1 := by
        simpa [Z] using hZ0_one
      have h1 : (∑' n : Fin d →₀ ℕ, B.boltzmannProb t n * (w n) ^ 1) = Z 1 0 := by simp [Z]
      have h2 : (∑' n : Fin d →₀ ℕ, B.boltzmannProb t n * (w n) ^ 2) = Z 2 0 := by simp [Z]
      have h3 : (∑' n : Fin d →₀ ℕ, B.boltzmannProb t n * (w n) ^ 3) = Z 3 0 := by simp [Z]
      rw [h0, h1, h2, h3]; ring
    rw [six_mul_cumulantCubicPoly_eq_tsum_centered_cube ht u]
    simp_rw [hcw_eq]; rw [← hZ3_eq]; ring

/-- Directional second derivative of the cumulant generating function along $s \mapsto t + s u$:
$\left.\frac{d^2}{ds^2}\right|_{s=0} \Lambda_B(t + s u) = u^{\mathsf{T}} H_B(t) u$. -/
theorem iteratedDeriv_two_cumulantGF_line {d : ℕ} {B : MvPowerSeries (Fin d) ℝ}
    [B.HasNonnegCoeffs] (hB : B ≠ 0) {t : Fin d → ℝ} (ht : t ∈ B.logConvDomain)
    (u : Fin d → ℝ) :
    iteratedDeriv 2 (fun s : ℝ ↦ B.cumulantGF (t + s • u)) 0 =
      dotProduct u ((B.cumulantHessian t).mulVec u) :=
  (iteratedDeriv_two_three_cumulantGF_line hB ht u).1

/-- Directional third derivative of the cumulant generating function along $s \mapsto t + s u$:
$\left.\frac{d^3}{ds^3}\right|_{s=0} \Lambda_B(t + s u) = 6 \, \Phi_{3,B}(t; u)$. -/
theorem iteratedDeriv_three_cumulantGF_line {d : ℕ} {B : MvPowerSeries (Fin d) ℝ}
    [B.HasNonnegCoeffs] (hB : B ≠ 0) {t : Fin d → ℝ} (ht : t ∈ B.logConvDomain)
    (u : Fin d → ℝ) :
    iteratedDeriv 3 (fun s : ℝ ↦ B.cumulantGF (t + s • u)) 0 = 6 * B.cumulantCubicPoly t u :=
  (iteratedDeriv_two_three_cumulantGF_line hB ht u).2

/-!
### Section 2: Torus Smoothness and Complex Directional Derivatives
-/

/-- Formal partial-derivative evaluation
$(\nabla_{\mathrm{real}} A)_j(x) = \sum_n a_n n_j \prod_\ell x_\ell^{(n - e_j)_\ell}$ of a real
$d$-variate power series $A$ at $x \in \mathbb{R}^d$. -/
noncomputable def evalRealGrad {d : ℕ} (A : MvPowerSeries (Fin d) ℝ) (x : Fin d → ℝ) (j : Fin d) :
    ℝ :=
  ∑' n : Fin d →₀ ℕ, MvPowerSeries.coeff n A * (n j : ℝ) *
    ∏ l : Fin d, x l ^ (n l - (Finsupp.single j 1 : Fin d →₀ ℕ) l)

/-- Unfolding definition of `MvPowerSeries.evalRealGrad`. -/
theorem evalRealGrad_def {d : ℕ} (A : MvPowerSeries (Fin d) ℝ) (x : Fin d → ℝ) (j : Fin d) :
    A.evalRealGrad x j = ∑' n : Fin d →₀ ℕ, MvPowerSeries.coeff n A * (n j : ℝ) *
      ∏ l : Fin d, x l ^ (n l - (Finsupp.single j 1 : Fin d →₀ ℕ) l) := by rfl

@[simp]
theorem evalRealGrad_coe_mvPolynomial {d : ℕ} (P : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ)
    (j : Fin d) :
    (P : MvPowerSeries (Fin d) ℝ).evalRealGrad x j =
      MvPolynomial.eval x (MvPolynomial.pderiv j P) := by
  rw [evalRealGrad_def, tsum_eq_sum (s := P.support)]
  · conv_rhs => rw [MvPolynomial.as_sum (p := P)]
    simp only [map_sum, MvPolynomial.pderiv_monomial, MvPolynomial.eval_monomial,
      MvPolynomial.coeff_coe]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hprod : (n - Finsupp.single j 1).prod (fun l e ↦ x l ^ e) =
        ∏ l : Fin d, x l ^ (n l - (Finsupp.single j 1 : Fin d →₀ ℕ) l) := by
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]; rfl
    rw [hprod]
  · intro n hn
    have hc : MvPowerSeries.coeff n (P : MvPowerSeries (Fin d) ℝ) = 0 := by
      rw [MvPolynomial.coeff_coe]; exact MvPolynomial.notMem_support_iff.mp hn
    simp [hc]

private lemma norm_iteratedFDeriv_cexp_linear_le {d : ℕ} (n : Fin d →₀ ℕ) (θ : Fin d → ℝ)
    (k : ℕ) :
    ‖iteratedFDeriv ℝ k
        (fun y : Fin d → ℝ ↦ Complex.exp (∑ j : Fin d, Complex.I * (n j : ℂ) * (y j : ℂ))) θ‖ ≤
      (∑ j : Fin d, (n j : ℝ)) ^ k := by
  let L : (Fin d → ℝ) →L[ℝ] ℂ := ∑ j : Fin d, (Complex.I * (n j : ℂ)) •
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) j))
  have hL_apply : ∀ y : Fin d → ℝ, L y = ∑ j : Fin d, Complex.I * (n j : ℂ) * (y j : ℂ) :=
    fun y ↦ by simp [L, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_assoc]
  have hL_norm : ‖L‖ ≤ ∑ j : Fin d, (n j : ℝ) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
    refine mul_le_of_le_one_right (Nat.cast_nonneg _)
      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_)
    simpa [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      ContinuousLinearMap.proj_apply, Complex.norm_real, Real.norm_eq_abs] using norm_le_pi_norm y j
  rw [show (fun y : Fin d → ℝ ↦ Complex.exp (∑ j : Fin d, Complex.I * (n j : ℂ) * (y j : ℂ))) =
      Complex.exp ∘ L from funext fun y ↦ by simp [hL_apply]]
  refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_right_le L (Complex.contDiff_exp (𝕜 := ℝ)) θ
    (i := k) (mod_cast le_top)).trans ?_
  have hcexp_c : ‖iteratedFDeriv ℝ k Complex.exp (L θ)‖ ≤ 1 := by
    have hcd_k : ContDiffAt ℂ k Complex.exp (L θ) :=
      Complex.contDiff_exp.contDiffAt.of_le le_top
    have hres := hcd_k.restrictScalars_iteratedFDeriv (𝕜 := ℝ)
    have hnorm_res : ‖iteratedFDeriv ℝ k Complex.exp (L θ)‖ =
        ‖iteratedFDeriv ℂ k Complex.exp (L θ)‖ := by
      have := congr_arg norm hres.symm
      simpa [Function.comp_apply, ContinuousMultilinearMap.norm_restrictScalars] using this
    rw [hnorm_res, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate,
      Complex.iter_deriv_exp, hL_apply, Complex.norm_exp]
    have hre : (∑ j : Fin d, Complex.I * (n j : ℂ) * (θ j : ℂ)).re = 0 := by simp [Complex.mul_re]
    rw [hre, Real.exp_zero]
  exact (mul_le_mul hcexp_c (pow_le_pow_left₀ (norm_nonneg L) hL_norm k)
    (pow_nonneg (norm_nonneg L) k) zero_le_one).trans_eq (one_mul _)

/-- Smoothness on the torus: for any real $d$-variate power series $A$ converging near
$\zeta \in [0, \infty)^d$, the map $\theta \mapsto A(\zeta e^{i\theta})$ is $C^\infty$ on
$\mathbb{R}^d$. -/
theorem contDiff_evalComplex_torusPoint {d : ℕ} {A : MvPowerSeries (Fin d) ℝ}
    {ζ : Fin d → ℝ} (hζ : ∀ j, 0 ≤ ζ j) (hconv : A.ConvergesNear ζ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun θ : Fin d → ℝ ↦ A.evalComplex (Complex.torusPoint ζ θ)) := by
  rcases exists_radius_pos_of_convergesNear hconv with ⟨R, hlt, _, hR⟩
  have hlt_nn : ∀ j, ζ j < R j := fun j ↦ by simpa [abs_of_nonneg (hζ j)] using hlt j
  let f : (Fin d →₀ ℕ) → (Fin d → ℝ) → ℂ := fun n θ ↦
    ((MvPowerSeries.coeff n A : ℝ) : ℂ) * (∏ j : Fin d, (ζ j : ℂ) ^ (n j)) *
      Complex.exp (∑ j : Fin d, Complex.I * (n j : ℂ) * (θ j : ℂ))
  have hf_cd : ∀ n : Fin d →₀ ℕ, ContDiff ℝ (⊤ : ℕ∞) (f n) := fun n ↦
    contDiff_const.mul (Complex.contDiff_exp.comp (ContDiff.sum fun j _ ↦ contDiff_const.mul
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (ι := Fin d)
        (φ := fun _ ↦ ℝ) j)).contDiff))
  let v : ℕ → (Fin d →₀ ℕ) → ℝ := fun k n ↦
    |MvPowerSeries.coeff n A| * (∑ j : Fin d, (n j : ℝ)) ^ k * ∏ j : Fin d, ζ j ^ (n j)
  have hf_le : ∀ (k : ℕ) (n : Fin d →₀ ℕ) (θ : Fin d → ℝ),
      (k : ℕ∞) ≤ (⊤ : ℕ∞) → ‖iteratedFDeriv ℝ k (f n) θ‖ ≤ v k n := by
    intro k n θ _
    let c : ℂ := ((MvPowerSeries.coeff n A : ℝ) : ℂ) * ∏ j : Fin d, (ζ j : ℂ) ^ (n j)
    have hcd : ContDiffAt ℝ k (fun y : Fin d → ℝ ↦
        Complex.exp (∑ j : Fin d, Complex.I * (n j : ℂ) * (y j : ℂ))) θ :=
      ((Complex.contDiff_exp.comp (ContDiff.sum fun j _ ↦ contDiff_const.mul
        (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (ι := Fin d)
          (φ := fun _ ↦ ℝ) j)).contDiff) : ContDiff ℝ (⊤ : ℕ∞) _).contDiffAt).of_le
        (mod_cast le_top)
    rw [show f n = fun y ↦ c •
        Complex.exp (∑ j : Fin d, Complex.I * (n j : ℂ) * (y j : ℂ)) from rfl,
      iteratedFDeriv_const_smul_apply' hcd, norm_smul]
    have hc_norm : ‖c‖ = |MvPowerSeries.coeff n A| * ∏ j : Fin d, ζ j ^ (n j) := by
      simp [c, Complex.norm_real, Real.norm_eq_abs, norm_prod, abs_of_nonneg (hζ _)]
    rw [hc_norm]
    exact (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_cexp_linear_le n θ k)
      (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hζ j) _))).trans_eq
      (by simp [v]; ring)
  have htsum_cd : ContDiff ℝ (⊤ : ℕ∞) (fun θ : Fin d → ℝ ↦ ∑' n : Fin d →₀ ℕ, f n θ) :=
    contDiff_tsum hf_cd (fun k _ ↦ summable_abs_coeff_mul_sum_pow_mul_prod A hζ hlt_nn hR k) hf_le
  have hfun : (fun θ : Fin d → ℝ ↦ A.evalComplex (Complex.torusPoint ζ θ)) =
      fun θ : Fin d → ℝ ↦ ∑' n : Fin d →₀ ℕ, f n θ := by
    ext θ; rw [evalComplex_def]; refine tsum_congr fun n ↦ ?_
    simp only [f, Complex.torusPoint_apply, Complex.exp_sum, Finset.prod_mul_distrib, mul_pow,
      ← Complex.exp_natCast_mul, mul_assoc]
    congr 2; exact Finset.prod_congr rfl fun j _ ↦ congr_arg Complex.exp (by ring)
  rw [hfun]; exact htsum_cd

/-- Complex directional derivative on the torus: for any real series $A$ converging near
$\zeta \in [0, \infty)^d$ and any $t \in \mathbb{C}^d$,
$\left.\frac{d}{dy}\right|_{y=0} A(\zeta e^{i t y}) =
i \sum_j \zeta_j (\nabla_{\mathrm{real}} A)_j(\zeta) t_j$. -/
theorem hasDerivAt_evalComplex_exp_mul {d : ℕ} {A : MvPowerSeries (Fin d) ℝ}
    {ζ : Fin d → ℝ} (hζ : ∀ j, 0 ≤ ζ j) (hconv : A.ConvergesNear ζ) (t : Fin d → ℂ) :
    HasDerivAt
      (fun y : ℝ ↦
        A.evalComplex (fun j : Fin d ↦ (ζ j : ℂ) * Complex.exp (Complex.I * t j * (y : ℂ))))
      (Complex.I * ∑ j : Fin d, ((ζ j * A.evalRealGrad ζ j : ℝ) : ℂ) * t j) 0 := by
  rcases exists_radius_pos_of_convergesNear hconv with ⟨R, hlt, hR_pos, hR⟩
  have hlt_nn : ∀ j, ζ j < R j := fun j ↦ by simpa [abs_of_nonneg (hζ j)] using hlt j
  obtain ⟨δ, hδ_pos, hζR⟩ := exists_shift_of_lt hζ hlt_nn
  set T : ℝ := ∑ j : Fin d, ‖t j‖
  let ε : ℝ := (δ / 2) / (T + 1)
  have hε_pos : 0 < ε := div_pos (half_pos hδ_pos) (by positivity)
  let g : (Fin d →₀ ℕ) → ℝ → ℂ := fun n y ↦
    ((MvPowerSeries.coeff n A : ℝ) : ℂ) * (∏ j : Fin d, (ζ j : ℂ) ^ (n j)) *
      Complex.exp (∑ j : Fin d, Complex.I * (n j : ℂ) * t j * (y : ℂ))
  let g' : (Fin d →₀ ℕ) → ℝ → ℂ := fun n y ↦
    ((MvPowerSeries.coeff n A : ℝ) : ℂ) * (∏ j : Fin d, (ζ j : ℂ) ^ (n j)) *
      ((∑ j : Fin d, Complex.I * (n j : ℂ) * t j) *
        Complex.exp (∑ j : Fin d, Complex.I * (n j : ℂ) * t j * (y : ℂ)))
  let u : (Fin d →₀ ℕ) → ℝ := fun n ↦
    T * (|MvPowerSeries.coeff n A| * (∑ j : Fin d, (n j : ℝ)) *
      ∏ j : Fin d, (R j * Real.exp (-(δ / 2))) ^ (n j))
  have hu : Summable u := by
    have hlt' : ∀ j : Fin d, R j * Real.exp (-(δ / 2)) < R j := fun j ↦ by
      have : Real.exp (-(δ / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      simpa using mul_lt_mul_of_pos_left this (hR_pos j)
    refine ((summable_abs_coeff_mul_sum_pow_mul_prod A
      (fun j ↦ mul_nonneg (hR_pos j).le (Real.exp_pos _).le) hlt' hR 1).mul_left T).congr
      fun n ↦ by simp [u]
  have hderiv : ∀ n y, y ∈ Metric.ball (0 : ℝ) ε → HasDerivAt (g n) (g' n y) y := fun n y _ ↦ by
    let c : ℂ := ∑ j : Fin d, Complex.I * (n j : ℂ) * t j
    have hlin : HasDerivAt (fun z : ℝ ↦ c * (z : ℂ)) c y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul c
    have hexp := (hlin.cexp).const_mul (((MvPowerSeries.coeff n A : ℝ) : ℂ) *
      ∏ j : Fin d, (ζ j : ℂ) ^ (n j))
    convert hexp using 1
    · ext z; simp only [g, c, Finset.sum_mul]
    · dsimp only [g', c]; rw [← Finset.sum_mul, mul_comm c _]
  have hbound : ∀ n y, y ∈ Metric.ball (0 : ℝ) ε → ‖g' n y‖ ≤ u n := fun n y hy ↦ by
    have hy_lt : |y| < ε := by simpa [Metric.mem_ball, Real.dist_eq, sub_zero] using hy
    have hc_le : ‖∑ j : Fin d, Complex.I * (n j : ℂ) * t j‖ ≤ T * ∑ j : Fin d, (n j : ℝ) := by
      calc ‖∑ j : Fin d, Complex.I * (n j : ℂ) * t j‖
          ≤ ∑ j : Fin d, ‖Complex.I * (n j : ℂ) * t j‖ := norm_sum_le _ _
        _ = ∑ j : Fin d, (n j : ℝ) * ‖t j‖ := Finset.sum_congr rfl fun j _ ↦ by
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_natCast]
        _ ≤ T * ∑ j : Fin d, (n j : ℝ) := abs_sum_mul_le_sum_norm_mul t n
    have hexp_le : ‖Complex.exp (∑ j : Fin d, Complex.I * (n j : ℂ) * t j * (y : ℂ))‖ ≤
        Real.exp ((δ / 2) * ∑ j : Fin d, (n j : ℝ)) := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
      rw [← Finset.sum_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc ‖∑ j : Fin d, Complex.I * (n j : ℂ) * t j‖ * |y|
          ≤ (T * ∑ j : Fin d, (n j : ℝ)) * ε :=
            mul_le_mul hc_le hy_lt.le (abs_nonneg _) (by positivity)
        _ ≤ ((T + 1) * ∑ j : Fin d, (n j : ℝ)) * ((δ / 2) / (T + 1)) := by gcongr; linarith
        _ = (δ / 2) * ∑ j : Fin d, (n j : ℝ) := by field_simp [show T + 1 ≠ 0 by positivity]
    have hprod_le : (∏ j : Fin d, ζ j ^ (n j)) * Real.exp ((δ / 2) * ∑ j : Fin d, (n j : ℝ)) ≤
        ∏ j : Fin d, (R j * Real.exp (-(δ / 2))) ^ (n j) := by
      have hfac : ∀ j : Fin d, ζ j * Real.exp (δ / 2) ≤ R j * Real.exp (-(δ / 2)) := fun j ↦ by
        calc ζ j * Real.exp (δ / 2) ≤ (R j * Real.exp (-δ)) * Real.exp (δ / 2) :=
              mul_le_mul_of_nonneg_right (hζR j) (Real.exp_pos _).le
          _ = R j * Real.exp (-(δ / 2)) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      refine (le_of_eq ?_).trans (Finset.prod_le_prod₀
        (fun j _ ↦ pow_nonneg (mul_nonneg (hζ j) (Real.exp_pos _).le) _)
        (fun j _ ↦ pow_le_pow_left₀ (mul_nonneg (hζ j) (Real.exp_pos _).le) (hfac j) _))
      simp only [mul_pow, Finset.prod_mul_distrib, ← Real.exp_natCast_mul, ← Real.exp_sum]
      congr 2; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hc_norm : ‖((MvPowerSeries.coeff n A : ℝ) : ℂ) * ∏ j : Fin d, (ζ j : ℂ) ^ (n j)‖ =
        |MvPowerSeries.coeff n A| * ∏ j : Fin d, ζ j ^ (n j) := by
      simp [Complex.norm_real, Real.norm_eq_abs, norm_prod, abs_of_nonneg (hζ _)]
    rw [show g' n y = _ from rfl, norm_mul, hc_norm, norm_mul]
    calc |MvPowerSeries.coeff n A| * (∏ j : Fin d, ζ j ^ (n j)) *
          (‖∑ j : Fin d, Complex.I * (n j : ℂ) * t j‖ *
            ‖Complex.exp (∑ j : Fin d, Complex.I * (n j : ℂ) * t j * (y : ℂ))‖)
        ≤ |MvPowerSeries.coeff n A| * (∏ j : Fin d, ζ j ^ (n j)) *
            ((T * ∑ j : Fin d, (n j : ℝ)) * Real.exp ((δ / 2) * ∑ j : Fin d, (n j : ℝ))) := by
          gcongr
          exact mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hζ j) _)
      _ = T * (|MvPowerSeries.coeff n A| * (∑ j : Fin d, (n j : ℝ)) *
            ((∏ j : Fin d, ζ j ^ (n j)) * Real.exp ((δ / 2) * ∑ j : Fin d, (n j : ℝ)))) := by ring
      _ ≤ u n := by dsimp [u]; gcongr
  have hζ_conv : A.OnClosedPolydisc ζ :=
    hR.mono fun j ↦ by rw [abs_of_nonneg (hζ j), abs_of_pos (hR_pos j)]; exact (hlt_nn j).le
  have hg0 : Summable (fun n : Fin d →₀ ℕ ↦ g n 0) := by
    rw [onClosedPolydisc_def] at hζ_conv
    refine Summable.of_norm_bounded hζ_conv fun n ↦ ?_
    simp [g, Complex.norm_real, Real.norm_eq_abs, norm_prod, abs_of_nonneg (hζ _)]
  have hderiv0 := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) ε).isPreconnected hderiv hbound (Metric.mem_ball_self hε_pos) hg0
    (Metric.mem_ball_self hε_pos)
  have hfun_eq : (fun y : ℝ ↦ ∑' n : Fin d →₀ ℕ, g n y) =
      fun y : ℝ ↦ A.evalComplex
        (fun j : Fin d ↦ (ζ j : ℂ) * Complex.exp (Complex.I * t j * (y : ℂ))) := by
    ext y; rw [evalComplex_def]; refine tsum_congr fun n ↦ ?_
    simp only [g, Complex.exp_sum, Finset.prod_mul_distrib, mul_pow, ← Complex.exp_natCast_mul,
      mul_assoc]
    congr 2; exact Finset.prod_congr rfl fun j _ ↦ congr_arg Complex.exp (by ring)
  rw [hfun_eq] at hderiv0; convert hderiv0 using 1
  have hterm_eq : ∀ (n : Fin d →₀ ℕ) (j : Fin d),
      ((MvPowerSeries.coeff n A * (n j : ℝ) * ∏ l : Fin d, ζ l ^ (n l -
          (Finsupp.single j 1 : Fin d →₀ ℕ) l) : ℝ) : ℂ) * (ζ j : ℂ) =
        ((MvPowerSeries.coeff n A : ℝ) : ℂ) * (∏ l : Fin d, (ζ l : ℂ) ^ (n l)) * (n j : ℂ) := by
    intro n j
    have hreal : (MvPowerSeries.coeff n A * (n j : ℝ) *
          ∏ l : Fin d, ζ l ^ (n l - (Finsupp.single j 1 : Fin d →₀ ℕ) l)) * ζ j =
        MvPowerSeries.coeff n A * (∏ l : Fin d, ζ l ^ (n l)) * (n j : ℝ) := by
      cases hn : n j with
      | zero => simp
      | succ m =>
        have hsplit : ∏ l : Fin d, ζ l ^ (n l) = ζ j *
            ∏ l : Fin d, ζ l ^ (n l - (Finsupp.single j 1 : Fin d →₀ ℕ) l) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), hn, Finsupp.single_eq_same,
            Nat.succ_sub_one, pow_succ', mul_assoc]
          congr 2; refine Finset.prod_congr rfl fun l hl ↦ ?_
          rw [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hl), tsub_zero]
        rw [hsplit]; ring
    simpa [Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_pow, Complex.ofReal_natCast]
      using congr_arg Complex.ofReal hreal
  have hs1 := summable_abs_coeff_mul_sum_pow_mul_prod A hζ hlt_nn hR 1
  let fj : Fin d → (Fin d →₀ ℕ) → ℂ := fun j n ↦
    Complex.I * (((MvPowerSeries.coeff n A : ℝ) : ℂ) *
      (∏ l : Fin d, (ζ l : ℂ) ^ (n l)) * (n j : ℂ)) * t j
  have hfj_sum : ∀ j : Fin d, Summable (fj j) := fun j ↦ by
    refine Summable.of_norm_bounded (hs1.mul_left ‖t j‖) fun n ↦ ?_
    simp only [fj, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      norm_prod, norm_pow, abs_of_nonneg (hζ _), Complex.norm_natCast, pow_one]
    have hle : (n j : ℝ) ≤ ∑ l : Fin d, (n l : ℝ) :=
      Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ j)
    calc |MvPowerSeries.coeff n A| * (∏ l : Fin d, ζ l ^ (n l)) * (n j : ℝ) * ‖t j‖
        = ‖t j‖ * (|MvPowerSeries.coeff n A| * (n j : ℝ) * ∏ l : Fin d, ζ l ^ (n l)) := by ring
      _ ≤ ‖t j‖ * (|MvPowerSeries.coeff n A| * (∑ l : Fin d, (n l : ℝ)) *
            ∏ l : Fin d, ζ l ^ (n l)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle (abs_nonneg _))
              (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hζ l) _)) (norm_nonneg _)
  have hg'0 : ∀ n : Fin d →₀ ℕ, g' n 0 = ∑ j : Fin d, fj j n := fun n ↦ by
    simp only [g', fj, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero, Complex.exp_zero,
      mul_one, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hg'0]
  rw [Summable.tsum_finsetSum fun j _ ↦ hfj_sum j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [evalRealGrad_def, ← tsum_mul_left, Complex.ofReal_tsum, ← tsum_mul_right, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  dsimp only [fj]; rw [← hterm_eq n j, Complex.ofReal_mul]; ring

/-!
### Section 3: Full-Rank Positive Definiteness and Strict Convexity on `logConvDomain`
-/

/-- Positive definiteness of the cumulant Hessian on `logConvDomain` under full support rank:
for any nonzero series $B$ with non-negative coefficients and full support rank, and any
$t \in \Psi_B$, the covariance matrix $H_B(t)$ is positive definite. -/
theorem posDef_cumulantHessian_of_hasFullRank_of_mem_logConvDomain {d : ℕ}
    {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs] (hB : B ≠ 0)
    (hrank : B.HasFullRank) {t : Fin d → ℝ} (ht : t ∈ B.logConvDomain) :
    (B.cumulantHessian t).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_cumulantHessian _ t)) fun u hu ↦ ?_
  have hid : star u ⬝ᵥ (B.cumulantHessian t).mulVec u =
      dotProduct u ((B.cumulantHessian t).mulVec u) := rfl
  rw [hid, tsum_boltzmannProb_mul_centered_sq ht u]
  let f : (Fin d →₀ ℕ) → ℝ := fun n ↦
    B.boltzmannProb t n * (∑ j : Fin d, ((n j : ℝ) - B.cumulantGrad t j) * u j) ^ 2
  have hf_nn : ∀ n : Fin d →₀ ℕ, 0 ≤ f n := fun n ↦
    mul_nonneg (boltzmannProb_nonneg t n) (sq_nonneg _)
  have hf_sum : Summable f := by
    set μu := ∑ j : Fin d, B.cumulantGrad t j * u j
    refine (((summable_boltzmannProb_mul_linear_pow ht u 2).sub
      ((summable_boltzmannProb_mul_linear_pow ht u 1).mul_left (2 * μu))).add
      ((summable_boltzmannProb_mul_linear_pow ht u 0).mul_left (μu ^ 2))).congr fun n ↦ ?_
    have hcw : (∑ j : Fin d, ((n j : ℝ) - B.cumulantGrad t j) * u j) =
        (∑ j : Fin d, (n j : ℝ) * u j) - μu := by simp [sub_mul, Finset.sum_sub_distrib, μu]
    simp only [f, hcw]; ring
  suffices ∃ n₀ : Fin d →₀ ℕ, 0 < f n₀ by
    rcases this with ⟨n₀, hn₀⟩
    exact lt_of_lt_of_le hn₀ (hf_sum.le_tsum n₀ fun n _ ↦ hf_nn n)
  by_contra hnone; push Not at hnone
  have hzero : ∀ n ∈ B.coeffSupport, ∑ j : Fin d, ((n j : ℝ) - B.cumulantGrad t j) * u j = 0 := by
    intro n hn
    have hprob_pos : 0 < B.boltzmannProb t n :=
      (boltzmannProb_pos_iff hB (mem_logConvDomain_iff.mp ht).onClosedPolydisc n).mpr hn
    have heq : f n = 0 := le_antisymm (hnone n) (hf_nn n)
    simpa [f, hprob_pos.ne'] using heq
  have horth : ∀ v ∈ B.diffSupport, ∑ j : Fin d, (v j : ℝ) * u j = 0 := by
    rintro v hv; rw [mem_diffSupport_iff] at hv; rcases hv with ⟨n, hn, m, hm, rfl⟩
    calc ∑ j : Fin d, (((n j : ℤ) - (m j : ℤ) : ℤ) : ℝ) * u j
        = (∑ j : Fin d, ((n j : ℝ) - B.cumulantGrad t j) * u j) -
            (∑ j : Fin d, ((m j : ℝ) - B.cumulantGrad t j) * u j) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
      _ = 0 := by rw [hzero n hn, hzero m hm, sub_self]
  exact hu (eq_zero_of_hasFullRank_of_forall_diffSupport_sum_mul_eq_zero hrank horth)

/-- Strict convexity of the cumulant generating function on `logConvDomain` under full support
rank. -/
theorem strictConvexOn_cumulantGF_of_hasFullRank {d : ℕ}
    {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs] (hrank : B.HasFullRank) :
    StrictConvexOn ℝ B.logConvDomain B.cumulantGF := by
  by_cases hd0 : d = 0
  · refine ⟨convex_logConvDomain B, fun x _ y _ hxy _ _ _ _ _ ↦ ?_⟩
    exfalso; apply hxy; ext j; exact Fin.elim0 (hd0 ▸ j)
  · have hB : B ≠ 0 := by
      intro h0; rw [hasFullRank_iff, h0, supportRank_zero] at hrank; exact hd0 hrank.symm
    refine ⟨convex_logConvDomain B, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
    set v : Fin d → ℝ := y - x
    have hv : v ≠ 0 := sub_ne_zero.mpr hxy.symm
    let φ : ℝ → ℝ := fun s ↦ B.cumulantGF (x + s • v)
    have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, x + s • v ∈ B.logConvDomain := fun s hs ↦ by
      have hcomb : x + s • v = (1 - s) • x + s • y := by ext j; simp [v]; ring
      rw [hcomb]; exact (convex_logConvDomain B) hx hy (sub_nonneg.mpr hs.2) hs.1 (by ring)
    have hφ_cd : ∀ s ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 φ s := fun s hs ↦ by
      have hcd : ContDiffAt ℝ (⊤ : ℕ∞) B.cumulantGF (x + s • v) :=
        (contDiffOn_cumulantGF hB).contDiffAt ((isOpen_logConvDomain B).mem_nhds (hmem s hs))
      have hline : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ ↦ x + z • v) :=
        contDiff_const.add (contDiff_id.smul contDiff_const)
      exact (hcd.comp s hline.contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
    have hφ_d2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < (deriv^[2] φ) s := fun s hs ↦ by
      have hid : (deriv^[2] φ) s =
          iteratedDeriv 2 (fun h : ℝ ↦ B.cumulantGF ((x + s • v) + h • v)) 0 := by
        rw [← iteratedDeriv_eq_iterate]
        have hev : φ =ᶠ[nhds s] fun z : ℝ ↦ B.cumulantGF ((x + s • v) + (z - s) • v) :=
          Filter.Eventually.of_forall fun z ↦ by dsimp only [φ]; congr 1; ext j; simp [sub_smul]
        rw [hev.iteratedDeriv_eq (𝕜 := ℝ)]
        simpa [sub_self] using congr_fun (iteratedDeriv_comp_sub_const 2
          (fun h : ℝ ↦ B.cumulantGF ((x + s • v) + h • v)) s) s
      rw [hid, iteratedDeriv_two_cumulantGF_line hB (hmem s hs) v]
      exact (posDef_cumulantHessian_of_hasFullRank_of_mem_logConvDomain hB hrank
        (hmem s hs)).dotProduct_mulVec_pos hv
    have hsc : StrictConvexOn ℝ (Set.Icc (0 : ℝ) 1) φ :=
      strictConvexOn_of_deriv2_pos' (convex_Icc 0 1)
        (fun s hs ↦ (hφ_cd s hs).continuousAt.continuousWithinAt) hφ_d2
    have hres := hsc.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      (by norm_num : (0 : ℝ) ≠ 1) ha hb hab
    have h0 : φ 0 = B.cumulantGF x := by simp [φ]
    have h1 : φ 1 = B.cumulantGF y := by simp [φ, v]
    have hmid : x + b • v = a • x + b • y := by
      ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v, Pi.sub_apply]
      rw [show a = 1 - b by linarith]; ring
    simpa [φ, h0, h1, hmid] using hres

/-- Global saddle-point strict optimality on `logConvDomain` under full support rank: if
$\nabla \Lambda_B(\tau) = \mu$ for $\tau \in \Psi_B$, then
$\Lambda_B(\tau) - \langle \mu, \tau \rangle < \Lambda_B(t) - \langle \mu, t \rangle$
for every $t \in \Psi_B \setminus \{\tau\}$. -/
theorem cumulantGF_sub_lt_of_cumulantGrad_eq_of_mem_logConvDomain {d : ℕ}
    {B : MvPowerSeries (Fin d) ℝ} [B.HasNonnegCoeffs] (hrank : B.HasFullRank)
    {τ μ t : Fin d → ℝ} (hτ_mem : τ ∈ B.logConvDomain) (ht_mem : t ∈ B.logConvDomain)
    (hτ : B.cumulantGrad τ = μ) (ht : t ≠ τ) :
    B.cumulantGF τ - ∑ j : Fin d, μ j * τ j < B.cumulantGF t - ∑ j : Fin d, μ j * t j := by
  by_cases hd0 : d = 0
  · exfalso; apply ht; ext j; exact Fin.elim0 (hd0 ▸ j)
  · have hB : B ≠ 0 := by
      intro h0; rw [hasFullRank_iff, h0, supportRank_zero] at hrank; exact hd0 hrank.symm
    set v : Fin d → ℝ := t - τ
    have hv : v ≠ 0 := sub_ne_zero.mpr ht
    let f : ℝ → ℝ := fun s ↦ B.cumulantGF (τ + s • v) - ∑ j : Fin d, μ j * (τ + s • v) j
    have hmem : ∀ s ∈ Set.Icc (0 : ℝ) 1, τ + s • v ∈ B.logConvDomain := fun s hs ↦ by
      have hcomb : τ + s • v = (1 - s) • τ + s • t := by ext j; simp [v]; ring
      rw [hcomb]; exact (convex_logConvDomain B) hτ_mem ht_mem (sub_nonneg.mpr hs.2) hs.1 (by ring)
    have hg_deriv : ∀ z : ℝ, τ + z • v ∈ B.logConvDomain →
        HasDerivAt (fun y : ℝ ↦ B.cumulantGF (τ + y • v))
          (∑ j : Fin d, B.cumulantGrad (τ + z • v) j * v j) z := by
      intro z hz
      have hL : HasDerivAt (fun y : ℝ ↦ τ + y • v) v z := by
        simpa using ((hasDerivAt_id z).smul_const v).const_add τ
      have hd : (∑ j : Fin d, B.cumulantGrad (τ + z • v) j •
          ContinuousLinearMap.proj (R := ℝ) (ι := Fin d) (φ := fun _ ↦ ℝ) j) v =
          ∑ j : Fin d, B.cumulantGrad (τ + z • v) j * v j := by
        simp [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      exact hd ▸ (hasFDerivAt_cumulantGF hB hz).comp_hasDerivAt z hL
    have hf_deriv_all : ∀ z : ℝ, τ + z • v ∈ B.logConvDomain →
        HasDerivAt f
          ((∑ j : Fin d, B.cumulantGrad (τ + z • v) j * v j) - ∑ j : Fin d, μ j * v j) z := by
      intro z hz
      have hlin : HasDerivAt (fun y : ℝ ↦ ∑ j : Fin d, μ j * (τ + y • v) j)
          (∑ j : Fin d, μ j * v j) z := by
        have h1 : (fun y : ℝ ↦ ∑ j : Fin d, μ j * (τ + y • v) j) =
            fun y : ℝ ↦ (∑ j : Fin d, μ j * τ j) + y * ∑ j : Fin d, μ j * v j := by
          ext y; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
            Finset.sum_add_distrib, Finset.mul_sum]; congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [h1]
        simpa using ((hasDerivAt_id z).mul_const (∑ j : Fin d, μ j * v j)).const_add
          (∑ j : Fin d, μ j * τ j)
      exact (hg_deriv z hz).sub hlin
    have hf_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f
        ((∑ j : Fin d, B.cumulantGrad (τ + s • v) j * v j) - ∑ j : Fin d, μ j * v j) s :=
      fun s hs ↦ hf_deriv_all s (hmem s hs)
    have hf_d2_pos : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 < deriv (deriv f) s := fun s hs ↦ by
      have hopen : (fun z : ℝ ↦ τ + z • v) ⁻¹' B.logConvDomain ∈ nhds s :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
          ((isOpen_logConvDomain B).mem_nhds (hmem s hs))
      have hid1 : deriv f =ᶠ[nhds s] fun z : ℝ ↦
          (∑ j : Fin d, B.cumulantGrad (τ + z • v) j * v j) - ∑ j : Fin d, μ j * v j := by
        filter_upwards [hopen] with z hz using (hf_deriv_all z hz).deriv
      have hid2 : deriv (fun z : ℝ ↦ B.cumulantGF (τ + z • v)) =ᶠ[nhds s] fun z : ℝ ↦
          ∑ j : Fin d, B.cumulantGrad (τ + z • v) j * v j := by
        filter_upwards [hopen] with z hz using (hg_deriv z hz).deriv
      have hid_eq : deriv (deriv f) s =
          iteratedDeriv 2 (fun h : ℝ ↦ B.cumulantGF ((τ + s • v) + h • v)) 0 := by
        rw [hid1.deriv_eq, show (fun z : ℝ ↦ (∑ j, B.cumulantGrad (τ + z • v) j * v j) -
            ∑ j, μ j * v j) = fun z : ℝ ↦ (∑ j, B.cumulantGrad (τ + z • v) j * v j) +
              (-∑ j, μ j * v j) from funext fun z ↦ sub_eq_add_neg _ _,
          deriv_add_const, ← hid2.deriv_eq]
        rw [show deriv (deriv (fun z : ℝ ↦ B.cumulantGF (τ + z • v))) s =
            iteratedDeriv 2 (fun z : ℝ ↦ B.cumulantGF (τ + z • v)) s from by
          rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]]
        have hev : (fun z : ℝ ↦ B.cumulantGF (τ + z • v)) =ᶠ[nhds s]
            fun z : ℝ ↦ B.cumulantGF ((τ + s • v) + (z - s) • v) :=
          Filter.Eventually.of_forall fun z ↦ by dsimp only; congr 1; ext j; simp [sub_smul]
        rw [hev.iteratedDeriv_eq (𝕜 := ℝ)]
        simpa [sub_self] using congr_fun (iteratedDeriv_comp_sub_const 2
          (fun h : ℝ ↦ B.cumulantGF ((τ + s • v) + h • v)) s) s
      rw [hid_eq, iteratedDeriv_two_cumulantGF_line hB (hmem s hs) v]
      exact (posDef_cumulantHessian_of_hasFullRank_of_mem_logConvDomain hB hrank
        (hmem s hs)).dotProduct_mulVec_pos hv
    have hdf_cont : ContinuousOn (deriv f) (Set.Icc 0 1) := fun s hs ↦
      ((differentiableAt_of_deriv_ne_zero (hf_d2_pos s hs).ne').continuousAt).continuousWithinAt
    have hdf_mono : StrictMonoOn (deriv f) (Set.Icc 0 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 1) hdf_cont fun s hs ↦
        hf_d2_pos s (interior_subset hs)
    have hdf0 : deriv f 0 = 0 := by
      rw [(hf_deriv 0 (Set.left_mem_Icc.mpr zero_le_one)).deriv]; simp [hτ]
    have hf_pos : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 0 < deriv f s := fun s hs ↦ by
      rw [← hdf0]
      exact hdf_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.Ioo_subset_Icc_self hs) hs.1
    have hf_cont : ContinuousOn f (Set.Icc 0 1) := fun s hs ↦
      (hf_deriv s hs).continuousAt.continuousWithinAt
    have hf_mono : StrictMonoOn f (Set.Icc 0 1) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 1) hf_cont fun s hs ↦ by
        rw [interior_Icc] at hs; exact hf_pos s hs
    have hlt_f := hf_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      zero_lt_one
    simpa [f, v] using hlt_f

end MvPowerSeries

end
