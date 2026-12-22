module

public import PaperLib.NumberTheory.ExponentialSum.ExponentPairOrder
public import PaperLib.NumberTheory.ExponentialSum.LegendreDualPhase
public import PaperLib.NumberTheory.ExponentialSum.StationaryPhaseMonomial

import PaperLib.NumberTheory.ExponentialSum.AProcess
import PaperLib.NumberTheory.ExponentialSum.StationaryPhase
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Van der Corput $B$-Process for Graham--Kolesnik Exponent Pairs

This module establishes the van der Corput $B$-process (truncated Poisson summation, quantitative
monomial stationary-phase evaluation, Legendre-dual phase transformation, and Abel summation by
parts) for finite-order Graham--Kolesnik exponent pairs (`CircleMethod.IsGKExponentPair`) under
standard Lean axioms, following S. W. Graham and G. Kolesnik, *Van der Corput's Method of
Exponential Sums* (Cambridge University Press, 1991), Chapter 3 (Lemma 3.6 and Theorem 3.1):

- **Quantitative $B$-process transformation**
  (`CircleMethod.norm_sum_Ioc_stdExp_sub_legendreDual_le`): for a fifth-order $s$-monomial phase
  $g$ on $[B, B + h]$ with $g'(B) < 0$ and integer endpoints $B \le M_1 < N \le B + h$, approximates
  $\sum_{M_1 < n \le N} e(g(n))$ by
  $$e(1 / 8) \sum_{\lfloor -g'(N) \rfloor < k < \lceil -g'(M_1) \rceil}
      \frac{e(\psi(k))}{\sqrt{g''(x(k))}}$$
  with explicit error $O_s(\sqrt{B / A} + 1 + \log(2 A + 2) + A^{-1})$, where
  $x = \mathrm{legendreInv}\;g\;B\;h$ and $\psi = \mathrm{legendreDualPhase}\;g\;B\;h$.
- **Van der Corput $B$-process step** (`CircleMethod.IsGKExponentPair.bProcess`): if
  $(\kappa, \lambda)$ is a finite-order Graham--Kolesnik exponent pair with
  $\lambda > 1/2$ or $\kappa = 1/2$, then $(\lambda - 1/2, \kappa + 1/2)$ is also a finite-order
  Graham--Kolesnik exponent pair.
- **Iterated exponent-pair witnesses**: unconditional derivations of
  $(2/7, 4/7) = B A^2 (1/2, 1/2)$, $(1/9, 13/18) = A B A^2 (1/2, 1/2)$,
  $(1/20, 33/40) = A^2 B A^2 (1/2, 1/2)$, $(13/40, 11/20) = B A^2 B A^2 (1/2, 1/2)$,
  $(13/106, 75/106) = A B A^2 B A^2 (1/2, 1/2)$, and
  $(11/53, 33/53) = B A B A^2 B A^2 (1/2, 1/2)$.

## Main declarations

- `CircleMethod.norm_sum_Ioc_stdExp_sub_legendreDual_le`
- `CircleMethod.IsGKExponentPair.bProcess`
- `CircleMethod.isGKExponentPair_two_sevenths_four_sevenths`
- `CircleMethod.isGKExponentPair_one_ninth_thirteen_eighteenths`
- `CircleMethod.isGKExponentPair_one_twentieth_thirtythree_fortieths`
- `CircleMethod.isGKExponentPair_thirteen_fortieths_eleven_twentieths`
- `CircleMethod.isGKExponentPair_thirteen_onehundredsixths_seventyfive_onehundredsixths`
- `CircleMethod.isGKExponentPair_eleven_fiftythirds_thirtythree_fiftythirds`

## References

* Joshua Stucky, *Certain floor function sums over powers*, arXiv:2208.05589 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace CircleMethod

/-! ### 1. Elementary Analytic and Summation Helpers -/

section ElementaryHelpers

private lemma log_le_rpow_div {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ x ^ δ / δ := by
  rw [le_div_iff₀ hδ, mul_comm, ← Real.log_rpow hx δ]
  exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx δ)).trans (by linarith)

private lemma one_add_log_two_mul_add_two_le {A δ : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ) :
    1 + Real.log (2 * A + 2) ≤ (1 + (4 : ℝ) ^ δ / δ) * A ^ δ := by
  have hA_pos : 0 < A := by linarith
  have h1 : Real.log (2 * A + 2) ≤ Real.log (4 * A) :=
    Real.log_le_log (by linarith) (by linarith)
  have h2 : Real.log (4 * A) ≤ (4 * A) ^ δ / δ := log_le_rpow_div (by positivity) hδ
  rw [Real.mul_rpow (by norm_num) hA_pos.le, mul_div_right_comm] at h2
  have h3 : (1 : ℝ) ≤ A ^ δ := Real.one_le_rpow hA hδ.le
  nlinarith

private lemma sum_range_succ_inv_add_le {N : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    ∑ j ∈ Finset.range (N + 1), 1 / ((j : ℝ) + δ) ≤ 1 / δ + 1 + Real.log ((N : ℝ) + 1) := by
  rw [Finset.sum_range_succ', Nat.cast_zero, zero_add]
  have htail : ∑ j ∈ Finset.range N, 1 / (((j + 1 : ℕ) : ℝ) + δ) ≤ (harmonic N : ℝ) := by
    have hhar : (harmonic N : ℝ) = ∑ j ∈ Finset.range N, (((j + 1 : ℕ) : ℝ))⁻¹ := by
      rw [harmonic, Finset.range_eq_Ico, Rat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp
    rw [hhar]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [one_div]
    exact inv_anti₀ (by positivity) (by linarith)
  have hlog : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 1) := by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · exact Real.log_le_log (by exact_mod_cast hN) (by linarith)
  linarith [htail, harmonic_le_one_add_log N, hlog]

private lemma sum_Icc_inv_dist_left_le {K_lo K_hi : ℤ} {α δ : ℝ}
    (hK : K_lo ≤ K_hi) (hα : α ≤ (K_lo : ℝ)) (hδ : 0 < δ) :
    ∑ k ∈ Finset.Icc K_lo K_hi, 1 / (|(k : ℝ) - α| + δ) ≤
      1 / δ + 1 + Real.log (((K_hi - K_lo).toNat : ℝ) + 1) := by
  set N : ℕ := (K_hi - K_lo).toNat
  have hN_cast : (N : ℤ) = K_hi - K_lo := Int.toNat_of_nonneg (by omega)
  have hbij : ∑ k ∈ Finset.Icc K_lo K_hi, 1 / (|(k : ℝ) - α| + δ) =
      ∑ j ∈ Finset.range (N + 1), 1 / (|((K_lo + (j : ℤ) : ℤ) : ℝ) - α| + δ) := by
    refine Finset.sum_nbij' (fun k : ℤ ↦ (k - K_lo).toNat) (fun j : ℕ ↦ K_lo + (j : ℤ))
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun j hj ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun k hk ↦ by have := Finset.mem_Icc.mp hk; omega)
      (fun j _ ↦ by omega)
      (fun k hk ↦ ?_)
    have h1 := Finset.mem_Icc.mp hk
    have heq : K_lo + (((k - K_lo).toNat : ℕ) : ℤ) = k := by omega
    rw [heq]
  rw [hbij]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (sum_range_succ_inv_add_le (N := N) hδ)
  have hge : (j : ℝ) ≤ |((K_lo + (j : ℤ) : ℤ) : ℝ) - α| := by
    have hnn : (j : ℝ) ≤ ((K_lo + (j : ℤ) : ℤ) : ℝ) - α := by push_cast; linarith
    exact hnn.trans (le_abs_self _)
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

private lemma sum_Icc_inv_dist_right_le {K_lo K_hi : ℤ} {β δ : ℝ}
    (hK : K_lo ≤ K_hi) (hβ : (K_hi : ℝ) ≤ β) (hδ : 0 < δ) :
    ∑ k ∈ Finset.Icc K_lo K_hi, 1 / (|β - (k : ℝ)| + δ) ≤
      1 / δ + 1 + Real.log (((K_hi - K_lo).toNat : ℝ) + 1) := by
  set N : ℕ := (K_hi - K_lo).toNat
  have hN_cast : (N : ℤ) = K_hi - K_lo := Int.toNat_of_nonneg (by omega)
  have hbij : ∑ k ∈ Finset.Icc K_lo K_hi, 1 / (|β - (k : ℝ)| + δ) =
      ∑ j ∈ Finset.range (N + 1), 1 / (|β - ((K_hi - (j : ℤ) : ℤ) : ℝ)| + δ) := by
    refine Finset.sum_nbij' (fun k : ℤ ↦ (K_hi - k).toNat) (fun j : ℕ ↦ K_hi - (j : ℤ))
      (fun k hk ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega))
      (fun j hj ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun k hk ↦ by have := Finset.mem_Icc.mp hk; omega)
      (fun j _ ↦ by omega)
      (fun k hk ↦ ?_)
    have h1 := Finset.mem_Icc.mp hk
    have heq : K_hi - (((K_hi - k).toNat : ℕ) : ℤ) = k := by omega
    rw [heq]
  rw [hbij]
  refine (Finset.sum_le_sum fun j _ ↦ ?_).trans (sum_range_succ_inv_add_le (N := N) hδ)
  have hge : (j : ℝ) ≤ |β - ((K_hi - (j : ℤ) : ℤ) : ℝ)| := by
    have hnn : (j : ℝ) ≤ β - ((K_hi - (j : ℤ) : ℤ) : ℝ) := by push_cast; linarith
    exact hnn.trans (le_abs_self _)
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

private lemma sum_Ioc_mul_eq_abel {K₁ : ℕ} (w : ℕ → ℝ) (z : ℕ → ℂ) :
    ∀ d : ℕ,
      ∑ k ∈ Finset.Ioc K₁ (K₁ + 1 + d), (w k : ℂ) * z k =
        (w (K₁ + 1 + d) : ℂ) * (∑ k ∈ Finset.Ioc K₁ (K₁ + 1 + d), z k) +
          ∑ k ∈ Finset.Ico (K₁ + 1) (K₁ + 1 + d),
            ((w k - w (k + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.Ioc K₁ k, z j)
  | 0 => by
    have hIoc : Finset.Ioc K₁ (K₁ + 1 + 0) = {K₁ + 1} := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_singleton]; omega
    simp [hIoc]
  | d + 1 => by
    set m : ℕ := K₁ + 1 + d
    have hIoc_step : ∀ f : ℕ → ℂ,
        ∑ k ∈ Finset.Ioc K₁ (m + 1), f k = (∑ k ∈ Finset.Ioc K₁ m, f k) + f (m + 1) := fun f ↦ by
      rw [show Finset.Ioc K₁ (m + 1) = insert (m + 1) (Finset.Ioc K₁ m) by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), add_comm]
    have hIco_step : ∀ f : ℕ → ℂ,
        ∑ k ∈ Finset.Ico (K₁ + 1) (m + 1), f k =
          (∑ k ∈ Finset.Ico (K₁ + 1) m, f k) + f m := fun f ↦ by
      rw [show Finset.Ico (K₁ + 1) (m + 1) = insert m (Finset.Ico (K₁ + 1) m) by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), add_comm]
    have ih := sum_Ioc_mul_eq_abel (K₁ := K₁) w z d
    rw [show K₁ + 1 + (d + 1) = m + 1 by omega, hIoc_step, ih, hIoc_step z, hIco_step]
    push_cast
    ring

private lemma norm_sum_Ioc_mul_le_abel {K₁ K₂ : ℕ} (hK : K₁ < K₂)
    (w : ℕ → ℝ) (z : ℕ → ℂ) {M : ℝ}
    (hpart : ∀ m : ℕ, K₁ ≤ m → m ≤ K₂ → ‖∑ j ∈ Finset.Ioc K₁ m, z j‖ ≤ M) :
    ‖∑ k ∈ Finset.Ioc K₁ K₂, (w k : ℂ) * z k‖ ≤
      (|w K₂| + ∑ k ∈ Finset.Ico (K₁ + 1) K₂, |w k - w (k + 1)|) * M := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show K₁ + 1 ≤ K₂ by omega)
  rw [sum_Ioc_mul_eq_abel]
  have h1 : ‖(w (K₁ + 1 + d) : ℂ) * (∑ k ∈ Finset.Ioc K₁ (K₁ + 1 + d), z k)‖ ≤
      |w (K₁ + 1 + d)| * M := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hpart _ (by omega) le_rfl) (abs_nonneg _)
  have h2 : ‖∑ k ∈ Finset.Ico (K₁ + 1) (K₁ + 1 + d),
        ((w k - w (k + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.Ioc K₁ k, z j)‖ ≤
      (∑ k ∈ Finset.Ico (K₁ + 1) (K₁ + 1 + d), |w k - w (k + 1)|) * M := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hkm := Finset.mem_Ico.mp hk
    exact mul_le_mul_of_nonneg_left (hpart k (by omega) (by omega)) (abs_nonneg _)
  calc ‖(w (K₁ + 1 + d) : ℂ) * (∑ k ∈ Finset.Ioc K₁ (K₁ + 1 + d), z k) +
          ∑ k ∈ Finset.Ico (K₁ + 1) (K₁ + 1 + d),
            ((w k - w (k + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.Ioc K₁ k, z j)‖
      ≤ ‖(w (K₁ + 1 + d) : ℂ) * (∑ k ∈ Finset.Ioc K₁ (K₁ + 1 + d), z k)‖ +
          ‖∑ k ∈ Finset.Ico (K₁ + 1) (K₁ + 1 + d),
            ((w k - w (k + 1) : ℝ) : ℂ) * (∑ j ∈ Finset.Ioc K₁ k, z j)‖ := norm_add_le _ _
    _ ≤ |w (K₁ + 1 + d)| * M +
          (∑ k ∈ Finset.Ico (K₁ + 1) (K₁ + 1 + d), |w k - w (k + 1)|) * M := add_le_add h1 h2
    _ = _ := by ring

private lemma norm_sum_Ioc_le_mul_of_step_bound {K₀ K₂ : ℕ} {f : ℕ → ℂ} {M_blk : ℝ}
    (hM : 0 ≤ M_blk)
    (hblk : ∀ a b : ℕ, K₀ ≤ a → a < b → b ≤ K₂ → b - a ≤ K₀ →
      ‖∑ k ∈ Finset.Ioc a b, f k‖ ≤ M_blk) :
    ∀ q m : ℕ, K₀ ≤ m → m ≤ K₂ → m ≤ K₀ + q * K₀ →
      ‖∑ k ∈ Finset.Ioc K₀ m, f k‖ ≤ (q : ℝ) * M_blk
  | 0, m, hm0, _, hmq => by
    have hmeq : m = K₀ := by omega
    subst hmeq; simp
  | q + 1, m, hm0, hm2, hmq => by
    by_cases hle : m ≤ K₀ + q * K₀
    · refine (norm_sum_Ioc_le_mul_of_step_bound hM hblk q m hm0 hm2 hle).trans ?_
      have hq : (q : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ q
      exact mul_le_mul_of_nonneg_right hq hM
    · push Not at hle
      set a : ℕ := K₀ + q * K₀
      have hsplit : Finset.Ioc K₀ m = Finset.Ioc K₀ a ∪ Finset.Ioc a m := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ioc K₀ a) (Finset.Ioc a m) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        simp only [Finset.mem_Ioc] at hk1 hk2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have h1 := norm_sum_Ioc_le_mul_of_step_bound hM hblk q a (by omega) (by omega) le_rfl
      have hlen_m : m - a ≤ K₀ := Nat.sub_le_of_le_add
        (hmq.trans_eq (by dsimp only [a]; ring))
      have h2 := hblk a m (by omega) hle hm2 hlen_m
      calc ‖(∑ k ∈ Finset.Ioc K₀ a, f k) + ∑ k ∈ Finset.Ioc a m, f k‖
          ≤ ‖∑ k ∈ Finset.Ioc K₀ a, f k‖ + ‖∑ k ∈ Finset.Ioc a m, f k‖ := norm_add_le _ _
        _ ≤ (q : ℝ) * M_blk + M_blk := add_le_add h1 h2
        _ = ((q + 1 : ℕ) : ℝ) * M_blk := by push_cast; ring

private lemma contDiffAt_iteratedDeriv_top {g : ℝ → ℝ} {t : ℝ} (hg : ContDiffAt ℝ ⊤ g t) :
    ∀ k : ℕ, ContDiffAt ℝ ⊤ (iteratedDeriv k g) t
  | 0 => by simpa [iteratedDeriv_zero] using hg
  | k + 1 => by
    rw [iteratedDeriv_succ]
    exact (contDiffAt_iteratedDeriv_top hg k).derivWithin (by simp)

private lemma iteratedDeriv_two_add_linear {g : ℝ → ℝ} {y x : ℝ}
    (hd1 : deriv g x ≠ 0) (hd2 : iteratedDeriv 2 g x ≠ 0) :
    iteratedDeriv 2 (fun t ↦ g t + y * t) x = iteratedDeriv 2 g x := by
  have hdiff_d1 : DifferentiableAt ℝ (deriv g) x :=
    differentiableAt_of_deriv_ne_zero (by simpa [iteratedDeriv_succ, iteratedDeriv_one] using hd2)
  have hev_d1 : deriv (fun t ↦ g t + y * t) =ᶠ[𝓝 x] fun t ↦ deriv g t + y := by
    filter_upwards [hdiff_d1.continuousAt.eventually_ne hd1] with t ht
    exact ((differentiableAt_of_deriv_ne_zero ht).hasDerivAt.add
      (by simpa using (hasDerivAt_id t).const_mul y)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
    Filter.EventuallyEq.deriv_eq hev_d1, deriv_add_const]

end ElementaryHelpers

/-! ### 2. Monomial Derivative Bounds and Amplitude Weight Variation -/

section MonomialDerivativesAndWeights

private lemma monomial_neg_bounds_order5 {g : ℝ → ℝ} {B h s A ε : ℝ}
    (hB : 0 < B) (hh0 : 0 ≤ h) (hhB : h ≤ B) (hA : 0 < A) (hε1 : ε ≤ 1 / 2)
    (hg : HasMonomialSmoothScaleOrder 5 g B h s A ε) (hneg : deriv g B < 0) :
    ∀ x ∈ Set.Icc B (B + h),
      (1 / 2 : ℝ) * (2 : ℝ) ^ (-s) * A ≤ -deriv g x ∧
        -deriv g x ≤ (3 / 2 : ℝ) * A ∧
        s * (2 : ℝ) ^ (-(s + 2)) * (A / B) ≤ iteratedDeriv 2 g x ∧
        |iteratedDeriv 3 g x| ≤ (3 / 2 : ℝ) * (s * (s + 1)) * (A / B ^ 2) := by
  rcases hasMonomialSmoothScaleOrder_iff.mp hg with ⟨hs, _, σ, hσ, hbd⟩
  have hBs : B ^ s * B ^ (-s) = 1 := by rw [← Real.rpow_add hB, add_neg_cancel, Real.rpow_zero]
  have hσ_neg : σ = -1 := by
    rcases hσ with rfl | rfl
    · exfalso
      have h0B := hbd 0 (by omega) B ⟨le_rfl, by linarith⟩
      simp only [zero_add, pow_zero, Finset.range_zero, Finset.prod_empty, mul_one, one_mul,
        Nat.cast_zero, add_zero, iteratedDeriv_one] at h0B
      have hmul : A * B ^ s * B ^ (-s) = A := by rw [mul_assoc, hBs, mul_one]
      rw [hmul, mul_assoc ε, hmul, abs_le] at h0B
      nlinarith
    · rfl
  subst hσ_neg
  have hrpow_ub : ∀ (p : ℕ) {x : ℝ}, x ∈ Set.Icc B (B + h) →
      B ^ s * x ^ (-(s + (p : ℝ))) ≤ B ^ (-(p : ℝ)) := fun p x hx ↦
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hB hx.1 (by linarith [Nat.cast_nonneg (α := ℝ) p]))
      (Real.rpow_nonneg hB.le s)).trans_eq (by rw [← Real.rpow_add hB]; ring_nf)
  have hrpow_lb : ∀ (p : ℕ) {x : ℝ}, x ∈ Set.Icc B (B + h) →
      (2 : ℝ) ^ (-(s + (p : ℝ))) * B ^ (-(p : ℝ)) ≤ B ^ s * x ^ (-(s + (p : ℝ))) := fun p x hx ↦ by
    calc (2 : ℝ) ^ (-(s + (p : ℝ))) * B ^ (-(p : ℝ))
        = B ^ s * ((2 : ℝ) ^ (-(s + (p : ℝ))) * B ^ (-(s + (p : ℝ)))) := by
          rw [mul_left_comm, ← Real.rpow_add hB]; ring_nf
      _ = B ^ s * (2 * B) ^ (-(s + (p : ℝ))) := by rw [Real.mul_rpow two_pos.le hB.le]
      _ ≤ B ^ s * x ^ (-(s + (p : ℝ))) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hB hx.1) (by linarith [hx.2, hhB])
            (by linarith [Nat.cast_nonneg (α := ℝ) p])) (Real.rpow_nonneg hB.le s)
  intro x hx
  have hx_pos : 0 < x := lt_of_lt_of_le hB hx.1
  have h0 := hbd 0 (by omega) x hx
  simp only [zero_add, pow_zero, Finset.range_zero, Finset.prod_empty, mul_one, Nat.cast_zero,
    add_zero, iteratedDeriv_one, abs_le] at h0
  have h1 := hbd 1 (by omega) x hx
  simp only [Nat.reduceAdd, pow_one, Finset.range_one, Finset.prod_singleton, Nat.cast_zero,
    add_zero, Nat.cast_one, abs_le] at h1
  have h2 := hbd 2 (by omega) x hx
  simp only [Nat.reduceAdd, Finset.prod_range_succ, Finset.range_zero, Finset.prod_empty,
    Nat.cast_zero, add_zero, one_mul, Nat.cast_one, Nat.cast_ofNat] at h2
  have hub0 := hrpow_ub 0 hx; have hlb0 := hrpow_lb 0 hx
  simp only [Nat.cast_zero, add_zero, neg_zero, Real.rpow_zero, mul_one] at hub0 hlb0
  have hub1 := hrpow_ub 1 hx; have hlb1 := hrpow_lb 1 hx
  simp only [Nat.cast_one, Real.rpow_neg_one] at hub1 hlb1
  have hub2 := hrpow_ub 2 hx
  rw [Nat.cast_ofNat, Real.rpow_neg hB.le, Real.rpow_two] at hub2
  have h2pow : (2 : ℝ) ^ (-(s + 2)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(s + 1)) := by
    rw [show -(s + 2) = (-1 : ℝ) + -(s + 1) by ring, Real.rpow_add two_pos, Real.rpow_neg_one]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hM0 : (2 : ℝ) ^ (-s) * A ≤ A * B ^ s * x ^ (-s) := by
      calc (2 : ℝ) ^ (-s) * A = A * (2 : ℝ) ^ (-s) := by ring
        _ ≤ A * (B ^ s * x ^ (-s)) := mul_le_mul_of_nonneg_left hlb0 hA.le
        _ = A * B ^ s * x ^ (-s) := by ring
    have hlo0 : (1 - ε) * (A * B ^ s * x ^ (-s)) ≤ -deriv g x := by linarith [h0.2]
    have hstep1 : (1 / 2 : ℝ) * ((2 : ℝ) ^ (-s) * A) ≤ (1 - ε) * ((2 : ℝ) ^ (-s) * A) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hstep2 : (1 - ε) * ((2 : ℝ) ^ (-s) * A) ≤ (1 - ε) * (A * B ^ s * x ^ (-s)) :=
      mul_le_mul_of_nonneg_left hM0 (by linarith)
    calc (1 / 2 : ℝ) * (2 : ℝ) ^ (-s) * A = (1 / 2 : ℝ) * ((2 : ℝ) ^ (-s) * A) := by ring
      _ ≤ (1 - ε) * (A * B ^ s * x ^ (-s)) := hstep1.trans hstep2
      _ ≤ -deriv g x := hlo0
  · have hM0 : A * B ^ s * x ^ (-s) ≤ A := by
      calc A * B ^ s * x ^ (-s) = A * (B ^ s * x ^ (-s)) := by ring
        _ ≤ A * 1 := mul_le_mul_of_nonneg_left hub0 hA.le
        _ = A := mul_one A
    have hhi0 : -deriv g x ≤ (1 + ε) * (A * B ^ s * x ^ (-s)) := by linarith [h0.1]
    exact hhi0.trans (mul_le_mul (by linarith) hM0 (by positivity) (by linarith))
  · have hM1 : (2 : ℝ) ^ (-(s + 1)) * (A / B) ≤ A * B ^ s * x ^ (-(s + 1)) := by
      calc (2 : ℝ) ^ (-(s + 1)) * (A / B) = A * ((2 : ℝ) ^ (-(s + 1)) * B⁻¹) := by
            rw [div_eq_mul_inv]; ring
        _ ≤ A * (B ^ s * x ^ (-(s + 1))) := mul_le_mul_of_nonneg_left hlb1 hA.le
        _ = A * B ^ s * x ^ (-(s + 1)) := by ring
    have hlo1 : (1 - ε) * s * (A * B ^ s * x ^ (-(s + 1))) ≤ iteratedDeriv 2 g x := by
      linarith [h1.1]
    have h1ms : 0 ≤ (1 - ε) * s := mul_nonneg (by linarith) hs.le
    calc s * (2 : ℝ) ^ (-(s + 2)) * (A / B)
        = (1 / 2 : ℝ) * s * ((2 : ℝ) ^ (-(s + 1)) * (A / B)) := by rw [h2pow]; ring
      _ ≤ (1 - ε) * s * (A * B ^ s * x ^ (-(s + 1))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hs.le) hM1 (by positivity) h1ms
      _ ≤ iteratedDeriv 2 g x := hlo1
  · have htri := abs_sub_abs_le_abs_sub (iteratedDeriv 3 g x)
      ((-1 : ℝ) * (-1 : ℝ) ^ 2 * (s * (s + 1)) * (A * B ^ s) * x ^ (-(s + 2)))
    have hmain : |(-1 : ℝ) * (-1 : ℝ) ^ 2 * (s * (s + 1)) * (A * B ^ s) * x ^ (-(s + 2))| =
        s * (s + 1) * (A * (B ^ s * x ^ (-(s + 2)))) := by
      rw [show (-1 : ℝ) * (-1 : ℝ) ^ 2 * (s * (s + 1)) * (A * B ^ s) * x ^ (-(s + 2)) =
          -(s * (s + 1) * (A * (B ^ s * x ^ (-(s + 2))))) by ring,
        abs_neg, abs_of_nonneg (by positivity)]
    have hhi2 : |iteratedDeriv 3 g x| ≤
        (1 + ε) * (s * (s + 1) * (A * (B ^ s * x ^ (-(s + 2))))) := by
      have : |iteratedDeriv 3 g x| -
          |(-1 : ℝ) * (-1 : ℝ) ^ 2 * (s * (s + 1)) * (A * B ^ s) * x ^ (-(s + 2))| ≤
          ε * (s * (s + 1)) * (A * B ^ s) * x ^ (-(s + 2)) := htri.trans h2
      rw [hmain] at this; linarith
    calc |iteratedDeriv 3 g x|
        ≤ (3 / 2 : ℝ) * (s * (s + 1) * (A * (B ^ 2)⁻¹)) :=
          hhi2.trans (mul_le_mul (by linarith)
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hub2 hA.le) (by positivity))
            (by positivity) (by positivity))
      _ = (3 / 2 : ℝ) * (s * (s + 1)) * (A / B ^ 2) := by rw [div_eq_mul_inv]; ring

private lemma dual_weight_val_and_hasDerivAt {g : ℝ → ℝ} {B h s A ε y : ℝ}
    (hB : 0 < B) (hh : 0 < h) (hhB : h ≤ B) (hA : 0 < A) (hε1 : ε ≤ 1 / 2)
    (hg : HasMonomialSmoothScaleOrder 5 g B h s A ε) (hneg : deriv g B < 0)
    (hy : y ∈ Set.Ioo (-deriv g (B + h)) (-deriv g B)) :
    let w : ℝ → ℝ := fun t ↦ (Real.sqrt (iteratedDeriv 2 g (legendreInv g B h t)))⁻¹
    let α₂ : ℝ := s * (2 : ℝ) ^ (-(s + 2))
    0 ≤ w y ∧ w y ≤ (Real.sqrt α₂)⁻¹ * Real.sqrt (B / A) ∧
      ∃ w' : ℝ, HasDerivAt w w' y ∧
        |w'| ≤ ((3 / 4 : ℝ) * s * (s + 1) / (α₂ ^ 2 * Real.sqrt α₂)) *
          (Real.sqrt (B / A) / A) := by
  have hs : 0 < s := (hasMonomialSmoothScaleOrder_iff.mp hg).1
  have hcd : ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)) := (hasMonomialSmoothScaleOrder_iff.mp hg).2.1
  set α₂ : ℝ := s * (2 : ℝ) ^ (-(s + 2))
  have hα₂_pos : 0 < α₂ := by positivity
  set x : ℝ := legendreInv g B h y
  have hx_Ioo : x ∈ Set.Ioo B (B + h) :=
    legendreInv_mem_Ioo (by omega) hB hh hA (by linarith) hg hneg hy
  have hx_Icc : x ∈ Set.Icc B (B + h) := ⟨hx_Ioo.1.le, hx_Ioo.2.le⟩
  obtain ⟨_, _, hd2_lo, hd3_hi⟩ :=
    monomial_neg_bounds_order5 hB hh.le hhB hA hε1 hg hneg x hx_Icc
  set u : ℝ := iteratedDeriv 2 g x
  have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hd2_lo
  have hsqrt_u_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hsqrt_ab_inv : (Real.sqrt (A / B))⁻¹ = Real.sqrt (B / A) := by
    rw [Real.sqrt_div hA.le, Real.sqrt_div hB.le, inv_div]
  have hw_le : (Real.sqrt u)⁻¹ ≤ (Real.sqrt α₂)⁻¹ * Real.sqrt (B / A) := by
    calc (Real.sqrt u)⁻¹
        ≤ (Real.sqrt (α₂ * (A / B)))⁻¹ := inv_anti₀ (by positivity) (Real.sqrt_le_sqrt hd2_lo)
      _ = (Real.sqrt α₂)⁻¹ * (Real.sqrt (A / B))⁻¹ := by
          rw [Real.sqrt_mul hα₂_pos.le, mul_inv]
      _ = (Real.sqrt α₂)⁻¹ * Real.sqrt (B / A) := by rw [hsqrt_ab_inv]
  have hcd_inv := contDiffOn_legendreInv (by omega) hB hh hA (by linarith) hg hneg
  have hhas_inv : HasDerivAt (legendreInv g B h) (-(u⁻¹)) y := by
    have hd := ((hcd_inv.contDiffAt (isOpen_Ioo.mem_nhds hy)).differentiableAt (by simp)).hasDerivAt
    rwa [deriv_legendreInv (by omega) hB hh hA (by linarith) hg hneg hy] at hd
  have hhas_d2 : HasDerivAt (iteratedDeriv 2 g) (iteratedDeriv 3 g x) x := by
    have hd := (contDiffAt_iteratedDeriv_top
      (hcd.contDiffAt (Icc_mem_nhds hx_Ioo.1 hx_Ioo.2)) 2).differentiableAt (by simp) |>.hasDerivAt
    rwa [← iteratedDeriv_succ] at hd
  have hhas_u : HasDerivAt (fun t ↦ iteratedDeriv 2 g (legendreInv g B h t))
      (iteratedDeriv 3 g x * -(u⁻¹)) y := hhas_d2.comp y hhas_inv
  have hhas_sq : HasDerivAt (fun t ↦ Real.sqrt (iteratedDeriv 2 g (legendreInv g B h t)))
      ((1 / (2 * Real.sqrt u)) * (iteratedDeriv 3 g x * -(u⁻¹))) y :=
    (Real.hasDerivAt_sqrt hu_pos.ne').comp y hhas_u
  have hhas_w : HasDerivAt (fun t ↦ (Real.sqrt (iteratedDeriv 2 g (legendreInv g B h t)))⁻¹)
      (-((1 / (2 * Real.sqrt u)) * (iteratedDeriv 3 g x * -(u⁻¹))) / (Real.sqrt u) ^ 2) y :=
    hhas_sq.inv hsqrt_u_pos.ne'
  set w' : ℝ := iteratedDeriv 3 g x / (2 * u ^ 2 * Real.sqrt u)
  have hw'_eq : -((1 / (2 * Real.sqrt u)) * (iteratedDeriv 3 g x * -(u⁻¹))) / (Real.sqrt u) ^ 2 =
      w' := by
    dsimp only [w']
    rw [Real.sq_sqrt hu_pos.le]
    field_simp [hu_pos.ne', hsqrt_u_pos.ne']
  rw [hw'_eq] at hhas_w
  have hden_lo : 2 * (α₂ * (A / B)) ^ 2 * Real.sqrt (α₂ * (A / B)) ≤ 2 * u ^ 2 * Real.sqrt u := by
    have hsq_le : (α₂ * (A / B)) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) hd2_lo 2
    have hrt_le : Real.sqrt (α₂ * (A / B)) ≤ Real.sqrt u := Real.sqrt_le_sqrt hd2_lo
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsq_le zero_le_two) hrt_le
      (by positivity) (by positivity)
  have hw'_bd : |w'| ≤ ((3 / 4 : ℝ) * s * (s + 1) / (α₂ ^ 2 * Real.sqrt α₂)) *
      (Real.sqrt (B / A) / A) := by
    dsimp only [w']
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * u ^ 2 * Real.sqrt u)]
    calc |iteratedDeriv 3 g x| / (2 * u ^ 2 * Real.sqrt u)
        ≤ ((3 / 2 : ℝ) * (s * (s + 1)) * (A / B ^ 2)) /
            (2 * (α₂ * (A / B)) ^ 2 * Real.sqrt (α₂ * (A / B))) :=
          div_le_div₀ (by positivity) hd3_hi (by positivity) hden_lo
      _ = ((3 / 4 : ℝ) * s * (s + 1) / (α₂ ^ 2 * Real.sqrt α₂)) *
            ((Real.sqrt (A / B))⁻¹ / A) := by
          rw [Real.sqrt_mul hα₂_pos.le]
          have hsqA : Real.sqrt (A / B) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hA hB)).ne'
          have hsqα : Real.sqrt α₂ ≠ 0 := (Real.sqrt_pos.mpr hα₂_pos).ne'
          field_simp [hA.ne', hB.ne', hα₂_pos.ne', hsqA, hsqα]
          ring
      _ = ((3 / 4 : ℝ) * s * (s + 1) / (α₂ ^ 2 * Real.sqrt α₂)) *
            (Real.sqrt (B / A) / A) := by rw [hsqrt_ab_inv]
  exact ⟨inv_nonneg.mpr hsqrt_u_pos.le, hw_le, w', hhas_w, hw'_bd⟩

private lemma dual_weight_total_variation_le {g : ℝ → ℝ} {B h s A ε : ℝ} {K₀ K₂ : ℕ}
    (hB : 0 < B) (hh : 0 < h) (hhB : h ≤ B) (hA : 0 < A) (hε1 : ε ≤ 1 / 2)
    (hg : HasMonomialSmoothScaleOrder 5 g B h s A ε) (hneg : deriv g B < 0)
    (hK : K₀ ≤ K₂)
    (hsub : Set.Icc (K₀ : ℝ) (K₂ : ℝ) ⊆ Set.Ioo (-deriv g (B + h)) (-deriv g B)) :
    let w : ℕ → ℝ := fun k ↦ (Real.sqrt (iteratedDeriv 2 g (legendreInv g B h (k : ℝ))))⁻¹
    let α₂ : ℝ := s * (2 : ℝ) ^ (-(s + 2))
    |w K₂| + ∑ k ∈ Finset.Ico K₀ K₂, |w k - w (k + 1)| ≤
      ((Real.sqrt α₂)⁻¹ + 3 * (s * (s + 1)) / (α₂ ^ 2 * Real.sqrt α₂)) *
        Real.sqrt (B / A) := by
  have hs : 0 < s := (hasMonomialSmoothScaleOrder_iff.mp hg).1
  set α₂ : ℝ := s * (2 : ℝ) ^ (-(s + 2))
  set Cw : ℝ := (3 / 4 : ℝ) * s * (s + 1) / (α₂ ^ 2 * Real.sqrt α₂)
  set wf : ℝ → ℝ := fun t ↦ (Real.sqrt (iteratedDeriv 2 g (legendreInv g B h t)))⁻¹
  have hK₂_mem : (K₂ : ℝ) ∈ Set.Ioo (-deriv g (B + h)) (-deriv g B) :=
    hsub ⟨by exact_mod_cast hK, le_rfl⟩
  have hwK₂ := dual_weight_val_and_hasDerivAt hB hh hhB hA hε1 hg hneg hK₂_mem
  have habs_K₂ : |wf (K₂ : ℝ)| ≤ (Real.sqrt α₂)⁻¹ * Real.sqrt (B / A) := by
    rw [abs_of_nonneg hwK₂.1]; exact hwK₂.2.1
  have hstep : ∀ k ∈ Finset.Ico K₀ K₂,
      |wf (k : ℝ) - wf ((k + 1 : ℕ) : ℝ)| ≤ Cw * (Real.sqrt (B / A) / A) := by
    intro k hk
    have hk_mem := Finset.mem_Ico.mp hk
    have hk_sub : Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) ⊆ Set.Ioo (-deriv g (B + h)) (-deriv g B) :=
      (Set.Icc_subset_Icc (by exact_mod_cast hk_mem.1) (by exact_mod_cast hk_mem.2)).trans hsub
    have hcont : ContinuousOn wf (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := fun t ht ↦ by
      obtain ⟨_, _, w', hhas, _⟩ :=
        dual_weight_val_and_hasDerivAt hB hh hhB hA hε1 hg hneg (hk_sub ht)
      exact hhas.continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ wf (Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ)) := fun t ht ↦ by
      obtain ⟨_, _, w', hhas, _⟩ :=
        dual_weight_val_and_hasDerivAt hB hh hhB hA hε1 hg hneg (hk_sub ⟨ht.1.le, ht.2.le⟩)
      exact hhas.differentiableAt.differentiableWithinAt
    have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
    obtain ⟨ξ, hξ, hslope⟩ := exists_deriv_eq_slope wf hlt hcont hdiff
    obtain ⟨_, _, w', hhas, hw'bd⟩ :=
      dual_weight_val_and_hasDerivAt hB hh hhB hA hε1 hg hneg (hk_sub ⟨hξ.1.le, hξ.2.le⟩)
    rw [show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring, div_one] at hslope
    rw [abs_sub_comm, ← hslope, hhas.deriv]
    exact hw'bd
  have hlen : ((K₂ - K₀ : ℕ) : ℝ) ≤ 2 * A := by
    have hK₀_mem : (K₀ : ℝ) ∈ Set.Ioo (-deriv g (B + h)) (-deriv g B) :=
      hsub ⟨le_rfl, by exact_mod_cast hK⟩
    have hlo_g := (monomial_neg_bounds_order5 hB hh.le hhB hA hε1 hg hneg (B + h)
      ⟨by linarith, le_rfl⟩).1
    have hhi_g := (monomial_neg_bounds_order5 hB hh.le hhB hA hε1 hg hneg B
      ⟨le_rfl, by linarith⟩).2.1
    have hsub_cast : ((K₂ - K₀ : ℕ) : ℝ) = (K₂ : ℝ) - (K₀ : ℝ) := Nat.cast_sub hK
    have hpos_lo : 0 ≤ -deriv g (B + h) := le_trans (by positivity) hlo_g
    linarith [hK₀_mem.1, hK₂_mem.2, hhi_g, hpos_lo, hsub_cast]
  have hsum_bd : ∑ k ∈ Finset.Ico K₀ K₂, |wf (k : ℝ) - wf ((k + 1 : ℕ) : ℝ)| ≤
      (2 * Cw) * Real.sqrt (B / A) := by
    calc ∑ k ∈ Finset.Ico K₀ K₂, |wf (k : ℝ) - wf ((k + 1 : ℕ) : ℝ)|
        ≤ ∑ _k ∈ Finset.Ico K₀ K₂, (Cw * (Real.sqrt (B / A) / A)) := Finset.sum_le_sum hstep
      _ = ((K₂ - K₀ : ℕ) : ℝ) * (Cw * (Real.sqrt (B / A) / A)) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ (2 * A) * (Cw * (Real.sqrt (B / A) / A)) :=
          mul_le_mul_of_nonneg_right hlen (by positivity)
      _ = (2 * Cw) * Real.sqrt (B / A) := by field_simp [hA.ne']
  have hCw_eq : 2 * Cw = 3 / 2 * (s * (s + 1)) / (α₂ ^ 2 * Real.sqrt α₂) := by
    dsimp only [Cw]; ring
  have h2Cw_le : 2 * Cw ≤ 3 * (s * (s + 1)) / (α₂ ^ 2 * Real.sqrt α₂) := by
    rw [hCw_eq]
    have hpos_den : 0 < α₂ ^ 2 * Real.sqrt α₂ := by positivity
    exact div_le_div_of_nonneg_right (by nlinarith [hs]) hpos_den.le
  calc |wf (K₂ : ℝ)| + ∑ k ∈ Finset.Ico K₀ K₂, |wf (k : ℝ) - wf ((k + 1 : ℕ) : ℝ)|
      ≤ (Real.sqrt α₂)⁻¹ * Real.sqrt (B / A) + (2 * Cw) * Real.sqrt (B / A) :=
        add_le_add habs_K₂ hsum_bd
    _ ≤ (Real.sqrt α₂)⁻¹ * Real.sqrt (B / A) +
          (3 * (s * (s + 1)) / (α₂ ^ 2 * Real.sqrt α₂)) * Real.sqrt (B / A) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right h2Cw_le (Real.sqrt_nonneg _))
    _ = _ := by ring

end MonomialDerivativesAndWeights

/-! ### 3. Quantitative van der Corput $B$-Process Transformation -/

section BProcessReduction

/-- Quantitative van der Corput $B$-process transformation (Graham--Kolesnik, 1991, Lemma 3.6):
for a fifth-order $s$-monomial phase $g$ on $[B, B + h]$ with $g'(B) < 0$ and integer endpoints
$B \le M_1 < N \le B + h$, truncating Poisson summation and applying quantitative stationary phase
replaces $\sum_{M_1 < n \le N} e(g(n))$ by the weighted Legendre-dual sum over
$k \in [\lfloor -g'(N) \rfloor + 1, \lceil -g'(M_1) \rceil - 1]$ with explicit error
$O_s(\sqrt{B / A} + 1 + \log(2 A + 2) + A^{-1})$. -/
theorem norm_sum_Ioc_stdExp_sub_legendreDual_le {g : ℝ → ℝ} {B h s A ε : ℝ} {M₁ N : ℕ}
    (hB : 0 < B) (hh : 0 < h) (hhB : h ≤ B) (hA : 0 < A) (hε1 : ε ≤ 1 / 2)
    (hg : HasMonomialSmoothScaleOrder 5 g B h s A ε) (hneg : deriv g B < 0)
    (hMN : M₁ < N) (hBM₁ : B ≤ (M₁ : ℝ)) (hNBh : (N : ℝ) ≤ B + h) :
    ‖(∑ n ∈ Finset.Ioc M₁ N, stdExp (g n)) -
        stdExp (1 / 8) *
          ∑ k ∈ Finset.Icc (⌊-deriv g N⌋ + 1) (⌈-deriv g M₁⌉ - 1),
            (Real.sqrt (iteratedDeriv 2 g (legendreInv g B h (k : ℝ))) : ℂ)⁻¹ *
              stdExp (legendreDualPhase g B h (k : ℝ))‖ ≤
      (16 / Real.sqrt (s * (2 : ℝ) ^ (-(s + 2))) + 2 * stationaryPhaseMonomialConst s) *
          Real.sqrt (B / A) +
        (8 + 2 * stationaryPhaseMonomialConst s) * (1 + Real.log (2 * A + 2)) +
        stationaryPhaseMonomialConst s * (3 / 2 + A⁻¹) := by
  have hs : 0 < s := (hasMonomialSmoothScaleOrder_iff.mp hg).1
  have hcd_top : ContDiffOn ℝ ⊤ g (Set.Icc B (B + h)) := (hasMonomialSmoothScaleOrder_iff.mp hg).2.1
  have hsub_MN : Set.Icc (M₁ : ℝ) (N : ℝ) ⊆ Set.Icc B (B + h) := Set.Icc_subset_Icc hBM₁ hNBh
  have hcd2 : ContDiffOn ℝ 2 g (Set.Icc (M₁ : ℝ) (N : ℝ)) := (hcd_top.mono hsub_MN).of_le le_top
  set α₂ : ℝ := s * (2 : ℝ) ^ (-(s + 2))
  set lam₂ : ℝ := α₂ * (A / B)
  have hα₂_pos : 0 < α₂ := by positivity
  have hlam₂_pos : 0 < lam₂ := by positivity
  have hmb := monomial_neg_bounds_order5 hB hh.le hhB hA hε1 hg hneg
  have hg''_ge : ∀ x ∈ Set.Icc (M₁ : ℝ) (N : ℝ), lam₂ ≤ iteratedDeriv 2 g x := fun x hx ↦
    (hmb x (hsub_MN hx)).2.2.1
  have hg''_pos : ∀ x ∈ Set.Icc (M₁ : ℝ) (N : ℝ), 0 < iteratedDeriv 2 g x := fun x hx ↦
    lt_of_lt_of_le hlam₂_pos (hg''_ge x hx)
  -- Step 1: Truncated Poisson summation on (M₁, N]
  have hpois := norm_sum_Ioc_stdExp_sub_sum_integral_le hMN hcd2 hg''_pos
  have hM₁_mem : (M₁ : ℝ) ∈ Set.Icc B (B + h) :=
    ⟨hBM₁, by linarith [show (M₁ : ℝ) < N by exact_mod_cast hMN]⟩
  have hN_mem : (N : ℝ) ∈ Set.Icc B (B + h) :=
    ⟨by linarith [show (M₁ : ℝ) < N by exact_mod_cast hMN], hNBh⟩
  have hmax_le : max |deriv g M₁| |deriv g N| ≤ 2 * A := by
    have hM1_abs : |deriv g M₁| ≤ 2 * A := by
      have h1 := (hmb _ hM₁_mem).1; have h2 := (hmb _ hM₁_mem).2.1
      rw [abs_of_neg (by linarith [show 0 < (1 / 2 : ℝ) * (2 : ℝ) ^ (-s) * A by positivity])]
      linarith
    have hN_abs : |deriv g N| ≤ 2 * A := by
      have h1 := (hmb _ hN_mem).1; have h2 := (hmb _ hN_mem).2.1
      rw [abs_of_neg (by linarith [show 0 < (1 / 2 : ℝ) * (2 : ℝ) ^ (-s) * A by positivity])]
      linarith
    exact max_le hM1_abs hN_abs
  have hpois_bd : ‖(∑ n ∈ Finset.Ioc M₁ N, stdExp (g n)) -
        ∑ m ∈ Finset.Icc (⌊deriv g M₁⌋ - 1) (⌈deriv g N⌉ + 1),
          ∫ t in (M₁ : ℝ)..(N : ℝ), stdExp (g t - (m : ℝ) * t)‖ ≤
      8 * (1 + Real.log (2 * A + 2)) :=
    hpois.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (Real.log_le_log (by positivity) (by linarith))) (by norm_num))
  -- Step 2: Reindex m ↦ k = -m
  set a_d : ℝ := -deriv g N
  set b_d : ℝ := -deriv g M₁
  set S_all : Finset ℤ := Finset.Icc (⌊a_d⌋ - 1) (⌈b_d⌉ + 1)
  set K_lo : ℤ := ⌊a_d⌋ + 1
  set K_hi : ℤ := ⌈b_d⌉ - 1
  set S_int : Finset ℤ := Finset.Icc K_lo K_hi
  set S_bdry : Finset ℤ := S_all \ S_int
  have hreindex : ∑ m ∈ Finset.Icc (⌊deriv g M₁⌋ - 1) (⌈deriv g N⌉ + 1),
        ∫ t in (M₁ : ℝ)..(N : ℝ), stdExp (g t - (m : ℝ) * t) =
      ∑ k ∈ S_all, ∫ t in (M₁ : ℝ)..(N : ℝ), stdExp (g t + (k : ℝ) * t) := by
    have hfl : ⌊a_d⌋ = -⌈deriv g N⌉ := Int.floor_neg
    have hcl : ⌈b_d⌉ = -⌊deriv g M₁⌋ := Int.ceil_neg
    refine Finset.sum_nbij (fun m ↦ -m)
      (fun m hm ↦ by simp only [S_all, Finset.mem_Icc] at hm ⊢; omega)
      (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun k hk ↦ ⟨-k, Finset.mem_Icc.mpr
        (by have := Finset.mem_Icc.mp (Finset.mem_coe.mp hk); omega), neg_neg k⟩)
      (fun m _ ↦ ?_)
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    congr 1; push_cast; ring
  rw [hreindex] at hpois_bd
  have hsub_int : S_int ⊆ S_all := fun k hk ↦ by
    simp only [S_int, S_all, K_lo, K_hi, Finset.mem_Icc] at hk ⊢; omega
  have hsum_split : ∑ k ∈ S_all, ∫ t in (M₁ : ℝ)..(N : ℝ), stdExp (g t + (k : ℝ) * t) =
      (∑ k ∈ S_int, ∫ t in (M₁ : ℝ)..(N : ℝ), stdExp (g t + (k : ℝ) * t)) +
        ∑ k ∈ S_bdry, ∫ t in (M₁ : ℝ)..(N : ℝ), stdExp (g t + (k : ℝ) * t) := by
    rw [← Finset.sum_sdiff hsub_int, add_comm]
  -- Step 3: Bound the ≤ 4 boundary integrals by 4 / √lam₂ each
  have hbdry_card : S_bdry.card ≤ 4 := by
    have hsub4 : S_bdry ⊆ {⌊a_d⌋ - 1, ⌊a_d⌋, ⌈b_d⌉, ⌈b_d⌉ + 1} := fun k hk ↦ by
      simp only [S_bdry, S_all, S_int, K_lo, K_hi, Finset.mem_sdiff, Finset.mem_Icc,
        Finset.mem_insert, Finset.mem_singleton] at hk ⊢
      omega
    exact (Finset.card_le_card hsub4).trans (by
      exact (Finset.card_insert_le _ _).trans (by
        have := Finset.card_insert_le ⌊a_d⌋ ({⌈b_d⌉, ⌈b_d⌉ + 1} : Finset ℤ)
        have := Finset.card_insert_le ⌈b_d⌉ ({⌈b_d⌉ + 1} : Finset ℤ)
        simp only [Finset.card_singleton] at *; omega))
  have hsqrt_lam2 : 4 / Real.sqrt lam₂ = (4 / Real.sqrt α₂) * Real.sqrt (B / A) := by
    dsimp only [lam₂]
    rw [Real.sqrt_mul hα₂_pos.le, Real.sqrt_div hA.le, Real.sqrt_div hB.le]
    have hsqA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
    have hsqB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
    have hsqα : Real.sqrt α₂ ≠ 0 := (Real.sqrt_pos.mpr hα₂_pos).ne'
    field_simp [hsqA, hsqB, hsqα]
  have hbdry_norm : ‖∑ k ∈ S_bdry, ∫ t in (M₁ : ℝ)..(N : ℝ), stdExp (g t + (k : ℝ) * t)‖ ≤
      (16 / Real.sqrt α₂) * Real.sqrt (B / A) := by
    have heach : ∀ k ∈ S_bdry,
        ‖∫ t in (M₁ : ℝ)..(N : ℝ), stdExp (g t + (k : ℝ) * t)‖ ≤
          (4 / Real.sqrt α₂) * Real.sqrt (B / A) := fun k _ ↦ by
      rw [← hsqrt_lam2]
      refine norm_integral_stdExp_le_of_second_deriv (by exact_mod_cast hMN.le) hlam₂_pos
        (hcd2.add (contDiffOn_const.mul contDiffOn_id)) fun t ht ↦ ?_
      have hd1_ne : deriv g t ≠ 0 := by
        have := (hmb t (hsub_MN ht)).1
        linarith [show 0 < (1 / 2 : ℝ) * (2 : ℝ) ^ (-s) * A by positivity]
      rw [iteratedDeriv_two_add_linear hd1_ne (hg''_pos t ht).ne']
      exact hg''_ge t ht
    calc ‖∑ k ∈ S_bdry, ∫ t in (M₁ : ℝ)..(N : ℝ), stdExp (g t + (k : ℝ) * t)‖
        ≤ ∑ k ∈ S_bdry, ‖∫ t in (M₁ : ℝ)..(N : ℝ), stdExp (g t + (k : ℝ) * t)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ S_bdry, ((4 / Real.sqrt α₂) * Real.sqrt (B / A)) := Finset.sum_le_sum heach
      _ = (S_bdry.card : ℝ) * ((4 / Real.sqrt α₂) * Real.sqrt (B / A)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 4 * ((4 / Real.sqrt α₂) * Real.sqrt (B / A)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hbdry_card) (by positivity)
      _ = (16 / Real.sqrt α₂) * Real.sqrt (B / A) := by ring
  -- Step 4: Stationary phase on each interior k ∈ S_int
  set mainSum : ℂ :=
    stdExp (1 / 8) *
      ∑ k ∈ S_int,
        (Real.sqrt (iteratedDeriv 2 g (legendreInv g B h (k : ℝ))) : ℂ)⁻¹ *
          stdExp (legendreDualPhase g B h (k : ℝ))
  have hint_norm : ‖(∑ k ∈ S_int, ∫ t in (M₁ : ℝ)..(N : ℝ), stdExp (g t + (k : ℝ) * t)) -
        mainSum‖ ≤
      stationaryPhaseMonomialConst s *
        (2 * Real.sqrt (B / A) + 2 * (1 + Real.log (2 * A + 2)) + (3 / 2 + A⁻¹)) := by
    by_cases hK : K_lo ≤ K_hi
    · have hmain_eq : mainSum = ∑ k ∈ S_int,
          stdExp (1 / 8) * stdExp (legendreDualPhase g B h (k : ℝ)) /
            (Real.sqrt (iteratedDeriv 2 g (legendreInv g B h (k : ℝ))) : ℂ) := by
        dsimp only [mainSum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [div_eq_mul_inv]; ring
      rw [hmain_eq, ← Finset.sum_sub_distrib]
      have hterm : ∀ k ∈ S_int,
          ‖(∫ t in (M₁ : ℝ)..(N : ℝ), stdExp (g t + (k : ℝ) * t)) -
              stdExp (1 / 8) * stdExp (legendreDualPhase g B h (k : ℝ)) /
                (Real.sqrt (iteratedDeriv 2 g (legendreInv g B h (k : ℝ))) : ℂ)‖ ≤
            stationaryPhaseMonomialConst s *
              (1 / (|b_d - (k : ℝ)| + Real.sqrt (A / B)) +
                1 / (|(k : ℝ) - a_d| + Real.sqrt (A / B)) + 1 / A) := fun k hk ↦ by
        have hk_mem := Finset.mem_Icc.mp hk
        have ha_lt : a_d < (k : ℝ) :=
          lt_of_lt_of_le (Int.lt_floor_add_one a_d) (by exact_mod_cast hk_mem.1)
        have hk_lt : (k : ℝ) < b_d := by
          have h1 : (K_hi : ℝ) < b_d := by
            dsimp only [K_hi]; push_cast; linarith [Int.ceil_lt_add_one b_d]
          exact lt_of_le_of_lt (by exact_mod_cast hk_mem.2) h1
        have hstat_ex := existsUnique_deriv_eq_Ioo (φ := g) (a := (M₁ : ℝ)) (b := (N : ℝ))
          (m := -(k : ℝ)) (by exact_mod_cast hMN) hcd2 hg''_pos
          (by dsimp only [b_d] at hk_lt; linarith) (by dsimp only [a_d] at ha_lt; linarith)
        obtain ⟨c, ⟨hc_Ioo, hc_deriv⟩, _⟩ := hstat_ex
        have hc_eq : legendreInv g B h (k : ℝ) = c :=
          legendreInv_unique (by omega) hB hh hA (by linarith) hg hneg
            ⟨lt_of_le_of_lt hBM₁ hc_Ioo.1, lt_of_lt_of_le hc_Ioo.2 hNBh⟩ hc_deriv
        have hsp := norm_integral_stdExp_sub_stationaryPhase_of_hasMonomial hB hhB hA hε1 hg hneg
          hBM₁ hc_Ioo.1 hc_Ioo.2 hNBh hc_deriv
        rw [← hc_eq, ← legendreDualPhase_apply] at hsp
        refine hsp.trans_eq ?_
        congr 2; congr 1
        · congr 1; rw [show deriv g M₁ + (k : ℝ) = -(b_d - (k : ℝ)) by dsimp only [b_d]; ring,
            abs_neg]
        · congr 1; rw [show deriv g N + (k : ℝ) = (k : ℝ) - a_d by dsimp only [a_d]; ring]
      have hK_a : a_d ≤ (K_lo : ℝ) := by
        dsimp only [K_lo]; push_cast; exact (Int.lt_floor_add_one a_d).le
      have hK_b : (K_hi : ℝ) ≤ b_d := by
        dsimp only [K_hi]; push_cast; linarith [Int.ceil_lt_add_one b_d]
      have hJ_le : (((K_hi - K_lo).toNat : ℝ) + 1) ≤ (3 / 2 : ℝ) * A + 1 := by
        have htoNat : ((K_hi - K_lo).toNat : ℝ) = (K_hi : ℝ) - (K_lo : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ K_hi - K_lo)
        have ha_pos : 0 < a_d :=
          lt_of_lt_of_le (by positivity) (hmb _ hN_mem).1
        have hb_le : b_d ≤ (3 / 2 : ℝ) * A := (hmb _ hM₁_mem).2.1
        linarith
      have hJ_log : Real.log (((K_hi - K_lo).toNat : ℝ) + 1) ≤ Real.log (2 * A + 2) :=
        Real.log_le_log (by positivity) (by linarith)
      have hsqrt_inv : 1 / Real.sqrt (A / B) = Real.sqrt (B / A) := by
        rw [one_div, Real.sqrt_div hA.le, Real.sqrt_div hB.le, inv_div]
      have hsum_R : ∑ k ∈ S_int, 1 / (|b_d - (k : ℝ)| + Real.sqrt (A / B)) ≤
          Real.sqrt (B / A) + 1 + Real.log (2 * A + 2) := by
        have h1 := sum_Icc_inv_dist_right_le hK hK_b (Real.sqrt_pos.mpr (div_pos hA hB))
        rw [hsqrt_inv] at h1
        exact h1.trans (by linarith)
      have hsum_L : ∑ k ∈ S_int, 1 / (|(k : ℝ) - a_d| + Real.sqrt (A / B)) ≤
          Real.sqrt (B / A) + 1 + Real.log (2 * A + 2) := by
        have h1 := sum_Icc_inv_dist_left_le hK hK_a (Real.sqrt_pos.mpr (div_pos hA hB))
        rw [hsqrt_inv] at h1
        exact h1.trans (by linarith)
      have hcard_inv : ∑ _k ∈ S_int, (1 / A) ≤ 3 / 2 + A⁻¹ := by
        rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
        have hcard_eq : (((K_hi + 1 - K_lo).toNat : ℕ) : ℝ) =
            ((K_hi - K_lo).toNat : ℝ) + 1 := by
          have h1 : (K_hi + 1 - K_lo).toNat = (K_hi - K_lo).toNat + 1 := by omega
          rw [h1]; push_cast; rfl
        rw [hcard_eq]
        calc (((K_hi - K_lo).toNat : ℝ) + 1) * (1 / A)
            ≤ ((3 / 2 : ℝ) * A + 1) * (1 / A) := mul_le_mul_of_nonneg_right hJ_le (by positivity)
          _ = 3 / 2 + A⁻¹ := by field_simp [hA.ne']
      calc ‖∑ k ∈ S_int, ((∫ t in (M₁ : ℝ)..(N : ℝ), stdExp (g t + (k : ℝ) * t)) -
              stdExp (1 / 8) * stdExp (legendreDualPhase g B h (k : ℝ)) /
                (Real.sqrt (iteratedDeriv 2 g (legendreInv g B h (k : ℝ))) : ℂ))‖
          ≤ ∑ k ∈ S_int,
              ‖(∫ t in (M₁ : ℝ)..(N : ℝ), stdExp (g t + (k : ℝ) * t)) -
                  stdExp (1 / 8) * stdExp (legendreDualPhase g B h (k : ℝ)) /
                    (Real.sqrt (iteratedDeriv 2 g (legendreInv g B h (k : ℝ))) : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ k ∈ S_int, stationaryPhaseMonomialConst s *
              (1 / (|b_d - (k : ℝ)| + Real.sqrt (A / B)) +
                1 / (|(k : ℝ) - a_d| + Real.sqrt (A / B)) + 1 / A) := Finset.sum_le_sum hterm
        _ = stationaryPhaseMonomialConst s *
              ((∑ k ∈ S_int, 1 / (|b_d - (k : ℝ)| + Real.sqrt (A / B))) +
                (∑ k ∈ S_int, 1 / (|(k : ℝ) - a_d| + Real.sqrt (A / B))) +
                ∑ _k ∈ S_int, (1 / A)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ ≤ stationaryPhaseMonomialConst s *
              (2 * Real.sqrt (B / A) + 2 * (1 + Real.log (2 * A + 2)) + (3 / 2 + A⁻¹)) :=
            mul_le_mul_of_nonneg_left (by linarith) (stationaryPhaseMonomialConst_pos hs).le
    · have hempty : S_int = ∅ := Finset.Icc_eq_empty hK
      have hlog_nn : 0 ≤ Real.log (2 * A + 2) := Real.log_nonneg (by linarith)
      have hc_pos := stationaryPhaseMonomialConst_pos hs
      simp only [mainSum, hempty, Finset.sum_empty, mul_zero, sub_self, norm_zero]
      exact mul_nonneg hc_pos.le (by positivity)
  -- Step 5: Combine all three error terms via triangle inequality
  have hdecomp : (∑ n ∈ Finset.Ioc M₁ N, stdExp (g n)) - mainSum =
      ((∑ n ∈ Finset.Ioc M₁ N, stdExp (g n)) -
        ∑ k ∈ S_all, ∫ t in (M₁ : ℝ)..(N : ℝ), stdExp (g t + (k : ℝ) * t)) +
      (∑ k ∈ S_bdry, ∫ t in (M₁ : ℝ)..(N : ℝ), stdExp (g t + (k : ℝ) * t)) +
      ((∑ k ∈ S_int, ∫ t in (M₁ : ℝ)..(N : ℝ), stdExp (g t + (k : ℝ) * t)) - mainSum) := by
    rw [hsum_split]; ring
  rw [show (∑ n ∈ Finset.Ioc M₁ N, stdExp (g n)) -
      stdExp (1 / 8) *
        ∑ k ∈ Finset.Icc (⌊-deriv g N⌋ + 1) (⌈-deriv g M₁⌉ - 1),
          (Real.sqrt (iteratedDeriv 2 g (legendreInv g B h (k : ℝ))) : ℂ)⁻¹ *
            stdExp (legendreDualPhase g B h (k : ℝ)) =
      (∑ n ∈ Finset.Ioc M₁ N, stdExp (g n)) - mainSum from rfl, hdecomp]
  have htri : ‖((∑ n ∈ Finset.Ioc M₁ N, stdExp (g n)) -
        ∑ k ∈ S_all, ∫ t in (M₁ : ℝ)..(N : ℝ), stdExp (g t + (k : ℝ) * t)) +
      (∑ k ∈ S_bdry, ∫ t in (M₁ : ℝ)..(N : ℝ), stdExp (g t + (k : ℝ) * t)) +
      ((∑ k ∈ S_int, ∫ t in (M₁ : ℝ)..(N : ℝ), stdExp (g t + (k : ℝ) * t)) - mainSum)‖ ≤
      ‖(∑ n ∈ Finset.Ioc M₁ N, stdExp (g n)) -
        ∑ k ∈ S_all, ∫ t in (M₁ : ℝ)..(N : ℝ), stdExp (g t + (k : ℝ) * t)‖ +
      ‖∑ k ∈ S_bdry, ∫ t in (M₁ : ℝ)..(N : ℝ), stdExp (g t + (k : ℝ) * t)‖ +
      ‖(∑ k ∈ S_int, ∫ t in (M₁ : ℝ)..(N : ℝ), stdExp (g t + (k : ℝ) * t)) - mainSum‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  calc ‖((∑ n ∈ Finset.Ioc M₁ N, stdExp (g n)) -
          ∑ k ∈ S_all, ∫ t in (M₁ : ℝ)..(N : ℝ), stdExp (g t + (k : ℝ) * t)) +
        (∑ k ∈ S_bdry, ∫ t in (M₁ : ℝ)..(N : ℝ), stdExp (g t + (k : ℝ) * t)) +
        ((∑ k ∈ S_int, ∫ t in (M₁ : ℝ)..(N : ℝ), stdExp (g t + (k : ℝ) * t)) - mainSum)‖
      ≤ 8 * (1 + Real.log (2 * A + 2)) + (16 / Real.sqrt α₂) * Real.sqrt (B / A) +
          stationaryPhaseMonomialConst s *
            (2 * Real.sqrt (B / A) + 2 * (1 + Real.log (2 * A + 2)) + (3 / 2 + A⁻¹)) := by
          linarith
    _ = (16 / Real.sqrt α₂ + 2 * stationaryPhaseMonomialConst s) * Real.sqrt (B / A) +
          (8 + 2 * stationaryPhaseMonomialConst s) * (1 + Real.log (2 * A + 2)) +
          stationaryPhaseMonomialConst s * (3 / 2 + A⁻¹) := by ring

end BProcessReduction

/-! ### 4. Van der Corput $B$-Process and Explicit Exponent-Pair Witnesses -/

section BProcessMain

private lemma bProcess_weighted_dual_sum_le
    {P₁ : ℕ} {κ lam s ε₁ C₁ ε₀ : ℝ}
    (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1 / 2) (hlam0 : 1 / 2 ≤ lam) (hlam1 : lam ≤ 1)
    (hs : 0 < s) (hC₁ : 0 < C₁)
    (hbound₁ : ∀ (B' h' A' : ℝ) (ψ : ℝ → ℝ),
      1 ≤ B' → 1 ≤ h' → h' ≤ B' → 0 < A' →
      HasMonomialSmoothScaleOrder P₁ ψ B' h' (1 / s) A' ε₁ →
      ‖∑ m ∈ Finset.Ioc ⌊B'⌋₊ ⌊B' + h'⌋₊, stdExp (ψ m)‖ ≤
        C₁ * (A' ^ κ * B' ^ lam + A'⁻¹))
    (hdual : ∀ (B h A ε : ℝ) (g : ℝ → ℝ),
      0 < B → 0 < h → h ≤ B → 0 < A → 0 ≤ ε → ε ≤ ε₀ →
      HasMonomialSmoothScaleOrder (max 2 (P₁ + 1)) g B h s A ε →
      deriv g B < 0 →
      ∀ (B' h' : ℝ), 0 < B' → 0 ≤ h' →
        Set.Icc B' (B' + h') ⊆ Set.Ioo (-deriv g (B + h)) (-deriv g B) →
        HasMonomialSmoothScaleOrder P₁ (legendreDualPhase g B h) B' h'
          (1 / s) (B * (A / B') ^ (1 / s)) ε₁)
    {B h A ε : ℝ} {g : ℝ → ℝ} {M₁ N : ℕ}
    (hB : 1 ≤ B) (hh1 : 1 ≤ h) (hhB : h ≤ B)
    (hA_big : max 1 (8 * (2 : ℝ) ^ (s + 1)) < A)
    (hε0 : 0 ≤ ε) (hε_le₀ : ε ≤ ε₀) (hε_quarter : ε ≤ 1 / 4)
    (hg : HasMonomialSmoothScaleOrder (max 5 (P₁ + 1)) g B h s A ε)
    (hneg : deriv g B < 0) (hMN : M₁ < N) (hBM₁ : B ≤ (M₁ : ℝ)) (hNBh : (N : ℝ) ≤ B + h) :
    let α₂ : ℝ := s * (2 : ℝ) ^ (-(s + 2))
    let C_var : ℝ := (Real.sqrt α₂)⁻¹ + 3 * (s * (s + 1)) / (α₂ ^ 2 * Real.sqrt α₂)
    let Q_max : ℕ := ⌈(2 : ℝ) ^ (s + 2)⌉₊
    ‖∑ k ∈ Finset.Icc (⌊-deriv g N⌋ + 1) (⌈-deriv g M₁⌉ - 1),
        (Real.sqrt (iteratedDeriv 2 g (legendreInv g B h (k : ℝ))) : ℂ)⁻¹ *
          stdExp (legendreDualPhase g B h (k : ℝ))‖ ≤
      C_var * (1 + (Q_max : ℝ) * (C₁ * (5 * (2 : ℝ) ^ (1 / s)))) *
        (A ^ (lam - 1 / 2) * B ^ (κ + 1 / 2)) := by
  have hB_pos : 0 < B := by linarith
  have hh_pos : 0 < h := by linarith
  have hA1 : 1 < A := lt_of_le_of_lt (le_max_left _ _) hA_big
  have hA_pos : 0 < A := by linarith
  have hA_8 : 8 * (2 : ℝ) ^ (s + 1) < A := lt_of_le_of_lt (le_max_right _ _) hA_big
  set α₂ : ℝ := s * (2 : ℝ) ^ (-(s + 2))
  set C_var : ℝ := (Real.sqrt α₂)⁻¹ + 3 * (s * (s + 1)) / (α₂ ^ 2 * Real.sqrt α₂)
  set Q_max : ℕ := ⌈(2 : ℝ) ^ (s + 2)⌉₊
  set K_lo : ℤ := ⌊-deriv g N⌋ + 1
  set K_hi : ℤ := ⌈-deriv g M₁⌉ - 1
  by_cases hK : K_lo ≤ K_hi
  · have hg5 : HasMonomialSmoothScaleOrder 5 g B h s A ε := hg.mono_order (le_max_left _ _)
    have hg_dual : HasMonomialSmoothScaleOrder (max 2 (P₁ + 1)) g B h s A ε :=
      hg.mono_order (by omega)
    have hmb := monomial_neg_bounds_order5 hB_pos hh_pos.le hhB hA_pos (by linarith) hg5 hneg
    have hM₁_mem : (M₁ : ℝ) ∈ Set.Icc B (B + h) :=
      ⟨hBM₁, by linarith [show (M₁ : ℝ) < N by exact_mod_cast hMN]⟩
    have hN_mem : (N : ℝ) ∈ Set.Icc B (B + h) :=
      ⟨by linarith [show (M₁ : ℝ) < N by exact_mod_cast hMN], hNBh⟩
    -- Note -deriv g (B + h) ≤ -deriv g N < K_lo ≤ K_hi < -deriv g M₁ ≤ -deriv g B
    have hg_strict : StrictMonoOn (deriv g) (Set.Icc B (B + h)) := by
      have hcd_B : ContDiffOn ℝ 2 g (Set.Icc B (B + h)) :=
        (hasMonomialSmoothScaleOrder_iff.mp hg5).2.1.of_le le_top
      have h2_pos : ∀ x ∈ Set.Icc B (B + h), 0 < iteratedDeriv 2 g x := fun x hx ↦
        lt_of_lt_of_le (by positivity) (hmb x hx).2.2.1
      have hdiff_d : ∀ x ∈ Set.Icc B (B + h), DifferentiableAt ℝ (deriv g) x := fun x hx ↦
        differentiableAt_of_deriv_ne_zero
          (by simpa [iteratedDeriv_succ, iteratedDeriv_one] using (h2_pos x hx).ne')
      refine strictMonoOn_of_deriv_pos (convex_Icc B (B + h))
        (fun x hx ↦ (hdiff_d x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
      rw [interior_Icc] at hx
      rw [← iteratedDeriv_one, ← iteratedDeriv_succ']
      exact h2_pos x ⟨hx.1.le, hx.2.le⟩
    have hlo_lt_Klo : -deriv g (B + h) < (K_lo : ℝ) := by
      have hle : deriv g N ≤ deriv g (B + h) := by
        rcases hNBh.eq_or_lt with hEq | hLt
        · rw [hEq]
        · exact (hg_strict hN_mem ⟨by linarith, le_rfl⟩ hLt).le
      have h1 : -deriv g N < (K_lo : ℝ) := by
        dsimp only [K_lo]; push_cast; exact Int.lt_floor_add_one (-deriv g N)
      linarith
    have hKhi_lt_hi : (K_hi : ℝ) < -deriv g B := by
      have hle : deriv g B ≤ deriv g M₁ := by
        rcases hBM₁.eq_or_lt with hEq | hLt
        · rw [hEq]
        · exact (hg_strict ⟨le_rfl, by linarith⟩ hM₁_mem hLt).le
      have h1 : (K_hi : ℝ) < -deriv g M₁ := by
        dsimp only [K_hi]; push_cast; linarith [Int.ceil_lt_add_one (-deriv g M₁)]
      linarith
    have hlo_gt_4 : (4 : ℝ) < (K_lo : ℝ) := by
      have h1 := (hmb (B + h) ⟨by linarith, le_rfl⟩).1
      have h2pow : (1 / 2 : ℝ) * (2 : ℝ) ^ (-s) * (8 * (2 : ℝ) ^ (s + 1)) = 8 := by
        rw [show (2 : ℝ) ^ (s + 1) = (2 : ℝ) ^ s * 2 by rw [Real.rpow_add two_pos, Real.rpow_one]]
        have hinv : (2 : ℝ) ^ (-s) * (2 : ℝ) ^ s = 1 := by
          rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
        calc (1 / 2 : ℝ) * (2 : ℝ) ^ (-s) * (8 * ((2 : ℝ) ^ s * 2))
            = 8 * ((2 : ℝ) ^ (-s) * (2 : ℝ) ^ s) := by ring
          _ = 8 := by rw [hinv, mul_one]
      have hmul : (8 : ℝ) < (1 / 2 : ℝ) * (2 : ℝ) ^ (-s) * A := by
        rw [← h2pow]
        exact mul_lt_mul_of_pos_left hA_8 (by positivity)
      linarith
    set K₀ : ℕ := K_lo.toNat
    set K₂ : ℕ := K_hi.toNat
    have hK₀_ge4 : 4 ≤ K₀ := by
      have : (4 : ℤ) < K_lo := by exact_mod_cast hlo_gt_4
      omega
    have hK₀_cast : (K₀ : ℤ) = K_lo := Int.toNat_of_nonneg (by omega)
    have hK₂_cast : (K₂ : ℤ) = K_hi := Int.toNat_of_nonneg (by omega)
    have hK₀_le_K₂ : K₀ ≤ K₂ := by omega
    set K₁ : ℕ := K₀ - 1
    have hK₁_succ : K₁ + 1 = K₀ := by omega
    have hsub_K : Set.Icc (K₀ : ℝ) (K₂ : ℝ) ⊆ Set.Ioo (-deriv g (B + h)) (-deriv g B) := by
      intro y hy
      rw [show (K₀ : ℝ) = (K_lo : ℝ) by exact_mod_cast hK₀_cast,
        show (K₂ : ℝ) = (K_hi : ℝ) by exact_mod_cast hK₂_cast] at hy
      exact ⟨lt_of_lt_of_le hlo_lt_Klo hy.1, lt_of_le_of_lt hy.2 hKhi_lt_hi⟩
    -- Reindex Finset.Icc K_lo K_hi to Finset.Ioc K₁ K₂
    set w : ℕ → ℝ := fun k ↦ (Real.sqrt (iteratedDeriv 2 g (legendreInv g B h (k : ℝ))))⁻¹
    set z : ℕ → ℂ := fun k ↦ stdExp (legendreDualPhase g B h (k : ℝ))
    have hsum_eq : ∑ k ∈ Finset.Icc K_lo K_hi,
          (Real.sqrt (iteratedDeriv 2 g (legendreInv g B h (k : ℝ))) : ℂ)⁻¹ *
            stdExp (legendreDualPhase g B h (k : ℝ)) =
        ∑ k ∈ Finset.Ioc K₁ K₂, (w k : ℂ) * z k := by
      refine (Finset.sum_nbij (fun k : ℕ ↦ (k : ℤ))
        (fun k hk ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Ioc.mp hk; omega))
        (fun _ _ _ _ h ↦ Nat.cast_injective h)
        (fun k hk ↦ ⟨k.toNat, Finset.mem_Ioc.mpr (by have := Finset.mem_Icc.mp hk; omega),
          Int.toNat_of_nonneg (by have := Finset.mem_Icc.mp hk; omega)⟩)
        (fun k _ ↦ by dsimp only [w, z]; simp)).symm
    rw [hsum_eq]
    -- Bound each block of length ≤ K₀ inside (K₀, K₂]
    have h1_le_BA : 1 ≤ B ^ κ * A ^ lam :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hB hκ0)
        (Real.one_le_rpow hA1.le (by linarith))
    set M_blk : ℝ := C₁ * (5 * (2 : ℝ) ^ (1 / s)) * (B ^ κ * A ^ lam)
    have hblk : ∀ a b : ℕ, K₀ ≤ a → a < b → b ≤ K₂ → b - a ≤ K₀ →
        ‖∑ k ∈ Finset.Ioc a b, z k‖ ≤ M_blk := fun a b ha hab hb hlen ↦ by
      set B' : ℝ := (a : ℝ)
      set h' : ℝ := ((b - a : ℕ) : ℝ)
      have hB'1 : 1 ≤ B' := by dsimp only [B']; exact_mod_cast (show 1 ≤ a by omega)
      have hh'1 : 1 ≤ h' := by dsimp only [h']; exact_mod_cast (show 1 ≤ b - a by omega)
      have hh'B' : h' ≤ B' := by dsimp only [B', h']; exact_mod_cast (show b - a ≤ a by omega)
      have hBh'_eq : B' + h' = (b : ℝ) := by
        dsimp only [B', h']; rw [Nat.cast_sub hab.le]; ring
      have hsub_ab : Set.Icc B' (B' + h') ⊆ Set.Ioo (-deriv g (B + h)) (-deriv g B) := by
        rw [hBh'_eq]
        dsimp only [B']
        exact (Set.Icc_subset_Icc (by exact_mod_cast ha) (by exact_mod_cast hb)).trans hsub_K
      set A' : ℝ := B * (A / B') ^ (1 / s)
      have hA'_pos : 0 < A' := by positivity
      have hψ := hdual B h A ε g hB_pos hh_pos hhB hA_pos hε0 hε_le₀ hg_dual hneg
        B' h' (by linarith) (by linarith) hsub_ab
      have hbd := hbound₁ B' h' A' (legendreDualPhase g B h) hB'1 hh'1 hh'B' hA'_pos hψ
      rw [show ⌊B'⌋₊ = a from Nat.floor_natCast a,
        show ⌊B' + h'⌋₊ = b by rw [hBh'_eq]; exact Nat.floor_natCast b] at hbd
      have hB'_Icc : B' ∈ Set.Icc (-deriv g (B + h)) (-deriv g B) := by
        have hm := hsub_ab ⟨le_rfl, by linarith⟩; exact ⟨hm.1.le, hm.2.le⟩
      obtain ⟨_, hBA_hi, hA'B_lo, hA'B_hi⟩ :=
        dual_scale_bounds (by omega) hB_pos hh_pos.le hhB hA_pos hε0 (by linarith) hg5 hneg hB'_Icc
      have hB'_le : B' ≤ 2 * A := by
        have h1 := (div_le_iff₀ hA_pos).mp hBA_hi
        have h2 : (1 + ε) * A ≤ 2 * A := mul_le_mul_of_nonneg_right (by linarith) hA_pos.le
        linarith
      have hB'_pow : B' ^ lam ≤ 2 * A ^ lam := by
        calc B' ^ lam ≤ (2 * A) ^ lam := Real.rpow_le_rpow (by linarith) hB'_le (by linarith)
          _ = (2 : ℝ) ^ lam * A ^ lam := Real.mul_rpow two_pos.le hA_pos.le
          _ ≤ (2 : ℝ) ^ (1 : ℝ) * A ^ lam :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le one_le_two hlam1) (by positivity)
          _ = 2 * A ^ lam := by rw [Real.rpow_one]
      have h1m_pow : (1 - ε) ^ (-(1 / s)) ≤ (2 : ℝ) ^ (1 / s) := by
        have h1m_pos : 0 < 1 - ε := by linarith
        rw [Real.rpow_neg h1m_pos.le, ← Real.inv_rpow h1m_pos.le]
        exact Real.rpow_le_rpow (inv_nonneg.mpr h1m_pos.le)
          ((inv_le_comm₀ h1m_pos two_pos).mpr (by linarith)) (by positivity)
      have hA'_le : A' ≤ (2 * (2 : ℝ) ^ (1 / s)) * B := by
        have h1 : A' / B ≤ 2 * (2 : ℝ) ^ (1 / s) :=
          hA'B_hi.trans (mul_le_mul_of_nonneg_left h1m_pow zero_le_two)
        exact (div_le_iff₀ hB_pos).mp h1
      have hA'_pow : A' ^ κ ≤ (2 * (2 : ℝ) ^ (1 / s)) * B ^ κ := by
        have h2s_ge1 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ (1 / s) :=
          one_le_mul_of_one_le_of_one_le one_le_two (Real.one_le_rpow one_le_two (by positivity))
        calc A' ^ κ ≤ ((2 * (2 : ℝ) ^ (1 / s)) * B) ^ κ :=
              Real.rpow_le_rpow hA'_pos.le hA'_le hκ0
          _ = (2 * (2 : ℝ) ^ (1 / s)) ^ κ * B ^ κ := Real.mul_rpow (by positivity) hB_pos.le
          _ ≤ (2 * (2 : ℝ) ^ (1 / s)) ^ (1 : ℝ) * B ^ κ :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_le h2s_ge1 (by linarith)) (by positivity)
          _ = (2 * (2 : ℝ) ^ (1 / s)) * B ^ κ := by rw [Real.rpow_one]
      have hA'_inv : A'⁻¹ ≤ (2 : ℝ) ^ (1 / s) := by
        have h1p_pos : 0 < 1 + ε := by linarith
        have h1p_lo : (2 : ℝ) ^ (-(1 / s)) ≤ (1 + ε) ^ (-(1 / s)) :=
          Real.rpow_le_rpow_of_nonpos h1p_pos (by linarith) (by linarith [one_div_pos.mpr hs])
        have hA'_lo : (2 : ℝ) ^ (-(1 / s)) ≤ A' := by
          have := (le_div_iff₀ hB_pos).mp (h1p_lo.trans hA'B_lo)
          calc (2 : ℝ) ^ (-(1 / s)) = (2 : ℝ) ^ (-(1 / s)) * 1 := (mul_one _).symm
            _ ≤ (2 : ℝ) ^ (-(1 / s)) * B := mul_le_mul_of_nonneg_left hB (by positivity)
            _ ≤ A' := this
        exact (inv_anti₀ (by positivity) hA'_lo).trans_eq
          (by rw [Real.rpow_neg two_pos.le, inv_inv])
      have hcomb : A' ^ κ * B' ^ lam + A'⁻¹ ≤ (5 * (2 : ℝ) ^ (1 / s)) * (B ^ κ * A ^ lam) := by
        have hprod : A' ^ κ * B' ^ lam ≤ (4 * (2 : ℝ) ^ (1 / s)) * (B ^ κ * A ^ lam) := by
          calc A' ^ κ * B' ^ lam
              ≤ ((2 * (2 : ℝ) ^ (1 / s)) * B ^ κ) * (2 * A ^ lam) :=
                mul_le_mul hA'_pow hB'_pow (by positivity) (by positivity)
            _ = (4 * (2 : ℝ) ^ (1 / s)) * (B ^ κ * A ^ lam) := by ring
        have hinv2 : A'⁻¹ ≤ (2 : ℝ) ^ (1 / s) * (B ^ κ * A ^ lam) :=
          hA'_inv.trans (le_mul_of_one_le_right (by positivity) h1_le_BA)
        linarith
      exact hbd.trans
        ((mul_le_mul_of_nonneg_left hcomb hC₁.le).trans_eq (by dsimp only [M_blk]; ring))
    -- Bound partial sums on (K₁, m] for K₁ ≤ m ≤ K₂
    have hK₂_le_Q : K₂ ≤ K₀ + Q_max * K₀ := by
      have hK₀_lo : (1 / 2 : ℝ) * (2 : ℝ) ^ (-s) * A ≤ (K₀ : ℝ) := by
        have h1 := (hmb (B + h) ⟨by linarith, le_rfl⟩).1
        have h2 : -deriv g (B + h) < (K₀ : ℝ) := by
          rw [show (K₀ : ℝ) = (K_lo : ℝ) by exact_mod_cast hK₀_cast]; exact hlo_lt_Klo
        linarith
      have hK₂_hi : (K₂ : ℝ) ≤ 2 * A := by
        have h1 := (hmb B ⟨le_rfl, by linarith⟩).2.1
        have h2 : (K₂ : ℝ) < -deriv g B := by
          rw [show (K₂ : ℝ) = (K_hi : ℝ) by exact_mod_cast hK₂_cast]; exact hKhi_lt_hi
        linarith
      have hratio : (K₂ : ℝ) ≤ (2 : ℝ) ^ (s + 2) * (K₀ : ℝ) := by
        have h2eq : (2 : ℝ) ^ (s + 2) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-s) * A) = 2 * A := by
          rw [Real.rpow_add two_pos, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
          have hinv : (2 : ℝ) ^ s * (2 : ℝ) ^ (-s) = 1 := by
            rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
          calc (2 : ℝ) ^ s * 4 * (1 / 2 * (2 : ℝ) ^ (-s) * A)
              = 2 * ((2 : ℝ) ^ s * (2 : ℝ) ^ (-s)) * A := by ring
            _ = 2 * A := by rw [hinv, mul_one]
        calc (K₂ : ℝ) ≤ 2 * A := hK₂_hi
          _ = (2 : ℝ) ^ (s + 2) * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-s) * A) := h2eq.symm
          _ ≤ (2 : ℝ) ^ (s + 2) * (K₀ : ℝ) := mul_le_mul_of_nonneg_left hK₀_lo (by positivity)
      have hK₂_le_mul : (K₂ : ℝ) ≤ (Q_max : ℝ) * (K₀ : ℝ) :=
        hratio.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _))
      have hnat : K₂ ≤ Q_max * K₀ := by exact_mod_cast hK₂_le_mul
      omega
    set M_part : ℝ := (1 + (Q_max : ℝ) * (C₁ * (5 * (2 : ℝ) ^ (1 / s)))) * (B ^ κ * A ^ lam)
    have hpart : ∀ m : ℕ, K₁ ≤ m → m ≤ K₂ → ‖∑ j ∈ Finset.Ioc K₁ m, z j‖ ≤ M_part := by
      intro m hm1 hm2
      rcases hm1.eq_or_lt with rfl | hlt
      · simp only [Finset.Ioc_eq_empty_of_le le_rfl, Finset.sum_empty, norm_zero]
        dsimp only [M_part]; positivity
      · have hK₀_le_m : K₀ ≤ m := by omega
        have hpeel : Finset.Ioc K₁ m = insert K₀ (Finset.Ioc K₀ m) := by
          ext j; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hpeel, Finset.sum_insert (by simp)]
        have hstep := norm_sum_Ioc_le_mul_of_step_bound (by positivity) hblk Q_max m hK₀_le_m hm2
          (hm2.trans hK₂_le_Q)
        calc ‖z K₀ + ∑ j ∈ Finset.Ioc K₀ m, z j‖
            ≤ ‖z K₀‖ + ‖∑ j ∈ Finset.Ioc K₀ m, z j‖ := norm_add_le _ _
          _ = 1 + ‖∑ j ∈ Finset.Ioc K₀ m, z j‖ := by dsimp only [z]; rw [norm_stdExp]
          _ ≤ 1 + (Q_max : ℝ) * M_blk := add_le_add le_rfl hstep
          _ ≤ 1 * (B ^ κ * A ^ lam) + (Q_max : ℝ) * M_blk := by linarith
          _ = M_part := by dsimp only [M_part, M_blk]; ring
    -- Apply Abel summation and multiply by total variation
    have habel := norm_sum_Ioc_mul_le_abel (by omega : K₁ < K₂) w z hpart
    have hvar := dual_weight_total_variation_le hB_pos hh_pos hhB hA_pos (by linarith) hg5 hneg
      hK₀_le_K₂ hsub_K
    rw [hK₁_succ] at habel
    have hpow_id : Real.sqrt (B / A) * (B ^ κ * A ^ lam) =
        A ^ (lam - 1 / 2) * B ^ (κ + 1 / 2) := by
      rw [Real.sqrt_div hB_pos.le, Real.sqrt_eq_rpow B, Real.sqrt_eq_rpow A, div_eq_mul_inv,
        ← Real.rpow_neg hA_pos.le]
      calc B ^ (1 / 2 : ℝ) * A ^ (-(1 / 2 : ℝ)) * (B ^ κ * A ^ lam)
          = (A ^ lam * A ^ (-(1 / 2 : ℝ))) * (B ^ κ * B ^ (1 / 2 : ℝ)) := by ring
        _ = A ^ (lam + -(1 / 2 : ℝ)) * B ^ (κ + 1 / 2) := by
            rw [← Real.rpow_add hA_pos, ← Real.rpow_add hB_pos]
        _ = A ^ (lam - 1 / 2) * B ^ (κ + 1 / 2) := by rw [sub_eq_add_neg]
    calc ‖∑ k ∈ Finset.Ioc K₁ K₂, (w k : ℂ) * z k‖
        ≤ (|w K₂| + ∑ k ∈ Finset.Ico K₀ K₂, |w k - w (k + 1)|) * M_part := habel
      _ ≤ (C_var * Real.sqrt (B / A)) * M_part :=
          mul_le_mul_of_nonneg_right hvar (by dsimp only [M_part]; positivity)
      _ = C_var * (1 + (Q_max : ℝ) * (C₁ * (5 * (2 : ℝ) ^ (1 / s)))) *
            (Real.sqrt (B / A) * (B ^ κ * A ^ lam)) := by dsimp only [M_part]; ring
      _ = C_var * (1 + (Q_max : ℝ) * (C₁ * (5 * (2 : ℝ) ^ (1 / s)))) *
            (A ^ (lam - 1 / 2) * B ^ (κ + 1 / 2)) := by rw [hpow_id]
  · simp only [Finset.Icc_eq_empty hK, Finset.sum_empty, norm_zero]
    have hs : 0 < s := (hasMonomialSmoothScaleOrder_iff.mp hg).1
    positivity

private lemma bProcess_of_half_lt_lam {κ lam : ℝ} (hpair : IsGKExponentPair κ lam)
    (hlam_gt : 1 / 2 < lam) :
    IsGKExponentPair (lam - 1 / 2) (κ + 1 / 2) := by
  rcases isGKExponentPair_iff.mp hpair with ⟨hκ0, hκ1, hlam0, hlam1, _⟩
  set κ' : ℝ := lam - 1 / 2
  set lam' : ℝ := κ + 1 / 2
  have hκ'_pos : 0 < κ' := by dsimp only [κ']; linarith
  have hκ'_le : κ' ≤ 1 / 2 := by dsimp only [κ']; linarith
  have hlam'_ge : 1 / 2 ≤ lam' := by dsimp only [lam']; linarith
  have hlam'_le : lam' ≤ 1 := by dsimp only [lam']; linarith
  refine isGKExponentPair_iff.mpr ⟨hκ'_pos.le, hκ'_le, hlam'_ge, hlam'_le, fun s hs ↦ ?_⟩
  obtain ⟨P₁, hP₁, ε₁, hε₁0, _, C₁, hC₁, hbound₁⟩ := hpair.bound (one_div_pos.mpr hs)
  obtain ⟨ε₀, hε₀0, _, hdual⟩ := hasMonomialSmoothScaleOrder_legendreDualPhase P₁ hs hε₁0
  set P : ℕ := max 5 (P₁ + 1)
  set ε : ℝ := min ε₀ (1 / 4)
  have hε_pos : 0 < ε := lt_min hε₀0 (by norm_num)
  have hε_quarter : ε ≤ 1 / 4 := min_le_right _ _
  have hε_half : ε < 1 / 2 := lt_of_le_of_lt hε_quarter (by norm_num)
  have hε_le₀ : ε ≤ ε₀ := min_le_left _ _
  set A₀ : ℝ := max 1 (8 * (2 : ℝ) ^ (s + 1))
  have hA₀_ge1 : 1 ≤ A₀ := le_max_left _ _
  set C_half : ℝ :=
    ((18 * ((1 + ε) * s) + 112 * (1 + ε)) /
        Real.sqrt ((1 - ε) * (2 : ℝ) ^ (-(s + 1)) * s) +
      1 / ((1 - ε) * (2 : ℝ) ^ (-s)) + 3) * A₀ ^ (1 / 2 : ℝ)
  set α₂ : ℝ := s * (2 : ℝ) ^ (-(s + 2))
  set C_var : ℝ := (Real.sqrt α₂)⁻¹ + 3 * (s * (s + 1)) / (α₂ ^ 2 * Real.sqrt α₂)
  set Q_max : ℕ := ⌈(2 : ℝ) ^ (s + 2)⌉₊
  set C_wdual : ℝ := C_var * (1 + (Q_max : ℝ) * (C₁ * (5 * (2 : ℝ) ^ (1 / s))))
  set C_sp : ℝ := stationaryPhaseMonomialConst s
  have hC_sp_pos : 0 < C_sp := stationaryPhaseMonomialConst_pos hs
  set C_big : ℝ :=
    1 + C_wdual + (16 / Real.sqrt α₂ + 2 * C_sp) +
      (8 + 2 * C_sp) * (1 + (4 : ℝ) ^ κ' / κ') + C_sp * (5 / 2)
  set C : ℝ := max C_half C_big
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity : 0 < C_big) (le_max_right _ _)
  refine ⟨P, by omega, ε, hε_pos, hε_half, C, hC_pos, fun B h A g hB hh1 hhB hA hg ↦ ?_⟩
  -- Case 1: A ≤ A₀ via the unconditional (1/2, 1/2) bound
  by_cases hA_le : A ≤ A₀
  · have hhh := norm_sum_stdExp_le_half_half_of_hasMonomialSmoothScaleOrder (by omega : 2 ≤ P)
      hB hh1 hhB hA hε_pos.le (by linarith) hg
    have hA₀_half : 1 ≤ A₀ ^ (1 / 2 : ℝ) := Real.one_le_rpow hA₀_ge1 (by norm_num)
    have hA_pow : A ^ (1 / 2 : ℝ) ≤ A₀ ^ (1 / 2 : ℝ) * A ^ κ' := by
      rcases le_or_gt A 1 with hA1 | hA1
      · calc A ^ (1 / 2 : ℝ) ≤ A ^ κ' := Real.rpow_le_rpow_of_exponent_ge hA hA1 hκ'_le
          _ = 1 * A ^ κ' := (one_mul _).symm
          _ ≤ A₀ ^ (1 / 2 : ℝ) * A ^ κ' := mul_le_mul_of_nonneg_right hA₀_half (by positivity)
      · calc A ^ (1 / 2 : ℝ) ≤ A₀ ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hA.le hA_le (by norm_num)
          _ = A₀ ^ (1 / 2 : ℝ) * 1 := (mul_one _).symm
          _ ≤ A₀ ^ (1 / 2 : ℝ) * A ^ κ' :=
              mul_le_mul_of_nonneg_left (Real.one_le_rpow hA1.le hκ'_pos.le) (by positivity)
    have hB_pow : B ^ (1 / 2 : ℝ) ≤ B ^ lam' := Real.rpow_le_rpow_of_exponent_le hB hlam'_ge
    have hbrack : A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) + A⁻¹ ≤
        A₀ ^ (1 / 2 : ℝ) * (A ^ κ' * B ^ lam' + A⁻¹) := by
      have h1 : A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) ≤ A₀ ^ (1 / 2 : ℝ) * (A ^ κ' * B ^ lam') := by
        calc A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ)
            ≤ (A₀ ^ (1 / 2 : ℝ) * A ^ κ') * B ^ lam' :=
              mul_le_mul hA_pow hB_pow (by positivity) (by positivity)
          _ = A₀ ^ (1 / 2 : ℝ) * (A ^ κ' * B ^ lam') := by ring
      have h2 : A⁻¹ ≤ A₀ ^ (1 / 2 : ℝ) * A⁻¹ := le_mul_of_one_le_left (by positivity) hA₀_half
      linarith
    have hpref_nn : 0 ≤ (18 * ((1 + ε) * s) + 112 * (1 + ε)) /
          Real.sqrt ((1 - ε) * (2 : ℝ) ^ (-(s + 1)) * s) +
        1 / ((1 - ε) * (2 : ℝ) ^ (-s)) + 3 := by
      have h1m : 0 < 1 - ε := by linarith
      positivity
    refine hhh.trans ?_
    calc _ ≤ ((18 * ((1 + ε) * s) + 112 * (1 + ε)) /
            Real.sqrt ((1 - ε) * (2 : ℝ) ^ (-(s + 1)) * s) +
          1 / ((1 - ε) * (2 : ℝ) ^ (-s)) + 3) * (A₀ ^ (1 / 2 : ℝ) * (A ^ κ' * B ^ lam' + A⁻¹)) :=
          mul_le_mul_of_nonneg_left hbrack hpref_nn
      _ = C_half * (A ^ κ' * B ^ lam' + A⁻¹) := by dsimp only [C_half]; ring
      _ ≤ C * (A ^ κ' * B ^ lam' + A⁻¹) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  -- Case 2: A > A₀
  push Not at hA_le
  have hA1 : 1 < A := lt_of_le_of_lt hA₀_ge1 hA_le
  -- WLOG reduce to deriv g B < 0 by complex conjugation / negation
  suffices hmain : ∀ f : ℝ → ℝ, HasMonomialSmoothScaleOrder P f B h s A ε → deriv f B < 0 →
      ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (f n)‖ ≤ C_big * (A ^ κ' * B ^ lam') by
    have hne0 : deriv g B ≠ 0 := by
      rcases hasMonomialSmoothScaleOrder_iff.mp hg with ⟨_, _, σ, hσ, hbd⟩
      have h0B := hbd 0 (by omega) B ⟨le_rfl, by linarith⟩
      simp only [zero_add, pow_zero, Finset.range_zero, Finset.prod_empty, mul_one, Nat.cast_zero,
        add_zero, iteratedDeriv_one] at h0B
      have hBB : A * B ^ s * B ^ (-s) = A := by
        rw [mul_assoc, ← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero, mul_one]
      rw [mul_assoc σ, hBB, mul_assoc ε, hBB] at h0B
      intro h0; rw [h0, zero_sub, abs_neg, abs_mul, abs_of_pos hA] at h0B
      rcases hσ with rfl | rfl <;> simp at h0B <;> nlinarith
    have hbd_big : ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ ≤
        C_big * (A ^ κ' * B ^ lam') := by
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · exact hmain g hg hlt
      · have hnorm_neg : ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖ =
            ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (-g n)‖ := by
          rw [← norm_star, star_sum]
          congr 1; exact Finset.sum_congr rfl fun n _ ↦ star_stdExp (g n)
        rw [hnorm_neg]
        exact hmain (fun x ↦ -g x) hg.neg (by rw [deriv.fun_neg]; linarith)
    calc ‖∑ n ∈ Finset.Ioc ⌊B⌋₊ ⌊B + h⌋₊, stdExp (g n)‖
        ≤ C_big * (A ^ κ' * B ^ lam') := hbd_big
      _ ≤ C_big * (A ^ κ' * B ^ lam' + A⁻¹) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
      _ ≤ C * (A ^ κ' * B ^ lam' + A⁻¹) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  intro f hf hf_neg
  have h1_le_AB : 1 ≤ A ^ κ' * B ^ lam' :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hA1.le hκ'_pos.le)
      (Real.one_le_rpow hB (by linarith))
  set M₀ : ℕ := ⌊B⌋₊
  set N : ℕ := ⌊B + h⌋₊
  set M₁ : ℕ := M₀ + 1
  by_cases hMN : M₁ < N
  · have hpeel : Finset.Ioc M₀ N = insert M₁ (Finset.Ioc M₁ N) := by
      ext n; simp only [Finset.mem_Ioc, Finset.mem_insert]; dsimp only [M₁]; omega
    have hBM₁ : B ≤ (M₁ : ℝ) := by dsimp only [M₁, M₀]; push_cast; exact (Nat.lt_floor_add_one B).le
    have hNBh : (N : ℝ) ≤ B + h := Nat.floor_le (by linarith)
    have hf5 : HasMonomialSmoothScaleOrder 5 f B h s A ε := hf.mono_order (le_max_left _ _)
    have hred := norm_sum_Ioc_stdExp_sub_legendreDual_le (by linarith) (by linarith) hhB hA
      (by linarith) hf5 hf_neg hMN hBM₁ hNBh
    have hdual_bd := bProcess_weighted_dual_sum_le hκ0 hκ1 hlam0 hlam1 hs hC₁ hbound₁ hdual
      hB hh1 hhB hA_le hε_pos.le hε_le₀ hε_quarter hf hf_neg hMN hBM₁ hNBh
    have hsqrt_le : Real.sqrt (B / A) ≤ A ^ κ' * B ^ lam' := by
      rw [Real.sqrt_div (by linarith), Real.sqrt_eq_rpow B, Real.sqrt_eq_rpow A, div_eq_mul_inv,
        ← Real.rpow_neg hA.le, mul_comm]
      exact mul_le_mul
        (Real.rpow_le_rpow_of_exponent_le hA1.le (by linarith))
        (Real.rpow_le_rpow_of_exponent_le hB hlam'_ge)
        (by positivity) (by positivity)
    have hlog_le : 1 + Real.log (2 * A + 2) ≤ (1 + (4 : ℝ) ^ κ' / κ') * (A ^ κ' * B ^ lam') :=
      (one_add_log_two_mul_add_two_le hA1.le hκ'_pos).trans
        (mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hB (by linarith)))
          (by positivity))
    have hinv_le : (3 / 2 : ℝ) + A⁻¹ ≤ (5 / 2 : ℝ) * (A ^ κ' * B ^ lam') := by
      have hAinv1 : A⁻¹ ≤ 1 := (inv_le_one₀ hA).mpr hA1.le
      nlinarith
    have htri_M₁ : ‖∑ n ∈ Finset.Ioc M₁ N, stdExp (f n)‖ ≤
        ‖stdExp (1 / 8) *
          ∑ k ∈ Finset.Icc (⌊-deriv f N⌋ + 1) (⌈-deriv f M₁⌉ - 1),
            (Real.sqrt (iteratedDeriv 2 f (legendreInv f B h (k : ℝ))) : ℂ)⁻¹ *
              stdExp (legendreDualPhase f B h (k : ℝ))‖ +
        ‖(∑ n ∈ Finset.Ioc M₁ N, stdExp (f n)) -
          stdExp (1 / 8) *
            ∑ k ∈ Finset.Icc (⌊-deriv f N⌋ + 1) (⌈-deriv f M₁⌉ - 1),
              (Real.sqrt (iteratedDeriv 2 f (legendreInv f B h (k : ℝ))) : ℂ)⁻¹ *
                stdExp (legendreDualPhase f B h (k : ℝ))‖ := by
      have h := norm_add_le
        (stdExp (1 / 8) *
          ∑ k ∈ Finset.Icc (⌊-deriv f N⌋ + 1) (⌈-deriv f M₁⌉ - 1),
            (Real.sqrt (iteratedDeriv 2 f (legendreInv f B h (k : ℝ))) : ℂ)⁻¹ *
              stdExp (legendreDualPhase f B h (k : ℝ)))
        ((∑ n ∈ Finset.Ioc M₁ N, stdExp (f n)) -
          stdExp (1 / 8) *
            ∑ k ∈ Finset.Icc (⌊-deriv f N⌋ + 1) (⌈-deriv f M₁⌉ - 1),
              (Real.sqrt (iteratedDeriv 2 f (legendreInv f B h (k : ℝ))) : ℂ)⁻¹ *
                stdExp (legendreDualPhase f B h (k : ℝ)))
      simpa only [add_sub_cancel] using h
    rw [norm_mul, norm_stdExp, one_mul] at htri_M₁
    rw [hpeel, Finset.sum_insert (by simp)]
    have hstep1 : ‖stdExp (f M₁) + ∑ n ∈ Finset.Ioc M₁ N, stdExp (f n)‖ ≤
        1 + ‖∑ n ∈ Finset.Ioc M₁ N, stdExp (f n)‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_stdExp])
    have hcoeff1 : (16 / Real.sqrt α₂ + 2 * C_sp) * Real.sqrt (B / A) ≤
        (16 / Real.sqrt α₂ + 2 * C_sp) * (A ^ κ' * B ^ lam') :=
      mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    have hcoeff2 : (8 + 2 * C_sp) * (1 + Real.log (2 * A + 2)) ≤
        (8 + 2 * C_sp) * ((1 + (4 : ℝ) ^ κ' / κ') * (A ^ κ' * B ^ lam')) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    have hcoeff3 : C_sp * (3 / 2 + A⁻¹) ≤ C_sp * ((5 / 2 : ℝ) * (A ^ κ' * B ^ lam')) :=
      mul_le_mul_of_nonneg_left hinv_le hC_sp_pos.le
    calc ‖stdExp (f M₁) + ∑ n ∈ Finset.Ioc M₁ N, stdExp (f n)‖
        ≤ 1 + (C_wdual * (A ^ κ' * B ^ lam') +
            ((16 / Real.sqrt α₂ + 2 * C_sp) * Real.sqrt (B / A) +
              (8 + 2 * C_sp) * (1 + Real.log (2 * A + 2)) + C_sp * (3 / 2 + A⁻¹))) := by
          linarith [hstep1, htri_M₁, hred, hdual_bd]
      _ ≤ 1 * (A ^ κ' * B ^ lam') + (C_wdual * (A ^ κ' * B ^ lam') +
            ((16 / Real.sqrt α₂ + 2 * C_sp) * (A ^ κ' * B ^ lam') +
              (8 + 2 * C_sp) * ((1 + (4 : ℝ) ^ κ' / κ') * (A ^ κ' * B ^ lam')) +
              C_sp * ((5 / 2 : ℝ) * (A ^ κ' * B ^ lam')))) := by
          linarith [h1_le_AB, hcoeff1, hcoeff2, hcoeff3]
      _ = C_big * (A ^ κ' * B ^ lam') := by dsimp only [C_big]; ring
  · have hcard : ((Finset.Ioc M₀ N).card : ℝ) ≤ 1 := by
      rw [Nat.card_Ioc]; exact_mod_cast (show N - M₀ ≤ 1 by dsimp only [M₁] at hMN; omega)
    have h1_le_Cbig : 1 ≤ C_big := by
      dsimp only [C_big]
      have h1 : 0 ≤ C_wdual := by positivity
      have h2 : 0 ≤ 16 / Real.sqrt α₂ + 2 * C_sp := by positivity
      have h3 : 0 ≤ (8 + 2 * C_sp) * (1 + (4 : ℝ) ^ κ' / κ') := by positivity
      have h4 : 0 ≤ C_sp * (5 / 2) := by positivity
      linarith
    calc ‖∑ n ∈ Finset.Ioc M₀ N, stdExp (f n)‖
        ≤ ((Finset.Ioc M₀ N).card : ℝ) := (norm_sum_le _ _).trans_eq (by simp)
      _ ≤ 1 := hcard
      _ ≤ 1 * (A ^ κ' * B ^ lam') := by linarith
      _ ≤ C_big * (A ^ κ' * B ^ lam') := mul_le_mul_of_nonneg_right h1_le_Cbig (by positivity)

/-- **Van der Corput $B$-process** (Graham--Kolesnik, 1991, Theorem 3.1): if $(\kappa, \lambda)$
is a finite-order Graham--Kolesnik exponent pair satisfying $\lambda > 1/2$ or $\kappa = 1/2$, then
$(\lambda - 1/2, \kappa + 1/2)$ is also a finite-order Graham--Kolesnik exponent pair. -/
theorem IsGKExponentPair.bProcess {κ lam : ℝ} (hpair : IsGKExponentPair κ lam)
    (hlam : 1 / 2 < lam ∨ κ = 1 / 2) :
    IsGKExponentPair (lam - 1 / 2) (κ + 1 / 2) := by
  rcases eq_or_lt_of_le (isGKExponentPair_iff.mp hpair).2.2.1 with hlam_eq | hlam_gt
  · have hκ_eq : κ = 1 / 2 := hlam.resolve_left (by linarith)
    rw [← hlam_eq, hκ_eq, sub_self, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
    exact isGKExponentPair_zero_one
  · exact bProcess_of_half_lt_lam hpair hlam_gt

/-- Explicit Graham--Kolesnik exponent pair $(2/7, 4/7) = B A^2 (1/2, 1/2)$. -/
theorem isGKExponentPair_two_sevenths_four_sevenths : IsGKExponentPair (2 / 7) (4 / 7) := by
  rw [show (2 / 7 : ℝ) = 11 / 14 - 1 / 2 by norm_num,
    show (4 / 7 : ℝ) = 1 / 14 + 1 / 2 by norm_num]
  exact isGKExponentPair_one_fourteenth_eleven_fourteenths.bProcess (Or.inl (by norm_num))

/-- Explicit Graham--Kolesnik exponent pair $(1/9, 13/18) = A B A^2 (1/2, 1/2)$. -/
theorem isGKExponentPair_one_ninth_thirteen_eighteenths : IsGKExponentPair (1 / 9) (13 / 18) := by
  rw [show (1 / 9 : ℝ) = (2 / 7) / (2 * (2 / 7) + 2) by norm_num,
    show (13 / 18 : ℝ) = (2 / 7 + 4 / 7 + 1) / (2 * (2 / 7) + 2) by norm_num]
  exact isGKExponentPair_two_sevenths_four_sevenths.aProcess

/-- Explicit Graham--Kolesnik exponent pair $(1/20, 33/40) = A^2 B A^2 (1/2, 1/2)$. -/
theorem isGKExponentPair_one_twentieth_thirtythree_fortieths :
    IsGKExponentPair (1 / 20) (33 / 40) := by
  rw [show (1 / 20 : ℝ) = (1 / 9) / (2 * (1 / 9) + 2) by norm_num,
    show (33 / 40 : ℝ) = (1 / 9 + 13 / 18 + 1) / (2 * (1 / 9) + 2) by norm_num]
  exact isGKExponentPair_one_ninth_thirteen_eighteenths.aProcess

/-- Explicit Graham--Kolesnik exponent pair $(13/40, 11/20) = B A^2 B A^2 (1/2, 1/2)$. -/
theorem isGKExponentPair_thirteen_fortieths_eleven_twentieths :
    IsGKExponentPair (13 / 40) (11 / 20) := by
  rw [show (13 / 40 : ℝ) = 33 / 40 - 1 / 2 by norm_num,
    show (11 / 20 : ℝ) = 1 / 20 + 1 / 2 by norm_num]
  exact isGKExponentPair_one_twentieth_thirtythree_fortieths.bProcess (Or.inl (by norm_num))

/-- Explicit Graham--Kolesnik exponent pair $(13/106, 75/106) = A B A^2 B A^2 (1/2, 1/2)$. -/
theorem isGKExponentPair_thirteen_onehundredsixths_seventyfive_onehundredsixths :
    IsGKExponentPair (13 / 106) (75 / 106) := by
  rw [show (13 / 106 : ℝ) = (13 / 40) / (2 * (13 / 40) + 2) by norm_num,
    show (75 / 106 : ℝ) = (13 / 40 + 11 / 20 + 1) / (2 * (13 / 40) + 2) by norm_num]
  exact isGKExponentPair_thirteen_fortieths_eleven_twentieths.aProcess

/-- Explicit Graham--Kolesnik exponent pair $(11/53, 33/53) = B A B A^2 B A^2 (1/2, 1/2)$. -/
theorem isGKExponentPair_eleven_fiftythirds_thirtythree_fiftythirds :
    IsGKExponentPair (11 / 53) (33 / 53) := by
  rw [show (11 / 53 : ℝ) = 75 / 106 - 1 / 2 by norm_num,
    show (33 / 53 : ℝ) = 13 / 106 + 1 / 2 by norm_num]
  exact isGKExponentPair_thirteen_onehundredsixths_seventyfive_onehundredsixths.bProcess
    (Or.inl (by norm_num))

end BProcessMain

end CircleMethod
