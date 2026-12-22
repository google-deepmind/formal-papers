module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletPower
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.NumberTheory.LSeries.SmoothedSum.Basic
import TauCeti.NumberTheory.LSeries.SmoothedSum.Contour
import TauCeti.NumberTheory.LSeries.SmoothedSum.ContourEstimate
import TauCeti.NumberTheory.LSeries.SmoothedSum.MoebiusMollifier
import TauCeti.NumberTheory.LSeries.SmoothedSum.Prefix
import TauCeti.NumberTheory.LSeries.SmoothedSum.ZeroFreeRegion

/-!
# Truncated Möbius Mollifier and Mellin-Inversion Zero-Detection Dichotomy

This module establishes the analytic zero-detection dichotomy (`exists_zero_detection_dichotomy`):
using the truncated Möbius mollifier `M_{X₀}(s) = ∑_{m ≤ X₀} μ(m) m^{-s}` and a contour shift of
the Mellin inverse of `Y^w Γ(w) ζ(w + ρ) M_{X₀}(w + ρ)` from `Re w = 2` to `Re w = 1/2 - Re ρ`,
every zero `ρ` of `riemannZeta` with `7/12 < Re ρ < 1` and `(log T)^2 ≤ |Im ρ| ≤ T` satisfies
either a Type I large-value Dirichlet polynomial bound on `(X₀, U]` or a Type II critical-line
integral bound.
-/

@[expose] public section

open Complex Real Filter MeasureTheory Finset
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius LSeries.notation

namespace RiemannZeta

/-! ### Truncated Möbius Mollifier and Mellin-Inversion Zero-Detection Dichotomy -/

/-- Truncated Möbius mollifier `M_{X₀}(s) = ∑_{1 ≤ m ≤ X₀} μ(m) m^{-s}`. -/
noncomputable def mollifierDirichlet (X₀ : ℕ) (s : ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 X₀, (ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-s)

/-- Dirichlet convolution `a_{X₀}(n) = ∑_{d ∣ n, d ≤ X₀} μ(d)` of `1` with the truncated Möbius
function `μ · 1_{≤ X₀}`. -/
def mollifierConv (X₀ : ℕ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else ∑ d ∈ n.divisors.filter (· ≤ X₀), (ArithmeticFunction.moebius d : ℂ)

/-- The mollifier convolution vanishes at `n = 0`. -/
@[simp]
theorem mollifierConv_zero (X₀ : ℕ) : mollifierConv X₀ 0 = 0 := by simp [mollifierConv]

/-- For `1 ≤ X₀`, the mollifier convolution takes value `1` at `n = 1`. -/
theorem mollifierConv_one {X₀ : ℕ} (hX : 1 ≤ X₀) : mollifierConv X₀ 1 = 1 := by
  simp [mollifierConv, Finset.filter_singleton, hX]

/-- Möbius cancellation: `mollifierConv X₀ n = 0` for all `2 ≤ n ≤ X₀`. -/
theorem mollifierConv_eq_zero_of_le {X₀ n : ℕ} (h2 : 2 ≤ n) (hle : n ≤ X₀) :
    mollifierConv X₀ n = 0 := by
  have hn0 : n ≠ 0 := by omega
  simp only [mollifierConv, hn0, ↓reduceIte]
  have hfilt : n.divisors.filter (· ≤ X₀) = n.divisors :=
    Finset.filter_true_of_mem fun d hd ↦
      (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1).trans hle
  rw [hfilt]
  have h := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) n
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply, show n ≠ 1 by omega,
    ↓reduceIte] at h
  have hsum_int : ∑ d ∈ n.divisors, (μ d : ℤ) = 0 := by
    rw [← Nat.sum_divisorsAntidiagonal (f := fun d _ ↦ (μ d : ℤ))]
    convert h using 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp2 : p.2 ≠ 0 := by
      have hm := (Nat.mem_divisorsAntidiagonal.mp hp).1
      intro h0; rw [h0, mul_zero] at hm; exact hn0 hm.symm
    simp [hp2]
  exact_mod_cast hsum_int

/-- Pointwise divisor bound `‖mollifierConv X₀ n‖ ≤ d_2(n)`. -/
theorem norm_mollifierConv_le_iterDivCount (X₀ n : ℕ) :
    ‖mollifierConv X₀ n‖ ≤ (iterDivCount 2 n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp only [mollifierConv, hn, ↓reduceIte]
    have hd2 : (iterDivCount 2 n : ℝ) = ∑ _d ∈ n.divisors, (1 : ℝ) := by
      rw [iterDivCount_two_eq_card_divisors, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hd2]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ d ∈ n.divisors.filter (· ≤ X₀), ‖(μ d : ℂ)‖
        ≤ ∑ d ∈ n.divisors.filter (· ≤ X₀), (1 : ℝ) := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          rw [Complex.norm_intCast]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ zero_le_one

/-- `‖M_{X₀}(s)‖ ≤ 2 * X₀^{1/2}` on `Re s ≥ 1/2`. -/
theorem norm_mollifierDirichlet_le_two_sqrt {X₀ : ℕ} {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) :
    ‖mollifierDirichlet X₀ s‖ ≤ 2 * Real.sqrt (X₀ : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ m ∈ Finset.Icc 1 X₀,
      ‖(μ m : ℂ) * (m : ℂ) ^ (-s)‖ ≤ 2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hμ : ‖(μ m : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
    have hpow : ‖(m : ℂ) ^ (-s)‖ ≤ (m : ℝ) ^ (-1 / 2 : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos, neg_re]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm.1) (by linarith)
    have hsqrt : (m : ℝ) ^ (-1 / 2 : ℝ) ≤
        2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) := by
      have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm.1, Nat.cast_one]
      have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
      have hsum_pos : 0 < Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) := by positivity
      have hdiff_id : (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) *
          (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) = 1 := by
        have h1' : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
        have h2' : (Real.sqrt ((m - 1 : ℕ) : ℝ)) ^ 2 = (m : ℝ) - 1 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _), hm1]
        nlinarith
      have hle_sum : Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
        have : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le m 1)
        linarith
      have hrpow_inv : (m : ℝ) ^ (-1 / 2 : ℝ) = (Real.sqrt (m : ℝ))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hm_pos.le]; congr 1; ring
      rw [hrpow_inv]
      have h2_le : 1 / (2 * Real.sqrt (m : ℝ)) ≤
          Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        calc (1 : ℝ) = (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) *
              (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) := hdiff_id.symm
          _ ≤ (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) * (2 * Real.sqrt (m : ℝ)) := by
              have hnn : 0 ≤ Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ) := by
                have := Real.sqrt_le_sqrt (show ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) by
                  exact_mod_cast Nat.sub_le m 1)
                linarith
              gcongr
      have heq : (Real.sqrt (m : ℝ))⁻¹ = 2 * (1 / (2 * Real.sqrt (m : ℝ))) := by
        field_simp [hsq_pos.ne']
      linarith
    calc ‖(μ m : ℂ) * (m : ℂ) ^ (-s)‖ = ‖(μ m : ℂ)‖ * ‖(m : ℂ) ^ (-s)‖ := norm_mul _ _
      _ ≤ 1 * (m : ℝ) ^ (-1 / 2 : ℝ) := mul_le_mul hμ hpow (norm_nonneg _) zero_le_one
      _ = (m : ℝ) ^ (-1 / 2 : ℝ) := one_mul _
      _ ≤ 2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) := hsqrt
  have htel : ∀ N : ℕ, ∑ m ∈ Finset.Icc 1 N,
      2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) = 2 * Real.sqrt (N : ℝ) := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel]
      ring
  exact (Finset.sum_le_sum h1).trans_eq (htel X₀)

/-- `‖M_{X₀}(1)‖ ≤ 1 + log X₀` for `X₀ ≥ 1`. -/
theorem norm_mollifierDirichlet_one_le {X₀ : ℕ} (hX : 1 ≤ X₀) :
    ‖mollifierDirichlet X₀ 1‖ ≤ 1 + Real.log (X₀ : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ m ∈ Finset.Icc 1 X₀, ‖(μ m : ℂ) * (m : ℂ) ^ (-(1 : ℂ))‖
      ≤ ∑ m ∈ Finset.Icc 1 X₀, (1 : ℝ) / (m : ℝ) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [Finset.mem_Icc] at hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [norm_mul, Complex.norm_intCast, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hm_pos]
        simp only [neg_re, one_re, Real.rpow_neg_one, one_div]
        have hμ : (|(μ m : ℤ)| : ℝ) ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
        simpa using mul_le_mul_of_nonneg_right hμ (inv_nonneg.mpr hm_pos.le)
    _ ≤ 1 + Real.log (X₀ : ℝ) := harmonic_sum_le_one_add_log X₀ hX

/-- The Dirichlet series of `mollifierConv X₀` equals `riemannZeta s * mollifierDirichlet X₀ s`
on `Re s > 1`. -/
theorem LSeries_mollifierConv_eq (X₀ : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (mollifierConv X₀) s ∧
    LSeries (mollifierConv X₀) s = riemannZeta s * mollifierDirichlet X₀ s := by
  set g : ℕ → ℂ := fun m ↦ if 1 ≤ m ∧ m ≤ X₀ then (μ m : ℂ) else 0
  have hg_sum : LSeriesSummable g s := by
    refine summable_of_ne_finset_zero (s := Finset.Icc 1 X₀) fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    simp [LSeries.term, g, hn]
  have h1_sum : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.mpr hs
  have hconv_eq : ((1 : ℕ → ℂ) ⍟ g) = mollifierConv X₀ := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [mollifierConv]
    · rw [LSeries.convolution_def]
      simp only [mollifierConv, hn, ↓reduceIte, Pi.one_apply, one_mul]
      have hswap : ∑ p ∈ n.divisorsAntidiagonal, g p.2 = ∑ d ∈ n.divisors, g d := by
        rw [Nat.sum_divisorsAntidiagonal (f := fun _ d ↦ g d)]
        exact Finset.sum_nbij (fun d ↦ n / d)
          (fun d hd ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, hn⟩)
          (fun d₁ hd₁ d₂ hd₂ h ↦ by
            have h1 := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd₁).1
            have h2 := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd₂).1
            dsimp only at h
            have hq0 : n / d₁ ≠ 0 := by
              intro hz; rw [hz, mul_zero] at h1; exact hn h1.symm
            exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) (by rw [h1, h, h2]))
          (fun q hq ↦ ⟨n / q,
            Finset.mem_coe.mpr (Nat.mem_divisors.mpr
              ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hq).1, hn⟩),
            by dsimp only; exact Nat.div_div_self (Nat.mem_divisors.mp hq).1 hn⟩)
          (fun _ _ ↦ rfl)
      rw [hswap]
      simp only [g]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hdvd, hn0⟩, _, hle⟩; exact ⟨⟨hdvd, hn0⟩, hle⟩
      · rintro ⟨⟨hdvd, hn0⟩, hle⟩
        exact ⟨⟨hdvd, hn0⟩, Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0), hle⟩
  have hg_val : LSeries g s = mollifierDirichlet X₀ s := by
    rw [LSeries, tsum_eq_sum (s := Finset.Icc 1 X₀) (fun n hn ↦ by
      rw [Finset.mem_Icc] at hn; simp [LSeries.term, g, hn])]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    have hm0 : m ≠ 0 := by omega
    simp only [LSeries.term, g, hm, hm0, and_self, ↓reduceIte, Complex.cpow_neg, div_eq_mul_inv]
  refine ⟨?_, ?_⟩
  · rw [← hconv_eq]; exact h1_sum.convolution hg_sum
  · rw [← hconv_eq, LSeries_convolution' h1_sum hg_sum, LSeries_one_eq_riemannZeta hs, hg_val]

/-- Uniform exponential decay of `Complex.Gamma (u + v * I)` on any vertical strip
`-1/2 ≤ u ≤ 2` avoiding `u = 0` (`|u| ≥ 1/12` or `|v| ≥ 1`). -/
private lemma exists_norm_Gamma_strip_exp_le :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, (-1 / 2 : ℝ) ≤ w.re → w.re ≤ 2 →
      ((1 / 12 : ℝ) ≤ ‖w‖) →
      ‖Complex.Gamma w‖ ≤ C * Real.exp (-|w.im|) := by
  obtain ⟨_, c₂, _, hc₂, hst⟩ := exists_stirling_bounds_on_strip (B := 3) (by norm_num)
  -- On `w.re ∈ [-1/2, 2]`, `(w + 1).re ∈ [1/2, 3] ⊆ [1/4, 3]` and `Gamma w = Gamma (w + 1) / w`.
  -- Also `(1 + |y|)^(5/2) * exp(-(π/2 - 1) * |y|) ≤ C_poly`.
  have hpi_sub : 0 < π / 2 - 1 := by linarith [Real.pi_gt_three]
  set c₀ : ℝ := π / 2 - 1
  have hpoly : ∀ y : ℝ, 0 ≤ y → (1 + y) ^ (3 : ℕ) * Real.exp (-c₀ * y) ≤
      (8 : ℝ) * (6 / c₀ ^ 3 + 1) := by
    intro y hy
    have hexp_ge : 1 + (c₀ * y) ^ 3 / 6 ≤ Real.exp (c₀ * y) := by
      have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ c₀ * y) 4
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat,
        show Nat.factorial 3 = 6 by decide] at h
      have h1 : 0 ≤ c₀ * y := by positivity
      have h2 : 0 ≤ (c₀ * y) ^ 2 / 2 := by positivity
      linarith
    have hcub : (1 + y) ^ (3 : ℕ) ≤ 8 * (1 + y ^ 3) := by
      rcases le_or_gt y 1 with hy1 | hy1
      · have h1 : (1 + y) ^ (3 : ℕ) ≤ 8 := by
          calc (1 + y) ^ (3 : ℕ) ≤ (2 : ℝ) ^ (3 : ℕ) :=
                pow_le_pow_left₀ (by linarith) (by linarith) 3
            _ = 8 := by norm_num
        nlinarith [pow_nonneg hy 3]
      · have h1 : 1 + y ≤ 2 * y := by linarith
        have h2 : (1 + y) ^ (3 : ℕ) ≤ (2 * y) ^ (3 : ℕ) := pow_le_pow_left₀ (by linarith) h1 3
        nlinarith
    have hrat : (1 + y ^ 3) / Real.exp (c₀ * y) ≤ 6 / c₀ ^ 3 + 1 := by
      rw [div_le_iff₀ (Real.exp_pos _)]
      have h1 : (1 : ℝ) ≤ Real.exp (c₀ * y) := Real.one_le_exp (by positivity)
      have h2 : y ^ 3 ≤ (6 / c₀ ^ 3) * Real.exp (c₀ * y) := by
        have h3 : (c₀ * y) ^ 3 / 6 ≤ Real.exp (c₀ * y) := by linarith
        have h4 : y ^ 3 = (6 / c₀ ^ 3) * ((c₀ * y) ^ 3 / 6) := by
          rw [mul_pow]; field_simp [hpi_sub.ne']
        rw [h4]
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
      linarith
    rw [show -c₀ * y = -(c₀ * y) by ring, Real.exp_neg, ← div_eq_mul_inv]
    calc (1 + y) ^ 3 / Real.exp (c₀ * y)
        ≤ (8 * (1 + y ^ 3)) / Real.exp (c₀ * y) := by gcongr
      _ = 8 * ((1 + y ^ 3) / Real.exp (c₀ * y)) := by ring
      _ ≤ 8 * (6 / c₀ ^ 3 + 1) := by gcongr
  refine ⟨12 * c₂ * (8 * (6 / c₀ ^ 3 + 1)), by positivity, fun w hlo hhi hnorm ↦ ?_⟩
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, norm_zero] at hnorm; linarith
  have hG : Complex.Gamma w = Complex.Gamma (w + 1) / w := by
    rw [Complex.Gamma_add_one w hw0, mul_div_cancel_left₀ _ hw0]
  have hst1 := (hst (w + 1) (by simp; linarith) (by simp; linarith)).2
  have him1 : (w + 1).im = w.im := by simp
  have hre1 : (w + 1).re - 1 / 2 ≤ 3 := by simp; linarith
  have hpow_le : (1 + |w.im|) ^ ((w + 1).re - 1 / 2) ≤ (1 + |w.im|) ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg w.im]) (by norm_num; linarith)
  have hexp_split : Real.exp (-π * |w.im| / 2) = Real.exp (-c₀ * |w.im|) * Real.exp (-|w.im|) := by
    rw [← Real.exp_add]; congr 1; dsimp only [c₀]; ring
  rw [him1] at hst1
  rw [hG, norm_div]
  calc ‖Complex.Gamma (w + 1)‖ / ‖w‖
      ≤ (c₂ * (1 + |w.im|) ^ ((w + 1).re - 1 / 2) * Real.exp (-π * |w.im| / 2)) / (1 / 12) :=
        div_le_div₀ (by positivity) hst1 (by norm_num) hnorm
    _ = 12 * c₂ * ((1 + |w.im|) ^ ((w + 1).re - 1 / 2) * Real.exp (-c₀ * |w.im|)) *
          Real.exp (-|w.im|) := by rw [hexp_split]; ring
    _ ≤ 12 * c₂ * ((1 + |w.im|) ^ (3 : ℕ) * Real.exp (-c₀ * |w.im|)) * Real.exp (-|w.im|) := by
        gcongr
    _ ≤ 12 * c₂ * (8 * (6 / c₀ ^ 3 + 1)) * Real.exp (-|w.im|) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hpoly |w.im| (abs_nonneg _)) (by positivity))
          (Real.exp_pos _).le

/-- Residue of `G(w) = Y^w * Gamma w * riemannZeta (w + ρ) * M(w + ρ)` at `w = 0` is `0` when
`riemannZeta ρ = 0` and `ρ ≠ 1`, and at `w = 1 - ρ` is `Y^(1 - ρ) * Gamma (1 - ρ) * M(1)`. -/
private lemma residues_mellin_mollifier {X₀ : ℕ} {Y : ℝ} (hY : 0 < Y) {ρ : ℂ}
    (hζρ : riemannZeta ρ = 0) (hρ1 : ρ ≠ 1) (hρre : ρ.re < 1) :
    let G : ℂ → ℂ := fun w ↦
      (Y : ℂ) ^ w * Complex.Gamma w * riemannZeta (w + ρ) * mollifierDirichlet X₀ (w + ρ)
    MeromorphicAt G 0 ∧ TauCeti.Contour.residue G 0 = 0 ∧
    MeromorphicAt G (1 - ρ) ∧
      TauCeti.Contour.residue G (1 - ρ) =
        (Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ) * mollifierDirichlet X₀ 1 := by
  intro G
  have hY0 : (Y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hY.ne'
  have hpow_an : ∀ z : ℂ, AnalyticAt ℂ (fun w : ℂ ↦ (Y : ℂ) ^ w) z := fun z ↦
    (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ)) (Or.inl hY0)).analyticAt z
  have hM_an : ∀ z : ℂ, AnalyticAt ℂ (fun w : ℂ ↦ mollifierDirichlet X₀ (w + ρ)) z := by
    intro z
    refine (Differentiable.analyticAt ?_ z)
    refine Differentiable.fun_sum fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (Differentiable.const_cpow (differentiable_id.add_const ρ).neg (Or.inl hm0)).const_mul _
  have hζ_an0 : AnalyticAt ℂ (fun w : ℂ ↦ riemannZeta (w + ρ)) 0 := by
    have h : AnalyticAt ℂ riemannZeta ((0 : ℂ) + ρ) := by
      simpa only [zero_add] using analyticOn_riemannZeta ρ hρ1
    exact AnalyticAt.comp (g := riemannZeta) (f := fun w : ℂ ↦ w + ρ) h
      (analyticAt_id.add analyticAt_const)
  have hGamma_an_pos : ∀ z : ℂ, 0 < z.re → AnalyticAt ℂ Complex.Gamma z := by
    intro z hz
    refine Complex.analyticAt_iff_eventually_differentiableAt.mpr ?_
    have hopen : IsOpen {u : ℂ | (0 : ℝ) < u.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hz] with u hu
    exact Complex.differentiableAt_Gamma u fun m hm ↦ by
      have := congrArg Complex.re hm
      simp at this
      linarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
  have hG1_an0 : AnalyticAt ℂ (fun w : ℂ ↦ Complex.Gamma (w + 1)) 0 := by
    have h : AnalyticAt ℂ Complex.Gamma ((0 : ℂ) + 1) := by
      simpa only [zero_add] using hGamma_an_pos 1 (by simp)
    exact AnalyticAt.comp (g := Complex.Gamma) (f := fun w : ℂ ↦ w + 1) h
      (analyticAt_id.add analyticAt_const)
  -- Part 1: `MeromorphicAt G 0` and `residue G 0 = 0`.
  have hmero0 : MeromorphicAt G 0 := by
    have heq : G =ᶠ[𝓝[≠] 0] fun w ↦
        (w - 0)⁻¹ * ((Y : ℂ) ^ w * Complex.Gamma (w + 1) *
          riemannZeta (w + ρ) * mollifierDirichlet X₀ (w + ρ)) := by
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
      dsimp only [G]
      rw [sub_zero, Complex.Gamma_add_one w hw]
      field_simp [hw]
    have hmer_rhs : MeromorphicAt (fun w : ℂ ↦ (w - 0)⁻¹ * ((Y : ℂ) ^ w * Complex.Gamma (w + 1) *
        riemannZeta (w + ρ) * mollifierDirichlet X₀ (w + ρ))) 0 :=
      (analyticAt_id.sub analyticAt_const).meromorphicAt.inv.mul
        ((((hpow_an 0).mul hG1_an0).mul hζ_an0).mul (hM_an 0)).meromorphicAt
    exact hmer_rhs.congr heq.symm
  have hres0 : TauCeti.Contour.residue G 0 = 0 := by
    refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero0 ?_
    have hcont : ContinuousAt (fun w : ℂ ↦
        (Y : ℂ) ^ w * Complex.Gamma (w + 1) * riemannZeta (w + ρ) *
          mollifierDirichlet X₀ (w + ρ)) 0 :=
      ((((hpow_an 0).mul hG1_an0).mul hζ_an0).mul (hM_an 0)).continuousAt
    have hlim : Tendsto (fun w : ℂ ↦
        (Y : ℂ) ^ w * Complex.Gamma (w + 1) * riemannZeta (w + ρ) *
          mollifierDirichlet X₀ (w + ρ)) (𝓝[≠] 0) (𝓝 0) := by
      have h := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      simpa [hζρ] using h
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 0)
    dsimp only [G]
    rw [sub_zero, Complex.Gamma_add_one w hw]
    ring
  -- Part 2: `MeromorphicAt G (1 - ρ)` and `residue G (1 - ρ)`.
  have h1ρ_re : 0 < (1 - ρ).re := by simp [hρre]
  have hcomp_z1 : AnalyticAt ℂ (fun w : ℂ ↦ riemannZeta₁ (w + ρ)) (1 - ρ) := by
    have h : AnalyticAt ℂ riemannZeta₁ ((1 - ρ) + ρ) := by
      simpa only [sub_add_cancel] using analyticAt_riemannZeta₁ 1
    exact AnalyticAt.comp (g := riemannZeta₁) (f := fun w : ℂ ↦ w + ρ) h
      (analyticAt_id.add analyticAt_const)
  have hnum_an : AnalyticAt ℂ (fun w : ℂ ↦
      (Y : ℂ) ^ w * Complex.Gamma w * riemannZeta₁ (w + ρ) *
        mollifierDirichlet X₀ (w + ρ)) (1 - ρ) :=
    (((hpow_an (1 - ρ)).mul (hGamma_an_pos (1 - ρ) h1ρ_re)).mul hcomp_z1).mul (hM_an (1 - ρ))
  have hmero1 : MeromorphicAt G (1 - ρ) := by
    have heq : G =ᶠ[𝓝[≠] (1 - ρ)] fun w ↦
        (w - (1 - ρ))⁻¹ * ((Y : ℂ) ^ w * Complex.Gamma w * riemannZeta₁ (w + ρ) *
          mollifierDirichlet X₀ (w + ρ)) := by
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 1 - ρ)
      have hne1 : w + ρ ≠ 1 := fun h ↦ hw (by linear_combination h)
      have hsub : w + ρ - 1 = w - (1 - ρ) := by ring
      dsimp only [G]
      rw [riemannZeta_eq_inv_sub_mul hne1, hsub]
      ring
    exact (((analyticAt_id.sub analyticAt_const).meromorphicAt.inv).mul
      hnum_an.meromorphicAt).congr heq.symm
  have hres1 : TauCeti.Contour.residue G (1 - ρ) =
      (Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ) * mollifierDirichlet X₀ 1 := by
    refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul hmero1 ?_
    have hlim : Tendsto (fun w : ℂ ↦
        (Y : ℂ) ^ w * Complex.Gamma w * riemannZeta₁ (w + ρ) *
          mollifierDirichlet X₀ (w + ρ)) (𝓝[≠] (1 - ρ))
        (𝓝 ((Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ) * mollifierDirichlet X₀ 1)) := by
      have h := hnum_an.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {1 - ρ}ᶜ))
      simpa [sub_add_cancel, riemannZeta₁_one] using h
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ 1 - ρ)
    have hne1 : w + ρ ≠ 1 := fun h ↦ hw (by linear_combination h)
    have hsub : w + ρ - 1 = w - (1 - ρ) := by ring
    have hsub0 : w - (1 - ρ) ≠ 0 := sub_ne_zero.mpr hw
    dsimp only [G]
    rw [riemannZeta_eq_inv_sub_mul hne1, hsub]
    field_simp [hsub0]
  exact ⟨hmero0, hres0, hmero1, hres1⟩

/-! ### Vertical Integrability and Contour Shift -/

private lemma ofReal_inv_cpow_neg {Y : ℝ} (hY : 0 < Y) (w : ℂ) :
    ((Y⁻¹ : ℝ) : ℂ) ^ (-w) = (Y : ℂ) ^ w := by
  have hY0 : (Y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hY.ne'
  have hYi0 : ((Y⁻¹ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (inv_pos.mpr hY).ne'
  rw [Complex.cpow_def_of_ne_zero hYi0, Complex.cpow_def_of_ne_zero hY0,
    ← Complex.ofReal_log (inv_pos.mpr hY).le, ← Complex.ofReal_log hY.le, Real.log_inv]
  push_cast
  ring_nf

private lemma rpow_mul_exp_neg_le (A : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 ≤ y → (1 + y) ^ A * Real.exp (-y) ≤ C * Real.exp (-y / 2) := by
  set k : ℕ := Nat.ceil A
  refine ⟨(4 : ℝ) ^ k * (1 + (k.factorial : ℝ)), by positivity, fun y hy ↦ ?_⟩
  set u : ℝ := y / 2
  have hu : 0 ≤ u := by positivity
  have h1 : (1 + y) ^ A ≤ (1 + y) ^ k := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil A)
  have h2 : (1 + y) ^ k ≤ 2 ^ k * (1 + u) ^ k := by
    have : 1 + y ≤ 2 * (1 + u) := by dsimp only [u]; linarith
    calc (1 + y) ^ k ≤ (2 * (1 + u)) ^ k := pow_le_pow_left₀ (by linarith) this k
      _ = 2 ^ k * (1 + u) ^ k := mul_pow _ _ _
  have h3 : (1 + u) ^ k ≤ 2 ^ k * (1 + u ^ k) := by
    rcases le_or_gt u 1 with hu1 | hu1
    · calc (1 + u) ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
        _ ≤ 2 ^ k * (1 + u ^ k) := by
          nlinarith [pow_nonneg hu k, pow_pos (by norm_num : (0 : ℝ) < 2) k]
    · calc (1 + u) ^ k ≤ (2 * u) ^ k := pow_le_pow_left₀ (by linarith) (by linarith) k
        _ = 2 ^ k * u ^ k := mul_pow _ _ _
        _ ≤ 2 ^ k * (1 + u ^ k) := by nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) k]
  have h4 : u ^ k ≤ (k.factorial : ℝ) * Real.exp u := by
    have hsum := Real.sum_le_exp_of_nonneg hu (k + 1)
    have hterm : u ^ k / (k.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (k + 1), u ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ ↦ u ^ i / (i.factorial : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    exact (div_le_iff₀ hfac).mp (hterm.trans hsum) |>.trans_eq (mul_comm _ _)
  have h5 : 1 + u ^ k ≤ (1 + (k.factorial : ℝ)) * Real.exp u := by
    have h1e : (1 : ℝ) ≤ Real.exp u := Real.one_le_exp hu
    nlinarith
  have hexp_split : Real.exp (-y) = Real.exp (-u) * Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; dsimp only [u]; ring
  have hcancel : Real.exp u * Real.exp (-u) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4pow : (2 : ℝ) ^ k * (2 : ℝ) ^ k = (4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  calc (1 + y) ^ A * Real.exp (-y)
      ≤ (1 + y) ^ k * Real.exp (-y) := by gcongr
    _ ≤ (2 ^ k * (2 ^ k * ((1 + (k.factorial : ℝ)) * Real.exp u))) * Real.exp (-y) := by
        gcongr; exact h2.trans (by gcongr; exact h3.trans (by gcongr))
    _ = (4 : ℝ) ^ k * (1 + (k.factorial : ℝ)) * (Real.exp u * Real.exp (-u)) * Real.exp (-u) := by
        rw [hexp_split, ← h4pow]; ring
    _ = (4 : ℝ) ^ k * (1 + (k.factorial : ℝ)) * Real.exp (-y / 2) := by
        rw [hcancel, mul_one]; congr 2; dsimp only [u]; ring

/-- For every `c > 0`, the two-sided exponential `v ↦ exp (-c * |v|)` is integrable on `ℝ`. -/
theorem integrable_exp_neg_abs_mul {c : ℝ} (hc : 0 < c) :
    Integrable (fun v : ℝ ↦ Real.exp (-c * |v|)) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic hc 0).congr_fun (fun v hv ↦ ?_) measurableSet_Iic
    rw [Set.mem_Iic] at hv; rw [abs_of_nonpos hv]; ring_nf
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun
      (fun v hv ↦ ?_) measurableSet_Ioi
    rw [Set.mem_Ioi] at hv; rw [abs_of_pos hv]

private lemma exists_norm_riemannZeta_half_le :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ t : ℝ,
      ‖riemannZeta ((1 / 2 : ℝ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) ^ A := by
  obtain ⟨C₁, A, hC₁, hA, hstrip⟩ := exists_norm_riemannZeta_le_on_strip (1 / 2) (1 / 2)
  have hcont : Continuous fun t : ℝ ↦ riemannZeta ((1 / 2 : ℝ) + (t : ℂ) * I) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have hne : ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    exact (differentiableAt_riemannZeta hne).continuousAt.comp
      (f := fun t : ℝ ↦ ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)
      (by fun_prop : Continuous fun t : ℝ ↦ ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I).continuousAt
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1) hcont.continuousOn
  refine ⟨max C₁ (max C₂ 1), A, lt_of_lt_of_le hC₁ (le_max_left _ _), hA, fun t ↦ ?_⟩
  rcases le_or_gt 1 |t| with ht | ht
  · have h1 := hstrip (((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) (by simp) (by simp) (by simpa using ht)
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero, add_zero,
      zero_add] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hmem : t ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp ht.le
    have h1 : ‖riemannZeta ((1 / 2 : ℝ) + (t : ℂ) * I)‖ ≤ max C₁ (max C₂ 1) :=
      (hC₂ t hmem).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hpow : (1 : ℝ) ≤ (1 + |t|) ^ A := Real.one_le_rpow (by linarith [abs_nonneg t]) hA
    calc ‖riemannZeta ((1 / 2 : ℝ) + (t : ℂ) * I)‖
        ≤ max C₁ (max C₂ 1) * 1 := by linarith
      _ ≤ max C₁ (max C₂ 1) * (1 + |t|) ^ A :=
          mul_le_mul_of_nonneg_left hpow (le_trans (by positivity) (le_max_left _ _))

/-- For every `t₀ : ℝ`, `v ↦ ‖ζ(1/2 + i(t₀ + v))‖ * exp (-|v|)` is integrable on `ℝ`. -/
theorem integrable_norm_riemannZeta_half_mul_exp (t₀ : ℝ) :
    Integrable (fun v : ℝ ↦
      ‖riemannZeta ((1 / 2 : ℝ) + ((t₀ + v : ℝ) : ℂ) * I)‖ * Real.exp (-|v|)) := by
  obtain ⟨Cζ, A, hCζ, hA, hζ⟩ := exists_norm_riemannZeta_half_le
  obtain ⟨Ce, hCe, he⟩ := rpow_mul_exp_neg_le A
  have hcont : Continuous fun v : ℝ ↦
      ‖riemannZeta ((1 / 2 : ℝ) + ((t₀ + v : ℝ) : ℂ) * I)‖ * Real.exp (-|v|) := by
    refine Continuous.mul ?_ (by fun_prop)
    refine Continuous.norm (continuous_iff_continuousAt.mpr fun v ↦ ?_)
    have hne : ((1 / 2 : ℝ) : ℂ) + ((t₀ + v : ℝ) : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    exact (differentiableAt_riemannZeta hne).continuousAt.comp
      (f := fun v : ℝ ↦ ((1 / 2 : ℝ) : ℂ) + ((t₀ + v : ℝ) : ℂ) * I)
      (by fun_prop : Continuous fun v : ℝ ↦
        ((1 / 2 : ℝ) : ℂ) + ((t₀ + v : ℝ) : ℂ) * I).continuousAt
  refine ((integrable_exp_neg_abs_mul (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    (Cζ * (1 + |t₀|) ^ A * Ce)).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have htri : 1 + |t₀ + v| ≤ (1 + |t₀|) * (1 + |v|) := by
    have := abs_add_le t₀ v; nlinarith [abs_nonneg t₀, abs_nonneg v]
  have hrpow : (1 + |t₀ + v|) ^ A ≤ (1 + |t₀|) ^ A * (1 + |v|) ^ A := by
    rw [← Real.mul_rpow (by linarith [abs_nonneg t₀]) (by linarith [abs_nonneg v])]
    exact Real.rpow_le_rpow (by linarith [abs_nonneg (t₀ + v)]) htri hA
  calc ‖riemannZeta ((1 / 2 : ℝ) + ((t₀ + v : ℝ) : ℂ) * I)‖ * Real.exp (-|v|)
      ≤ (Cζ * (1 + |t₀ + v|) ^ A) * Real.exp (-|v|) := by gcongr; exact hζ (t₀ + v)
    _ ≤ (Cζ * ((1 + |t₀|) ^ A * (1 + |v|) ^ A)) * Real.exp (-|v|) := by gcongr
    _ = Cζ * (1 + |t₀|) ^ A * ((1 + |v|) ^ A * Real.exp (-|v|)) := by ring
    _ ≤ Cζ * (1 + |t₀|) ^ A * (Ce * Real.exp (-|v| / 2)) :=
        mul_le_mul_of_nonneg_left (he |v| (abs_nonneg v)) (by positivity)
    _ = Cζ * (1 + |t₀|) ^ A * Ce * Real.exp (-(1 / 2 : ℝ) * |v|) := by ring_nf

private lemma mellin_mollifier_contour_shift {X₀ : ℕ} {Y : ℝ} (hY : 0 < Y) {ρ : ℂ}
    (hζρ : riemannZeta ρ = 0) (hρ_lo : (7 / 12 : ℝ) < ρ.re) :
    let G : ℂ → ℂ := fun w ↦
      (Y : ℂ) ^ w * Complex.Gamma w * riemannZeta (w + ρ) * mollifierDirichlet X₀ (w + ρ)
    HasSum (fun n : ℕ ↦ mollifierConv X₀ n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ))
      ((Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ) * mollifierDirichlet X₀ 1 +
        ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, G (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * I)) := by
  intro G
  have hρ_lt1 : ρ.re < 1 := by
    by_contra h; push Not at h; exact riemannZeta_ne_zero_of_one_le_re h hζρ
  have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at hρ_lt1; linarith
  set u₀ : ℝ := 1 / 2 - ρ.re
  have hu₀_lo : (-1 / 2 : ℝ) < u₀ := by dsimp only [u₀]; linarith
  have hu₀_hi : u₀ < -1 / 12 := by dsimp only [u₀]; linarith
  -- Step 1: Apply `TauCeti.LSeries.hasSum_mellinInv_Gamma_mul_LSeries` on `Re w = 2`.
  set f : ℕ → ℂ := fun n ↦ mollifierConv X₀ n * (n : ℂ) ^ (-ρ)
  have hterm_eq : ∀ (w : ℂ) (n : ℕ),
      LSeries.term f w n = LSeries.term (mollifierConv X₀) (w + ρ) n := by
    intro w n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      simp only [LSeries.term, hn, ↓reduceIte, f, Complex.cpow_add _ _ hn0, Complex.cpow_neg]
      field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hn0)]
  have hL_sum : LSeriesSummable f (2 : ℂ) := by
    have h := (LSeries_mollifierConv_eq (X₀ := X₀) (s := (2 : ℂ) + ρ) (by simp; linarith)).1
    exact h.congr (fun n ↦ (hterm_eq 2 n).symm)
  have hhasSum := TauCeti.LSeries.hasSum_mellinInv_Gamma_mul_LSeries (f := f)
    (by simp [f]) (by norm_num : (0 : ℝ) < 2) hL_sum (inv_pos.mpr hY)
  have hmel_eq : mellinInv 2 (fun w ↦ Complex.Gamma w * LSeries f w) Y⁻¹ =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, G ((2 : ℂ) + (v : ℂ) * I) := by
    rw [mellinInv, Complex.real_smul, one_div, ofReal_inv]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    have hw_re : (1 : ℝ) < ((2 : ℂ) + (v : ℂ) * I + ρ).re := by simp; linarith
    have hLw : LSeries f ((2 : ℂ) + (v : ℂ) * I) =
        riemannZeta ((2 : ℂ) + (v : ℂ) * I + ρ) *
          mollifierDirichlet X₀ ((2 : ℂ) + (v : ℂ) * I + ρ) := by
      have heq : LSeries f ((2 : ℂ) + (v : ℂ) * I) =
          LSeries (mollifierConv X₀) ((2 : ℂ) + (v : ℂ) * I + ρ) :=
        tsum_congr (hterm_eq ((2 : ℂ) + (v : ℂ) * I))
      rw [heq, (LSeries_mollifierConv_eq X₀ hw_re).2]
    have hpow := ofReal_inv_cpow_neg hY ((2 : ℂ) + (v : ℂ) * I)
    simp only [smul_eq_mul, G]
    rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, hpow, hLw]
    ring
  -- Step 2: Integrability of `G` on `Re w = 2` and `Re w = u₀`.
  obtain ⟨CΓ, hCΓ, hΓ⟩ := exists_norm_Gamma_strip_exp_le
  have hG_cont_line : ∀ u : ℝ, (-1 / 2 : ℝ) < u → u ≠ 0 → u ≠ 1 - ρ.re →
      Continuous fun v : ℝ ↦ G ((u : ℂ) + (v : ℂ) * I) := by
    intro u hu0 hu_nz hu1
    refine continuous_iff_continuousAt.mpr fun v ↦ ?_
    set w : ℂ := (u : ℂ) + (v : ℂ) * I
    have hw_ne0 : w ≠ 0 := fun h ↦ hu_nz (by simpa [w] using congrArg Complex.re h)
    have hGm : ∀ m : ℕ, w ≠ -(m : ℂ) := fun m h ↦ by
      have hre : u = -(m : ℝ) := by
        simpa only [w, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, neg_re, natCast_re] using congrArg Complex.re h
      rcases m with _ | m
      · rw [Nat.cast_zero, neg_zero] at hre; exact hu_nz hre
      · have hpos : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        linarith
    have hw_ne1 : w + ρ ≠ 1 := fun h ↦ hu1 (by
      have := congrArg Complex.re h; simp [w] at this; linarith)
    have hpow_d : DifferentiableAt ℂ (fun z : ℂ ↦ (Y : ℂ) ^ z) w :=
      (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
        (Or.inl (ofReal_ne_zero.mpr hY.ne'))) w
    have hM_d : DifferentiableAt ℂ (fun z : ℂ ↦ mollifierDirichlet X₀ (z + ρ)) w := by
      refine (Differentiable.fun_sum fun m hm ↦ ?_) w
      rw [Finset.mem_Icc] at hm
      exact (Differentiable.const_cpow (differentiable_id.add_const ρ).neg
        (Or.inl (Nat.cast_ne_zero.mpr (by omega)))).const_mul _
    have hG_d : DifferentiableAt ℂ G w :=
      ((hpow_d.mul (Complex.differentiableAt_Gamma w hGm)).mul
        ((differentiableAt_riemannZeta hw_ne1).comp w (differentiableAt_id.add_const ρ))).mul hM_d
    exact hG_d.continuousAt.comp (f := fun v : ℝ ↦ (u : ℂ) + (v : ℂ) * I)
      (by fun_prop : Continuous fun v : ℝ ↦ (u : ℂ) + (v : ℂ) * I).continuousAt
  have hInt_right : Integrable fun v : ℝ ↦ G ((2 : ℂ) + (v : ℂ) * I) := by
    have hcont : Continuous fun v : ℝ ↦ G ((2 : ℂ) + (v : ℂ) * I) := by
      simpa using hG_cont_line 2 (by norm_num) (by norm_num) (by linarith)
    refine ((integrable_exp_neg_abs_mul zero_lt_one).const_mul
      (Y ^ (2 : ℝ) * CΓ * 2 * (2 * Real.sqrt (X₀ : ℝ)))).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
    set w : ℂ := (2 : ℂ) + (v : ℂ) * I
    have hnorm_w : (1 / 12 : ℝ) ≤ ‖w‖ := by
      have := Complex.abs_re_le_norm w; simp [w] at this; linarith
    have hG_bd : ‖Complex.Gamma w‖ ≤ CΓ * Real.exp (-|v|) := by
      simpa [w] using hΓ w (by simp [w]; norm_num) (by simp [w]) hnorm_w
    have hζ_bd : ‖riemannZeta (w + ρ)‖ ≤ 2 := by
      have hre : (1 : ℝ) < (w + ρ).re := by simp [w]; linarith
      have h1 := norm_riemannZeta_le_one_add_inv hre
      have h2 : 1 / ((w + ρ).re - 1) ≤ 1 := by
        rw [div_le_one (by linarith)]; simp [w]; linarith
      linarith
    have hM_bd : ‖mollifierDirichlet X₀ (w + ρ)‖ ≤ 2 * Real.sqrt (X₀ : ℝ) :=
      norm_mollifierDirichlet_le_two_sqrt (by simp [w]; linarith)
    have hpow_bd : ‖(Y : ℂ) ^ w‖ = Y ^ (2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]; simp [w]
    dsimp only [G]
    rw [norm_mul, norm_mul, norm_mul, hpow_bd]
    have hexp_eq : Real.exp (-(1 : ℝ) * |v|) = Real.exp (-|v|) := by ring_nf
    rw [hexp_eq]
    calc Y ^ (2 : ℝ) * ‖Complex.Gamma w‖ * ‖riemannZeta (w + ρ)‖ * ‖mollifierDirichlet X₀ (w + ρ)‖
        ≤ Y ^ (2 : ℝ) * (CΓ * Real.exp (-|v|)) * 2 * (2 * Real.sqrt (X₀ : ℝ)) := by gcongr
      _ = Y ^ (2 : ℝ) * CΓ * 2 * (2 * Real.sqrt (X₀ : ℝ)) * Real.exp (-|v|) := by ring
  have hInt_left : Integrable fun v : ℝ ↦ G ((u₀ : ℂ) + (v : ℂ) * I) := by
    have hcont := hG_cont_line u₀ hu₀_lo (by linarith) (by dsimp only [u₀]; linarith)
    refine ((integrable_norm_riemannZeta_half_mul_exp ρ.im).const_mul
      (Y ^ u₀ * CΓ * (2 * Real.sqrt (X₀ : ℝ)))).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
    set w : ℂ := (u₀ : ℂ) + (v : ℂ) * I
    have hnorm_w : (1 / 12 : ℝ) ≤ ‖w‖ := by
      have := Complex.abs_re_le_norm w
      have hre : w.re = u₀ := by simp [w]
      rw [hre, abs_of_neg (by linarith)] at this; linarith
    have hG_bd : ‖Complex.Gamma w‖ ≤ CΓ * Real.exp (-|v|) := by
      simpa [w] using hΓ w (by simp [w]; linarith) (by simp [w]; linarith) hnorm_w
    have hwρ_eq : w + ρ = ((1 / 2 : ℝ) : ℂ) + ((ρ.im + v : ℝ) : ℂ) * I := by
      apply Complex.ext
      · simp [w, u₀]
      · simp [w]; ring
    have hM_bd : ‖mollifierDirichlet X₀ (w + ρ)‖ ≤ 2 * Real.sqrt (X₀ : ℝ) :=
      norm_mollifierDirichlet_le_two_sqrt (by rw [hwρ_eq]; simp)
    rw [hwρ_eq] at hM_bd
    have hpow_bd : ‖(Y : ℂ) ^ w‖ = Y ^ u₀ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]; simp [w]
    dsimp only [G]
    rw [norm_mul, norm_mul, norm_mul, hpow_bd, hwρ_eq]
    calc Y ^ u₀ * ‖Complex.Gamma w‖ * ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ *
          ‖mollifierDirichlet X₀ (((1 / 2 : ℝ) : ℂ) + ((ρ.im + v : ℝ) : ℂ) * I)‖
        ≤ Y ^ u₀ * (CΓ * Real.exp (-|v|)) *
          ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ * (2 * Real.sqrt (X₀ : ℝ)) := by
            gcongr
      _ = Y ^ u₀ * CΓ * (2 * Real.sqrt (X₀ : ℝ)) *
          (‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ * Real.exp (-|v|)) := by ring
  -- Step 3: Rectangle residue theorem on `[u₀, 2] × [-R, R]` for large `R`, then `R → ∞`.
  set res : ℂ := (Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ) * mollifierDirichlet X₀ 1
  obtain ⟨_, hres0, _, hres1⟩ := residues_mellin_mollifier (X₀ := X₀) hY hζρ hρ1 hρ_lt1
  have hrect_eq : ∀ R : ℝ, |ρ.im| + 2 ≤ R →
      ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v in (-R)..R, G ((2 : ℂ) + (v : ℂ) * I)) -
      ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v in (-R)..R, G ((u₀ : ℂ) + (v : ℂ) * I)) -
      (2 * (π : ℂ) * I)⁻¹ *
        ((∫ u in u₀..2, G ((u : ℂ) + (R : ℂ) * I)) -
          (∫ u in u₀..2, G ((u : ℂ) + ((-R : ℝ) : ℂ) * I))) = res := by
    intro R hR
    set z_bl : ℂ := (u₀ : ℂ) + ((-R : ℝ) : ℂ) * I
    set w_tr : ℂ := (2 : ℂ) + (R : ℂ) * I
    have hz_re : z_bl.re = u₀ := by simp [z_bl]
    have hw_re : w_tr.re = 2 := by simp [w_tr]
    have hz_im : z_bl.im = -R := by simp [z_bl]
    have hw_im : w_tr.im = R := by simp [w_tr]
    set U : Set ℂ := {w : ℂ | (-3 / 4 : ℝ) < w.re ∧ w.re < 3}
    set S_sing : Finset ℂ := {0, 1 - ρ}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := by
      intro w hw
      rw [Complex.Rectangle, Complex.mem_reProdIm, hz_re, hw_re, Set.uIcc_of_le (by linarith)] at hw
      exact ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩
    have hG_diff : DifferentiableOn ℂ G (U \ (S_sing : Set ℂ)) := by
      intro w ⟨hwU, hwS⟩
      have hw0 : w ≠ 0 := fun h ↦ hwS (Finset.mem_coe.mpr (by rw [h]; simp [S_sing]))
      have hw1ρ : w ≠ 1 - ρ := fun h ↦ hwS (Finset.mem_coe.mpr (by rw [h]; simp [S_sing]))
      have hw_ne1 : w + ρ ≠ 1 := fun h ↦ hw1ρ (by linear_combination h)
      have hGm : ∀ m : ℕ, w ≠ -(m : ℂ) := fun m h ↦ by
        have hre : w.re = -(m : ℝ) := by
          simpa only [neg_re, natCast_re] using congrArg Complex.re h
        rcases m with _ | m
        · exact hw0 (by simpa only [Nat.cast_zero, neg_zero] using h)
        · have hpos : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
          linarith [hwU.1]
      have hpow_d : DifferentiableAt ℂ (fun z : ℂ ↦ (Y : ℂ) ^ z) w :=
        (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ))
          (Or.inl (ofReal_ne_zero.mpr hY.ne'))) w
      have hM_d : DifferentiableAt ℂ (fun z : ℂ ↦ mollifierDirichlet X₀ (z + ρ)) w := by
        refine (Differentiable.fun_sum fun m hm ↦ ?_) w
        rw [Finset.mem_Icc] at hm
        exact (Differentiable.const_cpow (differentiable_id.add_const ρ).neg
          (Or.inl (Nat.cast_ne_zero.mpr (by omega)))).const_mul _
      exact (((hpow_d.mul (Complex.differentiableAt_Gamma w hGm)).mul
        ((differentiableAt_riemannZeta hw_ne1).comp w (differentiableAt_id.add_const ρ))).mul
        hM_d).differentiableWithinAt
    have hfront_off : ∀ s ∈ frontier (Complex.Rectangle z_bl w_tr), s ∉ (S_sing : Set ℂ) := by
      intro s hs hmem
      have hfr := Complex.frontier_rectangle z_bl w_tr
      rw [hfr, hz_re, hw_re, hz_im, hw_im, Set.uIcc_of_le (by linarith),
        Set.uIcc_of_le (by linarith [abs_nonneg ρ.im])] at hs
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_Icc, zero_re, zero_im] at hs
        rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith [abs_nonneg ρ.im]
      · simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_Icc, sub_re, one_re, sub_im, one_im, zero_sub] at hs
        have hρim := abs_lt.mp (by linarith : |ρ.im| < R)
        rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
    have hres_thm := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hG_diff
      (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr).absolutelyContinuousOnInterval
      (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t))
      (by simp)
      (fun t _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier t))
      (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
    have h0_ne : (0 : ℂ) ≠ 1 - ρ := fun h ↦ hρ1 (by linear_combination h)
    have hρim_lt : -R < -ρ.im ∧ -ρ.im < R := by
      have := abs_lt.mp (by linarith : |ρ.im| < R); exact ⟨by linarith, by linarith⟩
    have hw0 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 0 = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
        simp only [zero_re, zero_im]
        exact ⟨⟨by linarith, by norm_num⟩,
          ⟨by linarith [abs_nonneg ρ.im], by linarith [abs_nonneg ρ.im]⟩⟩)
    have hw1 : TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 (1 - ρ) = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
        rw [Complex.mem_reProdIm, hz_re, hw_re, hz_im, hw_im]
        exact ⟨⟨by simp; linarith, by simp; linarith⟩, by simpa using hρim_lt⟩)
    have hsum_res : ∑ s ∈ S_sing,
        TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl w_tr) 0 4 s *
          TauCeti.Contour.residue G s = res := by
      simp only [S_sing, Finset.sum_pair h0_ne, hw0, hw1, one_mul]
      dsimp only [G, res]
      rw [hres0, hres1, zero_add]
    have hG_cont_fr : ContinuousOn G (frontier (Complex.Rectangle z_bl w_tr)) :=
      hG_diff.continuousOn.mono fun s hs ↦
        ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hs), hfront_off s hs⟩
    have hrect_int := Complex.integral_rectBoundary hG_cont_fr
    rw [hz_re, hw_re, hz_im, hw_im] at hrect_int
    have hI_right : (∫ y in (-R)..R, G (((2 : ℝ) : ℂ) + (y : ℂ) * I)) =
        ∫ v in (-R)..R, G ((2 : ℂ) + (v : ℂ) * I) := by simp only [ofReal_ofNat]
    rw [hI_right] at hrect_int
    rw [hrect_int] at hres_thm
    simp only [smul_eq_mul] at hres_thm
    rw [hsum_res] at hres_thm
    set I_r : ℂ := ∫ v in (-R)..R, G ((2 : ℂ) + (v : ℂ) * I)
    set I_l : ℂ := ∫ v in (-R)..R, G ((u₀ : ℂ) + (v : ℂ) * I)
    set I_t : ℂ := ∫ u in u₀..2, G ((u : ℂ) + (R : ℂ) * I)
    set I_b : ℂ := ∫ u in u₀..2, G ((u : ℂ) + ((-R : ℝ) : ℂ) * I)
    have h2piI_ne : (2 * (π : ℂ) * I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hmul := congrArg (fun u ↦ (2 * (π : ℂ) * I)⁻¹ * u) hres_thm
    rw [← mul_assoc, inv_mul_cancel₀ h2piI_ne, one_mul] at hmul
    rw [← hmul]
    simp only [ofReal_mul, ofReal_ofNat]
    have hpiC : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpiC, Complex.I_ne_zero]
    ring
  -- Step 4: Pass to the limit `R → ∞`.
  obtain ⟨Cζ, A, hCζ, hA, hζ_st⟩ := exists_norm_riemannZeta_le_on_strip (1 / 2) 3
  obtain ⟨Ce, hCe, he_rpow⟩ := rpow_mul_exp_neg_le A
  have hhor_zero : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ ↦ ∫ u in u₀..2, G ((u : ℂ) + ((sgn * R : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    intro sgn hsgn
    set C_hor : ℝ := (2 - u₀) * max (Y ^ u₀) (Y ^ (2 : ℝ)) * CΓ * Cζ * (2 * Real.sqrt (X₀ : ℝ)) *
      (2 : ℝ) ^ A * Ce
    have hbd : ∀ᶠ R : ℝ in atTop,
        ‖∫ u in u₀..2, G ((u : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ ≤ C_hor * Real.exp (-R / 2) := by
      filter_upwards [Filter.eventually_ge_atTop (2 * |ρ.im| + 4)] with R hR
      have hR_pos : 0 < R := by linarith [abs_nonneg ρ.im]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
        max (Y ^ u₀) (Y ^ (2 : ℝ)) * CΓ * Cζ * (2 * Real.sqrt (X₀ : ℝ)) * (2 : ℝ) ^ A * Ce *
          Real.exp (-R / 2)) (fun u hu ↦ ?_)).trans ?_
      · rw [Set.uIoc_of_le (by linarith)] at hu
        set w : ℂ := (u : ℂ) + ((sgn * R : ℝ) : ℂ) * I
        have hw_im : |w.im| = R := by simp [w, abs_mul, hsgn, abs_of_pos hR_pos]
        have hnorm_w : (1 / 12 : ℝ) ≤ ‖w‖ := by
          have := Complex.abs_im_le_norm w; rw [hw_im] at this; linarith [abs_nonneg ρ.im]
        have hw_re : w.re = u := by simp [w]
        have hG_bd : ‖Complex.Gamma w‖ ≤ CΓ * Real.exp (-R) := by
          simpa [hw_im] using hΓ w (by rw [hw_re]; linarith [hu.1]) (by rw [hw_re]; exact hu.2)
            hnorm_w
        have hwρ_im_ge : 1 ≤ |(w + ρ).im| := by
          have h1 : |(w + ρ).im| = |sgn * R + ρ.im| := by simp [w]
          rw [h1]
          have h2 := abs_sub_abs_le_abs_sub (sgn * R) (-ρ.im)
          rw [sub_neg_eq_add, abs_neg, abs_mul, hsgn, one_mul, abs_of_pos hR_pos] at h2
          linarith
        have hwρ_im_le : 1 + |(w + ρ).im| ≤ 2 * (1 + R) := by
          have h1 : |(w + ρ).im| = |sgn * R + ρ.im| := by simp [w]
          rw [h1]
          have h2 : |sgn * R + ρ.im| ≤ R + |ρ.im| := by
            calc |sgn * R + ρ.im| ≤ |sgn * R| + |ρ.im| := abs_add_le _ _
              _ = R + |ρ.im| := by rw [abs_mul, hsgn, one_mul, abs_of_pos hR_pos]
          linarith [abs_nonneg ρ.im]
        have hwρ_re_ge : (1 / 2 : ℝ) ≤ (w + ρ).re := by
          have hre : (w + ρ).re = u + ρ.re := by simp [w]
          have hu_lo : u₀ < u := hu.1
          dsimp only [u₀] at hu_lo
          linarith
        have hζ_bd : ‖riemannZeta (w + ρ)‖ ≤ Cζ * ((2 : ℝ) ^ A * (1 + R) ^ A) := by
          have h1 := hζ_st (w + ρ) hwρ_re_ge (by simp [w]; linarith [hu.2]) hwρ_im_ge
          have h2 : (1 + |(w + ρ).im|) ^ A ≤ (2 * (1 + R)) ^ A :=
            Real.rpow_le_rpow (by positivity) hwρ_im_le hA
          rw [Real.mul_rpow (by norm_num) (by linarith)] at h2
          exact h1.trans (mul_le_mul_of_nonneg_left h2 hCζ.le)
        have hM_bd : ‖mollifierDirichlet X₀ (w + ρ)‖ ≤ 2 * Real.sqrt (X₀ : ℝ) :=
          norm_mollifierDirichlet_le_two_sqrt hwρ_re_ge
        have hpow_bd : ‖(Y : ℂ) ^ w‖ ≤ max (Y ^ u₀) (Y ^ (2 : ℝ)) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]; simp only [w, add_re, ofReal_re, mul_re,
            I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
          rcases le_or_gt 1 Y with hY1 | hY1
          · exact (Real.rpow_le_rpow_of_exponent_le hY1 hu.2).trans (le_max_right _ _)
          · exact (Real.rpow_le_rpow_of_exponent_ge hY hY1.le hu.1.le).trans (le_max_left _ _)
        dsimp only [G]
        rw [norm_mul, norm_mul, norm_mul]
        calc ‖(Y : ℂ) ^ w‖ * ‖Complex.Gamma w‖ * ‖riemannZeta (w + ρ)‖ *
              ‖mollifierDirichlet X₀ (w + ρ)‖
            ≤ max (Y ^ u₀) (Y ^ (2 : ℝ)) * (CΓ * Real.exp (-R)) *
              (Cζ * ((2 : ℝ) ^ A * (1 + R) ^ A)) * (2 * Real.sqrt (X₀ : ℝ)) := by gcongr
          _ = max (Y ^ u₀) (Y ^ (2 : ℝ)) * CΓ * Cζ * (2 * Real.sqrt (X₀ : ℝ)) * (2 : ℝ) ^ A *
              ((1 + R) ^ A * Real.exp (-R)) := by ring
          _ ≤ max (Y ^ u₀) (Y ^ (2 : ℝ)) * CΓ * Cζ * (2 * Real.sqrt (X₀ : ℝ)) * (2 : ℝ) ^ A *
              (Ce * Real.exp (-R / 2)) :=
              mul_le_mul_of_nonneg_left (he_rpow R hR_pos.le) (by positivity)
          _ = max (Y ^ u₀) (Y ^ (2 : ℝ)) * CΓ * Cζ * (2 * Real.sqrt (X₀ : ℝ)) * (2 : ℝ) ^ A *
              Ce * Real.exp (-R / 2) := by ring
      · rw [abs_of_nonneg (by linarith)]; dsimp only [C_hor]; ring_nf; exact le_rfl
    have hlim_exp : Tendsto (fun R : ℝ ↦ C_hor * Real.exp (-R / 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ ↦ -R / 2) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp tendsto_id).atBot_div_const (by norm_num)
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C_hor
    exact squeeze_zero_norm' hbd hlim_exp
  have hlim_top : Tendsto (fun R : ℝ ↦ ∫ u in u₀..2, G ((u : ℂ) + (R : ℂ) * I)) atTop (𝓝 0) := by
    simpa using hhor_zero 1 (by norm_num)
  have hlim_bot :
      Tendsto (fun R : ℝ ↦ ∫ u in u₀..2, G ((u : ℂ) + ((-R : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    simpa using hhor_zero (-1) (by norm_num)
  have hlim_right : Tendsto (fun R : ℝ ↦ ∫ v in (-R)..R, G ((2 : ℂ) + (v : ℂ) * I)) atTop
      (𝓝 (∫ v : ℝ, G ((2 : ℂ) + (v : ℂ) * I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hInt_right tendsto_neg_atTop_atBot tendsto_id
  have hlim_left : Tendsto (fun R : ℝ ↦ ∫ v in (-R)..R, G ((u₀ : ℂ) + (v : ℂ) * I)) atTop
      (𝓝 (∫ v : ℝ, G ((u₀ : ℂ) + (v : ℂ) * I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hInt_left tendsto_neg_atTop_atBot tendsto_id
  have hlim_lhs : Tendsto (fun R : ℝ ↦
      ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v in (-R)..R, G ((2 : ℂ) + (v : ℂ) * I)) -
      ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v in (-R)..R, G ((u₀ : ℂ) + (v : ℂ) * I)) -
      (2 * (π : ℂ) * I)⁻¹ *
        ((∫ u in u₀..2, G ((u : ℂ) + (R : ℂ) * I)) -
          (∫ u in u₀..2, G ((u : ℂ) + ((-R : ℝ) : ℂ) * I)))) atTop
      (𝓝 (((2 * π : ℝ) : ℂ)⁻¹ * (∫ v : ℝ, G ((2 : ℂ) + (v : ℂ) * I)) -
        ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v : ℝ, G ((u₀ : ℂ) + (v : ℂ) * I)) -
        (2 * (π : ℂ) * I)⁻¹ * ((0 : ℂ) - 0))) :=
    ((hlim_right.const_mul _).sub (hlim_left.const_mul _)).sub
      ((hlim_top.sub hlim_bot).const_mul _)
  have hlim_const : Tendsto (fun R : ℝ ↦
      ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v in (-R)..R, G ((2 : ℂ) + (v : ℂ) * I)) -
      ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v in (-R)..R, G ((u₀ : ℂ) + (v : ℂ) * I)) -
      (2 * (π : ℂ) * I)⁻¹ *
        ((∫ u in u₀..2, G ((u : ℂ) + (R : ℂ) * I)) -
          (∫ u in u₀..2, G ((u : ℂ) + ((-R : ℝ) : ℂ) * I)))) atTop (𝓝 res) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Filter.eventually_ge_atTop (|ρ.im| + 2)] with R hR
      exact (hrect_eq R hR).symm)
  have hshift_eq : ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v : ℝ, G ((2 : ℂ) + (v : ℂ) * I)) =
      res + ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v : ℝ, G ((u₀ : ℂ) + (v : ℂ) * I)) := by
    have h := tendsto_nhds_unique hlim_lhs hlim_const
    simp only [sub_zero, mul_zero] at h
    linear_combination h
  rw [hmel_eq, hshift_eq] at hhasSum
  refine hhasSum.congr_fun fun n ↦ ?_
  dsimp only [f]
  rw [div_eq_mul_inv]

/-! ### Main Zero-Detection Dichotomy -/

/-- **Zero-detection dichotomy (Type I / Type II)**: For `T ≥ T₀`, `X = T^{1/20}`, `Y = T^{3/5}`,
`X₀ = ⌊X⌋`, `U = ⌈Y (log T)^2⌉`, every zero `ρ` of `riemannZeta` with `7/12 < ρ.re` and
`(log T)^2 ≤ |ρ.im| ≤ T` satisfies either a large-value Dirichlet polynomial bound (Type I) on
`(X₀, U]` or a large smoothed critical-line integral bound (Type II). -/
theorem exists_zero_detection_dichotomy :
    ∃ T₀ C_II : ℝ, Real.exp 200 ≤ T₀ ∧ 0 < C_II ∧
      ∀ T : ℝ, T₀ ≤ T →
        let X : ℝ := T ^ (1 / 20 : ℝ)
        let Y : ℝ := T ^ (3 / 5 : ℝ)
        let X₀ : ℕ := Nat.floor X
        let U : ℕ := Nat.ceil (Y * (Real.log T) ^ 2)
        ∀ ρ : ℂ, riemannZeta ρ = 0 → (7 / 12 : ℝ) < ρ.re →
          (Real.log T) ^ 2 ≤ |ρ.im| → |ρ.im| ≤ T →
          (1 / 4 : ℝ) ≤
            ‖∑ n ∈ Finset.Ioc X₀ U,
              (mollifierConv X₀ n * (Real.exp (-(n : ℝ) / Y) : ℂ)) * (n : ℂ) ^ (-ρ)‖ ∨
          (1 / 4 : ℝ) ≤
            C_II * Y ^ (1 / 2 - ρ.re) * Real.sqrt X *
              ∫ v : ℝ, ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ *
                Real.exp (-|v|) := by
  obtain ⟨CΓ, hCΓ, hΓ⟩ := exists_norm_Gamma_strip_exp_le
  refine ⟨max (Real.exp 200) (4 * CΓ + 1), CΓ / π, le_max_left _ _, by positivity, ?_⟩
  intro T hT X Y X₀ U ρ hζρ hρ_lo him_lo _
  have hT_exp : Real.exp 200 ≤ T := (le_max_left _ _).trans hT
  have hT_CΓ : 4 * CΓ + 1 ≤ T := (le_max_right _ _).trans hT
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 200) hT_exp
  have hlogT_ge : (200 : ℝ) ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos 200) hT_exp; rwa [Real.log_exp] at this
  have hY_pos : 0 < Y := Real.rpow_pos_of_pos hT_pos _
  have hX_ge : Real.exp 10 ≤ X := by
    calc Real.exp 10 = (Real.exp 200) ^ (1 / 20 : ℝ) := by
          rw [← Real.exp_mul]; norm_num
      _ ≤ T ^ (1 / 20 : ℝ) := Real.rpow_le_rpow (Real.exp_pos 200).le hT_exp (by norm_num)
  have hY_ge : Real.exp 120 ≤ Y := by
    calc Real.exp 120 = (Real.exp 200) ^ (3 / 5 : ℝ) := by
          rw [← Real.exp_mul]; norm_num
      _ ≤ T ^ (3 / 5 : ℝ) := Real.rpow_le_rpow (Real.exp_pos 200).le hT_exp (by norm_num)
  have hY_ge16 : (16 : ℝ) ≤ Y := by
    have h1 : (120 + 1 : ℝ) ≤ Real.exp 120 := Real.add_one_le_exp 120
    linarith
  have hX₀_ge1 : 1 ≤ X₀ := by
    have h1 : (10 + 1 : ℝ) ≤ Real.exp 10 := Real.add_one_le_exp 10
    have hX1 : ((1 : ℕ) : ℝ) ≤ X := by push_cast; linarith
    exact Nat.le_floor hX1
  have hX₀_le : (X₀ : ℝ) ≤ X := Nat.floor_le (by positivity)
  have hX₀_le_T : (X₀ : ℝ) ≤ T := by
    have hXT : X ≤ T := by
      have h1 : (1 : ℝ) ≤ T := by linarith [Real.add_one_le_exp 200]
      calc X = T ^ (1 / 20 : ℝ) := rfl
        _ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
        _ = T := Real.rpow_one T
    linarith
  have hY_le_T : Y ≤ T := by
    have h1 : (1 : ℝ) ≤ T := by linarith [Real.add_one_le_exp 200]
    calc Y = T ^ (3 / 5 : ℝ) := rfl
      _ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
      _ = T := Real.rpow_one T
  have hρ_lt1 : ρ.re < 1 := by
    by_contra h; push Not at h; exact riemannZeta_ne_zero_of_one_le_re h hζρ
  -- Mellin contour shift identity.
  set term : ℕ → ℂ := fun n ↦
    mollifierConv X₀ n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ)
  set res : ℂ := (Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ) * mollifierDirichlet X₀ 1
  set u₀ : ℝ := 1 / 2 - ρ.re
  set left_int : ℂ := ((2 * π : ℝ) : ℂ)⁻¹ *
    ∫ v : ℝ, (Y : ℂ) ^ ((u₀ : ℂ) + (v : ℂ) * I) * Complex.Gamma ((u₀ : ℂ) + (v : ℂ) * I) *
      riemannZeta (((u₀ : ℂ) + (v : ℂ) * I) + ρ) *
      mollifierDirichlet X₀ (((u₀ : ℂ) + (v : ℂ) * I) + ρ)
  have hshift : HasSum term (res + left_int) :=
    mellin_mollifier_contour_shift (X₀ := X₀) hY_pos hζρ hρ_lo
  -- Bound `‖res‖ ≤ 1/4`.
  have hres_bd : ‖res‖ ≤ 1 / 4 := by
    have h1ρ_norm : (1 / 12 : ℝ) ≤ ‖1 - ρ‖ := by
      have h := Complex.abs_im_le_norm (1 - ρ)
      have him : |(1 - ρ).im| = |ρ.im| := by simp
      rw [him] at h
      nlinarith
    have hG_bd : ‖Complex.Gamma (1 - ρ)‖ ≤ CΓ * Real.exp (-|ρ.im|) := by
      have h := hΓ (1 - ρ) (by simp; linarith) (by simp; linarith) h1ρ_norm
      simpa using h
    have hexp_im : Real.exp (-|ρ.im|) ≤ Real.exp (-(Real.log T) ^ 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hpow_bd : ‖(Y : ℂ) ^ (1 - ρ)‖ ≤ T := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hY_pos]
      have h1 : Y ^ (1 - ρ).re ≤ Y ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp; linarith)
      rw [Real.rpow_one] at h1; linarith
    have hM1_bd : ‖mollifierDirichlet X₀ 1‖ ≤ T := by
      have h1 := norm_mollifierDirichlet_one_le hX₀_ge1
      have h3 : Real.log (X₀ : ℝ) ≤ Real.log T :=
        Real.log_le_log (Nat.cast_pos.mpr (by omega)) hX₀_le_T
      have h4 : 1 + Real.log T ≤ T := by
        have := Real.add_one_le_exp (Real.log T); rw [Real.exp_log hT_pos] at this; linarith
      linarith
    have hT3_exp : T ^ (3 : ℕ) * Real.exp (-(Real.log T) ^ 2) ≤ 1 := by
      have hT3 : T ^ (3 : ℕ) = Real.exp (3 * Real.log T) := by
        rw [show (3 : ℝ) * Real.log T = Real.log (T ^ (3 : ℕ)) by
              rw [Real.log_pow]; push_cast; rfl,
          Real.exp_log (by positivity)]
      rw [hT3, ← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    dsimp only [res]
    rw [norm_mul, norm_mul]
    calc ‖(Y : ℂ) ^ (1 - ρ)‖ * ‖Complex.Gamma (1 - ρ)‖ * ‖mollifierDirichlet X₀ 1‖
        ≤ T * (CΓ * Real.exp (-(Real.log T) ^ 2)) * T := by
          gcongr; exact hG_bd.trans (mul_le_mul_of_nonneg_left hexp_im hCΓ.le)
      _ = (CΓ / T) * (T ^ (3 : ℕ) * Real.exp (-(Real.log T) ^ 2)) := by
          field_simp [hT_pos.ne']
      _ ≤ (1 / 4 : ℝ) * 1 := by
          refine mul_le_mul ?_ hT3_exp (by positivity) (by norm_num)
          rw [div_le_iff₀ hT_pos]; linarith
      _ = 1 / 4 := mul_one _
  -- Bound `‖left_int‖ ≤ C_II * Y^(1/2 - ρ.re) * sqrt X * ∫ ‖ζ‖ exp(-|v|)`.
  have hleft_bd : ‖left_int‖ ≤ (CΓ / π) * Y ^ (1 / 2 - ρ.re) * Real.sqrt X *
      ∫ v : ℝ, ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ * Real.exp (-|v|) := by
    dsimp only [left_int]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hle : ‖∫ v : ℝ, (Y : ℂ) ^ ((u₀ : ℂ) + (v : ℂ) * I) *
        Complex.Gamma ((u₀ : ℂ) + (v : ℂ) * I) *
        riemannZeta (((u₀ : ℂ) + (v : ℂ) * I) + ρ) *
        mollifierDirichlet X₀ (((u₀ : ℂ) + (v : ℂ) * I) + ρ)‖ ≤
      ∫ v : ℝ, ‖(Y : ℂ) ^ ((u₀ : ℂ) + (v : ℂ) * I) *
        Complex.Gamma ((u₀ : ℂ) + (v : ℂ) * I) *
        riemannZeta (((u₀ : ℂ) + (v : ℂ) * I) + ρ) *
        mollifierDirichlet X₀ (((u₀ : ℂ) + (v : ℂ) * I) + ρ)‖ :=
      MeasureTheory.norm_integral_le_integral_norm _
    have hpt : ∀ v : ℝ,
        ‖(Y : ℂ) ^ ((u₀ : ℂ) + (v : ℂ) * I) * Complex.Gamma ((u₀ : ℂ) + (v : ℂ) * I) *
          riemannZeta (((u₀ : ℂ) + (v : ℂ) * I) + ρ) *
          mollifierDirichlet X₀ (((u₀ : ℂ) + (v : ℂ) * I) + ρ)‖ ≤
        (2 * CΓ * Y ^ (1 / 2 - ρ.re) * Real.sqrt X) *
          (‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ * Real.exp (-|v|)) := by
      intro v
      set w : ℂ := (u₀ : ℂ) + (v : ℂ) * I
      have hnorm_w : (1 / 12 : ℝ) ≤ ‖w‖ := by
        have := Complex.abs_re_le_norm w
        have hre : w.re = u₀ := by simp [w]
        rw [hre, abs_of_neg (by dsimp only [u₀]; linarith)] at this
        dsimp only [u₀] at this; linarith
      have hG_bd : ‖Complex.Gamma w‖ ≤ CΓ * Real.exp (-|v|) := by
        simpa [w] using hΓ w (by simp [w, u₀]; linarith) (by simp [w, u₀]; linarith) hnorm_w
      have hwρ_eq : w + ρ = ((1 / 2 : ℝ) : ℂ) + ((ρ.im + v : ℝ) : ℂ) * I := by
        apply Complex.ext
        · simp [w, u₀]
        · simp [w]; ring
      have hM_bd : ‖mollifierDirichlet X₀ (w + ρ)‖ ≤ 2 * Real.sqrt X :=
        (norm_mollifierDirichlet_le_two_sqrt (by rw [hwρ_eq]; simp)).trans
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hX₀_le) zero_le_two)
      rw [hwρ_eq] at hM_bd
      have hpow_bd : ‖(Y : ℂ) ^ w‖ = Y ^ (1 / 2 - ρ.re) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hY_pos]; simp [w, u₀]
      rw [norm_mul, norm_mul, norm_mul, hpow_bd, hwρ_eq]
      calc Y ^ (1 / 2 - ρ.re) * ‖Complex.Gamma w‖ *
            ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ *
            ‖mollifierDirichlet X₀ (((1 / 2 : ℝ) : ℂ) + ((ρ.im + v : ℝ) : ℂ) * I)‖
          ≤ Y ^ (1 / 2 - ρ.re) * (CΓ * Real.exp (-|v|)) *
            ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ * (2 * Real.sqrt X) := by
              gcongr
        _ = (2 * CΓ * Y ^ (1 / 2 - ρ.re) * Real.sqrt X) *
            (‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ * Real.exp (-|v|)) := by ring
    have hint_mono : ∫ v : ℝ,
        ‖(Y : ℂ) ^ ((u₀ : ℂ) + (v : ℂ) * I) * Complex.Gamma ((u₀ : ℂ) + (v : ℂ) * I) *
          riemannZeta (((u₀ : ℂ) + (v : ℂ) * I) + ρ) *
          mollifierDirichlet X₀ (((u₀ : ℂ) + (v : ℂ) * I) + ρ)‖ ≤
        (2 * CΓ * Y ^ (1 / 2 - ρ.re) * Real.sqrt X) *
          ∫ v : ℝ, ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ * Real.exp (-|v|) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        ((integrable_norm_riemannZeta_half_mul_exp ρ.im).const_mul _) (Eventually.of_forall hpt)
    calc (2 * π)⁻¹ * ‖∫ v : ℝ, _‖
        ≤ (2 * π)⁻¹ * ((2 * CΓ * Y ^ (1 / 2 - ρ.re) * Real.sqrt X) *
          ∫ v : ℝ, ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ * Real.exp (-|v|)) :=
            mul_le_mul_of_nonneg_left (hle.trans hint_mono) (by positivity)
      _ = (CΓ / π) * Y ^ (1 / 2 - ρ.re) * Real.sqrt X *
          ∫ v : ℝ, ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖ * Real.exp (-|v|) := by
            rw [← mul_assoc]; congr 1; field_simp [Real.pi_ne_zero]
  -- Split the `HasSum term (res + left_int)` into `n ≤ U` and `n > U`.
  have hX₀_le_U : X₀ ≤ U := by
    have h1 : X ≤ Y * (Real.log T) ^ 2 := by
      have hXY : X ≤ Y := Real.rpow_le_rpow_of_exponent_le (by linarith [Real.add_one_le_exp 200])
        (by norm_num)
      have hlog2 : (1 : ℝ) ≤ (Real.log T) ^ 2 := by nlinarith
      nlinarith
    exact (Nat.floor_le (by positivity)).trans (h1.trans (Nat.le_ceil _)) |> Nat.cast_le.mp
  have htail_hasSum : HasSum (fun k : ℕ ↦ term (U + 1 + k))
      (res + left_int - ∑ n ∈ Finset.range (U + 1), term n) := by
    have h := (hasSum_nat_add_iff' (U + 1)).mpr hshift
    exact h.congr_fun (fun k ↦ by dsimp only [term]; rw [add_comm (U + 1) k])
  -- Bound the tail `‖∑' k, term (U + 1 + k)‖ ≤ 1/8`.
  have htail_bd : ‖res + left_int - ∑ n ∈ Finset.range (U + 1), term n‖ ≤ 1 / 8 := by
    set r : ℝ := Real.exp (-(1 : ℝ) / (2 * Y))
    have hr_pos : 0 < r := Real.exp_pos _
    have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr
      (div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) (by positivity))
    have h1mr : 1 / (4 * Y) ≤ 1 - r := by
      have hinv : r ≤ 1 / (1 + 1 / (2 * Y)) := by
        dsimp only [r]
        rw [show -(1 : ℝ) / (2 * Y) = -(1 / (2 * Y)) by ring, Real.exp_neg,
          one_div (1 + 1 / (2 * Y))]
        exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (2 * Y))])
      have h2 : 1 - 1 / (1 + 1 / (2 * Y)) = (1 / (2 * Y)) / (1 + 1 / (2 * Y)) := by
        field_simp [hY_pos.ne']; ring
      have h3 : 1 + 1 / (2 * Y) ≤ 2 := by
        have : 1 / (2 * Y) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        linarith
      have h4 : 1 / (4 * Y) ≤ (1 / (2 * Y)) / (1 + 1 / (2 * Y)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [div_mul_cancel₀ (1 : ℝ) (by positivity : (2 * Y) ≠ 0)]
      linarith
    have hterm_tail : ∀ k : ℕ, ‖term (U + 1 + k)‖ ≤
        (2 * Y * Real.exp (-(U : ℝ) / (2 * Y))) * r ^ k := by
      intro k
      set n : ℕ := U + 1 + k
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hconv_le : ‖mollifierConv X₀ n‖ ≤ (n : ℝ) :=
        (norm_mollifierConv_le_iterDivCount X₀ n).trans (by exact_mod_cast iterDivCount_two_le n)
      have hnpow : ‖(n : ℂ) ^ (-ρ)‖ ≤ 1 := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, neg_re]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n))
          (by linarith)
      have hue : (n : ℝ) * Real.exp (-(n : ℝ) / (2 * Y)) ≤ 2 * Y := by
        have h1 : (n : ℝ) / (2 * Y) ≤ Real.exp ((n : ℝ) / (2 * Y)) := by
          linarith [Real.add_one_le_exp ((n : ℝ) / (2 * Y))]
        have h2 : (n : ℝ) / (2 * Y) * Real.exp (-((n : ℝ) / (2 * Y))) ≤ 1 := by
          rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; exact h1
        have h3 : (n : ℝ) * Real.exp (-(n : ℝ) / (2 * Y)) =
            (2 * Y) * ((n : ℝ) / (2 * Y) * Real.exp (-((n : ℝ) / (2 * Y)))) := by
          rw [show -(n : ℝ) / (2 * Y) = -((n : ℝ) / (2 * Y)) by ring]
          field_simp [hY_pos.ne']
        rw [h3]; nlinarith
      have hexp_n : Real.exp (-(n : ℝ) / Y) =
          Real.exp (-(n : ℝ) / (2 * Y)) * Real.exp (-(n : ℝ) / (2 * Y)) := by
        rw [← Real.exp_add]; congr 1; ring
      have hrk : Real.exp (-(n : ℝ) / (2 * Y)) ≤ Real.exp (-(U : ℝ) / (2 * Y)) * r ^ k := by
        have hpow : r ^ k = Real.exp (-(k : ℝ) / (2 * Y)) := by
          dsimp only [r]; rw [← Real.exp_natCast_mul]; congr 1; ring
        rw [hpow, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hn_cast : (n : ℝ) = (U : ℝ) + 1 + (k : ℝ) := by dsimp only [n]; push_cast; ring
        rw [hn_cast]
        have : -((U : ℝ) + 1 + (k : ℝ)) / (2 * Y) =
            -(U : ℝ) / (2 * Y) + -(k : ℝ) / (2 * Y) - 1 / (2 * Y) := by ring
        rw [this]; linarith [div_pos one_pos (by positivity : (0 : ℝ) < 2 * Y)]
      dsimp only [term]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hexp_n]
      calc ‖mollifierConv X₀ n‖ * ‖(n : ℂ) ^ (-ρ)‖ *
            (Real.exp (-(n : ℝ) / (2 * Y)) * Real.exp (-(n : ℝ) / (2 * Y)))
          ≤ (n : ℝ) * 1 * (Real.exp (-(n : ℝ) / (2 * Y)) * Real.exp (-(n : ℝ) / (2 * Y))) := by
            gcongr
        _ = ((n : ℝ) * Real.exp (-(n : ℝ) / (2 * Y))) * Real.exp (-(n : ℝ) / (2 * Y)) := by ring
        _ ≤ (2 * Y) * (Real.exp (-(U : ℝ) / (2 * Y)) * r ^ k) := by gcongr
        _ = (2 * Y * Real.exp (-(U : ℝ) / (2 * Y))) * r ^ k := by ring
    have hgeom : HasSum (fun k : ℕ ↦ (2 * Y * Real.exp (-(U : ℝ) / (2 * Y))) * r ^ k)
        ((2 * Y * Real.exp (-(U : ℝ) / (2 * Y))) * (1 - r)⁻¹) :=
      (hasSum_geometric_of_lt_one hr_pos.le hr_lt1).mul_left _
    have hnorm_sum : Summable (fun k : ℕ ↦ ‖term (U + 1 + k)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_tail hgeom.summable
    have hU_div : (Real.log T) ^ 2 / 2 ≤ (U : ℝ) / (2 * Y) := by
      have hU_ge : Y * (Real.log T) ^ 2 ≤ (U : ℝ) := Nat.le_ceil _
      rw [div_le_div_iff₀ two_pos (by positivity)]; nlinarith
    calc ‖res + left_int - ∑ n ∈ Finset.range (U + 1), term n‖
        = ‖∑' k : ℕ, term (U + 1 + k)‖ := by rw [htail_hasSum.tsum_eq]
      _ ≤ ∑' k : ℕ, ‖term (U + 1 + k)‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k : ℕ, (2 * Y * Real.exp (-(U : ℝ) / (2 * Y))) * r ^ k :=
          hnorm_sum.tsum_le_tsum hterm_tail hgeom.summable
      _ = (2 * Y * Real.exp (-(U : ℝ) / (2 * Y))) / (1 - r) := by
          rw [hgeom.tsum_eq, ← div_eq_mul_inv]
      _ ≤ (2 * Y * Real.exp (-(Real.log T) ^ 2 / 2)) / (1 / (4 * Y)) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) h1mr
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          rw [neg_div, neg_div]
          linarith
      _ = 8 * Y ^ (2 : ℕ) * Real.exp (-(Real.log T) ^ 2 / 2) := by
          field_simp [hY_pos.ne']; ring
      _ ≤ 8 * T ^ (2 : ℕ) * Real.exp (-(Real.log T) ^ 2 / 2) := by gcongr
      _ ≤ 1 / 8 := by
          have hT2 : T ^ (2 : ℕ) = Real.exp (2 * Real.log T) := by
            rw [show (2 : ℝ) * Real.log T = Real.log (T ^ (2 : ℕ)) by
                  rw [Real.log_pow]; push_cast; rfl,
              Real.exp_log (by positivity)]
          rw [hT2, mul_assoc, ← Real.exp_add]
          have hexp_sm : Real.exp (2 * Real.log T + -(Real.log T) ^ 2 / 2) ≤ Real.exp (-64) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have h64 : Real.exp (-64) ≤ 1 / 64 := by
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 64) (by norm_num), one_div, inv_inv]
            linarith [Real.add_one_le_exp 64]
          linarith
  -- Simplify `∑ n ∈ Finset.range (U + 1), term n = term 1 + ∑ n ∈ Finset.Ioc X₀ U, term n`.
  have hfin_split : ∑ n ∈ Finset.range (U + 1), term n =
      term 1 + ∑ n ∈ Finset.Ioc X₀ U, term n := by
    have hsub : Finset.Ioc X₀ U ⊆ Finset.range (U + 1) := fun n hn ↦
      Finset.mem_range.mpr (by rw [Finset.mem_Ioc] at hn; omega)
    have h1_mem : (1 : ℕ) ∈ Finset.range (U + 1) := Finset.mem_range.mpr (by omega)
    have h1_not : (1 : ℕ) ∉ Finset.Ioc X₀ U := fun h ↦ by rw [Finset.mem_Ioc] at h; omega
    have hsub' : insert 1 (Finset.Ioc X₀ U) ⊆ Finset.range (U + 1) :=
      Finset.insert_subset_iff.mpr ⟨h1_mem, hsub⟩
    rw [← Finset.sum_insert h1_not]
    refine (Finset.sum_subset hsub' fun n hn hnot ↦ ?_).symm
    rw [Finset.mem_range] at hn
    rw [Finset.mem_insert, Finset.mem_Ioc] at hnot
    push Not at hnot
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [term]
    · have h2 : 2 ≤ n := by omega
      have hle : n ≤ X₀ := by by_contra hgt; have := hnot.2 (by omega); omega
      simp [term, mollifierConv_eq_zero_of_le h2 hle]
  have hterm1 : (7 / 8 : ℝ) ≤ ‖term 1‖ := by
    have h1 : term 1 = (Real.exp (-1 / Y) : ℂ) := by
      simp [term, mollifierConv_one hX₀_ge1]
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h2 : 1 - 1 / Y ≤ Real.exp (-1 / Y) := by
      rw [neg_div]; linarith [Real.add_one_le_exp (-(1 / Y))]
    have h3 : 1 / Y ≤ 1 / 16 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hY_ge16
    linarith
  -- Combine via triangle inequality.
  set sumI : ℂ := ∑ n ∈ Finset.Ioc X₀ U,
    (mollifierConv X₀ n * (Real.exp (-(n : ℝ) / Y) : ℂ)) * (n : ℂ) ^ (-ρ)
  have hsumI_eq : ∑ n ∈ Finset.Ioc X₀ U, term n = sumI :=
    Finset.sum_congr rfl fun n _ ↦ by dsimp only [term]; ring
  have htri : ‖term 1‖ ≤ ‖res‖ + ‖left_int‖ + ‖sumI‖ +
      ‖res + left_int - ∑ n ∈ Finset.range (U + 1), term n‖ := by
    have hid : term 1 = res + left_int - sumI -
        (res + left_int - ∑ n ∈ Finset.range (U + 1), term n) := by
      rw [hfin_split, hsumI_eq]; ring
    calc ‖term 1‖ = ‖res + left_int - sumI -
          (res + left_int - ∑ n ∈ Finset.range (U + 1), term n)‖ := by rw [hid]
      _ ≤ ‖res + left_int - sumI‖ +
          ‖res + left_int - ∑ n ∈ Finset.range (U + 1), term n‖ := norm_sub_le _ _
      _ ≤ (‖res + left_int‖ + ‖sumI‖) +
          ‖res + left_int - ∑ n ∈ Finset.range (U + 1), term n‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ (‖res‖ + ‖left_int‖ + ‖sumI‖) +
          ‖res + left_int - ∑ n ∈ Finset.range (U + 1), term n‖ := by gcongr; exact norm_add_le _ _
  have hhalf : (1 / 2 : ℝ) ≤ ‖sumI‖ + ‖left_int‖ := by linarith
  rcases le_or_gt (1 / 4 : ℝ) ‖sumI‖ with hI | hI
  · exact Or.inl hI
  · exact Or.inr (by linarith)

end RiemannZeta
