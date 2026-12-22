module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.Multiplicative.Random.EulerEnergy

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.NumberTheory.Multiplicative.Random.CriticalChaosMoment

/-!
# Critical Multiplicative Chaos Pillars and Large Fluctuations

Harper's critical multiplicative chaos moment theorem for Steinhaus and Rademacher random
multiplicative functions (Harper, *Forum Math. Pi* 8 (2020), e1) — proved unconditionally under
standard Lean axioms via `CriticalChaosMoment` — together with Harper's published almost sure
large-fluctuation pillar (Harper, *Int. Math. Res. Not. IMRN* 2023, no. 3, 2095–2138),
unconditional $L^1$ and concave fractional-moment identities for local Euler-product energies,
hypothesis-sharpness theorems under standard Lean axioms, and the almost sure unboundedness
corollary for normalized partial sums.

## Main declarations

- `RandomMultiplicative.IsRandomMultiplicative.measurable_localEulerEnergy`,
  `RandomMultiplicative.IsRandomMultiplicative.measurable_puncturedLocalEulerEnergy`,
  `RandomMultiplicative.IsRandomMultiplicative.puncturedLocalEulerEnergy_le_localEulerEnergy`,
  `RandomMultiplicative.puncturedLocalEulerEnergy_eq_localEulerEnergy_of_ne_zero`:
  measurability and comparison properties of local and punctured local Euler energies.
- `RandomMultiplicative.IsRandomMultiplicative.integral_localEulerEnergy_eq`,
  `RandomMultiplicative.IsRandomMultiplicative.integral_localEulerEnergy_rpow_le`:
  exact $q = 1$ expectation $\mathbb{E}[H_N(y)] = C_f(y) / \log y$ and unconditional $0 \le q \le 1$
  Jensen moment bound under standard Lean axioms.
- `PaperLib.RandomMultiplicative.harper_puncturedLocalEulerEnergy_moment`:
  Harper's unified subcritical/critical fractional-moment theorem for Steinhaus and Rademacher
  punctured local Euler-product energies (*Forum Math. Pi* 8 (2020), e1), proved unconditionally
  under standard Lean axioms.
- `RandomMultiplicative.harper_steinhaus_localEulerEnergy_moment`,
  `RandomMultiplicative.harper_rademacher_puncturedLocalEulerEnergy_moment`:
  Steinhaus unpunctured and Rademacher punctured local Euler-energy moment bounds, derived
  unconditionally from `PaperLib.RandomMultiplicative.harper_puncturedLocalEulerEnergy_moment`.
- `RandomMultiplicative.harper_almost_sure_large_fluctuations`,
  `RandomMultiplicative.IsRandomMultiplicative.almost_sure_unbounded_normalized_partialSum`:
  Harper's almost sure large-fluctuation pillar (*IMRN* 2023) and the unboundedness of
  $|M_f(x)| / \sqrt{x}$.
- `RandomMultiplicative.IsSteinhausRandomMult.one_lt_integral_localEulerEnergy`,
  `RandomMultiplicative.IsSteinhausRandomMult.not_exists_const_first_moment_decay`,
  `RandomMultiplicative.IsRandomMultiplicative.not_large_fluctuations_inv_two_sqrt`:
  hypothesis-sharpness refutations at $q = 1$ and without $V(x) \to \infty$.

## References

- A. J. Harper, *Moments of random multiplicative functions, I: Low moments, better than squareroot
  cancellation, and critical multiplicative chaos*, Forum of Mathematics, Pi **8** (2020), e1,
  DOI: `10.1017/fmp.2019.7`.
- A. J. Harper, *Almost sure large fluctuations of random multiplicative functions*,
  Int. Math. Res. Not. IMRN **2023**, no. 3, 2095–2138, DOI: `10.1093/imrn/rnab299`.
* William Verreault, *Almost sure upper bound for sums of random multiplicative functions and
  critical chaos*, arXiv:2608.21354 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Topology
open scoped ENNReal Real

namespace RandomMultiplicative

/-! ### 1. Measurability and Unconditional Moment Bounds for Local Euler Energies -/

section LocalEnergyMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℂ}

private lemma measurable_prod_norm_eulerProd_sq (hf : IsRandomMultiplicative μ f) {y : ℝ}
    (hy : 1 ≤ y) :
    Measurable (fun p : Ω × ℝ ↦
      ‖eulerProd f y ((1 / 2 : ℝ) + (p.2 : ℂ) * Complex.I) p.1‖ ^ 2) := by
  have hterm : ∀ q ∈ Nat.primesLE ⌊y⌋₊, Measurable (fun p : Ω × ℝ ↦
      f q p.1 * (q : ℂ) ^ (-((1 / 2 : ℝ) + (p.2 : ℂ) * Complex.I))) := fun q hq ↦ by
    have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (Nat.mem_primesLE.mp hq).2.ne_zero
    have hpow : (fun p : Ω × ℝ ↦
        f q p.1 * (q : ℂ) ^ (-((1 / 2 : ℝ) + (p.2 : ℂ) * Complex.I))) =
        fun p ↦ f q p.1 * Complex.exp (Complex.log (q : ℂ) *
          (-((1 / 2 : ℝ) + (p.2 : ℂ) * Complex.I))) :=
      funext fun _ ↦ by rw [Complex.cpow_def_of_ne_zero hq0]
    rw [hpow]
    exact ((hf.measurable q).comp measurable_fst).mul
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul ((measurable_const.add
          ((Complex.continuous_ofReal.measurable.comp measurable_snd).mul_const _)).neg)))
  rcases isRandomMultiplicative_iff.mp hf with hS | hR
  · have heq : (fun p : Ω × ℝ ↦
        ‖eulerProd f y ((1 / 2 : ℝ) + (p.2 : ℂ) * Complex.I) p.1‖ ^ 2) =
        fun p : Ω × ℝ ↦ ‖∏ q ∈ Nat.primesLE ⌊y⌋₊,
          (1 - f q p.1 * (q : ℂ) ^ (-((1 / 2 : ℝ) + (p.2 : ℂ) * Complex.I)))⁻¹‖ ^ 2 :=
      funext fun ⟨ω, t⟩ ↦ by
        rw [hS.eulerProd_eq_prod hy (s := (1 / 2 : ℝ) + (t : ℂ) * Complex.I) (by simp) ω]
    rw [heq]
    exact ((Finset.measurable_prod _ fun q hq ↦
      (measurable_const.sub (hterm q hq)).inv).norm).pow_const 2
  · have heq : (fun p : Ω × ℝ ↦
        ‖eulerProd f y ((1 / 2 : ℝ) + (p.2 : ℂ) * Complex.I) p.1‖ ^ 2) =
        fun p : Ω × ℝ ↦ ‖∏ q ∈ Nat.primesLE ⌊y⌋₊,
          (1 + f q p.1 * (q : ℂ) ^ (-((1 / 2 : ℝ) + (p.2 : ℂ) * Complex.I)))‖ ^ 2 :=
      funext fun ⟨ω, t⟩ ↦ by rw [hR.eulerProd_eq_prod hy _ ω]
    rw [heq]
    exact ((Finset.measurable_prod _ fun q hq ↦
      measurable_const.add (hterm q hq)).norm).pow_const 2

private lemma continuous_norm_eulerProd_sq (hf : IsRandomMultiplicative μ f) {y : ℝ}
    (hy : 1 ≤ y) (ω : Ω) :
    Continuous (fun t : ℝ ↦
      ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2) := by
  have hcpow : ∀ p ∈ Nat.primesLE ⌊y⌋₊,
      Continuous (fun t : ℝ ↦ (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) := fun p hp ↦ by
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.ne_zero
    have hpow : (fun t : ℝ ↦ (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) =
        fun t : ℝ ↦ Complex.exp (Complex.log (p : ℂ) * (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) :=
      funext fun t ↦ Complex.cpow_def_of_ne_zero hp0 _
    rw [hpow]; fun_prop
  rcases isRandomMultiplicative_iff.mp hf with hS | hR
  · have heq : (fun t : ℝ ↦ eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω) =
        fun t : ℝ ↦ ∏ p ∈ Nat.primesLE ⌊y⌋₊,
          (1 - f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)))⁻¹ :=
      funext fun t ↦
        hS.eulerProd_eq_prod hy (s := (1 / 2 : ℝ) + (t : ℂ) * Complex.I) (by simp) ω
    refine (Continuous.norm ?_).pow 2
    rw [heq]
    refine continuous_finsetProd _ fun p hp ↦
      Continuous.inv₀ (continuous_const.sub (continuous_const.mul (hcpow p hp))) fun t h0 ↦ ?_
    have hp_p := (Nat.mem_primesLE.mp hp).2
    have hnorm1 : ‖f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))‖ < 1 := by
      rw [norm_mul, hS.norm_prime hp_p ω, one_mul,
        Complex.norm_natCast_cpow_of_pos hp_p.pos, Complex.neg_re]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp_p.one_lt) (by norm_num)
    have heq1 : f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I)) = 1 :=
      (sub_eq_zero.mp h0).symm
    rw [heq1, norm_one] at hnorm1
    exact lt_irrefl 1 hnorm1
  · have heq : (fun t : ℝ ↦ eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω) =
        fun t : ℝ ↦ ∏ p ∈ Nat.primesLE ⌊y⌋₊,
          (1 + f p ω * (p : ℂ) ^ (-((1 / 2 : ℝ) + (t : ℂ) * Complex.I))) :=
      funext fun t ↦ hR.eulerProd_eq_prod hy _ ω
    refine (Continuous.norm ?_).pow 2
    rw [heq]
    exact continuous_finsetProd _ fun p hp ↦
      continuous_const.add (continuous_const.mul (hcpow p hp))

/-- Measurability of the local Euler energy $H_N(y)$ for $y \ge 1$. -/
theorem IsRandomMultiplicative.measurable_localEulerEnergy (hf : IsRandomMultiplicative μ f)
    {y : ℝ} (hy : 1 ≤ y) (N : ℤ) :
    Measurable (localEulerEnergy f y N) := by
  rw [show localEulerEnergy f y N = fun ω ↦ (1 / Real.log y) *
      ∫ t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2),
        ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2 from
    funext (localEulerEnergy_def f y N)]
  have hm := (measurable_prod_norm_eulerProd_sq hf hy).stronglyMeasurable
  exact measurable_const.mul (hm.integral_prod_right'
    (ν := volume.restrict (Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2)))).measurable

/-- Measurability of the punctured local Euler energy $H_N^\circ(y)$ for $y \ge 1$. -/
theorem IsRandomMultiplicative.measurable_puncturedLocalEulerEnergy
    (hf : IsRandomMultiplicative μ f) {y : ℝ} (hy : 1 ≤ y) (N : ℤ) :
    Measurable (puncturedLocalEulerEnergy f y N) := by
  rw [show puncturedLocalEulerEnergy f y N = fun ω ↦ (1 / Real.log y) *
      ∫ t in {t : ℝ | t ∈ Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2) ∧
        (Real.log (Real.log y)) ^ (-(1 / 2 : ℝ)) < |t|},
        ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2 from
    funext (puncturedLocalEulerEnergy_def f y N)]
  have hm := (measurable_prod_norm_eulerProd_sq hf hy).stronglyMeasurable
  exact measurable_const.mul (hm.integral_prod_right'
    (ν := volume.restrict {t : ℝ | t ∈ Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2) ∧
      (Real.log (Real.log y)) ^ (-(1 / 2 : ℝ)) < |t|})).measurable

/-- Pointwise domination $H_N^\circ(y)(\omega) \le H_N(y)(\omega)$ for $y \ge 1$. -/
theorem IsRandomMultiplicative.puncturedLocalEulerEnergy_le_localEulerEnergy
    (hf : IsRandomMultiplicative μ f) {y : ℝ} (hy : 1 ≤ y) (N : ℤ) (ω : Ω) :
    puncturedLocalEulerEnergy f y N ω ≤ localEulerEnergy f y N ω := by
  rw [puncturedLocalEulerEnergy_def, localEulerEnergy_def]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (Real.log_nonneg hy))
  have hint : IntegrableOn (fun t : ℝ ↦
      ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2)
      (Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2)) :=
    (continuous_norm_eulerProd_sq hf hy ω).continuousOn.integrableOn_compact isCompact_Icc
  exact setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall fun _ ht ↦ ht.1)

omit [MeasurableSpace Ω] in
/-- For $N \neq 0$ and $\log \log y > 4$, the puncture $|t| \le (\log \log y)^{-1/2} < 1/2$ is
disjoint from $[N - 1/2, N + 1/2]$, so $H_N^\circ(y) = H_N(y)$ identically. -/
theorem puncturedLocalEulerEnergy_eq_localEulerEnergy_of_ne_zero (f : ℕ → Ω → ℂ) {y : ℝ}
    (hy : 4 < Real.log (Real.log y)) {N : ℤ} (hN : N ≠ 0) (ω : Ω) :
    puncturedLocalEulerEnergy f y N ω = localEulerEnergy f y N ω := by
  rw [puncturedLocalEulerEnergy_def, localEulerEnergy_def]
  have hset : {t : ℝ | t ∈ Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2) ∧
      (Real.log (Real.log y)) ^ (-(1 / 2 : ℝ)) < |t|} =
      Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2) := by
    ext t
    simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp, Set.mem_Icc]
    intro ⟨ht1, ht2⟩
    have hhalf_le : (1 / 2 : ℝ) ≤ |t| := by
      rcases lt_or_gt_of_ne hN with hlt | hgt
      · have hN_le : (N : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        rw [abs_of_nonpos (by linarith)]; linarith
      · have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        rw [abs_of_nonneg (by linarith)]; linarith
    have hdelta_lt : (Real.log (Real.log y)) ^ (-(1 / 2 : ℝ)) < 1 / 2 :=
      calc (Real.log (Real.log y)) ^ (-(1 / 2 : ℝ))
          < (4 : ℝ) ^ (-(1 / 2 : ℝ)) :=
            Real.rpow_lt_rpow_of_neg (by norm_num) hy (by norm_num)
        _ = 1 / 2 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
            norm_num
    exact hdelta_lt.trans_le hhalf_le
  rw [hset]

/-- **Exact $L^1$ identity for local Euler energy:** for $y > 1$ and $N \in \mathbb{Z}$,
$\mathbb{E}[H_N(y)] = C_f(y) / \log y$. -/
theorem IsRandomMultiplicative.integral_localEulerEnergy_eq (hf : IsRandomMultiplicative μ f)
    {y : ℝ} (hy : 1 < y) (N : ℤ) :
    ∫ ω, localEulerEnergy f y N ω ∂μ = eulerMeanSq μ f y / Real.log y := by
  have := hf.isProbabilityMeasure
  have hy1 : 1 ≤ y := hy.le
  simp_rw [localEulerEnergy_def]
  rw [integral_const_mul]
  let I_N := Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2)
  let ν : Measure ℝ := volume.restrict I_N
  have hν_univ : ν Set.univ = 1 := by
    simp only [ν, Measure.restrict_apply_univ, I_N, Real.volume_Icc]
    ring_nf; simp
  have hν_fin : IsFiniteMeasure ν := ⟨by rw [hν_univ]; exact ENNReal.one_lt_top⟩
  let G : Ω × ℝ → ℝ := fun p ↦
    ‖eulerProd f y ((1 / 2 : ℝ) + (p.2 : ℂ) * Complex.I) p.1‖ ^ 2
  set M := ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  have hG_int : Integrable G (μ.prod ν) := by
    refine Integrable.of_bound (measurable_prod_norm_eulerProd_sq hf hy1).aestronglyMeasurable
      (M ^ 2) (Eventually.of_forall fun ⟨ω, t⟩ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle := hf.norm_eulerProd_le_prod hy1 (s := (1 / 2 : ℝ) + (t : ℂ) * Complex.I) (by simp) ω
    have hs_re : ((1 / 2 : ℝ) + (t : ℂ) * Complex.I).re = 1 / 2 := by simp
    rw [hs_re] at hle
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hswap : (∫ ω, (∫ t in I_N, G (ω, t)) ∂μ) = ∫ t in I_N, ∫ ω, G (ω, t) ∂μ :=
    MeasureTheory.integral_integral_swap hG_int
  change (1 / Real.log y) * ∫ ω, (∫ t in I_N, G (ω, t)) ∂μ = _
  rw [hswap]
  have hinner : ∀ t : ℝ, (∫ ω, G (ω, t) ∂μ) = eulerMeanSq μ f y :=
    hf.integral_norm_eulerProd_sq_eq_eulerMeanSq hy1
  simp_rw [hinner]
  rw [setIntegral_const, Measure.real, Real.volume_Icc]
  have hlen : ((N : ℝ) + 1 / 2) - ((N : ℝ) - 1 / 2) = 1 := by ring
  rw [hlen, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul, one_div_mul_eq_div]

/-- **Unconditional concave moment bound for local Euler energy:** for $y > 1$, $0 \le q \le 1$,
and $N \in \mathbb{Z}$, $\mathbb{E}[H_N(y)^q] \le (C_f(y) / \log y)^q$. -/
theorem IsRandomMultiplicative.integral_localEulerEnergy_rpow_le (hf : IsRandomMultiplicative μ f)
    {y q : ℝ} (hy : 1 < y) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (N : ℤ) :
    ∫ ω, (localEulerEnergy f y N ω) ^ q ∂μ ≤ (eulerMeanSq μ f y / Real.log y) ^ q := by
  have := hf.isProbabilityMeasure
  set A := eulerMeanSq μ f y / Real.log y
  have hA_pos : 0 < A := div_pos (hf.eulerMeanSq_pos hy.le) (Real.log_pos hy)
  have hAq_pos : 0 < A ^ q := Real.rpow_pos_of_pos hA_pos q
  have hH_int : Integrable (localEulerEnergy f y N) μ := by
    refine Integrable.of_bound (hf.measurable_localEulerEnergy hy.le N).aestronglyMeasurable
      ((1 / Real.log y) * (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) ^ 2)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (localEulerEnergy_nonneg f hy.le N ω), localEulerEnergy_def]
    refine mul_le_mul_of_nonneg_left ?_ (one_div_nonneg.mpr (Real.log_nonneg hy.le))
    set M := ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
    have hint : IntegrableOn (fun t : ℝ ↦
        ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2)
        (Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2)) :=
      (continuous_norm_eulerProd_sq hf hy.le ω).continuousOn.integrableOn_compact isCompact_Icc
    calc (∫ t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2),
          ‖eulerProd f y ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω‖ ^ 2)
        ≤ ∫ _t in Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2), M ^ 2 := by
          refine setIntegral_mono hint (integrableOn_const (by simp [Real.volume_Icc])) fun t ↦ ?_
          have hle := hf.norm_eulerProd_le_prod hy.le
            (s := (1 / 2 : ℝ) + (t : ℂ) * Complex.I) (by simp) ω
          have hs_re : ((1 / 2 : ℝ) + (t : ℂ) * Complex.I).re = 1 / 2 := by simp
          rw [hs_re] at hle
          exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      _ = M ^ 2 := by
          rw [setIntegral_const, Measure.real, Real.volume_Icc]
          have hlen : ((N : ℝ) + 1 / 2) - ((N : ℝ) - 1 / 2) = 1 := by ring
          rw [hlen, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
  have hpt : ∀ ω : Ω, (localEulerEnergy f y N ω) ^ q ≤
      A ^ q * (q * (localEulerEnergy f y N ω / A) + (1 - q)) := fun ω ↦ by
    have hnn : 0 ≤ localEulerEnergy f y N ω / A :=
      div_nonneg (localEulerEnergy_nonneg f hy.le N ω) hA_pos.le
    have hamgm := Real.geom_mean_le_arith_mean2_weighted hq0 (sub_nonneg.mpr hq1) hnn zero_le_one
      (by ring)
    have h1 : (localEulerEnergy f y N ω / A) ^ q ≤
        q * (localEulerEnergy f y N ω / A) + (1 - q) := by simpa using hamgm
    have h2 := mul_le_mul_of_nonneg_left h1 hAq_pos.le
    rwa [← Real.mul_rpow hA_pos.le hnn, mul_div_cancel₀ _ hA_pos.ne'] at h2
  have hmaj_int : Integrable (fun ω ↦
      A ^ q * (q * (localEulerEnergy f y N ω / A) + (1 - q))) μ :=
    (((hH_int.div_const A).const_mul q).add (integrable_const (1 - q))).const_mul (A ^ q)
  have hHq_int : Integrable (fun ω ↦ (localEulerEnergy f y N ω) ^ q) μ :=
    hmaj_int.mono' ((hf.measurable_localEulerEnergy hy.le N).pow_const q).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (localEulerEnergy_nonneg f hy.le N ω) q)]
        exact hpt ω)
  calc ∫ ω, (localEulerEnergy f y N ω) ^ q ∂μ
      ≤ ∫ ω, A ^ q * (q * (localEulerEnergy f y N ω / A) + (1 - q)) ∂μ :=
        integral_mono hHq_int hmaj_int hpt
    _ = A ^ q * (q * ((∫ ω, localEulerEnergy f y N ω ∂μ) / A) + (1 - q)) := by
        rw [integral_const_mul, integral_add ((hH_int.div_const A).const_mul q)
          (integrable_const (1 - q)), integral_const_mul, integral_div, integral_const]
        simp
    _ = A ^ q := by
        rw [hf.integral_localEulerEnergy_eq hy N, div_self hA_pos.ne']
        ring

end LocalEnergyMoments

/-! ### 2. Published Critical-Chaos and Large-Fluctuation Pillars -/

end RandomMultiplicative

section UnifiedPillar

open RandomMultiplicative

namespace PaperLib.RandomMultiplicative

/-- **Harper's unified fractional-moment bound for punctured local Euler-product energy**
(A. J. Harper, *Moments of random multiplicative functions, I: Low moments, better than squareroot
cancellation, and critical multiplicative chaos*, *Forum of Mathematics, Pi* **8** (2020), e1,
Section 4, Key Propositions 1–4, DOI: `10.1017/fmp.2019.7`): there exists an absolute constant
$C > 0$ such that for every Steinhaus or Rademacher random multiplicative function $f$ on
$(\Omega, \mu)$, every $y \ge 16$, every $0 \le q < 1$, and every $N \in \mathbb{Z}$ with
$|N| \le (\log \log y)^2$,
$\mathbb{E}[H_N^\circ(y)^q] \le C \, D_q(y)^q (1 + |N|)^{q / 4}$. -/
theorem harper_puncturedLocalEulerEnergy_moment {Ω : Type*} [MeasurableSpace Ω] :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure Ω) (f : ℕ → Ω → ℂ), IsRandomMultiplicative μ f →
      ∀ ⦃y q : ℝ⦄, 16 ≤ y → 0 ≤ q → q < 1 → ∀ N : ℤ,
        |(N : ℝ)| ≤ (Real.log (Real.log y)) ^ 2 →
        ∫ ω, (puncturedLocalEulerEnergy f y N ω) ^ q ∂μ ≤
          C * (criticalChaosScale q y) ^ q * (1 + |(N : ℝ)|) ^ (q / 4) :=
  harper_puncturedLocalEulerEnergy_moment_proved

end PaperLib.RandomMultiplicative

end UnifiedPillar

namespace RandomMultiplicative

private lemma one_lt_log_log_of_sixteen_le {y : ℝ} (hy : 16 ≤ y) :
    1 < Real.log (Real.log y) := by
  have hlog16 : Real.exp 1 < Real.log 16 := by
    have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]
      norm_num
    linarith [Real.exp_one_lt_d9, Real.log_two_gt_d9]
  have hlogy : Real.exp 1 < Real.log y :=
    hlog16.trans_le (Real.log_le_log (by norm_num) hy)
  exact (Real.lt_log_iff_exp_lt ((Real.exp_pos 1).trans hlogy)).mpr hlogy

private lemma isSteinhausRandomMult_mul_cpow_I {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : IsSteinhausRandomMult μ f) :
    IsSteinhausRandomMult μ (fun n ω ↦ f n ω * (n : ℂ) ^ Complex.I) := by
  have hnorm_p : ∀ {p : ℕ}, p.Prime → ‖(p : ℂ) ^ Complex.I‖ = 1 := fun hp ↦ by
    rw [Complex.norm_natCast_cpow_of_pos hp.pos, Complex.I_re, Real.rpow_zero]
  rw [isSteinhausRandomMult_iff]
  refine ⟨fun n ↦ (hf.measurable n).mul measurable_const,
    fun ω ↦ by simp [hf.apply_zero],
    fun ω ↦ by simp [hf.apply_one],
    fun m n ω ↦ ?_,
    fun p hp ω ↦ by rw [norm_mul, hf.norm_prime hp ω, hnorm_p hp, one_mul],
    ?_,
    fun ⟨p, hp⟩ ↦ ?_⟩
  · rw [hf.map_mul, Nat.cast_mul, ← Complex.ofReal_natCast m,
      Complex.ofReal_mul_cpow (Nat.cast_nonneg m) (n : ℂ) Complex.I]
    ring
  · exact hf.iIndepFun_prime.comp (fun p z ↦ z * (p.val : ℂ) ^ Complex.I)
      (fun _ ↦ measurable_id.mul measurable_const)
  · let u : Circle := ⟨(p : ℂ) ^ Complex.I, mem_sphere_zero_iff_norm.mpr (hnorm_p hp)⟩
    have hmul_meas : Measurable (fun z : ℂ ↦ z * (u : ℂ)) := measurable_id.mul measurable_const
    let coeC : Circle → ℂ := fun w ↦ (w : ℂ)
    have hcoe_meas : Measurable coeC := Circle.measurable_coe
    have hcoe_mul : (fun z : ℂ ↦ z * (u : ℂ)) ∘ coeC = coeC ∘ (fun w : Circle ↦ w * u) :=
      funext fun w ↦ (Circle.coe_mul w u).symm
    calc Measure.map (fun ω ↦ f p ω * (p : ℂ) ^ Complex.I) μ
        = Measure.map ((fun z : ℂ ↦ z * (u : ℂ)) ∘ f p) μ := rfl
      _ = Measure.map (fun z : ℂ ↦ z * (u : ℂ)) (Measure.map (f p) μ) :=
          (Measure.map_map hmul_meas (hf.measurable p)).symm
      _ = Measure.map (fun z : ℂ ↦ z * (u : ℂ)) (Measure.map coeC (TauCeti.haarProb Circle)) := by
          rw [show Measure.map (f p) μ = Measure.map coeC (TauCeti.haarProb Circle) from
            hf.map_prime hp]
      _ = Measure.map ((fun z : ℂ ↦ z * (u : ℂ)) ∘ coeC) (TauCeti.haarProb Circle) :=
          Measure.map_map hmul_meas hcoe_meas
      _ = Measure.map (coeC ∘ (fun w : Circle ↦ w * u)) (TauCeti.haarProb Circle) := by
          rw [hcoe_mul]
      _ = Measure.map coeC (Measure.map (fun w : Circle ↦ w * u) (TauCeti.haarProb Circle)) :=
          (Measure.map_map hcoe_meas (measurable_mul_const u)).symm
      _ = Measure.map coeC (TauCeti.haarProb Circle) :=
          congrArg (Measure.map coeC)
            (MeasureTheory.map_mul_right_eq_self (TauCeti.haarProb Circle) u)

private lemma localEulerEnergy_zero_eq_shift_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : IsSteinhausRandomMult μ f) {y : ℝ} (hy : 1 ≤ y)
    (ω : Ω) :
    localEulerEnergy f y 0 ω =
      localEulerEnergy (fun n ω ↦ f n ω * (n : ℂ) ^ Complex.I) y 1 ω := by
  have hg : IsSteinhausRandomMult μ (fun n ω ↦ f n ω * (n : ℂ) ^ Complex.I) :=
    isSteinhausRandomMult_mul_cpow_I hf
  have heuler : ∀ t : ℝ,
      eulerProd (fun n ω ↦ f n ω * (n : ℂ) ^ Complex.I) y
          ((1 / 2 : ℝ) + (t : ℂ) * Complex.I) ω =
        eulerProd f y ((1 / 2 : ℝ) + ((t - 1 : ℝ) : ℂ) * Complex.I) ω := fun t ↦ by
    rw [hg.eulerProd_eq_prod hy (s := (1 / 2 : ℝ) + (t : ℂ) * Complex.I) (by simp) ω,
      hf.eulerProd_eq_prod hy (s := (1 / 2 : ℝ) + ((t - 1 : ℝ) : ℂ) * Complex.I) (by simp) ω]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.ne_zero
    congr 2
    rw [mul_assoc, ← Complex.cpow_add _ _ hp0]
    congr 2
    push_cast
    ring
  rw [localEulerEnergy_def, localEulerEnergy_def]
  congr 1
  simp_rw [heuler]
  simp only [Int.cast_zero, Int.cast_one, zero_sub, zero_add]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 1 / 2),
    ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) - 1 / 2 ≤ 1 + 1 / 2)]
  have hshift := intervalIntegral.integral_comp_sub_right
    (fun u : ℝ ↦ ‖eulerProd f y ((1 / 2 : ℝ) + (u : ℂ) * Complex.I) ω‖ ^ 2) (1 : ℝ)
    (a := (1 : ℝ) - 1 / 2) (b := (1 : ℝ) + 1 / 2)
  rw [show ((1 : ℝ) - 1 / 2) - 1 = -(1 / 2 : ℝ) by ring,
    show ((1 : ℝ) + 1 / 2) - 1 = (1 / 2 : ℝ) by ring] at hshift
  exact hshift.symm

/-- **Harper's fractional-moment bound for Steinhaus local Euler-product energy**
(A. J. Harper, *Forum Math. Pi* 8 (2020), e1, Sections 4.1–4.3, Key Propositions 1 and 2; derived
from `PaperLib.RandomMultiplicative.harper_puncturedLocalEulerEnergy_moment`):
there exists a constant $C > 0$ such that for every Steinhaus random multiplicative function $f$ on
$(\Omega, \mu)$, every $y \ge 16$, and every $2/3 \le q < 1$,
$\mathbb{E}[H_0(y)^q] \le C \, D_q(y)^q$. -/
theorem harper_steinhaus_localEulerEnergy_moment {Ω : Type*} [MeasurableSpace Ω] :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure Ω) (f : ℕ → Ω → ℂ), IsSteinhausRandomMult μ f →
      ∀ ⦃y q : ℝ⦄, 16 ≤ y → 2 / 3 ≤ q → q < 1 →
        ∫ ω, (localEulerEnergy f y 0 ω) ^ q ∂μ ≤ C * (criticalChaosScale q y) ^ q := by
  obtain ⟨C₀, hC₀, hbound⟩ :=
    PaperLib.RandomMultiplicative.harper_puncturedLocalEulerEnergy_moment (Ω := Ω)
  set Y₀ : ℝ := Real.exp (Real.exp 4)
  set M₀ : ℝ := ∏ p ∈ Nat.primesLE ⌊Y₀⌋₊, (1 - 1 / (p : ℝ))⁻¹
  set C : ℝ := max (2 * C₀) (max 1 (M₀ / Real.log 16))
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun μ f hf y q hy hq hq1 ↦ ?_⟩
  have hll_gt1 : 1 < Real.log (Real.log y) := one_lt_log_log_of_sixteen_le hy
  have hq0 : 0 ≤ q := by linarith
  by_cases hbig : 4 < Real.log (Real.log y)
  · let g : ℕ → Ω → ℂ := fun n ω ↦ f n ω * (n : ℂ) ^ Complex.I
    have hg : IsSteinhausRandomMult μ g := isSteinhausRandomMult_mul_cpow_I hf
    have heq : (fun ω ↦ (localEulerEnergy f y 0 ω) ^ q) =
        fun ω ↦ (puncturedLocalEulerEnergy g y 1 ω) ^ q := funext fun ω ↦ by
      rw [localEulerEnergy_zero_eq_shift_one hf (by linarith) ω,
        puncturedLocalEulerEnergy_eq_localEulerEnergy_of_ne_zero g hbig one_ne_zero ω]
    have hN1 : |((1 : ℤ) : ℝ)| ≤ (Real.log (Real.log y)) ^ 2 := by
      rw [Int.cast_one, abs_one]
      nlinarith
    have hmain := hbound μ g hg.isRandomMultiplicative hy hq0 hq1 1 hN1
    have hpow2 : (1 + |((1 : ℤ) : ℝ)|) ^ (q / 4) ≤ 2 := by
      rw [Int.cast_one, abs_one, show (1 : ℝ) + 1 = 2 by norm_num]
      calc (2 : ℝ) ^ (q / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 2 := Real.rpow_one 2
    have hDq_nn : 0 ≤ (criticalChaosScale q y) ^ q :=
      Real.rpow_nonneg (criticalChaosScale_pos hq1
        (lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) hy)).le q
    rw [heq]
    calc ∫ ω, (puncturedLocalEulerEnergy g y 1 ω) ^ q ∂μ
        ≤ C₀ * (criticalChaosScale q y) ^ q * (1 + |((1 : ℤ) : ℝ)|) ^ (q / 4) := hmain
      _ ≤ C₀ * (criticalChaosScale q y) ^ q * 2 :=
          mul_le_mul_of_nonneg_left hpow2 (mul_nonneg hC₀.le hDq_nn)
      _ = (2 * C₀) * (criticalChaosScale q y) ^ q := by ring
      _ ≤ C * (criticalChaosScale q y) ^ q :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hDq_nn
  · push Not at hbig
    have hlogy_pos : 0 < Real.log y := Real.log_pos (by linarith)
    have hlogy_le : Real.log y ≤ Real.exp 4 :=
      (Real.log_le_iff_le_exp hlogy_pos).mp hbig
    have hy_le : y ≤ Y₀ := (Real.log_le_iff_le_exp (by linarith)).mp hlogy_le
    have hY₀_ge1 : 1 ≤ Y₀ := Real.one_le_exp (Real.exp_nonneg 4)
    have hsqrt_le : Real.sqrt (Real.log (Real.log y)) ≤ 2 := by
      calc Real.sqrt (Real.log (Real.log y))
          ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hbig
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hsqrt_pos : 0 < Real.sqrt (Real.log (Real.log y)) :=
      Real.sqrt_pos.mpr (zero_lt_one.trans hll_gt1)
    have hden_pos : 0 < (1 - q) * Real.sqrt (Real.log (Real.log y)) :=
      mul_pos (sub_pos.mpr hq1) hsqrt_pos
    have hden_le : (1 - q) * Real.sqrt (Real.log (Real.log y)) ≤ 1 := by nlinarith
    have hDq_eq : criticalChaosScale q y = 1 := by
      rw [criticalChaosScale_def, min_eq_left]
      exact (one_le_div hden_pos).mpr hden_le
    have hlog16_pos : 0 < Real.log 16 := Real.log_pos (by norm_num)
    have hratio_le : eulerMeanSq μ f y / Real.log y ≤ max 1 (M₀ / Real.log 16) := by
      have hC_le : eulerMeanSq μ f y ≤ M₀ := by
        rw [show M₀ = eulerMeanSq μ f Y₀ from (hf.eulerMeanSq_eq_prod hY₀_ge1).symm]
        exact hf.isRandomMultiplicative.eulerMeanSq_mono (by linarith) hy_le
      have hdiv_le : eulerMeanSq μ f y / Real.log y ≤ M₀ / Real.log 16 :=
        div_le_div₀ (le_trans (hf.isRandomMultiplicative.eulerMeanSq_pos (by linarith)).le hC_le)
          hC_le hlog16_pos (Real.log_le_log (by norm_num) hy)
      exact hdiv_le.trans (le_max_right _ _)
    calc ∫ ω, (localEulerEnergy f y 0 ω) ^ q ∂μ
        ≤ (eulerMeanSq μ f y / Real.log y) ^ q :=
          hf.isRandomMultiplicative.integral_localEulerEnergy_rpow_le (by linarith) hq0 hq1.le 0
      _ ≤ (max 1 (M₀ / Real.log 16)) ^ q :=
          Real.rpow_le_rpow
            (div_nonneg (hf.isRandomMultiplicative.eulerMeanSq_pos (by linarith)).le hlogy_pos.le)
            hratio_le hq0
      _ ≤ (max 1 (M₀ / Real.log 16)) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hq1.le
      _ = max 1 (M₀ / Real.log 16) := Real.rpow_one _
      _ ≤ C := le_max_right _ _
      _ = C * (criticalChaosScale q y) ^ q := by rw [hDq_eq, Real.one_rpow, mul_one]

/-- **Harper's fractional-moment bound for punctured Rademacher local Euler-product energy**
(A. J. Harper, *Forum Math. Pi* 8 (2020), e1, Section 4.4, Key Propositions 3 and 4; derived
from `PaperLib.RandomMultiplicative.harper_puncturedLocalEulerEnergy_moment`):
there exists a constant $C > 0$ such that for every Rademacher random multiplicative function $f$
on $(\Omega, \mu)$, every $y \ge 16$, every $2/3 \le q < 1$, and every $N \in \mathbb{Z}$ with
$|N| \le (\log \log y)^2$,
$\mathbb{E}[H_N^\circ(y)^q] \le C \, D_q(y)^q (1 + |N|)^{q / 4}$. -/
theorem harper_rademacher_puncturedLocalEulerEnergy_moment {Ω : Type*} [MeasurableSpace Ω] :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure Ω) (f : ℕ → Ω → ℂ), IsRademacherRandomMult μ f →
      ∀ ⦃y q : ℝ⦄, 16 ≤ y → 2 / 3 ≤ q → q < 1 → ∀ N : ℤ,
        |(N : ℝ)| ≤ (Real.log (Real.log y)) ^ 2 →
        ∫ ω, (puncturedLocalEulerEnergy f y N ω) ^ q ∂μ ≤
          C * (criticalChaosScale q y) ^ q * (1 + |(N : ℝ)|) ^ (q / 4) := by
  obtain ⟨C, hC, hbound⟩ :=
    PaperLib.RandomMultiplicative.harper_puncturedLocalEulerEnergy_moment (Ω := Ω)
  exact ⟨C, hC, fun μ f hf y q hy hq hq1 N hN ↦
    hbound μ f hf.isRandomMultiplicative hy (by linarith) hq1 N hN⟩

/-- **Harper's almost sure large fluctuations theorem**
(A. J. Harper, *Int. Math. Res. Not. IMRN* 2023, no. 3, 2095–2138, Theorem 1):
for any random multiplicative function $f$ under $\mu$ and any function $V : \mathbb{R} \to
\mathbb{R}$ satisfying $V(x) \to +\infty$ as $x \to +\infty$, almost surely there exist arbitrarily
large $x$ with $\frac{\sqrt{x} (\log \log x)^{1/4}}{V(x)} \le \|M_f(x)\|$. -/
megatheorem harper_almost_sure_large_fluctuations {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : IsRandomMultiplicative μ f)
    {V : ℝ → ℝ} (hV : Tendsto V atTop atTop) :
    ∀ᵐ ω ∂μ, ∀ X : ℝ, ∃ x ≥ X,
      Real.sqrt x * (Real.log (Real.log x)) ^ (1 / 4 : ℝ) / V x ≤ ‖partialSum f x ω‖

/-- **Almost sure unboundedness of $|M_f(x)| / \sqrt{x}$** (Halász's question / Erdős's prediction
in both models, derived from `harper_almost_sure_large_fluctuations` with
$V(x) = (\log \log x)^{1/8}$): almost surely, for every $B, X \in \mathbb{R}$, there exists
$x \ge X$ such that $B \sqrt{x} \le \|M_f(x)\|$. -/
@[megatheorem_corollary]
theorem IsRandomMultiplicative.almost_sure_unbounded_normalized_partialSum
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℂ}
    (hf : IsRandomMultiplicative μ f) :
    ∀ᵐ ω ∂μ, ∀ B X : ℝ, ∃ x ≥ X, B * Real.sqrt x ≤ ‖partialSum f x ω‖ := by
  let V : ℝ → ℝ := fun x ↦ (Real.log (Real.log x)) ^ (1 / 8 : ℝ)
  have hV : Tendsto V atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
      (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  have hdiv : Tendsto (fun x : ℝ ↦ (Real.log (Real.log x)) ^ (1 / 8 : ℝ)) atTop atTop := hV
  filter_upwards [harper_almost_sure_large_fluctuations hf hV] with ω hω B X
  obtain ⟨X₁, hX₁⟩ := (tendsto_atTop.mp hdiv (max B 1)).exists_forall_of_atTop
  set X₀ := max X (max X₁ (Real.exp (Real.exp 1)))
  obtain ⟨x, hx0, hfluc⟩ := hω X₀
  refine ⟨x, (le_max_left X _).trans hx0, ?_⟩
  have hx_ee : Real.exp (Real.exp 1) ≤ x :=
    ((le_max_right X₁ _).trans (le_max_right X _)).trans hx0
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx_ee
  have hlog1 : Real.exp 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx_ee
  have hlog2 : 1 ≤ Real.log (Real.log x) :=
    (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hlog1)).mpr hlog1
  have hll_pos : 0 < Real.log (Real.log x) := lt_of_lt_of_le zero_lt_one hlog2
  have hB_le : B ≤ (Real.log (Real.log x)) ^ (1 / 8 : ℝ) :=
    (le_max_left B 1).trans (hX₁ x (((le_max_left X₁ _).trans (le_max_right X _)).trans hx0))
  have hrat : (Real.log (Real.log x)) ^ (1 / 4 : ℝ) / V x =
      (Real.log (Real.log x)) ^ (1 / 8 : ℝ) := by
    dsimp [V]
    rw [← Real.rpow_sub hll_pos]
    norm_num
  calc B * Real.sqrt x
      ≤ (Real.log (Real.log x)) ^ (1 / 8 : ℝ) * Real.sqrt x :=
        mul_le_mul_of_nonneg_right hB_le (Real.sqrt_nonneg x)
    _ = Real.sqrt x * (Real.log (Real.log x)) ^ (1 / 4 : ℝ) / V x := by
        rw [← hrat, mul_div_assoc, mul_comm]
    _ ≤ ‖partialSum f x ω‖ := hfluc

/-! ### 3. Hypothesis-Sharpness Theorems Under Standard Lean Axioms -/

private lemma log_succ_le_sum_Icc_inv (N : ℕ) :
    Real.log ((N : ℝ) + 1) ≤ ∑ d ∈ Finset.Icc 1 N, ((d : ℝ)⁻¹) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : N + 1 ∉ Finset.Icc 1 N := by simp [Finset.mem_Icc]
    rw [hIcc, Finset.sum_insert hnot]
    have hpos1 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (N : ℝ) + 2 := by positivity
    have hstep : Real.log ((N : ℝ) + 2) - Real.log ((N : ℝ) + 1) ≤ ((N + 1 : ℕ) : ℝ)⁻¹ := by
      rw [← Real.log_div hpos2.ne' hpos1.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)).trans ?_
      push_cast
      have hdiff : ((N : ℝ) + 2) / ((N : ℝ) + 1) - 1 = ((N : ℝ) + 1)⁻¹ := by
        field_simp [hpos1.ne']; ring
      exact hdiff.le
    push_cast at hstep ⊢
    rw [show (N : ℝ) + 1 + 1 = (N : ℝ) + 2 by ring]
    linarith

/-- **Sharpness at $q = 1$ (lower bound $\mathbb{E}[H_0(y)] > 1$):** for every Steinhaus random
multiplicative function $f$ and every $y > 1$, $\mathbb{E}[H_0(y)] > 1$. -/
theorem IsSteinhausRandomMult.one_lt_integral_localEulerEnergy {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : IsSteinhausRandomMult μ f) {y : ℝ} (hy : 1 < y) :
    1 < ∫ ω, localEulerEnergy f y 0 ω ∂μ := by
  rw [hf.isRandomMultiplicative.integral_localEulerEnergy_eq hy 0, one_lt_div (Real.log_pos hy),
    hf.eulerMeanSq_eq_prod hy.le]
  have hsmooth_eq : Nat.smoothUpToReal y y = Finset.Icc 1 ⌊y⌋₊ := by
    ext d
    simp only [Nat.mem_smoothUpToReal, Finset.mem_Icc, and_iff_left_iff_imp]
    rintro ⟨hd1, hdy⟩ p hp
    have hpd : p ≤ d := Nat.le_of_dvd hd1 (Nat.dvd_of_mem_primeFactors hp)
    exact (Nat.cast_le.mpr (hpd.trans hdy)).trans (Nat.floor_le (by linarith))
  have hprod := Nat.sum_smoothUpToReal_rpow_neg_le_prod (X := y) (z := y) (σ := 1)
    (by linarith) zero_lt_one
  have hsum_congr : (∑ d ∈ Nat.smoothUpToReal y y, (d : ℝ) ^ (-(1 : ℝ))) =
      ∑ d ∈ Finset.Icc 1 ⌊y⌋₊, (d : ℝ)⁻¹ := by
    rw [hsmooth_eq]
    exact Finset.sum_congr rfl fun d _ ↦ Real.rpow_neg_one (d : ℝ)
  have hprod_congr : (∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ) ^ (-(1 : ℝ)))⁻¹) =
      ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - 1 / (p : ℝ))⁻¹ :=
    Finset.prod_congr rfl fun p _ ↦ by rw [Real.rpow_neg_one, one_div]
  rw [hsum_congr, hprod_congr] at hprod
  have hlog_lt : Real.log y < Real.log ((⌊y⌋₊ : ℝ) + 1) :=
    Real.log_lt_log (zero_lt_one.trans hy) (Nat.lt_floor_add_one y)
  exact hlog_lt.trans_le ((log_succ_le_sum_Icc_inv ⌊y⌋₊).trans hprod)

/-- **Failure of $(\log \log y)^{-1/2}$ decay at the $q = 1$ endpoint:** for any Steinhaus random
multiplicative function $f$, there is no constant $C > 0$ such that
$\mathbb{E}[H_0(y)] \le C (\log \log y)^{-1/2}$ for all $y \ge 16$. -/
theorem IsSteinhausRandomMult.not_exists_const_first_moment_decay {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : IsSteinhausRandomMult μ f) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 16 ≤ y →
      ∫ ω, localEulerEnergy f y 0 ω ∂μ ≤ C * (Real.log (Real.log y)) ^ (-(1 / 2 : ℝ)) := by
  rintro ⟨C, hC, hbound⟩
  set y := Real.exp (Real.exp ((C + 1) ^ 2 + 4))
  have hll_ge : (C + 1) ^ 2 + 4 ≤ Real.log (Real.log y) := by
    dsimp [y]
    rw [Real.log_exp, Real.log_exp]
  have hy16 : 16 ≤ y := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h16 : (16 : ℝ) ≤ Real.exp 4 := by
      have hp := pow_le_pow_left₀ (zero_le_two : (0 : ℝ) ≤ 2) h2 4
      rw [← Real.exp_natCast_mul] at hp
      norm_num at hp
      exact hp
    have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    exact (h16.trans (Real.exp_le_exp.mpr h4)).trans
      (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (by nlinarith)))
  have hgt1 := hf.one_lt_integral_localEulerEnergy (by linarith : 1 < y)
  have hub := hbound y hy16
  have hll_gt : (C + 1) ^ 2 < Real.log (Real.log y) := by nlinarith
  have hpow_lt : (Real.log (Real.log y)) ^ (-(1 / 2 : ℝ)) < (C + 1)⁻¹ := by
    have hC1_pos : 0 < C + 1 := by linarith
    have heq : ((C + 1) ^ 2) ^ (-(1 / 2 : ℝ)) = (C + 1)⁻¹ := by
      rw [← Real.rpow_natCast (C + 1) 2, ← Real.rpow_mul hC1_pos.le]
      norm_num
      exact Real.rpow_neg_one (C + 1)
    rw [← heq]
    exact Real.rpow_lt_rpow_of_neg (by positivity) hll_gt (by norm_num)
  have hprod_lt : C * (Real.log (Real.log y)) ^ (-(1 / 2 : ℝ)) < 1 := by
    calc C * (Real.log (Real.log y)) ^ (-(1 / 2 : ℝ))
        < C * (C + 1)⁻¹ := mul_lt_mul_of_pos_left hpow_lt hC
      _ < (C + 1) * (C + 1)⁻¹ := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  linarith

/-- **Sharpness of $V(x) \to +\infty$ in `harper_almost_sure_large_fluctuations`:** for the positive
function $V(x) = (2 \sqrt{x})^{-1}$ (which violates $V(x) \to +\infty$), every $\omega \in \Omega$
and every $x \ge e^e$ satisfies $\|M_f(x)(\omega)\| < \frac{\sqrt{x} (\log \log x)^{1/4}}{V(x)}$. -/
theorem IsRandomMultiplicative.not_large_fluctuations_inv_two_sqrt {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {f : ℕ → Ω → ℂ} (hf : IsRandomMultiplicative μ f) (ω : Ω) :
    ¬ ∃ x ≥ Real.exp (Real.exp 1),
      Real.sqrt x * (Real.log (Real.log x)) ^ (1 / 4 : ℝ) / ((2 * Real.sqrt x)⁻¹) ≤
        ‖partialSum f x ω‖ := by
  rintro ⟨x, hx, hle⟩
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlog1 : Real.exp 1 ≤ Real.log x := (Real.le_log_iff_exp_le hx_pos).mpr hx
  have hlog2 : 1 ≤ Real.log (Real.log x) :=
    (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) hlog1)).mpr hlog1
  have hrpow1 : 1 ≤ (Real.log (Real.log x)) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow hlog2 (by norm_num)
  have hps_le : ‖partialSum f x ω‖ ≤ x := by
    rw [partialSum_def]
    calc ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n ω‖
        ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖f n ω‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ hf.norm_le_one n ω
      _ = (⌊x⌋₊ : ℝ) := by simp [Nat.card_Icc]
      _ ≤ x := Nat.floor_le hx_pos.le
  have hlhs_gt : x <
      Real.sqrt x * (Real.log (Real.log x)) ^ (1 / 4 : ℝ) / ((2 * Real.sqrt x)⁻¹) := by
    rw [div_inv_eq_mul]
    have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx_pos.le
    calc x < 2 * x := by linarith
      _ ≤ 2 * x * (Real.log (Real.log x)) ^ (1 / 4 : ℝ) :=
          le_mul_of_one_le_right (by positivity) hrpow1
      _ = Real.sqrt x * (Real.log (Real.log x)) ^ (1 / 4 : ℝ) * (2 * Real.sqrt x) := by
          linear_combination -2 * (Real.log (Real.log x)) ^ (1 / 4 : ℝ) * hsq
  linarith

/-- Unconditional $q = 0$ base case of
`PaperLib.RandomMultiplicative.harper_puncturedLocalEulerEnergy_moment` under standard Lean
axioms. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℂ}
    (hf : IsRandomMultiplicative μ f) (y : ℝ) (N : ℤ) :
    ∫ ω, (puncturedLocalEulerEnergy f y N ω) ^ (0 : ℝ) ∂μ ≤
      1 * (criticalChaosScale 0 y) ^ (0 : ℝ) * (1 + |(N : ℝ)|) ^ ((0 : ℝ) / 4) := by
  have := hf.isProbabilityMeasure
  simp

/-- Unconditional sharpness of $q < 1$ in
`PaperLib.RandomMultiplicative.harper_puncturedLocalEulerEnergy_moment` at $N = 1$ under standard
Lean axioms: for any Steinhaus random multiplicative function $f$, no constant $C > 0$ bounds
$\mathbb{E}[H_1^\circ(y)] \le C (\log \log y)^{-1/2} (1 + |1|)^{1/4}$ for all $y \ge 16$. -/
example {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℂ}
    (hf : IsSteinhausRandomMult μ f) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 16 ≤ y →
      ∫ ω, puncturedLocalEulerEnergy f y 1 ω ∂μ ≤
        C * (Real.log (Real.log y)) ^ (-(1 / 2 : ℝ)) * (1 + |((1 : ℤ) : ℝ)|) ^ (1 / 4 : ℝ) := by
  rintro ⟨C, hC, hbound⟩
  have h16_4 : ∀ y : ℝ, Real.exp (Real.exp 4) < y →
      ∫ ω, puncturedLocalEulerEnergy f y 1 ω ∂μ = ∫ ω, localEulerEnergy f y 0 ω ∂μ := by
    intro y hy
    have hll4 : 4 < Real.log (Real.log y) := by
      have hy_pos : 0 < y := (Real.exp_pos _).trans hy
      have hlog1 : Real.exp 4 < Real.log y := (Real.lt_log_iff_exp_lt hy_pos).mpr hy
      exact (Real.lt_log_iff_exp_lt ((Real.exp_pos 4).trans hlog1)).mpr hlog1
    have hcongr : puncturedLocalEulerEnergy f y 1 = localEulerEnergy f y 1 :=
      funext fun ω ↦ puncturedLocalEulerEnergy_eq_localEulerEnergy_of_ne_zero f hll4 one_ne_zero ω
    rw [hcongr, hf.isRandomMultiplicative.integral_localEulerEnergy_eq
        (lt_of_le_of_lt (Real.one_le_exp (Real.exp_nonneg 4)) hy) 1,
      hf.isRandomMultiplicative.integral_localEulerEnergy_eq
        (lt_of_le_of_lt (Real.one_le_exp (Real.exp_nonneg 4)) hy) 0]
  set C' : ℝ := C * (1 + |((1 : ℤ) : ℝ)|) ^ (1 / 4 : ℝ)
  have hC' : 0 < C' := by
    have hpos : (0 : ℝ) < 1 + |((1 : ℤ) : ℝ)| := by positivity
    exact mul_pos hC (Real.rpow_pos_of_pos hpos _)
  set y := Real.exp (Real.exp ((C' + 1) ^ 2 + 4))
  have hy_gt : Real.exp (Real.exp 4) < y :=
    Real.exp_lt_exp.mpr (Real.exp_lt_exp.mpr (by nlinarith))
  have hy16 : 16 ≤ y := by
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h16 : (16 : ℝ) ≤ Real.exp 4 := by
      have hp := pow_le_pow_left₀ (zero_le_two : (0 : ℝ) ≤ 2) h2 4
      rw [← Real.exp_natCast_mul] at hp
      norm_num at hp
      exact hp
    have h4 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
    exact (h16.trans (Real.exp_le_exp.mpr h4)).trans hy_gt.le
  have hgt1 := hf.one_lt_integral_localEulerEnergy (by linarith : 1 < y)
  have hub := hbound y hy16
  rw [h16_4 y hy_gt] at hub
  have hll_gt : (C' + 1) ^ 2 < Real.log (Real.log y) := by
    dsimp [y]; rw [Real.log_exp, Real.log_exp]; nlinarith
  have hpow_lt : (Real.log (Real.log y)) ^ (-(1 / 2 : ℝ)) < (C' + 1)⁻¹ := by
    have hC1_pos : 0 < C' + 1 := by linarith
    have heq : ((C' + 1) ^ 2) ^ (-(1 / 2 : ℝ)) = (C' + 1)⁻¹ := by
      rw [← Real.rpow_natCast (C' + 1) 2, ← Real.rpow_mul hC1_pos.le]
      norm_num
      exact Real.rpow_neg_one (C' + 1)
    rw [← heq]
    exact Real.rpow_lt_rpow_of_neg (by positivity) hll_gt (by norm_num)
  have hprod_lt : C' * (Real.log (Real.log y)) ^ (-(1 / 2 : ℝ)) < 1 := by
    calc C' * (Real.log (Real.log y)) ^ (-(1 / 2 : ℝ))
        < C' * (C' + 1)⁻¹ := mul_lt_mul_of_pos_left hpow_lt hC'
      _ < (C' + 1) * (C' + 1)⁻¹ := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have hrhs_eq : C * (Real.log (Real.log y)) ^ (-(1 / 2 : ℝ)) *
      (1 + |((1 : ℤ) : ℝ)|) ^ (1 / 4 : ℝ) = C' * (Real.log (Real.log y)) ^ (-(1 / 2 : ℝ)) := by
    dsimp [C']; ring
  linarith

end RandomMultiplicative

end

end
