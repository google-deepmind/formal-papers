/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Bernoulli.FullyDegenerate
public import PaperLib.NumberTheory.BernoulliPolynomial.DegenerateEuler
public import PaperLib.NumberTheory.Padics.DegenerateExp
public import PaperLib.NumberTheory.Padics.FermionicDistribution
public import PaperLib.NumberTheory.Padics.VolkenbornIntegral
public import Mathlib.NumberTheory.Padics.Complex

import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# $p$-adic Degenerate Moments and Ultrametric Generating Functions

For any prime $p$ and ultrametric normed field extension $K / \mathbb{Q}_p$ (such as
$\mathbb{Q}_p$ and $\mathbb{C}_p$), this module establishes sharp ultrametric convergence radii
and closed-form evaluations for the generating series of fully degenerate Bernoulli numbers
$\beta_{n, \lambda}$ and Carlitz degenerate Euler numbers $\mathcal{E}_{n, \lambda}$, their
Volkenborn and fermionic $p$-adic integral representations as moments of $(x)_{n, \lambda}$ and
$e_\lambda^x(t)$, classical $\lambda = 0$ specializations, and the limit
$\lim_{\lambda \to 0} \mathcal{E}_{n, \lambda} = E_n(0)$. All results use standard Lean axioms.

## Main declarations
* `PaperLib.Bernoulli.degenerateEulerNumber_eq_aeval`,
  `PaperLib.Bernoulli.continuous_degenerateEulerNumber`,
  `PaperLib.Bernoulli.tendsto_degenerateEulerNumber_zero`.
* `PaperLib.Padic.isBoundedPadic_fullyDegBernoulli`,
  `PaperLib.Padic.exists_isBoundedPadic_fullyDegBernoulli`,
  `PaperLib.Padic.isBoundedPadic_degenerateEuler_zero`,
  `PaperLib.Padic.exists_isBoundedPadic_degenerateEuler`,
  `PaperLib.Padic.ultrametricEval_fullyDegBernoulli`,
  `PaperLib.Padic.ultrametricEval_degenerateEuler_zero`,
  `PaperLib.Padic.ultrametricEval_bernoulliPowerSeries`,
  `PaperLib.Padic.ultrametricEval_degenerateEuler_zero_left`.
* `PaperLib.PadicInt.volkenbornIntegral_degenerateExp`,
  `PaperLib.PadicInt.volkenbornIntegral_degenerateExp_eq_tsum`,
  `PaperLib.PadicInt.tsum_fullyDegBernoulli_div_factorial`,
  `PaperLib.PadicInt.volkenbornIntegral_degenerateDescFactorial`,
  `PaperLib.PadicInt.fermionicIntegral_degenerateExp`,
  `PaperLib.PadicInt.fermionicIntegral_degenerateExp_eq_tsum`,
  `PaperLib.PadicInt.tsum_degenerateEulerNumber_div_factorial`,
  `PaperLib.PadicInt.fermionicIntegral_degenerateDescFactorial`,
  `PaperLib.PadicInt.volkenbornIntegral_exp_mul`,
  `PaperLib.PadicInt.volkenbornIntegral_exp_mul_eq_tsum`,
  `PaperLib.PadicInt.fermionicIntegral_exp_mul`,
  `PaperLib.PadicInt.fermionicIntegral_exp_mul_eq_tsum`.

## References

* Taekyun Kim, Dae San Kim, Hye Kyung Kim, *Some identities on degenerate hyperbolic functions
  arising from $p$-adic integrals on $\mathbb{Z}_p$*, arXiv:2303.02295 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Topology Finset
open scoped Nat Polynomial PowerSeries

namespace PaperLib

section PrivateHelpers
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [hK : NormedAlgebra ℚ_[p] K] [CompleteSpace K]

private lemma norm_degLog_eq_and_lt {lam t : K}
    (ht : max 1 ‖lam‖ * ‖t‖ < _root_.Padic.expRadius p) :
    ‖_root_.Padic.degLog lam t‖ = ‖t‖ ∧
      ‖_root_.Padic.degLog lam t‖ < _root_.Padic.expRadius p := by
  have hlt : ‖lam * t‖ < _root_.Padic.expRadius p := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (le_max_right 1 ‖lam‖) (norm_nonneg t)).trans_lt ht
  have ht_lt : ‖t‖ < _root_.Padic.expRadius p := by
    simpa only [one_mul] using
      (mul_le_mul_of_nonneg_right (le_max_left 1 ‖lam‖) (norm_nonneg t)).trans_lt ht
  exact ⟨_root_.Padic.norm_degLog_eq hlt, by rwa [_root_.Padic.norm_degLog_eq hlt]⟩

private lemma degenerateExp_one_sub_one_ne_zero {lam t : K} (ht0 : t ≠ 0)
    (ht : max 1 ‖lam‖ * ‖t‖ < _root_.Padic.expRadius p) :
    _root_.Padic.degenerateExp lam 1 t - 1 ≠ 0 := by
  obtain ⟨heq, hlt⟩ := norm_degLog_eq_and_lt (p := p) ht
  rw [_root_.Padic.degenerateExp_eq_exp_mul_degLog (p := p) (by rwa [norm_one]), one_mul]
  refine norm_ne_zero_iff.mp ?_
  rw [_root_.Padic.norm_exp_sub_one_eq (p := p) hlt, heq]; exact norm_ne_zero_iff.mpr ht0

private lemma degenerateExp_one_add_one_ne_zero (hp2 : p ≠ 2) {lam t : K}
    (ht : max 1 ‖lam‖ * ‖t‖ < _root_.Padic.expRadius p) :
    _root_.Padic.degenerateExp lam 1 t + 1 ≠ 0 := by
  have hdeg_lt := (norm_degLog_eq_and_lt (p := p) ht).2
  have h2 : ‖(2 : K)‖ = 1 := _root_.PadicInt.norm_two_eq_one_of_ne_two (p := p) (K := K) hp2
  have hsub : ‖_root_.Padic.exp (_root_.Padic.degLog lam t) + 1 - 2‖ < ‖(2 : K)‖ := by
    rw [show _root_.Padic.exp (_root_.Padic.degLog lam t) + 1 - 2 =
        _root_.Padic.exp (_root_.Padic.degLog lam t) - 1 by ring,
      _root_.Padic.norm_exp_sub_one_eq hdeg_lt, h2]
    exact hdeg_lt.trans _root_.Padic.expRadius_lt_one
  rw [_root_.Padic.degenerateExp_eq_exp_mul_degLog (p := p) (by rwa [norm_one]), one_mul]
  refine norm_ne_zero_iff.mp ?_
  rw [show _root_.Padic.exp (_root_.Padic.degLog lam t) + 1 =
      (2 : K) + (_root_.Padic.exp (_root_.Padic.degLog lam t) + 1 - 2) by ring,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hsub.ne', max_eq_left hsub.le, h2]
  exact one_ne_zero

include hK in
private lemma coeff_eq_of_tsum_eq_near_zero {r : ℝ} (hr : 0 < r) {a b : ℕ → K}
    (ha : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖a k‖ * r ^ k ≤ C)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖b k‖ * r ^ k ≤ C)
    (heq : ∀ t : K, t ≠ 0 → ‖t‖ < r → ∑' k : ℕ, a k * t ^ k = ∑' k : ℕ, b k * t ^ k)
    (n : ℕ) : a n = b n := by
  let s : ℕ → K := fun m ↦ algebraMap ℚ_[p] K ((p : ℚ_[p]) ^ m)
  have hsn : ∀ m, ‖s m‖ = (p : ℝ)⁻¹ ^ m := fun m ↦ by
    simp only [s, norm_algebraMap', norm_pow, _root_.Padic.norm_p]
  have hs0 : Tendsto s atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr (by
    simp_rw [hsn]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)))
  have hs_ne : ∀ m, s m ≠ 0 := fun m ↦ norm_ne_zero_iff.mp (by
    rw [hsn]; exact pow_ne_zero m (inv_ne_zero (by exact_mod_cast hp.out.ne_zero)))
  refine _root_.PowerSeries.coeff_eq_of_tsum_eq_eventually hr ha hb hs0 hs_ne ?_ n
  filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp hs0).eventually (Iio_mem_nhds hr)]
    with m hm using heq (s m) (hs_ne m) hm
end PrivateHelpers

/-! ### 1. Polynomiality and Classical Limit of Degenerate Euler Numbers -/
namespace Bernoulli
/-- Specialization identity for `_root_.Bernoulli.degenerateEulerNumber` via `Polynomial.aeval`.
-/
theorem degenerateEulerNumber_eq_aeval {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) :
    _root_.Bernoulli.degenerateEulerNumber lam n =
      Polynomial.aeval lam (_root_.Bernoulli.degenerateEulerNumber (Polynomial.X : ℚ[X]) n) := by
  simpa only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X] using
    (_root_.Bernoulli.map_degenerateEulerNumber (Polynomial.aeval lam).toRingHom
      (Polynomial.X : ℚ[X]) n).symm

/-- Continuity of $\lambda \mapsto \mathcal{E}_{n, \lambda}$ in any topological $\mathbb{Q}$-algebra
$K$. -/
theorem continuous_degenerateEulerNumber {K : Type*} [CommRing K] [TopologicalSpace K]
    [IsTopologicalRing K] [Algebra ℚ K] (n : ℕ) :
    Continuous (fun lam : K ↦ _root_.Bernoulli.degenerateEulerNumber lam n) := by
  rw [show (fun lam : K ↦ _root_.Bernoulli.degenerateEulerNumber lam n) =
      fun lam : K ↦
        Polynomial.aeval lam (_root_.Bernoulli.degenerateEulerNumber (Polynomial.X : ℚ[X]) n)
    from funext fun lam ↦ degenerateEulerNumber_eq_aeval lam n]
  exact Polynomial.continuous_aeval _

/-- Classical limit $\lim_{\lambda \to 0} \mathcal{E}_{n, \lambda} = E_n(0)$. -/
theorem tendsto_degenerateEulerNumber_zero {K : Type*} [CommRing K] [TopologicalSpace K]
    [IsTopologicalRing K] [Algebra ℚ K] (n : ℕ) :
    Tendsto (fun lam : K ↦ _root_.Bernoulli.degenerateEulerNumber lam n)
      (𝓝 (0 : K)) (𝓝 (algebraMap ℚ K ((Polynomial.euler n).eval 0))) := by
  have h0 : _root_.Bernoulli.degenerateEulerNumber (0 : K) n =
      algebraMap ℚ K ((Polynomial.euler n).eval 0) := by
    rw [_root_.Bernoulli.degenerateEulerNumber_zero_left, Polynomial.aeval_def,
      Polynomial.eval₂_at_zero, Polynomial.coeff_zero_eq_eval_zero]
  simpa only [h0] using (continuous_degenerateEulerNumber (K := K) n).tendsto 0
end Bernoulli

/-! ### 2. Sharp Ultrametric Convergence and Evaluations -/

namespace Padic

section BoundedSeries
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [hK : NormedAlgebra ℚ_[p] K]

include hK in
private lemma norm_degenerateDescFactorial_one_le (lam : K) (k : ℕ) :
    ‖degenerateDescFactorial lam (1 : K) (k + 1)‖ ≤ (max 1 ‖lam‖) ^ k := by
  rw [degenerateDescFactorial_def, Finset.prod_range_succ', Nat.cast_zero, zero_mul, sub_zero,
    mul_one, norm_prod, show (max 1 ‖lam‖) ^ k = ∏ _ ∈ Finset.range k, max 1 ‖lam‖ by simp]
  refine Finset.induction_on (Finset.range k) (by simp) fun a s ha ih ↦ ?_
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  refine mul_le_mul ?_ ih (by positivity) (le_trans zero_le_one (le_max_left 1 ‖lam‖))
  have hj : ‖((a + 1 : ℕ) : K)‖ ≤ 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap']
    exact _root_.PadicInt.norm_le_one (((a + 1 : ℕ) : ℤ_[p]))
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
    (by simpa only [norm_one] using le_max_left (1 : ℝ) ‖lam‖)
    (by rw [norm_neg, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg lam) hj).trans (le_max_right 1 ‖lam‖)))

/-- Sharp convergence radius for `PaperLib.PowerSeries.fullyDegBernoulli K lam` for all
`lam : K`. -/
theorem isBoundedPadic_fullyDegBernoulli [Algebra ℚ K] {lam : K} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r * max 1 ‖lam‖ ≤ _root_.Padic.expRadius p) :
    _root_.PowerSeries.IsBoundedPadic r (PaperLib.PowerSeries.fullyDegBernoulli K lam) := by
  have hdom : ∀ k : ℕ, 1 ≤ k →
      ‖_root_.PowerSeries.coeff k (PaperLib.PowerSeries.degExpSubOneDivX K lam)‖ * r ^ k ≤
        ‖((1 : Kˣ) : K)‖ := by
    intro k hk
    rw [Units.val_one, norm_one, PaperLib.PowerSeries.coeff_degExpSubOneDivX,
      _root_.PowerSeries.coeff_degExp, Algebra.smul_def, map_inv₀, map_natCast, norm_mul]
    calc ‖(((k + 1).factorial : K)⁻¹)‖ * ‖degenerateDescFactorial lam (1 : K) (k + 1)‖ * r ^ k
        ≤ ‖(((k + 1).factorial : K)⁻¹)‖ * (max 1 ‖lam‖) ^ k * r ^ k := by
          gcongr; exact norm_degenerateDescFactorial_one_le (p := p) lam k
      _ = ‖(((k + 1).factorial : K)⁻¹)‖ * (r * max 1 ‖lam‖) ^ k := by rw [mul_pow]; ring
      _ ≤ ‖(((k + 1).factorial : K)⁻¹)‖ * _root_.Padic.expRadius p ^ k := by gcongr
      _ ≤ 1 := by
          simpa only [Nat.add_sub_cancel] using
            _root_.Padic.norm_inv_natCast_factorial_mul_expRadius_pow_sub_one_le_one
              (p := p) (K := K) (by omega : 1 ≤ k + 1)
  have hlog : _root_.PowerSeries.IsBoundedPadic r (PaperLib.PowerSeries.degLogDivX K lam) :=
    ⟨1, zero_le_one, fun n ↦ by
      rw [PaperLib.PowerSeries.coeff_degLogDivX, _root_.PowerSeries.coeff_degLog_succ, map_div₀,
        map_one, map_add, map_natCast, map_one, one_div, norm_mul, norm_pow, norm_neg,
        show (n : K) + 1 = ((n + 1 : ℕ) : K) by push_cast; rfl,
        show ‖lam‖ ^ n * ‖(((n + 1 : ℕ) : K)⁻¹)‖ * r ^ n =
          ‖(((n + 1 : ℕ) : K)⁻¹)‖ * (r * ‖lam‖) ^ n by rw [mul_pow]; ring]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hr0 (norm_nonneg lam))
        ((mul_le_mul_of_nonneg_left (le_max_right 1 ‖lam‖) hr0).trans hr) n) (norm_nonneg _)).trans
        (_root_.Padic.norm_inv_natCast_mul_expRadius_pow_le_one (p := p) (K := K) n)⟩
  rw [PaperLib.PowerSeries.fullyDegBernoulli_def]
  exact hlog.mul hr0 (_root_.PowerSeries.IsBoundedPadic.invOfUnit hr0 1 hdom)

/-- Existence of a positive convergence radius `r ≤ _root_.Padic.expRadius p` for
`PaperLib.PowerSeries.fullyDegBernoulli K lam`. -/
theorem exists_isBoundedPadic_fullyDegBernoulli [Algebra ℚ K] (lam : K) :
    ∃ r : ℝ, 0 < r ∧ r ≤ _root_.Padic.expRadius p ∧
      _root_.PowerSeries.IsBoundedPadic r (PaperLib.PowerSeries.fullyDegBernoulli K lam) :=
  have hM : (0 : ℝ) < max 1 ‖lam‖ := zero_lt_one.trans_le (le_max_left _ _)
  ⟨_root_.Padic.expRadius p / max 1 ‖lam‖, div_pos _root_.Padic.expRadius_pos hM,
    div_le_self _root_.Padic.expRadius_pos.le (le_max_left _ _),
    isBoundedPadic_fullyDegBernoulli (div_nonneg _root_.Padic.expRadius_pos.le hM.le)
      (by rw [div_mul_cancel₀ _ hM.ne'])⟩

/-- Sharp convergence radius for `_root_.PowerSeries.degenerateEulerPoly lam 0` when `p ≠ 2`, for
all `lam : K`. -/
theorem isBoundedPadic_degenerateEuler_zero [Algebra ℚ K] (hp2 : p ≠ 2) {lam : K}
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r * max 1 ‖lam‖ ≤ _root_.Padic.expRadius p) :
    _root_.PowerSeries.IsBoundedPadic r (_root_.PowerSeries.degenerateEulerPoly lam (0 : K)) := by
  rw [_root_.PowerSeries.degenerateEulerPoly_def, _root_.PowerSeries.degExp_zero_right, mul_one]
  refine _root_.PowerSeries.IsBoundedPadic.invOfUnit hr0 1 fun k hk ↦ ?_
  have h2 : ‖(2 : K)‖ = 1 := _root_.PadicInt.norm_two_eq_one_of_ne_two (p := p) (K := K) hp2
  rw [Units.val_one, norm_one, _root_.PowerSeries.coeff_smul, map_add,
    _root_.PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h ↦ by omega), add_zero,
    _root_.PowerSeries.coeff_degExp, Algebra.smul_def, Algebra.smul_def, one_div, map_inv₀,
    map_ofNat, map_inv₀, map_natCast, norm_mul, norm_mul, norm_inv, h2, inv_one, one_mul]
  calc ‖((k.factorial : K)⁻¹)‖ * ‖degenerateDescFactorial lam (1 : K) k‖ * r ^ k
      ≤ ‖((k.factorial : K)⁻¹)‖ * (max 1 ‖lam‖) ^ k * r ^ k := by
        gcongr
        simpa only [norm_one] using _root_.Padic.norm_degenerateDescFactorial_le lam (1 : K) k
    _ = ‖((k.factorial : K)⁻¹)‖ * (r * max 1 ‖lam‖) ^ k := by rw [mul_pow]; ring
    _ ≤ ‖((k.factorial : K)⁻¹)‖ * _root_.Padic.expRadius p ^ k := by gcongr
    _ ≤ 1 := _root_.Padic.norm_inv_natCast_factorial_mul_expRadius_pow_le_one (p := p) (K := K) k

/-- Existence of a positive convergence radius `r ≤ _root_.Padic.expRadius p` for
`_root_.PowerSeries.degenerateEulerPoly lam 0`. -/
theorem exists_isBoundedPadic_degenerateEuler [Algebra ℚ K] (lam : K) :
    ∃ r : ℝ, 0 < r ∧ r ≤ _root_.Padic.expRadius p ∧
      _root_.PowerSeries.IsBoundedPadic r
        (_root_.PowerSeries.degenerateEulerPoly lam (0 : K)) := by
  have hM : (0 : ℝ) < max 1 ‖lam‖ := zero_lt_one.trans_le (le_max_left _ _)
  set r₀ := _root_.Padic.expRadius p / max 1 ‖lam‖
  have hr₀ : 0 < r₀ := div_pos _root_.Padic.expRadius_pos hM
  have hhalf : _root_.PowerSeries.IsBoundedPadic r₀
      ((1 / 2 : ℚ) • (_root_.PowerSeries.degExp lam (1 : K) + 1)) := by
    have hdeg := _root_.Padic.isBoundedPadic_degExp (p := p) (K := K) (lam := lam) (x := (1 : K))
      hr₀.le (by rw [norm_one, mul_div_cancel₀ _ hM.ne'])
    rw [show ((1 / 2 : ℚ) • (_root_.PowerSeries.degExp lam (1 : K) + 1)) =
        (algebraMap ℚ K (1 / 2 : ℚ)) • (_root_.PowerSeries.degExp lam (1 : K) + 1) from
      _root_.PowerSeries.ext fun k ↦ by
        rw [_root_.PowerSeries.coeff_smul, _root_.PowerSeries.coeff_smul, Algebra.smul_def,
          smul_eq_mul]]
    exact (hdeg.add hr₀.le (_root_.PowerSeries.IsBoundedPadic.one r₀)).smul hr₀.le _
  obtain ⟨r', hr', hr'le, hinv⟩ := hhalf.exists_invOfUnit hr₀ 1
  refine ⟨r', hr', hr'le.trans (div_le_self _root_.Padic.expRadius_pos.le (le_max_left _ _)), ?_⟩
  rwa [_root_.PowerSeries.degenerateEulerPoly_def, _root_.PowerSeries.degExp_zero_right, mul_one]
end BoundedSeries

section UltrametricEval
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Ultrametric evaluation of `PaperLib.PowerSeries.fullyDegBernoulli K lam` for all `lam : K`
and `0 < ‖t‖`, `max 1 ‖lam‖ * ‖t‖ < _root_.Padic.expRadius p`. -/
theorem ultrametricEval_fullyDegBernoulli [Algebra ℚ K] {lam t : K} (ht0 : t ≠ 0)
    (ht : max 1 ‖lam‖ * ‖t‖ < _root_.Padic.expRadius p) :
    _root_.PowerSeries.ultrametricEval (PaperLib.PowerSeries.fullyDegBernoulli K lam) t =
      _root_.Padic.degLog lam t / (_root_.Padic.degenerateExp lam 1 t - 1) := by
  have hM : (0 : ℝ) < max 1 ‖lam‖ := zero_lt_one.trans_le (le_max_left _ _)
  set r := _root_.Padic.expRadius p / max 1 ‖lam‖
  have hr0 : 0 ≤ r := div_nonneg _root_.Padic.expRadius_pos.le hM.le
  have hrM : r * max 1 ‖lam‖ = _root_.Padic.expRadius p := div_mul_cancel₀ _ hM.ne'
  have ht_r : ‖t‖ < r := (lt_div_iff₀ hM).mpr (by rwa [mul_comm])
  have hdeg := _root_.Padic.isBoundedPadic_degExp (p := p) (K := K) (lam := lam) (x := (1 : K))
    hr0 (by rw [norm_one, mul_comm]; exact hrM.le)
  have hmul := _root_.PowerSeries.ultrametricEval_mul
    (hdeg.sub hr0 (_root_.PowerSeries.IsBoundedPadic.one r))
    (isBoundedPadic_fullyDegBernoulli hr0 hrM.le) ht_r
  rw [PaperLib.PowerSeries.degExp_sub_one_mul_fullyDegBernoulli lam,
    _root_.PowerSeries.ultrametricEval_sub hdeg (_root_.PowerSeries.IsBoundedPadic.one r) ht_r,
    _root_.PowerSeries.ultrametricEval_one, ← _root_.Padic.degenerateExp_eq_ultrametricEval,
    ← _root_.Padic.degLog_eq_ultrametricEval] at hmul
  exact eq_div_of_mul_eq (degenerateExp_one_sub_one_ne_zero (p := p) ht0 ht)
    ((mul_comm _ _).trans hmul.symm)

/-- Ultrametric evaluation of `_root_.PowerSeries.degenerateEulerPoly lam 0` for odd `p` and all
`lam : K` with `max 1 ‖lam‖ * ‖t‖ < _root_.Padic.expRadius p`. -/
theorem ultrametricEval_degenerateEuler_zero [Algebra ℚ K] (hp2 : p ≠ 2) {lam t : K}
    (ht : max 1 ‖lam‖ * ‖t‖ < _root_.Padic.expRadius p) :
    _root_.PowerSeries.ultrametricEval (_root_.PowerSeries.degenerateEulerPoly lam (0 : K)) t =
      2 / (_root_.Padic.degenerateExp lam 1 t + 1) := by
  have hM : (0 : ℝ) < max 1 ‖lam‖ := zero_lt_one.trans_le (le_max_left _ _)
  set r := _root_.Padic.expRadius p / max 1 ‖lam‖
  have hr0 : 0 ≤ r := div_nonneg _root_.Padic.expRadius_pos.le hM.le
  have hrM : r * max 1 ‖lam‖ = _root_.Padic.expRadius p := div_mul_cancel₀ _ hM.ne'
  have ht_r : ‖t‖ < r := (lt_div_iff₀ hM).mpr (by rwa [mul_comm])
  have hdeg := _root_.Padic.isBoundedPadic_degExp (p := p) (K := K) (lam := lam) (x := (1 : K))
    hr0 (by rw [norm_one, mul_comm]; exact hrM.le)
  have hmul := _root_.PowerSeries.ultrametricEval_mul
    (hdeg.add hr0 (_root_.PowerSeries.IsBoundedPadic.one r))
    (isBoundedPadic_degenerateEuler_zero hp2 hr0 hrM.le) ht_r
  rw [_root_.PowerSeries.degExp_add_one_mul_degenerateEulerPoly_zero lam,
    show (2 : K⟦X⟧) = _root_.PowerSeries.C (2 : K) from (map_ofNat _root_.PowerSeries.C 2).symm,
    _root_.PowerSeries.ultrametricEval_C,
    _root_.PowerSeries.ultrametricEval_add hdeg (_root_.PowerSeries.IsBoundedPadic.one r) ht_r,
    _root_.PowerSeries.ultrametricEval_one, ← _root_.Padic.degenerateExp_eq_ultrametricEval] at hmul
  exact eq_div_of_mul_eq (degenerateExp_one_add_one_ne_zero (p := p) hp2 ht)
    ((mul_comm _ _).trans hmul.symm)

/-- Ultrametric evaluation of `bernoulliPowerSeries K` for `0 < ‖t‖ < expRadius p`. -/
theorem ultrametricEval_bernoulliPowerSeries [Algebra ℚ K] {t : K} (ht0 : t ≠ 0)
    (ht : ‖t‖ < _root_.Padic.expRadius p) :
    _root_.PowerSeries.ultrametricEval (_root_.bernoulliPowerSeries K) t =
      t / (_root_.Padic.exp t - 1) := by
  simpa only [PaperLib.PowerSeries.fullyDegBernoulli_zero_left, _root_.Padic.degLog_zero_left,
    _root_.Padic.degenerateExp_zero_left, one_mul] using
    ultrametricEval_fullyDegBernoulli (p := p) (lam := (0 : K)) ht0
      (by simpa only [norm_zero, max_eq_left zero_le_one, one_mul] using ht)

/-- Ultrametric evaluation of `_root_.PowerSeries.degenerateEulerPoly 0 0` for odd `p`. -/
theorem ultrametricEval_degenerateEuler_zero_left [Algebra ℚ K] (hp2 : p ≠ 2) {t : K}
    (ht : ‖t‖ < _root_.Padic.expRadius p) :
    _root_.PowerSeries.ultrametricEval
        (_root_.PowerSeries.degenerateEulerPoly (0 : K) (0 : K)) t =
      2 / (_root_.Padic.exp t + 1) := by
  simpa only [_root_.Padic.degenerateExp_zero_left, one_mul] using
    ultrametricEval_degenerateEuler_zero (p := p) hp2 (lam := (0 : K))
      (by simpa only [norm_zero, max_eq_left zero_le_one, one_mul] using ht)
end UltrametricEval
end Padic

/-! ### 3. Volkenborn and Fermionic $p$-adic Integral Moments -/
namespace PadicInt
section Moments
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAlgebra ℚ_[p] K] [CompleteSpace K]

/-- Volkenborn integral of the degenerate exponential for all `lam : K`:
$\int_{\mathbb{Z}_p} e_\lambda^x(t)\,d\mu(x) = L_\lambda(t) / (e_\lambda(t) - 1)$. -/
theorem volkenbornIntegral_degenerateExp {lam t : K} (ht0 : t ≠ 0)
    (ht : max 1 ‖lam‖ * ‖t‖ < _root_.Padic.expRadius p) :
    _root_.PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ _root_.Padic.degenerateExp lam (algebraMap ℚ_[p] K (x : ℚ_[p])) t) =
      _root_.Padic.degLog lam t / (_root_.Padic.degenerateExp lam 1 t - 1) := by
  have hconv : max 1 (max ‖(0 : K)‖ ‖lam‖) * ‖t‖ < _root_.Padic.expRadius p := by
    rwa [norm_zero, max_eq_right (norm_nonneg lam)]
  have hc1 : _root_.PadicInt.ContDiffOne
      (fun x : ℤ_[p] ↦ _root_.Padic.degenerateExp lam (algebraMap ℚ_[p] K (x : ℚ_[p])) t) := by
    simpa only [zero_add] using _root_.Padic.contDiffOne_degenerateExp_add (p := p) hconv
  have hshift := hc1.volkenbornIntegral_shift_sub
  have hfun_shift : (fun x : ℤ_[p] ↦
      _root_.Padic.degenerateExp lam (algebraMap ℚ_[p] K ((x + 1 : ℤ_[p]) : ℚ_[p])) t) =
      fun x : ℤ_[p] ↦ _root_.Padic.degenerateExp lam 1 t *
        _root_.Padic.degenerateExp lam (algebraMap ℚ_[p] K (x : ℚ_[p])) t := funext fun x ↦ by
    have hx : ‖algebraMap ℚ_[p] K (x : ℚ_[p])‖ ≤ 1 := by
      rw [norm_algebraMap']; exact x.norm_le_one
    rw [_root_.PadicInt.coe_add, _root_.PadicInt.coe_one, map_add, map_one, add_comm,
      _root_.Padic.degenerateExp_add (p := p) (by rwa [norm_one])
        ((mul_le_mul_of_nonneg_right (max_le_max_right ‖lam‖ hx) (norm_nonneg t)).trans_lt ht)]
  have hderiv : _root_.PadicInt.padicDeriv
      (fun x : ℤ_[p] ↦ _root_.Padic.degenerateExp lam (algebraMap ℚ_[p] K (x : ℚ_[p])) t) 0 =
      _root_.Padic.degLog lam t := by
    simpa only [zero_add, _root_.PadicInt.coe_zero, map_zero, _root_.Padic.degenerateExp_zero_arg,
      mul_one] using _root_.Padic.padicDeriv_degenerateExp_add (p := p) hconv 0
  let mulL : K →L[ℚ_[p]] K :=
    ⟨LinearMap.mulLeft ℚ_[p] (_root_.Padic.degenerateExp lam 1 t),
      continuous_const.mul continuous_id⟩
  rw [hfun_shift, hderiv] at hshift
  have hmap := mulL.map_volkenbornIntegral hc1.volkenbornIntegrable
  change _root_.Padic.degenerateExp lam 1 t *
      _root_.PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ _root_.Padic.degenerateExp lam (algebraMap ℚ_[p] K (x : ℚ_[p])) t) =
      _root_.PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ _root_.Padic.degenerateExp lam 1 t *
          _root_.Padic.degenerateExp lam (algebraMap ℚ_[p] K (x : ℚ_[p])) t) at hmap
  refine eq_div_of_mul_eq (degenerateExp_one_sub_one_ne_zero (p := p) ht0 ht) ?_
  rw [← hmap] at hshift; linear_combination hshift

/-- Exponential generating series identity for `PaperLib.Bernoulli.fullyDegBernoulli`. -/
theorem tsum_fullyDegBernoulli_div_factorial [Algebra ℚ K] {lam t : K} (ht0 : t ≠ 0)
    (ht : max 1 ‖lam‖ * ‖t‖ < _root_.Padic.expRadius p) :
    (∑' n : ℕ, PaperLib.Bernoulli.fullyDegBernoulli lam n * (t ^ n / (n.factorial : K))) =
      _root_.Padic.degLog lam t / (_root_.Padic.degenerateExp lam 1 t - 1) := by
  rw [← PaperLib.Padic.ultrametricEval_fullyDegBernoulli (p := p) ht0 ht,
    _root_.PowerSeries.ultrametricEval_def]
  refine tsum_congr fun n ↦ ?_
  rw [PaperLib.PowerSeries.coeff_fullyDegBernoulli, map_inv₀, map_natCast, div_eq_mul_inv]; ring

/-- Volkenborn integral generating series of fully degenerate Bernoulli numbers (including
`t = 0`). -/
theorem volkenbornIntegral_degenerateExp_eq_tsum [Algebra ℚ K] {lam t : K}
    (ht : max 1 ‖lam‖ * ‖t‖ < _root_.Padic.expRadius p) :
    _root_.PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ _root_.Padic.degenerateExp lam (algebraMap ℚ_[p] K (x : ℚ_[p])) t) =
      ∑' n : ℕ, PaperLib.Bernoulli.fullyDegBernoulli lam n * (t ^ n / (n.factorial : K)) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp_rw [_root_.Padic.degenerateExp_zero_right]
    rw [_root_.PadicInt.volkenbornIntegral_const, tsum_eq_single 0]
    · simp
    · intro n hn; simp [zero_pow hn]
  · rw [volkenbornIntegral_degenerateExp ht0 ht,
      tsum_fullyDegBernoulli_div_factorial ht0 ht]

/-- Volkenborn integral of degenerate falling factorials:
$\int_{\mathbb{Z}_p} (x)_{n, \lambda}\,d\mu(x) = \beta_{n, \lambda}$ for all `lam : K`. -/
theorem volkenbornIntegral_degenerateDescFactorial [Algebra ℚ K] (lam : K) (n : ℕ) :
    _root_.PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ degenerateDescFactorial lam (algebraMap ℚ_[p] K (x : ℚ_[p])) n) =
      PaperLib.Bernoulli.fullyDegBernoulli lam n := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  set M : ℝ := max 1 ‖lam‖
  have hM_ge : 1 ≤ M := le_max_left 1 ‖lam‖
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge
  set r := _root_.Padic.expRadius p / (2 * M)
  have hr : 0 < r := div_pos _root_.Padic.expRadius_pos (by positivity)
  have hrM : r * M < _root_.Padic.expRadius p := by
    calc r * M = _root_.Padic.expRadius p / 2 := by dsimp only [r]; field_simp [hM_pos.ne']
      _ < _root_.Padic.expRadius p := half_lt_self _root_.Padic.expRadius_pos
  let a : ℕ → K := fun k ↦ _root_.PadicInt.volkenbornIntegral
      (fun x : ℤ_[p] ↦ degenerateDescFactorial lam (algebraMap ℚ_[p] K (x : ℚ_[p])) k) *
      (k.factorial : K)⁻¹
  let b : ℕ → K := fun k ↦ _root_.PowerSeries.coeff k (PaperLib.PowerSeries.fullyDegBernoulli K lam)
  have ha_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖a k‖ * r ^ k ≤ C := ⟨(p : ℝ) * M, by positivity,
    fun k ↦ by
      have hnorm_int : ‖_root_.PadicInt.volkenbornIntegral
          (fun x : ℤ_[p] ↦ degenerateDescFactorial lam (algebraMap ℚ_[p] K (x : ℚ_[p])) k)‖ ≤
          (p : ℝ) * M ^ k :=
        (_root_.PadicInt.norm_volkenbornIntegral_le_of_quotient (fun u v ↦ by
          simpa only [zero_add] using
            _root_.Padic.sub_degenerateDescFactorial_eq_smul_quotient (p := p) lam 0 k u v)).trans
          (max_le (by cases k with
            | zero =>
              simp only [_root_.PadicInt.coe_zero, map_zero, degenerateDescFactorial_zero, norm_one,
                pow_zero, mul_one]
              exact_mod_cast hp.out.one_le
            | succ m =>
              simp only [_root_.PadicInt.coe_zero, map_zero, degenerateDescFactorial_zero_arg_succ,
                norm_zero]
              positivity)
            (mul_le_mul_of_nonneg_left
              ((_root_.Padic.norm_degDescFactorialQuotient_le (p := p) lam 0 k).trans (by
                rw [norm_zero, max_eq_right (norm_nonneg lam)]
                exact pow_le_pow_right₀ hM_ge (Nat.sub_le k 1))) (by positivity)))
      dsimp only [a]; rw [norm_mul, mul_assoc]
      calc ‖_root_.PadicInt.volkenbornIntegral _‖ * (‖((k.factorial : K)⁻¹)‖ * r ^ k)
          ≤ ((p : ℝ) * M ^ k) * (‖((k.factorial : K)⁻¹)‖ * r ^ k) := by gcongr
        _ = (p : ℝ) * (‖((k.factorial : K)⁻¹)‖ * (M * r) ^ k) := by rw [mul_pow]; ring
        _ ≤ (p : ℝ) * 1 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith) k) (norm_nonneg _)).trans
            (_root_.Padic.norm_inv_natCast_factorial_mul_expRadius_pow_le_one k)) (by positivity)
        _ ≤ (p : ℝ) * M := mul_le_mul_of_nonneg_left hM_ge (by positivity)⟩
  have hb_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖b k‖ * r ^ k ≤ C :=
    (_root_.PowerSeries.isBoundedPadic_iff r _).mp
      (PaperLib.Padic.isBoundedPadic_fullyDegBernoulli (p := p) hr.le hrM.le)
  have hcoeff := coeff_eq_of_tsum_eq_near_zero (p := p) hr ha_bdd hb_bdd (fun t ht0 ht_r ↦ by
    have ht_M : max 1 ‖lam‖ * ‖t‖ < _root_.Padic.expRadius p := by
      exact (mul_lt_mul_of_pos_left ht_r hM_pos).trans (by linarith)
    have hconv : max 1 (max ‖(0 : K)‖ ‖lam‖) * ‖t‖ < _root_.Padic.expRadius p := by
      rwa [norm_zero, max_eq_right (norm_nonneg lam)]
    have ht_lt : ‖t‖ < _root_.Padic.expRadius p :=
      (le_mul_of_one_le_left (norm_nonneg t) (le_max_left 1 (max ‖(0 : K)‖ ‖lam‖))).trans_lt hconv
    let fk : ℕ → ℤ_[p] → K := fun k x ↦
      degenerateDescFactorial lam (algebraMap ℚ_[p] K (x : ℚ_[p])) k * (t ^ k / (k.factorial : K))
    let Φk : ℕ → C(ℤ_[p] × ℤ_[p], K) := fun k ↦
      (t ^ k / (k.factorial : K)) • _root_.Padic.degDescFactorialQuotient (p := p) lam 0 k
    have hΦ_spec : ∀ k u v, u ≠ v →
        Φk k (u, v) = ((u - v : ℤ_[p]) : ℚ_[p])⁻¹ • (fk k u - fk k v) := fun k u v huv ↦ by
      simp only [Φk, fk, smul_apply]
      have hsub := _root_.Padic.sub_degenerateDescFactorial_eq_smul_quotient (p := p) lam 0 k u v
      simp only [zero_add] at hsub; rw [← sub_mul, hsub, smul_mul_assoc, mul_comm]
      exact (inv_smul_smul₀
        (fun h0 ↦ huv (sub_eq_zero.mp (_root_.PadicInt.coe_inj.mp (by simpa using h0)))) _).symm
    have h1 := (_root_.PadicInt.volkenbornIntegral_tsum_of_contDiffOne hΦ_spec
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ by
        dsimp only [fk]; rw [norm_mul]
        have h0 : ‖degenerateDescFactorial lam (algebraMap ℚ_[p] K ((0 : ℤ_[p]) : ℚ_[p])) k‖ ≤
            1 := by cases k <;> simp
        exact (mul_le_mul_of_nonneg_right h0 (norm_nonneg _)).trans_eq (one_mul _))
        (_root_.Padic.tendsto_norm_div_factorial_mul_pow_zero (p := p) ht_lt))
      (by
        simpa only [Φk, norm_smul, Real.norm_eq_abs, abs_norm, mul_comm] using
          _root_.Padic.tendsto_norm_degDescFactorialQuotient_mul_pow_div_factorial_zero
            (p := p) hconv)).2.2.2.1
    rw [show (fun x : ℤ_[p] ↦ ∑' k : ℕ, fk k x) =
        fun x : ℤ_[p] ↦ _root_.Padic.degenerateExp lam (algebraMap ℚ_[p] K (x : ℚ_[p])) t from
        funext fun x ↦ (_root_.Padic.degenerateExp_def lam _ t).symm] at h1
    have hlhs : ∑' k : ℕ, a k * t ^ k =
        _root_.PadicInt.volkenbornIntegral
          (fun x : ℤ_[p] ↦ _root_.Padic.degenerateExp lam (algebraMap ℚ_[p] K (x : ℚ_[p])) t) := by
      rw [h1]; refine tsum_congr fun k ↦ ?_
      let mulR : K →L[ℚ_[p]] K :=
        ⟨LinearMap.mulRight ℚ_[p] (t ^ k / (k.factorial : K)), continuous_id.mul continuous_const⟩
      have hc_k : _root_.PadicInt.ContDiffOne
          (fun x : ℤ_[p] ↦ degenerateDescFactorial lam (algebraMap ℚ_[p] K (x : ℚ_[p])) k) :=
        _root_.PadicInt.contDiffOne_iff.mpr
          ⟨_root_.Padic.degDescFactorialQuotient (p := p) lam 0 k, fun u v huv ↦ by
            have hsub :=
              _root_.Padic.sub_degenerateDescFactorial_eq_smul_quotient (p := p) lam 0 k u v
            simp only [zero_add] at hsub
            rw [hsub, inv_smul_smul₀
              (fun h0 ↦ huv (sub_eq_zero.mp (_root_.PadicInt.coe_inj.mp (by simpa using h0))))]⟩
      have hm_eq := mulR.map_volkenbornIntegral hc_k.volkenbornIntegrable
      change _root_.PadicInt.volkenbornIntegral _ * (t ^ k / (k.factorial : K)) =
        _root_.PadicInt.volkenbornIntegral (fk k) at hm_eq
      dsimp only [a]; rw [← hm_eq, div_eq_mul_inv]; ring
    have hrhs : ∑' k : ℕ, b k * t ^ k =
        _root_.Padic.degLog lam t / (_root_.Padic.degenerateExp lam 1 t - 1) := by
      simpa only [b, _root_.PowerSeries.ultrametricEval_def] using
        PaperLib.Padic.ultrametricEval_fullyDegBernoulli (p := p) ht0 ht_M
    rw [hlhs, hrhs, volkenbornIntegral_degenerateExp ht0 ht_M]) n
  dsimp only [a, b] at hcoeff
  rw [PaperLib.PowerSeries.coeff_fullyDegBernoulli, map_inv₀, map_natCast, mul_comm] at hcoeff
  exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) hcoeff

/-- Fermionic $p$-adic integral of the degenerate exponential for odd `p` and all `lam : K`. -/
theorem fermionicIntegral_degenerateExp (hp2 : p ≠ 2) {lam t : K}
    (ht : max 1 ‖lam‖ * ‖t‖ < _root_.Padic.expRadius p) :
    _root_.PadicInt.fermionicIntegral p hp2 (K := K)
        ⟨fun x : ℤ_[p] ↦ _root_.Padic.degenerateExp lam (algebraMap ℚ_[p] K (x : ℚ_[p])) t, by
          simpa only [zero_add] using _root_.Padic.continuous_degenerateExp_add (p := p)
            (lam := lam) (x := (0 : K)) (t := t)
            (by rwa [norm_zero, max_eq_right (norm_nonneg lam)])⟩ =
      2 / (_root_.Padic.degenerateExp lam 1 t + 1) := by
  let f : C(ℤ_[p], K) :=
    ⟨fun x : ℤ_[p] ↦ _root_.Padic.degenerateExp lam (algebraMap ℚ_[p] K (x : ℚ_[p])) t, by
      simpa only [zero_add] using _root_.Padic.continuous_degenerateExp_add (p := p) (lam := lam)
        (x := (0 : K)) (t := t) (by rwa [norm_zero, max_eq_right (norm_nonneg lam)])⟩
  have hshift := _root_.PadicInt.fermionicIntegral_shift_add (p := p) (K := K) hp2 f
  have hcomp : f.comp ⟨fun x ↦ x + 1, by fun_prop⟩ = _root_.Padic.degenerateExp lam 1 t • f := by
    ext x
    have hx : ‖algebraMap ℚ_[p] K (x : ℚ_[p])‖ ≤ 1 := by
      rw [norm_algebraMap']; exact x.norm_le_one
    simp only [f, ContinuousMap.comp_apply, ContinuousMap.coe_mk, smul_apply,
      smul_eq_mul, _root_.PadicInt.coe_add, _root_.PadicInt.coe_one, map_add, map_one]
    rw [add_comm, _root_.Padic.degenerateExp_add (p := p) (by rwa [norm_one])
      ((mul_le_mul_of_nonneg_right (max_le_max_right ‖lam‖ hx) (norm_nonneg t)).trans_lt ht)]
  rw [hcomp, map_smul, smul_eq_mul, smul_eq_mul] at hshift
  simp only [f, ContinuousMap.coe_mk, _root_.PadicInt.coe_zero, map_zero,
    _root_.Padic.degenerateExp_zero_arg, mul_one] at hshift
  refine eq_div_of_mul_eq (degenerateExp_one_add_one_ne_zero (p := p) hp2 ht) ?_
  linear_combination hshift

/-- Exponential generating series identity for `_root_.Bernoulli.degenerateEulerNumber`. -/
theorem tsum_degenerateEulerNumber_div_factorial [Algebra ℚ K] (hp2 : p ≠ 2) {lam t : K}
    (ht : max 1 ‖lam‖ * ‖t‖ < _root_.Padic.expRadius p) :
    (∑' n : ℕ, _root_.Bernoulli.degenerateEulerNumber lam n * (t ^ n / (n.factorial : K))) =
      2 / (_root_.Padic.degenerateExp lam 1 t + 1) := by
  rw [← PaperLib.Padic.ultrametricEval_degenerateEuler_zero (p := p) hp2 ht,
    _root_.PowerSeries.ultrametricEval_def]
  refine tsum_congr fun n ↦ ?_
  rw [_root_.PowerSeries.coeff_degenerateEulerPoly_zero, Algebra.smul_def, map_inv₀, map_natCast,
    div_eq_mul_inv]; ring

/-- Fermionic $p$-adic integral generating series of degenerate Euler numbers for odd `p`. -/
theorem fermionicIntegral_degenerateExp_eq_tsum [Algebra ℚ K] (hp2 : p ≠ 2) {lam t : K}
    (ht : max 1 ‖lam‖ * ‖t‖ < _root_.Padic.expRadius p) :
    _root_.PadicInt.fermionicIntegral p hp2 (K := K)
        ⟨fun x : ℤ_[p] ↦ _root_.Padic.degenerateExp lam (algebraMap ℚ_[p] K (x : ℚ_[p])) t, by
          simpa only [zero_add] using _root_.Padic.continuous_degenerateExp_add (p := p)
            (lam := lam) (x := (0 : K)) (t := t)
            (by rwa [norm_zero, max_eq_right (norm_nonneg lam)])⟩ =
      ∑' n : ℕ, _root_.Bernoulli.degenerateEulerNumber lam n * (t ^ n / (n.factorial : K)) := by
  rw [fermionicIntegral_degenerateExp hp2 ht,
    tsum_degenerateEulerNumber_div_factorial hp2 ht]

/-- Fermionic $p$-adic integral of degenerate falling factorials for odd `p` and all `lam : K`. -/
theorem fermionicIntegral_degenerateDescFactorial [Algebra ℚ K] (hp2 : p ≠ 2) (lam : K) (n : ℕ) :
    _root_.PadicInt.fermionicIntegral p hp2 (K := K)
        ⟨fun x : ℤ_[p] ↦ degenerateDescFactorial lam (algebraMap ℚ_[p] K (x : ℚ_[p])) n,
          by simpa only [zero_add] using
            _root_.Padic.continuous_degenerateDescFactorial_add (p := p) lam 0 n⟩ =
      _root_.Bernoulli.degenerateEulerNumber lam n := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ_[p] K).injective
  set M : ℝ := max 1 ‖lam‖
  have hM_ge : 1 ≤ M := le_max_left 1 ‖lam‖
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge
  set r := _root_.Padic.expRadius p / (2 * M)
  have hr : 0 < r := div_pos _root_.Padic.expRadius_pos (by positivity)
  have hrM : r * M < _root_.Padic.expRadius p := by
    calc r * M = _root_.Padic.expRadius p / 2 := by dsimp only [r]; field_simp [hM_pos.ne']
      _ < _root_.Padic.expRadius p := half_lt_self _root_.Padic.expRadius_pos
  let g : ℕ → C(ℤ_[p], K) := fun k ↦
    ⟨fun x : ℤ_[p] ↦ degenerateDescFactorial lam (algebraMap ℚ_[p] K (x : ℚ_[p])) k,
      by simpa only [zero_add] using
        _root_.Padic.continuous_degenerateDescFactorial_add (p := p) lam 0 k⟩
  let a : ℕ → K := fun k ↦
    _root_.PadicInt.fermionicIntegral p hp2 (K := K) (g k) * (k.factorial : K)⁻¹
  let b : ℕ → K := fun k ↦
    _root_.PowerSeries.coeff k (_root_.PowerSeries.degenerateEulerPoly lam (0 : K))
  have hgk_norm : ∀ k, ‖g k‖ ≤ M ^ k := fun k ↦
    (ContinuousMap.norm_le _ (pow_nonneg hM_pos.le k)).mpr fun x ↦ by
      have hx : ‖algebraMap ℚ_[p] K (x : ℚ_[p])‖ ≤ 1 := by
        rw [norm_algebraMap']; exact x.norm_le_one
      exact (_root_.Padic.norm_degenerateDescFactorial_le lam _ k).trans
        (pow_le_pow_left₀ (by positivity) (max_le (hx.trans hM_ge) (le_max_right 1 ‖lam‖)) k)
  have ha_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖a k‖ * r ^ k ≤ C := ⟨1, zero_le_one, fun k ↦ by
    have hint : ‖_root_.PadicInt.fermionicIntegral p hp2 (K := K) (g k)‖ ≤ M ^ k :=
      (_root_.PadicInt.norm_fermionicIntegral_le hp2 (g k)).trans (hgk_norm k)
    dsimp only [a]; rw [norm_mul, mul_assoc]
    calc ‖_root_.PadicInt.fermionicIntegral p hp2 (K := K) (g k)‖ *
            (‖((k.factorial : K)⁻¹)‖ * r ^ k)
        ≤ M ^ k * (‖((k.factorial : K)⁻¹)‖ * r ^ k) := by gcongr
      _ = ‖((k.factorial : K)⁻¹)‖ * (M * r) ^ k := by rw [mul_pow]; ring
      _ ≤ 1 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) k)
            (norm_nonneg _)).trans
            (_root_.Padic.norm_inv_natCast_factorial_mul_expRadius_pow_le_one k)⟩
  have hb_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖b k‖ * r ^ k ≤ C :=
    (_root_.PowerSeries.isBoundedPadic_iff r _).mp
      (PaperLib.Padic.isBoundedPadic_degenerateEuler_zero (p := p) hp2 hr.le hrM.le)
  have hcoeff := coeff_eq_of_tsum_eq_near_zero (p := p) hr ha_bdd hb_bdd (fun t _ ht_r ↦ by
    have ht_M : max 1 ‖lam‖ * ‖t‖ < _root_.Padic.expRadius p :=
      (mul_lt_mul_of_pos_left ht_r hM_pos).trans (by linarith)
    let term : ℕ → C(ℤ_[p], K) := fun k ↦ (t ^ k / (k.factorial : K)) • g k
    have hsumm : Summable term := Summable.of_norm_bounded
      (summable_geometric_of_lt_one (div_nonneg (mul_nonneg hM_pos.le (norm_nonneg t))
        (_root_.Padic.expRadius_pos (p := p)).le)
        ((div_lt_one _root_.Padic.expRadius_pos).mpr ht_M))
      fun k ↦ by
        have hrk : 0 ≤ ‖t‖ ^ k / _root_.Padic.expRadius p ^ k :=
          div_nonneg (pow_nonneg (norm_nonneg t) k) (pow_nonneg _root_.Padic.expRadius_pos.le k)
        rw [norm_smul, norm_div, norm_pow, div_eq_mul_inv (‖t‖ ^ k), ← norm_inv]
        calc ‖t‖ ^ k * ‖((k.factorial : K)⁻¹)‖ * ‖g k‖
            ≤ (‖t‖ ^ k / _root_.Padic.expRadius p ^ k) *
                (‖((k.factorial : K)⁻¹)‖ * _root_.Padic.expRadius p ^ k) * M ^ k := by
              refine (mul_le_mul_of_nonneg_left (hgk_norm k) (by positivity)).trans_eq ?_
              field_simp [_root_.Padic.expRadius_pos.ne']
          _ ≤ (‖t‖ ^ k / _root_.Padic.expRadius p ^ k) * 1 * M ^ k :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (_root_.Padic.norm_inv_natCast_factorial_mul_expRadius_pow_le_one k) hrk)
                (by positivity)
          _ = (M * ‖t‖ / _root_.Padic.expRadius p) ^ k := by rw [mul_one, div_pow, mul_pow]; ring
    let f_exp : C(ℤ_[p], K) :=
      ⟨fun x : ℤ_[p] ↦ _root_.Padic.degenerateExp lam (algebraMap ℚ_[p] K (x : ℚ_[p])) t, by
        simpa only [zero_add] using _root_.Padic.continuous_degenerateExp_add (p := p) (lam := lam)
          (x := (0 : K)) (t := t)
          (by rwa [norm_zero, max_eq_right (norm_nonneg lam)])⟩
    have hf_eq : ∑' k : ℕ, term k = f_exp := ContinuousMap.ext fun x ↦ by
      have hx : ‖algebraMap ℚ_[p] K (x : ℚ_[p])‖ ≤ 1 := by
        rw [norm_algebraMap']; exact x.norm_le_one
      have hx_conv : max ‖algebraMap ℚ_[p] K (x : ℚ_[p])‖ ‖lam‖ * ‖t‖ <
          _root_.Padic.expRadius p :=
        (mul_le_mul_of_nonneg_right (max_le_max_right ‖lam‖ hx) (norm_nonneg t)).trans_lt ht_M
      exact ((ContinuousMap.evalCLM K x).hasSum hsumm.hasSum).unique (by
        simpa only [f_exp, term, g, ContinuousMap.evalCLM_apply, smul_apply,
          ContinuousMap.coe_mk, smul_eq_mul, mul_comm (t ^ _ / _)] using
          _root_.Padic.hasSum_degenerateExp (p := p) hx_conv)
    have hlhs : ∑' k : ℕ, a k * t ^ k =
        _root_.PadicInt.fermionicIntegral p hp2 (K := K) f_exp := by
      have hmap := (_root_.PadicInt.fermionicIntegral p hp2 (K := K)).hasSum hsumm.hasSum
      rw [hf_eq] at hmap; rw [← hmap.tsum_eq]
      refine tsum_congr fun k ↦ ?_
      dsimp only [a, term]; rw [map_smul, smul_eq_mul, div_eq_mul_inv]; ring
    rw [hlhs, show ∑' k : ℕ, b k * t ^ k = 2 / (_root_.Padic.degenerateExp lam 1 t + 1) by
      simpa only [b, _root_.PowerSeries.ultrametricEval_def] using
        PaperLib.Padic.ultrametricEval_degenerateEuler_zero (p := p) hp2 ht_M]
    exact fermionicIntegral_degenerateExp hp2 ht_M) n
  dsimp only [a, b] at hcoeff
  rw [_root_.PowerSeries.coeff_degenerateEulerPoly_zero, Algebra.smul_def, map_inv₀, map_natCast,
    mul_comm] at hcoeff
  exact mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))) hcoeff

/-! ### 4. Classical Exponential Specializations ($\lambda = 0$) -/

/-- Volkenborn integral of $\exp(x t)$ for `0 < ‖t‖ < expRadius p`. -/
theorem volkenbornIntegral_exp_mul {t : K} (ht0 : t ≠ 0) (ht : ‖t‖ < _root_.Padic.expRadius p) :
    _root_.PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ _root_.Padic.exp (algebraMap ℚ_[p] K (x : ℚ_[p]) * t)) =
      t / (_root_.Padic.exp t - 1) := by
  simpa only [_root_.Padic.degenerateExp_zero_left, _root_.Padic.degLog_zero_left, one_mul] using
    volkenbornIntegral_degenerateExp (p := p) (lam := (0 : K)) ht0
      (by simpa only [norm_zero, max_eq_left zero_le_one, one_mul] using ht)

/-- Volkenborn integral generating series of classical Bernoulli numbers (including `t = 0`). -/
theorem volkenbornIntegral_exp_mul_eq_tsum [Algebra ℚ K] {t : K}
    (ht : ‖t‖ < _root_.Padic.expRadius p) :
    _root_.PadicInt.volkenbornIntegral
        (fun x : ℤ_[p] ↦ _root_.Padic.exp (algebraMap ℚ_[p] K (x : ℚ_[p]) * t)) =
      ∑' n : ℕ, algebraMap ℚ K (_root_.bernoulli n) * (t ^ n / (n.factorial : K)) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp_rw [mul_zero, _root_.Padic.exp_zero]
    rw [_root_.PadicInt.volkenbornIntegral_const, tsum_eq_single 0]
    · simp
    · intro n hn; simp [zero_pow hn]
  · rw [volkenbornIntegral_exp_mul ht0 ht,
      ← PaperLib.Padic.ultrametricEval_bernoulliPowerSeries (p := p) ht0 ht,
      _root_.PowerSeries.ultrametricEval_def]
    refine tsum_congr fun n ↦ ?_
    rw [← PaperLib.PowerSeries.fullyDegBernoulli_zero_left,
      PaperLib.PowerSeries.coeff_fullyDegBernoulli, PaperLib.Bernoulli.fullyDegBernoulli_zero_left,
      map_inv₀, map_natCast, div_eq_mul_inv]; ring

/-- Fermionic $p$-adic integral of $\exp(x t)$ for odd `p`. -/
theorem fermionicIntegral_exp_mul (hp2 : p ≠ 2) {t : K} (ht : ‖t‖ < _root_.Padic.expRadius p) :
    _root_.PadicInt.fermionicIntegral p hp2 (K := K)
        ⟨fun x : ℤ_[p] ↦ _root_.Padic.exp (algebraMap ℚ_[p] K (x : ℚ_[p]) * t), by
          simpa only [zero_add, _root_.Padic.degenerateExp_zero_left] using
            _root_.Padic.continuous_degenerateExp_add (p := p) (lam := (0 : K)) (x := (0 : K))
              (by simpa only [norm_zero, max_self, max_eq_left zero_le_one, one_mul] using ht)⟩ =
      2 / (_root_.Padic.exp t + 1) := by
  have h := fermionicIntegral_degenerateExp (p := p) hp2 (lam := (0 : K))
    (by simpa only [norm_zero, max_eq_left zero_le_one, one_mul] using ht)
  refine Eq.trans
    (congrArg _ (ContinuousMap.ext fun x ↦ (_root_.Padic.degenerateExp_zero_left _ _).symm))
    (h.trans ?_)
  rw [_root_.Padic.degenerateExp_zero_left, one_mul]

/-- Fermionic $p$-adic integral generating series of classical Euler numbers for odd `p`. -/
theorem fermionicIntegral_exp_mul_eq_tsum [Algebra ℚ K] (hp2 : p ≠ 2) {t : K}
    (ht : ‖t‖ < _root_.Padic.expRadius p) :
    _root_.PadicInt.fermionicIntegral p hp2 (K := K)
        ⟨fun x : ℤ_[p] ↦ _root_.Padic.exp (algebraMap ℚ_[p] K (x : ℚ_[p]) * t), by
          simpa only [zero_add, _root_.Padic.degenerateExp_zero_left] using
            _root_.Padic.continuous_degenerateExp_add (p := p) (lam := (0 : K)) (x := (0 : K))
              (by simpa only [norm_zero, max_self, max_eq_left zero_le_one, one_mul] using ht)⟩ =
      ∑' n : ℕ, _root_.Bernoulli.degenerateEulerNumber (0 : K) n *
        (t ^ n / (n.factorial : K)) := by
  rw [fermionicIntegral_exp_mul hp2 ht,
    ← PaperLib.Padic.ultrametricEval_degenerateEuler_zero_left (p := p) hp2 ht,
    _root_.PowerSeries.ultrametricEval_def]
  refine tsum_congr fun n ↦ ?_
  rw [_root_.PowerSeries.coeff_degenerateEulerPoly_zero, Algebra.smul_def, map_inv₀, map_natCast,
    div_eq_mul_inv]; ring
end Moments
end PadicInt

end PaperLib
end
