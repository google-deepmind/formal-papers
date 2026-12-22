module

public import PaperLib.Analysis.Polynomial.Norm
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

import PaperLib.NumberTheory.Height.Resultant
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.NumberTheory.MahlerMeasure
import Mathlib.RingTheory.Polynomial.GaussLemma
import TauCeti.RingTheory.Polynomial.CyclicInvariants.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-!
# Congruence Lower Bounds for Polynomial Mahler Measures

This module establishes unconditional analytic and arithmetic lower bounds for the Mahler measure
of integer polynomials satisfying coefficient or factor congruences:

1. **Asymptotic root of the coefficient $\ell^1$ norm**: power multiplicativity of
   `Polynomial.circleSupNorm` and $\lim_{k \to \infty} \|F^k\|_1^{1/k} = \|F\|_{\mathbb{T}}$.
2. **Resultant–Mahler inequality and modular divisibility**: global bound
   $|H(z)| \le \|H\|_{\mathbb{T}} \max(1, |z|)^{\deg H}$, resultant upper bound
   $|\mathrm{Res}(Q, H)| \le \|H\|_{\mathbb{T}}^{\deg Q} M(Q)^{\deg H}$, divisibility
   $m^{\deg P} \mid \mathrm{Res}(P, Q)$ when $Q = A P + m S$, and non-vanishing of
   $\mathrm{Res}(P, X^k \mp 1)$ for cyclotomic-free monic $P \in \mathbb{Z}[X]$.
3. **Silverman's weighted trigonometric sum bound**: Vandermonde–Hadamard upper bound on
   $\prod_{j=1}^J |1 - z^j|^{J + 1 - j}$ for $|z| \le 1$ and its Fejér-weighted logarithmic form.
4. **Borwein–Dobrowolski–Mossinghoff congruence theorem**: Mahler measure lower bound for
   cyclotomic-free monic $P \in \mathbb{Z}[X]$ with coefficients $\equiv 1 \pmod m$ ($m \ge 2$),
   including the mod-$4$ Graeffe root-squaring bound at $m = 2$.
5. **Silverman's geometric-progression congruence theorem**: lower bound
   $c(\varepsilon) \log m \le \log M(P)$ when $1 + X + \dots + X^{n-1}$ divides $P \bmod m$ with
   $n \ge \varepsilon \deg P$ and $P$ has no root-of-unity zeroes.

## Main declarations

- `Polynomial.geomSeriesPoly`, `Polynomial.X_sub_one_mul_geomSeriesPoly`,
  `Polynomial.monic_geomSeriesPoly`, `Polynomial.natDegree_geomSeriesPoly`: truncated
  geometric-series polynomial $\sum_{j=0}^{n-1} X^j$.
- `Polynomial.circleSupNorm_pow`, `Polynomial.tendsto_l1Norm_pow_rpow_inv`: power multiplicativity
  of `circleSupNorm` and $k$-th root limit of $(F^k).\mathrm{l1Norm}$.
- `Polynomial.norm_eval_le_circleSupNorm_mul_max_pow`,
  `Polynomial.Monic.norm_resultant_le_circleSupNorm_pow_mul_mahlerMeasure_pow`,
  `Polynomial.norm_resultant_le_circleSupNorm_pow_mul_mahlerMeasure_pow`,
  `Polynomial.pow_dvd_resultant_of_sub_eq_mul`, `Polynomial.resultant_X_pow_sub_one_ne_zero`,
  `Polynomial.resultant_X_pow_add_one_ne_zero`: resultant–Mahler bounds and modular divisibility.
- `Polynomial.prod_norm_one_sub_pow_le`, `Polynomial.silverman_weighted_log_one_sub_pow_le`:
  Silverman's Vandermonde product and weighted logarithmic bounds on the closed unit disk.
- `Polynomial.borweinConst`, `Polynomial.borweinConst_pos`,
  `Polynomial.borwein_dobrowolski_mossinghoff`: Borwein–Dobrowolski–Mossinghoff bound.
- `Polynomial.silverman_congruence_log_mahlerMeasure`: Silverman's congruence bound.

## References

Section:

- and
: `Polynomial.geomSeriesPoly`,
  `Polynomial.geomSeriesPoly_def`, `Polynomial.geomSeriesPoly_zero`,
  `Polynomial.geomSeriesPoly_one`, `Polynomial.coeff_geomSeriesPoly`,
  `Polynomial.map_geomSeriesPoly`, `Polynomial.geomSeriesPoly_mul_X_sub_one`,
  `Polynomial.X_sub_one_mul_geomSeriesPoly`, `Polynomial.monic_geomSeriesPoly`,
  `Polynomial.natDegree_geomSeriesPoly`.
- (P. Borwein, E. Dobrowolski, and
  M. J. Mossinghoff, *Ann. of Math.* (2) 166 (2007), 347–366):
  `Polynomial.circleSupNorm_pow`, `Polynomial.tendsto_l1Norm_pow_rpow_inv`.
-
  `Polynomial.norm_eval_le_circleSupNorm_mul_max_pow`,
  `Polynomial.Monic.norm_resultant_le_circleSupNorm_pow_mul_mahlerMeasure_pow`,
  `Polynomial.norm_resultant_le_circleSupNorm_pow_mul_mahlerMeasure_pow`,
  `Polynomial.pow_dvd_resultant_of_sub_eq_mul`, `Polynomial.resultant_X_pow_sub_one_ne_zero`,
  `Polynomial.resultant_X_pow_add_one_ne_zero`.
- (J. H. Silverman, *J. Théor. Nombres
  Bordeaux* 24 (2012), 751–772):
  `Polynomial.prod_norm_one_sub_pow_le`, `Polynomial.silverman_weighted_log_one_sub_pow_le`.
- and
 (P. Borwein, E. Dobrowolski, and M. J. Mossinghoff,
  *Ann. of Math.* (2) 166 (2007), 347–366): `Polynomial.borweinConst`,
  `Polynomial.borweinConst_def`, `Polynomial.borweinConst_two`,
  `Polynomial.borweinConst_of_ne_two`, `Polynomial.borweinConst_pos`,
  `Polynomial.borwein_dobrowolski_mossinghoff`.
- (J. H. Silverman, *J. Théor. Nombres
  Bordeaux* 24 (2012), 751–772): `Polynomial.silverman_congruence_log_mahlerMeasure`.
* Piyush Kumar Jha, R. Thangadurai, *On Lehmer's Problem*, arXiv:2610.33631 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace Polynomial

/-! ### Truncated Geometric-Series Polynomials -/

section GeomSeriesPoly

/-- The truncated geometric-series polynomial $\sum_{j=0}^{n-1} X^j \in R[X]$. -/
noncomputable def geomSeriesPoly {R : Type*} [Semiring R] (n : ℕ) : R[X] :=
  ∑ j ∈ Finset.range n, X ^ j

/-- Unfolding identity for `Polynomial.geomSeriesPoly`. -/
theorem geomSeriesPoly_def {R : Type*} [Semiring R] (n : ℕ) :
    (geomSeriesPoly n : R[X]) = ∑ j ∈ Finset.range n, X ^ j := by rfl

/-- The 0-term geometric-series polynomial is `0`. -/
@[simp, grind =]
theorem geomSeriesPoly_zero {R : Type*} [Semiring R] : (geomSeriesPoly 0 : R[X]) = 0 := by
  simp [geomSeriesPoly]

/-- The 1-term geometric-series polynomial is `1`. -/
@[simp, grind =]
theorem geomSeriesPoly_one {R : Type*} [Semiring R] : (geomSeriesPoly 1 : R[X]) = 1 := by
  simp [geomSeriesPoly]

/-- Coefficient formula for `geomSeriesPoly n`: `1` below `n` and `0` from `n` onward. -/
@[simp, grind =]
theorem coeff_geomSeriesPoly {R : Type*} [Semiring R] (n k : ℕ) :
    (geomSeriesPoly n : R[X]).coeff k = if k < n then 1 else 0 := by
  rw [geomSeriesPoly_def, finsetSum_coeff]; simp_rw [coeff_X_pow]
  by_cases hkn : k < n
  · rw [Finset.sum_eq_single k (fun j _ hjk ↦ ite_eq_right_iff.mpr fun hkj ↦ absurd hkj.symm hjk)
      (fun hk ↦ absurd (Finset.mem_range.mpr hkn) hk)]
    simp [hkn]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkn]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj; exact ite_eq_right_iff.mpr fun _ ↦ by omega

/-- Mapping `geomSeriesPoly n` along any semiring homomorphism preserves it. -/
@[simp, grind =]
theorem map_geomSeriesPoly {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) (n : ℕ) :
    (geomSeriesPoly n).map φ = geomSeriesPoly n := by
  simp [geomSeriesPoly_def, Polynomial.map_sum]

/-- Right multiplication of `geomSeriesPoly n` by `X - 1` telescopes to `X ^ n - 1`. -/
theorem geomSeriesPoly_mul_X_sub_one {R : Type*} [Ring R] (n : ℕ) :
    (geomSeriesPoly n : R[X]) * (X - 1) = X ^ n - 1 := by
  rw [geomSeriesPoly_def, geom_sum_mul]

/-- Left multiplication of `geomSeriesPoly n` by `X - 1` telescopes to `X ^ n - 1`. -/
theorem X_sub_one_mul_geomSeriesPoly {R : Type*} [Ring R] (n : ℕ) :
    (X - 1) * (geomSeriesPoly n : R[X]) = X ^ n - 1 := by
  simpa [geomSeriesPoly_def] using mul_geom_sum (X : R[X]) n

/-- The geometric-series polynomial `geomSeriesPoly n` has natural degree `n - 1` over any
nontrivial semiring. -/
@[simp, grind =]
theorem natDegree_geomSeriesPoly {R : Type*} [Semiring R] [Nontrivial R] (n : ℕ) :
    (geomSeriesPoly n : R[X]).natDegree = n - 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · refine natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_) ?_
    · rw [coeff_geomSeriesPoly, ite_eq_right_iff]; omega
    · rw [coeff_geomSeriesPoly, ite_eq_left_iff.mpr (by omega)]; exact one_ne_zero

/-- For `1 ≤ n`, `geomSeriesPoly n` is monic. -/
theorem monic_geomSeriesPoly {R : Type*} [Semiring R] {n : ℕ} (hn : 1 ≤ n) :
    (geomSeriesPoly n : R[X]).Monic := by
  nontriviality R
  rw [Monic, leadingCoeff, natDegree_geomSeriesPoly, coeff_geomSeriesPoly,
    ite_eq_left_iff.mpr (by omega)]

end GeomSeriesPoly

/-! ### Asymptotic Root of the Coefficient $\ell^1$ Norm -/

section L1NormLimit

/-- The unit-circle supremum norm on $\mathbb{C}[X]$ is multiplicative on natural powers:
$\|F^k\|_{\mathbb{T}} = \|F\|_{\mathbb{T}}^k$. -/
@[simp, grind =]
theorem circleSupNorm_pow (F : ℂ[X]) (k : ℕ) :
    (F ^ k).circleSupNorm = F.circleSupNorm ^ k := by
  refine le_antisymm (F.circleSupNorm_pow_le k) ?_
  obtain ⟨z, hz, heq⟩ := F.exists_norm_eq_one_norm_eval_eq_circleSupNorm
  calc
    F.circleSupNorm ^ k = ‖(F ^ k).eval z‖ := by rw [← heq, eval_pow, norm_pow]
    _ ≤ (F ^ k).circleSupNorm := norm_eval_le_circleSupNorm_of_norm_eq_one hz

private lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hlog : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx.le
  linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)]

private lemma tendsto_rpow_linear_inv_two_atTop (d : ℕ) :
    Filter.Tendsto (fun k : ℕ ↦ (((k * d + 1 : ℕ) : ℝ)) ^ ((2 * (k : ℝ))⁻¹))
      Filter.atTop (nhds 1) := by
  have hlim_zero : Filter.Tendsto (fun k : ℕ ↦ Real.sqrt ((d : ℝ) + 1) / Real.sqrt (k : ℝ))
      Filter.atTop (nhds 0) := by
    have hsqrt_atTop : Filter.Tendsto (fun k : ℕ ↦ Real.sqrt (k : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    simpa [div_eq_mul_inv] using
      Filter.Tendsto.const_mul (Real.sqrt ((d : ℝ) + 1)) (tendsto_inv_atTop_zero.comp hsqrt_atTop)
  have hlog_lim : Filter.Tendsto (fun k : ℕ ↦ Real.log ((k * d + 1 : ℕ) : ℝ) * (2 * (k : ℝ))⁻¹)
      Filter.atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_zero
      (Filter.Eventually.of_forall fun k ↦ ?_) ?_
    · have h1 : (1 : ℝ) ≤ ((k * d + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 (k * d)
      exact mul_nonneg (Real.log_nonneg h1) (by positivity)
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hkR
      have hkd_le : ((k * d + 1 : ℕ) : ℝ) ≤ ((d : ℝ) + 1) * (k : ℝ) := by
        have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
        push_cast; linarith
      calc
        Real.log ((k * d + 1 : ℕ) : ℝ) * (2 * (k : ℝ))⁻¹
            ≤ (2 * Real.sqrt (((k * d + 1 : ℕ) : ℝ))) / (2 * (k : ℝ)) := by
              rw [div_eq_mul_inv]; gcongr; exact log_le_two_mul_sqrt (by positivity)
        _ ≤ (2 * Real.sqrt (((d : ℝ) + 1) * (k : ℝ))) / (2 * (k : ℝ)) := by gcongr
        _ = Real.sqrt ((d : ℝ) + 1) / Real.sqrt (k : ℝ) := by
              rw [Real.sqrt_mul (by positivity), mul_div_mul_left _ _ two_ne_zero,
                div_eq_div_iff hkR.ne' hsqrt_pos.ne', mul_assoc, Real.mul_self_sqrt hkR.le]
  have hexp := (Real.continuous_exp.tendsto 0).comp hlog_lim
  rw [Real.exp_zero] at hexp
  refine hexp.congr' (Filter.Eventually.of_forall fun k ↦ ?_)
  change Real.exp (Real.log ((k * d + 1 : ℕ) : ℝ) * (2 * (k : ℝ))⁻¹) =
    (((k * d + 1 : ℕ) : ℝ)) ^ ((2 * (k : ℝ))⁻¹)
  rw [Real.rpow_def_of_pos (by positivity)]

/-- For every nonzero $F \in \mathbb{C}[X]$, the $k$-th root of the coefficient $\ell^1$ norm of
$F^k$ converges to $\|F\|_{\mathbb{T}}$ as $k \to \infty$. -/
theorem tendsto_l1Norm_pow_rpow_inv {F : ℂ[X]} (hF : F ≠ 0) :
    Filter.Tendsto (fun k : ℕ ↦ (F ^ k).l1Norm ^ ((k : ℝ)⁻¹))
      Filter.atTop (nhds F.circleSupNorm) := by
  have hF_pos : 0 < F.circleSupNorm := circleSupNorm_pos_iff.mpr hF
  have hupper : Filter.Tendsto
      (fun k : ℕ ↦ (((k * F.natDegree + 1 : ℕ) : ℝ)) ^ ((2 * (k : ℝ))⁻¹) * F.circleSupNorm)
      Filter.atTop (nhds F.circleSupNorm) := by
    simpa using (tendsto_rpow_linear_inv_two_atTop F.natDegree).mul_const F.circleSupNorm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hle : F.circleSupNorm ^ k ≤ (F ^ k).l1Norm :=
      circleSupNorm_pow F k ▸ (F ^ k).circleSupNorm_le_l1Norm
    calc
      F.circleSupNorm = (F.circleSupNorm ^ k) ^ ((k : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hF_pos.le, mul_inv_cancel₀ hkR.ne',
          Real.rpow_one]
      _ ≤ (F ^ k).l1Norm ^ ((k : ℝ)⁻¹) :=
        Real.rpow_le_rpow (pow_nonneg hF_pos.le k) hle (inv_nonneg.mpr hkR.le)
  · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hdeg : ∀ j > k * F.natDegree, (F ^ k).coeff j = 0 := fun j hj ↦
      coeff_eq_zero_of_natDegree_lt (natDegree_pow_le.trans_lt hj)
    have hl1_le : (F ^ k).l1Norm ≤
        Real.sqrt ((k * F.natDegree + 1 : ℕ) : ℝ) * F.circleSupNorm ^ k := by
      calc
        (F ^ k).l1Norm ≤ Real.sqrt (((k * F.natDegree : ℕ) : ℝ) + 1) * (F ^ k).l2Norm :=
          l1Norm_le_sqrt_add_one_mul_l2Norm hdeg
        _ ≤ Real.sqrt (((k * F.natDegree : ℕ) : ℝ) + 1) * (F ^ k).circleSupNorm := by
          gcongr; exact (F ^ k).l2Norm_le_circleSupNorm
        _ = Real.sqrt ((k * F.natDegree + 1 : ℕ) : ℝ) * F.circleSupNorm ^ k := by
          rw [circleSupNorm_pow]; push_cast; rfl
    calc
      (F ^ k).l1Norm ^ ((k : ℝ)⁻¹)
          ≤ (Real.sqrt ((k * F.natDegree + 1 : ℕ) : ℝ) * F.circleSupNorm ^ k) ^ ((k : ℝ)⁻¹) :=
            Real.rpow_le_rpow (F ^ k).l1Norm_nonneg hl1_le (inv_nonneg.mpr hkR.le)
      _ = (Real.sqrt ((k * F.natDegree + 1 : ℕ) : ℝ)) ^ ((k : ℝ)⁻¹) *
            (F.circleSupNorm ^ k) ^ ((k : ℝ)⁻¹) :=
            Real.mul_rpow (Real.sqrt_nonneg _) (pow_nonneg hF_pos.le k)
      _ = (((k * F.natDegree + 1 : ℕ) : ℝ)) ^ ((2 * (k : ℝ))⁻¹) * F.circleSupNorm := by
            have hc : (F.circleSupNorm ^ k) ^ ((k : ℝ)⁻¹) = F.circleSupNorm := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hF_pos.le, mul_inv_cancel₀ hkR.ne',
                Real.rpow_one]
            have hs : (Real.sqrt ((k * F.natDegree + 1 : ℕ) : ℝ)) ^ ((k : ℝ)⁻¹) =
                (((k * F.natDegree + 1 : ℕ) : ℝ)) ^ ((2 * (k : ℝ))⁻¹) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
              congr 1; field_simp [hkR.ne']
            rw [hc, hs]

end L1NormLimit

/-! ### Resultant–Mahler Inequality and Modular Resultant Divisibility -/

section ResultantMahler

/-- Global evaluation bound on $\mathbb{C}$: for all $H \in \mathbb{C}[X]$ and $z \in \mathbb{C}$,
$|H(z)| \le \|H\|_{\mathbb{T}} \max(1, |z|)^{\deg H}$. -/
theorem norm_eval_le_circleSupNorm_mul_max_pow (H : ℂ[X]) (z : ℂ) :
    ‖H.eval z‖ ≤ H.circleSupNorm * max 1 ‖z‖ ^ H.natDegree := by
  rcases le_or_gt ‖z‖ 1 with hz | hz
  · rw [max_eq_left hz, one_pow, mul_one]; exact norm_eval_le_circleSupNorm_of_norm_le_one hz
  · have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    let invZ : Invertible z := invertibleOfNonzero hz0
    have hid := eval₂_reflect_mul_pow (RingHom.id ℂ) z H.natDegree H le_rfl
    simp only [eval₂_id, invOf_eq_inv] at hid
    have hzinv : ‖z⁻¹‖ ≤ 1 := norm_inv z ▸ inv_le_one_of_one_le₀ hz.le
    rw [max_eq_right hz.le, ← hid, norm_mul, norm_pow]
    calc
      ‖(H.reflect H.natDegree).eval z⁻¹‖ * ‖z‖ ^ H.natDegree
          ≤ (H.reflect H.natDegree).circleSupNorm * ‖z‖ ^ H.natDegree := by
            gcongr; exact norm_eval_le_circleSupNorm_of_norm_le_one hzinv
      _ = H.circleSupNorm * ‖z‖ ^ H.natDegree := by rw [← reverse, H.circleSupNorm_reverse]

private lemma multiset_prod_const_mul_pow {s : Multiset ℂ} (c : ℝ) (n : ℕ) :
    (s.map fun z ↦ c * max 1 ‖z‖ ^ n).prod =
      c ^ Multiset.card s * (s.map fun z ↦ max 1 ‖z‖).prod ^ n := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.card_cons, Multiset.map_cons,
      Multiset.prod_cons, pow_succ, mul_pow]; ring

/-- For a monic complex polynomial $f \in \mathbb{C}[X]$ and any $H \in \mathbb{C}[X]$,
$|\mathrm{Res}(f, H)| \le \|H\|_{\mathbb{T}}^{\deg f} M(f)^{\deg H}$. -/
theorem Monic.norm_resultant_le_circleSupNorm_pow_mul_mahlerMeasure_pow {f : ℂ[X]}
    (hf : f.Monic) (H : ℂ[X]) :
    ‖f.resultant H‖ ≤ H.circleSupNorm ^ f.natDegree * f.mahlerMeasure ^ H.natDegree := by
  have hres : f.resultant H = (f.roots.map H.eval).prod := by
    simpa [hf.leadingCoeff] using
      resultant_eq_prod_eval f H H.natDegree le_rfl (IsAlgClosed.splits f)
  have hcard : Multiset.card f.roots = f.natDegree :=
    (IsAlgClosed.splits f).natDegree_eq_card_roots.symm
  have hm : f.mahlerMeasure = (f.roots.map fun z ↦ max 1 ‖z‖).prod := by
    simp [f.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hf.leadingCoeff]
  rw [hres, Multiset.norm_prod_map]
  calc
    (f.roots.map fun z ↦ ‖H.eval z‖).prod
        ≤ (f.roots.map fun z ↦ H.circleSupNorm * max 1 ‖z‖ ^ H.natDegree).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ norm_nonneg _) fun z _ ↦
            norm_eval_le_circleSupNorm_mul_max_pow H z
    _ = H.circleSupNorm ^ f.natDegree * f.mahlerMeasure ^ H.natDegree := by
          rw [multiset_prod_const_mul_pow, hcard, hm]

/-- Resultant–Mahler upper bound for a monic integer polynomial $Q \in \mathbb{Z}[X]$ and any
$H \in \mathbb{C}[X]$: $|\mathrm{Res}(Q, H)| \le \|H\|_{\mathbb{T}}^{\deg Q} M(Q)^{\deg H}$. -/
theorem norm_resultant_le_circleSupNorm_pow_mul_mahlerMeasure_pow {Q : ℤ[X]} (hQ : Q.Monic)
    (H : ℂ[X]) :
    ‖(Q.map (Int.castRingHom ℂ)).resultant H‖ ≤
      H.circleSupNorm ^ Q.natDegree *
        (Q.map (Int.castRingHom ℂ)).mahlerMeasure ^ H.natDegree := by
  simpa [hQ.natDegree_map (Int.castRingHom ℂ)] using
    (hQ.map (Int.castRingHom ℂ)).norm_resultant_le_circleSupNorm_pow_mul_mahlerMeasure_pow H

/-- Modular resultant divisibility: over any commutative ring $R$, if $P \in R[X]$ is monic and
$Q = A P + m S$ in $R[X]$, then $m^{\deg P} \mid \mathrm{Res}(P, Q)$. -/
theorem pow_dvd_resultant_of_sub_eq_mul {R : Type*} [CommRing R] {P Q A S : R[X]}
    (hP : P.Monic) (m : R) (hQ : Q = A * P + C m * S) :
    m ^ P.natDegree ∣ P.resultant Q := by
  let N : ℕ := max Q.natDegree (A.natDegree + P.natDegree)
  have hres1 : P.resultant Q = P.resultant Q P.natDegree N :=
    (hP.resultant_of_le (le_max_left _ _)).symm
  have hQ' : Q = C m * S + P * A := by linear_combination hQ
  rw [hres1, hQ', resultant_add_mul_right P (C m * S) A P.natDegree N (le_max_right _ _) le_rfl,
    resultant_C_mul_right]
  exact dvd_mul_right _ _

private lemma cyclotomic_dvd_of_aeval_eq_zero_of_pow_eq_one {P : ℤ[X]} {z : ℂ} {k : ℕ}
    (hk : 0 < k) (hroot : aeval z P = 0) (hzk : z ^ k = 1) :
    ∃ n : ℕ, 0 < n ∧ cyclotomic n ℤ ∣ P := by
  let n : ℕ := orderOf z
  have hn_pos : 0 < n := (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, hzk⟩).orderOf_pos
  have hcyc_rat : cyclotomic n ℚ = minpoly ℚ z :=
    cyclotomic_eq_minpoly_rat (IsPrimitiveRoot.orderOf z) hn_pos
  have haeval_rat : aeval z (P.map (Int.castRingHom ℚ)) = 0 := by
    have hmap : P.map (Int.castRingHom ℂ) =
        (P.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) := by rw [Polynomial.map_map]; congr 1
    rw [aeval_def, eval₂_eq_eval_map, ← hmap, ← eval₂_eq_eval_map]; simpa [aeval_def] using hroot
  have hdvd_rat : (cyclotomic n ℤ).map (Int.castRingHom ℚ) ∣ P.map (Int.castRingHom ℚ) := by
    rw [map_cyclotomic, hcyc_rat]; exact minpoly.dvd ℚ z haeval_rat
  exact ⟨n, hn_pos, (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast (cyclotomic n ℤ) P
    (cyclotomic.monic n ℤ).isPrimitive).mpr hdvd_rat⟩

/-- If $P \in \mathbb{Z}[X]$ is monic and divisible by no cyclotomic polynomial $\Phi_n$, then
$\mathrm{Res}(P, X^k - 1) \neq 0$ for every $k \ge 1$. -/
theorem resultant_X_pow_sub_one_ne_zero {P : ℤ[X]} (hP : P.Monic)
    (hnocyc : ∀ n : ℕ, 0 < n → ¬ cyclotomic n ℤ ∣ P) {k : ℕ} (hk : 0 < k) :
    P.resultant (X ^ k - 1) ≠ 0 := by
  intro hzero
  let φ : ℤ →+* ℂ := Int.castRingHom ℂ
  have hXk_monic : (X ^ k - 1 : ℤ[X]).Monic := by simpa using monic_X_pow_sub_C (1 : ℤ) hk.ne'
  have hmap_res : (P.map φ).resultant ((X ^ k - 1 : ℤ[X]).map φ) = 0 := by
    rw [resultant_map_of_natDegree_eq φ (hP.natDegree_map φ) (hXk_monic.natDegree_map φ), hzero,
      map_zero]
  have hXk_map : ((X ^ k - 1 : ℤ[X]).map φ) = X ^ k - 1 := by simp
  have hdeg_map : ((X ^ k - 1 : ℤ[X]).map φ).natDegree = (X ^ k - 1 : ℂ[X]).natDegree := by
    rw [hXk_map]
  change (P.map φ).resultant ((X ^ k - 1 : ℤ[X]).map φ) (P.map φ).natDegree
    ((X ^ k - 1 : ℤ[X]).map φ).natDegree = 0 at hmap_res
  rw [hdeg_map, hXk_map] at hmap_res
  have hPc_monic : (P.map φ).Monic := hP.map φ
  have hXkc_monic : (X ^ k - 1 : ℂ[X]).Monic := by simpa using monic_X_pow_sub_C (1 : ℂ) hk.ne'
  rw [resultant_eq_prod_roots_sub _ _ hPc_monic hXkc_monic (IsAlgClosed.splits _)
    (IsAlgClosed.splits _), Multiset.prod_eq_zero_iff, Multiset.mem_map] at hmap_res
  obtain ⟨⟨z, w⟩, hmem, hsub⟩ := hmap_res
  rw [Multiset.mem_product] at hmem
  obtain rfl : z = w := sub_eq_zero.mp hsub
  have hzP : aeval z P = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]; exact (mem_roots hPc_monic.ne_zero).mp hmem.1
  have hzk : z ^ k = 1 := by
    simpa [IsRoot.def, sub_eq_zero] using (mem_roots hXkc_monic.ne_zero).mp hmem.2
  obtain ⟨n, hn_pos, hdvd⟩ := cyclotomic_dvd_of_aeval_eq_zero_of_pow_eq_one hk hzP hzk
  exact hnocyc n hn_pos hdvd

private lemma natDegree_X_pow_sub_one_int (k : ℕ) : (X ^ k - 1 : ℤ[X]).natDegree = k := by
  rw [← C_1 (R := ℤ)]; exact natDegree_X_pow_sub_C (a := (1 : ℤ))

private lemma natDegree_X_pow_add_one_int (k : ℕ) : (X ^ k + 1 : ℤ[X]).natDegree = k := by
  rw [← sub_neg_eq_add, ← C_1 (R := ℤ), ← C_neg]; exact natDegree_X_pow_sub_C (a := (-1 : ℤ))

/-- If $P \in \mathbb{Z}[X]$ is monic and divisible by no cyclotomic polynomial $\Phi_n$, then
$\mathrm{Res}(P, X^k + 1) \neq 0$ for every $k \ge 1$. -/
theorem resultant_X_pow_add_one_ne_zero {P : ℤ[X]} (hP : P.Monic)
    (hnocyc : ∀ n : ℕ, 0 < n → ¬ cyclotomic n ℤ ∣ P) {k : ℕ} (hk : 0 < k) :
    P.resultant (X ^ k + 1) ≠ 0 := by
  have hne := resultant_X_pow_sub_one_ne_zero hP hnocyc (by omega : 0 < 2 * k)
  have hfac : (X ^ (2 * k) - 1 : ℤ[X]) = (X ^ k - 1) * (X ^ k + 1) := by
    rw [mul_comm 2 k, pow_mul]; ring
  have hdeg_eq : (X ^ k - 1 : ℤ[X]).natDegree + (X ^ k + 1 : ℤ[X]).natDegree =
      (X ^ (2 * k) - 1 : ℤ[X]).natDegree := by
    rw [natDegree_X_pow_sub_one_int, natDegree_X_pow_add_one_int, natDegree_X_pow_sub_one_int]
    omega
  have hmul : P.resultant (X ^ (2 * k) - 1) =
      P.resultant (X ^ k - 1) * P.resultant (X ^ k + 1) := by
    have hr := resultant_mul_right P (X ^ k - 1) (X ^ k + 1) P.natDegree le_rfl
    rw [← hfac, hdeg_eq] at hr; exact hr
  exact fun h0 ↦ hne (by rw [hmul, h0, mul_zero])

end ResultantMahler

/-! ### Silverman's Weighted Trigonometric Sum Bound -/

section SilvermanTrig

private lemma norm_pow_sub_pow_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) {a b : ℕ} (hab : a ≤ b) :
    ‖w ^ b - w ^ a‖ = ‖1 - w ^ (b - a)‖ := by
  have hfac : w ^ b - w ^ a = -w ^ a * (1 - w ^ (b - a)) := by
    have hpow : w ^ a * w ^ (b - a) = w ^ b := by rw [← pow_add, Nat.add_sub_of_le hab]
    linear_combination -hpow
  rw [hfac, norm_mul, norm_neg, norm_pow, hw, one_pow, one_mul]

private lemma prod_range_add_one_eq_Icc {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∏ k ∈ Finset.range n, f (k + 1) = ∏ j ∈ Finset.Icc 1 n, f j := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.prod_range_succ, ih, ← Finset.prod_Icc_succ_top (by omega)]

private lemma prod_vandermonde_unit_circle_eq (J : ℕ) {w : ℂ} (hw : ‖w‖ = 1) :
    ‖(Matrix.vandermonde (fun a : Fin (J + 1) ↦ w ^ (a : ℕ))).det‖ =
      ∏ j ∈ Finset.Icc 1 J, ‖1 - w ^ j‖ ^ (J + 1 - j) := by
  have hdet : ∀ n : ℕ,
      ‖(Matrix.vandermonde (fun a : Fin (n + 1) ↦ w ^ (a : ℕ))).det‖ =
        ∏ a : Fin (n + 1), ∏ b ∈ Finset.Ioi a, ‖1 - w ^ ((b : ℕ) - (a : ℕ))‖ := fun n ↦ by
    rw [Matrix.det_vandermonde, norm_prod]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [norm_prod]
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    rw [Finset.mem_Ioi, Fin.lt_def] at hb
    exact norm_pow_sub_pow_of_norm_eq_one hw hb.le
  rw [hdet J]
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Fin.prod_univ_succ]
    have hhead :
        (∏ b ∈ Finset.Ioi (0 : Fin (J + 2)), ‖1 - w ^ ((b : ℕ) - ((0 : Fin (J + 2)) : ℕ))‖) =
          ∏ j ∈ Finset.Icc 1 (J + 1), ‖1 - w ^ j‖ := by
      have hIoi : (Finset.Ioi (0 : Fin (J + 2))) = Finset.univ.map (Fin.succEmb (J + 1)) := by
        ext x
        simp only [Finset.mem_Ioi, Finset.mem_map, Finset.mem_univ, true_and, Fin.coe_succEmb]
        exact ⟨fun hx ↦ ⟨x.pred hx.ne', Fin.succ_pred x hx.ne'⟩,
          fun ⟨y, hy⟩ ↦ hy ▸ Fin.succ_pos y⟩
      rw [hIoi, Finset.prod_map]
      simp only [Fin.coe_succEmb, Fin.val_succ, Fin.val_zero, Nat.sub_zero]
      rw [Fin.prod_univ_eq_prod_range (fun k : ℕ ↦ ‖1 - w ^ (k + 1)‖) (J + 1)]
      exact prod_range_add_one_eq_Icc (fun j ↦ ‖1 - w ^ j‖) (J + 1)
    have htail :
        (∏ i : Fin (J + 1), ∏ b ∈ Finset.Ioi i.succ, ‖1 - w ^ ((b : ℕ) - (i.succ : ℕ))‖) =
          ∏ i : Fin (J + 1), ∏ b ∈ Finset.Ioi i, ‖1 - w ^ ((b : ℕ) - (i : ℕ))‖ := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hmap : Finset.Ioi i.succ = (Finset.Ioi i).map (Fin.succEmb (J + 1)) := by
        ext x
        simp only [Finset.mem_Ioi, Finset.mem_map, Fin.coe_succEmb]
        refine ⟨fun hx ↦ ?_, fun ⟨y, hy, hyx⟩ ↦ hyx ▸ Fin.succ_lt_succ_iff.mpr hy⟩
        have hx0 : x ≠ 0 := ((Fin.succ_pos i).trans hx).ne'
        exact ⟨x.pred hx0, by rwa [← Fin.succ_lt_succ_iff, Fin.succ_pred], Fin.succ_pred x hx0⟩
      rw [hmap, Finset.prod_map]; simp
    rw [hhead, htail, ih, Finset.prod_Icc_succ_top (by omega : 1 ≤ J + 1),
      Finset.prod_Icc_succ_top (by omega : 1 ≤ J + 1),
      show J + 1 + 1 - (J + 1) = 1 by omega, pow_one,
      mul_right_comm _ ‖1 - w ^ (J + 1)‖ _, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [← pow_succ', show J + 1 - j + 1 = J + 1 + 1 - j by omega]

/-- Multiplicative Vandermonde–Hadamard bound on the closed unit disk: for all $J \in \mathbb{N}$
and $z \in \mathbb{C}$ with $|z| \le 1$,
$\prod_{j=1}^J |1 - z^j|^{J + 1 - j} \le (J + 1)^{(J + 1)/2}$. -/
theorem prod_norm_one_sub_pow_le {J : ℕ} {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∏ j ∈ Finset.Icc 1 J, ‖1 - z ^ j‖ ^ (J + 1 - j) ≤ ((J : ℝ) + 1) ^ (((J : ℝ) + 1) / 2) := by
  let Q : ℂ[X] := ∏ j ∈ Finset.Icc 1 J, (1 - X ^ j) ^ (J + 1 - j)
  have hQ_eval : ∀ u : ℂ, ‖Q.eval u‖ = ∏ j ∈ Finset.Icc 1 J, ‖1 - u ^ j‖ ^ (J + 1 - j) :=
    fun u ↦ by simp [Q, eval_prod, norm_prod]
  have hQ_circle : Q.circleSupNorm ≤ ((J : ℝ) + 1) ^ (((J : ℝ) + 1) / 2) := by
    refine circleSupNorm_le_iff.mpr fun w hw ↦ ?_
    rw [hQ_eval, ← prod_vandermonde_unit_circle_eq J hw]
    let M := Matrix.vandermonde (fun a : Fin (J + 1) ↦ w ^ (a : ℕ))
    have hrow : ∀ a : Fin (J + 1),
        Real.sqrt (∑ k : Fin (J + 1), ‖M a k‖ ^ 2) = Real.sqrt ((J : ℝ) + 1) := fun a ↦ by
      have h1 : ∀ k : Fin (J + 1), ‖M a k‖ ^ 2 = 1 := fun k ↦ by
        simp [M, Matrix.vandermonde_apply, norm_pow, hw]
      simp [h1]
    calc
      ‖M.det‖ ≤ ∏ a : Fin (J + 1), Real.sqrt (∑ k : Fin (J + 1), ‖M a k‖ ^ 2) :=
        Matrix.norm_det_le_prod_row_l2 M
      _ = (Real.sqrt ((J : ℝ) + 1)) ^ (J + 1) := by simp [hrow]
      _ = ((J : ℝ) + 1) ^ (((J : ℝ) + 1) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        push_cast; ring_nf
  rw [← hQ_eval z]
  exact (norm_eval_le_circleSupNorm_of_norm_le_one hz).trans hQ_circle

/-- Silverman's Fejér-weighted logarithmic bound on the closed unit disk: for every
$J \in \mathbb{N}$ and $z \in \mathbb{C}$ with $|z| \le 1$ and $z^j \neq 1$ for $1 \le j \le J$,
$\sum_{j=1}^J (1 - \frac{j}{J+1}) \log |1 - z^j| \le \frac{1}{2} \log(\frac{J}{2} + 1) +
\frac{1}{2}$. -/
theorem silverman_weighted_log_one_sub_pow_le {J : ℕ} {z : ℂ} (hz : ‖z‖ ≤ 1)
    (hz1 : ∀ j ∈ Finset.Icc 1 J, z ^ j ≠ 1) :
    ∑ j ∈ Finset.Icc 1 J, (1 - (j : ℝ) / ((J : ℝ) + 1)) * Real.log ‖1 - z ^ j‖ ≤
      (1 / 2 : ℝ) * Real.log ((J : ℝ) / 2 + 1) + 1 / 2 := by
  have hprod_pos : 0 < ∏ j ∈ Finset.Icc 1 J, ‖1 - z ^ j‖ ^ (J + 1 - j) :=
    Finset.prod_pos fun j hj ↦ pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hz1 j hj).symm)) _
  have hlog_le := Real.log_le_log hprod_pos (prod_norm_one_sub_pow_le hz)
  have hlhs : Real.log (∏ j ∈ Finset.Icc 1 J, ‖1 - z ^ j‖ ^ (J + 1 - j)) =
      ∑ j ∈ Finset.Icc 1 J, ((J + 1 - j : ℕ) : ℝ) * Real.log ‖1 - z ^ j‖ := by
    rw [Real.log_prod fun j hj ↦ pow_ne_zero _ (norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr (hz1 j hj).symm))]
    exact Finset.sum_congr rfl fun j _ ↦ Real.log_pow _ _
  rw [hlhs, Real.log_rpow (by positivity)] at hlog_le
  have hJ1_pos : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  have hdiv : ∑ j ∈ Finset.Icc 1 J, (1 - (j : ℝ) / ((J : ℝ) + 1)) * Real.log ‖1 - z ^ j‖ ≤
      (1 / 2 : ℝ) * Real.log ((J : ℝ) + 1) := by
    have heq_sum :
        ∑ j ∈ Finset.Icc 1 J, (1 - (j : ℝ) / ((J : ℝ) + 1)) * Real.log ‖1 - z ^ j‖ =
          (∑ j ∈ Finset.Icc 1 J, ((J + 1 - j : ℕ) : ℝ) * Real.log ‖1 - z ^ j‖) /
            ((J : ℝ) + 1) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      field_simp [hJ1_pos.ne']
    rw [heq_sum, div_le_iff₀ hJ1_pos]; linarith
  have hexp_bound : (J : ℝ) + 1 ≤ ((J : ℝ) / 2 + 1) * Real.exp 1 := by
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hhalf : 0 < (J : ℝ) / 2 + 1 := by positivity
    nlinarith
  have hlog_bound : Real.log ((J : ℝ) + 1) ≤ Real.log ((J : ℝ) / 2 + 1) + 1 :=
    (Real.log_le_log hJ1_pos hexp_bound).trans_eq
      (by rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp])
  linarith

end SilvermanTrig

/-! ### Borwein–Dobrowolski–Mossinghoff Congruence Theorem -/

section BorweinDobrowolskiMossinghoff

/-- The explicit Borwein–Dobrowolski–Mossinghoff constant $c_m$ governing the Mahler measure lower
bound for cyclotomic-free monic polynomials with coefficients congruent to $1 \pmod m$:
$c_2 = \frac{1}{4}\log 5$ and $c_m = \log(\frac{1}{2}\sqrt{m^2 + 1})$ for $m \neq 2$. -/
noncomputable def borweinConst (m : ℕ) : ℝ :=
  if m = 2 then Real.log 5 / 4 else Real.log (Real.sqrt ((m : ℝ) ^ 2 + 1) / 2)

/-- Unfolding identity for `Polynomial.borweinConst`. -/
theorem borweinConst_def (m : ℕ) :
    borweinConst m =
      if m = 2 then Real.log 5 / 4 else Real.log (Real.sqrt ((m : ℝ) ^ 2 + 1) / 2) := by rfl

/-- Value of `borweinConst` at `m = 2`: `Real.log 5 / 4`. -/
@[simp, grind =]
theorem borweinConst_two : borweinConst 2 = Real.log 5 / 4 := by
  simp [borweinConst]

/-- Value of `borweinConst m` when `m ≠ 2`. -/
theorem borweinConst_of_ne_two {m : ℕ} (hm : m ≠ 2) :
    borweinConst m = Real.log (Real.sqrt ((m : ℝ) ^ 2 + 1) / 2) := by
  simp [borweinConst, hm]

private lemma sqrt_pow_eq {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = Real.sqrt x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg hx n), ih, pow_succ]

private lemma sqrt_four_eq_two : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- For every modulus $m \ge 2$, `borweinConst m` is strictly positive. -/
theorem borweinConst_pos {m : ℕ} (hm : 2 ≤ m) : 0 < borweinConst m := by
  by_cases hm2 : m = 2
  · subst hm2; rw [borweinConst_two]
    exact div_pos (Real.log_pos (by norm_num)) (by norm_num)
  · rw [borweinConst_of_ne_two hm2]
    have hmR : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
    have hgt : 1 < Real.sqrt ((m : ℝ) ^ 2 + 1) / 2 := by
      rw [lt_div_iff₀ (by norm_num), one_mul, ← sqrt_four_eq_two]
      exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith)
    exact Real.log_pos hgt

private lemma circleSupNorm_one_sub_pow_mul_one_add_pow_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (k : ℕ) :
    ((1 - X ^ k : ℂ[X]) ^ a * (1 + X ^ k) ^ b).circleSupNorm ≤
      2 ^ (a + b) * Real.sqrt (((a : ℝ) ^ a * (b : ℝ) ^ b) / ((a + b : ℕ) : ℝ) ^ (a + b)) := by
  let D : ℕ := a + b
  have haR : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hbR : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hDR : (0 : ℝ) < D := by positivity
  refine circleSupNorm_le_iff.mpr fun z hz ↦ ?_
  let w : ℂ := z ^ k
  have hw : ‖w‖ = 1 := by simp [w, hz]
  have hpar : ‖(1 : ℂ) + w‖ ^ 2 + ‖(1 : ℂ) - w‖ ^ 2 = 4 := by
    have hp := parallelogram_law_with_norm ℝ (1 : ℂ) w
    rw [norm_one, hw] at hp; linarith
  let u : ℝ := ‖(1 : ℂ) - w‖ ^ 2 / 4
  have hu0 : 0 ≤ u := by positivity
  have hu1 : 0 ≤ 1 - u := by
    have h1u : 1 - u = ‖(1 : ℂ) + w‖ ^ 2 / 4 := by dsimp [u]; linarith
    rw [h1u]; positivity
  have hsub_sq : ‖(1 : ℂ) - w‖ ^ 2 = 4 * u := by dsimp [u]; ring
  have hadd_sq : ‖(1 : ℂ) + w‖ ^ 2 = 4 * (1 - u) := by dsimp [u]; linarith
  have hamgm : (u / a) ^ a * ((1 - u) / b) ^ b ≤ (1 / (D : ℝ)) ^ D := by
    have hw_sum : (a : ℝ) / D + (b : ℝ) / D = 1 := by dsimp [D]; push_cast; field_simp [hDR.ne']
    have hgm := Real.geom_mean_le_arith_mean2_weighted
      (div_nonneg haR.le hDR.le) (div_nonneg hbR.le hDR.le)
      (div_nonneg hu0 haR.le) (div_nonneg hu1 hbR.le) hw_sum
    have hrhs_gm : ((a : ℝ) / D) * (u / a) + ((b : ℝ) / D) * ((1 - u) / b) = 1 / (D : ℝ) := by
      field_simp [haR.ne', hbR.ne', hDR.ne']; ring
    rw [hrhs_gm] at hgm
    have hpow := pow_le_pow_left₀ (by positivity) hgm D
    have hp1 : ((u / a) ^ ((a : ℝ) / D)) ^ D = (u / a) ^ a := by
      rw [← Real.rpow_natCast _ D, ← Real.rpow_mul (div_nonneg hu0 haR.le),
        div_mul_cancel₀ _ hDR.ne', Real.rpow_natCast]
    have hp2 : (((1 - u) / b) ^ ((b : ℝ) / D)) ^ D = ((1 - u) / b) ^ b := by
      rw [← Real.rpow_natCast _ D, ← Real.rpow_mul (div_nonneg hu1 hbR.le),
        div_mul_cancel₀ _ hDR.ne', Real.rpow_natCast]
    rwa [mul_pow, hp1, hp2] at hpow
  have hu_prod : u ^ a * (1 - u) ^ b ≤ ((a : ℝ) ^ a * (b : ℝ) ^ b) / (D : ℝ) ^ D := by
    have hab_pos : 0 < (a : ℝ) ^ a * (b : ℝ) ^ b := by positivity
    have hmul := mul_le_mul_of_nonneg_right hamgm hab_pos.le
    have hident : ∀ x y : ℝ, (x / a) ^ a * (y / b) ^ b * ((a : ℝ) ^ a * (b : ℝ) ^ b) =
        x ^ a * y ^ b := fun x y ↦ by
      rw [div_pow, div_pow, mul_mul_mul_comm, div_mul_cancel₀ _ (pow_ne_zero a haR.ne'),
        div_mul_cancel₀ _ (pow_ne_zero b hbR.ne')]
    have hrhs : (1 / (D : ℝ)) ^ D * ((a : ℝ) ^ a * (b : ℝ) ^ b) =
        ((a : ℝ) ^ a * (b : ℝ) ^ b) / (D : ℝ) ^ D := by rw [one_div_pow]; ring
    rwa [hident u (1 - u), hrhs] at hmul
  have heval_sq : ‖(((1 - X ^ k : ℂ[X]) ^ a * (1 + X ^ k) ^ b).eval z)‖ ^ 2 ≤
      (2 ^ D * Real.sqrt (((a : ℝ) ^ a * (b : ℝ) ^ b) / (D : ℝ) ^ D)) ^ 2 := by
    have hev : ‖(((1 - X ^ k : ℂ[X]) ^ a * (1 + X ^ k) ^ b).eval z)‖ ^ 2 =
        (4 : ℝ) ^ D * (u ^ a * (1 - u) ^ b) := by
      simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_one, eval_X, norm_mul, norm_pow]
      change (‖(1 : ℂ) - w‖ ^ a * ‖(1 : ℂ) + w‖ ^ b) ^ 2 = (4 : ℝ) ^ D * (u ^ a * (1 - u) ^ b)
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm a 2, mul_comm b 2, pow_mul, pow_mul,
        hsub_sq, hadd_sq, mul_pow, mul_pow]
      dsimp [D]; rw [pow_add]; ring
    rw [hev, mul_pow, Real.sq_sqrt (by positivity),
      show ((2 : ℝ) ^ D) ^ 2 = (4 : ℝ) ^ D by rw [← pow_mul, mul_comm D 2, pow_mul]; norm_num]
    exact mul_le_mul_of_nonneg_left hu_prod (by positivity)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp heval_sq

private lemma natDegree_one_sub_pow_mul_one_add_pow_le (a b k : ℕ) :
    (((1 - X ^ k : ℂ[X]) ^ a * (1 + X ^ k) ^ b)).natDegree ≤ (a + b) * k := by
  have h1 : (1 - X ^ k : ℂ[X]).natDegree ≤ k := (natDegree_sub_le 1 (X ^ k)).trans (by simp)
  have h2 : (1 + X ^ k : ℂ[X]).natDegree ≤ k := (natDegree_add_le 1 (X ^ k)).trans (by simp)
  calc
    (((1 - X ^ k : ℂ[X]) ^ a * (1 + X ^ k) ^ b)).natDegree
        ≤ a * (1 - X ^ k : ℂ[X]).natDegree + b * (1 + X ^ k : ℂ[X]).natDegree :=
          natDegree_mul_le.trans (add_le_add natDegree_pow_le natDegree_pow_le)
    _ ≤ a * k + b * k := by gcongr
    _ = (a + b) * k := (add_mul a b k).symm

private lemma monic_norm_resultant_one_sub_pow_mul_one_add_pow {f : ℂ[X]} (hf : f.Monic)
    (a b k : ℕ) :
    ‖f.resultant ((1 - X ^ k) ^ a * (1 + X ^ k) ^ b)‖ =
      ‖f.resultant (X ^ k - 1)‖ ^ a * ‖f.resultant (X ^ k + 1)‖ ^ b := by
  have hres : ∀ g : ℂ[X], ‖f.resultant g‖ = (f.roots.map fun z ↦ ‖g.eval z‖).prod := fun g ↦ by
    have hr : f.resultant g = (f.roots.map g.eval).prod := by
      simpa [hf.leadingCoeff] using
        resultant_eq_prod_eval f g g.natDegree le_rfl (IsAlgClosed.splits f)
    rw [hr, Multiset.norm_prod_map]
  rw [hres, hres, hres]
  have hmap : (f.roots.map fun z ↦ ‖(((1 - X ^ k : ℂ[X]) ^ a * (1 + X ^ k) ^ b).eval z)‖) =
      f.roots.map fun z ↦ ‖(X ^ k - 1 : ℂ[X]).eval z‖ ^ a * ‖(X ^ k + 1 : ℂ[X]).eval z‖ ^ b := by
    refine Multiset.map_congr rfl fun z _ ↦ ?_
    simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_one, eval_X, norm_mul, norm_pow]
    rw [norm_sub_rev (1 : ℂ) (z ^ k), add_comm (1 : ℂ) (z ^ k)]
  rw [hmap, Multiset.prod_map_mul, Multiset.prod_map_pow, Multiset.prod_map_pow]

private lemma exists_C_mul_of_forall_dvd_coeff {P : ℤ[X]} {m : ℤ}
    (h : ∀ k : ℕ, m ∣ P.coeff k) : ∃ S : ℤ[X], P = C m * S := by
  refine ⟨∑ k ∈ P.support, monomial k (P.coeff k / m), ?_⟩
  ext k; rw [coeff_C_mul, finsetSum_coeff]; simp_rw [coeff_monomial_apply]; rw [Finset.sum_ite_eq]
  by_cases hk : k ∈ P.support
  · simp only [hk, ↓reduceIte]; exact (Int.mul_ediv_cancel' (h k)).symm
  · simp [hk, notMem_support_iff.mp hk]

private lemma X_sub_one_mul_eq_X_pow_sub_one_add_C_mul {P : ℤ[X]} {m : ℤ}
    (hcong : ∀ j ≤ P.natDegree, P.coeff j ≡ 1 [ZMOD m]) :
    ∃ B : ℤ[X], (X - 1) * P = (X ^ (P.natDegree + 1) - 1) + C m * B := by
  have hdvd : ∀ j : ℕ, m ∣ (P - geomSeriesPoly (P.natDegree + 1)).coeff j := fun j ↦ by
    rw [coeff_sub, coeff_geomSeriesPoly]
    by_cases hj : j ≤ P.natDegree
    · rw [ite_eq_left_iff.mpr (by omega)]; exact (hcong j hj).symm.dvd
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), ite_eq_right_iff.mpr (by omega), sub_zero]
      exact dvd_zero m
  obtain ⟨S₀, hS₀⟩ := exists_C_mul_of_forall_dvd_coeff hdvd
  refine ⟨(X - 1) * S₀, ?_⟩
  have hP_eq : P = geomSeriesPoly (P.natDegree + 1) + C m * S₀ := by linear_combination hS₀
  calc
    (X - 1) * P = (X - 1) * (geomSeriesPoly (P.natDegree + 1) + C m * S₀) := by
      conv_lhs => rw [hP_eq]
    _ = (X ^ (P.natDegree + 1) - 1) + C m * ((X - 1) * S₀) := by
      rw [mul_add, X_sub_one_mul_geomSeriesPoly]; ring

private lemma comp_neg_X_eq_add_two_mul (B : ℤ[X]) :
    ∃ B₁ : ℤ[X], B.comp (-X) = B + C 2 * B₁ := by
  have hdvd : ∀ k : ℕ, (2 : ℤ) ∣ (B.comp (-X) - B).coeff k := fun k ↦ by
    have hc : (B.comp (-X)).coeff k = B.coeff k * (-1 : ℤ) ^ k := by
      rw [show (-X : ℤ[X]) = C (-1 : ℤ) * X by simp, comp_C_mul_X_coeff]
    rw [coeff_sub, hc, show B.coeff k * (-1 : ℤ) ^ k - B.coeff k =
      B.coeff k * ((-1 : ℤ) ^ k - 1) by ring]
    rcases Nat.even_or_odd' k with ⟨q, rfl | rfl⟩
    · rw [pow_mul]; norm_num
    · rw [pow_add, pow_mul]; norm_num
  obtain ⟨B₁, hB₁⟩ := exists_C_mul_of_forall_dvd_coeff hdvd
  exact ⟨B₁, by linear_combination hB₁⟩

private lemma contract_two_C_mul (c : ℤ) (W : ℤ[X]) :
    contract 2 (C c * W) = C c * contract 2 W := by
  ext n; rw [coeff_contract two_ne_zero, coeff_C_mul, coeff_C_mul, coeff_contract two_ne_zero]

private lemma multiset_graeffe_prod (s : Multiset ℂ) :
    (-1 : ℂ[X]) ^ Multiset.card s * (s.map fun a ↦ X - C a).prod *
        ((s.map fun a ↦ X - C a).prod).comp (-X) =
      expand ℂ 2 ((s.map fun a ↦ X - C (a ^ 2)).prod) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.prod_cons, mul_comp, sub_comp,
      X_comp, C_comp, map_mul]
    have hexp_a : expand ℂ 2 (X - C (a ^ 2) : ℂ[X]) =
        (-1 : ℂ[X]) * (X - C a) * (-X - C a) := by
      simp only [map_sub, expand_X, expand_C]; rw [C_pow]; ring
    rw [hexp_a, ← ih, pow_succ]; ring

private lemma graeffe_complex_factorization {P Q : ℤ[X]} (hP : P.Monic)
    (hexp : expand ℤ 2 Q = (-1 : ℤ[X]) ^ P.natDegree * P * P.comp (-X)) :
    let φ := Int.castRingHom ℂ
    Q.Monic ∧ Q.natDegree = P.natDegree ∧
      Q.map φ = (((P.map φ).roots).map fun a ↦ X - C (a ^ 2)).prod ∧
      (Q.map φ).mahlerMeasure = (P.map φ).mahlerMeasure ^ 2 := by
  intro φ
  let Pc : ℂ[X] := P.map φ
  let Qc : ℂ[X] := Q.map φ
  have hPc_monic : Pc.Monic := hP.map φ
  have hPc_deg : Pc.natDegree = P.natDegree := hP.natDegree_map φ
  let s : Multiset ℂ := Pc.roots
  have hs_card : Multiset.card s = P.natDegree :=
    (IsAlgClosed.splits Pc).natDegree_eq_card_roots.symm.trans hPc_deg
  have hPc_prod : Pc = (s.map fun a ↦ X - C a).prod :=
    (IsAlgClosed.splits Pc).eq_prod_roots_of_monic hPc_monic
  have hQc_prod : Qc = (s.map fun a ↦ X - C (a ^ 2)).prod := by
    apply expand_injective (R := ℂ) two_pos
    have hmap_exp : expand ℂ 2 Qc = (expand ℤ 2 Q).map φ := by
      ext k; simp [Qc, coeff_expand two_pos]
    rw [hmap_exp, hexp]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one,
      Polynomial.map_comp, map_X, ← hs_card]
    change (-1 : ℂ[X]) ^ Multiset.card s * Pc * Pc.comp (-X) = _
    rw [hPc_prod, multiset_graeffe_prod]
  have hQc_monic : Qc.Monic :=
    hQc_prod ▸ monic_multiset_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hQc_deg : Qc.natDegree = P.natDegree := by
    rw [hQc_prod, natDegree_multiset_prod_of_monic _ fun f hf ↦ by
      rw [Multiset.mem_map] at hf; obtain ⟨a, _, rfl⟩ := hf; exact monic_X_sub_C (a ^ 2)]
    rw [Multiset.map_map]; simp only [Function.comp_apply, natDegree_X_sub_C,
      Multiset.map_const', Multiset.sum_replicate, smul_eq_mul, mul_one, hs_card]
  have hQ_deg : Q.natDegree = P.natDegree := by
    rwa [natDegree_map_eq_of_injective (RingHom.injective_int φ)] at hQc_deg
  have hQ_monic : Q.Monic := by
    have hlc : (Q.leadingCoeff : ℂ) = 1 := by
      have := hQc_monic.leadingCoeff
      rwa [leadingCoeff_map_of_injective (RingHom.injective_int φ)] at this
    exact_mod_cast hlc
  have hQ_mahler : Qc.mahlerMeasure = Pc.mahlerMeasure ^ 2 := by
    rw [hQc_prod, hPc_prod, prod_mahlerMeasure_eq_mahlerMeasure_prod,
      prod_mahlerMeasure_eq_mahlerMeasure_prod, Multiset.map_map, Multiset.map_map,
      ← Multiset.prod_map_pow]
    congr 1; refine Multiset.map_congr rfl fun a _ ↦ ?_
    simp only [Function.comp_apply, mahlerMeasure_X_sub_C, norm_pow]
    rcases le_or_gt ‖a‖ 1 with hle | hgt
    · rw [max_eq_left (by nlinarith [norm_nonneg a]), max_eq_left hle, one_pow]
    · rw [max_eq_right (by nlinarith), max_eq_right hgt.le]
  exact ⟨hQ_monic, hQ_deg, hQc_prod, hQ_mahler⟩

private lemma graeffe_mod_four_divisibility {P Q : ℤ[X]} (hQ_monic : Q.Monic)
    (hQ_deg : Q.natDegree = P.natDegree)
    (hexp_Q : expand ℤ 2 Q = (-1 : ℤ[X]) ^ P.natDegree * P * P.comp (-X))
    (hcong : ∀ j ≤ P.natDegree, P.coeff j ≡ 1 [ZMOD (2 : ℤ)]) :
    (4 : ℤ) ^ P.natDegree ∣ Q.resultant (X ^ (P.natDegree + 1) - 1) ∧
      (2 : ℤ) ^ P.natDegree ∣ Q.resultant (X ^ (P.natDegree + 1) + 1) := by
  let d : ℕ := P.natDegree
  obtain ⟨B, hB⟩ := X_sub_one_mul_eq_X_pow_sub_one_add_C_mul hcong
  have hB_neg : (-X - 1) * P.comp (-X) = ((-X) ^ (d + 1) - 1) + C 2 * B.comp (-X) := by
    simpa [sub_comp, add_comp, mul_comp, pow_comp, C_comp, X_comp, one_comp] using
      congrArg (fun G : ℤ[X] ↦ G.comp (-X)) hB
  let U : ℤ[X] := X ^ (d + 1) - 1
  let U' : ℤ[X] := (-X) ^ (d + 1) - 1
  obtain ⟨B₁, hB₁⟩ := comp_neg_X_eq_add_two_mul B
  obtain ⟨U₁, hU₁⟩ := comp_neg_X_eq_add_two_mul U
  have hU'_eq : U' = U + C 2 * U₁ := by
    have hcompU : U.comp (-X) = U' := by simp [U, U', sub_comp, pow_comp, X_comp, one_comp]
    rwa [← hcompU]
  have hexp_X1Q : ∃ W : ℤ[X],
      expand ℤ 2 ((X - 1) * Q) = (-1 : ℤ[X]) ^ (d + 1) * U * U' + C 4 * W := by
    have hlhs : expand ℤ 2 ((X - 1) * Q) =
        (-1 : ℤ[X]) ^ (d + 1) * (((X - 1) * P) * ((-X - 1) * P.comp (-X))) := by
      rw [map_mul, show expand ℤ 2 (X - 1 : ℤ[X]) = X ^ 2 - 1 by simp [expand_X], hexp_Q]
      dsimp [d]; rw [pow_succ]; ring
    rw [hlhs, hB, hB_neg]
    change ∃ W : ℤ[X], (-1 : ℤ[X]) ^ (d + 1) * ((U + C 2 * B) * (U' + C 2 * B.comp (-X))) =
      (-1 : ℤ[X]) ^ (d + 1) * U * U' + C 4 * W
    refine ⟨(-1 : ℤ[X]) ^ (d + 1) * (U * B + U * B₁ + U₁ * B + B * B.comp (-X)), ?_⟩
    rw [hB₁, hU'_eq]; simp only [map_ofNat]; ring
  obtain ⟨W, hW⟩ := hexp_X1Q
  rcases Nat.even_or_odd' d with ⟨m, hd_eq | hd_eq⟩
  · have hUU' : (-1 : ℤ[X]) ^ (d + 1) * U * U' = expand ℤ 2 (X ^ (d + 1) - 1) := by
      have hsign1 : (-1 : ℤ[X]) ^ (d + 1) = -1 := by rw [hd_eq, pow_add, pow_mul]; norm_num
      have hneg_pow : (-X : ℤ[X]) ^ (d + 1) = -X ^ (d + 1) := Odd.neg_pow ⟨m, by omega⟩ X
      dsimp [U, U']; rw [hsign1, hneg_pow]; simp only [map_sub, map_pow, expand_X, map_one]
      rw [← pow_mul, mul_comm 2 (d + 1), pow_mul]; ring
    rw [hUU'] at hW
    have hcon := congrArg (contract 2) hW
    rw [contract_expand 2 two_ne_zero, contract_add two_ne_zero, contract_expand 2 two_ne_zero,
      contract_two_C_mul] at hcon
    have hsub4 : (X ^ (d + 1) - 1 : ℤ[X]) = (X - 1) * Q + C 4 * (-contract 2 W) := by
      simp only [map_ofNat] at hcon ⊢; linear_combination -hcon
    have hadd2 : (X ^ (d + 1) + 1 : ℤ[X]) =
        (X - 1) * Q + C 2 * (1 - C 2 * contract 2 W) := by
      simp only [map_ofNat] at hcon ⊢; linear_combination -hcon
    exact ⟨by (conv_lhs => rw [← hQ_deg]); exact pow_dvd_resultant_of_sub_eq_mul hQ_monic 4 hsub4,
      by (conv_lhs => rw [← hQ_deg]); exact pow_dvd_resultant_of_sub_eq_mul hQ_monic 2 hadd2⟩
  · let k : ℕ := m + 1
    have hdk : d + 1 = 2 * k := by omega
    have hUU' : (-1 : ℤ[X]) ^ (d + 1) * U * U' = expand ℤ 2 ((X ^ k - 1) ^ 2) := by
      have hsign1 : (-1 : ℤ[X]) ^ (d + 1) = 1 := by rw [hdk, pow_mul]; norm_num
      have hneg_pow : (-X : ℤ[X]) ^ (d + 1) = X ^ (d + 1) := by
        rw [hdk, pow_mul, neg_sq, ← pow_mul]
      dsimp [U, U']; rw [hsign1, hneg_pow, hdk]
      simp only [map_pow, map_sub, expand_X, map_one]; rw [← pow_mul]; ring
    rw [hUU'] at hW
    have hcon := congrArg (contract 2) hW
    rw [contract_expand 2 two_ne_zero, contract_add two_ne_zero, contract_expand 2 two_ne_zero,
      contract_two_C_mul] at hcon
    have hsq_sub : ((X ^ k - 1 : ℤ[X]) ^ 2) = (X - 1) * Q + C 4 * (-contract 2 W) := by
      simp only [map_ofNat] at hcon ⊢; linear_combination -hcon
    have hsq_add : ((X ^ k + 1 : ℤ[X]) ^ 2) = (X - 1) * Q + C 4 * (X ^ k - contract 2 W) := by
      simp only [map_ofNat] at hcon ⊢; linear_combination -hcon
    have hadd2 : (X ^ (d + 1) + 1 : ℤ[X]) =
        (X - 1) * Q + C 2 * (X ^ k - C 2 * contract 2 W) := by
      rw [show (X ^ (d + 1) : ℤ[X]) = (X ^ k) ^ 2 by rw [hdk, mul_comm 2 k, pow_mul]]
      simp only [map_ofNat] at hcon ⊢; linear_combination -hcon
    have hres_sq : ∀ G : ℤ[X], G.Monic → Q.resultant (G ^ 2) = Q.resultant G ^ 2 :=
      fun G hGm ↦ by
        have hdegG2 : G.natDegree + G.natDegree = (G ^ 2).natDegree := by
          rw [sq, hGm.natDegree_mul hGm]
        have hr := resultant_mul_right Q G G Q.natDegree le_rfl
        rw [← sq, hdegG2] at hr; exact hr.trans (sq (Q.resultant G)).symm
    have hk_pos : 0 < k := by omega
    have hmon_sub : (X ^ k - 1 : ℤ[X]).Monic := by
      simpa using monic_X_pow_sub_C (1 : ℤ) hk_pos.ne'
    have hmon_add : (X ^ k + 1 : ℤ[X]).Monic := by
      simpa [sub_neg_eq_add] using monic_X_pow_sub_C (-1 : ℤ) hk_pos.ne'
    have hsq_dvd_imp : ∀ {a b : ℤ}, a ^ 2 ∣ b ^ 2 → a ∣ b := fun hab ↦ by
      rw [← Int.natAbs_dvd_natAbs] at hab ⊢; rw [Int.natAbs_pow, Int.natAbs_pow] at hab
      exact (Nat.pow_dvd_pow_iff two_ne_zero).mp hab
    have hdvd1 : (2 : ℤ) ^ d ∣ Q.resultant (X ^ k - 1) := hsq_dvd_imp <| by
      rw [← pow_mul, mul_comm d 2, pow_mul, show (2 : ℤ) ^ 2 = 4 by norm_num,
        ← hres_sq _ hmon_sub]
      dsimp [d]; (conv_lhs => rw [← hQ_deg])
      exact pow_dvd_resultant_of_sub_eq_mul hQ_monic 4 hsq_sub
    have hdvd2 : (2 : ℤ) ^ d ∣ Q.resultant (X ^ k + 1) := hsq_dvd_imp <| by
      rw [← pow_mul, mul_comm d 2, pow_mul, show (2 : ℤ) ^ 2 = 4 by norm_num,
        ← hres_sq _ hmon_add]
      dsimp [d]; (conv_lhs => rw [← hQ_deg])
      exact pow_dvd_resultant_of_sub_eq_mul hQ_monic 4 hsq_add
    have hmul_res : Q.resultant (X ^ (d + 1) - 1) =
        Q.resultant (X ^ k - 1) * Q.resultant (X ^ k + 1) := by
      have hfac : (X ^ (d + 1) - 1 : ℤ[X]) = (X ^ k - 1) * (X ^ k + 1) := by
        rw [hdk, mul_comm 2 k, pow_mul]; ring
      have hdeg12 : (X ^ k - 1 : ℤ[X]).natDegree + (X ^ k + 1 : ℤ[X]).natDegree =
          (X ^ (d + 1) - 1 : ℤ[X]).natDegree := by
        rw [natDegree_X_pow_sub_one_int, natDegree_X_pow_add_one_int, natDegree_X_pow_sub_one_int]
        omega
      have hr := resultant_mul_right Q (X ^ k - 1) (X ^ k + 1) Q.natDegree le_rfl
      rw [← hfac, hdeg12] at hr; exact hr
    refine ⟨?_, by
      (conv_lhs => rw [← hQ_deg]); exact pow_dvd_resultant_of_sub_eq_mul hQ_monic 2 hadd2⟩
    rw [hmul_res, show (4 : ℤ) ^ P.natDegree = (2 : ℤ) ^ d * (2 : ℤ) ^ d by
      dsimp [d]; rw [← mul_pow]; norm_num]
    exact mul_dvd_mul hdvd1 hdvd2

private lemma graeffe_square_properties {P : ℤ[X]} (hP : P.Monic)
    (hnocyc : ∀ n : ℕ, 0 < n → ¬ cyclotomic n ℤ ∣ P)
    (hcong : ∀ j ≤ P.natDegree, P.coeff j ≡ 1 [ZMOD (2 : ℤ)]) :
    ∃ Q : ℤ[X], Q.Monic ∧ Q.natDegree = P.natDegree ∧
      (∀ n : ℕ, 0 < n → ¬ cyclotomic n ℤ ∣ Q) ∧
      (Q.map (Int.castRingHom ℂ)).mahlerMeasure =
        (P.map (Int.castRingHom ℂ)).mahlerMeasure ^ 2 ∧
      (4 : ℤ) ^ P.natDegree ∣ Q.resultant (X ^ (P.natDegree + 1) - 1) ∧
      (2 : ℤ) ^ P.natDegree ∣ Q.resultant (X ^ (P.natDegree + 1) + 1) := by
  let d : ℕ := P.natDegree
  let F : ℤ[X] := (-1 : ℤ[X]) ^ d * P * P.comp (-X)
  have hζ : IsPrimitiveRoot (-1 : ℤ) 2 := by
    rw [IsPrimitiveRoot.iff_def]; refine ⟨by norm_num, fun l hl ↦ ?_⟩
    rcases Nat.even_or_odd' l with ⟨m, rfl | rfl⟩
    · exact dvd_mul_right 2 m
    · exfalso; rw [pow_add, pow_mul] at hl; norm_num at hl
  have hF_inv : F.comp (C (-1 : ℤ) * X) = F := by
    rw [show (C (-1 : ℤ) * X : ℤ[X]) = -X by simp]; dsimp [F]
    rw [mul_comp, mul_comp, pow_comp, neg_comp, one_comp, comp_assoc, neg_comp, X_comp, neg_neg,
      comp_X]; ring
  let Q : ℤ[X] := contract 2 F
  have hexp_Q : expand ℤ 2 Q = F := F.expand_contract_of_comp_C_mul_X_eq_self hζ hF_inv
  obtain ⟨hQ_monic, hQ_deg, hQc_prod, hQ_mahler⟩ := graeffe_complex_factorization hP hexp_Q
  obtain ⟨h4_dvd, h2_dvd⟩ := graeffe_mod_four_divisibility hQ_monic hQ_deg hexp_Q hcong
  refine ⟨Q, hQ_monic, hQ_deg, ?_, hQ_mahler, h4_dvd, h2_dvd⟩
  intro n hn ⟨u, hu⟩
  let φ := Int.castRingHom ℂ
  let β : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hβ_prim : IsPrimitiveRoot β n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hβ_cyc : aeval β (cyclotomic n ℤ) = 0 := by
    simpa [IsRoot.def, map_cyclotomic, aeval_def, eval₂_eq_eval_map] using
      hβ_prim.isRoot_cyclotomic hn
  have hβ_Q : (Q.map φ).eval β = 0 := by
    rw [eval_map, hu, eval₂_mul,
      show eval₂ φ β (cyclotomic n ℤ) = aeval β (cyclotomic n ℤ) by rfl, hβ_cyc, zero_mul]
  rw [hQc_prod, eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hβ_Q
  obtain ⟨q, hq, hq0⟩ := hβ_Q; rw [Multiset.mem_map] at hq; obtain ⟨α, hα_mem, rfl⟩ := hq
  simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hq0
  have hα_P : aeval α P = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]; exact (mem_roots (hP.map φ).ne_zero).mp hα_mem
  have hα_pow : α ^ (2 * n) = 1 := by rw [pow_mul, ← hq0, hβ_prim.pow_eq_one]
  obtain ⟨m, hm_pos, hm_dvd⟩ :=
    cyclotomic_dvd_of_aeval_eq_zero_of_pow_eq_one (by omega : 0 < 2 * n) hα_P hα_pow
  exact hnocyc m hm_pos hm_dvd

private lemma int_dvd_resultant_norm_bound {Q G : ℤ[X]} (hQ : Q.Monic) (hG : G.Monic)
    {Gc : ℂ[X]} (hGc : G.map (Int.castRingHom ℂ) = Gc)
    {r : ℤ} (hdvd : r ∣ Q.resultant G) (hne : Q.resultant G ≠ 0) :
    (r : ℝ) ≤ ‖(Q.map (Int.castRingHom ℂ)).resultant Gc‖ := by
  let φ : ℤ →+* ℂ := Int.castRingHom ℂ
  have hdegG : (G.map φ).natDegree = Gc.natDegree := by rw [hGc]
  have heq : (Q.map φ).resultant Gc = (Q.map φ).resultant (G.map φ) := by
    change (Q.map φ).resultant Gc (Q.map φ).natDegree Gc.natDegree =
      (Q.map φ).resultant (G.map φ) (Q.map φ).natDegree (G.map φ).natDegree
    rw [← hdegG, ← hGc]
  rw [heq, resultant_map_of_natDegree_eq φ (hQ.natDegree_map φ) (hG.natDegree_map φ),
    Int.coe_castRingHom, Complex.norm_intCast]
  have habs : r.natAbs ≤ (Q.resultant G).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natAbs_dvd_natAbs.mpr hdvd)
  have hle : r ≤ |Q.resultant G| :=
    Int.le_natAbs.trans (Int.natCast_natAbs _ ▸ Int.ofNat_le.mpr habs)
  exact_mod_cast hle

private lemma borwein_dobrowolski_mossinghoff_two {P : ℤ[X]} (hP : P.Monic)
    (hd_pos : P.natDegree ≠ 0) (hnocyc : ∀ n : ℕ, 0 < n → ¬ cyclotomic n ℤ ∣ P)
    (hcong : ∀ j ≤ P.natDegree, P.coeff j ≡ 1 [ZMOD (2 : ℤ)]) :
    ((P.natDegree : ℝ) / ((P.natDegree : ℝ) + 1)) * (Real.log 5 / 4) ≤
      Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) := by
  let φ : ℤ →+* ℂ := Int.castRingHom ℂ
  let Pc : ℂ[X] := P.map φ
  let d : ℕ := P.natDegree
  have hk_pos : 0 < d + 1 := by omega
  have hM_ge1 : 1 ≤ Pc.mahlerMeasure := one_le_mahlerMeasure_of_ne_zero hP.ne_zero
  have hM_pos : 0 < Pc.mahlerMeasure := lt_of_lt_of_le zero_lt_one hM_ge1
  have hXk_sub_mon : (X ^ (d + 1) - 1 : ℤ[X]).Monic := by
    simpa using monic_X_pow_sub_C (1 : ℤ) hk_pos.ne'
  have hXk_add_mon : (X ^ (d + 1) + 1 : ℤ[X]).Monic := by
    simpa [sub_neg_eq_add] using monic_X_pow_sub_C (-1 : ℤ) hk_pos.ne'
  obtain ⟨Q, hQ_monic, hQ_deg, hQ_nocyc, hQ_mahler, h4_dvd, h2_dvd⟩ :=
    graeffe_square_properties hP hnocyc hcong
  let Qc : ℂ[X] := Q.map φ
  have hQm_c : Qc.Monic := hQ_monic.map φ
  have hres_sub_ge : (4 : ℝ) ^ d ≤ ‖Qc.resultant (X ^ (d + 1) - 1)‖ := by
    have hb := int_dvd_resultant_norm_bound hQ_monic hXk_sub_mon (Gc := X ^ (d + 1) - 1) (by simp)
      h4_dvd (resultant_X_pow_sub_one_ne_zero hQ_monic hQ_nocyc hk_pos)
    rwa [Int.cast_pow, Int.cast_ofNat] at hb
  have hres_add_ge : (2 : ℝ) ^ d ≤ ‖Qc.resultant (X ^ (d + 1) + 1)‖ := by
    have hb := int_dvd_resultant_norm_bound hQ_monic hXk_add_mon (Gc := X ^ (d + 1) + 1) (by simp)
      h2_dvd (resultant_X_pow_add_one_ne_zero hQ_monic hQ_nocyc hk_pos)
    rwa [Int.cast_pow, Int.cast_ofNat] at hb
  let H : ℂ[X] := (1 - X ^ (d + 1)) ^ 4 * (1 + X ^ (d + 1)) ^ 1
  have hH_sup : H.circleSupNorm ≤ 512 / (Real.sqrt 5) ^ 5 := by
    refine (circleSupNorm_one_sub_pow_mul_one_add_pow_le (a := 4) (b := 1)
      (by omega) (by omega) (d + 1)).trans_eq ?_
    push_cast
    rw [Real.sqrt_div (by positivity), show (4 : ℝ) ^ 4 * (1 : ℝ) ^ 1 = 16 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), sqrt_pow_eq (by norm_num)]
    ring
  have hH_deg : H.natDegree ≤ 5 * (d + 1) := natDegree_one_sub_pow_mul_one_add_pow_le 4 1 (d + 1)
  have hMQ_ge1 : 1 ≤ Qc.mahlerMeasure := by rw [hQ_mahler]; nlinarith
  have hmain_ineq : (512 : ℝ) ^ d ≤
      (512 / (Real.sqrt 5) ^ 5) ^ d * Pc.mahlerMeasure ^ (10 * (d + 1)) := by
    calc
      (512 : ℝ) ^ d = ((4 : ℝ) ^ d) ^ 4 * ((2 : ℝ) ^ d) ^ 1 := by
        rw [← pow_mul, mul_comm d 4, pow_mul, pow_one, ← mul_pow]; norm_num
      _ ≤ ‖Qc.resultant (X ^ (d + 1) - 1)‖ ^ 4 * ‖Qc.resultant (X ^ (d + 1) + 1)‖ ^ 1 := by gcongr
      _ = ‖Qc.resultant H‖ :=
        (monic_norm_resultant_one_sub_pow_mul_one_add_pow hQm_c 4 1 (d + 1)).symm
      _ ≤ H.circleSupNorm ^ Q.natDegree * Qc.mahlerMeasure ^ H.natDegree :=
        norm_resultant_le_circleSupNorm_pow_mul_mahlerMeasure_pow hQ_monic H
      _ ≤ (512 / (Real.sqrt 5) ^ 5) ^ d * Qc.mahlerMeasure ^ (5 * (d + 1)) := by
        rw [hQ_deg]
        exact mul_le_mul (pow_le_pow_left₀ H.circleSupNorm_nonneg hH_sup d)
          (pow_le_pow_right₀ hMQ_ge1 hH_deg) (pow_nonneg (by positivity) _) (by positivity)
      _ = (512 / (Real.sqrt 5) ^ 5) ^ d * Pc.mahlerMeasure ^ (10 * (d + 1)) := by
        rw [hQ_mahler, ← pow_mul, show 2 * (5 * (d + 1)) = 10 * (d + 1) by omega]
  have hpow5 : (Real.sqrt 5) ^ (5 * d) ≤ Pc.mahlerMeasure ^ (10 * (d + 1)) := by
    have hs5_pos : (0 : ℝ) < (Real.sqrt 5) ^ (5 * d) := by positivity
    rw [div_pow, ← pow_mul] at hmain_ineq
    have h1 := mul_le_mul_of_nonneg_right hmain_ineq hs5_pos.le
    rw [show (512 : ℝ) ^ d / (Real.sqrt 5) ^ (5 * d) * Pc.mahlerMeasure ^ (10 * (d + 1)) *
        (Real.sqrt 5) ^ (5 * d) = (512 : ℝ) ^ d * Pc.mahlerMeasure ^ (10 * (d + 1)) by
      field_simp [hs5_pos.ne']] at h1
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hlog := Real.log_le_log (by positivity) hpow5
  rw [Real.log_pow, Real.log_pow, Real.log_sqrt (by norm_num), Nat.cast_mul, Nat.cast_mul,
    Nat.cast_add d 1, Nat.cast_one] at hlog
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith

/-- **Borwein–Dobrowolski–Mossinghoff Congruence Bound**: if $m \ge 2$ and $P \in \mathbb{Z}[X]$
is monic, divisible by no cyclotomic polynomial $\Phi_n$, and has $P_j \equiv 1 \pmod m$ for all
$0 \le j \le \deg P$, then $\frac{\deg P}{\deg P + 1}\, c_m \le \log M(P)$. -/
theorem borwein_dobrowolski_mossinghoff {m : ℕ} (hm : 2 ≤ m) {P : ℤ[X]} (hP : P.Monic)
    (hnocyc : ∀ n : ℕ, 0 < n → ¬ cyclotomic n ℤ ∣ P)
    (hcong : ∀ j ≤ P.natDegree, P.coeff j ≡ 1 [ZMOD (m : ℤ)]) :
    ((P.natDegree : ℝ) / ((P.natDegree : ℝ) + 1)) * borweinConst m ≤
      Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) := by
  rcases eq_or_ne P.natDegree 0 with hd0 | hd_pos
  · rw [eq_one_of_monic_natDegree_zero hP hd0]; simp
  by_cases hm2 : m = 2
  · subst hm2; rw [borweinConst_two]
    exact borwein_dobrowolski_mossinghoff_two hP hd_pos hnocyc hcong
  · rw [borweinConst_of_ne_two hm2]
    let φ : ℤ →+* ℂ := Int.castRingHom ℂ
    let Pc : ℂ[X] := P.map φ
    let d : ℕ := P.natDegree
    have hk_pos : 0 < d + 1 := by omega
    have hM_ge1 : 1 ≤ Pc.mahlerMeasure := one_le_mahlerMeasure_of_ne_zero hP.ne_zero
    have hM_pos : 0 < Pc.mahlerMeasure := lt_of_lt_of_le zero_lt_one hM_ge1
    have hXk_sub_mon : (X ^ (d + 1) - 1 : ℤ[X]).Monic := by
      simpa using monic_X_pow_sub_C (1 : ℤ) hk_pos.ne'
    have hXk_add_mon : (X ^ (d + 1) + 1 : ℤ[X]).Monic := by
      simpa [sub_neg_eq_add] using monic_X_pow_sub_C (-1 : ℤ) hk_pos.ne'
    obtain ⟨B, hB⟩ := X_sub_one_mul_eq_X_pow_sub_one_add_C_mul hcong
    have hsub_eq : (X ^ (d + 1) - 1 : ℤ[X]) = (X - 1) * P + C (m : ℤ) * (-B) := by
      simp only [mul_neg]; linear_combination -hB
    have hm_dvd : (m : ℤ) ^ d ∣ P.resultant (X ^ (d + 1) - 1) :=
      pow_dvd_resultant_of_sub_eq_mul hP (m : ℤ) hsub_eq
    have hres_sub_ge : (m : ℝ) ^ d ≤ ‖Pc.resultant (X ^ (d + 1) - 1)‖ := by
      have hb := int_dvd_resultant_norm_bound hP hXk_sub_mon (Gc := X ^ (d + 1) - 1) (by simp)
        hm_dvd (resultant_X_pow_sub_one_ne_zero hP hnocyc hk_pos)
      rwa [Int.cast_pow, Int.cast_natCast] at hb
    have hres_add_ge : (1 : ℝ) ≤ ‖Pc.resultant (X ^ (d + 1) + 1)‖ := by
      have hb := int_dvd_resultant_norm_bound hP hXk_add_mon (Gc := X ^ (d + 1) + 1) (by simp)
        (one_dvd _) (resultant_X_pow_add_one_ne_zero hP hnocyc hk_pos)
      rwa [Int.cast_one] at hb
    let a : ℕ := m ^ 2
    let D : ℕ := a + 1
    have ha1 : 1 ≤ a := by dsimp [a]; nlinarith
    let H : ℂ[X] := (1 - X ^ (d + 1)) ^ a * (1 + X ^ (d + 1)) ^ 1
    have hDR_eq : ((a + 1 : ℕ) : ℝ) = (m : ℝ) ^ 2 + 1 := by dsimp [a]; push_cast; ring
    have hH_sup : H.circleSupNorm ≤
        2 ^ D * (m : ℝ) ^ a / (Real.sqrt ((m : ℝ) ^ 2 + 1)) ^ D := by
      refine (circleSupNorm_one_sub_pow_mul_one_add_pow_le (a := a) (b := 1) ha1 (by omega)
        (d + 1)).trans_eq ?_
      have ha_sq : (a : ℝ) ^ a * ((1 : ℕ) : ℝ) ^ 1 = ((m : ℝ) ^ a) ^ 2 := by
        dsimp [a]; push_cast; rw [pow_one, mul_one, ← pow_mul, mul_comm 2 (m ^ 2), pow_mul]
      rw [Real.sqrt_div (by positivity), ha_sq, Real.sqrt_sq (by positivity),
        sqrt_pow_eq (by positivity), hDR_eq, mul_div_assoc]
    have hH_deg : H.natDegree ≤ D * (d + 1) :=
      natDegree_one_sub_pow_mul_one_add_pow_le a 1 (d + 1)
    have hPm_c : Pc.Monic := hP.map φ
    have hmain_ineq : (m : ℝ) ^ (d * a) ≤
        (2 ^ D * (m : ℝ) ^ a / (Real.sqrt ((m : ℝ) ^ 2 + 1)) ^ D) ^ d *
          Pc.mahlerMeasure ^ (D * (d + 1)) := by
      calc
        (m : ℝ) ^ (d * a) = ((m : ℝ) ^ d) ^ a * (1 : ℝ) ^ 1 := by rw [pow_mul, pow_one, mul_one]
        _ ≤ ‖Pc.resultant (X ^ (d + 1) - 1)‖ ^ a *
              ‖Pc.resultant (X ^ (d + 1) + 1)‖ ^ 1 := by gcongr
        _ = ‖Pc.resultant H‖ :=
          (monic_norm_resultant_one_sub_pow_mul_one_add_pow hPm_c a 1 (d + 1)).symm
        _ ≤ H.circleSupNorm ^ P.natDegree * Pc.mahlerMeasure ^ H.natDegree :=
          norm_resultant_le_circleSupNorm_pow_mul_mahlerMeasure_pow hP H
        _ ≤ (2 ^ D * (m : ℝ) ^ a / (Real.sqrt ((m : ℝ) ^ 2 + 1)) ^ D) ^ d *
              Pc.mahlerMeasure ^ (D * (d + 1)) :=
          mul_le_mul (pow_le_pow_left₀ H.circleSupNorm_nonneg hH_sup d)
            (pow_le_pow_right₀ hM_ge1 hH_deg) (pow_nonneg (by positivity) _) (by positivity)
    let r : ℝ := Real.sqrt ((m : ℝ) ^ 2 + 1) / 2
    have hr_pow : r ^ (D * d) ≤ Pc.mahlerMeasure ^ (D * (d + 1)) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) ^ (d * a) := pow_pos (Nat.cast_pos.mpr (by omega)) _
      have hrD_pos : 0 < r ^ (D * d) := by dsimp [r]; positivity
      have hrhs_eq : (2 ^ D * (m : ℝ) ^ a / (Real.sqrt ((m : ℝ) ^ 2 + 1)) ^ D) ^ d =
          (m : ℝ) ^ (d * a) / r ^ (D * d) := by
        have hbase : 2 ^ D * (m : ℝ) ^ a / (Real.sqrt ((m : ℝ) ^ 2 + 1)) ^ D =
            (m : ℝ) ^ a / r ^ D := by
          dsimp [r]; rw [div_pow]
          field_simp [pow_ne_zero D (by positivity : (0 : ℝ) < Real.sqrt ((m : ℝ) ^ 2 + 1)).ne']
        rw [hbase, div_pow, ← pow_mul, ← pow_mul, mul_comm a d]
      rw [hrhs_eq] at hmain_ineq
      have h1 := mul_le_mul_of_nonneg_right hmain_ineq hrD_pos.le
      rw [show (m : ℝ) ^ (d * a) / r ^ (D * d) * Pc.mahlerMeasure ^ (D * (d + 1)) * r ^ (D * d) =
          (m : ℝ) ^ (d * a) * Pc.mahlerMeasure ^ (D * (d + 1)) by
        field_simp [hrD_pos.ne']] at h1
      exact le_of_mul_le_mul_left h1 hm_pos
    have hlog := Real.log_le_log (by dsimp [r]; positivity) hr_pow
    rw [Real.log_pow, Real.log_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_add d 1,
      Nat.cast_one] at hlog
    have hdivD : (d : ℝ) * Real.log r ≤ ((d : ℝ) + 1) * Real.log Pc.mahlerMeasure :=
      le_of_mul_le_mul_left (by linarith) (by positivity : (0 : ℝ) < D)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith

end BorweinDobrowolskiMossinghoff

/-! ### Silverman's Geometric-Progression Congruence Theorem -/

section SilvermanCongruence

private lemma two_mul_sum_Icc_sub_eq (J : ℕ) :
    2 * ∑ j ∈ Finset.Icc 1 J, (J + 1 - j) = J * (J + 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hsplit : ∑ j ∈ Finset.Icc 1 (J + 1), (J + 1 + 1 - j) =
        (∑ j ∈ Finset.Icc 1 J, (J + 1 - j)) + (J + 1) := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ J + 1)]
      have hcongr : ∑ j ∈ Finset.Icc 1 J, (J + 1 + 1 - j) =
          ∑ j ∈ Finset.Icc 1 J, ((J + 1 - j) + 1) :=
        Finset.sum_congr rfl fun j hj ↦ by rw [Finset.mem_Icc] at hj; omega
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one]
      omega
    rw [hsplit, mul_add, ih]; ring

private lemma two_mul_sum_Icc_id_eq (n : ℕ) :
    2 * ∑ j ∈ Finset.Icc 1 n, j = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), mul_add, ih]; ring

private lemma six_mul_sum_Icc_mul_sub_eq (J : ℕ) :
    6 * ∑ j ∈ Finset.Icc 1 J, j * (J + 1 - j) = J * (J + 1) * (J + 2) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have hsplit : ∑ j ∈ Finset.Icc 1 (J + 1), j * (J + 1 + 1 - j) =
        (∑ j ∈ Finset.Icc 1 J, j * (J + 1 - j)) + ∑ j ∈ Finset.Icc 1 (J + 1), j := by
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ J + 1),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ J + 1),
        show J + 1 + 1 - (J + 1) = 1 by omega, mul_one]
      have hcongr : ∑ j ∈ Finset.Icc 1 J, j * (J + 1 + 1 - j) =
          (∑ j ∈ Finset.Icc 1 J, j * (J + 1 - j)) + ∑ j ∈ Finset.Icc 1 J, j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [Finset.mem_Icc] at hj
        rw [show J + 1 + 1 - j = (J + 1 - j) + 1 by omega, mul_add, mul_one]
      omega
    have h3 : 6 * ∑ j ∈ Finset.Icc 1 (J + 1), j = 3 * ((J + 1) * (J + 2)) := by
      linarith [two_mul_sum_Icc_id_eq (J + 1)]
    rw [hsplit, mul_add, ih, h3]; ring

private lemma norm_one_sub_pow_eq_max_pow_mul {z : ℂ} (n j : ℕ) :
    ‖1 - z ^ (j * n)‖ =
      max 1 ‖z‖ ^ (j * n) * ‖1 - (if ‖z‖ ≤ 1 then z ^ n else (z⁻¹) ^ n) ^ j‖ := by
  by_cases hz : ‖z‖ ≤ 1
  · simp [hz, ← pow_mul, mul_comm n j]
  · push Not at hz
    have hpow0 : z ^ (j * n) ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mp (by linarith))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz), max_eq_right hz.le,
      ← pow_mul, mul_comm n j, inv_pow]
    have hid : (1 : ℂ) - z ^ (j * n) = -z ^ (j * n) * (1 - (z ^ (j * n))⁻¹) := by
      rw [mul_sub, mul_one, neg_mul, mul_inv_cancel₀ hpow0]; ring
    rw [hid, norm_mul, norm_neg, norm_pow]

private lemma multiset_prod_finset_prod_comm {α β : Type*} [CommMonoid β] (s : Multiset α)
    {ι : Type*} (t : Finset ι) (f : ι → α → β) :
    (∏ i ∈ t, (s.map (f i)).prod) = (s.map fun a ↦ ∏ i ∈ t, f i a).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp_rw [Multiset.map_cons, Multiset.prod_cons]; rw [Finset.prod_mul_distrib, ih]

private lemma pow_dvd_resultant_geomSeriesPoly_of_map_dvd {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    {P : ℤ[X]}
    (hdvd : (geomSeriesPoly n).map (Int.castRingHom (ZMod m)) ∣
      P.map (Int.castRingHom (ZMod m))) :
    (m : ℤ) ^ (n - 1) ∣ (geomSeriesPoly n).resultant P := by
  let G : ℤ[X] := geomSeriesPoly n
  have hG_monic : G.Monic := monic_geomSeriesPoly (by omega)
  have hG_deg : G.natDegree = n - 1 := natDegree_geomSeriesPoly n
  let R : ℤ[X] := P %ₘ G
  let Q : ℤ[X] := P /ₘ G
  have hP_eq : P = R + G * Q := (P.modByMonic_add_div G).symm
  let φ : ℤ →+* ZMod m := Int.castRingHom (ZMod m)
  have hnt : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
  have hR_map_dvd : G.map φ ∣ R.map φ := by
    obtain ⟨U, hU⟩ := hdvd; refine ⟨U - Q.map φ, ?_⟩
    have hmap := congrArg (Polynomial.map φ) hP_eq
    simp only [Polynomial.map_add, Polynomial.map_mul] at hmap
    rw [mul_sub, ← hU, hmap]; ring
  have hR_map_zero : R.map φ = 0 := by
    by_contra hne; obtain ⟨V, hV⟩ := hR_map_dvd
    have hV_ne : V ≠ 0 := fun h0 ↦ hne (by simp [hV, h0])
    have hGm_monic : (G.map φ).Monic := hG_monic.map φ
    have hcoeff_ne : (G.map φ * V).coeff ((G.map φ).natDegree + V.natDegree) ≠ 0 := by
      rw [coeff_mul_degree_add_degree, hGm_monic.leadingCoeff, one_mul]
      exact leadingCoeff_ne_zero.mpr hV_ne
    have hdeg_ge : n - 1 ≤ (R.map φ).natDegree := by
      have hle := le_natDegree_of_ne_zero hcoeff_ne
      rw [← hV, hG_monic.natDegree_map φ, hG_deg] at hle; omega
    have hG_ne_one : G ≠ 1 := fun h1 ↦ by
      have := congrArg natDegree h1; rw [hG_deg, natDegree_one] at this; omega
    have hdeg_lt : (R.map φ).natDegree < n - 1 :=
      natDegree_map_le.trans_lt ((natDegree_modByMonic_lt P hG_monic hG_ne_one).trans_eq hG_deg)
    omega
  have hm_dvd_R : ∀ k : ℕ, (m : ℤ) ∣ R.coeff k := fun k ↦ by
    have hc : (R.coeff k : ZMod m) = 0 := by
      simpa [φ] using congrArg (fun p : (ZMod m)[X] ↦ p.coeff k) hR_map_zero
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd (R.coeff k) m).mp hc
  obtain ⟨S, hS⟩ := exists_C_mul_of_forall_dvd_coeff hm_dvd_R
  simpa [hG_deg] using pow_dvd_resultant_of_sub_eq_mul hG_monic (m : ℤ)
    (show P = Q * G + C (m : ℤ) * S by rw [hP_eq, hS]; ring)

private lemma resultant_geomSeriesPoly_dvd_resultant_X_pow_sub_one {n j : ℕ} (hn : 2 ≤ n)
    (hj : 1 ≤ j) {P : ℤ[X]} :
    (geomSeriesPoly n).resultant P ∣ P.resultant (X ^ (j * n) - 1) := by
  let G : ℤ[X] := geomSeriesPoly n
  let Sj : ℤ[X] := ∑ r ∈ Finset.range j, (X ^ n : ℤ[X]) ^ r
  let Rj : ℤ[X] := (X - 1) * Sj
  have hfac : G * Rj = (X ^ (j * n) - 1 : ℤ[X]) := by
    calc
      G * ((X - 1 : ℤ[X]) * Sj) = (G * (X - 1)) * Sj := by ring
      _ = (X ^ n - 1 : ℤ[X]) * Sj := by rw [geomSeriesPoly_mul_X_sub_one]
      _ = (X ^ n : ℤ[X]) ^ j - 1 := mul_geom_sum (X ^ n : ℤ[X]) j
      _ = X ^ (j * n) - 1 := by rw [← pow_mul, mul_comm n j]
  have hG_deg : G.natDegree = n - 1 := natDegree_geomSeriesPoly n
  have hSj_monic_deg : Sj.Monic ∧ Sj.natDegree = (j - 1) * n := by
    have hsub : Sj = expand ℤ n (geomSeriesPoly j) := by
      simp [Sj, geomSeriesPoly_def, map_sum, expand_X]
    rw [hsub]
    exact ⟨(monic_geomSeriesPoly hj).expand (by omega : 0 < n),
      by rw [natDegree_expand, natDegree_geomSeriesPoly, mul_comm]⟩
  have hX1_monic : (X - 1 : ℤ[X]).Monic := by simpa using monic_X_sub_C (1 : ℤ)
  have hX1_deg : (X - 1 : ℤ[X]).natDegree = 1 := by simpa using natDegree_X_pow_sub_one_int 1
  have hRj_deg : Rj.natDegree = 1 + (j - 1) * n := by
    dsimp [Rj]; rw [hX1_monic.natDegree_mul hSj_monic_deg.1, hX1_deg, hSj_monic_deg.2]
  have hXjn_deg : (X ^ (j * n) - 1 : ℤ[X]).natDegree = G.natDegree + Rj.natDegree := by
    rw [natDegree_X_pow_sub_one_int, hG_deg, hRj_deg]
    have : (j - 1) * n + n = j * n := by
      calc (j - 1) * n + n = (j - 1 + 1) * n := by ring
        _ = j * n := by rw [Nat.sub_add_cancel hj]
    omega
  have hmul_left : (X ^ (j * n) - 1 : ℤ[X]).resultant P = G.resultant P * Rj.resultant P := by
    have hr := resultant_mul_left G Rj P P.natDegree le_rfl
    rw [hfac, ← hXjn_deg] at hr; exact hr
  rw [resultant_comm P (X ^ (j * n) - 1) P.natDegree (X ^ (j * n) - 1 : ℤ[X]).natDegree,
    hmul_left]
  exact ⟨(-1 : ℤ) ^ (P.natDegree * (X ^ (j * n) - 1 : ℤ[X]).natDegree) * Rj.resultant P, by ring⟩

private lemma exists_silverman_cutoff {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, 1 ≤ J ∧
      (1 / ε) * (Real.log ((J : ℝ) + 1) / (J : ℝ)) ≤ (1 / 4 : ℝ) * Real.log 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let B : ℝ := 16 / (ε * Real.log 2)
  let J : ℕ := max 1 ⌈B ^ 2⌉₊
  have hJ1 : 1 ≤ J := le_max_left _ _
  have hJR_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ1
  refine ⟨J, hJ1, ?_⟩
  have hlogJ1 : Real.log ((J : ℝ) + 1) ≤ 4 * Real.sqrt (J : ℝ) := by
    have hJ_le : (J : ℝ) + 1 ≤ 4 * (J : ℝ) := by linarith [(Nat.one_le_cast (α := ℝ)).mpr hJ1]
    calc
      Real.log ((J : ℝ) + 1) ≤ 2 * Real.sqrt ((J : ℝ) + 1) := log_le_two_mul_sqrt (by positivity)
      _ ≤ 2 * Real.sqrt (4 * (J : ℝ)) := by gcongr
      _ = 4 * Real.sqrt (J : ℝ) := by rw [Real.sqrt_mul (by norm_num), sqrt_four_eq_two]; ring
  have hB_pos : 0 < B := by positivity
  have hB_le_sqrt : B ≤ Real.sqrt (J : ℝ) := by
    have hceil : B ^ 2 ≤ (J : ℝ) :=
      (Nat.le_ceil (B ^ 2)).trans (Nat.cast_le.mpr (le_max_right 1 ⌈B ^ 2⌉₊))
    simpa [Real.sqrt_sq hB_pos.le] using Real.sqrt_le_sqrt hceil
  have h4_div : 4 * Real.sqrt (J : ℝ) / (J : ℝ) ≤ 4 / B := by
    have hsqrt_pos : 0 < Real.sqrt (J : ℝ) := Real.sqrt_pos.mpr hJR_pos
    rw [show 4 * Real.sqrt (J : ℝ) / (J : ℝ) = 4 / Real.sqrt (J : ℝ) by
      rw [div_eq_div_iff hJR_pos.ne' hsqrt_pos.ne', mul_assoc, Real.mul_self_sqrt hJR_pos.le]]
    exact div_le_div_of_nonneg_left (by norm_num) hB_pos hB_le_sqrt
  calc
    (1 / ε) * (Real.log ((J : ℝ) + 1) / (J : ℝ))
        ≤ (1 / ε) * (4 * Real.sqrt (J : ℝ) / (J : ℝ)) := by gcongr
    _ ≤ (1 / ε) * (4 / B) := by gcongr
    _ = (1 / 4 : ℝ) * Real.log 2 := by dsimp [B]; field_simp [hε.ne', hlog2_pos.ne']; ring

private lemma silverman_mahler_pow_product_bound {m d n J : ℕ} {P : ℤ[X]} (hm : 2 ≤ m)
    (hn : 2 ≤ n) (hP : P.Monic) (hdeg : P.natDegree = d)
    (hnoroot : ∀ z ∈ P.aroots ℂ, ∀ k : ℕ, 0 < k → z ^ k ≠ 1)
    (hdvd_mod : (geomSeriesPoly n).map (Int.castRingHom (ZMod m)) ∣
      P.map (Int.castRingHom (ZMod m))) :
    (m : ℝ) ^ ((n - 1) * ∑ j ∈ Finset.Icc 1 J, (J + 1 - j)) ≤
      (P.map (Int.castRingHom ℂ)).mahlerMeasure ^
        (n * ∑ j ∈ Finset.Icc 1 J, j * (J + 1 - j)) *
        (((J : ℝ) + 1) ^ (((J : ℝ) + 1) / 2)) ^ d := by
  let φ : ℤ →+* ℂ := Int.castRingHom ℂ
  let Pc : ℂ[X] := P.map φ
  have hPc_monic : Pc.Monic := hP.map φ
  have hPc_deg : Pc.natDegree = d := (hP.natDegree_map φ).trans hdeg
  have hm_dvd_G : (m : ℤ) ^ (n - 1) ∣ (geomSeriesPoly n).resultant P :=
    pow_dvd_resultant_geomSeriesPoly_of_map_dvd hm hn hdvd_mod
  have hj_ineq : ∀ j ∈ Finset.Icc 1 J,
      (m : ℝ) ^ (n - 1) ≤ (Pc.roots.map fun z ↦ ‖1 - z ^ (j * n)‖).prod := by
    intro j hj; rw [Finset.mem_Icc] at hj
    have hjn_pos : 0 < j * n := by nlinarith
    have hdvd_j : (m : ℤ) ^ (n - 1) ∣ P.resultant (X ^ (j * n) - 1) :=
      hm_dvd_G.trans (resultant_geomSeriesPoly_dvd_resultant_X_pow_sub_one hn hj.1)
    have hXjn_monic : (X ^ (j * n) - 1 : ℤ[X]).Monic := by
      simpa using monic_X_pow_sub_C (1 : ℤ) hjn_pos.ne'
    have hres_eval : Pc.resultant (X ^ (j * n) - 1) =
        (Pc.roots.map fun z ↦ z ^ (j * n) - 1).prod := by
      have hr := resultant_eq_prod_eval Pc (X ^ (j * n) - 1 : ℂ[X])
        (X ^ (j * n) - 1 : ℂ[X]).natDegree le_rfl (IsAlgClosed.splits Pc)
      rw [hPc_monic.leadingCoeff, one_pow, one_mul] at hr
      exact hr.trans (congrArg Multiset.prod (Multiset.map_congr rfl fun z _ ↦ by simp))
    have hprod_ne : (Pc.roots.map fun z ↦ z ^ (j * n) - 1).prod ≠ 0 := by
      intro h0; rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0; obtain ⟨z, hz, hz0⟩ := h0
      exact hnoroot z (by simpa [aroots_def, Pc] using hz) (j * n) hjn_pos (sub_eq_zero.mp hz0)
    have hres_int_ne : P.resultant (X ^ (j * n) - 1) ≠ 0 := fun h0 ↦ hprod_ne <| by
      rw [← hres_eval]
      have hdeg_map : ((X ^ (j * n) - 1 : ℤ[X]).map φ).natDegree =
          (X ^ (j * n) - 1 : ℂ[X]).natDegree := by simp
      change Pc.resultant (X ^ (j * n) - 1) Pc.natDegree (X ^ (j * n) - 1 : ℂ[X]).natDegree = 0
      rw [← hdeg_map, show (X ^ (j * n) - 1 : ℂ[X]) = (X ^ (j * n) - 1 : ℤ[X]).map φ by simp,
        resultant_map_of_natDegree_eq φ (hP.natDegree_map φ) (hXjn_monic.natDegree_map φ), h0,
        map_zero]
    have hnorm_ge := int_dvd_resultant_norm_bound hP hXjn_monic (Gc := X ^ (j * n) - 1)
      (by simp) hdvd_j hres_int_ne
    rw [Int.cast_pow, Int.cast_natCast, hres_eval, Multiset.norm_prod_map] at hnorm_ge
    rwa [Multiset.map_congr rfl fun z _ ↦ norm_sub_rev (z ^ (j * n)) 1] at hnorm_ge
  let S₂ : ℕ := ∑ j ∈ Finset.Icc 1 J, j * (J + 1 - j)
  rw [show (m : ℝ) ^ ((n - 1) * ∑ j ∈ Finset.Icc 1 J, (J + 1 - j)) =
    ∏ j ∈ Finset.Icc 1 J, ((m : ℝ) ^ (n - 1)) ^ (J + 1 - j) by
      rw [Finset.prod_pow_eq_pow_sum, pow_mul]]
  calc
    ∏ j ∈ Finset.Icc 1 J, ((m : ℝ) ^ (n - 1)) ^ (J + 1 - j)
        ≤ ∏ j ∈ Finset.Icc 1 J,
            ((Pc.roots.map fun z ↦ ‖1 - z ^ (j * n)‖).prod) ^ (J + 1 - j) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j hj ↦
            pow_le_pow_left₀ (by positivity) (hj_ineq j hj) _
    _ = ∏ j ∈ Finset.Icc 1 J,
          (Pc.roots.map fun z ↦ ‖1 - z ^ (j * n)‖ ^ (J + 1 - j)).prod :=
          Finset.prod_congr rfl fun j _ ↦ by rw [Multiset.prod_map_pow]
    _ = (Pc.roots.map fun z ↦ ∏ j ∈ Finset.Icc 1 J, ‖1 - z ^ (j * n)‖ ^ (J + 1 - j)).prod :=
          multiset_prod_finset_prod_comm Pc.roots (Finset.Icc 1 J) _
    _ ≤ (Pc.roots.map fun z ↦
          max 1 ‖z‖ ^ (n * S₂) * ((J : ℝ) + 1) ^ (((J : ℝ) + 1) / 2)).prod := by
          refine Multiset.prod_map_le_prod_map₀ _ _
            (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity) fun z _ ↦ ?_
          have hfac_z : (∏ j ∈ Finset.Icc 1 J, ‖1 - z ^ (j * n)‖ ^ (J + 1 - j)) =
              max 1 ‖z‖ ^ (n * S₂) *
                ∏ j ∈ Finset.Icc 1 J,
                  ‖1 - (if ‖z‖ ≤ 1 then z ^ n else (z⁻¹) ^ n) ^ j‖ ^ (J + 1 - j) := by
            have hcongr : (∏ j ∈ Finset.Icc 1 J, ‖1 - z ^ (j * n)‖ ^ (J + 1 - j)) =
                ∏ j ∈ Finset.Icc 1 J,
                  (max 1 ‖z‖ ^ (j * n * (J + 1 - j)) *
                    ‖1 - (if ‖z‖ ≤ 1 then z ^ n else (z⁻¹) ^ n) ^ j‖ ^ (J + 1 - j)) :=
              Finset.prod_congr rfl fun j _ ↦ by
                rw [norm_one_sub_pow_eq_max_pow_mul n j, mul_pow, ← pow_mul]
            rw [hcongr, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
            congr 2; dsimp [S₂]; rw [Finset.mul_sum]
            exact (Finset.sum_congr rfl fun j _ ↦ by ring).symm
          have hw_norm : ‖if ‖z‖ ≤ 1 then z ^ n else (z⁻¹) ^ n‖ ≤ 1 := by
            split_ifs with hz
            · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz
            · push Not at hz; rw [norm_pow, norm_inv]
              exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hz.le)
          rw [hfac_z]
          exact mul_le_mul_of_nonneg_left (prod_norm_one_sub_pow_le hw_norm) (by positivity)
    _ = Pc.mahlerMeasure ^ (n * S₂) * (((J : ℝ) + 1) ^ (((J : ℝ) + 1) / 2)) ^ d := by
          have hcard : Multiset.card Pc.roots = d :=
            (IsAlgClosed.splits Pc).natDegree_eq_card_roots.symm.trans hPc_deg
          have hm_eq : Pc.mahlerMeasure = (Pc.roots.map fun z ↦ max 1 ‖z‖).prod := by
            simp [Pc.mahlerMeasure_eq_leadingCoeff_mul_prod_roots, hPc_monic.leadingCoeff]
          rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
            Multiset.prod_map_pow, hcard, hm_eq]

/-- **Silverman's Geometric-Progression Congruence Theorem**: for every $\varepsilon > 0$, there
exists $c > 0$ depending only on $\varepsilon$ such that whenever $m, n \ge 2$,
$P \in \mathbb{Z}[X]$ is monic of degree $d$ with $n \ge \varepsilon d$, no complex root of $P$ is
a root of unity, and $1 + X + \dots + X^{n-1}$ divides $P$ in $(\mathbb{Z}/m\mathbb{Z})[X]$, one
has $c \log m \le \log M(P)$. -/
theorem silverman_congruence_log_mahlerMeasure {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ {m d n : ℕ} {P : ℤ[X]},
      2 ≤ m → 2 ≤ n → ε * (d : ℝ) ≤ (n : ℝ) →
      P.Monic → P.natDegree = d →
      (∀ z ∈ P.aroots ℂ, ∀ k : ℕ, 0 < k → z ^ k ≠ 1) →
      (geomSeriesPoly n).map (Int.castRingHom (ZMod m)) ∣
        P.map (Int.castRingHom (ZMod m)) →
      c * Real.log (m : ℝ) ≤ Real.log ((P.map (Int.castRingHom ℂ)).mahlerMeasure) := by
  obtain ⟨J, hJ1, hJ_bound⟩ := exists_silverman_cutoff hε
  have hJR_pos : (0 : ℝ) < J := Nat.cast_pos.mpr hJ1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨3 / (4 * ((J : ℝ) + 2)), by positivity, ?_⟩
  intro m d n P hm hn hdn hP hdeg hnoroot hdvd_mod
  let Pc : ℂ[X] := P.map (Int.castRingHom ℂ)
  have hPc_monic : Pc.Monic := hP.map (Int.castRingHom ℂ)
  let S₁ : ℕ := ∑ j ∈ Finset.Icc 1 J, (J + 1 - j)
  let S₂ : ℕ := ∑ j ∈ Finset.Icc 1 J, j * (J + 1 - j)
  have hprod_all : (m : ℝ) ^ ((n - 1) * S₁) ≤
      Pc.mahlerMeasure ^ (n * S₂) * (((J : ℝ) + 1) ^ (((J : ℝ) + 1) / 2)) ^ d :=
    silverman_mahler_pow_product_bound hm hn hP hdeg hnoroot hdvd_mod
  have hmR_ge2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hnR_pos : (0 : ℝ) < n := by positivity
  have hM_pos : 0 < Pc.mahlerMeasure := mahlerMeasure_pos_of_ne_zero hPc_monic.ne_zero
  have hlog_all := Real.log_le_log (by positivity) hprod_all
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_rpow (by positivity)] at hlog_all
  have hS1_eq : (S₁ : ℝ) = (J : ℝ) * ((J : ℝ) + 1) / 2 := by
    linarith [show (2 : ℝ) * S₁ = J * (J + 1) by exact_mod_cast two_mul_sum_Icc_sub_eq J]
  have hS2_eq : (S₂ : ℝ) = (J : ℝ) * ((J : ℝ) + 1) * ((J : ℝ) + 2) / 6 := by
    have h6 : (6 : ℝ) * S₂ = J * (J + 1) * (J + 2) := by
      exact_mod_cast six_mul_sum_Icc_mul_sub_eq J
    linarith
  rw [Nat.cast_mul, Nat.cast_mul, hS1_eq, hS2_eq] at hlog_all
  have hdiv_JJ1 : ((n - 1 : ℕ) : ℝ) * Real.log (m : ℝ) ≤
      (n : ℝ) * (((J : ℝ) + 2) / 3) * Real.log Pc.mahlerMeasure +
        (d : ℝ) * (Real.log ((J : ℝ) + 1) / (J : ℝ)) := by
    have hlhs : ((n - 1 : ℕ) : ℝ) * ((J : ℝ) * ((J : ℝ) + 1) / 2) * Real.log (m : ℝ) =
        ((J : ℝ) * ((J : ℝ) + 1) / 2) * (((n - 1 : ℕ) : ℝ) * Real.log (m : ℝ)) := by ring
    have hrhs : (n : ℝ) * ((J : ℝ) * ((J : ℝ) + 1) * ((J : ℝ) + 2) / 6) *
          Real.log Pc.mahlerMeasure +
          (d : ℝ) * ((((J : ℝ) + 1) / 2) * Real.log ((J : ℝ) + 1)) =
        ((J : ℝ) * ((J : ℝ) + 1) / 2) *
          ((n : ℝ) * (((J : ℝ) + 2) / 3) * Real.log Pc.mahlerMeasure +
            (d : ℝ) * (Real.log ((J : ℝ) + 1) / (J : ℝ))) := by
      field_simp [hJR_pos.ne']; ring
    rw [hlhs, hrhs] at hlog_all
    exact le_of_mul_le_mul_left hlog_all (by positivity)
  have hn1_ge : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
  have hd_le : (d : ℝ) ≤ (n : ℝ) / ε := (le_div_iff₀ hε).mpr (by linarith)
  have hlogm_ge : Real.log 2 ≤ Real.log (m : ℝ) := Real.log_le_log (by norm_num) hmR_ge2
  have hlogm_pos : 0 < Real.log (m : ℝ) := hlog2_pos.trans_le hlogm_ge
  have hstep1 : ((n : ℝ) / 2) * Real.log (m : ℝ) ≤
      (n : ℝ) * (((J : ℝ) + 2) / 3) * Real.log Pc.mahlerMeasure +
        (n : ℝ) * ((1 / 4 : ℝ) * Real.log (m : ℝ)) := by
    have hlogJ_nonneg : 0 ≤ Real.log ((J : ℝ) + 1) / (J : ℝ) :=
      div_nonneg (Real.log_nonneg (by linarith)) hJR_pos.le
    calc
      ((n : ℝ) / 2) * Real.log (m : ℝ)
          ≤ ((n - 1 : ℕ) : ℝ) * Real.log (m : ℝ) :=
            mul_le_mul_of_nonneg_right hn1_ge hlogm_pos.le
      _ ≤ (n : ℝ) * (((J : ℝ) + 2) / 3) * Real.log Pc.mahlerMeasure +
            (d : ℝ) * (Real.log ((J : ℝ) + 1) / (J : ℝ)) := hdiv_JJ1
      _ ≤ (n : ℝ) * (((J : ℝ) + 2) / 3) * Real.log Pc.mahlerMeasure +
            ((n : ℝ) / ε) * (Real.log ((J : ℝ) + 1) / (J : ℝ)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right hd_le hlogJ_nonneg)
      _ = (n : ℝ) * (((J : ℝ) + 2) / 3) * Real.log Pc.mahlerMeasure +
            (n : ℝ) * ((1 / ε) * (Real.log ((J : ℝ) + 1) / (J : ℝ))) := by ring
      _ ≤ (n : ℝ) * (((J : ℝ) + 2) / 3) * Real.log Pc.mahlerMeasure +
            (n : ℝ) * ((1 / 4 : ℝ) * Real.log 2) := by gcongr
      _ ≤ (n : ℝ) * (((J : ℝ) + 2) / 3) * Real.log Pc.mahlerMeasure +
            (n : ℝ) * ((1 / 4 : ℝ) * Real.log (m : ℝ)) := by gcongr
  have hstep2 : (1 / 4 : ℝ) * Real.log (m : ℝ) ≤
      (((J : ℝ) + 2) / 3) * Real.log Pc.mahlerMeasure :=
    le_of_mul_le_mul_left (by linarith) hnR_pos
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith

end SilvermanCongruence

end Polynomial
