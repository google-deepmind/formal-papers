module

public import PaperLib.Analysis.Polynomial.BernsteinLax
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Polynomial.Arestov.CircleHardyNorm
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Polynomial.GaussLucas
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Arestov's Multiplier Operator, Root-Location Admissibility, and Mahler Measure Bound

This module defines Arestov's degree-$n$ diagonal polynomial multiplier `Polynomial.multiplierOp`,
the boundary multiplier norm constant `Polynomial.multiplierNormConst`, and root-location
admissibility `Polynomial.IsAdmissibleMultiplier`, proves conjugate-reciprocal duality, establishes
the Jensen–Fubini truncation identity
`Polynomial.circleAverage_log_max_eq_circleAverage_logMahlerMeasure`, and proves Arestov's sharp
Mahler measure contraction bound `Polynomial.mahlerMeasure_multiplierOp_le`.

## Main declarations

- `Polynomial.multiplierOp`, `Polynomial.multiplierOp_def`, `Polynomial.coeff_multiplierOp`,
  `Polynomial.coeff_multiplierOp_eq_zero_of_gt`, `Polynomial.degree_multiplierOp_le`,
  `Polynomial.natDegree_multiplierOp_le`, `Polynomial.multiplierOp_conjReverse`,
  `Polynomial.multiplierOp_conjReverse_self`.
- `Polynomial.multiplierNormConst`, `Polynomial.multiplierNormConst_def`,
  `Polynomial.multiplierNormConst_nonneg`, `Polynomial.multiplierNormConst_conjReverse`.
- `Polynomial.IsAdmissibleMultiplier`, `Polynomial.isAdmissibleMultiplier_def`,
  `Polynomial.isAdmissibleMultiplier_conjReverse`.
- `Polynomial.intervalIntegrable_logMahlerMeasure_sub_C_mul_exp`,
  `Polynomial.circleAverage_log_max_eq_circleAverage_logMahlerMeasure`,
  `Polynomial.eq_zero_of_isAdmissibleMultiplier_of_multiplierNormConst_eq_zero`,
  `Polynomial.mahlerMeasure_multiplierOp_le`.

## References

* Nisar. A. Rather, Suhail Gulzar, K. A. Thakur, *Zygmund-type inequalities for an operator
  preserving inequalities between polynomials*, arXiv:1304.0444 (2013) (source licensed under
  CC-PDDC).
-/

@[expose] public section

noncomputable section

open scoped Polynomial Real Topology ENNReal

namespace Polynomial

/-- Arestov's degree-$n$ multiplier operator sending $\sum_{k \ge 0} a_k X^k$ to
$\sum_{k=0}^n \gamma_k a_k X^k$. -/
def multiplierOp (n : ℕ) (γ : ℕ → ℂ) : ℂ[X] →ₗ[ℂ] ℂ[X] where
  toFun p := ∑ k ∈ Finset.range (n + 1), monomial k (γ k * p.coeff k)
  map_add' p q := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_add]
  map_smul' c p := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [smul_monomial, mul_left_comm]

/-- Unfolding equation for `Polynomial.multiplierOp`. -/
theorem multiplierOp_def (n : ℕ) (γ : ℕ → ℂ) (p : ℂ[X]) :
    multiplierOp n γ p = ∑ k ∈ Finset.range (n + 1), monomial k (γ k * p.coeff k) := by
  simp [multiplierOp]

/-- Coefficient formula for `Polynomial.multiplierOp`. -/
@[simp, grind =] theorem coeff_multiplierOp (n : ℕ) (γ : ℕ → ℂ) (p : ℂ[X]) (k : ℕ) :
    (multiplierOp n γ p).coeff k = if k ≤ n then γ k * p.coeff k else 0 := by
  rw [multiplierOp_def, finsetSum_coeff]
  simp_rw [coeff_monomial, Finsupp.single_apply]
  by_cases hk : k ≤ n
  · rw [Finset.sum_ite_eq (Finset.range (n + 1)) k]
    simp [hk, Nat.lt_succ_of_le hk]
  · simp only [hk, ↓reduceIte]
    exact Finset.sum_eq_zero fun j hj ↦ ite_eq_right (by rw [Finset.mem_range] at hj; omega)

/-- Every coefficient of `multiplierOp n γ p` strictly above degree `n` vanishes. -/
theorem coeff_multiplierOp_eq_zero_of_gt {n : ℕ} {γ : ℕ → ℂ} {p : ℂ[X]} {k : ℕ} (hk : k > n) :
    (multiplierOp n γ p).coeff k = 0 := by
  simp [coeff_multiplierOp, show ¬ k ≤ n by omega]

/-- The degree of `multiplierOp n γ p` is at most `n`. -/
theorem degree_multiplierOp_le (n : ℕ) (γ : ℕ → ℂ) (p : ℂ[X]) :
    (multiplierOp n γ p).degree ≤ n :=
  (degree_le_iff_coeff_zero _ _).mpr fun _ hk ↦
    coeff_multiplierOp_eq_zero_of_gt (Nat.cast_lt.mp hk)

/-- The natural degree of `multiplierOp n γ p` is at most `n`. -/
theorem natDegree_multiplierOp_le (n : ℕ) (γ : ℕ → ℂ) (p : ℂ[X]) :
    (multiplierOp n γ p).natDegree ≤ n :=
  natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ coeff_multiplierOp_eq_zero_of_gt hk

/-- Conjugate-reciprocal duality for `Polynomial.multiplierOp`:
$(M_\gamma(P^{*,n}))^{*,n} = M_{\gamma^*}(P)$ where $\gamma^*_k = \overline{\gamma_{n-k}}$. -/
theorem multiplierOp_conjReverse (n : ℕ) (γ : ℕ → ℂ) (p : ℂ[X]) :
    (multiplierOp n γ (p.conjReverse n)).conjReverse n =
      multiplierOp n (fun k ↦ starRingEnd ℂ (γ (n - k))) p := by
  ext j
  by_cases hj : j ≤ n
  · have hnj : n - j ≤ n := Nat.sub_le n j
    simp [coeff_conjReverse, coeff_multiplierOp, hj, hnj, show n - (n - j) = j by omega]
  · simp [coeff_conjReverse, coeff_multiplierOp, hj]

/-- Self-duality of `Polynomial.multiplierOp` under double conjugate-reciprocal reflection. -/
theorem multiplierOp_conjReverse_self (n : ℕ) (γ : ℕ → ℂ) (p : ℂ[X]) :
    (multiplierOp n (fun k ↦ starRingEnd ℂ (γ (n - k))) (p.conjReverse n)).conjReverse n =
      multiplierOp n γ p := by
  rw [multiplierOp_conjReverse]
  ext k
  by_cases hk : k ≤ n
  · simp [coeff_multiplierOp, hk, show n - (n - k) = k by omega]
  · simp [coeff_multiplierOp, hk]

/-- Arestov's boundary multiplier norm constant $\max(|\gamma_0|, |\gamma_n|)$. -/
def multiplierNormConst (n : ℕ) (γ : ℕ → ℂ) : ℝ := max ‖γ 0‖ ‖γ n‖

/-- Unfolding equation for `Polynomial.multiplierNormConst`. -/
theorem multiplierNormConst_def (n : ℕ) (γ : ℕ → ℂ) :
    multiplierNormConst n γ = max ‖γ 0‖ ‖γ n‖ := rfl

/-- Arestov's multiplier norm constant is nonnegative. -/
theorem multiplierNormConst_nonneg (n : ℕ) (γ : ℕ → ℂ) : 0 ≤ multiplierNormConst n γ :=
  le_max_of_le_left (norm_nonneg _)

/-- Conjugate-reciprocal reflection preserves `Polynomial.multiplierNormConst`. -/
theorem multiplierNormConst_conjReverse (n : ℕ) (γ : ℕ → ℂ) :
    multiplierNormConst n (fun k ↦ starRingEnd ℂ (γ (n - k))) = multiplierNormConst n γ := by
  simp [multiplierNormConst_def, max_comm]

/-- Admissibility of a degree-$n$ multiplier sequence $\gamma$: either
$\gamma_0 = \dots = \gamma_n = 0$, or `multiplierOp n γ` preserves root confinement to the closed
unit disk $\{|z| \le 1\}$ for polynomials of exact degree $n$, or `multiplierOp n γ` preserves root
confinement to the closed exterior $\{|z| \ge 1\}$ for polynomials of exact degree $n$. -/
def IsAdmissibleMultiplier (n : ℕ) (γ : ℕ → ℂ) : Prop :=
  (∀ k ≤ n, γ k = 0) ∨
    (∀ p : ℂ[X], p.degree = n → (∀ z, p.IsRoot z → ‖z‖ ≤ 1) →
        ∀ z, (multiplierOp n γ p).IsRoot z → ‖z‖ ≤ 1) ∨
    (∀ p : ℂ[X], p.degree = n → (∀ z, p.IsRoot z → 1 ≤ ‖z‖) →
        ∀ z, (multiplierOp n γ p).IsRoot z → 1 ≤ ‖z‖)

/-- Unfolding equation for `Polynomial.IsAdmissibleMultiplier`. -/
theorem isAdmissibleMultiplier_def (n : ℕ) (γ : ℕ → ℂ) :
    IsAdmissibleMultiplier n γ ↔
      (∀ k ≤ n, γ k = 0) ∨
        (∀ p : ℂ[X], p.degree = n → (∀ z, p.IsRoot z → ‖z‖ ≤ 1) →
            ∀ z, (multiplierOp n γ p).IsRoot z → ‖z‖ ≤ 1) ∨
        (∀ p : ℂ[X], p.degree = n → (∀ z, p.IsRoot z → 1 ≤ ‖z‖) →
            ∀ z, (multiplierOp n γ p).IsRoot z → 1 ≤ ‖z‖) :=
  Iff.rfl

private def IsInteriorAdmissible (n : ℕ) (γ : ℕ → ℂ) : Prop :=
  ∀ p : ℂ[X], p.degree = n → (∀ z, p.IsRoot z → ‖z‖ ≤ 1) →
    ∀ z, (multiplierOp n γ p).IsRoot z → ‖z‖ ≤ 1

private def IsExteriorAdmissible (n : ℕ) (γ : ℕ → ℂ) : Prop :=
  ∀ p : ℂ[X], p.degree = n → (∀ z, p.IsRoot z → 1 ≤ ‖z‖) →
    ∀ z, (multiplierOp n γ p).IsRoot z → 1 ≤ ‖z‖

private lemma gamma_zero_ne_zero_of_exterior {n : ℕ} {γ : ℕ → ℂ}
    (hExt : IsExteriorAdmissible n γ) : γ 0 ≠ 0 := by
  let p : ℂ[X] := (X - 1 : ℂ[X]) ^ n
  have hp_monic : p.Monic := (monic_X_sub_C (1 : ℂ)).pow n
  have hp_nat : p.natDegree = n := by
    rw [natDegree_pow, ← C_1, natDegree_X_sub_C, mul_one]
  have hp_deg : p.degree = n :=
    le_antisymm (degree_le_of_natDegree_le hp_nat.le)
      (hp_nat ▸ le_degree_of_ne_zero (leadingCoeff_ne_zero.mpr hp_monic.ne_zero))
  have hp_roots : ∀ z : ℂ, p.IsRoot z → 1 ≤ ‖z‖ := by
    intro z hz
    rw [IsRoot.def, eval_pow, eval_sub, eval_X, eval_one, pow_eq_zero_iff'] at hz
    have hz1 : z = 1 := sub_eq_zero.mp hz.1
    simp [hz1]
  intro h0
  have hroot0 : (multiplierOp n γ p).IsRoot 0 := by
    rw [IsRoot.def, ← coeff_zero_eq_eval_zero, coeff_multiplierOp,
      ite_eq_left (Nat.zero_le n), h0, zero_mul]
  have h1 := hExt p hp_deg hp_roots 0 hroot0
  norm_num at h1

private lemma gamma_nat_ne_zero_of_interior {n : ℕ} {γ : ℕ → ℂ}
    (hInt : IsInteriorAdmissible n γ) : γ n ≠ 0 := by
  let p : ℂ[X] := (X : ℂ[X]) ^ n
  have hp_deg : p.degree = n := degree_X_pow n
  have hp_roots : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1 := by
    intro z hz
    rw [IsRoot.def, eval_pow, eval_X, pow_eq_zero_iff'] at hz
    simp [hz.1]
  intro hn
  have hmp0 : multiplierOp n γ p = 0 := by
    ext k
    rw [coeff_multiplierOp, coeff_zero]
    split_ifs with hk
    · by_cases hkn : k = n
      · subst hkn; simp [hn]
      · simp [p, coeff_X_pow, hkn]
    · rfl
  have hroot2 : (multiplierOp n γ p).IsRoot 2 := by simp [hmp0]
  have hle := hInt p hp_deg hp_roots 2 hroot2
  norm_num at hle

private lemma eval_ne_zero_of_rouche_approx {P : ℂ[X]} (hP : P ≠ 0) {U : Set ℂ}
    (hU : IsOpen U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (happrox : ∀ m₀ > 0, ∀ δ > 0, Metric.closedBall z₀ δ ⊆ U →
      ∃ Q : ℂ[X], (∀ w ∈ Metric.ball z₀ δ, Q.eval w ≠ 0) ∧
        ∀ w ∈ Metric.sphere z₀ δ, ‖Q.eval w - P.eval w‖ < m₀) :
    P.eval z₀ ≠ 0 := by
  intro hz₀_root
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  let S : Finset ℝ := (P.roots.toFinset.erase z₀).image (fun w ↦ ‖w - z₀‖)
  let δ : ℝ := min (r₀ / 2) (if hS : S.Nonempty then S.min' hS / 2 else r₀ / 2)
  have hδ_pos : 0 < δ := by
    refine lt_min (half_pos hr₀) ?_
    split_ifs with hS
    · obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (S.min'_mem hS)
      rw [← heq]
      exact half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hw)))
    · exact half_pos hr₀
  have hδ_sub : Metric.closedBall z₀ δ ⊆ U := by
    intro w hw
    apply hr₀_sub
    rw [Metric.mem_closedBall] at hw
    rw [Metric.mem_ball]
    exact hw.trans_lt (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀))
  have hP_sphere_ne : ∀ w ∈ Metric.sphere z₀ δ, P.eval w ≠ 0 := by
    intro w hw hPw
    rw [Metric.mem_sphere, dist_eq_norm] at hw
    have hw_ne : w ≠ z₀ := fun heq ↦ by subst heq; simp at hw; linarith
    have hw_mem : w ∈ P.roots.toFinset.erase z₀ :=
      Finset.mem_erase.mpr ⟨hw_ne, Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hPw)⟩
    have hS_ne : S.Nonempty := ⟨‖w - z₀‖, Finset.mem_image_of_mem _ hw_mem⟩
    have hmin_le : S.min' hS_ne ≤ ‖w - z₀‖ :=
      S.min'_le _ (Finset.mem_image_of_mem _ hw_mem)
    have hδ_le : δ ≤ S.min' hS_ne / 2 := by
      simpa only [δ, hS_ne, ↓reduceDIte] using min_le_right (r₀ / 2) (S.min' hS_ne / 2)
    have hmin_pos : 0 < S.min' hS_ne := by
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (S.min'_mem hS_ne)
      rw [← heq]
      exact norm_pos_iff.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hu))
    linarith
  have hcomp : IsCompact (Metric.sphere z₀ δ) := isCompact_sphere z₀ δ
  have hsphere_ne : (Metric.sphere z₀ δ).Nonempty :=
    ⟨z₀ + (δ : ℂ), by simp [abs_of_pos hδ_pos]⟩
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
    hcomp.exists_isMinOn hsphere_ne P.continuous.norm.continuousOn
  have hm₀_pos : 0 < ‖P.eval w₀‖ := norm_pos_iff.mpr (hP_sphere_ne w₀ hw₀_mem)
  obtain ⟨Q, hQ_ball, hQ_sphere⟩ := happrox ‖P.eval w₀‖ hm₀_pos δ hδ_pos hδ_sub
  have hrouche := (TauCeti.rouche_exists_eq_zero_iff (f := fun w ↦ P.eval w)
    (g := fun w ↦ Q.eval w) (c := z₀) (R := δ)
    ((Complex.analyticOnNhd_univ_iff_differentiable.mpr P.differentiable).mono
      (Set.subset_univ _))
    ((Complex.analyticOnNhd_univ_iff_differentiable.mpr Q.differentiable).mono
      (Set.subset_univ _))
    (fun w hw ↦ (norm_sub_rev (P.eval w) (Q.eval w) ▸ hQ_sphere w hw).trans_le
      (hw₀_min hw))).mp
    ⟨z₀, Metric.mem_ball_self hδ_pos, hz₀_root⟩
  obtain ⟨w, hw_ball, hw_root⟩ := hrouche
  exact hQ_ball w hw_ball hw_root

private lemma isExteriorAdmissible_conjReverse {n : ℕ} {γ : ℕ → ℂ}
    (hInt : IsInteriorAdmissible n γ) :
    IsExteriorAdmissible n (fun k ↦ starRingEnd ℂ (γ (n - k))) := by
  let γ' : ℕ → ℂ := fun k ↦ starRingEnd ℂ (γ (n - k))
  have hγn : γ n ≠ 0 := gamma_nat_ne_zero_of_interior hInt
  intro q hq_deg hq_roots z hz_root
  have hq_nat : q.natDegree = n := natDegree_eq_of_degree_eq_some hq_deg
  have hq_gt : ∀ j > n, q.coeff j = 0 := fun _ hj ↦
    coeff_eq_zero_of_natDegree_lt (hq_nat ▸ hj)
  have hq_c0 : q.coeff 0 ≠ 0 := fun hc0 ↦ by
    have h1 := hq_roots 0 (by rw [IsRoot.def, ← coeff_zero_eq_eval_zero, hc0])
    norm_num at h1
  let p : ℂ[X] := q.conjReverse n
  have hp_cn : p.coeff n ≠ 0 := by simp [p, coeff_conjReverse, hq_c0]
  have hp_deg : p.degree = n :=
    le_antisymm (degree_conjReverse_le n q) (le_degree_of_ne_zero hp_cn)
  have hp_roots : ∀ w : ℂ, p.IsRoot w → ‖w‖ ≤ 1 := by
    intro w hw
    by_cases hw0 : w = 0
    · simp [hw0]
    · have hqw := (eval_conjReverse_eq_zero_iff hq_gt hw0).mp hw
      have h1 := hq_roots _ hqw
      rw [norm_inv, Complex.norm_conj] at h1
      simpa using inv_le_one_of_one_le₀ h1
  let R : ℂ[X] := multiplierOp n γ p
  have hR_roots : ∀ w : ℂ, R.IsRoot w → ‖w‖ ≤ 1 := hInt p hp_deg hp_roots
  have hR_gt : ∀ j > n, R.coeff j = 0 := fun _ hj ↦ coeff_multiplierOp_eq_zero_of_gt hj
  have hR_cn : R.coeff n ≠ 0 := by simp [R, coeff_multiplierOp, hγn, hp_cn]
  have hmq_eq : multiplierOp n γ' q = R.conjReverse n := by
    have h1 := multiplierOp_conjReverse_self n γ p
    rw [← conjReverse_conjReverse hq_gt]
    have h2 := congrArg (conjReverse n) h1
    rw [conjReverse_conjReverse fun _ hj ↦ coeff_multiplierOp_eq_zero_of_gt hj] at h2
    exact h2
  rw [hmq_eq] at hz_root
  by_cases hz0 : z = 0
  · exfalso
    rw [hz0, IsRoot.def, ← coeff_zero_eq_eval_zero, coeff_conjReverse,
      ite_eq_left (Nat.zero_le n), Nat.sub_zero, map_eq_zero] at hz_root
    exact hR_cn hz_root
  · have hRw := (eval_conjReverse_eq_zero_iff hR_gt hz0).mp hz_root
    have h1 := hR_roots _ hRw
    rw [norm_inv, Complex.norm_conj] at h1
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    calc
      (1 : ℝ) = ‖z‖ * ‖z‖⁻¹ := (mul_inv_cancel₀ hz_pos.ne').symm
      _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left h1 hz_pos.le
      _ = ‖z‖ := mul_one _

private lemma isInteriorAdmissible_conjReverse {n : ℕ} {γ : ℕ → ℂ}
    (hExt : IsExteriorAdmissible n γ) :
    IsInteriorAdmissible n (fun k ↦ starRingEnd ℂ (γ (n - k))) := by
  let γ' : ℕ → ℂ := fun k ↦ starRingEnd ℂ (γ (n - k))
  have hγ0 : γ 0 ≠ 0 := gamma_zero_ne_zero_of_exterior hExt
  have hγ'n : γ' n ≠ 0 := by simp [γ', hγ0]
  intro p hp_deg hp_roots z hz_root
  have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hp_deg
  have hp_nat : p.natDegree = n := natDegree_eq_of_degree_eq_some hp_deg
  let m : ℕ := p.rootMultiplicity 0
  obtain ⟨r, hpr, hnotdvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 0
  simp only [map_zero, sub_zero] at hnotdvd hpr
  have hr0 : r ≠ 0 := fun h ↦ by simp [h] at hnotdvd
  have hr_c0 : r.coeff 0 ≠ 0 := fun hc0 ↦ hnotdvd (X_dvd_iff.mpr hc0)
  have hmn : m ≤ n := by
    have hm_le : m ≤ p.natDegree := by
      have hdvd := pow_rootMultiplicity_dvd p 0
      have hle := natDegree_le_of_dvd hdvd hp0
      simpa [m] using hle
    omega
  have hr_nat : r.natDegree = n - m := by
    have hdeg_eq : (X ^ m * r).natDegree = p.natDegree := congrArg natDegree hpr.symm
    rw [natDegree_mul (pow_ne_zero m X_ne_zero) hr0, natDegree_X_pow, hp_nat] at hdeg_eq
    omega
  have hr_roots : ∀ w : ℂ, r.IsRoot w → ‖w‖ ≤ 1 := fun w hw ↦
    hp_roots w (by rw [hpr, IsRoot.def, eval_mul, hw, mul_zero])
  let P : ℂ[X] := multiplierOp n γ' p
  have hP0 : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : ℂ[X] ↦ f.coeff n) h0
    rw [coeff_multiplierOp, ite_eq_left le_rfl, coeff_zero, mul_eq_zero] at hc
    rcases hc with h1 | h2
    · exact hγ'n h1
    · exact leadingCoeff_ne_zero.mpr hp0 (by rw [leadingCoeff, hp_nat]; exact h2)
  by_contra! hz_gt
  have hU : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  refine eval_ne_zero_of_rouche_approx hP0 hU hz_gt (fun m₀ hm₀ δ _ hsub ↦ ?_) hz_root
  let C₁ : ℝ := ∑ j ∈ Finset.range m,
    (m.choose j : ℝ) * (multiplierOp n γ' (X ^ j * r)).circleSupNorm
  let M_disk : ℝ := max 1 (‖z‖ + δ) ^ n
  have hC₁_nn : 0 ≤ C₁ := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (Nat.cast_nonneg _) (circleSupNorm_nonneg _)
  have hM_pos : 0 < M_disk := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) n
  let ε : ℝ := min (1 / 2) (m₀ / (2 * (M_disk * C₁ + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hm₀ (by positivity))
  have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let p_ε : ℂ[X] := (X + C (ε : ℂ)) ^ m * r
  have hlin_deg : (X + C (ε : ℂ)).natDegree = 1 := natDegree_X_add_C (ε : ℂ)
  have hpow_ne : (X + C (ε : ℂ)) ^ m ≠ 0 := pow_ne_zero m (X_add_C_ne_zero _)
  have hpε_ne : p_ε ≠ 0 := mul_ne_zero hpow_ne hr0
  have hpε_nat : p_ε.natDegree = n := by
    rw [natDegree_mul hpow_ne hr0, natDegree_pow, hlin_deg, mul_one, hr_nat,
      Nat.add_sub_of_le hmn]
  have hpε_gt : ∀ j > n, p_ε.coeff j = 0 := fun _ hj ↦
    coeff_eq_zero_of_natDegree_lt (hpε_nat ▸ hj)
  have hpε_c0 : p_ε.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero, eval_mul, eval_pow, eval_add, eval_X, eval_C, zero_add,
      ← coeff_zero_eq_eval_zero]
    exact mul_ne_zero (pow_ne_zero m (Complex.ofReal_ne_zero.mpr hε_pos.ne')) hr_c0
  have hpε_roots : ∀ w : ℂ, p_ε.IsRoot w → ‖w‖ ≤ 1 := by
    intro w hw
    rw [IsRoot.def, eval_mul, mul_eq_zero] at hw
    rcases hw with hw1 | hw2
    · rw [eval_pow, eval_add, eval_X, eval_C, pow_eq_zero_iff'] at hw1
      have hweq : w = -(ε : ℂ) := eq_neg_of_add_eq_zero_left hw1.1
      rw [hweq, norm_neg, Complex.norm_of_nonneg hε_pos.le]
      exact hε_lt1.le
    · exact hr_roots w hw2
  let q_ε : ℂ[X] := p_ε.conjReverse n
  have hqε_cn : q_ε.coeff n ≠ 0 := by simp [q_ε, coeff_conjReverse, hpε_c0]
  have hqε_deg : q_ε.degree = n :=
    le_antisymm (degree_conjReverse_le n p_ε) (le_degree_of_ne_zero hqε_cn)
  have hqε_roots : ∀ w : ℂ, q_ε.IsRoot w → 1 ≤ ‖w‖ := by
    intro w hw
    by_cases hw0 : w = 0
    · exfalso
      rw [hw0, IsRoot.def, ← coeff_zero_eq_eval_zero, coeff_conjReverse,
        ite_eq_left (Nat.zero_le n), Nat.sub_zero, map_eq_zero] at hw
      exact leadingCoeff_ne_zero.mpr hpε_ne (by rw [leadingCoeff, hpε_nat]; exact hw)
    · have hpw := (eval_conjReverse_eq_zero_iff hpε_gt hw0).mp hw
      have h1 := hpε_roots _ hpw
      rw [norm_inv, Complex.norm_conj] at h1
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      calc
        (1 : ℝ) = ‖w‖ * ‖w‖⁻¹ := (mul_inv_cancel₀ hw_pos.ne').symm
        _ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left h1 hw_pos.le
        _ = ‖w‖ := mul_one _
  let R_ε : ℂ[X] := multiplierOp n γ q_ε
  have hRε_roots : ∀ w : ℂ, R_ε.IsRoot w → 1 ≤ ‖w‖ := hExt q_ε hqε_deg hqε_roots
  have hRε_gt : ∀ j > n, R_ε.coeff j = 0 := fun _ hj ↦ coeff_multiplierOp_eq_zero_of_gt hj
  let P_ε : ℂ[X] := multiplierOp n γ' p_ε
  have hPε_eq : P_ε = R_ε.conjReverse n :=
    (multiplierOp_conjReverse n γ p_ε).symm
  refine ⟨P_ε, fun w hw_ball hw_root ↦ ?_, fun w hw_sphere ↦ ?_⟩
  · have hw_gt1 : 1 < ‖w‖ := hsub (Metric.ball_subset_closedBall hw_ball)
    have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    rw [hPε_eq] at hw_root
    have hRw := (eval_conjReverse_eq_zero_iff hRε_gt hw0).mp hw_root
    have h1 := hRε_roots _ hRw
    rw [norm_inv, Complex.norm_conj] at h1
    have hle1 : ‖w‖ ≤ 1 := by simpa using inv_le_one_of_one_le₀ h1
    linarith
  · have hpow_sub : (X + C (ε : ℂ)) ^ m - X ^ m =
        ∑ j ∈ Finset.range m, C ((m.choose j : ℂ) * (ε : ℂ) ^ (m - j)) * X ^ j := by
      rw [add_pow, Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, mul_one,
        Nat.cast_one, mul_one, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← map_pow, ← map_natCast C (m.choose j), mul_assoc, ← map_mul,
        mul_comm ((ε : ℂ) ^ (m - j)), mul_comm (X ^ j)]
    have hdiff : P_ε - P = ∑ j ∈ Finset.range m,
        ((m.choose j : ℂ) * (ε : ℂ) ^ (m - j)) • multiplierOp n γ' (X ^ j * r) := by
      dsimp only [P_ε, P]
      rw [← map_sub, hpr, ← sub_mul, hpow_sub, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_assoc, ← smul_eq_C_mul, map_smul]
    have hw_norm : ‖w‖ ≤ ‖z‖ + δ := by
      rw [Metric.mem_sphere, dist_eq_norm] at hw_sphere
      calc
        ‖w‖ = ‖(w - z) + z‖ := by ring_nf
        _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
        _ = ‖z‖ + δ := by rw [hw_sphere]; ring
    have hmax_le : max 1 ‖w‖ ^ n ≤ M_disk := by
      refine pow_le_pow_left₀ (by positivity) (max_le (le_max_left _ _) ?_) n
      exact hw_norm.trans (le_max_right _ _)
    calc
      ‖P_ε.eval w - P.eval w‖ = ‖(P_ε - P).eval w‖ := by simp
      _ = ‖∑ j ∈ Finset.range m, ((m.choose j : ℂ) * (ε : ℂ) ^ (m - j)) *
            (multiplierOp n γ' (X ^ j * r)).eval w‖ := by
          rw [hdiff, eval_finsetSum]
          refine congrArg norm (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [eval_smul, smul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range m, ‖((m.choose j : ℂ) * (ε : ℂ) ^ (m - j)) *
            (multiplierOp n γ' (X ^ j * r)).eval w‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range m,
            ε * ((m.choose j : ℝ) * (M_disk * (multiplierOp n γ' (X ^ j * r)).circleSupNorm)) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow,
            Complex.norm_of_nonneg hε_pos.le]
          have hpow_le : ε ^ (m - j) ≤ ε :=
            pow_le_of_le_one hε_pos.le hε_lt1.le (by omega)
          have hev_le : ‖(multiplierOp n γ' (X ^ j * r)).eval w‖ ≤
              M_disk * (multiplierOp n γ' (X ^ j * r)).circleSupNorm := by
            have h1 := norm_eval_le_max_one_norm_pow_mul_circleSupNorm
              (n := n) (p := multiplierOp n γ' (X ^ j * r))
              (fun _ hk ↦ coeff_multiplierOp_eq_zero_of_gt hk) w
            exact h1.trans (mul_le_mul_of_nonneg_right hmax_le (circleSupNorm_nonneg _))
          calc
            (m.choose j : ℝ) * ε ^ (m - j) * ‖(multiplierOp n γ' (X ^ j * r)).eval w‖
              ≤ (m.choose j : ℝ) * ε *
                  (M_disk * (multiplierOp n γ' (X ^ j * r)).circleSupNorm) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _))
                  hev_le (norm_nonneg _) (by positivity)
            _ = ε * ((m.choose j : ℝ) *
                  (M_disk * (multiplierOp n γ' (X ^ j * r)).circleSupNorm)) := by ring
      _ = ε * (M_disk * C₁) := by
          rw [← Finset.mul_sum]
          congr 1
          simp only [C₁, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ (m₀ / (2 * (M_disk * C₁ + 1))) * (M_disk * C₁) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ < m₀ := by
          have hden : 0 < M_disk * C₁ + 1 := by positivity
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith

/-- Conjugate-reciprocal reflection preserves admissibility of a multiplier sequence. -/
theorem isAdmissibleMultiplier_conjReverse (n : ℕ) (γ : ℕ → ℂ) :
    IsAdmissibleMultiplier n (fun k ↦ starRingEnd ℂ (γ (n - k))) ↔
      IsAdmissibleMultiplier n γ := by
  let γ' : ℕ → ℂ := fun k ↦ starRingEnd ℂ (γ (n - k))
  have h_imp : ∀ α : ℕ → ℂ, IsAdmissibleMultiplier n α →
      IsAdmissibleMultiplier n (fun k ↦ starRingEnd ℂ (α (n - k))) := fun α h ↦ by
    rcases h with h0 | hInt | hExt
    · exact Or.inl fun k hk ↦ by simp [h0 (n - k) (Nat.sub_le n k)]
    · exact Or.inr (Or.inr (isExteriorAdmissible_conjReverse hInt))
    · exact Or.inr (Or.inl (isInteriorAdmissible_conjReverse hExt))
  refine ⟨fun h ↦ ?_, h_imp γ⟩
  have h2 := h_imp γ' h
  rcases h2 with h0 | hInt | hExt
  · exact Or.inl fun k hk ↦ by simpa [γ', show n - (n - k) = k by omega] using h0 k hk
  · refine Or.inr (Or.inl fun p hp_deg hp_roots ↦ ?_)
    have hmp : multiplierOp n (fun k ↦ starRingEnd ℂ (γ' (n - k))) p = multiplierOp n γ p := by
      ext k
      by_cases hk : k ≤ n
      · simp [γ', coeff_multiplierOp, hk, show n - (n - k) = k by omega]
      · simp [coeff_multiplierOp, hk]
    simpa only [hmp] using hInt p hp_deg hp_roots
  · refine Or.inr (Or.inr fun p hp_deg hp_roots ↦ ?_)
    have hmp : multiplierOp n (fun k ↦ starRingEnd ℂ (γ' (n - k))) p = multiplierOp n γ p := by
      ext k
      by_cases hk : k ≤ n
      · simp [γ', coeff_multiplierOp, hk, show n - (n - k) = k by omega]
      · simp [coeff_multiplierOp, hk]
    simpa only [hmp] using hExt p hp_deg hp_roots

private lemma isExteriorAdmissible_of_natDegree_le {n : ℕ} {γ : ℕ → ℂ}
    (hExt : IsExteriorAdmissible n γ) {p : ℂ[X]} (hp0 : p ≠ 0) (hdeg : p.natDegree ≤ n)
    (hroots : ∀ z : ℂ, p.IsRoot z → 1 ≤ ‖z‖) :
    ∀ z : ℂ, (multiplierOp n γ p).IsRoot z → 1 ≤ ‖z‖ := by
  let d : ℕ := p.natDegree
  rcases eq_or_lt_of_le hdeg with hd_eq | hd_lt
  · exact hExt p (le_antisymm (degree_le_of_natDegree_le hdeg)
      (hd_eq ▸ le_degree_of_ne_zero (leadingCoeff_ne_zero.mpr hp0))) hroots
  · have hγ0 : γ 0 ≠ 0 := gamma_zero_ne_zero_of_exterior hExt
    have hp_c0 : p.coeff 0 ≠ 0 := fun hc0 ↦ by
      have h1 := hroots 0 (by rw [IsRoot.def, ← coeff_zero_eq_eval_zero, hc0])
      norm_num at h1
    let P : ℂ[X] := multiplierOp n γ p
    have hP0 : P ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : ℂ[X] ↦ f.coeff 0) h0
      rw [coeff_multiplierOp, ite_eq_left (Nat.zero_le n), coeff_zero, mul_eq_zero] at hc
      exact hc.elim hγ0 hp_c0
    let m : ℕ := n - d
    have hm_pos : 1 ≤ m := by omega
    intro z hz_root
    by_contra! hz_lt
    refine eval_ne_zero_of_rouche_approx hP0 (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1))
      (by simpa [Metric.mem_ball, dist_zero_right] using hz_lt)
      (fun m₀ hm₀ δ _ hsub ↦ ?_) hz_root
    let C₁ : ℝ := ∑ j ∈ Finset.Ico 1 (m + 1),
      (m.choose j : ℝ) * (multiplierOp n γ (X ^ j * p)).circleSupNorm
    have hC₁_nn : 0 ≤ C₁ := Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Nat.cast_nonneg _) (circleSupNorm_nonneg _)
    let ε : ℝ := min 1 (m₀ / (2 * (C₁ + 1)))
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hm₀ (by positivity))
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    let p_ε : ℂ[X] := (C (ε : ℂ) * X + 1) ^ m * p
    have hlin_deg : (C (ε : ℂ) * X + 1).natDegree = 1 := by
      refine le_antisymm ?_ (le_natDegree_of_ne_zero ?_)
      · exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans natDegree_X_le)
          ((natDegree_one (R := ℂ)).le.trans zero_le_one))
      · simp [coeff_one, hε_pos.ne']
    have hlin_ne : C (ε : ℂ) * X + 1 ≠ 0 := fun h0 ↦ by
      have hev := congrArg (eval 0) h0
      simp at hev
    have hpow_ne : (C (ε : ℂ) * X + 1) ^ m ≠ 0 := pow_ne_zero m hlin_ne
    have hpε_ne : p_ε ≠ 0 := mul_ne_zero hpow_ne hp0
    have hpε_nat : p_ε.natDegree = n := by
      rw [natDegree_mul hpow_ne hp0, natDegree_pow, hlin_deg, mul_one]
      dsimp only [m, d]
      omega
    have hpε_deg : p_ε.degree = n :=
      le_antisymm (degree_le_of_natDegree_le hpε_nat.le)
        (hpε_nat ▸ le_degree_of_ne_zero (leadingCoeff_ne_zero.mpr hpε_ne))
    have hpε_roots : ∀ w : ℂ, p_ε.IsRoot w → 1 ≤ ‖w‖ := by
      intro w hw
      rw [IsRoot.def, eval_mul, mul_eq_zero] at hw
      rcases hw with hw1 | hw2
      · rw [eval_pow, eval_add, eval_mul, eval_C, eval_X, eval_one, pow_eq_zero_iff'] at hw1
        have hεc : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_pos.ne'
        have hweq : w = -((ε : ℂ)⁻¹) := by
          calc
            w = (ε : ℂ)⁻¹ * ((ε : ℂ) * w + 1) - (ε : ℂ)⁻¹ := by field_simp [hεc]; ring
            _ = -((ε : ℂ)⁻¹) := by rw [hw1.1]; ring
        rw [hweq, norm_neg, norm_inv, Complex.norm_of_nonneg hε_pos.le]
        exact (one_le_inv₀ hε_pos).mpr hε_le1
      · exact hroots w hw2
    let P_ε : ℂ[X] := multiplierOp n γ p_ε
    have hPε_roots : ∀ w : ℂ, P_ε.IsRoot w → 1 ≤ ‖w‖ := hExt p_ε hpε_deg hpε_roots
    refine ⟨P_ε, fun w hw_ball hw_root ↦ ?_, fun w hw_sphere ↦ ?_⟩
    · have hw_lt1 : ‖w‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hsub (Metric.ball_subset_closedBall hw_ball)
      linarith [hPε_roots w hw_root]
    · have hw_norm : ‖w‖ ≤ 1 := by
        have hb := hsub (Metric.sphere_subset_closedBall hw_sphere)
        rw [Metric.mem_ball, dist_zero_right] at hb
        exact hb.le
      have hpow_sub : (C (ε : ℂ) * X + 1) ^ m - 1 =
          ∑ j ∈ Finset.Ico 1 (m + 1), C ((m.choose j : ℂ) * (ε : ℂ) ^ j) * X ^ j := by
        rw [add_pow, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m + 1)]
        simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one,
          add_sub_cancel_left]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_pow, ← map_pow, map_mul, map_natCast]
        ring
      have hdiff : P_ε - P = ∑ j ∈ Finset.Ico 1 (m + 1),
          ((m.choose j : ℂ) * (ε : ℂ) ^ j) • multiplierOp n γ (X ^ j * p) := by
        dsimp only [P_ε, P]
        rw [← map_sub, show p_ε - p = ((C (ε : ℂ) * X + 1) ^ m - 1) * p by dsimp only [p_ε]; ring,
          hpow_sub, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [mul_assoc, ← smul_eq_C_mul, map_smul]
      calc
        ‖P_ε.eval w - P.eval w‖ = ‖(P_ε - P).eval w‖ := by simp
        _ = ‖∑ j ∈ Finset.Ico 1 (m + 1), ((m.choose j : ℂ) * (ε : ℂ) ^ j) *
              (multiplierOp n γ (X ^ j * p)).eval w‖ := by
            rw [hdiff, eval_finsetSum]
            refine congrArg norm (Finset.sum_congr rfl fun j _ ↦ ?_)
            rw [eval_smul, smul_eq_mul]
        _ ≤ ∑ j ∈ Finset.Ico 1 (m + 1), ‖((m.choose j : ℂ) * (ε : ℂ) ^ j) *
              (multiplierOp n γ (X ^ j * p)).eval w‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.Ico 1 (m + 1),
              ε * ((m.choose j : ℝ) * (multiplierOp n γ (X ^ j * p)).circleSupNorm) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [Finset.mem_Ico] at hj
            rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow,
              Complex.norm_of_nonneg hε_pos.le]
            have hpow_le : ε ^ j ≤ ε := pow_le_of_le_one hε_pos.le hε_le1 (by omega)
            have hev_le : ‖(multiplierOp n γ (X ^ j * p)).eval w‖ ≤
                (multiplierOp n γ (X ^ j * p)).circleSupNorm :=
              norm_eval_le_circleSupNorm_of_norm_le_one hw_norm
            calc
              (m.choose j : ℝ) * ε ^ j * ‖(multiplierOp n γ (X ^ j * p)).eval w‖
                ≤ (m.choose j : ℝ) * ε * (multiplierOp n γ (X ^ j * p)).circleSupNorm :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _))
                    hev_le (norm_nonneg _) (by positivity)
              _ = ε * ((m.choose j : ℝ) * (multiplierOp n γ (X ^ j * p)).circleSupNorm) := by
                  ring
        _ = ε * C₁ := by rw [← Finset.mul_sum]
        _ ≤ (m₀ / (2 * (C₁ + 1))) * C₁ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hC₁_nn
        _ < m₀ := by
            have hden : 0 < C₁ + 1 := by positivity
            rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
            nlinarith

/-- Interval integrability of $\alpha \mapsto \log M(h - r e^{i\alpha})$ and the
**Jensen–Fubini truncation identity** for $h \in \mathbb{C}[X]$ and $r > 0$. -/
theorem intervalIntegrable_logMahlerMeasure_sub_C_mul_exp (h : ℂ[X]) {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable
      (fun α : ℝ ↦ (h - C ((r : ℂ) * Complex.exp (α * Complex.I))).logMahlerMeasure)
      MeasureTheory.volume 0 (2 * π) ∧
    Real.circleAverage (fun z ↦ Real.log (max ‖h.eval z‖ r)) 0 1 =
      (2 * π)⁻¹ * ∫ α in (0 : ℝ)..(2 * π),
        (h - C ((r : ℂ) * Complex.exp (α * Complex.I))).logMahlerMeasure := by
  have hpi : 0 < 2 * π := Real.two_pi_pos
  let M : ℝ := h.circleSupNorm + r
  let C₀ : ℝ := Real.log (M + 1)
  have hM1 : 1 < M + 1 := by linarith [h.circleSupNorm_nonneg]
  have hC₀_pos : 0 < C₀ := Real.log_pos hM1
  let G : ℝ → ℝ → ℝ := fun θ α ↦
    C₀ - Real.log ‖h.eval (circleMap 0 1 θ) - (r : ℂ) * Complex.exp (α * Complex.I)‖
  have hG_nn : ∀ θ α : ℝ, 0 ≤ G θ α := fun θ α ↦ by
    dsimp only [G]
    by_cases h0 : ‖h.eval (circleMap 0 1 θ) - (r : ℂ) * Complex.exp (α * Complex.I)‖ = 0
    · rw [h0, Real.log_zero, sub_zero]
      exact hC₀_pos.le
    · have hpos : 0 < ‖h.eval (circleMap 0 1 θ) - (r : ℂ) * Complex.exp (α * Complex.I)‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hle : ‖h.eval (circleMap 0 1 θ) - (r : ℂ) * Complex.exp (α * Complex.I)‖ ≤ M := by
        calc
          ‖h.eval (circleMap 0 1 θ) - (r : ℂ) * Complex.exp (α * Complex.I)‖
            ≤ ‖h.eval (circleMap 0 1 θ)‖ + ‖(r : ℂ) * Complex.exp (α * Complex.I)‖ :=
              norm_sub_le _ _
          _ ≤ h.circleSupNorm + r := by
              gcongr
              · exact norm_eval_le_circleSupNorm_of_norm_eq_one
                  ((norm_circleMap_zero 1 θ).trans abs_one)
              · simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr]
      exact sub_nonneg.mpr (Real.log_le_log hpos (hle.trans (lt_add_one M).le))
  have hinner : ∀ θ : ℝ, Real.log (max ‖h.eval (circleMap 0 1 θ)‖ r) =
      (2 * π)⁻¹ * ∫ α in (0 : ℝ)..(2 * π),
        Real.log ‖h.eval (circleMap 0 1 θ) - (r : ℂ) * Complex.exp (α * Complex.I)‖ := by
    intro θ
    let P : ℂ[X] := C (-(r : ℂ)) * X + C (h.eval (circleMap 0 1 θ))
    have hr_ne : -(r : ℂ) ≠ 0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hr.ne')
    have hlog := logMahlerMeasure_C_mul_X_add_C hr_ne (h.eval (circleMap 0 1 θ))
    have h1 : P.logMahlerMeasure = Real.log (max ‖h.eval (circleMap 0 1 θ)‖ r) := by
      rw [hlog, norm_neg, Complex.norm_of_nonneg hr.le, norm_mul, norm_inv, norm_neg,
        Complex.norm_of_nonneg hr.le, inv_mul_eq_div,
        Real.posLog_eq_log_max_one (div_nonneg (norm_nonneg _) hr.le),
        ← Real.log_mul hr.ne' (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne',
        mul_max_of_nonneg _ _ hr.le, mul_one, mul_div_cancel₀ _ hr.ne', max_comm]
    have h2 : P.logMahlerMeasure = (2 * π)⁻¹ * ∫ α in (0 : ℝ)..(2 * π),
        Real.log ‖h.eval (circleMap 0 1 θ) - (r : ℂ) * Complex.exp (α * Complex.I)‖ := by
      rw [logMahlerMeasure_def, Real.circleAverage_def, smul_eq_mul]
      congr 1
      refine intervalIntegral.integral_congr fun α _ ↦ ?_
      congr 2
      simp only [P, eval_add, eval_mul, eval_C, eval_X, circleMap, zero_add, one_mul,
        Complex.ofReal_one]
      ring
    exact h1.symm.trans h2
  have hinner_int : ∀ θ : ℝ, IntervalIntegrable (fun α ↦ G θ α) MeasureTheory.volume 0 (2 * π) := by
    intro θ
    let P : ℂ[X] := C (-(r : ℂ)) * X + C (h.eval (circleMap 0 1 θ))
    have hP_int := P.intervalIntegrable_mahlerMeasure
    have heq : (fun α : ℝ ↦ Real.log ‖P.eval (circleMap 0 1 α)‖) =
        fun α : ℝ ↦
          Real.log ‖h.eval (circleMap 0 1 θ) - (r : ℂ) * Complex.exp (α * Complex.I)‖ := by
      ext α
      congr 2
      simp only [P, eval_add, eval_mul, eval_C, eval_X, circleMap, zero_add, one_mul,
        Complex.ofReal_one]
      ring
    rw [heq] at hP_int
    exact (intervalIntegrable_const (μ := MeasureTheory.volume)).sub hP_int
  have houter_int : ∀ α : ℝ, IntervalIntegrable (fun θ ↦ G θ α) MeasureTheory.volume 0 (2 * π) := by
    intro α
    let Q : ℂ[X] := h - C ((r : ℂ) * Complex.exp (α * Complex.I))
    have hQ_int := Q.intervalIntegrable_mahlerMeasure
    have heq : (fun θ : ℝ ↦ Real.log ‖Q.eval (circleMap 0 1 θ)‖) =
        fun θ : ℝ ↦
          Real.log ‖h.eval (circleMap 0 1 θ) - (r : ℂ) * Complex.exp (α * Complex.I)‖ := by
      ext θ; simp [Q]
    rw [heq] at hQ_int
    exact (intervalIntegrable_const (μ := MeasureTheory.volume)).sub hQ_int
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 (2 * π))
  have hG_meas : Measurable (Function.uncurry fun θ α ↦ ENNReal.ofReal (G θ α)) := by
    refine Measurable.ennreal_ofReal (measurable_const.sub (Real.measurable_log.comp ?_))
    have hcont : Continuous fun p : ℝ × ℝ ↦
        ‖h.eval (circleMap 0 1 p.1) - (r : ℂ) * Complex.exp (p.2 * Complex.I)‖ := by fun_prop
    exact hcont.measurable
  have hswap := MeasureTheory.lintegral_lintegral_swap (μ := μ) (ν := μ) hG_meas.aemeasurable
  have h_lhs_eq : (∫⁻ θ, ∫⁻ α, ENNReal.ofReal (G θ α) ∂μ ∂μ) =
      ENNReal.ofReal (2 * π * (2 * π * C₀ -
        ∫ θ in (0 : ℝ)..(2 * π), Real.log (max ‖h.eval (circleMap 0 1 θ)‖ r))) := by
    have h_in : ∀ θ : ℝ, (∫⁻ α, ENNReal.ofReal (G θ α) ∂μ) =
        ENNReal.ofReal (2 * π * (C₀ - Real.log (max ‖h.eval (circleMap 0 1 θ)‖ r))) := by
      intro θ
      have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).mp (hinner_int θ)
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun α ↦ hG_nn θ α),
        ← intervalIntegral.integral_of_le hpi.le]
      have hsub_int : ∫ α in (0 : ℝ)..(2 * π), G θ α =
          2 * π * C₀ - ∫ α in (0 : ℝ)..(2 * π),
            Real.log ‖h.eval (circleMap 0 1 θ) - (r : ℂ) * Complex.exp (α * Complex.I)‖ := by
        rw [intervalIntegral.integral_sub (intervalIntegrable_const (μ := MeasureTheory.volume)) _]
        · simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        · have heq : (fun α : ℝ ↦ Real.log ‖h.eval (circleMap 0 1 θ) -
              (r : ℂ) * Complex.exp (α * Complex.I)‖) = fun α : ℝ ↦ C₀ - G θ α := by
            ext α; simp [G]
          rw [heq]
          exact (intervalIntegrable_const (μ := MeasureTheory.volume)).sub (hinner_int θ)
      rw [hsub_int, hinner θ]
      let J : ℝ := ∫ α in (0 : ℝ)..(2 * π),
        Real.log ‖h.eval (circleMap 0 1 θ) - (r : ℂ) * Complex.exp (α * Complex.I)‖
      change ENNReal.ofReal (2 * π * C₀ - J) =
        ENNReal.ofReal (2 * π * (C₀ - (2 * π)⁻¹ * J))
      congr 1
      field_simp [hpi.ne']
    simp_rw [h_in]
    have h_max_cont : Continuous fun θ : ℝ ↦ Real.log (max ‖h.eval (circleMap 0 1 θ)‖ r) :=
      (by fun_prop : Continuous fun θ : ℝ ↦ max ‖h.eval (circleMap 0 1 θ)‖ r).log fun θ ↦
        ne_of_gt (lt_of_lt_of_le hr (le_max_right _ _))
    have h_max_int : IntervalIntegrable
        (fun θ : ℝ ↦ 2 * π * (C₀ - Real.log (max ‖h.eval (circleMap 0 1 θ)‖ r)))
        MeasureTheory.volume 0 (2 * π) :=
      ((intervalIntegrable_const (μ := MeasureTheory.volume)).sub
        (h_max_cont.intervalIntegrable 0 (2 * π))).const_mul _
    have h_max_nn : ∀ θ : ℝ, 0 ≤ 2 * π * (C₀ - Real.log (max ‖h.eval (circleMap 0 1 θ)‖ r)) := by
      intro θ
      refine mul_nonneg hpi.le (sub_nonneg.mpr (Real.log_le_log
        (lt_of_lt_of_le hr (le_max_right _ _)) ?_))
      calc
        max ‖h.eval (circleMap 0 1 θ)‖ r ≤ max h.circleSupNorm r :=
          max_le_max_right r (norm_eval_le_circleSupNorm_of_norm_eq_one
            ((norm_circleMap_zero 1 θ).trans abs_one))
        _ ≤ h.circleSupNorm + r := max_le (le_add_of_nonneg_right hr.le)
            (le_add_of_nonneg_left h.circleSupNorm_nonneg)
        _ ≤ M + 1 := (lt_add_one M).le
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).mp h_max_int)
      (Filter.Eventually.of_forall h_max_nn),
      ← intervalIntegral.integral_of_le hpi.le, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (intervalIntegrable_const (μ := MeasureTheory.volume))
        (h_max_cont.intervalIntegrable 0 (2 * π))]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  let Φ : ℝ → ℝ≥0∞ := fun α ↦ ∫⁻ θ, ENNReal.ofReal (G θ α) ∂μ
  have hΦ_meas : Measurable Φ := hG_meas.lintegral_prod_left
  have hΦ_eq : ∀ α : ℝ, Φ α = ENNReal.ofReal (2 * π * (C₀ -
      (h - C ((r : ℂ) * Complex.exp (α * Complex.I))).logMahlerMeasure)) := by
    intro α
    dsimp only [Φ]
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).mp (houter_int α)
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun θ ↦ hG_nn θ α),
      ← intervalIntegral.integral_of_le hpi.le]
    let Q : ℂ[X] := h - C ((r : ℂ) * Complex.exp (α * Complex.I))
    have hsub_int : ∫ θ in (0 : ℝ)..(2 * π), G θ α =
        2 * π * C₀ - ∫ θ in (0 : ℝ)..(2 * π), Real.log ‖Q.eval (circleMap 0 1 θ)‖ := by
      have heq : (fun θ : ℝ ↦ G θ α) = fun θ : ℝ ↦ C₀ - Real.log ‖Q.eval (circleMap 0 1 θ)‖ := by
        ext θ; simp [G, Q]
      rw [heq, intervalIntegral.integral_sub
        (intervalIntegrable_const (μ := MeasureTheory.volume)) Q.intervalIntegrable_mahlerMeasure]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [hsub_int]
    have hlogQ : Q.logMahlerMeasure = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
        Real.log ‖Q.eval (circleMap 0 1 θ)‖ := by
      rw [logMahlerMeasure_def, Real.circleAverage_def, smul_eq_mul]
    rw [hlogQ]
    congr 1
    field_simp [hpi.ne']
  let g : ℝ → ℝ := fun α ↦ 2 * π * (C₀ -
    (h - C ((r : ℂ) * Complex.exp (α * Complex.I))).logMahlerMeasure)
  have hg_nn : ∀ α : ℝ, 0 ≤ g α := by
    intro α
    dsimp only [g]
    refine mul_nonneg hpi.le (sub_nonneg.mpr ?_)
    let Q : ℂ[X] := h - C ((r : ℂ) * Complex.exp (α * Complex.I))
    rw [logMahlerMeasure_def, Real.circleAverage_def, smul_eq_mul]
    have hint : ∫ θ in (0 : ℝ)..(2 * π), Real.log ‖Q.eval (circleMap 0 1 θ)‖ ≤
        ∫ _ in (0 : ℝ)..(2 * π), C₀ := by
      refine intervalIntegral.integral_mono_on hpi.le Q.intervalIntegrable_mahlerMeasure
        (intervalIntegrable_const (μ := MeasureTheory.volume)) fun θ _ ↦ ?_
      have hG := hG_nn θ α
      dsimp only [G, Q] at hG ⊢
      simp only [eval_sub, eval_C]
      linarith
    have hC₀_int : ∫ _ in (0 : ℝ)..(2 * π), C₀ = 2 * π * C₀ := by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    rw [hC₀_int] at hint
    have h1 := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hpi.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hpi.ne', one_mul] at h1
  have hg_eq_toReal : g = fun α ↦ (Φ α).toReal := by
    ext α; rw [hΦ_eq α, ENNReal.toReal_ofReal (hg_nn α)]
  have hg_meas : Measurable g := hg_eq_toReal ▸ hΦ_meas.ennreal_toReal
  have hg_fin : MeasureTheory.HasFiniteIntegral g μ := by
    rw [MeasureTheory.HasFiniteIntegral]
    have heq : (fun α ↦ ‖g α‖ₑ) = Φ := by
      ext α; rw [Real.eNorm_of_nonneg (hg_nn α), hΦ_eq α]
    rw [heq, ← hswap, h_lhs_eq]
    exact ENNReal.ofReal_lt_top
  have hg_int_μ : MeasureTheory.Integrable g μ := ⟨hg_meas.aestronglyMeasurable, hg_fin⟩
  have hg_int : IntervalIntegrable g MeasureTheory.volume 0 (2 * π) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).mpr hg_int_μ
  have hlog_int : IntervalIntegrable
      (fun α : ℝ ↦ (h - C ((r : ℂ) * Complex.exp (α * Complex.I))).logMahlerMeasure)
      MeasureTheory.volume 0 (2 * π) := by
    have heq : (fun α : ℝ ↦ (h - C ((r : ℂ) * Complex.exp (α * Complex.I))).logMahlerMeasure) =
        fun α : ℝ ↦ C₀ - (2 * π)⁻¹ * g α := by
      ext α; dsimp only [g]; field_simp [hpi.ne']; ring
    rw [heq]
    exact (intervalIntegrable_const (μ := MeasureTheory.volume)).sub (hg_int.const_mul _)
  refine ⟨hlog_int, ?_⟩
  have h_rhs_eq : (∫⁻ α, Φ α ∂μ) = ENNReal.ofReal (2 * π * (2 * π * C₀ -
      ∫ α in (0 : ℝ)..(2 * π),
        (h - C ((r : ℂ) * Complex.exp (α * Complex.I))).logMahlerMeasure)) := by
    have heq : Φ = fun α ↦ ENNReal.ofReal (g α) := by ext α; exact hΦ_eq α
    rw [heq, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int_μ
      (Filter.Eventually.of_forall hg_nn), ← intervalIntegral.integral_of_le hpi.le]
    simp only [g, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (intervalIntegrable_const (μ := MeasureTheory.volume)) hlog_int,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have heq_ofReal : ENNReal.ofReal (2 * π * (2 * π * C₀ -
      ∫ θ in (0 : ℝ)..(2 * π), Real.log (max ‖h.eval (circleMap 0 1 θ)‖ r))) =
      ENNReal.ofReal (2 * π * (2 * π * C₀ -
        ∫ α in (0 : ℝ)..(2 * π),
          (h - C ((r : ℂ) * Complex.exp (α * Complex.I))).logMahlerMeasure)) := by
    rw [← h_lhs_eq, ← h_rhs_eq, hswap]
  have h_lhs_nn : 0 ≤ 2 * π * (2 * π * C₀ -
      ∫ θ in (0 : ℝ)..(2 * π), Real.log (max ‖h.eval (circleMap 0 1 θ)‖ r)) := by
    have h_max_cont : Continuous fun θ : ℝ ↦ Real.log (max ‖h.eval (circleMap 0 1 θ)‖ r) :=
      (by fun_prop : Continuous fun θ : ℝ ↦ max ‖h.eval (circleMap 0 1 θ)‖ r).log fun θ ↦
        ne_of_gt (lt_of_lt_of_le hr (le_max_right _ _))
    have h1 : ∫ θ in (0 : ℝ)..(2 * π), Real.log (max ‖h.eval (circleMap 0 1 θ)‖ r) ≤
        ∫ _ in (0 : ℝ)..(2 * π), C₀ := by
      refine intervalIntegral.integral_mono_on hpi.le
        (h_max_cont.intervalIntegrable 0 (2 * π))
        (intervalIntegrable_const (μ := MeasureTheory.volume)) fun θ _ ↦ ?_
      refine Real.log_le_log (lt_of_lt_of_le hr (le_max_right _ _)) ?_
      calc
        max ‖h.eval (circleMap 0 1 θ)‖ r ≤ max h.circleSupNorm r :=
          max_le_max_right r (norm_eval_le_circleSupNorm_of_norm_eq_one
            ((norm_circleMap_zero 1 θ).trans abs_one))
        _ ≤ h.circleSupNorm + r := max_le (le_add_of_nonneg_right hr.le)
            (le_add_of_nonneg_left h.circleSupNorm_nonneg)
        _ ≤ M + 1 := (lt_add_one M).le
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1
    exact mul_nonneg hpi.le (sub_nonneg.mpr h1)
  have h_rhs_nn : 0 ≤ 2 * π * (2 * π * C₀ -
      ∫ α in (0 : ℝ)..(2 * π),
        (h - C ((r : ℂ) * Complex.exp (α * Complex.I))).logMahlerMeasure) := by
    have hint_nn : 0 ≤ ∫ α in (0 : ℝ)..(2 * π), g α :=
      intervalIntegral.integral_nonneg hpi.le fun α _ ↦ hg_nn α
    simp only [g, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (intervalIntegrable_const (μ := MeasureTheory.volume)) hlog_int,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_nn
    exact hint_nn
  have heq_real := (ENNReal.ofReal_eq_ofReal_iff h_lhs_nn h_rhs_nn).mp heq_ofReal
  have heq_int : ∫ θ in (0 : ℝ)..(2 * π), Real.log (max ‖h.eval (circleMap 0 1 θ)‖ r) =
      ∫ α in (0 : ℝ)..(2 * π),
        (h - C ((r : ℂ) * Complex.exp (α * Complex.I))).logMahlerMeasure := by
    have h1 := mul_left_cancel₀ hpi.ne' heq_real
    linarith
  rw [Real.circleAverage_def, smul_eq_mul, heq_int]

/-- **Jensen–Fubini truncation identity**: for any $h \in \mathbb{C}[X]$ and $r > 0$,
$\frac{1}{2\pi}\int_0^{2\pi} \log \max(|h(e^{i\theta})|, r)\,d\theta =
\frac{1}{2\pi}\int_0^{2\pi} \log M(h - r e^{i\alpha})\,d\alpha$. -/
theorem circleAverage_log_max_eq_circleAverage_logMahlerMeasure (h : ℂ[X]) {r : ℝ} (hr : 0 < r) :
    Real.circleAverage (fun z ↦ Real.log (max ‖h.eval z‖ r)) 0 1 =
      (2 * π)⁻¹ * ∫ α in (0 : ℝ)..(2 * π),
        (h - C ((r : ℂ) * Complex.exp (α * Complex.I))).logMahlerMeasure :=
  (intervalIntegrable_logMahlerMeasure_sub_C_mul_exp h hr).2

private lemma norm_multiset_prod_neg (s : Multiset ℂ) :
    ‖(s.map fun x : ℂ ↦ -x).prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, norm_neg, ih,
      Multiset.map_cons, Multiset.prod_cons]

private lemma mahlerMeasure_eq_norm_eval_zero_of_roots_ge_one {P : ℂ[X]} (hP : P ≠ 0)
    (hroots : ∀ z : ℂ, P.IsRoot z → 1 ≤ ‖z‖) : P.mahlerMeasure = ‖P.eval 0‖ := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  conv_rhs => rw [(IsAlgClosed.splits P).eq_prod_roots]
  simp only [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, Function.comp_def,
    eval_sub, eval_X, zero_sub, norm_mul]
  rw [norm_multiset_prod_neg]
  congr 1
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun a ha ↦
    max_eq_right (hroots a ((mem_roots hP).mp ha)))

private lemma mahlerMeasure_conjReverse {n : ℕ} {q : ℂ[X]} (hdeg : q.natDegree ≤ n) :
    (q.conjReverse n).mahlerMeasure = q.mahlerMeasure := by
  by_cases hq : q = 0
  · simp [hq]
  have hq_gt : ∀ j > n, q.coeff j = 0 := fun _ hj ↦
    coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hj)
  have hcr_ne : q.conjReverse n ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : ℂ[X] ↦ p.coeff (n - q.natDegree)) h0
    rw [coeff_conjReverse, ite_eq_left (Nat.sub_le n _),
      show n - (n - q.natDegree) = q.natDegree by omega, coeff_zero, map_eq_zero] at hc
    exact leadingCoeff_ne_zero.mpr hq hc
  rw [mahlerMeasure_def_of_ne_zero hcr_ne, mahlerMeasure_def_of_ne_zero hq]
  congr 2
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [norm_eval_conjReverse_of_norm_eq_one hq_gt
    ((norm_circleMap_zero 1 θ).trans abs_one)]

private lemma conjReverse_card_multiset_prod (s : Multiset ℂ) :
    ((s.map fun a ↦ X - C a).prod).conjReverse s.card =
      (s.map fun a ↦ 1 - C (starRingEnd ℂ a) * X).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    let P : ℂ[X] := (s.map fun b ↦ X - C b).prod
    have hP_deg : P.natDegree = s.card := by
      rw [natDegree_multiset_prod_of_monic (s.map fun b ↦ X - C b)
        (fun f hf ↦ by obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hf; exact monic_X_sub_C b)]
      simp
    have hP_gt : ∀ j > s.card, P.coeff j = 0 := fun _ hj ↦
      coeff_eq_zero_of_natDegree_lt (hP_deg ▸ hj)
    have hlin_gt : ∀ j > 1, (X - C a).coeff j = 0 := fun j hj ↦ by
      rw [coeff_sub, coeff_X_of_ne_one (by omega), coeff_C_of_ne_zero (by omega), sub_zero]
    have hlin_cr : (X - C a).conjReverse 1 = 1 - C (starRingEnd ℂ a) * X := by
      ext j
      rcases j with _ | _ | j
      · simp [coeff_conjReverse]
      · simp [coeff_conjReverse, coeff_one]
      · simp [coeff_conjReverse, coeff_one, coeff_monomial]
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    rw [Nat.add_comm s.card 1, conjReverse_mul hlin_gt hP_gt, hlin_cr, ih]

private lemma mahlerMeasure_multiplierOp_le_of_exterior {n : ℕ} {γ : ℕ → ℂ}
    (hExt : IsExteriorAdmissible n γ) {q : ℂ[X]} (hdeg : q.natDegree ≤ n) :
    (multiplierOp n γ q).mahlerMeasure ≤ multiplierNormConst n γ * q.mahlerMeasure := by
  by_cases hq : q = 0
  · simp [hq]
  have hγ0 : γ 0 ≠ 0 := gamma_zero_ne_zero_of_exterior hExt
  let s_in : Multiset ℂ := q.roots.filter (fun a : ℂ ↦ ‖a‖ < 1)
  let s_out : Multiset ℂ := q.roots.filter (fun a : ℂ ↦ ¬ ‖a‖ < 1)
  let q_in : ℂ[X] := (s_in.map fun a ↦ X - C a).prod
  let h : ℂ[X] := C q.leadingCoeff * (s_out.map fun a ↦ X - C a).prod
  have hroots_split : s_in + s_out = q.roots :=
    Multiset.filter_add_not (fun a : ℂ ↦ ‖a‖ < 1) q.roots
  have hq_fac : q = q_in * h := by
    conv_lhs => rw [(IsAlgClosed.splits q).eq_prod_roots, ← hroots_split, Multiset.map_add,
      Multiset.prod_add]
    dsimp only [q_in, h]
    ring
  have hqin_monic : q_in.Monic :=
    monic_multiset_prod_of_monic s_in (fun a ↦ X - C a) (fun a _ ↦ monic_X_sub_C a)
  have hqin_ne : q_in ≠ 0 := hqin_monic.ne_zero
  have hh_ne : h ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr (leadingCoeff_ne_zero.mpr hq))
      (monic_multiset_prod_of_monic s_out (fun a ↦ X - C a)
        (fun a _ ↦ monic_X_sub_C a)).ne_zero
  have hqin_deg : q_in.natDegree = s_in.card := by
    rw [natDegree_multiset_prod_of_monic (s_in.map fun a ↦ X - C a)
      (fun f hf ↦ by obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hf; exact monic_X_sub_C a)]
    simp
  have hh_deg : h.natDegree = s_out.card := by
    rw [natDegree_C_mul (leadingCoeff_ne_zero.mpr hq),
      natDegree_multiset_prod_of_monic (s_out.map fun a ↦ X - C a)
        (fun f hf ↦ by obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hf; exact monic_X_sub_C a)]
    simp
  have hdeg_sum : q_in.natDegree + h.natDegree ≤ n := by
    rw [← natDegree_mul hqin_ne hh_ne, ← hq_fac]
    exact hdeg
  let d_in : ℕ := q_in.natDegree
  let q_star : ℂ[X] := q_in.conjReverse d_in
  have hqstar_eq : q_star = (s_in.map fun a ↦ 1 - C (starRingEnd ℂ a) * X).prod := by
    dsimp only [q_star, d_in]
    rw [hqin_deg, conjReverse_card_multiset_prod]
  have hqstar_deg : q_star.natDegree ≤ d_in :=
    natDegree_le_of_degree_le (degree_conjReverse_le d_in q_in)
  have hh_roots : ∀ z : ℂ, h.IsRoot z → 1 ≤ ‖z‖ := by
    intro z hz
    rw [IsRoot.def, eval_mul, eval_C, mul_eq_zero] at hz
    rcases hz with hlc | hprod
    · exact absurd hlc (leadingCoeff_ne_zero.mpr hq)
    · rw [eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
      obtain ⟨f, ha, hfz⟩ := hprod
      rw [Multiset.mem_map] at ha
      obtain ⟨a, ha_mem, rfl⟩ := ha
      have hza : z = a := sub_eq_zero.mp (by simpa using hfz)
      subst hza
      exact not_lt.mp (Multiset.mem_filter.mp ha_mem).2
  have hqstar_roots : ∀ z : ℂ, q_star.IsRoot z → 1 ≤ ‖z‖ := by
    intro z hz
    rw [IsRoot.def, hqstar_eq, eval_multiset_prod, Multiset.prod_eq_zero_iff,
      Multiset.mem_map] at hz
    obtain ⟨f, hf_mem, hfz⟩ := hz
    rw [Multiset.mem_map] at hf_mem
    obtain ⟨a, ha_mem, rfl⟩ := hf_mem
    have ha_lt : ‖a‖ < 1 := (Multiset.mem_filter.mp ha_mem).2
    have hprod_eq : starRingEnd ℂ a * z = 1 := by
      simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X] at hfz
      linear_combination -hfz
    have ha0 : a ≠ 0 := fun h0 ↦ by simp [h0] at hprod_eq
    have hnorm_eq : ‖a‖ * ‖z‖ = 1 := by
      simpa [norm_mul, Complex.norm_conj] using congrArg norm hprod_eq
    have hle : ‖a‖ * 1 ≤ ‖a‖ * ‖z‖ := by
      rw [mul_one, hnorm_eq]; exact ha_lt.le
    exact le_of_mul_le_mul_left hle (norm_pos_iff.mpr ha0)
  have hqstar_ne : q_star ≠ 0 := fun h0 ↦ by
    have h1 := hqstar_roots 0 (by simp [h0])
    norm_num at h1
  let q_plus : ℂ[X] := q_star * h
  have hqplus_ne : q_plus ≠ 0 := mul_ne_zero hqstar_ne hh_ne
  have hqplus_deg : q_plus.natDegree ≤ n :=
    natDegree_mul_le.trans ((add_le_add hqstar_deg le_rfl).trans hdeg_sum)
  have hqplus_roots : ∀ z : ℂ, q_plus.IsRoot z → 1 ≤ ‖z‖ := by
    intro z hz
    rw [IsRoot.def, eval_mul, mul_eq_zero] at hz
    exact hz.elim (hqstar_roots z) (hh_roots z)
  let A : ℂ[X] := multiplierOp n γ q_plus
  let B : ℂ[X] := multiplierOp n γ q
  have hA_roots : ∀ z : ℂ, A.IsRoot z → 1 ≤ ‖z‖ :=
    isExteriorAdmissible_of_natDegree_le hExt hqplus_ne hqplus_deg hqplus_roots
  have hqplus_c0 : q_plus.coeff 0 ≠ 0 := fun hc0 ↦ by
    have h1 := hqplus_roots 0 (by rw [IsRoot.def, ← coeff_zero_eq_eval_zero, hc0])
    norm_num at h1
  have hA_ne : A ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : ℂ[X] ↦ f.coeff 0) h0
    rw [coeff_multiplierOp, ite_eq_left (Nat.zero_le n), coeff_zero, mul_eq_zero] at hc
    exact hc.elim hγ0 hqplus_c0
  have h_ball : ∀ z : ℂ, ‖z‖ < 1 → ‖B.eval z‖ ≤ ‖A.eval z‖ := by
    intro z hz
    by_contra! hlt
    have hBz_ne : B.eval z ≠ 0 := norm_ne_zero_iff.mp (lt_of_le_of_lt (norm_nonneg _) hlt).ne'
    let lam : ℂ := -(A.eval z / B.eval z)
    have hlam_lt : ‖lam‖ < 1 := by
      rw [norm_neg, norm_div]
      exact (div_lt_one (norm_pos_iff.mpr hBz_ne)).mpr hlt
    let Q_lam : ℂ[X] := (q_star + lam • q_in) * h
    have h_disk_ineq : ∀ w : ℂ, ‖w‖ < 1 →
        ‖q_in.eval w‖ ≤ ‖q_star.eval w‖ ∧ 0 < ‖q_star.eval w‖ := by
      intro w hw
      have hfactor : ∀ a ∈ s_in,
          ‖w - a‖ ≤ ‖1 - starRingEnd ℂ a * w‖ ∧ 0 < ‖1 - starRingEnd ℂ a * w‖ := by
        intro a ha
        have ha_lt : ‖a‖ < 1 := (Multiset.mem_filter.mp ha).2
        have hdiff_sq : Complex.normSq (1 - starRingEnd ℂ a * w) - Complex.normSq (w - a) =
            (1 - Complex.normSq a) * (1 - Complex.normSq w) := by
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
            Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
          ring
        have ha_sq : Complex.normSq a < 1 := by
          rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
        have hw_sq : Complex.normSq w < 1 := by
          rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
        have hpos_diff : 0 < Complex.normSq (1 - starRingEnd ℂ a * w) - Complex.normSq (w - a) := by
          rw [hdiff_sq]
          exact mul_pos (sub_pos.mpr ha_sq) (sub_pos.mpr hw_sq)
        rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hpos_diff
        have hlt_norm : ‖w - a‖ < ‖1 - starRingEnd ℂ a * w‖ := by
          nlinarith [norm_nonneg (w - a), norm_nonneg (1 - starRingEnd ℂ a * w)]
        exact ⟨hlt_norm.le, lt_of_le_of_lt (norm_nonneg _) hlt_norm⟩
      have hprod_aux : ∀ s : Multiset ℂ,
          (∀ a ∈ s, ‖w - a‖ ≤ ‖1 - starRingEnd ℂ a * w‖ ∧ 0 < ‖1 - starRingEnd ℂ a * w‖) →
          ‖(s.map fun a ↦ w - a).prod‖ ≤ ‖(s.map fun a ↦ 1 - starRingEnd ℂ a * w).prod‖ ∧
            0 < ‖(s.map fun a ↦ 1 - starRingEnd ℂ a * w).prod‖ := by
        intro s hs
        induction s using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          obtain ⟨hle_a, hpos_a⟩ := hs a (Multiset.mem_cons_self a s)
          obtain ⟨hle_s, hpos_s⟩ := ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
          simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul]
          exact ⟨mul_le_mul hle_a hle_s (norm_nonneg _) hpos_a.le, mul_pos hpos_a hpos_s⟩
      obtain ⟨hle_p, hpos_p⟩ := hprod_aux s_in hfactor
      have h1 : ‖q_in.eval w‖ = ‖(s_in.map fun a ↦ w - a).prod‖ := by
        simp [q_in, eval_multiset_prod, Multiset.map_map]
      have h2 : ‖q_star.eval w‖ = ‖(s_in.map fun a ↦ 1 - starRingEnd ℂ a * w).prod‖ := by
        simp [hqstar_eq, eval_multiset_prod, Multiset.map_map]
      exact ⟨by rwa [h1, h2], by rwa [h2]⟩
    have hQlam_no_root : ∀ w : ℂ, ‖w‖ < 1 → ¬ Q_lam.IsRoot w := by
      intro w hw hroot
      rw [IsRoot.def, eval_mul, mul_eq_zero] at hroot
      rcases hroot with h1 | h2
      · obtain ⟨hle_w, hpos_w⟩ := h_disk_ineq w hw
        rw [eval_add, eval_smul, smul_eq_mul] at h1
        have hnorm_eq : ‖q_star.eval w‖ = ‖lam * q_in.eval w‖ := by
          have heq : q_star.eval w = -(lam * q_in.eval w) := eq_neg_of_add_eq_zero_left h1
          rw [heq, norm_neg]
        rw [norm_mul] at hnorm_eq
        have hstrict : ‖lam‖ * ‖q_in.eval w‖ < ‖q_star.eval w‖ :=
          calc
            ‖lam‖ * ‖q_in.eval w‖ ≤ ‖lam‖ * ‖q_star.eval w‖ :=
              mul_le_mul_of_nonneg_left hle_w (norm_nonneg _)
            _ < 1 * ‖q_star.eval w‖ := mul_lt_mul_of_pos_right hlam_lt hpos_w
            _ = ‖q_star.eval w‖ := one_mul _
        linarith
      · exact absurd (hh_roots w h2) (not_le_of_gt hw)
    have hQlam_ne : Q_lam ≠ 0 := fun h0 ↦ hQlam_no_root 0 (by simp) (by simp [h0])
    have hQlam_deg : Q_lam.natDegree ≤ n := by
      have hsum_deg : (q_star + lam • q_in).natDegree ≤ d_in :=
        (natDegree_add_le _ _).trans (max_le hqstar_deg (natDegree_smul_le lam q_in))
      exact natDegree_mul_le.trans ((add_le_add hsum_deg le_rfl).trans hdeg_sum)
    have hQlam_roots : ∀ w : ℂ, Q_lam.IsRoot w → 1 ≤ ‖w‖ := fun w hw ↦
      not_lt.mp fun hlt ↦ hQlam_no_root w hlt hw
    have hMQ_roots := isExteriorAdmissible_of_natDegree_le hExt hQlam_ne hQlam_deg hQlam_roots
    have hMQ_eq : multiplierOp n γ Q_lam = A + lam • B := by
      have hQ_eq : Q_lam = q_plus + lam • q := by
        dsimp only [Q_lam, q_plus]
        rw [hq_fac, add_mul, smul_mul_assoc]
      rw [hQ_eq, map_add, map_smul]
    have hz_root_MQ : (multiplierOp n γ Q_lam).IsRoot z := by
      rw [hMQ_eq, IsRoot.def, eval_add, eval_smul, smul_eq_mul]
      dsimp only [lam]
      field_simp [hBz_ne]
      ring
    exact absurd (hMQ_roots z hz_root_MQ) (not_le_of_gt hz)
  have h_closedBall : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖B.eval z‖ ≤ ‖A.eval z‖ := by
    intro z hz
    have hsub : closure (Metric.ball (0 : ℂ) 1) ⊆ {w : ℂ | ‖B.eval w‖ ≤ ‖A.eval w‖} :=
      (isClosed_le B.continuous.norm A.continuous.norm).closure_subset_iff.mpr fun w hw ↦
        h_ball w (by simpa [Metric.mem_ball, dist_zero_right] using hw)
    rw [closure_ball (0 : ℂ) one_ne_zero] at hsub
    exact hsub (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
  have hB_le_A : B.mahlerMeasure ≤ A.mahlerMeasure := by
    by_cases hB0 : B = 0
    · simp [hB0, A.mahlerMeasure_nonneg]
    have hpi : 0 < 2 * π := Real.two_pi_pos
    rw [mahlerMeasure_def_of_ne_zero hB0, mahlerMeasure_def_of_ne_zero hA_ne]
    refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hpi.le))
    rw [intervalIntegral.integral_of_le hpi.le, intervalIntegral.integral_of_le hpi.le]
    refine MeasureTheory.setIntegral_mono_ae_restrict
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).mp B.intervalIntegrable_mahlerMeasure)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le).mp A.intervalIntegrable_mahlerMeasure)
      ?_
    filter_upwards [ae_norm_eval_circleMap_pos hB0] with θ hθ
    exact Real.log_le_log hθ (h_closedBall _ ((norm_circleMap_zero 1 θ).trans abs_one).le)
  have hA_eq : A.mahlerMeasure = ‖γ 0‖ * q.mahlerMeasure := by
    rw [mahlerMeasure_eq_norm_eval_zero_of_roots_ge_one hA_ne hA_roots,
      ← coeff_zero_eq_eval_zero]
    simp only [A, coeff_multiplierOp, Nat.zero_le, ↓reduceIte, norm_mul]
    rw [coeff_zero_eq_eval_zero q_plus,
      ← mahlerMeasure_eq_norm_eval_zero_of_roots_ge_one hqplus_ne hqplus_roots]
    dsimp only [q_plus, q_star]
    rw [mahlerMeasure_mul, mahlerMeasure_conjReverse le_rfl, ← mahlerMeasure_mul, ← hq_fac]
  calc
    B.mahlerMeasure ≤ A.mahlerMeasure := hB_le_A
    _ = ‖γ 0‖ * q.mahlerMeasure := hA_eq
    _ ≤ multiplierNormConst n γ * q.mahlerMeasure :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) q.mahlerMeasure_nonneg

/-- If `IsAdmissibleMultiplier n γ` and `multiplierNormConst n γ = 0`, then `γ k = 0` for all
`k ≤ n`. -/
theorem eq_zero_of_isAdmissibleMultiplier_of_multiplierNormConst_eq_zero {n : ℕ} {γ : ℕ → ℂ}
    (hadm : IsAdmissibleMultiplier n γ) (hM : multiplierNormConst n γ = 0) :
    ∀ k ≤ n, γ k = 0 := by
  rcases hadm with h0 | hInt | hExt
  · exact h0
  · exfalso
    have hle : ‖γ n‖ ≤ 0 := hM ▸ le_max_right _ _
    exact gamma_nat_ne_zero_of_interior hInt (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  · exfalso
    have hle : ‖γ 0‖ ≤ 0 := hM ▸ le_max_left _ _
    exact gamma_zero_ne_zero_of_exterior hExt (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

/-- **Arestov's Mahler measure bound (1981)**: if `IsAdmissibleMultiplier n γ` and
`q.natDegree ≤ n`, then `(multiplierOp n γ q).mahlerMeasure ≤ multiplierNormConst n γ *
q.mahlerMeasure`. -/
theorem mahlerMeasure_multiplierOp_le {n : ℕ} {γ : ℕ → ℂ} (hadm : IsAdmissibleMultiplier n γ)
    {q : ℂ[X]} (hdeg : q.natDegree ≤ n) :
    (multiplierOp n γ q).mahlerMeasure ≤ multiplierNormConst n γ * q.mahlerMeasure := by
  rcases hadm with h0 | hInt | hExt
  · have hmp0 : multiplierOp n γ q = 0 := by
      ext k
      by_cases hk : k ≤ n
      · simp [coeff_multiplierOp, hk, h0 k hk]
      · simp [coeff_multiplierOp, hk]
    rw [hmp0, mahlerMeasure_zero]
    exact mul_nonneg (multiplierNormConst_nonneg n γ) q.mahlerMeasure_nonneg
  · let γ' : ℕ → ℂ := fun k ↦ starRingEnd ℂ (γ (n - k))
    have hExt' : IsExteriorAdmissible n γ' := isExteriorAdmissible_conjReverse hInt
    let q' : ℂ[X] := q.conjReverse n
    have hq'_deg : q'.natDegree ≤ n := natDegree_le_of_degree_le (degree_conjReverse_le n q)
    have hbound := mahlerMeasure_multiplierOp_le_of_exterior hExt' hq'_deg
    have hmp_eq : (multiplierOp n γ' q').conjReverse n = multiplierOp n γ q :=
      multiplierOp_conjReverse_self n γ q
    rw [← mahlerMeasure_conjReverse (natDegree_multiplierOp_le n γ' q'), hmp_eq,
      multiplierNormConst_conjReverse, mahlerMeasure_conjReverse hdeg] at hbound
    exact hbound
  · exact mahlerMeasure_multiplierOp_le_of_exterior hExt hdeg

end Polynomial

end
