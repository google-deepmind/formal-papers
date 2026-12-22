module

public import PaperLib.Probability.Moments.DenjoyCarleman
public import PaperLib.Probability.Moments.Hamburger
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.Probability.Moments.MultivariateNussbaum
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed

/-!
# Univariate Carleman Moment Determinacy and Method-of-Moments Weak Convergence

This module connects Hamburger's moment problem and Carleman's divergence criterion with
Billingsley's unbounded method of moments (weak convergence from convergence of all moments to a
moment-determinate probability law on a closed support set $s \subseteq \mathbb{R}$) and its
quantitative applications to convergence in probability for random probability measures.

## Main declarations

- `ProbabilityTheory.existsUnique_probabilityMeasure_of_isHankelPosSemidef_carleman`:
  univariate Carleman moment existence and uniqueness on $\mathbb{R}$ for Hankel positive
  semidefinite normalized sequences satisfying Carleman's divergence condition.
- `ProbabilityTheory.satisfiesCarlemanSeries_of_le_pow`,
  `ProbabilityTheory.satisfiesCarlemanSeries_of_le_two_mul_pow`,
  `ProbabilityTheory.satisfiesCarlemanSeries_const_mul`:
  polynomial-power growth and positive-scaling criteria for Carleman's series divergence.
- `ProbabilityTheory.isHankelPosSemidef_of_tendsto_moments`:
  closure of normalized Hankel positive semidefinite moment sequences under pointwise limits.
- `ProbabilityTheory.IsMomentDeterminate`, `ProbabilityTheory.isMomentDeterminate_def`,
  `ProbabilityTheory.isMomentDeterminate_iff`, `ProbabilityTheory.IsMomentDeterminateOn`,
  `ProbabilityTheory.isMomentDeterminateOn_def`, `ProbabilityTheory.isMomentDeterminateOn_iff`,
  `ProbabilityTheory.isMomentDeterminate_iff_isMomentDeterminateOn_univ`,
  `ProbabilityTheory.isMomentDeterminate_of_carleman`,
  `ProbabilityTheory.isMomentDeterminate_of_not_summable_rpow`,
  `ProbabilityTheory.isMomentDeterminate_of_isCompact_support`:
  moment determinacy for real probability measures on $\mathbb{R}$ and on arbitrary support sets
  $s \subseteq \mathbb{R}$, with Carleman and compact-support sufficiency.
- `ProbabilityTheory.exists_integral_pow_eq_of_tendsto_integral_pow`,
  `ProbabilityTheory.tendsto_of_tendsto_integral_pow_of_isMomentDeterminateOn`,
  `ProbabilityTheory.tendsto_of_tendsto_integral_pow_of_isMomentDeterminate`:
  filter-general existence of moment-realizing cluster limits and Billingsley's method of moments
  for arbitrary (not necessarily compactly supported) moment-determinate probability measures on
  closed subsets $s \subseteq \mathbb{R}$, proved via Prokhorov compactness and uniform
  monomial-tail control.
- `ProbabilityTheory.exists_moment_ball_subset_integral_ball_of_isMomentDeterminate`:
  deterministic finite-moment neighborhood continuity for bounded continuous test functions around
  any moment-determinate law.
- `ProbabilityTheory.tendsto_prob_integral_of_tendsto_moments_in_prob`,
  `ProbabilityTheory.tendsto_prob_integral_of_tendsto_moments_L2`,
  `ProbabilityTheory.tendsto_tsum_integral_of_tendsto_moments_tsum`:
  weak convergence in probability (and its $L^2$/Chebyshev and discrete-sum specializations) for
  random probability measures whose moments converge in probability to those of a moment-determinate
  limit.
- `ProbabilityTheory.isMomentDeterminate_dirac_zero`,
  `ProbabilityTheory.exists_not_isMomentDeterminate`:
  nontrivial positive (Dirac mass at $0$) and negative (Heyde's log-normal distribution) witnesses
  for `IsMomentDeterminate`.

## References

* T. Carleman, *Les fonctions quasi-analytiques*, Gauthier–Villars (1926).
* J. A. Shohat and J. D. Tamarkin, *The Problem of Moments*, AMS (1943).
* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley (1999).
* K. Schmüdgen, *The Moment Problem*, Graduate Texts in Mathematics 277, Springer (2017).
* Angel Chavez, Jacob Waldor, *Limiting Distributions of Sums with Random Spectral Weights*,
  arXiv:2209.11389 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology BoundedContinuousFunction
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Section 1: Univariate Carleman Moment Existence, Uniqueness, and Growth Criteria -/

section UnivariateCarleman

private lemma satisfiesCarlemanSeries_of_eventually_le {M N : ℕ → ℝ}
    (hMN : ∀ n : ℕ, 0 ≤ M (n + 1) ∧ M (n + 1) ≤ N (n + 1))
    (hN : SatisfiesCarlemanSeries N) : SatisfiesCarlemanSeries M := by
  by_cases hzero : ∃ n : ℕ, M (n + 1) ≤ 0
  · exact satisfiesCarlemanSeries_of_exists_nonpos hzero
  · push Not at hzero
    refine Or.inr fun hsum ↦ ?_
    rcases hN with ⟨n, hn⟩ | hN_not
    · exact (hzero n).not_ge ((hMN n).2.trans hn)
    · refine hN_not (Summable.of_nonneg_of_le (fun n ↦ Real.rpow_nonneg
        ((hzero n).le.trans (hMN n).2) _) (fun n ↦ ?_) hsum)
      exact Real.rpow_le_rpow_of_nonpos (hzero n) (hMN n).2
        (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))

/-- Growth criterion for Carleman's series condition: if $0 \le m_{2n} \le (A n)^{2n}$ for some
$A > 0$ and all $n \ge 1$, then $n \mapsto \sqrt{m_{2n}}$ satisfies Carleman's divergence
condition. -/
theorem satisfiesCarlemanSeries_of_le_pow {m : ℕ → ℝ} {A : ℝ} (hA : 0 < A)
    (hm : ∀ n : ℕ, 1 ≤ n → 0 ≤ m (2 * n) ∧ m (2 * n) ≤ (A * n) ^ (2 * n)) :
    SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (m (2 * n))) := by
  refine satisfiesCarlemanSeries_of_eventually_le (N := fun n : ℕ ↦ (A * n) ^ n) ?_ ?_
  · intro n
    refine ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.mpr ⟨pow_nonneg (by positivity) _, ?_⟩⟩
    have h := (hm (n + 1) (Nat.succ_pos n)).2
    simpa [pow_mul, mul_comm 2 (n + 1)] using h
  · refine Or.inr fun hsum ↦ ?_
    have heq : (fun n : ℕ ↦ ((A * ((n + 1 : ℕ) : ℝ)) ^ (n + 1)) ^ (-(1 : ℝ) / ((n : ℝ) + 1))) =
        fun n : ℕ ↦ A⁻¹ * (1 / ((n : ℝ) + 1)) := by
      ext n
      have hbase : 0 < A * ((n + 1 : ℕ) : ℝ) := by positivity
      rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le]
      have hexp : ((n + 1 : ℕ) : ℝ) * (-(1 : ℝ) / ((n : ℝ) + 1)) = -1 := by
        push_cast; field_simp
      rw [hexp, Real.rpow_neg_one, mul_inv, one_div]
      push_cast; rfl
    rw [heq] at hsum
    have hharm : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) := by
      have hmul := hsum.mul_left A
      simpa [← mul_assoc, mul_inv_cancel₀ hA.ne'] using hmul
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp (by
      simpa [Nat.cast_add, Nat.cast_one] using hharm))

/-- Growth criterion with doubled linear factor: if $0 \le m_{2n} \le (A \cdot 2n)^{2n}$ for some
$A > 0$ and all $n \ge 1$, then $n \mapsto \sqrt{m_{2n}}$ satisfies Carleman's divergence
condition. -/
theorem satisfiesCarlemanSeries_of_le_two_mul_pow {m : ℕ → ℝ} {A : ℝ} (hA : 0 < A)
    (hm : ∀ n : ℕ, 1 ≤ n → 0 ≤ m (2 * n) ∧ m (2 * n) ≤ (A * (2 * n)) ^ (2 * n)) :
    SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (m (2 * n))) :=
  satisfiesCarlemanSeries_of_le_pow (A := 2 * A) (by positivity) fun n hn ↦ by
    refine ⟨(hm n hn).1, ?_⟩
    simpa [mul_assoc, mul_left_comm, mul_comm] using (hm n hn).2

/-- Scaling a sequence by a positive constant preserves Carleman's divergence condition. -/
theorem satisfiesCarlemanSeries_const_mul {M : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hM : SatisfiesCarlemanSeries M) :
    SatisfiesCarlemanSeries (fun n : ℕ ↦ c * M n) := by
  by_cases hzero : ∃ n : ℕ, M (n + 1) ≤ 0
  · obtain ⟨n, hn⟩ := hzero
    exact satisfiesCarlemanSeries_of_exists_nonpos ⟨n, mul_nonpos_of_nonneg_of_nonpos hc.le hn⟩
  · push Not at hzero
    refine Or.inr fun hsum ↦ ?_
    rcases hM with ⟨n, hn⟩ | hM_not
    · exact (hzero n).not_ge hn
    · let A : ℝ := min c⁻¹ 1
      have hA : 0 < A := lt_min (inv_pos.mpr hc) one_pos
      have hle : ∀ n : ℕ, A * (M (n + 1)) ^ (-(1 : ℝ) / ((n : ℝ) + 1)) ≤
          (c * M (n + 1)) ^ (-(1 : ℝ) / ((n : ℝ) + 1)) := fun n ↦ by
        rw [Real.mul_rpow hc.le (hzero n).le]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hzero n).le _)
        have hexp_ge : (-1 : ℝ) ≤ -(1 : ℝ) / ((n : ℝ) + 1) := by
          rw [neg_div, neg_le_neg_iff]
          exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
        rcases le_or_gt c 1 with hc1 | hc1
        · exact (min_le_right _ _).trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hc hc1
            (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)))
        · exact (min_le_left _ _).trans (by
            rw [← Real.rpow_neg_one c]
            exact Real.rpow_le_rpow_of_exponent_le hc1.le hexp_ge)
      have hM_sum : Summable (fun n : ℕ ↦ (M (n + 1)) ^ (-(1 : ℝ) / ((n : ℝ) + 1))) := by
        have h1 := (Summable.of_nonneg_of_le
          (fun n ↦ mul_nonneg hA.le (Real.rpow_nonneg (hzero n).le _)) hle hsum).mul_left A⁻¹
        simpa [← mul_assoc, inv_mul_cancel₀ hA.ne'] using h1
      exact hM_not hM_sum

/-- **Univariate Carleman moment theorem on $\mathbb{R}$**: if $m : \mathbb{N} \to \mathbb{R}$ is
normalized ($m_0 = 1$), Hankel positive semidefinite, and satisfies Carleman's divergence condition
for $n \mapsto \sqrt{m_{2n}}$, then there exists a unique Borel probability measure $\mu$ on
$\mathbb{R}$ whose moments equal $m_k$ for every $k \in \mathbb{N}$. -/
theorem existsUnique_probabilityMeasure_of_isHankelPosSemidef_carleman {m : ℕ → ℝ}
    (hm0 : m 0 = 1) (hhankel : IsHankelPosSemidef m)
    (hcarl : SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (m (2 * n)))) :
    ∃! μ : ProbabilityMeasure ℝ,
      ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ) ∧
        ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ) = m k := by
  let eAlg : MvPolynomial (Fin 1) ℝ ≃ₐ[ℝ] Polynomial ℝ := MvPolynomial.uniqueAlgEquiv ℝ (Fin 1)
  let L : MvPolynomial (Fin 1) ℝ →ₗ[ℝ] ℝ := (momentLinearMap m).comp eAlg.toLinearMap
  have hLX : ∀ k : ℕ, L ((MvPolynomial.X (0 : Fin 1)) ^ k) = m k := fun k ↦ by
    change momentLinearMap m (eAlg ((MvPolynomial.X (0 : Fin 1)) ^ k)) = m k
    have hX : eAlg (MvPolynomial.X (0 : Fin 1)) = Polynomial.X := by
      simp [eAlg, MvPolynomial.uniqueAlgEquiv]
    rw [map_pow, hX, momentLinearMap_X_pow]
  have hLQ : ∀ q ∈ AddSubmonoid.sumSq (MvPolynomial (Fin 1) ℝ), 0 ≤ L q := by
    intro q hq
    have hsumsq : IsSumSq q := AddSubmonoid.mem_sumSq.mp hq
    clear hq
    induction hsumsq with
    | zero => simp
    | sq_add a b ih =>
      rw [map_add]
      refine add_nonneg ?_ ih
      change 0 ≤ momentLinearMap m (eAlg (a * a))
      rw [map_mul, ← sq]
      exact isHankelPosSemidef_iff_momentLinearMap_sq_nonneg.mp hhankel (eAlg a)
  have hcarl_mv : ∀ i : Fin 1,
      SatisfiesCarlemanSeries (fun n : ℕ ↦ Real.sqrt (L ((MvPolynomial.X i) ^ (2 * n)))) := by
    intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simpa only [hLX] using hcarl
  obtain ⟨μ₁, hμ₁, hμ₁_uniq⟩ := existsUnique_isMvMomentMeasure_of_satisfiesCarlemanSeries
    (Q := AddSubmonoid.sumSq (MvPolynomial (Fin 1) ℝ)) AddSubmonoid.isQuadraticModule_sumSq
    hLQ hcarl_mv
  have hK_univ : MvPolynomial.basicClosedSet
      (AddSubmonoid.sumSq (MvPolynomial (Fin 1) ℝ) : Set (MvPolynomial (Fin 1) ℝ)) = Set.univ := by
    ext x
    simp only [MvPolynomial.mem_basicClosedSet_iff, Set.mem_univ, iff_true]
    intro p hp
    have hs : IsSumSq p := AddSubmonoid.mem_sumSq.mp hp
    clear hp
    induction hs with
    | zero => simp
    | sq_add a _ ih =>
      rw [map_add, map_mul]
      exact add_nonneg (mul_self_nonneg _) ih
  let π : (Fin 1 → ℝ) ≃ₜ ℝ := Homeomorph.funUnique (Fin 1) ℝ
  have hπ_meas : MeasurableEquiv (Fin 1 → ℝ) ℝ := π.toMeasurableEquiv
  have hbridge : ∀ ν : Measure ℝ, IsFiniteMeasure ν →
      ((∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) ν ∧ ∫ x : ℝ, x ^ k ∂ν = m k) ↔
        IsMvMomentMeasure L (MvPolynomial.basicClosedSet
          (AddSubmonoid.sumSq (MvPolynomial (Fin 1) ℝ) : Set (MvPolynomial (Fin 1) ℝ)))
          (ν.map π.symm)) := by
    intro ν hfin
    rw [hK_univ, isMvMomentMeasure_iff]
    constructor
    · intro hν
      have hfin_map : IsFiniteMeasure (ν.map π.symm) := Measure.isFiniteMeasure_map ν π.symm
      refine ⟨inferInstance, inferInstance, hfin_map, by simp, fun p ↦ ?_⟩
      have hcomp : (fun y : Fin 1 → ℝ ↦ MvPolynomial.eval y p) ∘ π.symm =
          fun x : ℝ ↦ (eAlg p).eval x := by
        ext x
        have hev := MvPolynomial.eval₂_const_uniqueAlgEquiv (R := ℝ) (σ := Fin 1) (f := p)
          (φ := RingHom.id ℝ) (a := x)
        exact hev.symm
      have heval_int : Integrable (fun x : ℝ ↦ (eAlg p).eval x) ν := by
        have hsum : (fun x : ℝ ↦ (eAlg p).eval x) =
            fun x : ℝ ↦ ∑ k ∈ Finset.range ((eAlg p).natDegree + 1),
              (eAlg p).coeff k * x ^ k := by
          ext x
          rw [Polynomial.eval_eq_sum_range]
        rw [hsum]
        exact integrable_finsetSum _ fun k _ ↦ (hν k).1.const_mul _
      have heval_eq : L p = ∫ x : ℝ, (eAlg p).eval x ∂ν := by
        change momentLinearMap m (eAlg p) = _
        have hpoly : eAlg p = ∑ k ∈ Finset.range ((eAlg p).natDegree + 1),
            Polynomial.C ((eAlg p).coeff k) * Polynomial.X ^ k :=
          (eAlg p).as_sum_range_C_mul_X_pow
        have hsum_eval : (fun x : ℝ ↦ (eAlg p).eval x) =
            fun x : ℝ ↦ ∑ k ∈ Finset.range ((eAlg p).natDegree + 1),
              (eAlg p).coeff k * x ^ k := by
          ext x; rw [Polynomial.eval_eq_sum_range]
        rw [hsum_eval, integral_finsetSum _ fun k _ ↦ (hν k).1.const_mul _]
        conv_lhs => rw [hpoly]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Polynomial.smul_eq_C_mul, map_smul, momentLinearMap_X_pow, smul_eq_mul,
          integral_const_mul, (hν k).2]
      refine ⟨(π.symm.isClosedEmbedding.measurableEmbedding.integrable_map_iff
          (g := fun y : Fin 1 → ℝ ↦ MvPolynomial.eval y p)).mpr (by rwa [hcomp]), ?_⟩
      rw [integral_map π.symm.continuous.aemeasurable p.continuous_eval.aestronglyMeasurable]
      have hfun : (fun x : ℝ ↦ MvPolynomial.eval (π.symm x) p) = fun x : ℝ ↦ (eAlg p).eval x :=
        hcomp
      rw [hfun, heval_eq]
    · rintro ⟨_, _, _, _, hrep⟩ k
      have hk := hrep ((MvPolynomial.X (0 : Fin 1)) ^ k)
      have hcomp : (fun y : Fin 1 → ℝ ↦ MvPolynomial.eval y ((MvPolynomial.X (0 : Fin 1)) ^ k)) ∘
          π.symm = fun x : ℝ ↦ x ^ k := by
        ext x; simp [π]
      have hint_k : Integrable (fun x : ℝ ↦ x ^ k) ν := by
        have h1 := (π.symm.isClosedEmbedding.measurableEmbedding.integrable_map_iff
          (g := fun y : Fin 1 → ℝ ↦ MvPolynomial.eval y ((MvPolynomial.X (0 : Fin 1)) ^ k))).mp hk.1
        rwa [hcomp] at h1
      refine ⟨hint_k, ?_⟩
      have hEq := hk.2
      rw [hLX k, integral_map π.symm.continuous.aemeasurable
        ((MvPolynomial.X (0 : Fin 1)) ^ k).continuous_eval.aestronglyMeasurable] at hEq
      have hfun : (fun x : ℝ ↦ MvPolynomial.eval (π.symm x) ((MvPolynomial.X (0 : Fin 1)) ^ k)) =
          fun x : ℝ ↦ x ^ k := hcomp
      rw [hfun] at hEq
      exact hEq.symm
  have hμ₁_fin : IsFiniteMeasure μ₁ := hμ₁.2.2.1
  let μ₀ : Measure ℝ := μ₁.map π
  have hμ₀_fin : IsFiniteMeasure μ₀ := Measure.isFiniteMeasure_map μ₁ π
  have hμ₀_back : μ₀.map π.symm = μ₁ := by
    rw [Measure.map_map π.symm.continuous.measurable π.continuous.measurable]
    simp
  have hμ₀_mom : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ₀ ∧ ∫ x : ℝ, x ^ k ∂μ₀ = m k :=
    (hbridge μ₀ hμ₀_fin).mpr (hμ₀_back.symm ▸ hμ₁)
  have hμ₀_prob : IsProbabilityMeasure μ₀ := by
    refine isProbabilityMeasure_iff_real.mpr ?_
    have h0 := (hμ₀_mom 0).2
    simpa [hm0, integral_const] using h0
  refine ⟨⟨μ₀, hμ₀_prob⟩, hμ₀_mom, fun ν hν ↦ ?_⟩
  apply ProbabilityMeasure.toMeasure_injective
  have hmap_eq : (ν : Measure ℝ).map π.symm = μ₁ :=
    hμ₁_uniq ((ν : Measure ℝ).map π.symm) ((hbridge (ν : Measure ℝ) inferInstance).mp hν)
  calc (ν : Measure ℝ) = ((ν : Measure ℝ).map π.symm).map π := by
        rw [Measure.map_map π.continuous.measurable π.symm.continuous.measurable]; simp
    _ = μ₁.map π := by rw [hmap_eq]

/-- **Closure of Hankel positive semidefinite normalized moment sequences under pointwise limits**:
if a sequence $m_N : \mathbb{N} \to \mathbb{R}$ of Hankel positive semidefinite sequences with
$m_N(0) = 1$ converges pointwise to $m : \mathbb{N} \to \mathbb{R}$, then $m(0) = 1$ and $m$ is
Hankel positive semidefinite. -/
theorem isHankelPosSemidef_of_tendsto_moments {ι : Type*} {l : Filter ι} [NeBot l]
    {mSeq : ι → ℕ → ℝ} {m : ℕ → ℝ}
    (hm0 : ∀ᶠ n in l, mSeq n 0 = 1)
    (hhankel : ∀ᶠ n in l, IsHankelPosSemidef (mSeq n))
    (htend : ∀ k : ℕ, Tendsto (fun n ↦ mSeq n k) l (𝓝 (m k))) :
    m 0 = 1 ∧ IsHankelPosSemidef m := by
  refine ⟨tendsto_nhds_unique (htend 0) (tendsto_const_nhds.congr' (hm0.mono fun _ h ↦ h.symm)),
    fun N c ↦ ?_⟩
  have hsum_tend : Tendsto
      (fun n ↦ ∑ j : Fin N, ∑ k : Fin N, mSeq n ((j : ℕ) + (k : ℕ)) * c j * c k) l
      (𝓝 (∑ j : Fin N, ∑ k : Fin N, m ((j : ℕ) + (k : ℕ)) * c j * c k)) :=
    tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun k _ ↦
      ((htend ((j : ℕ) + (k : ℕ))).mul_const (c j)).mul_const (c k)
  exact ge_of_tendsto hsum_tend (hhankel.mono fun n hn ↦ hn N c)

end UnivariateCarleman

/-! ### Section 2: Moment Determinacy and Billingsley's Method of Moments -/

section MomentDeterminacyAndBillingsley

/-- A Borel probability measure $\mu$ on $\mathbb{R}$ is *moment-determinate* if all its polynomial
moments are finite ($\forall k,\, x^k \in L^1(\mu)$) and every Borel probability measure $\nu$ on
$\mathbb{R}$ having all polynomial moments finite and equal to those of $\mu$ coincides with $\mu$.
-/
@[expose] def IsMomentDeterminate (μ : ProbabilityMeasure ℝ) : Prop :=
  (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ)) ∧
    ∀ ν : ProbabilityMeasure ℝ,
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) ∧
        ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ) = ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)) →
      ν = μ

/-- Definitional unfolding of `ProbabilityTheory.IsMomentDeterminate`. -/
lemma isMomentDeterminate_def (μ : ProbabilityMeasure ℝ) :
    IsMomentDeterminate μ =
      ((∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ)) ∧
        ∀ ν : ProbabilityMeasure ℝ,
          (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) ∧
            ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ) = ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)) →
          ν = μ) := rfl

/-- Characterization of `ProbabilityTheory.IsMomentDeterminate`. -/
@[simp, grind =]
theorem isMomentDeterminate_iff {μ : ProbabilityMeasure ℝ} :
    IsMomentDeterminate μ ↔
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ)) ∧
        ∀ ν : ProbabilityMeasure ℝ,
          (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) ∧
            ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ) = ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)) →
          ν = μ := Iff.rfl

/-- Every polynomial monomial is integrable under a moment-determinate probability measure. -/
theorem IsMomentDeterminate.integrable_pow {μ : ProbabilityMeasure ℝ}
    (hμ : IsMomentDeterminate μ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ) := hμ.1 k

/-- Two probability measures with all finite moments matching a moment-determinate measure agree. -/
theorem IsMomentDeterminate.eq_of_forall_integral_pow_eq {μ ν : ProbabilityMeasure ℝ}
    (hμ : IsMomentDeterminate μ)
    (hν : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) ∧
      ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ) = ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)) :
    ν = μ := hμ.2 ν hν

/-- A Borel probability measure $\mu$ on $\mathbb{R}$ is *moment-determinate on $s \subseteq
\mathbb{R}$* if $\mu(s^c) = 0$, all its polynomial moments are finite, and every Borel probability
measure $\nu$ on $\mathbb{R}$ with $\nu(s^c) = 0$ and matching finite moments coincides with
$\mu$. -/
@[expose] def IsMomentDeterminateOn (s : Set ℝ) (μ : ProbabilityMeasure ℝ) : Prop :=
  (μ : Measure ℝ) sᶜ = 0 ∧
    (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ)) ∧
    ∀ ν : ProbabilityMeasure ℝ, (ν : Measure ℝ) sᶜ = 0 →
      (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) ∧
        ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ) = ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)) →
      ν = μ

/-- Definitional unfolding of `ProbabilityTheory.IsMomentDeterminateOn`. -/
lemma isMomentDeterminateOn_def (s : Set ℝ) (μ : ProbabilityMeasure ℝ) :
    IsMomentDeterminateOn s μ =
      ((μ : Measure ℝ) sᶜ = 0 ∧
        (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ)) ∧
        ∀ ν : ProbabilityMeasure ℝ, (ν : Measure ℝ) sᶜ = 0 →
          (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) ∧
            ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ) = ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)) →
          ν = μ) := rfl

/-- Characterization of `ProbabilityTheory.IsMomentDeterminateOn`. -/
theorem isMomentDeterminateOn_iff {s : Set ℝ} {μ : ProbabilityMeasure ℝ} :
    IsMomentDeterminateOn s μ ↔
      (μ : Measure ℝ) sᶜ = 0 ∧
        (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ)) ∧
        ∀ ν : ProbabilityMeasure ℝ, (ν : Measure ℝ) sᶜ = 0 →
          (∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) ∧
            ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ) = ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)) →
          ν = μ := Iff.rfl

/-- A probability measure that is moment-determinate on $s$ assigns zero measure to $s^c$. -/
theorem IsMomentDeterminateOn.measure_compl_eq_zero {s : Set ℝ} {μ : ProbabilityMeasure ℝ}
    (hμ : IsMomentDeterminateOn s μ) : (μ : Measure ℝ) sᶜ = 0 := hμ.1

/-- Every polynomial monomial is integrable under a probability measure that is moment-determinate
on $s$. -/
theorem IsMomentDeterminateOn.integrable_pow {s : Set ℝ} {μ : ProbabilityMeasure ℝ}
    (hμ : IsMomentDeterminateOn s μ) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ) := hμ.2.1 k

/-- Two probability measures supported on $s$ with all moments matching a probability measure
moment-determinate on $s$ coincide. -/
theorem IsMomentDeterminateOn.eq_of_forall_integral_pow_eq {s : Set ℝ}
    {μ ν : ProbabilityMeasure ℝ} (hμ : IsMomentDeterminateOn s μ)
    (hνs : (ν : Measure ℝ) sᶜ = 0)
    (hν : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) ∧
      ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ) = ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)) :
    ν = μ := hμ.2.2 ν hνs hν

/-- Moment determinacy transfers to any smaller support set carrying full $\mu$-measure. -/
theorem IsMomentDeterminateOn.mono {s t : Set ℝ} {μ : ProbabilityMeasure ℝ}
    (hμ : IsMomentDeterminateOn t μ) (hst : s ⊆ t) (hμs : (μ : Measure ℝ) sᶜ = 0) :
    IsMomentDeterminateOn s μ :=
  ⟨hμs, hμ.2.1, fun ν hνs hν ↦
    hμ.2.2 ν (measure_mono_null (compl_subset_compl.mpr hst) hνs) hν⟩

/-- Full-line moment determinacy is equivalent to moment determinacy on `Set.univ`. -/
theorem isMomentDeterminate_iff_isMomentDeterminateOn_univ {μ : ProbabilityMeasure ℝ} :
    IsMomentDeterminate μ ↔ IsMomentDeterminateOn Set.univ μ := by
  simp [IsMomentDeterminate, IsMomentDeterminateOn]

/-- A Hamburger moment-determinate probability measure concentrated on $s$ is moment-determinate on
$s$. -/
theorem IsMomentDeterminate.isMomentDeterminateOn {s : Set ℝ} {μ : ProbabilityMeasure ℝ}
    (hμ : IsMomentDeterminate μ) (hμs : (μ : Measure ℝ) sᶜ = 0) :
    IsMomentDeterminateOn s μ :=
  (isMomentDeterminate_iff_isMomentDeterminateOn_univ.mp hμ).mono (subset_univ s) hμs

/-- **Carleman sufficiency for moment determinacy**: if all moments of $\mu$ are finite and
$n \mapsto \sqrt{\int x^{2n}\,d\mu}$ satisfies Carleman's divergence condition, then $\mu$ is
moment-determinate. -/
theorem isMomentDeterminate_of_carleman {μ : ProbabilityMeasure ℝ}
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ))
    (hcarl : SatisfiesCarlemanSeries
      (fun n : ℕ ↦ Real.sqrt (∫ x : ℝ, x ^ (2 * n) ∂(μ : Measure ℝ)))) :
    IsMomentDeterminate μ := by
  let m : ℕ → ℝ := fun k ↦ ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)
  have hm0 : m 0 = 1 := by simp [m]
  have hrep_μ : RepresentsHamburgerMoment (μ : Measure ℝ) m :=
    ⟨inferInstance, fun k ↦ ⟨hint k, rfl⟩⟩
  obtain ⟨μ₀, -, huniq⟩ := existsUnique_probabilityMeasure_of_isHankelPosSemidef_carleman
    hm0 hrep_μ.isHankelPosSemidef hcarl
  refine ⟨hint, fun ν hν ↦ ?_⟩
  have h1 : μ = μ₀ := huniq μ fun k ↦ ⟨hint k, rfl⟩
  have h2 : ν = μ₀ := huniq ν hν
  exact h2.trans h1.symm

/-- **Hamburger Carleman determinacy via divergent inverse-root series**: if all moments of $\mu$
are finite and $\sum_{n=1}^\infty (\int x^{2n}\,d\mu)^{-1/(2n)} = \infty$, then $\mu$ is
moment-determinate. -/
theorem isMomentDeterminate_of_not_summable_rpow {μ : ProbabilityMeasure ℝ}
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ))
    (hdiv : ¬ Summable (fun n : ℕ ↦
      (∫ x : ℝ, x ^ (2 * (n + 1)) ∂(μ : Measure ℝ)) ^ (-(1 : ℝ) / (2 * ((n : ℝ) + 1))))) :
    IsMomentDeterminate μ := by
  refine isMomentDeterminate_of_carleman hint (Or.inr ?_)
  have hterm : (fun n : ℕ ↦
      (Real.sqrt (∫ x : ℝ, x ^ (2 * (n + 1)) ∂(μ : Measure ℝ))) ^ (-(1 : ℝ) / ((n : ℝ) + 1))) =
      fun n : ℕ ↦
        (∫ x : ℝ, x ^ (2 * (n + 1)) ∂(μ : Measure ℝ)) ^ (-(1 : ℝ) / (2 * ((n : ℝ) + 1))) := by
    ext n
    have hnn : 0 ≤ ∫ x : ℝ, x ^ (2 * (n + 1)) ∂(μ : Measure ℝ) :=
      integral_nonneg fun x ↦ (even_two_mul (n + 1)).pow_nonneg x
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hnn]
    congr 1
    field_simp
  rwa [hterm]

/-- **Compact support implies moment determinacy**: every Borel probability measure on $\mathbb{R}$
concentrated on a compact set $K \subseteq \mathbb{R}$ is moment-determinate. -/
theorem isMomentDeterminate_of_isCompact_support {μ : ProbabilityMeasure ℝ} {K : Set ℝ}
    (hK : IsCompact K) (hμK : (μ : Measure ℝ) Kᶜ = 0) :
    IsMomentDeterminate μ := by
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.exists_norm_le
  set R := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hae : ∀ᵐ x ∂(μ : Measure ℝ), |x| ≤ R := by
    filter_upwards [ae_iff.mpr hμK] with x hx
    exact (hR₀ x hx).trans (le_max_left _ _)
  have hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ) := fun k ↦
    (integrable_const (R ^ k)).mono' (continuous_id.pow k).aestronglyMeasurable
      (hae.mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg x) hx k)
  refine isMomentDeterminate_of_carleman hint ?_
  refine satisfiesCarlemanSeries_of_le_pow (m := fun k ↦ ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ))
    (A := R + 1) (by positivity) fun n hn ↦ ?_
  have hev_nn : 0 ≤ ∫ x : ℝ, x ^ (2 * n) ∂(μ : Measure ℝ) :=
    integral_nonneg fun x ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) n
  refine ⟨hev_nn, ?_⟩
  calc ∫ x : ℝ, x ^ (2 * n) ∂(μ : Measure ℝ)
    _ ≤ ∫ _ : ℝ, R ^ (2 * n) ∂(μ : Measure ℝ) := by
        refine integral_mono_ae (hint (2 * n)) (integrable_const _) (hae.mono fun x hx ↦ ?_)
        dsimp only
        rw [← (even_two_mul n).pow_abs x]
        exact pow_le_pow_left₀ (abs_nonneg x) hx (2 * n)
    _ = R ^ (2 * n) := by simp
    _ ≤ ((R + 1) * n) ^ (2 * n) := by
        refine pow_le_pow_left₀ hR ?_ (2 * n)
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith

private def realCutoffTent (R : ℝ) (x : ℝ) : ℝ := max 0 (min 1 (R + 1 - |x|))

private lemma continuous_realCutoffTent (R : ℝ) : Continuous (realCutoffTent R) :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_abs))

private lemma realCutoffTent_nonneg (R x : ℝ) : 0 ≤ realCutoffTent R x := le_max_left _ _

private lemma realCutoffTent_le_one (R x : ℝ) : realCutoffTent R x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma realCutoffTent_eq_one {R x : ℝ} (hx : |x| ≤ R) : realCutoffTent R x = 1 := by
  dsimp only [realCutoffTent]; rw [min_eq_left (by linarith), max_eq_right zero_le_one]

private lemma realCutoffTent_eq_zero {R x : ℝ} (hx : R + 1 ≤ |x|) : realCutoffTent R x = 0 := by
  dsimp only [realCutoffTent]; exact max_eq_left (min_le_of_right_le (by linarith))

private noncomputable def truncatedPowBCF (R : ℝ) (hR : 0 ≤ R) (k : ℕ) : ℝ →ᵇ ℝ :=
  ⟨⟨fun x ↦ realCutoffTent R x * x ^ k,
    (continuous_realCutoffTent R).mul (continuous_id.pow k)⟩,
    ⟨2 * (R + 1) ^ k, fun x y ↦ by
      have hpt (z : ℝ) : |realCutoffTent R z * z ^ k| ≤ (R + 1) ^ k := by
        rw [abs_mul, abs_of_nonneg (realCutoffTent_nonneg R z), abs_pow]
        rcases le_or_gt |z| (R + 1) with hz | hz
        · exact (mul_le_of_le_one_left (pow_nonneg (abs_nonneg z) k)
            (realCutoffTent_le_one R z)).trans (pow_le_pow_left₀ (abs_nonneg z) hz k)
        · rw [realCutoffTent_eq_zero hz.le, zero_mul]; positivity
      rw [Real.dist_eq]; exact (abs_sub _ _).trans (by linarith [hpt x, hpt y])⟩⟩

private lemma abs_pow_sub_truncatedPowBCF_le {R : ℝ} (hR : 0 < R) (k : ℕ) (x : ℝ) :
    |x ^ k - truncatedPowBCF R hR.le k x| ≤ x ^ (2 * k + 2) / R ^ (k + 2) := by
  change |x ^ k - realCutoffTent R x * x ^ k| ≤ x ^ (2 * k + 2) / R ^ (k + 2)
  have hx_even : 0 ≤ x ^ (2 * k + 2) := by
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul]; exact pow_nonneg (sq_nonneg x) (k + 1)
  rcases le_or_gt |x| R with hx | hx
  · rw [realCutoffTent_eq_one hx, one_mul, sub_self, abs_zero]
    exact div_nonneg hx_even (pow_nonneg hR.le _)
  · have hfac : x ^ k - realCutoffTent R x * x ^ k = (1 - realCutoffTent R x) * x ^ k := by ring
    rw [hfac, abs_mul, abs_of_nonneg (sub_nonneg.mpr (realCutoffTent_le_one R x)), abs_pow,
      le_div_iff₀ (pow_pos hR (k + 2))]
    have h1 : (1 - realCutoffTent R x) * |x| ^ k ≤ |x| ^ k :=
      mul_le_of_le_one_left (pow_nonneg (abs_nonneg x) k)
        (sub_le_self 1 (realCutoffTent_nonneg R x))
    calc (1 - realCutoffTent R x) * |x| ^ k * R ^ (k + 2)
      _ ≤ |x| ^ k * R ^ (k + 2) := mul_le_mul_of_nonneg_right h1 (pow_nonneg hR.le _)
      _ ≤ |x| ^ k * |x| ^ (k + 2) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hx.le (k + 2))
            (pow_nonneg (abs_nonneg x) k)
      _ = |x| ^ (2 * k + 2) := by rw [← pow_add]; ring_nf
      _ = x ^ (2 * k + 2) := by rw [← abs_pow, abs_of_nonneg hx_even]

/-- If a sequence of probability measures $\mu_n$ converges along a filter $U$ to $\nu$ and has
convergent moments along $U$ (with eventual integrability of all monomials), then all moments of
$\nu$ are finite and equal the limiting moments. -/
private lemma integral_pow_eq_of_tendsto_ultrafilter {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {m : ℕ → ℝ}
    (hμs : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ k) (μs i : Measure ℝ))
    (hmom : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x : ℝ, x ^ k ∂(μs i : Measure ℝ)) l (𝓝 (m k)))
    {U : Ultrafilter ι} (hUl : (U : Filter ι) ≤ l)
    {ν : ProbabilityMeasure ℝ} (hU_tend : Tendsto μs U (𝓝 ν)) :
    ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) ∧
      ∫ x : ℝ, x ^ k ∂(ν : Measure ℝ) = m k := by
  have heven_int : ∀ d : ℕ, Integrable (fun x : ℝ ↦ x ^ (2 * d)) (ν : Measure ℝ) := by
    intro d
    have hlint_n : ∀ n : ℕ,
        ∫⁻ x, ENNReal.ofReal (truncatedPowBCF ((n : ℝ) + 1) (by positivity) (2 * d) x)
            ∂(ν : Measure ℝ) ≤ ENNReal.ofReal (m (2 * d)) := by
      intro n
      let f := truncatedPowBCF ((n : ℝ) + 1) (by positivity) (2 * d)
      have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x ↦
        mul_nonneg (realCutoffTent_nonneg _ x) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) d)
      have hf_le : ∀ x : ℝ, f x ≤ x ^ (2 * d) := fun x ↦
        mul_le_of_le_one_left (by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) d)
          (realCutoffTent_le_one _ x)
      have hweak : Tendsto (fun i ↦ ∫ x, f x ∂(μs i : Measure ℝ)) U
          (𝓝 (∫ x, f x ∂(ν : Measure ℝ))) :=
        (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hU_tend) f
      have hU_int : ∀ᶠ i in (U : Filter ι), Integrable (fun x : ℝ ↦ x ^ (2 * d))
          (μs i : Measure ℝ) := hUl (hμs (2 * d))
      have hle_real : ∫ x, f x ∂(ν : Measure ℝ) ≤ m (2 * d) :=
        le_of_tendsto_of_tendsto hweak ((hmom (2 * d)).mono_left hUl)
          (hU_int.mono fun i hi ↦ integral_mono (f.integrable _) hi hf_le)
      rw [← ofReal_integral_eq_lintegral_ofReal (f.integrable _) (ae_of_all _ hf_nn)]
      exact ENNReal.ofReal_le_ofReal hle_real
    have hliminf : ∀ x : ℝ, ENNReal.ofReal (x ^ (2 * d)) =
        atTop.liminf fun n : ℕ ↦
          ENNReal.ofReal (truncatedPowBCF ((n : ℝ) + 1) (by positivity) (2 * d) x) := fun x ↦ by
      refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_const_nhds.congr' ?_)).liminf_eq.symm
      filter_upwards [eventually_ge_atTop (Nat.ceil |x|)] with n hn
      have hx : |x| ≤ (n : ℝ) + 1 := by
        linarith [Nat.le_ceil |x|, show (Nat.ceil |x| : ℝ) ≤ n from Nat.cast_le.mpr hn]
      change x ^ (2 * d) = realCutoffTent ((n : ℝ) + 1) x * x ^ (2 * d)
      rw [realCutoffTent_eq_one hx, one_mul]
    have hlint_le : ∫⁻ x : ℝ, ENNReal.ofReal (x ^ (2 * d)) ∂(ν : Measure ℝ) ≤
        ENNReal.ofReal (m (2 * d)) :=
      (lintegral_congr hliminf).trans_le
        ((lintegral_liminf_le fun n : ℕ ↦
          (truncatedPowBCF ((n : ℝ) + 1) (by positivity)
            (2 * d)).continuous.measurable.ennreal_ofReal).trans
          (liminf_le_of_frequently_le' (Frequently.of_forall hlint_n)))
    refine ⟨(continuous_id.pow (2 * d)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm,
      show (fun x : ℝ ↦ ‖x ^ (2 * d)‖ₑ) = fun x : ℝ ↦ ENNReal.ofReal (x ^ (2 * d)) from
        funext fun x ↦ Real.eNorm_eq_ofReal (by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) d)]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  intro k
  have hk_int : Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ) :=
    ((integrable_const (1 : ℝ)).add (heven_int k)).mono' (continuous_id.pow k).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_pow]
        change |x| ^ k ≤ 1 + x ^ (2 * k)
        have hx2k_nn : 0 ≤ x ^ (2 * k) := by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) k
        rcases le_or_gt |x| 1 with hx | hx
        · linarith [pow_le_one₀ (abs_nonneg x) hx (n := k)]
        · have hle : |x| ^ k ≤ |x| ^ (2 * k) := pow_le_pow_right₀ hx.le (by omega)
          rw [(even_two_mul k).pow_abs x] at hle
          linarith)
  refine ⟨hk_int, ?_⟩
  have hdiff_n : ∀ n : ℕ,
      |m k - ∫ x, truncatedPowBCF ((n : ℝ) + 1) (by positivity) k x ∂(ν : Measure ℝ)| ≤
        m (2 * k + 2) / ((n : ℝ) + 1) ^ (k + 2) := by
    intro n
    let R : ℝ := (n : ℝ) + 1
    have hR : 0 < R := by positivity
    let f := truncatedPowBCF R hR.le k
    have hweak : Tendsto (fun i ↦ ∫ x, f x ∂(μs i : Measure ℝ)) U (𝓝 (∫ x, f x ∂(ν : Measure ℝ))) :=
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hU_tend) f
    have htend_lhs :
        Tendsto (fun i ↦ |∫ x, x ^ k ∂(μs i : Measure ℝ) - ∫ x, f x ∂(μs i : Measure ℝ)|)
          U (𝓝 |m k - ∫ x, f x ∂(ν : Measure ℝ)|) :=
      (((hmom k).mono_left hUl).sub hweak).abs
    have htend_rhs : Tendsto (fun i ↦ (∫ x, x ^ (2 * k + 2) ∂(μs i : Measure ℝ)) / R ^ (k + 2))
        U (𝓝 (m (2 * k + 2) / R ^ (k + 2))) :=
      ((hmom (2 * k + 2)).mono_left hUl).div_const _
    refine le_of_tendsto_of_tendsto htend_lhs htend_rhs ?_
    filter_upwards [hUl (hμs k), hUl (hμs (2 * k + 2))] with i hik hi2
    rw [← integral_sub hik (f.integrable _)]
    calc |∫ x, (x ^ k - f x) ∂(μs i : Measure ℝ)|
      _ ≤ ∫ x, |x ^ k - f x| ∂(μs i : Measure ℝ) := abs_integral_le_integral_abs
      _ ≤ ∫ x, x ^ (2 * k + 2) / R ^ (k + 2) ∂(μs i : Measure ℝ) :=
          integral_mono (hik.sub (f.integrable _)).abs (hi2.div_const _) fun x ↦
            abs_pow_sub_truncatedPowBCF_le hR k x
      _ = (∫ x, x ^ (2 * k + 2) ∂(μs i : Measure ℝ)) / R ^ (k + 2) := integral_div _ _
  have htend_ν : Tendsto
      (fun n : ℕ ↦ ∫ x, truncatedPowBCF ((n : ℝ) + 1) (by positivity) k x ∂(ν : Measure ℝ))
      atTop (𝓝 (∫ x : ℝ, x ^ k ∂(ν : Measure ℝ))) :=
    tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ ‖x ^ k‖)
      (fun n ↦ (truncatedPowBCF ((n : ℝ) + 1) (by positivity) k).continuous.aestronglyMeasurable)
      hk_int.norm
      (fun n ↦ ae_of_all _ fun x ↦ by
        change ‖realCutoffTent ((n : ℝ) + 1) x * x ^ k‖ ≤ ‖x ^ k‖
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (realCutoffTent_nonneg _ x)]
        exact mul_le_of_le_one_left (abs_nonneg _) (realCutoffTent_le_one _ x))
      (ae_of_all _ fun x ↦ tendsto_const_nhds.congr' <| by
        filter_upwards [eventually_ge_atTop (Nat.ceil |x|)] with n hn
        have hx : |x| ≤ (n : ℝ) + 1 := by
          linarith [Nat.le_ceil |x|, show (Nat.ceil |x| : ℝ) ≤ n from Nat.cast_le.mpr hn]
        change x ^ k = realCutoffTent ((n : ℝ) + 1) x * x ^ k
        rw [realCutoffTent_eq_one hx, one_mul])
  have htend_zero : Tendsto (fun n : ℕ ↦ m (2 * k + 2) / ((n : ℝ) + 1) ^ (k + 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ (k + 2)) atTop (𝓝 ((0 : ℝ) ^ (k + 2))) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.pow (k + 2)
    rw [zero_pow (by omega : k + 2 ≠ 0)] at h0
    have hrw : (fun n : ℕ ↦ m (2 * k + 2) / ((n : ℝ) + 1) ^ (k + 2)) =
        fun n : ℕ ↦ m (2 * k + 2) * (1 / ((n : ℝ) + 1)) ^ (k + 2) := by
      ext n; rw [one_div_pow, div_eq_mul_inv, one_div]
    rw [hrw, ← mul_zero (m (2 * k + 2))]
    exact tendsto_const_nhds.mul h0
  have htend_m : Tendsto
      (fun n : ℕ ↦ ∫ x, truncatedPowBCF ((n : ℝ) + 1) (by positivity) k x ∂(ν : Measure ℝ))
      atTop (𝓝 (m k)) := by
    have hsub : Tendsto
        (fun n : ℕ ↦ m k - ∫ x, truncatedPowBCF ((n : ℝ) + 1) (by positivity) k x ∂(ν : Measure ℝ))
        atTop (𝓝 0) :=
      squeeze_zero_norm (fun n ↦ by rw [Real.norm_eq_abs]; exact hdiff_n n) htend_zero
    simpa using (tendsto_const_nhds (x := m k)).sub hsub
  exact tendsto_nhds_unique htend_ν htend_m

/-- Closed support is preserved under weak convergence along any nontrivial filter. -/
private lemma measure_compl_eq_zero_of_tendsto {ι : Type*} {l : Filter ι} [NeBot l]
    {s : Set ℝ} (hs : IsClosed s) {μs : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ}
    (htend : Tendsto μs l (𝓝 ν)) (hsupp : ∀ᶠ i in l, (μs i : Measure ℝ) sᶜ = 0) :
    (ν : Measure ℝ) sᶜ = 0 := by
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto htend hs.isOpen_compl
  have hzero : Tendsto (fun i ↦ (μs i : Measure ℝ) sᶜ) l (𝓝 0) :=
    tendsto_const_nhds.congr' (hsupp.mono fun i hi ↦ hi.symm)
  rw [hzero.liminf_eq] at hport
  exact nonpos_iff_eq_zero.mp hport

/-- Eventually bounded second moments produce a compact Prokhorov closure containing `μs i`
eventually along any filter. -/
private lemma exists_isCompact_eventually_mem_of_tendsto_integral_sq {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {c : ℝ}
    (h2_int : ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ 2) (μs i : Measure ℝ))
    (h2_lim : Tendsto (fun i ↦ ∫ x : ℝ, x ^ 2 ∂(μs i : Measure ℝ)) l (𝓝 c)) :
    ∃ K : Set (ProbabilityMeasure ℝ), IsCompact K ∧ ∀ᶠ i in l, μs i ∈ K := by
  let M : ℝ := max (c + 1) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let E : Set ι := {i | Integrable (fun x : ℝ ↦ x ^ 2) (μs i : Measure ℝ) ∧
    ∫ x : ℝ, x ^ 2 ∂(μs i : Measure ℝ) ≤ M}
  have hE : ∀ᶠ i in l, i ∈ E := by
    have hlt := h2_lim.eventually (gt_mem_nhds (lt_add_one c))
    filter_upwards [h2_int, hlt] with i hint hlt
    exact ⟨hint, hlt.le.trans (le_max_left _ _)⟩
  let S : Set (ProbabilityMeasure ℝ) := μs '' E
  have htight : IsTightMeasureSet {((ν : ProbabilityMeasure ℝ) : Measure ℝ) | ν ∈ S} := by
    refine isTightMeasureSet_iff_tendsto_measure_norm_gt.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ : ℝ ↦ (0 : ℝ≥0∞))
      (h := fun r : ℝ ↦ ENNReal.ofReal (M / r ^ 2)) tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    · have h0 : Tendsto (fun r : ℝ ↦ M / r ^ 2) atTop (𝓝 0) := by
        have hr : Tendsto (fun r : ℝ ↦ r ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_id
        exact tendsto_const_nhds.div_atTop hr
      have hof : Tendsto (ENNReal.ofReal ∘ fun r : ℝ ↦ M / r ^ 2) atTop (𝓝 (ENNReal.ofReal 0)) :=
        (ENNReal.continuous_ofReal.tendsto 0).comp h0
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using hof
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      refine iSup₂_le fun ρ hρ ↦ ?_
      rcases hρ with ⟨ν, ⟨i, hi, rfl⟩, rfl⟩
      have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := (μs i : Measure ℝ))
        (f := fun x : ℝ ↦ x ^ 2) (ae_of_all _ fun x ↦ sq_nonneg x) hi.1 (r ^ 2)
      have hsub : {x : ℝ | r < ‖x‖} ⊆ {x : ℝ | r ^ 2 ≤ x ^ 2} := fun x hx ↦ by
        rw [Set.mem_ofPred_eq, Real.norm_eq_abs] at hx
        rw [Set.mem_ofPred_eq, ← sq_abs x]
        exact pow_le_pow_left₀ hr.le hx.le 2
      have hmeas_real : (μs i : Measure ℝ).real {x : ℝ | r < ‖x‖} ≤ M / r ^ 2 := by
        rw [le_div_iff₀ (sq_pos_of_pos hr), mul_comm]
        calc r ^ 2 * (μs i : Measure ℝ).real {x : ℝ | r < ‖x‖}
          _ ≤ r ^ 2 * (μs i : Measure ℝ).real {x : ℝ | r ^ 2 ≤ x ^ 2} :=
              mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg r)
          _ ≤ ∫ x : ℝ, x ^ 2 ∂(μs i : Measure ℝ) := hmarkov
          _ ≤ M := hi.2
      rw [← ENNReal.ofReal_toReal (measure_ne_top (μs i : Measure ℝ) _)]
      exact ENNReal.ofReal_le_ofReal hmeas_real
  exact ⟨closure S, isCompact_closure_of_isTightMeasureSet htight,
    hE.mono fun i hi ↦ subset_closure ⟨i, hi, rfl⟩⟩

/-- **Existence of a limiting probability measure realizing converging moments**: if $s \subseteq
\mathbb{R}$ is closed and probability measures $\mu_i$ eventually supported on $s$ have all
polynomial moments eventually integrable and converging along a nontrivial filter $l$ to $m(k)$,
then there exists a probability measure $\mu$ supported on $s$ with all moments integrable and
equal to $m(k)$. -/
theorem exists_integral_pow_eq_of_tendsto_integral_pow
    {ι : Type*} {l : Filter ι} [NeBot l] {s : Set ℝ} (hs : IsClosed s)
    {μs : ι → ProbabilityMeasure ℝ} {m : ℕ → ℝ}
    (hμs_supp : ∀ᶠ i in l, (μs i : Measure ℝ) sᶜ = 0)
    (hμs_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ k) (μs i : Measure ℝ))
    (hμs_lim : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x : ℝ, x ^ k ∂(μs i : Measure ℝ)) l (𝓝 (m k))) :
    ∃ μ : ProbabilityMeasure ℝ, (μ : Measure ℝ) sᶜ = 0 ∧
      ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ) ∧
        ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ) = m k := by
  obtain ⟨K, hK, hK_ev⟩ :=
    exists_isCompact_eventually_mem_of_tendsto_integral_sq (hμs_int 2) (hμs_lim 2)
  obtain ⟨μ, -, hcl⟩ := hK.exists_mapClusterPt (tendsto_principal.mpr hK_ev)
  obtain ⟨U, hU_le, hU_tend⟩ := mapClusterPt_iff_ultrafilter.mp hcl
  exact ⟨μ, measure_compl_eq_zero_of_tendsto hs hU_tend (hμs_supp.filter_mono hU_le),
    integral_pow_eq_of_tendsto_ultrafilter hμs_int hμs_lim hU_le hU_tend⟩

/-- **General Method of Moments (Billingsley's Theorem 30.2 on a closed support set)**: if
$s \subseteq \mathbb{R}$ is closed, $\mu$ is moment-determinate on $s$, and probability measures
$\mu_i$ eventually supported on $s$ have all polynomial moments eventually integrable and
converging to the moments of $\mu$ along a filter $l$, then $\mu_i \to \mu$ weakly along $l$. -/
theorem tendsto_of_tendsto_integral_pow_of_isMomentDeterminateOn
    {ι : Type*} {l : Filter ι} {s : Set ℝ} (hs : IsClosed s)
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμs_supp : ∀ᶠ i in l, (μs i : Measure ℝ) sᶜ = 0)
    (hdet : IsMomentDeterminateOn s μ)
    (hμs_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ k) (μs i : Measure ℝ))
    (hmom : ∀ k : ℕ, Tendsto (fun i ↦ ∫ x : ℝ, x ^ k ∂(μs i : Measure ℝ)) l
      (𝓝 (∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)))) :
    Tendsto μs l (𝓝 μ) := by
  by_cases hl : l = ⊥
  · simp [hl]
  have : NeBot l := ⟨hl⟩
  obtain ⟨K, hK, hK_ev⟩ :=
    exists_isCompact_eventually_mem_of_tendsto_integral_sq (hμs_int 2) (hmom 2)
  refine hK.tendsto_nhds_of_unique_mapClusterPt hK_ev fun ν _ hcluster ↦ ?_
  obtain ⟨U, hU, hU_tend⟩ := mapClusterPt_iff_ultrafilter.mp hcluster
  have hν_supp := measure_compl_eq_zero_of_tendsto hs hU_tend (hμs_supp.filter_mono hU)
  have hν_mom := integral_pow_eq_of_tendsto_ultrafilter hμs_int hmom hU hU_tend
  exact hdet.eq_of_forall_integral_pow_eq hν_supp hν_mom

/-- **Billingsley's Method of Moments (Theorem 30.2)** for arbitrary moment-determinate laws on
$\mathbb{R}$: if a sequence of Borel probability measures $\mu_n$ has eventually finite moments of
every order converging to the moments of a moment-determinate probability measure $\mu$, then
$\mu_n \to \mu$ weakly in `ProbabilityMeasure ℝ`. -/
theorem tendsto_of_tendsto_integral_pow_of_isMomentDeterminate {μs : ℕ → ProbabilityMeasure ℝ}
    {μ : ProbabilityMeasure ℝ} (hdet : IsMomentDeterminate μ)
    (hμs : ∀ k : ℕ, ∀ᶠ n in atTop, Integrable (fun x : ℝ ↦ x ^ k) (μs n : Measure ℝ))
    (hmom : ∀ k : ℕ, Tendsto (fun n ↦ ∫ x : ℝ, x ^ k ∂(μs n : Measure ℝ)) atTop
      (𝓝 (∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)))) :
    Tendsto μs atTop (𝓝 μ) :=
  tendsto_of_tendsto_integral_pow_of_isMomentDeterminateOn isClosed_univ
    (Eventually.of_forall fun _ ↦ by simp)
    (isMomentDeterminate_iff_isMomentDeterminateOn_univ.mp hdet) hμs hmom

end MomentDeterminacyAndBillingsley

/-! ### Section 3: Deterministic Moment-Ball Continuity and Weak Convergence in Probability -/

section MomentBallAndProbConvergence

/-- **Deterministic finite-moment neighborhood continuity**: for any moment-determinate probability
measure $\mu$ on $\mathbb{R}$, any bounded continuous test function
$f \in C_b(\mathbb{R}, \mathbb{R})$, and any $\varepsilon > 0$, there exist $K \in \mathbb{N}$ and
$\delta > 0$ such that every probability measure $\nu$ whose first $2K$ moments exist and lie within
$\delta$ of those of $\mu$ satisfies $\left|\int f\,d\nu - \int f\,d\mu\right| < \varepsilon$. -/
theorem exists_moment_ball_subset_integral_ball_of_isMomentDeterminate
    {μ : ProbabilityMeasure ℝ} (hdet : IsMomentDeterminate μ)
    (f : ℝ →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ ν : ProbabilityMeasure ℝ,
        (∀ k ≤ 2 * K, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ)) →
        (∀ k ≤ 2 * K, |∫ x : ℝ, x ^ k ∂(ν : Measure ℝ) - ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)| < δ) →
        |∫ x : ℝ, f x ∂(ν : Measure ℝ) - ∫ x : ℝ, f x ∂(μ : Measure ℝ)| < ε := by
  by_contra hno
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ ν : ProbabilityMeasure ℝ,
      (∀ k ≤ 2 * n, Integrable (fun x : ℝ ↦ x ^ k) (ν : Measure ℝ)) ∧
      (∀ k ≤ 2 * n,
        |∫ x : ℝ, x ^ k ∂(ν : Measure ℝ) - ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)| <
          1 / ((n : ℝ) + 1)) ∧
      ε ≤ |∫ x : ℝ, f x ∂(ν : Measure ℝ) - ∫ x : ℝ, f x ∂(μ : Measure ℝ)| :=
    fun n ↦ hno n (1 / ((n : ℝ) + 1)) (by positivity)
  choose νs hν_int hν_mom hν_far using hseq
  have hμs_int : ∀ k : ℕ, ∀ᶠ n in atTop, Integrable (fun x : ℝ ↦ x ^ k) (νs n : Measure ℝ) :=
    fun k ↦ eventually_atTop.mpr ⟨k, fun n hn ↦ hν_int n k (by omega)⟩
  have hμs_mom : ∀ k : ℕ, Tendsto (fun n ↦ ∫ x : ℝ, x ^ k ∂(νs n : Measure ℝ)) atTop
      (𝓝 (∫ x : ℝ, x ^ k ∂(μ : Measure ℝ))) := by
    intro k
    rw [Metric.tendsto_nhds]
    intro η hη
    filter_upwards [eventually_ge_atTop k,
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hη))] with n hnk hlt
    rw [Real.dist_eq]
    exact (hν_mom n k (by omega)).trans hlt
  have hweak : Tendsto νs atTop (𝓝 μ) :=
    tendsto_of_tendsto_integral_pow_of_isMomentDeterminate hdet hμs_int hμs_mom
  have hf_tend : Tendsto (fun n ↦ ∫ x : ℝ, f x ∂(νs n : Measure ℝ)) atTop
      (𝓝 (∫ x : ℝ, f x ∂(μ : Measure ℝ))) :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) f
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hf_tend ε hε).exists
  rw [Real.dist_eq] at hn
  exact hn.not_ge (hν_far n)

/-- **Weak convergence in probability from convergence of moments in probability**: let
$(\Omega_n, \mathbb{P}_n)$ be probability spaces and $\nu_n : \Omega_n \to \mathcal{P}(\mathbb{R})$
be random probability measures whose moments $k \ge 1$ exist on every realization (or eventually for
each $k$) and converge in probability to the moments of a moment-determinate law $\mu$. Then for
every $f \in C_b(\mathbb{R}, \mathbb{R})$ and $\varepsilon > 0$,
$\mathbb{P}_n\bigl(|\int f\,d\nu_n - \int f\,d\mu| \ge \varepsilon\bigr) \to 0$. -/
theorem tendsto_prob_integral_of_tendsto_moments_in_prob
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (ν : ∀ n, Ω n → ProbabilityMeasure ℝ)
    {μ : ProbabilityMeasure ℝ} (hdet : IsMomentDeterminate μ)
    (hint : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ ω : Ω n, Integrable (fun x : ℝ ↦ x ^ k) (ν n ω : Measure ℝ))
    (hmom : ∀ k : ℕ, 1 ≤ k → ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ (P n {ω : Ω n |
        δ ≤ |∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ) - ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)|}).toReal)
        atTop (𝓝 0))
    (f : ℝ →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n {ω : Ω n |
      ε ≤ |∫ x : ℝ, f x ∂(ν n ω : Measure ℝ) - ∫ x : ℝ, f x ∂(μ : Measure ℝ)|}).toReal)
      atTop (𝓝 0) := by
  obtain ⟨K, δ, hδ, hball⟩ :=
    exists_moment_ball_subset_integral_ball_of_isMomentDeterminate hdet f hε
  have hev_int : ∀ᶠ n in atTop, ∀ k ≤ 2 * K, ∀ ω : Ω n,
      Integrable (fun x : ℝ ↦ x ^ k) (ν n ω : Measure ℝ) :=
    (eventually_all_finite (Set.finite_Iic (2 * K))).mpr fun k _ ↦ hint k
  have hsum_tend : Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 (2 * K), (P n {ω : Ω n |
      δ ≤ |∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ) - ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)|}).toReal)
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.Icc 1 (2 * K)) fun k hk ↦
      hmom k (Finset.mem_Icc.mp hk).1 δ hδ
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_ hsum_tend
  filter_upwards [hev_int] with n hn_int
  have hsub : {ω : Ω n |
      ε ≤ |∫ x : ℝ, f x ∂(ν n ω : Measure ℝ) - ∫ x : ℝ, f x ∂(μ : Measure ℝ)|} ⊆
      ⋃ k ∈ Finset.Icc 1 (2 * K), {ω : Ω n |
        δ ≤ |∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ) - ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)|} := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_Icc, Set.mem_ofPred_eq, not_exists, not_le] at hnot
    have hclose : ∀ k ≤ 2 * K,
        |∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ) - ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)| < δ := by
      intro k hk
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp [hδ]
      · exact hnot k ⟨hkpos, hk⟩
    exact (hball (ν n ω) (fun k hk ↦ hn_int k hk ω) hclose).not_ge hω
  have hmeas_le : P n {ω : Ω n |
      ε ≤ |∫ x : ℝ, f x ∂(ν n ω : Measure ℝ) - ∫ x : ℝ, f x ∂(μ : Measure ℝ)|} ≤
      ∑ k ∈ Finset.Icc 1 (2 * K), P n {ω : Ω n |
        δ ≤ |∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ) - ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)|} :=
    (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
  rw [← ENNReal.toReal_sum fun k _ ↦ measure_ne_top (P n) _]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun k _ ↦ measure_ne_top (P n) _) hmeas_le

/-- **$L^2$ / Chebyshev specialization of weak convergence in probability**: if the random moments
$M_{n,k}(\omega) = \int x^k\,d\nu_n(\omega)$ are eventually in $L^2(\mathbb{P}_n)$ and satisfy
$\mathbb{E}[M_{n,k}] \to m_k$ and $\mathbb{E}[M_{n,k}^2] \to m_k^2$ for every $k \ge 1$ (where
$m_k = \int x^k\,d\mu$ for a moment-determinate law $\mu$), then
$\mathbb{P}_n\bigl(|\int f\,d\nu_n - \int f\,d\mu| \ge \varepsilon\bigr) \to 0$ for every
$f \in C_b(\mathbb{R}, \mathbb{R})$ and $\varepsilon > 0$. -/
theorem tendsto_prob_integral_of_tendsto_moments_L2
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (ν : ∀ n, Ω n → ProbabilityMeasure ℝ)
    {μ : ProbabilityMeasure ℝ} (hdet : IsMomentDeterminate μ)
    (hint : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ ω : Ω n, Integrable (fun x : ℝ ↦ x ^ k) (ν n ω : Measure ℝ))
    (hL2 : ∀ k : ℕ, 1 ≤ k → ∀ᶠ n in atTop,
      Integrable (fun ω : Ω n ↦ ∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ)) (P n) ∧
      Integrable (fun ω : Ω n ↦ (∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ)) ^ 2) (P n))
    (hmean : ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun n ↦ ∫ ω : Ω n, (∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ)) ∂(P n)) atTop
        (𝓝 (∫ x : ℝ, x ^ k ∂(μ : Measure ℝ))))
    (hsq : ∀ k : ℕ, 1 ≤ k →
      Tendsto (fun n ↦ ∫ ω : Ω n, (∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ)) ^ 2 ∂(P n)) atTop
        (𝓝 ((∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)) ^ 2)))
    (f : ℝ →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (P n {ω : Ω n |
      ε ≤ |∫ x : ℝ, f x ∂(ν n ω : Measure ℝ) - ∫ x : ℝ, f x ∂(μ : Measure ℝ)|}).toReal)
      atTop (𝓝 0) := by
  refine tendsto_prob_integral_of_tendsto_moments_in_prob P ν hdet hint (fun k hk δ hδ ↦ ?_) f hε
  let mk : ℝ := ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)
  have hmse : Tendsto (fun n ↦
      (∫ ω : Ω n, (∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ) - mk) ^ 2 ∂(P n)) / δ ^ 2)
      atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦
        (∫ ω : Ω n, (∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ)) ^ 2 ∂(P n) -
          2 * mk * ∫ ω : Ω n, (∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ)) ∂(P n) + mk ^ 2) / δ ^ 2)
        atTop (𝓝 ((mk ^ 2 - 2 * mk * mk + mk ^ 2) / δ ^ 2)) :=
      (((hsq k hk).sub ((hmean k hk).const_mul (2 * mk))).add tendsto_const_nhds).div_const _
    have hzero_val : (mk ^ 2 - 2 * mk * mk + mk ^ 2) / δ ^ 2 = 0 := by ring
    rw [hzero_val] at h0
    refine h0.congr' ?_
    filter_upwards [hL2 k hk] with n ⟨h1, h2⟩
    congr 1
    let g1 : Ω n → ℝ := fun ω ↦ (∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ)) ^ 2
    let g2 : Ω n → ℝ := fun ω ↦ 2 * mk * ∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ)
    have hg1 : Integrable g1 (P n) := h2
    have hg2 : Integrable g2 (P n) := h1.const_mul (2 * mk)
    have hcalc : ∫ ω : Ω n, (∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ) - mk) ^ 2 ∂(P n) =
        ∫ ω : Ω n, (∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ)) ^ 2 ∂(P n) -
          2 * mk * ∫ ω : Ω n, (∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ)) ∂(P n) + mk ^ 2 := by
      have hexp : (fun ω : Ω n ↦ (∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ) - mk) ^ 2) =
          fun ω : Ω n ↦ (g1 ω - g2 ω) + mk ^ 2 := by
        ext ω; dsimp only [g1, g2]; ring
      rw [hexp, integral_add (f := fun ω ↦ g1 ω - g2 ω) (g := fun _ ↦ mk ^ 2)
        (hg1.sub hg2) (integrable_const (mk ^ 2)), integral_sub hg1 hg2,
        integral_const, probReal_univ, one_smul]
      dsimp only [g1, g2]
      rw [integral_const_mul]
    exact hcalc.symm
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) ?_ hmse
  filter_upwards [hL2 k hk] with n ⟨h1, h2⟩
  have hsq_int :
      Integrable (fun ω : Ω n ↦ (∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ) - mk) ^ 2) (P n) := by
    have hexp : (fun ω : Ω n ↦ (∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ) - mk) ^ 2) =
        fun ω : Ω n ↦ (∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ)) ^ 2 -
          2 * mk * (∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ)) + mk ^ 2 := by
      ext ω; ring
    rw [hexp]
    exact (h2.sub (h1.const_mul _)).add (integrable_const _)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P n)
    (f := fun ω : Ω n ↦ (∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ) - mk) ^ 2)
    (ae_of_all _ fun _ ↦ sq_nonneg _) hsq_int (δ ^ 2)
  have hsub : {ω : Ω n | δ ≤ |∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ) - mk|} ⊆
      {ω : Ω n | δ ^ 2 ≤ (∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ) - mk) ^ 2} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq] at hω ⊢
    rw [← sq_abs (∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ) - mk)]
    exact pow_le_pow_left₀ hδ.le hω 2
  rw [le_div_iff₀ (sq_pos_of_pos hδ), mul_comm]
  calc δ ^ 2 * (P n {ω : Ω n | δ ≤ |∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ) - mk|}).toReal
    _ = δ ^ 2 * (P n).real {ω : Ω n | δ ≤ |∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ) - mk|} := rfl
    _ ≤ δ ^ 2 * (P n).real {ω : Ω n | δ ^ 2 ≤ (∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ) - mk) ^ 2} :=
        mul_le_mul_of_nonneg_left (measureReal_mono hsub) (sq_nonneg δ)
    _ ≤ ∫ ω : Ω n, (∫ x : ℝ, x ^ k ∂(ν n ω : Measure ℝ) - mk) ^ 2 ∂(P n) := hmarkov

/-- **Discrete `tsum` specialization of weak convergence in probability**: for discrete probability
weights $p_n : \alpha_n \to \mathbb{R}$ ($p_n \ge 0$, $\sum'_a p_n(a) = 1$) and random probability
measures $\nu_n : \alpha_n \to \mathcal{P}(\mathbb{R})$ whose moments converge in $p_n$-probability
to those of a moment-determinate law $\mu$, the tail probability mass of
$\{a : |\int f\,d\nu_n(a) - \int f\,d\mu| \ge \varepsilon\}$ converges to $0$ for every
$f \in C_b(\mathbb{R}, \mathbb{R})$ and $\varepsilon > 0$. -/
theorem tendsto_tsum_integral_of_tendsto_moments_tsum
    {α : ℕ → Type*} (p : ∀ n, α n → ℝ)
    (hp_nonneg : ∀ n a, 0 ≤ p n a)
    (hp_sum : ∀ n, HasSum (p n) 1)
    (ν : ∀ n, α n → ProbabilityMeasure ℝ)
    {μ : ProbabilityMeasure ℝ} (hdet : IsMomentDeterminate μ)
    (hint : ∀ k : ℕ, ∀ᶠ n in atTop, ∀ a : α n, Integrable (fun x : ℝ ↦ x ^ k) (ν n a : Measure ℝ))
    (hmom : ∀ k : ℕ, 1 ≤ k → ∀ δ : ℝ, 0 < δ →
      Tendsto (fun n ↦ ∑' a : α n,
        if δ ≤ |∫ x : ℝ, x ^ k ∂(ν n a : Measure ℝ) - ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)|
        then p n a else 0) atTop (𝓝 0))
    (f : ℝ →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ∑' a : α n,
      if ε ≤ |∫ x : ℝ, f x ∂(ν n a : Measure ℝ) - ∫ x : ℝ, f x ∂(μ : Measure ℝ)|
      then p n a else 0) atTop (𝓝 0) := by
  classical
  obtain ⟨K, δ, hδ, hball⟩ :=
    exists_moment_ball_subset_integral_ball_of_isMomentDeterminate hdet f hε
  have hev_int : ∀ᶠ n in atTop, ∀ k ≤ 2 * K, ∀ a : α n,
      Integrable (fun x : ℝ ↦ x ^ k) (ν n a : Measure ℝ) :=
    (eventually_all_finite (Set.finite_Iic (2 * K))).mpr fun k _ ↦ hint k
  have hsum_tend : Tendsto (fun n ↦ ∑ k ∈ Finset.Icc 1 (2 * K), ∑' a : α n,
      if δ ≤ |∫ x : ℝ, x ^ k ∂(ν n a : Measure ℝ) - ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)|
      then p n a else 0) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.Icc 1 (2 * K)) fun k hk ↦
      hmom k (Finset.mem_Icc.mp hk).1 δ hδ
  have hsummable_ind : ∀ (n : ℕ) (P : α n → Prop),
      Summable (fun a : α n ↦ if P a then p n a else 0) := fun n P ↦
    Summable.of_nonneg_of_le (fun a ↦ by split_ifs <;> simp [hp_nonneg n a])
      (fun a ↦ by split_ifs <;> simp [hp_nonneg n a]) (hp_sum n).summable
  refine squeeze_zero' (Eventually.of_forall fun n ↦
    tsum_nonneg fun a ↦ by split_ifs <;> simp [hp_nonneg n a]) ?_ hsum_tend
  filter_upwards [hev_int] with n hn_int
  rw [← Summable.tsum_finsetSum fun k _ ↦ hsummable_ind n _]
  refine Summable.tsum_le_tsum (fun a ↦ ?_) (hsummable_ind n _)
    (summable_sum fun k _ ↦ hsummable_ind n _)
  split_ifs with hfa
  · have hex : ∃ k ∈ Finset.Icc 1 (2 * K),
        δ ≤ |∫ x : ℝ, x ^ k ∂(ν n a : Measure ℝ) - ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)| := by
      by_contra hnot
      push Not at hnot
      have hclose : ∀ k ≤ 2 * K,
          |∫ x : ℝ, x ^ k ∂(ν n a : Measure ℝ) - ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)| < δ := by
        intro k hk
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp [hδ]
        · exact hnot k (Finset.mem_Icc.mpr ⟨hkpos, hk⟩)
      exact (hball (ν n a) (fun k hk ↦ hn_int k hk a) hclose).not_ge hfa
    obtain ⟨k₀, hk₀, hδk₀⟩ := hex
    calc p n a
      _ = (if δ ≤ |∫ x : ℝ, x ^ k₀ ∂(ν n a : Measure ℝ) - ∫ x : ℝ, x ^ k₀ ∂(μ : Measure ℝ)|
          then p n a else 0) := by simp [hδk₀]
      _ ≤ ∑ k ∈ Finset.Icc 1 (2 * K),
          if δ ≤ |∫ x : ℝ, x ^ k ∂(ν n a : Measure ℝ) - ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)|
          then p n a else 0 :=
          Finset.single_le_sum (f := fun k ↦
            if δ ≤ |∫ x : ℝ, x ^ k ∂(ν n a : Measure ℝ) - ∫ x : ℝ, x ^ k ∂(μ : Measure ℝ)|
            then p n a else 0) (fun k _ ↦ by split_ifs <;> simp [hp_nonneg n a]) hk₀
  · exact Finset.sum_nonneg fun k _ ↦ by split_ifs <;> simp [hp_nonneg n a]

end MomentBallAndProbConvergence

/-! ### Section 4: Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness for `IsMomentDeterminate`: the Dirac probability measure $\delta_0$ at
$0 \in \mathbb{R}$ is moment-determinate. -/
theorem isMomentDeterminate_dirac_zero :
    IsMomentDeterminate (⟨Measure.dirac (0 : ℝ), Measure.dirac.isProbabilityMeasure⟩ :
      ProbabilityMeasure ℝ) :=
  isMomentDeterminate_of_isCompact_support (K := ({0} : Set ℝ)) isCompact_singleton (by simp)

/-- Negative witness for `IsMomentDeterminate`: Heyde's log-normal probability measure on
$\mathbb{R}$ is not moment-determinate, since it shares all moments with a distinct perturbed
log-normal law. -/
theorem exists_not_isMomentDeterminate :
    ∃ μ : ProbabilityMeasure ℝ, ¬ IsMomentDeterminate μ := by
  obtain ⟨μ₁, μ₂, hprob₁, hprob₂, hne, hrep₁, hrep₂⟩ :=
    exists_ne_probabilityMeasure_representsHamburgerMoment_exp_sq_div_two
  refine ⟨⟨μ₁, hprob₁⟩, fun hdet ↦ ?_⟩
  have heq : (⟨μ₂, hprob₂⟩ : ProbabilityMeasure ℝ) = ⟨μ₁, hprob₁⟩ :=
    hdet.eq_of_forall_integral_pow_eq fun k ↦
      ⟨hrep₂.integrable_pow k, (hrep₂.integral_pow_eq k).trans (hrep₁.integral_pow_eq k).symm⟩
  exact hne (congrArg Subtype.val heq).symm

end Witnesses

end ProbabilityTheory
