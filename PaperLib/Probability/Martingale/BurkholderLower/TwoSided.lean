module

public import PaperLib.Probability.Martingale.BurkholderLower.Cases

import PaperLib.Probability.Martingale.ConvexComposition
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Basic

/-!
# Two-Sided Hilbert-Space Discrete-Time Burkholder–Davis–Gundy Inequalities

This module combines the regime-specific Hilbert-space lower discrete Burkholder–Davis–Gundy
(BDG) bounds from `PaperLib.Probability.Martingale.BurkholderLower.Cases` ($1 < p < 2$ and
$p > 2$), the $L^2$ Pythagorean identity ($p = 2$, where the lower constant equals $1$), and the
Hilbert-space upper BDG inequality from
`PaperLib.Probability.Martingale.BurkholderLower.HilbertUpper` to establish the unified
two-sided $L^p$-norm discrete-time BDG equivalence in arbitrary real Hilbert spaces `E` for all
real exponents $1 < p < \infty$, together with a 1-indexed partial-sum corollary for mutually
independent mean-zero random vectors and fair-coin non-vacuity and sharpness witnesses.

## Main declarations

* `MeasureTheory.Martingale.integral_quadraticVariation_rpow_le_partialSups`: unified lower
  discrete BDG moment bound $\int [M]_N^{p/2} \, d\mu \le K_p \int (\sup_{k \le N} \|M_k\|)^p \,
  d\mu$ for all $1 < p < \infty$ when $M_0 = 0$ $\mu$-a.e.
* `MeasureTheory.Martingale.rpow_integral_quadraticVariation_le_rpow_partialSups`: $L^p$-norm
  lower discrete BDG bound $c_p \|[M]_N^{1/2}\|_{L^p} \le \|\sup_{k \le N} \|M_k\|\|_{L^p}$
  for all $1 < p < \infty$.
* `MeasureTheory.Martingale.two_sided_bdg_norm`: unified two-sided $L^p$-norm discrete BDG
  inequality in a real Hilbert space $E$ for all $1 < p < \infty$.
* `MeasureTheory.two_sided_bdg_indep_partialSum`: two-sided $L^p$-norm discrete BDG corollary
  for 1-indexed partial sums $S_k = \sum_{j=0}^{k-1} X_j$ of mutually independent mean-zero
  random vectors $X : \mathbb{N} \to \Omega \to E$.
* `MeasureTheory.exists_nontrivial_martingale_two_sided_bdg`,
  `MeasureTheory.exists_nonzero_initial_not_two_sided_bdg`,
  `MeasureTheory.exists_oscillating_nonmartingale_not_lower_bdg`: non-vacuity and sharpness
  witnesses under standard Lean axioms.

## References

* Yue Wu, *A randomised trapezoidal quadrature*, arXiv:2011.15086 (2020) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Set
open scoped NNReal ENNReal MeasureTheory ProbabilityTheory

namespace MeasureTheory

section Helpers

private lemma quadraticVariation_stopped_sub_zero_ts {Ω E : Type*} [NormedAddCommGroup E]
    (M : ℕ → Ω → E) (N : ℕ) (ω : Ω) :
    quadraticVariation (fun k ω' ↦ M (min k N) ω' - M 0 ω') N ω = quadraticVariation M N ω := by
  simp only [quadraticVariation_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k + 1 ≤ N := Finset.mem_range.mp hk
  rw [min_eq_left hkN, min_eq_left (Nat.le_of_succ_le hkN), sub_sub_sub_cancel_right]

private lemma quadraticVariation_le_four_sq_mul_partialSups {Ω E : Type*} [NormedAddCommGroup E]
    (M : ℕ → Ω → E) (N : ℕ) (ω : Ω) :
    quadraticVariation M N ω ≤
      4 * (N : ℝ) ^ 2 * partialSups (fun k ω' ↦ ‖M k ω'‖) N ω ^ 2 := by
  let U : ℝ := partialSups (fun k ω' ↦ ‖M k ω'‖) N ω
  have hsum : ∑ k ∈ Finset.range N, ‖M (k + 1) ω - M k ω‖ ≤ 2 * (N : ℝ) * U := by
    calc ∑ k ∈ Finset.range N, ‖M (k + 1) ω - M k ω‖
        ≤ ∑ k ∈ Finset.range N, (U + U) := Finset.sum_le_sum fun k hk ↦ by
          have hkN : k + 1 ≤ N := Finset.mem_range.mp hk
          exact (norm_sub_le _ _).trans (add_le_add
            (le_partialSups_of_le (fun j ω' ↦ ‖M j ω'‖) hkN ω)
            (le_partialSups_of_le (fun j ω' ↦ ‖M j ω'‖) (Nat.le_of_succ_le hkN) ω))
      _ = 2 * (N : ℝ) * U := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hqv : quadraticVariation M N ω ≤ (∑ k ∈ Finset.range N, ‖M (k + 1) ω - M k ω‖) ^ 2 := by
    rw [quadraticVariation_def]
    exact Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ ↦ norm_nonneg _)
  calc quadraticVariation M N ω
      ≤ (∑ k ∈ Finset.range N, ‖M (k + 1) ω - M k ω‖) ^ 2 := hqv
    _ ≤ (2 * (N : ℝ) * U) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hsum 2
    _ = 4 * (N : ℝ) ^ 2 * U ^ 2 := by ring

private lemma martingale_stopped_sub_zero_ts {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ m0} [SigmaFiniteFiltration μ ℱ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (N : ℕ) :
    Martingale (fun n ω ↦ M (min n N) ω - M 0 ω) ℱ μ := by
  refine Martingale.sub ⟨fun n ↦ (hM.stronglyMeasurable (min n N)).mono (ℱ.mono (min_le_left n N)),
    fun {s t} hst ↦ ?_⟩ ⟨fun n ↦ (hM.stronglyMeasurable 0).mono (ℱ.mono (Nat.zero_le n)),
      fun {s _} _ ↦ (condExp_of_stronglyMeasurable (ℱ.le s)
        ((hM.stronglyMeasurable 0).mono (ℱ.mono (Nat.zero_le s))) (hM.integrable 0)).eventuallyEq⟩
  by_cases hs : s ≤ N
  · rw [min_eq_left hs]; exact hM.condExp_ae_eq (le_min hst hs)
  · have hN : N < s := not_le.mp hs
    rw [min_eq_right hN.le, min_eq_right (hN.le.trans hst)]
    exact (condExp_of_stronglyMeasurable (ℱ.le s)
      ((hM.stronglyMeasurable N).mono (ℱ.mono hN.le)) (hM.integrable N)).eventuallyEq

private lemma integrable_partialSups_norm_rpow_of_memLp {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) {p : ℝ} (hp : 1 < p) (N : ℕ)
    (hMN_Lp : MemLp (M N) (ENNReal.ofReal p) μ) :
    Integrable (fun ω ↦ partialSups (fun k ω' ↦ ‖M k ω'‖) N ω ^ p) μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  have hsup_Lp := hM.memLp_partialSups_norm hp1_enn hMN_Lp
  have hnn : ∀ ω, 0 ≤ partialSups (fun k ω' ↦ ‖M k ω'‖) N ω := fun ω ↦
    (norm_nonneg _).trans (le_partialSups_of_le (fun k ω' ↦ ‖M k ω'‖) (Nat.zero_le N) ω)
  have h1 := (integrable_norm_rpow_iff hsup_Lp.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top).mpr hsup_Lp
  rw [ENNReal.toReal_ofReal hp0.le] at h1
  exact h1.congr (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_of_nonneg (hnn ω)])

private lemma integrable_quadraticVariation_rpow_of_memLp {Ω E : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℕ m0}
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) {p : ℝ} (hp : 1 < p) (N : ℕ)
    (hMN_Lp : MemLp (M N) (ENNReal.ofReal p) μ) :
    Integrable (fun ω ↦ quadraticVariation M N ω ^ (p / 2)) μ := by
  have hsup_int := integrable_partialSups_norm_rpow_of_memLp hM hp N hMN_Lp
  have hqv_sm : StronglyMeasurable (quadraticVariation M N) :=
    (hM.stronglyAdapted.quadraticVariation N).mono (ℱ.le N)
  refine (hsup_int.const_mul ((4 * (N : ℝ) ^ 2) ^ (p / 2))).mono'
    (hqv_sm.measurable.pow_const (p / 2)).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
  let U : ℝ := partialSups (fun k ω' ↦ ‖M k ω'‖) N ω
  have hU_nn : 0 ≤ U :=
    (norm_nonneg _).trans (le_partialSups_of_le (fun k ω' ↦ ‖M k ω'‖) (Nat.zero_le N) ω)
  have hpow_U : (U ^ 2) ^ (p / 2) = U ^ p := by
    rw [← Real.rpow_natCast U 2, ← Real.rpow_mul hU_nn]; congr 1; push_cast; ring
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (quadraticVariation_nonneg M N ω) _),
    ← hpow_U, ← Real.mul_rpow (by positivity) (sq_nonneg U)]
  exact Real.rpow_le_rpow (quadraticVariation_nonneg M N ω)
    (quadraticVariation_le_four_sq_mul_partialSups M N ω) (by positivity)

private lemma stronglyMeasurable_comap_self {Ω E : Type*} {m0 : MeasurableSpace Ω}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] {f : Ω → E}
    (hf : StronglyMeasurable[m0] f) :
    StronglyMeasurable[MeasurableSpace.comap f inferInstance] f := by
  have _ : TopologicalSpace.SeparableSpace ↥(Set.range f ∪ ({0} : Set E)) :=
    hf.separableSpace_range_union_singleton
  let f₀ : Ω → ↥(Set.range f ∪ ({0} : Set E)) := fun ω ↦ ⟨f ω, Or.inl ⟨ω, rfl⟩⟩
  have hf₀_meas : Measurable[MeasurableSpace.comap f inferInstance] f₀ :=
    (comap_measurable f).subtype_mk
  exact continuous_subtypeVal.comp_stronglyMeasurable hf₀_meas.stronglyMeasurable

end Helpers

/-! ### Unified Hilbert-space lower and two-sided discrete BDG theorems -/

section TwoSidedBDG

variable {Ω E : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ℕ m0}

/-- **Hilbert-space discrete-time lower Burkholder–Davis–Gundy moment inequality**: for every
martingale $M$ in a real Hilbert space $E$ on a finite measure space with $M_0 = 0$ $\mu$-a.e.,
every exponent $p > 1$, and every horizon $N \in \mathbb{N}$ with $M_N \in L^p(\mu; E)$,
$\int_\Omega [M]_N(\omega)^{p/2} \, d\mu(\omega) \le
K_p \int_\Omega (\sup_{k \le N} \|M_k(\omega)\|)^p \, d\mu(\omega)$. -/
theorem Martingale.integral_quadraticVariation_rpow_le_partialSups [IsFiniteMeasure μ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0) {p : ℝ} (hp : 1 < p)
    (N : ℕ) (hMN_Lp : MemLp (M N) (ENNReal.ofReal p) μ) :
    ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ ≤
      discreteBdgLowerMomentConst p *
        ∫ ω, partialSups (fun k ω' ↦ ‖M k ω'‖) N ω ^ p ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let M' : ℕ → Ω → E := fun n ω ↦ M (min n N) ω - M 0 ω
  have hM'_mg := martingale_stopped_sub_zero_ts hM N
  have hM'0 : ∀ ω, M' 0 ω = 0 := fun _ ↦ by simp [M']
  have hqv_eq : ∀ ω, quadraticVariation M' N ω = quadraticVariation M N ω :=
    fun ω ↦ quadraticVariation_stopped_sub_zero_ts M N ω
  have hsup_ae : (fun ω ↦ partialSups (fun k ω' ↦ ‖M k ω'‖) N ω ^ p) =ᵐ[μ]
      fun ω ↦ partialSups (fun k ω' ↦ ‖M' k ω'‖) N ω ^ p :=
    hM0.mono fun ω hω ↦ congrArg (· ^ p) (by
      simp only [Pi.partialSups_apply, partialSups_apply]
      exact Finset.sup'_congr Finset.nonempty_Iic rfl fun k hk ↦ by
        have hω0 : M 0 ω = 0 := hω
        simp only [M', min_eq_left (Finset.mem_Iic.mp hk), hω0, sub_zero])
  have hM'N_ae : M' N =ᵐ[μ] M N :=
    hM0.mono fun ω hω ↦ by
      have hω0 : M 0 ω = 0 := hω
      simp [M', hω0]
  have hM'N_Lp : MemLp (M' N) (ENNReal.ofReal p) μ := hMN_Lp.ae_eq hM'N_ae.symm
  have hM'sup_int := integrable_partialSups_norm_rpow_of_memLp hM'_mg hp N hM'N_Lp
  rw [integral_congr_ae hsup_ae,
    integral_congr_ae (.of_forall fun ω ↦ congrArg (· ^ (p / 2)) (hqv_eq ω).symm)]
  rcases lt_trichotomy p 2 with hlt | rfl | hgt
  · have hlow := hM'_mg.bdg_lower_lt_two hM'0 N hp hlt hM'N_Lp
    have hterm_le : ∫ ω, ‖M' N ω‖ ^ p ∂μ ≤
        ∫ ω, partialSups (fun k ω' ↦ ‖M' k ω'‖) N ω ^ p ∂μ :=
      integral_mono (hM'N_Lp.norm.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr hp0)
        ENNReal.ofReal_ne_top |>.congr (.of_forall fun ω ↦ by
          dsimp only; rw [ENNReal.toReal_ofReal hp0.le, norm_norm])) hM'sup_int fun ω ↦
        Real.rpow_le_rpow (norm_nonneg _)
          (le_partialSups_of_le (fun k ω' ↦ ‖M' k ω'‖) le_rfl ω) hp0.le
    exact hlow.trans (mul_le_mul_of_nonneg_left hterm_le (discreteBdgLowerMomentConst_pos hp).le)
  · rw [discreteBdgLowerMomentConst_two, one_mul]
    have hM'N_L2 : MemLp (M' N) 2 μ := by
      simpa only [show ENNReal.ofReal 2 = (2 : ℝ≥0∞) by norm_num] using hM'N_Lp
    have hL2 : ∀ n, MemLp (M' n) 2 μ := fun n ↦
      (hM'N_L2.condExp one_le_two (m := ℱ (min n N))).ae_eq
        ((hM'_mg.condExp_ae_eq (min_le_right n N)).trans (.of_forall fun ω ↦ by
          dsimp only [M']; rw [min_eq_left (min_le_right n N)]))
    have hpyth := hM'_mg.integral_norm_sq_eq_add_quadraticVariation hL2 N
    have hpyth0 : ∫ ω, ‖M' 0 ω‖ ^ 2 ∂μ = 0 := by simp [hM'0]
    rw [hpyth0, zero_add] at hpyth
    have hterm_le : ∫ ω, ‖M' N ω‖ ^ 2 ∂μ ≤
        ∫ ω, partialSups (fun k ω' ↦ ‖M' k ω'‖) N ω ^ 2 ∂μ :=
      integral_mono (hM'N_L2.integrable_norm_pow (by norm_num))
        ((hM'_mg.memLp_partialSups_norm one_le_two hM'N_L2).integrable_sq) fun ω ↦
        pow_le_pow_left₀ (norm_nonneg _)
          (le_partialSups_of_le (fun k ω' ↦ ‖M' k ω'‖) le_rfl ω) 2
    simpa only [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one,
      show ∀ x : ℝ, x ^ (2 : ℝ) = x ^ 2 from fun x ↦ by
        rw [← Real.rpow_natCast, Nat.cast_ofNat]] using hpyth.symm.trans_le hterm_le
  · have hM'N_L2 : MemLp (M' N) 2 μ := hM'N_Lp.mono_exponent (by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]; exact ENNReal.ofReal_le_ofReal hgt.le)
    have hL2 : ∀ n, MemLp (M' n) 2 μ := fun n ↦
      (hM'N_L2.condExp one_le_two (m := ℱ (min n N))).ae_eq
        ((hM'_mg.condExp_ae_eq (min_le_right n N)).trans (.of_forall fun ω ↦ by
          dsimp only [M']; rw [min_eq_left (min_le_right n N)]))
    exact hM'_mg.bdg_lower_gt_two N hgt hL2 hM'sup_int

/-- **$L^p$-norm Hilbert-space discrete-time lower Burkholder–Davis–Gundy inequality**: for every
martingale $M$ in a real Hilbert space $E$ on a finite measure space with $M_0 = 0$ $\mu$-a.e.,
every exponent $p > 1$, and every horizon $N \in \mathbb{N}$ with $M_N \in L^p(\mu; E)$,
$c_p \left(\int_\Omega [M]_N(\omega)^{p/2} \, d\mu(\omega)\right)^{1/p} \le
\left(\int_\Omega (\sup_{k \le N} \|M_k(\omega)\|)^p \, d\mu(\omega)\right)^{1/p}$. -/
theorem Martingale.rpow_integral_quadraticVariation_le_rpow_partialSups [IsFiniteMeasure μ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0) {p : ℝ} (hp : 1 < p)
    (N : ℕ) (hMN_Lp : MemLp (M N) (ENNReal.ofReal p) μ) :
    discreteBdgLowerConst p * (∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ) ^ (1 / p) ≤
      (∫ ω, partialSups (fun k ω' ↦ ‖M k ω'‖) N ω ^ p ∂μ) ^ (1 / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hK_pos : 0 < discreteBdgLowerMomentConst p := discreteBdgLowerMomentConst_pos hp
  have hqv_nn : 0 ≤ ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (quadraticVariation_nonneg M N ω) _
  have hsup_nn : 0 ≤ ∫ ω, partialSups (fun k ω' ↦ ‖M k ω'‖) N ω ^ p ∂μ :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg
      ((norm_nonneg _).trans (le_partialSups_of_le (fun k ω' ↦ ‖M k ω'‖) (Nat.zero_le N) ω)) _
  have hmom := hM.integral_quadraticVariation_rpow_le_partialSups hM0 hp N hMN_Lp
  have hrpow := Real.rpow_le_rpow hqv_nn hmom (by positivity : 0 ≤ 1 / p)
  rw [Real.mul_rpow hK_pos.le hsup_nn] at hrpow
  have hmul := mul_le_mul_of_nonneg_left hrpow (discreteBdgLowerConst_pos hp).le
  have hcancel : discreteBdgLowerConst p * discreteBdgLowerMomentConst p ^ (1 / p) = 1 := by
    rw [discreteBdgLowerConst_def, ← Real.rpow_add hK_pos, neg_add_cancel, Real.rpow_zero]
  rwa [← mul_assoc, hcancel, one_mul] at hmul

/-- **Two-sided $L^p$-norm discrete-time Burkholder–Davis–Gundy inequality in Hilbert space**:
for every martingale $M$ in a real Hilbert space $E$ on a finite measure space with
$M_0 = 0$ $\mu$-a.e., every exponent $p > 1$, and every horizon $N \in \mathbb{N}$ with
$M_N \in L^p(\mu; E)$,
$c_p \left(\int_\Omega [M]_N^{p/2} \, d\mu\right)^{1/p} \le
\left(\int_\Omega (\sup_{k \le N} \|M_k\|)^p \, d\mu\right)^{1/p} \le
C_p^{1/p} \left(\int_\Omega [M]_N^{p/2} \, d\mu\right)^{1/p}$. -/
theorem Martingale.two_sided_bdg_norm [IsFiniteMeasure μ]
    {M : ℕ → Ω → E} (hM : Martingale M ℱ μ) (hM0 : M 0 =ᵐ[μ] 0) {p : ℝ} (hp : 1 < p)
    (N : ℕ) (hMN_Lp : MemLp (M N) (ENNReal.ofReal p) μ) :
    discreteBdgLowerConst p * (∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ) ^ (1 / p) ≤
        (∫ ω, partialSups (fun k ω' ↦ ‖M k ω'‖) N ω ^ p ∂μ) ^ (1 / p) ∧
      (∫ ω, partialSups (fun k ω' ↦ ‖M k ω'‖) N ω ^ p ∂μ) ^ (1 / p) ≤
        discreteBdgConst p ^ (1 / p) *
          (∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ) ^ (1 / p) := by
  refine ⟨hM.rpow_integral_quadraticVariation_le_rpow_partialSups hM0 hp N hMN_Lp, ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hqv_nn : 0 ≤ ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (quadraticVariation_nonneg M N ω) _
  have hsup_nn : 0 ≤ ∫ ω, partialSups (fun k ω' ↦ ‖M k ω'‖) N ω ^ p ∂μ :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg
      ((norm_nonneg _).trans (le_partialSups_of_le (fun k ω' ↦ ‖M k ω'‖) (Nat.zero_le N) ω)) _
  have hquad := integrable_quadraticVariation_rpow_of_memLp hM hp N hMN_Lp
  have hup := hM.integral_partialSups_norm_rpow_le_quadraticVariation hM0 hp.le N hquad
  have hrpow := Real.rpow_le_rpow hsup_nn hup (by positivity : 0 ≤ 1 / p)
  rwa [Real.mul_rpow (discreteBdgConst_pos p).le hqv_nn] at hrpow

/-- **Two-sided $L^p$-norm discrete-time Burkholder–Davis–Gundy inequality for partial sums of
independent mean-zero random vectors**: for mutually independent strongly measurable random
vectors $X : \mathbb{N} \to \Omega \to E$ in a real Hilbert space $E$ with $\int X_k \, d\mu = 0$
and $X_k \in L^p(\mu; E)$ for all $k < N$ ($1 < p$), the 1-indexed partial sums
$S_k = \sum_{j=0}^{k-1} X_j$ satisfy
$c_p \left(\int_\Omega (\sum_{k=0}^{N-1} \|X_k\|^2)^{p/2} \, d\mu\right)^{1/p} \le
\left(\int_\Omega (\sup_{k \le N} \|S_k\|)^p \, d\mu\right)^{1/p} \le
C_p^{1/p} \left(\int_\Omega (\sum_{k=0}^{N-1} \|X_k\|^2)^{p/2} \, d\mu\right)^{1/p}$. -/
theorem two_sided_bdg_indep_partialSum [MeasurableSpace E] [BorelSpace E] {N : ℕ}
    {X : ℕ → Ω → E} (hX_sm : ∀ k < N, StronglyMeasurable (X k))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hX_mean : ∀ k < N, ∫ ω, X k ω ∂μ = 0)
    {p : ℝ} (hp : 1 < p)
    (hX_Lp : ∀ k < N, MemLp (X k) (ENNReal.ofReal p) μ) :
    discreteBdgLowerConst p *
          (∫ ω, (∑ k ∈ Finset.range N, ‖X k ω‖ ^ 2) ^ (p / 2) ∂μ) ^ (1 / p) ≤
        (∫ ω, partialSups (fun k ω' ↦ ‖∑ j ∈ Finset.range k, X j ω'‖) N ω ^ p ∂μ) ^
          (1 / p) ∧
      (∫ ω, partialSups (fun k ω' ↦ ‖∑ j ∈ Finset.range k, X j ω'‖) N ω ^ p ∂μ) ^
          (1 / p) ≤
        discreteBdgConst p ^ (1 / p) *
          (∫ ω, (∑ k ∈ Finset.range N, ‖X k ω‖ ^ 2) ^ (p / 2) ∂μ) ^ (1 / p) := by
  have _ : IsProbabilityMeasure μ := hX_indep.isProbabilityMeasure
  have hp1_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  let X' : ℕ → Ω → E := fun k ω ↦ if k < N then X k ω else 0
  have hX'_sm : ∀ k, StronglyMeasurable (X' k) := fun k ↦ by
    by_cases hk : k < N
    · simpa [X', hk] using hX_sm k hk
    · have : X' k = 0 := by ext ω; simp [X', hk]
      rw [this]; exact stronglyMeasurable_zero
  have hX'_int : ∀ k, Integrable (X' k) μ := fun k ↦ by
    by_cases hk : k < N
    · simpa [X', hk] using (hX_Lp k hk).integrable hp1_enn
    · have : X' k = 0 := by ext ω; simp [X', hk]
      rw [this]; exact integrable_zero Ω E μ
  have hX'_mean : ∀ k, ∫ ω, X' k ω ∂μ = 0 := fun k ↦ by
    by_cases hk : k < N
    · simpa [X', hk] using hX_mean k hk
    · simp [X', hk]
  have hX'_indep : ProbabilityTheory.iIndepFun X' μ := by
    let g : ℕ → E → E := fun k ↦ if k < N then id else fun _ ↦ 0
    have hg : ∀ k, Measurable (g k) := fun k ↦ by
      by_cases hk : k < N
      · simp [g, hk, measurable_id]
      · simp [g, hk]
    have hcomp := hX_indep.comp g hg
    have heq : (fun k ↦ g k ∘ X k) = X' := by
      ext k ω; by_cases hk : k < N <;> simp [g, X', hk]
    rwa [heq] at hcomp
  let ℱ_nat : Filtration ℕ m0 :=
    ⟨fun n ↦ ⨆ (k : ℕ) (_ : k < n), MeasurableSpace.comap (X' k) inferInstance,
     fun _ _ hmn ↦ biSup_mono fun k hk ↦ lt_of_lt_of_le hk hmn,
     fun _ ↦ iSup₂_le fun k _ ↦ (hX'_sm k).measurable.comap_le⟩
  let S' : ℕ → Ω → E := fun n ω ↦ ∑ k ∈ Finset.range n, X' k ω
  have hS'_adp : StronglyAdapted ℱ_nat S' := fun n ↦ by
    rw [show S' n = ∑ k ∈ Finset.range n, X' k by ext ω; simp [S']]
    exact Finset.stronglyMeasurable_sum _ fun k hk ↦
      (stronglyMeasurable_comap_self (hX'_sm k)).mono
        (le_iSup₂ (f := fun j (_ : j < n) ↦ MeasurableSpace.comap (X' j) inferInstance)
          k (Finset.mem_range.mp hk))
  have hS'_int : ∀ n, Integrable (S' n) μ := fun n ↦ by
    rw [show S' n = ∑ k ∈ Finset.range n, X' k by ext ω; simp [S']]
    exact integrable_finsetSum' _ fun k _ ↦ hX'_int k
  have hce_step : ∀ k, μ[X' k | ℱ_nat k] =ᵐ[μ] 0 := fun k ↦ by
    have hindep : ProbabilityTheory.Indep
        (MeasurableSpace.comap (X' k) inferInstance) (ℱ_nat k) μ := by
      suffices ProbabilityTheory.Indep
          (⨆ j ∈ ({k} : Set ℕ), MeasurableSpace.comap (X' j) inferInstance)
          (⨆ j ∈ {j : ℕ | j < k}, MeasurableSpace.comap (X' j) inferInstance) μ by
        rwa [iSup_singleton] at this
      exact ProbabilityTheory.indep_iSup_of_disjoint
        (fun j ↦ (hX'_sm j).measurable.comap_le) hX'_indep (by simp)
    refine (condExp_indep_eq (hX'_sm k).measurable.comap_le (ℱ_nat.le k)
      (stronglyMeasurable_comap_self (hX'_sm k)) hindep).trans (.of_forall fun _ ↦ ?_)
    exact hX'_mean k
  have hS'_mg : Martingale S' ℱ_nat μ := by
    refine ⟨hS'_adp, fun {s t} hst ↦ ?_⟩
    induction t, hst using Nat.le_induction with
    | base =>
      exact (condExp_of_stronglyMeasurable (ℱ_nat.le s) (hS'_adp s) (hS'_int s)).eventuallyEq
    | succ k hsk ih =>
      rw [show S' (k + 1) = S' k + X' k by ext ω; simp [S', Finset.sum_range_succ]]
      have htower : μ[X' k | ℱ_nat s] =ᵐ[μ] 0 :=
        (ℱ_nat.condExp_condExp (X' k) hsk).symm.trans
          ((condExp_congr_ae (hce_step k)).trans (by simp only [condExp_zero]; rfl))
      filter_upwards [condExp_add (hS'_int k) (hX'_int k) (ℱ_nat s), ih, htower] with ω hadd hih htw
      simp only [Pi.add_apply, Pi.zero_apply] at hadd hih htw; rw [hadd, hih, htw, add_zero]
  have hS'N_Lp : MemLp (S' N) (ENNReal.ofReal p) μ :=
    memLp_finsetSum (Finset.range N) (μ := μ) (p := ENNReal.ofReal p) (f := X') fun k hk ↦ by
      have hkN : k < N := Finset.mem_range.mp hk
      have heq : X' k = X k := by ext ω; simp [X', hkN]
      rw [heq]; exact hX_Lp k hkN
  have hbdg := hS'_mg.two_sided_bdg_norm (.of_forall fun _ ↦ by simp [S']) hp N hS'N_Lp
  have hqv_eq : ∀ ω, quadraticVariation S' N ω = ∑ k ∈ Finset.range N, ‖X k ω‖ ^ 2 := fun ω ↦ by
    rw [quadraticVariation_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k < N := Finset.mem_range.mp hk
    have hstep : S' (k + 1) ω - S' k ω = X k ω := by
      simp [S', Finset.sum_range_succ, X', hkN]
    rw [hstep]
  have hsup_eq : ∀ ω, partialSups (fun k ω' ↦ ‖S' k ω'‖) N ω =
      partialSups (fun k ω' ↦ ‖∑ j ∈ Finset.range k, X j ω'‖) N ω := fun ω ↦ by
    simp only [Pi.partialSups_apply, partialSups_apply]
    refine Finset.sup'_congr Finset.nonempty_Iic rfl fun k hk ↦ ?_
    have hkN : k ≤ N := Finset.mem_Iic.mp hk
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by
      simp [X', lt_of_lt_of_le (Finset.mem_range.mp hj) hkN]
  simpa only [hqv_eq, hsup_eq] using hbdg

end TwoSidedBDG

/-! ### Non-vacuity and sharpness witnesses on the fair-coin space `Bool` -/

section Witnesses

/-- Non-vacuity witness on the nontrivial fair-coin probability space over `Bool`: at horizon
$N = 2$, `fairCoinWalk` satisfies the two-sided $L^p$-norm discrete BDG inequality with strictly
positive lower, maximal, and upper $L^p$ norms across all three exponent regimes
$p \in \{3/2, 2, 3\}$. -/
theorem exists_nontrivial_martingale_two_sided_bdg :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ Martingale M ℱ μ ∧ M 0 =ᵐ[μ] 0 ∧
      (∀ p ∈ ({(3 / 2 : ℝ), (2 : ℝ), (3 : ℝ)} : Set ℝ),
        0 < discreteBdgLowerConst p * (∫ ω, quadraticVariation M 2 ω ^ (p / 2) ∂μ) ^ (1 / p) ∧
        discreteBdgLowerConst p * (∫ ω, quadraticVariation M 2 ω ^ (p / 2) ∂μ) ^ (1 / p) ≤
          (∫ ω, partialSups (fun k ω' ↦ ‖M k ω'‖) 2 ω ^ p ∂μ) ^ (1 / p) ∧
        (∫ ω, partialSups (fun k ω' ↦ ‖M k ω'‖) 2 ω ^ p ∂μ) ^ (1 / p) ≤
          discreteBdgConst p ^ (1 / p) *
            (∫ ω, quadraticVariation M 2 ω ^ (p / 2) ∂μ) ^ (1 / p)) := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  refine ⟨μ, fairCoinFiltration, fairCoinWalk, inferInstance, martingale_fairCoinWalk,
    .of_forall fairCoinWalk_zero, fun p hp ↦ ?_⟩
  have hp1 : 1 < p := by rcases hp with rfl | rfl | rfl <;> norm_num
  have hqv_one : ∀ b : Bool, quadraticVariation fairCoinWalk 2 b = 1 := fun b ↦ by
    rw [quadraticVariation_def, Finset.sum_range_succ, Finset.sum_range_one]
    cases b <;> simp [fairCoinWalk_zero, fairCoinWalk_succ]
  have hqv_int : ∫ ω, quadraticVariation fairCoinWalk 2 ω ^ (p / 2) ∂μ = 1 := by
    simp_rw [hqv_one, Real.one_rpow]
    rw [ProbabilityTheory.integral_bernoulliMeasure]; norm_num
  have htwo := martingale_fairCoinWalk.two_sided_bdg_norm (.of_forall fairCoinWalk_zero) hp1 2
    (MemLp.of_bound
      ((martingale_fairCoinWalk.stronglyMeasurable 2).mono
        (fairCoinFiltration.le 2)).aestronglyMeasurable
      1 (.of_forall fun b ↦ by cases b <;> simp [fairCoinWalk_succ]))
  refine ⟨?_, htwo.1, htwo.2⟩
  rw [hqv_int, Real.one_rpow, mul_one]
  exact discreteBdgLowerConst_pos hp1

/-- Sharpness witness on the fair-coin probability space over `Bool`: the zero-initial-value
hypothesis $M_0 = 0$ $\mu$-a.e. cannot be omitted from `Martingale.two_sided_bdg_norm`, as
witnessed by the constant martingale $M_n \equiv 1$ whose quadratic variation vanishes identically
while its maximal $L^p$ norm equals $1$ for every $p > 1$ and $N \in \mathbb{N}$. -/
theorem exists_nonzero_initial_not_two_sided_bdg :
    ∃ (μ : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (M : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ Martingale M ℱ μ ∧
      ∀ (p : ℝ), 1 < p → ∀ N : ℕ,
        (∀ ω, quadraticVariation M N ω = 0) ∧
        discreteBdgConst p ^ (1 / p) *
            (∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ) ^ (1 / p) <
          (∫ ω, partialSups (fun k ω' ↦ ‖M k ω'‖) N ω ^ p ∂μ) ^ (1 / p) := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  refine ⟨μ, fairCoinFiltration, fun _ _ ↦ (1 : ℝ), inferInstance,
    martingale_const fairCoinFiltration μ 1, fun p hp N ↦ ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hqv0 : ∀ b : Bool, quadraticVariation (fun _ _ ↦ (1 : ℝ)) N b = 0 := fun _ ↦ by
    simp [quadraticVariation_def]
  have hsup1 : ∀ b : Bool, partialSups (fun _ _ ↦ ‖(1 : ℝ)‖) N b = 1 := fun _ ↦ by
    rw [Pi.partialSups_apply, partialSups_apply]; simp
  refine ⟨hqv0, ?_⟩
  simp_rw [hqv0, Real.zero_rpow (by linarith : p / 2 ≠ 0), integral_zero,
    Real.zero_rpow (by positivity : 1 / p ≠ 0), mul_zero, hsup1, Real.one_rpow]
  rw [ProbabilityTheory.integral_bernoulliMeasure]; norm_num

/-- Sharpness witness on the fair-coin probability space over `Bool`: the martingale property
cannot be omitted from `Martingale.integral_quadraticVariation_rpow_le_partialSups` or
`Martingale.two_sided_bdg_norm` even when $M_0 = 0$, as witnessed by the deterministic
oscillating process $M_n = n \bmod 2$, which has maximal value $1$ at every horizon $N \ge 1$
while $[M]_N = N$. -/
theorem exists_oscillating_nonmartingale_not_lower_bdg :
    ∃ (μ : Measure Bool) (M : ℕ → Bool → ℝ),
      IsProbabilityMeasure μ ∧ (∀ ω, M 0 ω = 0) ∧
      ∀ (p : ℝ), 1 < p → ∃ N : ℕ, 1 ≤ N ∧
        discreteBdgLowerMomentConst p *
            ∫ ω, partialSups (fun k ω' ↦ ‖M k ω'‖) N ω ^ p ∂μ <
          ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ := by
  let μ : Measure Bool :=
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩
  let M : ℕ → Bool → ℝ := fun n _ ↦ if Odd n then 1 else 0
  refine ⟨μ, M, inferInstance, fun _ ↦ by simp [M], fun p hp ↦ ?_⟩
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (max (discreteBdgLowerMomentConst p ^ (2 / p)) 1)
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < N := (le_max_right _ _).trans_lt hN_gt
    exact Nat.one_le_iff_ne_zero.mpr (by rintro rfl; norm_num at this)
  refine ⟨N, hN1, ?_⟩
  have hqvN : ∀ b : Bool, quadraticVariation M N b = N := fun b ↦ by
    rw [quadraticVariation_def]
    have hstep : ∀ k ∈ Finset.range N, ‖M (k + 1) b - M k b‖ ^ 2 = 1 := fun k _ ↦ by
      dsimp only [M]
      by_cases hk : Odd k
      · have hne : ¬ Odd (k + 1) := by rwa [Nat.odd_add_one, not_not]
        simp [hk, hne]
      · have hodd : Odd (k + 1) := Nat.odd_add_one.mpr hk
        simp [hk, hodd]
    simp only [Finset.sum_congr rfl hstep, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
  have hsup1 : ∀ b : Bool, partialSups (fun k ω' ↦ ‖M k ω'‖) N b = 1 := fun b ↦ by
    rw [Pi.partialSups_apply, partialSups_apply]
    refine le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by
      dsimp only [M]; split_ifs <;> norm_num) ?_
    have h1 : ‖M 1 b‖ ≤ (Finset.Iic N).sup' Finset.nonempty_Iic fun k ↦ ‖M k b‖ :=
      Finset.le_sup' (fun k ↦ ‖M k b‖) (Finset.mem_Iic.mpr hN1)
    simpa [M] using h1
  have hsup_int : ∫ ω, partialSups (fun k ω' ↦ ‖M k ω'‖) N ω ^ p ∂μ = 1 := by
    simp_rw [hsup1, Real.one_rpow]
    rw [ProbabilityTheory.integral_bernoulliMeasure]; norm_num
  have hqv_int : ∫ ω, quadraticVariation M N ω ^ (p / 2) ∂μ = (N : ℝ) ^ (p / 2) := by
    simp_rw [hqvN]
    rw [ProbabilityTheory.integral_bernoulliMeasure]; simp only [smul_eq_mul]; ring
  rw [hsup_int, hqv_int, mul_one]
  have hK_nn : 0 ≤ discreteBdgLowerMomentConst p := (discreteBdgLowerMomentConst_pos hp).le
  have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hK_nn _)
    ((le_max_left _ _).trans_lt hN_gt) (by positivity : 0 < p / 2)
  rwa [← Real.rpow_mul hK_nn,
    show (2 / p) * (p / 2) = 1 by field_simp [hp0.ne'], Real.rpow_one] at hpow

end Witnesses

end MeasureTheory
