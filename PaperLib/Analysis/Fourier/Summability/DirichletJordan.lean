module

public import PaperLib.Analysis.Fourier.EndpointCorrection.Basic
public import PaperLib.Analysis.Fourier.Summability.Convergence

import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Hardy's Uniform Tauberian Theorem and Dirichlet–Jordan Uniform Convergence

This module establishes Hardy's uniform Tauberian theorem on `AddCircle T` (`[Fact (0 < T)]`) —
deducing uniform convergence of symmetric Fourier partial sums `circlePartialSum N f → f` from
uniform Cesàro–Fejér convergence together with the Tauberian decay condition
`‖fourierCoeff f n‖ ≤ C / |n|` (`n ≠ 0`) via delayed block averages — and combines it with the
Tauber–Jordan bounded-variation decay bound from `PaperLib.Analysis.Fourier.Modulus` to obtain
the Dirichlet–Jordan uniform convergence theorem on arbitrary-period circles `AddCircle T` and for
real `T`-periodic trigonometric Fourier partial sums `FourierSeries.realFourierPartialSum`. A
discontinuous periodic step sharpness witness (`AddCircle.circleHalfPeriodStep`) demonstrates the
necessity of continuity for uniform convergence.

## Main declarations

* `AddCircle.tendstoUniformly_circlePartialSum_of_norm_fourierCoeff_le`,
  `AddCircle.tendsto_circlePartialSum_of_norm_fourierCoeff_le`: Hardy's uniform Tauberian theorem
  on `AddCircle T` for complex Banach-space-valued functions.
* `AddCircle.tendstoUniformly_circlePartialSum_of_boundedVariationOn_normedSpace`,
  `AddCircle.tendsto_circlePartialSum_of_boundedVariationOn_normedSpace`: Dirichlet–Jordan uniform
  and pointwise convergence of symmetric Fourier partial sums on `AddCircle T` into complex Banach
  spaces.
* `AddCircle.circleHalfPeriodStep`, `AddCircle.eVariationOn_circleHalfPeriodStep`,
  `AddCircle.boundedVariationOn_circleHalfPeriodStep`,
  `AddCircle.fourierCoeff_circleHalfPeriodStep_odd`,
  `AddCircle.not_continuous_circleHalfPeriodStep`,
  `AddCircle.not_tendstoUniformly_circlePartialSum_circleHalfPeriodStep`: periodic step witness on
  `UnitAddCircle` showing continuity cannot be omitted in Dirichlet–Jordan uniform convergence.
* `FourierSeries.realFourierPartialSum_eq_re_circlePartialSum`,
  `FourierSeries.tendstoUniformly_realFourierPartialSum_of_boundedVariationOn_Icc`,
  `FourierSeries.tendsto_realFourierPartialSum_of_boundedVariationOn_Icc`,
  `FourierSeries.tendstoUniformly_realFourierPartialSum_of_boundedVariationOn`,
  `FourierSeries.tendsto_realFourierPartialSum_of_boundedVariationOn`: bridge identity to
  `AddCircle T` and uniform/pointwise Dirichlet–Jordan convergence for arbitrary-period real
  trigonometric Fourier series `FourierSeries.realFourierPartialSum`.

## References

* E. Athanasiadou, C. Papachristodoulos, *Remarks and improvement regarding the theorem of
  continuous dependence of solutions of F.D.E., using some new results for continuous
  convergences*, arXiv:1703.10014 (2017) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal Finset NNReal Real Topology

private lemma eVariationOn_congr_edist {α E₁ E₂ : Type*} [LinearOrder α]
    [PseudoEMetricSpace E₁] [PseudoEMetricSpace E₂] (f : α → E₁) (g : α → E₂) (s : Set α)
    (h : ∀ x ∈ s, ∀ y ∈ s, edist (f x) (f y) = edist (g x) (g y)) :
    eVariationOn f s = eVariationOn g s := by
  unfold eVariationOn
  exact iSup_congr fun ⟨n, u, _, hu⟩ ↦ Finset.sum_congr rfl fun i _ ↦ h _ (hu _) _ (hu _)

namespace AddCircle

/-! ### 1. Hardy's Uniform Tauberian Theorem and Dirichlet–Jordan Convergence on `AddCircle T` -/

section HardyTauberianAndDirichletJordan

variable {T : ℝ} [Fact (0 < T)]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma continuous_circlePartialSum' (N : ℕ) (f : AddCircle T → E) :
    Continuous (circlePartialSum N f) := by
  rw [circlePartialSum_def]; fun_prop

private def delayedCesaroMean (N M : ℕ) (f : AddCircle T → E) (x : AddCircle T) : E :=
  ((M : ℝ)⁻¹ : ℂ) • ∑ j ∈ Finset.Ico N (N + M), circlePartialSum j f x

private lemma natCast_smul_circleCesaroMean (n : ℕ) (f : AddCircle T → E) (x : AddCircle T) :
    ((n : ℝ) : ℂ) • circleCesaroMean n f x = ∑ j ∈ Finset.range n, circlePartialSum j f x := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_ne : ((n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    rw [circleCesaroMean_apply, smul_smul, mul_inv_cancel₀ hn_ne, one_smul]

private lemma delayedCesaroMean_eq {N M : ℕ} (hM : 1 ≤ M) (f : AddCircle T → E)
    (x : AddCircle T) :
    delayedCesaroMean N M f x =
      circleCesaroMean (N + M) f x +
        (((N : ℝ) / (M : ℝ) : ℝ) : ℂ) •
          (circleCesaroMean (N + M) f x - circleCesaroMean N f x) := by
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ j ∈ Finset.Ico N (N + M), circlePartialSum j f x =
      (((N + M : ℕ) : ℝ) : ℂ) • circleCesaroMean (N + M) f x -
        ((N : ℝ) : ℂ) • circleCesaroMean N f x := by
    have hsplit := Finset.sum_Ico_consecutive (fun j ↦ circlePartialSum j f x) (Nat.zero_le N)
      (Nat.le_add_right N M)
    rw [← Finset.range_eq_Ico, ← Finset.range_eq_Ico,
      ← natCast_smul_circleCesaroMean (N + M) f x,
      ← natCast_smul_circleCesaroMean N f x] at hsplit
    exact eq_sub_of_add_eq' hsplit
  rw [delayedCesaroMean, hsum, smul_sub, smul_smul, smul_smul, smul_sub]
  have hcoef₁ : (((M : ℝ) : ℂ))⁻¹ * (((N + M : ℕ) : ℝ) : ℂ) =
      1 + (((N : ℝ) / (M : ℝ) : ℝ) : ℂ) := by
    push_cast; field_simp [hM_ne]; ring
  have hcoef₂ : (((M : ℝ) : ℂ))⁻¹ * ((N : ℝ) : ℂ) = (((N : ℝ) / (M : ℝ) : ℝ) : ℂ) := by
    push_cast; field_simp [hM_ne]
  rw [hcoef₁, hcoef₂, add_smul, one_smul]
  abel

private lemma circlePartialSum_succ_sub (r : ℕ) (f : AddCircle T → E) (x : AddCircle T) :
    circlePartialSum (r + 1) f x - circlePartialSum r f x =
      fourier (-((r + 1 : ℕ) : ℤ)) x • fourierCoeff f (-((r + 1 : ℕ) : ℤ)) +
        fourier ((r + 1 : ℕ) : ℤ) x • fourierCoeff f ((r + 1 : ℕ) : ℤ) := by
  have hset : Finset.Icc (-((r + 1 : ℕ) : ℤ)) (r + 1 : ℕ) =
      insert (-((r + 1 : ℕ) : ℤ)) (insert ((r + 1 : ℕ) : ℤ) (Finset.Icc (-(r : ℤ)) r)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hm₁ : -((r + 1 : ℕ) : ℤ) ∉ insert ((r + 1 : ℕ) : ℤ) (Finset.Icc (-(r : ℤ)) r) := by
    simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hm₂ : ((r + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(r : ℤ)) r := by simp only [Finset.mem_Icc]; omega
  rw [circlePartialSum_apply, circlePartialSum_apply, hset, Finset.sum_insert hm₁,
    Finset.sum_insert hm₂]
  abel

private lemma norm_circlePartialSum_add_sub_le {f : AddCircle T → E} {C : ℝ}
    (hC : ∀ n : ℤ, n ≠ 0 → ‖fourierCoeff f n‖ ≤ C / |(n : ℝ)|)
    {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (x : AddCircle T) :
    ‖circlePartialSum (N + m) f x - circlePartialSum N f x‖ ≤
      (m : ℝ) * (2 * max C 0 / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  induction m with
  | zero => simp
  | succ k ih =>
    have hdecomp : circlePartialSum (N + (k + 1)) f x - circlePartialSum N f x =
        (circlePartialSum (N + k) f x - circlePartialSum N f x) +
          (circlePartialSum (N + k + 1) f x - circlePartialSum (N + k) f x) := by
      rw [Nat.add_assoc]; abel
    rw [hdecomp]
    refine (norm_add_le _ _).trans ?_
    have hstep : ‖circlePartialSum (N + k + 1) f x - circlePartialSum (N + k) f x‖ ≤
        2 * max C 0 / (N : ℝ) := by
      set p : ℕ := N + k + 1
      have hp_ne : (p : ℤ) ≠ 0 := by positivity
      have hnp_ne : -(p : ℤ) ≠ 0 := neg_ne_zero.mpr hp_ne
      have hp_ge : (N : ℝ) ≤ p := by exact_mod_cast (show N ≤ p by omega)
      have hpos_term : ‖fourier (p : ℤ) x • fourierCoeff f (p : ℤ)‖ ≤ max C 0 / (N : ℝ) := by
        rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
        have hc := hC (p : ℤ) hp_ne
        rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg p)] at hc
        exact hc.trans ((div_le_div_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg p)).trans
          (div_le_div_of_nonneg_left (le_max_right C 0) hN_pos hp_ge))
      have hneg_term : ‖fourier (-(p : ℤ)) x • fourierCoeff f (-(p : ℤ))‖ ≤ max C 0 / (N : ℝ) := by
        rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
        have hc := hC (-(p : ℤ)) hnp_ne
        rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg p)] at hc
        exact hc.trans ((div_le_div_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg p)).trans
          (div_le_div_of_nonneg_left (le_max_right C 0) hN_pos hp_ge))
      rw [circlePartialSum_succ_sub (N + k) f x]
      exact ((norm_add_le _ _).trans (add_le_add hneg_term hpos_term)).trans_eq (by ring)
    exact (add_le_add ih hstep).trans_eq (by push_cast; ring)

private lemma norm_delayedCesaroMean_sub_circlePartialSum_le {f : AddCircle T → E} {C : ℝ}
    (hC : ∀ n : ℤ, n ≠ 0 → ‖fourierCoeff f n‖ ≤ C / |(n : ℝ)|)
    {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M) (x : AddCircle T) :
    ‖delayedCesaroMean N M f x - circlePartialSum N f x‖ ≤
      2 * max C 0 * (M : ℝ) / (N : ℝ) := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hdiff : delayedCesaroMean N M f x - circlePartialSum N f x =
      ((M : ℝ)⁻¹ : ℂ) •
        ∑ m ∈ Finset.range M, (circlePartialSum (N + m) f x - circlePartialSum N f x) := by
    rw [delayedCesaroMean, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ,
      smul_sub, smul_smul]
    have hcancel : (((M : ℝ) : ℂ))⁻¹ * (M : ℂ) = 1 := by
      rw [Complex.ofReal_natCast, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]
    rw [hcancel, one_smul]
  rw [hdiff, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hM_pos.le]
  have hsum_le :
      ‖∑ m ∈ Finset.range M, (circlePartialSum (N + m) f x - circlePartialSum N f x)‖ ≤
        (M : ℝ) * (2 * max C 0 * (M : ℝ) / (N : ℝ)) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ m ∈ Finset.range M, ‖circlePartialSum (N + m) f x - circlePartialSum N f x‖
          ≤ ∑ _m ∈ Finset.range M, (2 * max C 0 * (M : ℝ) / (N : ℝ)) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hm_le : (m : ℝ) ≤ M := by exact_mod_cast (Finset.mem_range.mp hm).le
            refine (norm_circlePartialSum_add_sub_le hC hN m x).trans ?_
            refine (mul_le_mul_of_nonneg_right hm_le ?_).trans_eq (by ring)
            have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
            exact div_nonneg (mul_nonneg zero_le_two (le_max_right C 0)) hN_pos.le
      _ = (M : ℝ) * (2 * max C 0 * (M : ℝ) / (N : ℝ)) := by simp
  exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hM_pos.le)).trans_eq
    (inv_mul_cancel_left₀ hM_pos.ne' _)

/-- **Hardy's Uniform Tauberian Theorem** on `AddCircle T`: if `f : AddCircle T → E` is continuous
into a complex Banach space `E` and satisfies `‖fourierCoeff f n‖ ≤ C / |n|` for all nonzero
frequencies `n ≠ 0`, then its symmetric Fourier partial sums `circlePartialSum N f` converge to `f`
uniformly on `AddCircle T` as `N → ∞`. -/
theorem tendstoUniformly_circlePartialSum_of_norm_fourierCoeff_le [CompleteSpace E]
    {f : AddCircle T → E} {C : ℝ} (hf : Continuous f)
    (hC : ∀ n : ℤ, n ≠ 0 → ‖fourierCoeff f n‖ ≤ C / |(n : ℝ)|) :
    TendstoUniformly (fun N ↦ circlePartialSum N f) f atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  set C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (6 * C' / ε)
  set K : ℕ := max K₀ 1
  have hK_one : 1 ≤ K := le_max_right K₀ 1
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK_one
  have hK_gt : 6 * C' / ε < K := hK₀.trans_le (by exact_mod_cast le_max_left K₀ 1)
  have hK_taub : 2 * C' / (K : ℝ) < ε / 3 := by
    rw [div_lt_iff₀ hK_pos]
    have hmul : 6 * C' < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK_gt
    linarith
  set η : ℝ := (ε / 3) / (1 + 4 * (K : ℝ))
  have hη_pos : 0 < η := div_pos (by linarith) (by positivity)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformly_iff.mp (tendstoUniformly_circleCesaroMean ⟨f, hf⟩)) η hη_pos)
  filter_upwards [eventually_ge_atTop (max K N₁)] with N hN x
  have hNK : K ≤ N := (le_max_left K N₁).trans hN
  have hNN₁ : N₁ ≤ N := (le_max_right K N₁).trans hN
  have hN_one : 1 ≤ N := hK_one.trans hNK
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN_one
  set M : ℕ := N / K
  have hM_one : 1 ≤ M := Nat.div_pos hNK hK_one
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM_one
  have hKM_le : (K : ℝ) * (M : ℝ) ≤ N := by exact_mod_cast Nat.mul_div_le N K
  have hN_le_2KM : (N : ℝ) ≤ 2 * (K : ℝ) * (M : ℝ) := by
    have hnat : N ≤ 2 * K * M :=
      calc
        N = K * M + N % K := (Nat.div_add_mod N K).symm
        _ ≤ K * M + K := Nat.add_le_add_left (Nat.mod_lt N hK_one).le _
        _ ≤ K * M + K * M := Nat.add_le_add_left (Nat.le_mul_of_pos_right K hM_one) _
        _ = 2 * K * M := by ring
    exact_mod_cast hnat
  have htaub_x : ‖delayedCesaroMean N M f x - circlePartialSum N f x‖ < ε / 3 := by
    refine (norm_delayedCesaroMean_sub_circlePartialSum_le hC hN_one hM_one x).trans_lt ?_
    refine ((div_le_div_iff₀ hN_pos hK_pos).mpr ?_).trans_lt hK_taub
    calc
      2 * C' * (M : ℝ) * (K : ℝ) = 2 * C' * ((K : ℝ) * (M : ℝ)) := by ring
      _ ≤ 2 * C' * (N : ℝ) := mul_le_mul_of_nonneg_left hKM_le (by positivity)
  have hfej_N : ‖circleCesaroMean N f x - f x‖ < η := by
    have h := hN₁ N hNN₁ x
    rwa [dist_comm, dist_eq_norm] at h
  have hfej_NM : ‖circleCesaroMean (N + M) f x - f x‖ < η := by
    have h := hN₁ (N + M) (hNN₁.trans (Nat.le_add_right N M)) x
    rwa [dist_comm, dist_eq_norm] at h
  have hdel_eq : delayedCesaroMean N M f x - f x =
      (circleCesaroMean (N + M) f x - f x) +
        (((N : ℝ) / (M : ℝ) : ℝ) : ℂ) •
          ((circleCesaroMean (N + M) f x - f x) - (circleCesaroMean N f x - f x)) := by
    rw [delayedCesaroMean_eq hM_one f x, sub_sub_sub_cancel_right]
    abel
  have hratio_le : (N : ℝ) / (M : ℝ) ≤ 2 * (K : ℝ) := (div_le_iff₀ hM_pos).mpr hN_le_2KM
  have hdel_x : ‖delayedCesaroMean N M f x - f x‖ ≤ ε / 3 := by
    rw [hdel_eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hN_pos.le hM_pos.le)]
    have hsub_le :
        ‖(circleCesaroMean (N + M) f x - f x) - (circleCesaroMean N f x - f x)‖ ≤ 2 * η :=
      (norm_sub_le _ _).trans (by linarith [hfej_NM.le, hfej_N.le])
    have hprod_le :
        ((N : ℝ) / (M : ℝ)) *
          ‖(circleCesaroMean (N + M) f x - f x) - (circleCesaroMean N f x - f x)‖ ≤
          (2 * (K : ℝ)) * (2 * η) :=
      mul_le_mul hratio_le hsub_le (norm_nonneg _) (by positivity)
    calc
      ‖circleCesaroMean (N + M) f x - f x‖ +
          ((N : ℝ) / (M : ℝ)) *
            ‖(circleCesaroMean (N + M) f x - f x) - (circleCesaroMean N f x - f x)‖
          ≤ η + (2 * (K : ℝ)) * (2 * η) := add_le_add hfej_NM.le hprod_le
      _ = (1 + 4 * (K : ℝ)) * η := by ring
      _ = ε / 3 := mul_div_cancel₀ _ (by positivity)
  rw [dist_comm, dist_eq_norm,
    show circlePartialSum N f x - f x =
      (delayedCesaroMean N M f x - f x) -
        (delayedCesaroMean N M f x - circlePartialSum N f x) by abel]
  linarith [norm_sub_le (delayedCesaroMean N M f x - f x)
    (delayedCesaroMean N M f x - circlePartialSum N f x)]

/-- Pointwise convergence consequence of Hardy's uniform Tauberian theorem on `AddCircle T`. -/
theorem tendsto_circlePartialSum_of_norm_fourierCoeff_le [CompleteSpace E]
    {f : AddCircle T → E} {C : ℝ} (hf : Continuous f)
    (hC : ∀ n : ℤ, n ≠ 0 → ‖fourierCoeff f n‖ ≤ C / |(n : ℝ)|) (x : AddCircle T) :
    Tendsto (fun N ↦ circlePartialSum N f x) atTop (𝓝 (f x)) :=
  (tendstoUniformly_circlePartialSum_of_norm_fourierCoeff_le hf hC).tendsto_at x

/-- **Dirichlet–Jordan Uniform Convergence Theorem** on `AddCircle T`: if `f : AddCircle T → E` is
continuous into a complex Banach space `E` and its real lift `t ↦ f t` has bounded Jordan variation
on `[a, a + T]` for some `a : ℝ`, then `circlePartialSum N f → f` uniformly on `AddCircle T` as
`N → ∞`. -/
theorem tendstoUniformly_circlePartialSum_of_boundedVariationOn_normedSpace [CompleteSpace E]
    {a : ℝ} {f : AddCircle T → E} (hf : Continuous f)
    (hbv : BoundedVariationOn (fun t : ℝ ↦ f t) (Set.Icc a (a + T))) :
    TendstoUniformly (fun N ↦ circlePartialSum N f) f atTop := by
  refine tendstoUniformly_circlePartialSum_of_norm_fourierCoeff_le hf
    (C := (eVariationOn (fun t : ℝ ↦ f t) (Set.Icc a (a + T))).toReal / (2 * Real.pi))
    fun n hn ↦ ?_
  rw [div_div]
  exact norm_fourierCoeff_le_of_boundedVariationOn a hbv hn

/-- Pointwise convergence consequence of the Banach-space Dirichlet–Jordan theorem on
`AddCircle T`. -/
theorem tendsto_circlePartialSum_of_boundedVariationOn_normedSpace [CompleteSpace E]
    {a : ℝ} {f : AddCircle T → E} (hf : Continuous f)
    (hbv : BoundedVariationOn (fun t : ℝ ↦ f t) (Set.Icc a (a + T))) (x : AddCircle T) :
    Tendsto (fun N ↦ circlePartialSum N f x) atTop (𝓝 (f x)) :=
  (tendstoUniformly_circlePartialSum_of_boundedVariationOn_normedSpace hf hbv).tendsto_at x

end HardyTauberianAndDirichletJordan

/-! ### 2. Discontinuous Sharpness Witness on `UnitAddCircle` -/

section DiscontinuousStepSharpness

/-- The periodic half-period step function on `UnitAddCircle` obtained by lifting
`AddCircle.halfPeriodStep = 𝟏_{(-∞, 1/2]}` from the fundamental domain `[0, 1)`. It has bounded
Jordan variation on `[0, 1]`, yet is discontinuous on `UnitAddCircle` and its symmetric Fourier
partial sums fail to converge uniformly. -/
def circleHalfPeriodStep : UnitAddCircle → ℂ :=
  liftIco 1 0 halfPeriodStep

/-- Function-level definitional formula for `AddCircle.circleHalfPeriodStep`. -/
theorem circleHalfPeriodStep_def : circleHalfPeriodStep = liftIco 1 0 halfPeriodStep := by rfl

/-- On `[0, 1)`, `AddCircle.circleHalfPeriodStep` agrees with `AddCircle.halfPeriodStep`. -/
theorem circleHalfPeriodStep_coe_of_mem_Ico {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    circleHalfPeriodStep (t : UnitAddCircle) = halfPeriodStep t := by
  rw [circleHalfPeriodStep_def]
  exact liftIco_coe_apply (by simpa using ht)

/-- Evaluation of `AddCircle.circleHalfPeriodStep` on `[0, 1 / 2]` equals `1`. -/
@[grind =]
theorem circleHalfPeriodStep_coe_of_le {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) :
    circleHalfPeriodStep (t : UnitAddCircle) = 1 := by
  rw [circleHalfPeriodStep_coe_of_mem_Ico ⟨ht0, by linarith⟩, halfPeriodStep_of_le ht]

/-- Evaluation of `AddCircle.circleHalfPeriodStep` on `(1 / 2, 1)` equals `0`. -/
@[grind =]
theorem circleHalfPeriodStep_coe_of_gt {t : ℝ} (ht : 1 / 2 < t) (ht1 : t < 1) :
    circleHalfPeriodStep (t : UnitAddCircle) = 0 := by
  rw [circleHalfPeriodStep_coe_of_mem_Ico ⟨by linarith, ht1⟩, halfPeriodStep_of_gt ht]

/-- Value of `AddCircle.circleHalfPeriodStep` at `0 : UnitAddCircle`. -/
@[simp, grind =]
theorem circleHalfPeriodStep_zero : circleHalfPeriodStep 0 = 1 := by
  rw [show (0 : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) by simp]
  exact circleHalfPeriodStep_coe_of_le le_rfl (by norm_num)

/-- Value of `AddCircle.circleHalfPeriodStep` at `(1 : ℝ) : UnitAddCircle`. -/
@[simp]
theorem circleHalfPeriodStep_coe_one : circleHalfPeriodStep (1 : ℝ) = 1 := by
  have h1 : ((1 : ℝ) : UnitAddCircle) = 0 := by simp
  rw [h1, circleHalfPeriodStep_zero]

private def stepRealProfile (t : ℝ) : ℝ :=
  if t ≤ 1 / 2 then 1 else if t < 1 then 0 else 1

private lemma circleHalfPeriodStep_coe_eq_stepRealProfile {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    circleHalfPeriodStep (t : UnitAddCircle) = (stepRealProfile t : ℂ) := by
  dsimp only [stepRealProfile]
  split_ifs with h1 h2
  · simp [circleHalfPeriodStep_coe_of_le ht.1 h1]
  · simp [circleHalfPeriodStep_coe_of_gt (lt_of_not_ge h1) h2]
  · have ht1 : t = 1 := le_antisymm ht.2 (not_lt.mp h2)
    subst ht1
    simp

/-- Exact Jordan total variation of `t ↦ circleHalfPeriodStep t` on `[0, 1]`. -/
@[simp, grind =]
theorem eVariationOn_circleHalfPeriodStep :
    eVariationOn (fun t : ℝ ↦ circleHalfPeriodStep t) (Set.Icc 0 1) = 2 := by
  have hcongr : eVariationOn (fun t : ℝ ↦ circleHalfPeriodStep t) (Set.Icc 0 1) =
      eVariationOn stepRealProfile (Set.Icc 0 1) :=
    eVariationOn_congr_edist _ _ _ fun x hx y hy ↦ by
      rw [circleHalfPeriodStep_coe_eq_stepRealProfile hx,
        circleHalfPeriodStep_coe_eq_stepRealProfile hy, Complex.isometry_ofReal.edist_eq]
  rw [hcongr]
  have hsplit := eVariationOn.Icc_add_Icc stepRealProfile (s := Set.univ) (a := 0) (b := 3 / 4)
    (c := 1) (by norm_num) (by norm_num) (Set.mem_univ _)
  simp only [Set.univ_inter] at hsplit
  rw [← hsplit]
  have hmono₁ : MonotoneOn (-stepRealProfile) (Set.Icc 0 (3 / 4)) := by
    intro x hx y hy hxy
    simp only [Pi.neg_apply, stepRealProfile]
    split_ifs <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hmono₂ : MonotoneOn stepRealProfile (Set.Icc (3 / 4) 1) := by
    intro x hx y hy hxy
    simp only [stepRealProfile]
    split_ifs <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have hvar₁ : eVariationOn stepRealProfile (Set.Icc 0 (3 / 4)) = 1 := by
    have hneg : eVariationOn (-stepRealProfile) (Set.Icc 0 (3 / 4)) =
        eVariationOn stepRealProfile (Set.Icc 0 (3 / 4)) :=
      eVariationOn_congr_edist _ _ _ fun x _ y _ ↦
        isometry_neg (stepRealProfile x) (stepRealProfile y)
    have heq := hmono₁.eVariationOn_eq (a := 0) (b := 3 / 4) (by norm_num) (by norm_num)
    rw [Set.inter_self] at heq
    rw [← hneg, heq]
    norm_num [stepRealProfile]
  have hvar₂ : eVariationOn stepRealProfile (Set.Icc (3 / 4) 1) = 1 := by
    have heq := hmono₂.eVariationOn_eq (a := 3 / 4) (b := 1) (by norm_num) (by norm_num)
    rw [Set.inter_self] at heq
    rw [heq]
    norm_num [stepRealProfile]
  rw [hvar₁, hvar₂]
  norm_num

/-- `t ↦ circleHalfPeriodStep t` has bounded Jordan variation on `[0, 1]`. -/
theorem boundedVariationOn_circleHalfPeriodStep :
    BoundedVariationOn (fun t : ℝ ↦ circleHalfPeriodStep t) (Set.Icc 0 1) := by
  simp [BoundedVariationOn, eVariationOn_circleHalfPeriodStep]

/-- Exact odd-harmonic Fourier coefficients of `AddCircle.circleHalfPeriodStep` on
`UnitAddCircle`. -/
theorem fourierCoeff_circleHalfPeriodStep_odd (k : ℤ) :
    fourierCoeff circleHalfPeriodStep (2 * k + 1) =
      1 / (Real.pi * Complex.I * (2 * (k : ℂ) + 1)) := by
  have h1_fact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [fourierCoeff_eq_intervalIntegral circleHalfPeriodStep (2 * k + 1) 0, zero_add, div_one,
    one_smul, ← fourierCoeffOn_halfPeriodStep_odd k, fourierCoeffOn_eq_integral, sub_zero,
    div_one, one_smul]
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by
    rw [ae_iff]; simp
  filter_upwards [hne] with t ht1 ht_mem
  rw [Set.uIoc_of_le zero_le_one] at ht_mem
  rw [circleHalfPeriodStep_coe_of_mem_Ico ⟨ht_mem.1.le, lt_of_le_of_ne ht_mem.2 ht1⟩]

/-- `AddCircle.circleHalfPeriodStep` is discontinuous on `UnitAddCircle`. -/
theorem not_continuous_circleHalfPeriodStep : ¬ Continuous circleHalfPeriodStep := by
  intro hc
  have hc_real : Continuous fun t : ℝ ↦ circleHalfPeriodStep (t : UnitAddCircle) :=
    hc.comp (AddCircle.continuous_mk' 1)
  set u : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 3)
  have hu_tendsto : Tendsto u atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (3 : ℝ)))))
  have hu_val (k : ℕ) : circleHalfPeriodStep (u k : UnitAddCircle) = 0 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) + 3 := by positivity
    have hgt : 1 / 2 < u k := by
      dsimp only [u]
      have hle : 1 / ((k : ℝ) + 3) ≤ 1 / 3 :=
        one_div_le_one_div_of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
      linarith
    have hlt : u k < 1 := by
      dsimp only [u]
      linarith [one_div_pos.mpr hk_pos]
    exact circleHalfPeriodStep_coe_of_gt hgt hlt
  have hlim₁ :
      Tendsto ((fun t : ℝ ↦ circleHalfPeriodStep (t : UnitAddCircle)) ∘ u) atTop (𝓝 1) := by
    rw [← circleHalfPeriodStep_coe_one]
    exact (hc_real.tendsto 1).comp hu_tendsto
  have hlim₀ :
      Tendsto ((fun t : ℝ ↦ circleHalfPeriodStep (t : UnitAddCircle)) ∘ u) atTop (𝓝 0) := by
    change Tendsto (fun k ↦ circleHalfPeriodStep (u k : UnitAddCircle)) atTop (𝓝 0)
    simp_rw [hu_val]
    exact tendsto_const_nhds
  exact one_ne_zero (tendsto_nhds_unique hlim₁ hlim₀)

/-- **Sharpness of continuity in Dirichlet–Jordan uniform convergence**: although
`circleHalfPeriodStep` has bounded Jordan variation on `[0, 1]`, its symmetric Fourier partial sums
do not converge uniformly to `circleHalfPeriodStep` on `UnitAddCircle`. -/
theorem not_tendstoUniformly_circlePartialSum_circleHalfPeriodStep :
    ¬ TendstoUniformly (fun N ↦ circlePartialSum N circleHalfPeriodStep)
        circleHalfPeriodStep atTop :=
  fun hunif ↦ not_continuous_circleHalfPeriodStep
    (hunif.continuous ((Eventually.of_forall fun N ↦
      continuous_circlePartialSum' N circleHalfPeriodStep).frequently))

end DiscontinuousStepSharpness

end AddCircle

namespace FourierSeries

/-! ### 3. Dirichlet–Jordan Uniform Convergence for Real `T`-Periodic Fourier Series -/

/-- **Bridge identity** between `FourierSeries.realFourierPartialSum T f` and symmetric complex
Fourier partial sums on `AddCircle T`: for every `T`-periodic function `f : ℝ → ℝ` integrable on
`[0, T]` (`[Fact (0 < T)]`), `realFourierPartialSum T f n x` is the real part of
`AddCircle.circlePartialSum n` applied to the quotient lift `z ↦ (hf_per.lift z : ℂ)` at `x`. -/
theorem realFourierPartialSum_eq_re_circlePartialSum {T : ℝ} [hT : Fact (0 < T)] (n : ℕ)
    {f : ℝ → ℝ} (hf_per : Function.Periodic f T)
    (hf_int : IntervalIntegrable f volume 0 T) (x : ℝ) :
    realFourierPartialSum T f n x =
      (AddCircle.circlePartialSum n
        (fun z : AddCircle T ↦ (hf_per.lift z : ℂ)) (x : AddCircle T)).re := by
  set g : AddCircle T → ℂ := fun z ↦ (hf_per.lift z : ℂ)
  rw [realFourierPartialSum_eq_re_sum_fourierCoeffOn hT.out hf_int n x,
    AddCircle.circlePartialSum_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk : AddCircle.fourierCoeff g k =
      AddCircle.fourierCoeffOn hT.out (fun s : ℝ ↦ (f s : ℂ)) k := by
    rw [TauCeti.fourierCoeff_eq_fourierCoeffOn (T := T) 0 g k]
    simp only [AddCircle.fourierCoeffOn_eq_integral, zero_add, sub_zero]
    rfl
  rw [hk, smul_eq_mul, mul_comm]

/-- **Dirichlet–Jordan Uniform Convergence Theorem** for real `T`-periodic trigonometric Fourier
series (arbitrary period-interval `[a, a + T]` form): if `0 < T` and `f : ℝ → ℝ` is continuous,
`T`-periodic, and of bounded Jordan variation on `[a, a + T]`, then
`FourierSeries.realFourierPartialSum T f n → f` uniformly on `ℝ` as `n → ∞`. -/
theorem tendstoUniformly_realFourierPartialSum_of_boundedVariationOn_Icc {T a : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_per : Function.Periodic f T)
    (hbv : BoundedVariationOn f (Set.Icc a (a + T))) :
    TendstoUniformly (fun n ↦ realFourierPartialSum T f n) f atTop := by
  have : Fact (0 < T) := ⟨hT⟩
  set g : AddCircle T → ℂ := fun z ↦ (hf_per.lift z : ℂ)
  have hg_coe : (fun t : ℝ ↦ g (t : AddCircle T)) = fun t : ℝ ↦ (f t : ℂ) := by
    ext t; simp [g, hf_per.lift_coe]
  have hg_cont : Continuous g := by
    refine (QuotientAddGroup.isQuotientMap_mk
      (N := AddSubgroup.zmultiples T)).continuous_iff.mpr ?_
    exact (Complex.continuous_ofReal.comp hf_cont).congr fun t ↦ by simp [g, hf_per.lift_coe]
  have hg_bv : BoundedVariationOn (fun t : ℝ ↦ g (t : AddCircle T)) (Set.Icc a (a + T)) := by
    rw [hg_coe]
    exact Complex.isometry_ofReal.lipschitzWith.comp_boundedVariationOn hbv
  have hunif_g :=
    AddCircle.tendstoUniformly_circlePartialSum_of_boundedVariationOn_normedSpace hg_cont hg_bv
  have hunif_re :
      TendstoUniformly
        (fun n (x : ℝ) ↦ (AddCircle.circlePartialSum n g (x : AddCircle T)).re)
        (fun x : ℝ ↦ (g (x : AddCircle T)).re) atTop :=
    Complex.reCLM.uniformContinuous.comp_tendstoUniformly
      (hunif_g.comp (fun x : ℝ ↦ (x : AddCircle T)))
  have hf_int : IntervalIntegrable f volume 0 T := hf_cont.intervalIntegrable 0 T
  have hlim_eq : (fun x : ℝ ↦ (g (x : AddCircle T)).re) = f := by
    ext x; simp [g, hf_per.lift_coe]
  have hseq_eq :
      (fun n (x : ℝ) ↦ (AddCircle.circlePartialSum n g (x : AddCircle T)).re) =
        fun n ↦ realFourierPartialSum T f n :=
    funext fun n ↦ funext fun x ↦
      (realFourierPartialSum_eq_re_circlePartialSum n hf_per hf_int x).symm
  rwa [hlim_eq, hseq_eq] at hunif_re

/-- Pointwise convergence consequence of
`FourierSeries.tendstoUniformly_realFourierPartialSum_of_boundedVariationOn_Icc`. -/
theorem tendsto_realFourierPartialSum_of_boundedVariationOn_Icc {T a : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_per : Function.Periodic f T)
    (hbv : BoundedVariationOn f (Set.Icc a (a + T))) (x : ℝ) :
    Tendsto (fun n ↦ realFourierPartialSum T f n x) atTop (𝓝 (f x)) :=
  (tendstoUniformly_realFourierPartialSum_of_boundedVariationOn_Icc hT hf_cont hf_per
    hbv).tendsto_at x

/-- **Dirichlet–Jordan Uniform Convergence Theorem** for real `T`-periodic trigonometric Fourier
series on `[0, T]`: if `0 < T` and `f : ℝ → ℝ` is continuous, `T`-periodic, and of bounded Jordan
variation on `[0, T]`, then `FourierSeries.realFourierPartialSum T f n → f` uniformly on `ℝ` as
`n → ∞`. -/
theorem tendstoUniformly_realFourierPartialSum_of_boundedVariationOn {T : ℝ} (hT : 0 < T)
    {f : ℝ → ℝ} (hf_cont : Continuous f) (hf_per : Function.Periodic f T)
    (hbv : BoundedVariationOn f (Set.Icc 0 T)) :
    TendstoUniformly (fun n ↦ realFourierPartialSum T f n) f atTop :=
  tendstoUniformly_realFourierPartialSum_of_boundedVariationOn_Icc (a := 0) hT hf_cont hf_per
    (by simpa only [zero_add] using hbv)

/-- Pointwise convergence consequence of
`FourierSeries.tendstoUniformly_realFourierPartialSum_of_boundedVariationOn`. -/
theorem tendsto_realFourierPartialSum_of_boundedVariationOn {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic f T)
    (hbv : BoundedVariationOn f (Set.Icc 0 T)) (x : ℝ) :
    Tendsto (fun n ↦ realFourierPartialSum T f n x) atTop (𝓝 (f x)) :=
  (tendstoUniformly_realFourierPartialSum_of_boundedVariationOn hT hf_cont hf_per hbv).tendsto_at x

end FourierSeries

