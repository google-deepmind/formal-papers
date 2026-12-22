module

public import PaperLib.Probability.RandomMeasure.KallenbergSimple.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Kallenberg's Simple Point-Process Vague Convergence Theorem

This module establishes Kallenberg's simple point-process vague convergence criterion on `Fin d → ℝ`
for random locally finite measures that are almost surely integer-valued on half-open boxes and
converge in mean mass on boxes and in void probability on finite unions of boxes to a diffuse
Poisson random measure `Λ.poissonLocallyFiniteLaw`. Both the full-space formulation and a
bounded-domain formulation with null boundary are proved via a shared dyadic grid-Laplace
approximation, together with an active Bernoulli-grid convergence witness.

## Main declarations

* `ProbabilityTheory.tendsto_poissonLocallyFiniteLaw_of_tendsto_box_mean_and_void`: full-space
  simple point-process vague convergence to `Λ.poissonLocallyFiniteLaw`.
* `ProbabilityTheory.tendsto_poissonLocallyFiniteLaw_of_tendsto_box_mean_and_void_on`:
  restricted-domain simple point-process vague convergence on bounded Borel sets with `Λ`-null
  frontier.
* `ProbabilityTheory.tendsto_bernoulliGrid_poissonLocallyFiniteLaw`: active non-vacuity witness on
  `Fin 1 → ℝ` for independent Bernoulli point occurrences on uniform grids converging to a diffuse
  Poisson random measure on `(0, 1]`.

## References

* Olav Kallenberg, *Random Measures, Theory and Applications*, Springer, 2017.
* Mads Stehr, Anders Rønn-Nielsen, *Extremes of regularly varying stochastic volatility fields*,
  arXiv:2301.10113 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory Set Topology
open scoped BigOperators CompactlySupported ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Core dyadic grid-Laplace approximation and Kallenberg's theorems -/

section GridLaplace

private lemma exp_neg_le_one_sub_add_sq_div_two {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  let g : ℝ → ℝ := fun x ↦ 1 - x + x ^ 2 / 2 - Real.exp (-x)
  have hderiv (u : ℝ) : HasDerivAt g (-1 + u + Real.exp (-u)) u := by
    refine (((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add
      ((hasDerivAt_pow 2 u).div_const 2)).sub (hasDerivAt_id u).neg.exp)).congr_deriv ?_
    change (0 - 1 + (2 : ℕ) * u ^ (2 - 1) / 2) - Real.exp (-u) * -1 = -1 + u + Real.exp (-u)
    norm_num
  have hmono : MonotoneOn g (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (by fun_prop : Continuous g).continuousOn (fun x _ ↦ (hderiv x).hasDerivWithinAt)
      fun x _ ↦ by linarith [Real.add_one_le_exp (-x)]
  have h0 : g 0 ≤ g t := hmono (le_refl (0 : ℝ)) ht ht
  dsimp only [g] at h0; norm_num at h0; linarith

private lemma abs_exp_neg_sub_exp_neg_le' {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have h1 (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) : Real.exp (-u) - Real.exp (-v) ≤ v - u := by
    have h1m : 1 - Real.exp (-(v - u)) ≤ v - u := by linarith [Real.add_one_le_exp (-(v - u))]
    have hnn : 0 ≤ 1 - Real.exp (-(v - u)) := by
      linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sub_nonneg.mpr huv))]
    rw [show Real.exp (-u) - Real.exp (-v) = Real.exp (-u) * (1 - Real.exp (-(v - u))) by
      rw [mul_sub, mul_one, ← Real.exp_add, show -u + -(v - u) = -v by ring]]
    nlinarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)]
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))),
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]; exact h1 a b ha hab
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hba))),
      abs_of_nonneg (sub_nonneg.mpr hba)]; exact h1 b a hb hba

private lemma abs_prod_sub_prod_le {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1)
    (hg0 : ∀ i ∈ s, 0 ≤ g i) (hg1 : ∀ i ∈ s, g i ≤ 1) :
    |∏ i ∈ s, f i - ∏ i ∈ s, g i| ≤ ∑ i ∈ s, |f i - g i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have ih' := ih (fun j hj ↦ hf0 j (mem_insert_of_mem hj))
      (fun j hj ↦ hf1 j (mem_insert_of_mem hj))
      (fun j hj ↦ hg0 j (mem_insert_of_mem hj)) (fun j hj ↦ hg1 j (mem_insert_of_mem hj))
    have hpf0 : 0 ≤ ∏ j ∈ s, f j := Finset.prod_nonneg fun j hj ↦ hf0 j (mem_insert_of_mem hj)
    have hpf1 : ∏ j ∈ s, f j ≤ 1 := Finset.prod_le_one₀
      (fun j hj ↦ hf0 j (mem_insert_of_mem hj)) (fun j hj ↦ hf1 j (mem_insert_of_mem hj))
    have hgi0 : 0 ≤ g i := hg0 i (mem_insert_self i s)
    have hgi1 : g i ≤ 1 := hg1 i (mem_insert_self i s)
    calc |f i * ∏ j ∈ s, f j - g i * ∏ j ∈ s, g j|
        = |(f i - g i) * ∏ j ∈ s, f j + g i * (∏ j ∈ s, f j - ∏ j ∈ s, g j)| := by congr 1; ring
      _ ≤ |(f i - g i) * ∏ j ∈ s, f j| + |g i * (∏ j ∈ s, f j - ∏ j ∈ s, g j)| := abs_add_le _ _
      _ ≤ |f i - g i| * 1 + 1 * ∑ j ∈ s, |f j - g j| := by
          rw [abs_mul, abs_mul]; gcongr
          · rwa [abs_of_nonneg hpf0]
          · rwa [abs_of_nonneg hgi0]
      _ = |f i - g i| + ∑ j ∈ s, |f j - g j| := by ring

private lemma abs_one_sub_mul_one_sub_exp_sub_exp_le {p u : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hu : 0 ≤ u) :
    |(1 - p * (1 - Real.exp (-u))) - Real.exp (-u * p)| ≤ u ^ 2 / 2 := by
  have hu_low : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hu_hi : Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := exp_neg_le_one_sub_add_sq_div_two hu
  have hup_low : 1 - u * p ≤ Real.exp (-u * p) := by linarith [Real.add_one_le_exp (-u * p)]
  have hup_hi : Real.exp (-u * p) ≤ 1 - u * p + (u * p) ^ 2 / 2 := by
    simpa [neg_mul] using exp_neg_le_one_sub_add_sq_div_two (mul_nonneg hu hp0)
  have ha_hi : 1 - p * (1 - Real.exp (-u)) ≤ 1 - p * u + u ^ 2 / 2 := by
    have : p * (u ^ 2 / 2) ≤ u ^ 2 / 2 := mul_le_of_le_one_left (by positivity) hp1; nlinarith
  have hb_hi : Real.exp (-u * p) ≤ 1 - p * u + u ^ 2 / 2 := by
    have hpsq : p ^ 2 ≤ 1 := by nlinarith
    have h1 : (u * p) ^ 2 / 2 ≤ u ^ 2 / 2 := by
      rw [show (u * p) ^ 2 = u ^ 2 * p ^ 2 by ring]; nlinarith [sq_nonneg u]
    linarith
  rw [abs_le]; constructor <;> linarith [show 1 - p * u ≤ 1 - p * (1 - Real.exp (-u)) by nlinarith]

private lemma tendsto_laplace_of_grid_approx
    {d : ℕ} {Λ : Measure (Fin d → ℝ)} [IsLocallyFiniteMeasure Λ] [NullSingletonClass Λ]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ξ : (n : ℕ) → Ω n → LocallyFiniteMeasure (Fin d → ℝ)} (hξ : ∀ n, Measurable (ξ n))
    (hint : ∀ n, ∀ᵐ ω ∂(P n), IsIntValuedOnBoxes (ξ n ω : Measure (Fin d → ℝ)))
    (f : C_c(Fin d → ℝ, ℝ)) (hf : ∀ x, 0 ≤ f x) {R : ℝ} (hR : 0 < R)
    {D : Set (Fin d → ℝ)} (hDm : MeasurableSet D)
    (hDsub : D ⊆ halfOpenIocBox (fun _ ↦ -R) (fun _ ↦ R))
    (hf_eq_Λ : ∫ x, (1 - Real.exp (-f x)) ∂Λ = ∫ x in D, (1 - Real.exp (-f x)) ∂Λ)
    (hf_eq_ξ : ∀ n, ∀ᵐ ω ∂(P n),
      ∫ x, f x ∂(ξ n ω : Measure (Fin d → ℝ)) = ∫ x in D, f x ∂(ξ n ω : Measure (Fin d → ℝ)))
    (htotal : Tendsto (fun n ↦ ∫⁻ ω, (ξ n ω : Measure (Fin d → ℝ)) D ∂(P n)) atTop (𝓝 (Λ D)))
    (J : ∀ k : ℕ, Finset (Fin d → Fin (2 ^ k)))
    (hJ_sub : ∀ k, ∀ κ ∈ J k, dyadicBox R k κ ⊆ D)
    (hJ_diff : Tendsto (fun k ↦ Λ.real (D \ ⋃ κ ∈ J k, dyadicBox R k κ)) atTop (𝓝 0))
    (hJ_mean : ∀ k, ∀ κ ∈ J k,
      Tendsto (fun n ↦ ∫⁻ ω, (ξ n ω : Measure (Fin d → ℝ)) (dyadicBox R k κ) ∂(P n))
        atTop (𝓝 (Λ (dyadicBox R k κ))))
    (hJ_void : ∀ k, ∀ S ⊆ J k,
      Tendsto (fun n ↦ (P n).real {ω | (ξ n ω : Measure (Fin d → ℝ))
          (⋃ κ ∈ S, dyadicBox R k κ) = 0})
        atTop (𝓝 (Real.exp (-Λ.real (⋃ κ ∈ S, dyadicBox R k κ))))) :
    Tendsto (fun n ↦ ∫ ω, Real.exp (-∫ x, f x ∂(ξ n ω : Measure (Fin d → ℝ))) ∂(P n)) atTop
      (𝓝 (Real.exp (-∫ x, (1 - Real.exp (-f x)) ∂Λ))) := by
  classical
  have hDc : IsCompact (closure D) :=
    (isCompact_closure_halfOpenIocBox (fun _ ↦ -R) (fun _ ↦ R)).of_isClosed_subset isClosed_closure
      (closure_mono hDsub)
  have hΛD_fin : Λ D < ∞ := (measure_mono subset_closure).trans_lt hDc.measure_lt_top
  have hMf : ∃ M_f : ℝ, 1 ≤ M_f ∧ ∀ x, f x ≤ M_f := by
    by_cases hne : (tsupport f).Nonempty
    · obtain ⟨M₀, hM₀⟩ := (f.hasCompactSupport.image f.continuous).bddAbove
      refine ⟨max M₀ 1, le_max_right _ _, fun x ↦ ?_⟩
      by_cases hx : x ∈ tsupport f
      · exact (hM₀ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hx]; exact zero_le_one.trans (le_max_right _ _)
    · refine ⟨1, le_rfl, fun x ↦ ?_⟩
      have hx : x ∉ tsupport f := by rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp
      rw [image_eq_zero_of_notMem_tsupport hx]; exact zero_le_one
  obtain ⟨M_f, hM_f_ge1, hM_f⟩ := hMf
  rw [Metric.tendsto_nhds]; intro ε hε
  let η : ℝ := ε / (16 * (Λ.real D + 1)); have hη_pos : 0 < η := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuous_iff.mp
    (CompactlySupportedContinuousMapClass.uniformContinuous f) η hη_pos
  let K_box : Set (Fin d → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-R) R
  have hK_box : IsCompact K_box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := exists_pos_measureReal_lt_of_isCompact (Λ := Λ) hK_box hη_pos
  have hstep_lim : Tendsto (fun k : ℕ ↦ 2 * R / ((2 ^ k : ℕ) : ℝ)) atTop (𝓝 0) := by
    have heq (k : ℕ) : 2 * R / ((2 ^ k : ℕ) : ℝ) = (2 * R) * (1 / 2 : ℝ) ^ k := by
      push_cast; simp [div_eq_mul_inv]
    simp_rw [heq]; simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).const_mul (2 * R)
  have hdiff_ev : ∀ᶠ k in atTop,
      (M_f + 1) * Λ.real (D \ ⋃ κ ∈ J k, dyadicBox R k κ) < ε / 8 := by
    have hmul := hJ_diff.const_mul (M_f + 1); rw [mul_zero] at hmul
    exact hmul.eventually (gt_mem_nhds (by positivity))
  obtain ⟨k, hk₁, hk₂, hk_diff⟩ := ((hstep_lim.eventually (gt_mem_nhds hδ₁_pos)).and
    ((hstep_lim.eventually (gt_mem_nhds (by positivity : 0 < δ₂ / 2))).and hdiff_ev)).exists
  let J_in := J k
  let B : (Fin d → Fin (2 ^ k)) → Set (Fin d → ℝ) := dyadicBox R k
  let c := fun κ ↦ f (dyadicGridUpper R k κ)
  let E_out := D \ ⋃ κ ∈ J_in, B κ
  have hB_meas (κ) : MeasurableSet (B κ) := measurableSet_dyadicBox R k κ
  have hB_disj : Pairwise (Disjoint on B) := pairwise_disjoint_dyadicBox hR k
  have hE_meas : MeasurableSet E_out :=
    hDm.diff (Finset.measurableSet_biUnion J_in fun κ _ ↦ hB_meas κ)
  have hE_disj : Disjoint (⋃ κ ∈ J_in, B κ) E_out := disjoint_sdiff_self_right
  have hD_split : (⋃ κ ∈ J_in, B κ) ∪ E_out = D :=
    Set.union_sdiff_cancel (Set.iUnion₂_subset (hJ_sub k))
  have hB_osc (κ) (x : Fin d → ℝ) (hx : x ∈ B κ) : |f x - c κ| ≤ η := by
    have hpt : dyadicGridUpper R k κ ∈ B κ := dyadicGridUpper_mem_dyadicBox hR k κ
    simpa only [Real.dist_eq] using
      (hδ₁ ((dist_lt_of_mem_dyadicBox hR k κ hx hpt).trans hk₁)).le
  have hB_small (κ) : Λ.real (B κ) < η := by
    refine hδ₂ (B κ) (fun x hx i _ ↦ ?_) ((diam_dyadicBox_le hR k κ).trans_lt (by linarith))
    exact Ioc_subset_Icc_self (mem_halfOpenIocBox.mp (dyadicBox_subset_halfOpenIocBox hR k κ hx) i)
  let g : (Fin d → ℝ) → ℝ := fun x ↦ 1 - Real.exp (-f x)
  have hg_nn (x) : 0 ≤ g x := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf x)))
  have hg_int : Integrable g Λ := (by fun_prop : Continuous g).integrable_of_hasCompactSupport
    (f.hasCompactSupport.comp_left (g := fun t : ℝ ↦ 1 - Real.exp (-t)) (by simp))
  let E_Λ : ℝ := ∏ κ ∈ J_in, Real.exp (-Λ.real (B κ) * (1 - Real.exp (-c κ)))
  let P_Λ : ℝ := ∏ κ ∈ J_in, (1 - (1 - Real.exp (-c κ)) * (1 - Real.exp (-Λ.real (B κ))))
  have hL_E_err : |Real.exp (-∫ x, g x ∂Λ) - E_Λ| ≤ η * Λ.real D + Λ.real E_out := by
    rw [hf_eq_Λ]; simpa only [one_mul] using abs_exp_neg_setIntegral_sub_sum_le Λ hDm hΛD_fin
      hB_meas hB_disj (hJ_sub k) hg_int hg_nn
      (fun κ ↦ sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf _)))) hη_pos.le
      (fun κ _ x hx ↦ by
        dsimp only [g]
        rw [show (1 - Real.exp (-f x)) - (1 - Real.exp (-c κ)) =
          -(Real.exp (-f x) - Real.exp (-c κ)) by ring, abs_neg]
        exact (abs_exp_neg_sub_exp_neg_le' (hf x) (hf _)).trans (hB_osc κ x hx))
      (M := 1) (fun x ↦ by dsimp only [g]; linarith [(Real.exp_pos (-f x)).le])
  have hsq_bound : ∑ κ ∈ J_in, Λ.real (B κ) ^ 2 / 2 ≤ η * Λ.real D / 2 := by
    have hsum_le_D : ∑ κ ∈ J_in, Λ.real (B κ) ≤ Λ.real D := by
      rw [← measureReal_biUnion_finset (fun κ₁ _ κ₂ _ hne ↦ hB_disj hne) (fun κ _ ↦ hB_meas κ)
        fun κ hκ ↦ ((measure_mono (hJ_sub k κ hκ)).trans_lt hΛD_fin).ne]
      exact measureReal_mono (Set.iUnion₂_subset (hJ_sub k)) hΛD_fin.ne
    calc ∑ κ ∈ J_in, Λ.real (B κ) ^ 2 / 2
        ≤ ∑ κ ∈ J_in, (η * Λ.real (B κ)) / 2 := Finset.sum_le_sum fun κ _ ↦ by
          have : Λ.real (B κ) ^ 2 ≤ η * Λ.real (B κ) := by
            rw [sq]; exact mul_le_mul_of_nonneg_right (hB_small κ).le measureReal_nonneg
          linarith
      _ = η * (∑ κ ∈ J_in, Λ.real (B κ)) / 2 := by simp_rw [← Finset.sum_div, ← Finset.mul_sum]
      _ ≤ η * Λ.real D / 2 := by nlinarith
  have hP_E_err : |P_Λ - E_Λ| ≤ η * Λ.real D / 2 := by
    refine (abs_prod_sub_prod_le J_in ?_ ?_ ?_ ?_).trans
      ((Finset.sum_le_sum fun κ _ ↦ abs_one_sub_mul_one_sub_exp_sub_exp_le
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf _))))
        (by linarith [(Real.exp_pos (-c κ)).le]) measureReal_nonneg).trans hsq_bound)
    · intro κ _; have h1 : 1 - Real.exp (-c κ) ≤ 1 := by linarith [(Real.exp_pos (-c κ)).le]
      have h2 : 1 - Real.exp (-Λ.real (B κ)) ≤ 1 := by linarith [(Real.exp_pos (-Λ.real (B κ))).le]
      nlinarith [sub_nonneg.mpr
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf (dyadicGridUpper R k κ)))),
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (neg_nonpos.mpr (measureReal_nonneg (μ := Λ) (s := B κ))))]
    · intro κ _
      have hp := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (hf (dyadicGridUpper R k κ))))
      have hq := sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (measureReal_nonneg (μ := Λ) (s := B κ))))
      nlinarith
    · intro κ _; exact (Real.exp_pos _).le
    · intro κ _
      rw [Real.exp_le_one_iff, neg_mul]
      exact neg_nonpos.mpr (mul_nonneg measureReal_nonneg
        (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hf (dyadicGridUpper R k κ))))))
  let Φ (n : ℕ) (ω : Ω n) : ℝ :=
    ∏ κ ∈ J_in, (if (ξ n ω : Measure (Fin d → ℝ)) (B κ) = 0 then (1 : ℝ) else Real.exp (-c κ))
  have hΦ_tendsto : Tendsto (fun n ↦ ∫ ω, Φ n ω ∂(P n)) atTop (𝓝 P_Λ) := by
    have hP_Λ_expand : P_Λ = ∑ S ∈ J_in.powerset,
        ((∏ κ ∈ J_in \ S, Real.exp (-c κ)) * ∏ κ ∈ S, (1 - Real.exp (-c κ))) *
          Real.exp (-Λ.real (⋃ κ ∈ S, B κ)) := by
      have hfac (κ) : (1 - (1 - Real.exp (-c κ)) * (1 - Real.exp (-Λ.real (B κ)))) =
          (1 - Real.exp (-c κ)) * Real.exp (-Λ.real (B κ)) + Real.exp (-c κ) := by ring
      calc P_Λ
          = ∏ κ ∈ J_in, ((1 - Real.exp (-c κ)) * Real.exp (-Λ.real (B κ)) + Real.exp (-c κ)) :=
            Finset.prod_congr rfl fun κ _ ↦ hfac κ
        _ = ∑ S ∈ J_in.powerset, (∏ κ ∈ S, (1 - Real.exp (-c κ)) * Real.exp (-Λ.real (B κ))) *
              (∏ κ ∈ J_in \ S, Real.exp (-c κ)) := Finset.prod_add _ _ J_in
        _ = _ := Finset.sum_congr rfl fun S hS ↦ by
              have hB_fin (κ) (hκ : κ ∈ S) : Λ (B κ) ≠ ∞ :=
                ((measure_mono (hJ_sub k κ (Finset.mem_powerset.mp hS hκ))).trans_lt hΛD_fin).ne
              rw [Finset.prod_mul_distrib, measureReal_biUnion_finset
                (fun κ₁ _ κ₂ _ hne ↦ hB_disj hne) (fun κ _ ↦ hB_meas κ) hB_fin,
                ← Finset.sum_neg_distrib, Real.exp_sum]
              ring
    have hΦ_eq (n : ℕ) : ∫ ω, Φ n ω ∂(P n) = ∑ S ∈ J_in.powerset,
        ((∏ κ ∈ J_in \ S, Real.exp (-c κ)) * ∏ κ ∈ S, (1 - Real.exp (-c κ))) *
          (P n).real {ω | (ξ n ω : Measure (Fin d → ℝ)) (⋃ κ ∈ S, B κ) = 0} :=
      (simpleVoidProd_eq_sum (hξ n) J_in hB_meas hB_disj c (P n)).2
    simp_rw [hΦ_eq]; rw [hP_Λ_expand]
    exact tendsto_finsetSum J_in.powerset fun S hS ↦
      (hJ_void k S (Finset.mem_powerset.mp hS)).const_mul _
  have hD_lim := tendsto_integral_measureReal_of_tendsto_lintegral hξ hDm hDc hΛD_fin htotal
  have hB_lim (κ) (hκ : κ ∈ J_in) := tendsto_integral_measureReal_of_tendsto_lintegral hξ
    (hB_meas κ) (isCompact_closure_dyadicBox R k κ)
    ((measure_mono (hJ_sub k κ hκ)).trans_lt hΛD_fin) (hJ_mean k κ hκ)
  have hE_int_ev : ∀ᶠ n in atTop,
      Integrable (fun ω ↦ (ξ n ω : Measure (Fin d → ℝ)).real E_out) (P n) := by
    filter_upwards [hD_lim.1] with n hn
    exact hn.mono' ((Measure.measurable_coe hE_meas).comp
      (LocallyFiniteMeasure.measurable_toMeasure.comp (hξ n))).ennreal_toReal.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        simp only [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact measureReal_mono Set.sdiff_subset
          ((measure_mono subset_closure).trans_lt hDc.measure_lt_top).ne)
  have hB_int_all : ∀ᶠ n in atTop, ∀ κ ∈ J_in,
      Integrable (fun ω ↦ (ξ n ω : Measure (Fin d → ℝ)).real (B κ)) (P n) :=
    (eventually_all_finset J_in).mpr fun κ hκ ↦ (hB_lim κ hκ).1
  have hE_lim : Tendsto (fun n ↦ ∫ ω, (ξ n ω : Measure (Fin d → ℝ)).real E_out ∂(P n))
      atTop (𝓝 (Λ.real E_out)) := by
    have hΛ_split : Λ.real E_out = Λ.real D - ∑ κ ∈ J_in, Λ.real (B κ) := by
      have h1 : Λ.real D = (∑ κ ∈ J_in, Λ.real (B κ)) + Λ.real E_out := by
        calc Λ.real D = Λ.real ((⋃ κ ∈ J_in, B κ) ∪ E_out) := by rw [hD_split]
          _ = Λ.real (⋃ κ ∈ J_in, B κ) + Λ.real E_out := measureReal_union hE_disj hE_meas
              ((measure_mono (Set.iUnion₂_subset (hJ_sub k))).trans_lt hΛD_fin).ne
              ((measure_mono Set.sdiff_subset).trans_lt hΛD_fin).ne
          _ = _ := by rw [measureReal_biUnion_finset (fun κ₁ _ κ₂ _ hne ↦ hB_disj hne)
              (fun κ _ ↦ hB_meas κ) fun κ hκ ↦ ((measure_mono (hJ_sub k κ hκ)).trans_lt hΛD_fin).ne]
      linarith
    rw [hΛ_split]
    refine (hD_lim.2.sub (tendsto_finsetSum J_in fun κ hκ ↦ (hB_lim κ hκ).2)).congr' ?_
    filter_upwards [hD_lim.1, hB_int_all] with n hnD hnB
    have hE_eq (ω : Ω n) : (ξ n ω : Measure (Fin d → ℝ)).real E_out =
        (ξ n ω : Measure (Fin d → ℝ)).real D -
          ∑ κ ∈ J_in, (ξ n ω : Measure (Fin d → ℝ)).real (B κ) := by
      have hD_fin : (ξ n ω : Measure (Fin d → ℝ)) D ≠ ∞ :=
        ((measure_mono subset_closure).trans_lt hDc.measure_lt_top).ne
      have hsplit : (ξ n ω : Measure (Fin d → ℝ)).real D =
          (∑ κ ∈ J_in, (ξ n ω : Measure (Fin d → ℝ)).real (B κ)) +
            (ξ n ω : Measure (Fin d → ℝ)).real E_out := by
        calc (ξ n ω : Measure (Fin d → ℝ)).real D
            = (ξ n ω : Measure (Fin d → ℝ)).real ((⋃ κ ∈ J_in, B κ) ∪ E_out) := by rw [hD_split]
          _ = (ξ n ω : Measure (Fin d → ℝ)).real (⋃ κ ∈ J_in, B κ) +
                (ξ n ω : Measure (Fin d → ℝ)).real E_out := measureReal_union hE_disj hE_meas
                ((measure_mono (Set.iUnion₂_subset (hJ_sub k))).trans_lt hD_fin.lt_top).ne
                ((measure_mono Set.sdiff_subset).trans_lt hD_fin.lt_top).ne
          _ = _ := by rw [measureReal_biUnion_finset (fun κ₁ _ κ₂ _ hne ↦ hB_disj hne)
              (fun κ _ ↦ hB_meas κ) fun κ hκ ↦
                ((measure_mono (hJ_sub k κ hκ)).trans_lt hD_fin.lt_top).ne]
      linarith
    simp_rw [hE_eq]; rw [integral_sub hnD (integrable_finsetSum J_in hnB),
      integral_finsetSum J_in hnB]
  let errExpr (n : ℕ) : ℝ := η * ∫ ω, (ξ n ω : Measure (Fin d → ℝ)).real D ∂(P n) +
    M_f * ∫ ω, (ξ n ω : Measure (Fin d → ℝ)).real E_out ∂(P n) +
    ∑ κ ∈ J_in, (∫ ω, (ξ n ω : Measure (Fin d → ℝ)).real (B κ) ∂(P n) -
      (1 - (P n).real {ω | (ξ n ω : Measure (Fin d → ℝ)) (B κ) = 0}))
  let errLim : ℝ := η * Λ.real D + M_f * Λ.real E_out +
    ∑ κ ∈ J_in, (Λ.real (B κ) - (1 - Real.exp (-Λ.real (B κ))))
  have herr_tendsto : Tendsto errExpr atTop (𝓝 errLim) := by
    refine ((hD_lim.2.const_mul η).add (hE_lim.const_mul M_f)).add
      (tendsto_finsetSum J_in fun κ hκ ↦ (hB_lim κ hκ).2.sub (tendsto_const_nhds.sub ?_))
    simpa [B, Set.biUnion_singleton] using hJ_void k {κ} (Finset.singleton_subset_iff.mpr hκ)
  have hηD : η * Λ.real D < ε / 16 := by
    dsimp only [η]; have hden : 0 < Λ.real D + 1 := by
      linarith [measureReal_nonneg (μ := Λ) (s := D)]
    have hlt : Λ.real D < Λ.real D + 1 := lt_add_one _
    calc (ε / (16 * (Λ.real D + 1))) * Λ.real D
        < (ε / (16 * (Λ.real D + 1))) * (Λ.real D + 1) := by gcongr
      _ = ε / 16 := by field_simp
  have herr_lim_bound : errLim < ε / 4 := by
    have hsum_void : ∑ κ ∈ J_in, (Λ.real (B κ) - (1 - Real.exp (-Λ.real (B κ)))) ≤
        η * Λ.real D / 2 := (Finset.sum_le_sum fun κ _ ↦ by
      linarith [exp_neg_le_one_sub_add_sq_div_two
        (measureReal_nonneg (μ := Λ) (s := B κ))]).trans hsq_bound
    have hME : M_f * Λ.real E_out < ε / 8 :=
      (by nlinarith [measureReal_nonneg (μ := Λ) (s := E_out)] :
        M_f * Λ.real E_out ≤ (M_f + 1) * Λ.real E_out).trans_lt hk_diff
    linarith
  have hbound_ev : ∀ᶠ n in atTop,
      |∫ ω, Real.exp (-∫ x, f x ∂(ξ n ω : Measure (Fin d → ℝ))) ∂(P n) -
        ∫ ω, Φ n ω ∂(P n)| ≤ errExpr n := by
    filter_upwards [hD_lim.1, hE_int_ev, hB_int_all] with n hnD hnE hnB
    exact abs_integral_exp_neg_sub_simpleVoidProd_le (hξ n) (hint n) hf hR k hDm hDc
      (hf_eq_ξ n) (hJ_sub k) hη_pos.le hM_f (fun κ _ x hx ↦ hB_osc κ x hx) hnD hnE hnB
  filter_upwards [hbound_ev, herr_tendsto.eventually (gt_mem_nhds herr_lim_bound),
    Metric.tendsto_nhds.mp hΦ_tendsto (ε / 8) (by positivity)] with n hn_bound hn_err hn_Φ
  rw [Real.dist_eq] at hn_Φ ⊢
  have hE_lt : Λ.real E_out < ε / 8 :=
    (le_mul_of_one_le_left measureReal_nonneg (by linarith)).trans_lt hk_diff
  have h1 : |∫ ω, Real.exp (-∫ x, f x ∂(ξ n ω : Measure (Fin d → ℝ))) ∂(P n) -
      ∫ ω, Φ n ω ∂(P n)| < ε / 4 := hn_bound.trans_lt hn_err
  have htri1 := abs_sub_le (∫ ω, Real.exp (-∫ x, f x ∂(ξ n ω : Measure (Fin d → ℝ))) ∂(P n))
    (∫ ω, Φ n ω ∂(P n)) (Real.exp (-∫ x, g x ∂Λ))
  have htri2 := abs_sub_le (∫ ω, Φ n ω ∂(P n)) P_Λ (Real.exp (-∫ x, g x ∂Λ))
  have htri3 := abs_sub_le P_Λ E_Λ (Real.exp (-∫ x, g x ∂Λ))
  rw [abs_sub_comm E_Λ (Real.exp (-∫ x, g x ∂Λ))] at htri3
  linarith

/-- **Kallenberg's simple point-process vague convergence theorem** on `Fin d → ℝ`: if random
locally finite measures `ξ n` are almost surely integer-valued on half-open boxes, their mean
measures on half-open boxes converge to those of a diffuse locally finite measure `Λ`, and their
void probabilities on finite unions of half-open boxes converge to `exp (-Λ.real (⋃ j, B j))`, then
the laws of `ξ n` converge vaguely to `Λ.poissonLocallyFiniteLaw`. -/
theorem tendsto_poissonLocallyFiniteLaw_of_tendsto_box_mean_and_void
    {d : ℕ} {Λ : Measure (Fin d → ℝ)} [IsLocallyFiniteMeasure Λ] [NullSingletonClass Λ]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ξ : (n : ℕ) → Ω n → LocallyFiniteMeasure (Fin d → ℝ)} (hξ : ∀ n, Measurable (ξ n))
    (hint : ∀ n, ∀ᵐ ω ∂(P n), IsIntValuedOnBoxes (ξ n ω : Measure (Fin d → ℝ)))
    (hmean : ∀ a b : Fin d → ℝ, (∀ i, a i < b i) →
      Tendsto (fun n ↦ ∫⁻ ω, (ξ n ω : Measure (Fin d → ℝ)) (halfOpenIocBox a b) ∂(P n))
        atTop (𝓝 (Λ (halfOpenIocBox a b))))
    (hvoid : ∀ (r : ℕ) (a b : Fin r → Fin d → ℝ), (∀ j i, a j i < b j i) →
      Tendsto (fun n ↦ (P n).real {ω | (ξ n ω : Measure (Fin d → ℝ))
          (⋃ j, halfOpenIocBox (a j) (b j)) = 0})
        atTop (𝓝 (Real.exp (-Λ.real (⋃ j, halfOpenIocBox (a j) (b j)))))) :
    Tendsto
      (fun n ↦ (ProbabilityMeasure.map ⟨P n, inferInstance⟩ (ξ n) :
        ProbabilityMeasure (LocallyFiniteMeasure (Fin d → ℝ))))
      atTop (𝓝 Λ.poissonLocallyFiniteLaw) := by
  classical
  have hlim_eq : Λ.poissonLocallyFiniteLaw = ProbabilityMeasure.map ⟨(Λ.poissonLocallyFiniteLaw :
        Measure (LocallyFiniteMeasure (Fin d → ℝ))), inferInstance⟩ id :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id.symm
  rw [hlim_eq]
  refine (tendsto_probabilityMeasure_map_iff_forall_laplace_compactlySupported
    hξ measurable_id).mpr fun f hf ↦ ?_
  simp only [id_eq, Measure.integral_exp_neg_poissonLocallyFiniteLaw Λ hf]
  obtain ⟨R, hR, hf_sub_D⟩ := isBounded_subset_halfOpenIocBox f.hasCompactSupport.isBounded
  let D : Set (Fin d → ℝ) := halfOpenIocBox (fun _ ↦ -R) (fun _ ↦ R)
  refine tendsto_laplace_of_grid_approx hξ hint f hf hR (measurableSet_halfOpenIocBox _ _)
    Subset.rfl ?_ (fun n ↦ ae_of_all _ fun ω ↦ ?_) (hmean _ _ fun _ ↦ by linarith)
    (fun _ ↦ Finset.univ)
    (fun k κ _ ↦ dyadicBox_subset_halfOpenIocBox hR k κ)
    ?_ (fun k κ _ ↦ by
      rw [dyadicBox_def]
      exact hmean _ _ (dyadicGridLower_lt_dyadicGridUpper hR k κ))
    (fun k S _ ↦ ?_)
  · refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    simp [image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hf_sub_D hm)]
  · exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hf_sub_D hm)).symm
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
    have hunion : (⋃ κ ∈ (Finset.univ : Finset (Fin d → Fin (2 ^ k))), dyadicBox R k κ) = D := by
      simp only [Finset.mem_univ, Set.iUnion_true]
      exact iUnion_dyadicBox hR k
    dsimp only; rw [hunion, sdiff_self, measureReal_empty]
  · let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
    let a : Fin S.card → Fin d → ℝ := fun j ↦ dyadicGridLower R k (e j).val
    let b : Fin S.card → Fin d → ℝ := fun j ↦ dyadicGridUpper R k (e j).val
    have hunion : (⋃ j, halfOpenIocBox (a j) (b j)) = ⋃ κ ∈ S, dyadicBox R k κ := by
      ext x; simp only [Set.mem_iUnion, exists_prop]; constructor
      · rintro ⟨j, hj⟩; exact ⟨(e j).val, (e j).property, by rw [dyadicBox_def]; exact hj⟩
      · rintro ⟨κ, hκS, hκ⟩
        refine ⟨e.symm ⟨κ, hκS⟩, ?_⟩
        rw [dyadicBox_def] at hκ
        simpa [a, b] using hκ
    simpa only [hunion] using hvoid S.card a b fun j i ↦
      dyadicGridLower_lt_dyadicGridUpper hR k (e j).val i

/-- **Restricted-domain Kallenberg simple point-process vague convergence theorem**: if random
locally finite measures `ξ n` and a diffuse locally finite measure `Λ` are supported on a bounded
measurable set `C ⊆ Fin d → ℝ` with `Λ (frontier C) = 0`, `ξ n` are a.s. integer-valued on boxes,
expected masses on `C` and on boxes `⊆ C` converge to those of `Λ`, and void probabilities on
finite unions of boxes `⊆ C` converge to `exp (-Λ.real (⋃ j, B j))`, then the laws of `ξ n`
converge vaguely to `Λ.poissonLocallyFiniteLaw`. -/
theorem tendsto_poissonLocallyFiniteLaw_of_tendsto_box_mean_and_void_on
    {d : ℕ} {C : Set (Fin d → ℝ)} (hCb : Bornology.IsBounded C) (hCm : MeasurableSet C)
    {Λ : Measure (Fin d → ℝ)} [IsLocallyFiniteMeasure Λ] [NullSingletonClass Λ]
    (hΛsupp : Λ Cᶜ = 0) (hΛfrontier : Λ (frontier C) = 0)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {ξ : (n : ℕ) → Ω n → LocallyFiniteMeasure (Fin d → ℝ)} (hξ : ∀ n, Measurable (ξ n))
    (hsupp : ∀ n, ∀ᵐ ω ∂(P n), (ξ n ω : Measure (Fin d → ℝ)) Cᶜ = 0)
    (hint : ∀ n, ∀ᵐ ω ∂(P n), IsIntValuedOnBoxes (ξ n ω : Measure (Fin d → ℝ)))
    (htotal : Tendsto (fun n ↦ ∫⁻ ω, (ξ n ω : Measure (Fin d → ℝ)) C ∂(P n))
      atTop (𝓝 (Λ C)))
    (hmean : ∀ a b : Fin d → ℝ, (∀ i, a i < b i) → halfOpenIocBox a b ⊆ C →
      Tendsto (fun n ↦ ∫⁻ ω, (ξ n ω : Measure (Fin d → ℝ)) (halfOpenIocBox a b) ∂(P n))
        atTop (𝓝 (Λ (halfOpenIocBox a b))))
    (hvoid : ∀ (r : ℕ) (a b : Fin r → Fin d → ℝ), (∀ j i, a j i < b j i) →
      (∀ j, halfOpenIocBox (a j) (b j) ⊆ C) →
      Tendsto (fun n ↦ (P n).real {ω | (ξ n ω : Measure (Fin d → ℝ))
          (⋃ j, halfOpenIocBox (a j) (b j)) = 0})
        atTop (𝓝 (Real.exp (-Λ.real (⋃ j, halfOpenIocBox (a j) (b j)))))) :
    Tendsto
      (fun n ↦ (ProbabilityMeasure.map ⟨P n, inferInstance⟩ (ξ n) :
        ProbabilityMeasure (LocallyFiniteMeasure (Fin d → ℝ))))
      atTop (𝓝 Λ.poissonLocallyFiniteLaw) := by
  classical
  have hlim_eq : Λ.poissonLocallyFiniteLaw = ProbabilityMeasure.map ⟨(Λ.poissonLocallyFiniteLaw :
        Measure (LocallyFiniteMeasure (Fin d → ℝ))), inferInstance⟩ id :=
    ProbabilityMeasure.toMeasure_injective Measure.map_id.symm
  rw [hlim_eq]
  refine (tendsto_probabilityMeasure_map_iff_forall_laplace_compactlySupported
    hξ measurable_id).mpr fun f hf ↦ ?_
  simp only [id_eq, Measure.integral_exp_neg_poissonLocallyFiniteLaw Λ hf]
  obtain ⟨R, hR, hCsub⟩ := isBounded_subset_halfOpenIocBox hCb
  have hΛ_rest : Λ.restrict C = Λ := Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hΛsupp)
  refine tendsto_laplace_of_grid_approx hξ hint f hf hR hCm hCsub
    (by conv_lhs => rw [← hΛ_rest])
    (fun n ↦ (hsupp n).mono fun ω hω ↦ by
      have hrest : (ξ n ω : Measure (Fin d → ℝ)).restrict C = (ξ n ω : Measure (Fin d → ℝ)) :=
        Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hω)
      conv_lhs => rw [← hrest])
    htotal (dyadicInnerIndex C R)
    (fun k _ hκ ↦ dyadicBox_subset_of_mem_dyadicInnerIndex hκ)
    (tendsto_measureReal_diff_dyadicInnerUnion hCm hΛfrontier hR hCsub)
    (fun k κ hκ ↦ by
      rw [dyadicBox_def]
      exact hmean _ _ (dyadicGridLower_lt_dyadicGridUpper hR k κ)
        (by rw [← dyadicBox_def]; exact dyadicBox_subset_of_mem_dyadicInnerIndex hκ))
    (fun k S hS ↦ ?_)
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
  let a : Fin S.card → Fin d → ℝ := fun j ↦ dyadicGridLower R k (e j).val
  let b : Fin S.card → Fin d → ℝ := fun j ↦ dyadicGridUpper R k (e j).val
  have hunion : (⋃ j, halfOpenIocBox (a j) (b j)) = ⋃ κ ∈ S, dyadicBox R k κ := by
    ext x; simp only [Set.mem_iUnion, exists_prop]; constructor
    · rintro ⟨j, hj⟩; exact ⟨(e j).val, (e j).property, by rw [dyadicBox_def]; exact hj⟩
    · rintro ⟨κ, hκS, hκ⟩
      refine ⟨e.symm ⟨κ, hκS⟩, ?_⟩
      rw [dyadicBox_def] at hκ
      simpa [a, b] using hκ
  simpa only [hunion] using hvoid S.card a b
    (fun j i ↦ dyadicGridLower_lt_dyadicGridUpper hR k (e j).val i)
    (fun j ↦ by
      rw [← dyadicBox_def]
      exact dyadicBox_subset_of_mem_dyadicInnerIndex (hS (e j).property))

end GridLaplace

/-! ### Active non-vacuity witness: Bernoulli grid point process -/

section Witness

private lemma tendsto_riemannSum_halfOpenIocBox_unit (g : C_c(Fin 1 → ℝ, ℝ)) :
    Tendsto (fun n : ℕ ↦ (1 / ((n + 1 : ℕ) : ℝ)) *
        ∑ k : Fin (n + 1), g (fun _ ↦ ((k : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 (∫ x, g x ∂((volume : Measure (Fin 1 → ℝ)).restrict
        (halfOpenIocBox (fun _ ↦ 0) (fun _ ↦ 1))))) := by
  let g₁ : ℝ → ℝ := fun t ↦ g (fun _ ↦ t)
  have hg₁_cont : Continuous g₁ := g.continuous.comp (continuous_pi fun _ ↦ continuous_id)
  have hvol_eq : ∫ x, g x ∂((volume : Measure (Fin 1 → ℝ)).restrict
      (halfOpenIocBox (fun _ ↦ 0) (fun _ ↦ 1))) = ∫ t in (0 : ℝ)..1, g₁ t := by
    let e := MeasurableEquiv.funUnique (Fin 1) ℝ
    have hmp : MeasurePreserving e.symm (volume : Measure ℝ) (volume : Measure (Fin 1 → ℝ)) :=
      (volume_preserving_funUnique (Fin 1) ℝ).symm
    have hpre : e.symm ⁻¹' (halfOpenIocBox (fun _ ↦ 0) (fun _ ↦ 1)) = Set.Ioc (0 : ℝ) 1 := by
      ext t; simp [e]
    rw [← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding (g := g) _, hpre,
      intervalIntegral.integral_of_le zero_le_one]; rfl
  rw [hvol_eq, Metric.tendsto_nhds]; intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg₁_cont.continuousOn) (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hstep_lt : 1 / ((n + 1 : ℕ) : ℝ) < δ :=
    (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hn 1)).trans_lt hN
  let pt (j : ℕ) : ℝ := (j : ℝ) / ((n + 1 : ℕ) : ℝ)
  have hsum_int :
      ∑ k ∈ Finset.range (n + 1), ∫ t in pt k..pt (k + 1), g₁ t = ∫ t in (0 : ℝ)..1, g₁ t := by
    have h0 : pt 0 = 0 := by simp [pt]
    have h1 : pt (n + 1) = 1 := by dsimp only [pt]; exact div_self hn_pos.ne'
    rw [← h0, ← h1]
    exact intervalIntegral.sum_integral_adjacent_intervals
      fun k _ ↦ hg₁_cont.intervalIntegrable _ _
  have hsum_pt : (1 / ((n + 1 : ℕ) : ℝ)) *
        ∑ k : Fin (n + 1), g (fun _ ↦ ((k : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) =
      ∑ k ∈ Finset.range (n + 1), ∫ _ in pt k..pt (k + 1), g₁ (pt (k + 1)) := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]; simp only [pt, g₁]; push_cast; ring
  rw [Real.dist_eq, hsum_pt, ← hsum_int, ← Finset.sum_sub_distrib]
  have hpiece (k : ℕ) (hk : k ∈ Finset.range (n + 1)) :
      |∫ t in pt k..pt (k + 1), (g₁ (pt (k + 1)) - g₁ t)| ≤
        (ε / 2) * (1 / ((n + 1 : ℕ) : ℝ)) := by
    have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpt_le : pt k ≤ pt (k + 1) := by dsimp only [pt]; gcongr; exact Nat.le_succ k
    have hgap : pt (k + 1) - pt k = 1 / ((n + 1 : ℕ) : ℝ) := by dsimp only [pt]; push_cast; ring
    have hle : ∀ t ∈ Set.uIoc (pt k) (pt (k + 1)), ‖g₁ (pt (k + 1)) - g₁ t‖ ≤ ε / 2 := by
      intro t ht; rw [Set.uIoc_of_le hpt_le] at ht
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(show (0 : ℝ) ≤ pt k by dsimp [pt]; positivity).trans ht.1.le,
          ht.2.trans ((div_le_one hn_pos).mpr (by exact_mod_cast Nat.succ_le_succ hkle))⟩
      have hkIcc : pt (k + 1) ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [pt]; positivity,
        (div_le_one hn_pos).mpr (by exact_mod_cast Nat.succ_le_succ hkle)⟩
      have hdist : dist (pt (k + 1)) t < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.2)]
        have : pt (k + 1) - t ≤ pt (k + 1) - pt k := by linarith [ht.1]
        linarith
      simpa only [Real.norm_eq_abs, Real.dist_eq] using (hδ (pt (k + 1)) hkIcc t htIcc hdist).le
    calc |∫ t in pt k..pt (k + 1), (g₁ (pt (k + 1)) - g₁ t)|
        ≤ (ε / 2) * |pt (k + 1) - pt k| := by
          simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hle
      _ = (ε / 2) * (1 / ((n + 1 : ℕ) : ℝ)) := by rw [hgap, abs_of_pos (by positivity)]
  calc |∑ k ∈ Finset.range (n + 1), ((∫ _ in pt k..pt (k + 1), g₁ (pt (k + 1))) -
          ∫ t in pt k..pt (k + 1), g₁ t)|
      ≤ ∑ k ∈ Finset.range (n + 1), |(∫ _ in pt k..pt (k + 1), g₁ (pt (k + 1))) -
          ∫ t in pt k..pt (k + 1), g₁ t| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ Finset.range (n + 1), |∫ t in pt k..pt (k + 1), (g₁ (pt (k + 1)) - g₁ t)| :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
            (hg₁_cont.intervalIntegrable _ _)]
    _ ≤ ∑ _k ∈ Finset.range (n + 1), (ε / 2) * (1 / ((n + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun k hk ↦ hpiece k hk
    _ = ε / 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hn_pos.ne']
    _ < ε := by linarith

private lemma tendsto_gridCard_div_unit {m : ℕ} (a b : Fin m → Fin 1 → ℝ) :
    let C₀ : Set (Fin 1 → ℝ) := halfOpenIocBox (fun _ ↦ 0) (fun _ ↦ 1)
    let Λ₀ : Measure (Fin 1 → ℝ) := (volume : Measure (Fin 1 → ℝ)).restrict C₀
    let pt (n : ℕ) (k : Fin (n + 1)) : Fin 1 → ℝ := fun _ ↦ ((k : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)
    Tendsto (fun n ↦ ((@Finset.filter _ (fun k : Fin (n + 1) ↦
        pt n k ∈ ⋃ j, halfOpenIocBox (a j) (b j)) (Classical.decPred _) Finset.univ).card : ℝ) /
        ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 (Λ₀.real (⋃ j, halfOpenIocBox (a j) (b j)))) := by
  classical
  intro C₀ Λ₀ pt
  let ν : ℕ → LocallyFiniteMeasure (Fin 1 → ℝ) := fun n ↦
    (1 / ((n + 1 : ℕ) : ℝ≥0)) • ∑ k : Fin (n + 1), LocallyFiniteMeasure.dirac (pt n k)
  have hν_lim : Tendsto ν atTop (𝓝 (Measure.toLocallyFiniteMeasure (Fin 1 → ℝ) Λ₀)) := by
    rw [LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto]; intro g
    rw [Measure.toMeasure_toLocallyFiniteMeasure]
    have hν_eq (n : ℕ) : ∫ x, g x ∂(ν n : Measure (Fin 1 → ℝ)) =
        (1 / ((n + 1 : ℕ) : ℝ)) * ∑ k : Fin (n + 1), g (pt n k) := by
      have hmeas_sum : (ν n : Measure (Fin 1 → ℝ)) =
          ((1 / ((n + 1 : ℕ) : ℝ≥0)) : ℝ≥0) • ∑ k : Fin (n + 1), Measure.dirac (pt n k) := by
        simp [ν]
      rw [hmeas_sum, integral_smul_nnreal_measure,
        integral_finsetSum_measure (fun k _ ↦ g.integrable), NNReal.smul_def, smul_eq_mul]
      simp
    simp_rw [hν_eq]; exact tendsto_riemannSum_halfOpenIocBox_unit g
  let U : Set (Fin 1 → ℝ) := ⋃ j, halfOpenIocBox (a j) (b j)
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion fun j ↦ measurableSet_halfOpenIocBox _ _
  have hU_comp : IsCompact (closure U) := by
    have hunion_eq : U = ⋃ j ∈ (Finset.univ : Finset (Fin m)), halfOpenIocBox (a j) (b j) := by
      simp [U]
    have hcl_comp : IsCompact (⋃ j : Fin m, closure (halfOpenIocBox (a j) (b j))) :=
      isCompact_iUnion fun j ↦ isCompact_closure_halfOpenIocBox (a j) (b j)
    refine hcl_comp.of_isClosed_subset isClosed_closure
      (hcl_comp.isClosed.closure_subset_iff.mpr ?_)
    rw [hunion_eq]; exact Set.iUnion₂_subset fun j _ ↦
      subset_closure.trans (Set.subset_iUnion (fun i ↦ closure (halfOpenIocBox (a i) (b i))) j)
  have hU_fr : (Measure.toLocallyFiniteMeasure (Fin 1 → ℝ) Λ₀ : Measure (Fin 1 → ℝ))
      (frontier U) = 0 := by
    rw [Measure.toMeasure_toLocallyFiniteMeasure]
    have hunion_eq : U = ⋃ j ∈ (Finset.univ : Finset (Fin m)), halfOpenIocBox (a j) (b j) := by
      simp [U]
    have hfr_sub : frontier U ⊆ ⋃ j, frontier (halfOpenIocBox (a j) (b j)) := by
      intro x ⟨hxcl, hxint⟩
      rw [hunion_eq, Finset.closure_biUnion] at hxcl
      obtain ⟨j, _, hj⟩ := Set.mem_iUnion₂.mp hxcl
      exact Set.mem_iUnion.mpr ⟨j, hj, fun h ↦ hxint (interior_mono (Set.subset_iUnion _ j) h)⟩
    refine measure_mono_null hfr_sub (measure_iUnion_null fun j ↦ ?_)
    let B := halfOpenIocBox (a j) (b j)
    have hsub_pt : frontier B ⊆ {fun _ ↦ a j 0, fun _ ↦ b j 0} := by
      intro x ⟨hxcl, hxint⟩
      have hcl_sub : closure B ⊆ Set.univ.pi fun i ↦ Set.Icc (a j i) (b j i) :=
        (isClosed_set_pi fun _ _ ↦ isClosed_Icc).closure_subset_iff.mpr fun y hy i _ ↦
          Ioc_subset_Icc_self (mem_halfOpenIocBox.mp hy i)
      have hint_sup : (Set.univ.pi fun i : Fin 1 ↦ Set.Ioo (a j i) (b j i)) ⊆ interior B :=
        interior_maximal (fun y hy ↦ mem_halfOpenIocBox.mpr fun i ↦
          Ioo_subset_Ioc_self (hy i (mem_univ i))) (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo)
      have hxIcc := hcl_sub hxcl 0 (mem_univ 0)
      have hxnotIoo : ¬ (a j 0 < x 0 ∧ x 0 < b j 0) := fun hlt ↦
        hxint (hint_sup fun i _ ↦ by rw [Fin.eq_zero i]; exact hlt)
      rcases eq_or_lt_of_le hxIcc.1 with hleft | hleft
      · left; ext i; rw [Fin.eq_zero i, ← hleft]
      · right; ext i; rw [Fin.eq_zero i]
        exact le_antisymm hxIcc.2 (not_lt.mp fun hlt ↦ hxnotIoo ⟨hleft, hlt⟩)
    exact measure_mono_null hsub_pt (((Set.finite_singleton _).insert _).measure_zero Λ₀)
  have hport := LocallyFiniteMeasure.tendsto_measureReal_of_null_frontier hν_lim hU_meas hU_comp
    hU_fr
  rw [Measure.toMeasure_toLocallyFiniteMeasure] at hport
  refine hport.congr fun n ↦ ?_
  have hmeas_sum : (ν n : Measure (Fin 1 → ℝ)) =
      ((1 / ((n + 1 : ℕ) : ℝ≥0)) : ℝ≥0) • ∑ k : Fin (n + 1), Measure.dirac (pt n k) := by
    simp [ν]
  rw [Measure.real, hmeas_sum, Measure.coe_nnreal_smul_apply, ← Measure.sum_fintype,
    Measure.sum_apply _ hU_meas, tsum_fintype]
  have hsum_cast : (∑ k : Fin (n + 1), Measure.dirac (pt n k) U).toReal =
      ((@Finset.filter _ (fun k : Fin (n + 1) ↦ pt n k ∈ U) (Classical.decPred _)
        Finset.univ).card : ℝ) := by
    rw [ENNReal.toReal_sum fun k _ ↦ by
        by_cases hk : pt n k ∈ U <;> simp [Measure.dirac_apply' _ hU_meas, hk],
      Finset.card_eq_sum_ones, Finset.sum_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by
      by_cases hk : pt n k ∈ U <;> simp [Measure.dirac_apply' _ hU_meas, hk]
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_div, NNReal.coe_one,
    NNReal.coe_natCast, hsum_cast, U]; ring

/-- Active non-vacuity witness on `Fin 1 → ℝ`: independent Bernoulli point occurrences on uniform
grid points `{((k + 1 : ℝ) / (n + 1 : ℝ))}` with occurrence probability `min (r / (n + 1)) 1`
converge vaguely in law to `(r • volume.restrict (halfOpenIocBox 0 1)).poissonLocallyFiniteLaw`.
-/
theorem tendsto_bernoulliGrid_poissonLocallyFiniteLaw (r : ℝ≥0) :
    let C₀ : Set (Fin 1 → ℝ) := halfOpenIocBox (fun _ ↦ 0) (fun _ ↦ 1)
    let p : ℕ → unitInterval :=
      fun n ↦ Set.projIcc 0 1 zero_le_one ((r : ℝ) / ((n + 1 : ℕ) : ℝ))
    let P : (n : ℕ) → Measure (Fin (n + 1) → Bool) :=
      fun n ↦ Measure.pi fun _ : Fin (n + 1) ↦ bernoulliMeasure true false (p n)
    let ξ : (n : ℕ) → (Fin (n + 1) → Bool) → LocallyFiniteMeasure (Fin 1 → ℝ) :=
      fun n ω ↦ ∑ k : Fin (n + 1),
        if ω k then LocallyFiniteMeasure.dirac (fun _ ↦ ((k : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)) else 0
    Tendsto
      (fun n ↦ (ProbabilityMeasure.map ⟨P n, inferInstance⟩ (ξ n) :
        ProbabilityMeasure (LocallyFiniteMeasure (Fin 1 → ℝ))))
      atTop (𝓝 ((r • (volume : Measure (Fin 1 → ℝ)).restrict C₀).poissonLocallyFiniteLaw)) := by
  classical
  intro C₀ p P ξ
  let Λ₀ : Measure (Fin 1 → ℝ) := (volume : Measure (Fin 1 → ℝ)).restrict C₀
  let Λ : Measure (Fin 1 → ℝ) := r • Λ₀
  have hΛ₀_fin : IsFiniteMeasure Λ₀ :=
    ⟨by dsimp only [Λ₀]; rw [Measure.restrict_apply_univ]
        exact (measure_mono subset_closure).trans_lt
          (isCompact_closure_halfOpenIocBox _ _).measure_lt_top⟩
  have hΛ_fin : IsFiniteMeasure Λ := ⟨by
    dsimp only [Λ]; rw [Measure.coe_nnreal_smul_apply]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩
  have hΛ_null : NullSingletonClass Λ := ⟨fun x ↦ by
    simp [Λ, Λ₀, Measure.restrict_apply (measurableSet_singleton x),
      measure_mono_null Set.inter_subset_left (measure_singleton x)]⟩
  let pt (n : ℕ) (k : Fin (n + 1)) : Fin 1 → ℝ := fun _ ↦ ((k : ℝ) + 1) / ((n + 1 : ℕ) : ℝ)
  have hp_lim : Tendsto (fun n ↦ (p n : ℝ)) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (r : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
      have hbase := (tendsto_const_nhds (x := (r : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
      simpa only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv, one_mul, mul_zero] using hbase
    obtain ⟨N, hN⟩ := exists_nat_gt (r : ℝ)
    refine hdiv.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hle1 : (r : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one (by positivity : (0 : ℝ) < (n + 1 : ℕ))).mpr
        (hN.le.trans (by exact_mod_cast hn.trans (Nat.le_succ n)))
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨by positivity, hle1⟩).symm
  have hp_mul_lim : Tendsto (fun n ↦ ((n + 1 : ℕ) : ℝ) * (p n : ℝ)) atTop (𝓝 (r : ℝ)) := by
    obtain ⟨N, hN⟩ := exists_nat_gt (r : ℝ)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hle1 : (r : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr (hN.le.trans (by exact_mod_cast hn.trans (Nat.le_succ n)))
    have hval : (p n : ℝ) = (r : ℝ) / ((n + 1 : ℕ) : ℝ) :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨by positivity, hle1⟩)
    dsimp only; rw [hval, mul_div_cancel₀ _ hn_pos.ne']
  change Tendsto (fun n ↦ (ProbabilityMeasure.map ⟨P n, inferInstance⟩ (ξ n) :
      ProbabilityMeasure (LocallyFiniteMeasure (Fin 1 → ℝ)))) atTop (𝓝 Λ.poissonLocallyFiniteLaw)
  refine tendsto_poissonLocallyFiniteLaw_of_tendsto_box_mean_and_void (Λ := Λ) (P := P) (ξ := ξ)
    (fun _ ↦ Measurable.of_discrete) ?_ ?_ ?_
  · intro n; refine ae_of_all _ fun ω ↦ ?_
    have heq : (ξ n ω : Measure (Fin 1 → ℝ)) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ ω k = true), Measure.dirac (pt n k) := by
      simp only [ξ, LocallyFiniteMeasure.toMeasure_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ ↦ by cases h : ω k <;> simp [pt]
    rw [heq]; exact isIntValuedOnBoxes_sum_dirac _ _
  · intro a b _
    let B := halfOpenIocBox a b
    let S (n : ℕ) := @Finset.filter _ (fun k : Fin (n + 1) ↦ pt n k ∈ B) (Classical.decPred _)
      Finset.univ
    have heval (n : ℕ) (ω : Fin (n + 1) → Bool) :
        (ξ n ω : Measure (Fin 1 → ℝ)) B = ∑ k ∈ S n, if ω k = true then (1 : ℝ≥0∞) else 0 := by
      have hsum : (ξ n ω : Measure (Fin 1 → ℝ)) =
          Measure.sum fun k : Fin (n + 1) ↦
            if ω k = true then Measure.dirac (pt n k) else 0 := by
        rw [Measure.sum_fintype]
        simp only [ξ, LocallyFiniteMeasure.toMeasure_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by cases h : ω k <;> simp [pt]
      rw [hsum, Measure.sum_apply _ (measurableSet_halfOpenIocBox a b), tsum_fintype]
      simp only [S, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hω : ω k <;> by_cases hk : pt n k ∈ B
      · simp [hω, hk, Measure.dirac_apply' _ (measurableSet_halfOpenIocBox a b), B]
      · simp [hω, hk, Measure.dirac_apply' _ (measurableSet_halfOpenIocBox a b), B]
      · simp [hω, hk]
      · simp [hω, hk]
    have hlint (n : ℕ) :
        ∫⁻ ω, (ξ n ω : Measure (Fin 1 → ℝ)) B ∂(P n) =
          ((S n).card : ℝ≥0∞) * (unitInterval.toNNReal (p n) : ℝ≥0∞) := by
      simp_rw [heval n]; rw [lintegral_finsetSum _ fun _ _ ↦ Measurable.of_discrete]
      have hterm (k : Fin (n + 1)) :
          ∫⁻ ω, (if ω k = true then (1 : ℝ≥0∞) else 0) ∂(P n) =
            (unitInterval.toNNReal (p n) : ℝ≥0∞) := by
        have hind : (fun ω : Fin (n + 1) → Bool ↦ if ω k = true then (1 : ℝ≥0∞) else 0) =
            ({ω : Fin (n + 1) → Bool | ω k = true}).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
          ext ω; by_cases h : ω k = true <;> simp [h]
        rw [hind, lintegral_indicator_const MeasurableSet.of_discrete, one_mul]
        have hset : {ω : Fin (n + 1) → Bool | ω k = true} =
            (↑({k} : Finset (Fin (n + 1))) : Set (Fin (n + 1))).pi (fun _ ↦ {true}) := by
          ext ω; simp
        rw [hset]; dsimp only [P]; rw [Measure.pi_pi_finset]
        simp
      simp_rw [hterm, Finset.sum_const, nsmul_eq_mul]
    change Tendsto (fun n ↦ ∫⁻ ω, (ξ n ω : Measure (Fin 1 → ℝ)) B ∂(P n)) atTop (𝓝 (Λ B))
    simp_rw [hlint]
    have hreal_lim : Tendsto (fun n ↦ ((S n).card : ℝ) * (p n : ℝ)) atTop (𝓝 (Λ.real B)) := by
      have heq (n : ℕ) : ((S n).card : ℝ) * (p n : ℝ) =
          (((S n).card : ℝ) / ((n + 1 : ℕ) : ℝ)) * (((n + 1 : ℕ) : ℝ) * (p n : ℝ)) := by
        have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        field_simp [hn_pos.ne']
      simp_rw [heq]
      have hU_eq : (⋃ _j : Fin 1, halfOpenIocBox a b) = B := Set.iUnion_const B
      have hS_eq (n : ℕ) :
          (@Finset.filter _ (fun k : Fin (n + 1) ↦ pt n k ∈ ⋃ _j : Fin 1, halfOpenIocBox a b)
            (Classical.decPred _) Finset.univ) = S n := by
        simp [S, hU_eq]
      have hlim_eq : ((r : ℝ) * Λ₀.real (⋃ _j : Fin 1, halfOpenIocBox a b)) = Λ.real B := by
        rw [hU_eq, Measure.real, Measure.real,
          show Λ B = (r : ℝ≥0∞) * Λ₀ B from Measure.coe_nnreal_smul_apply r Λ₀ B,
          ENNReal.toReal_mul, ENNReal.coe_toReal]
      rw [← hlim_eq]
      exact (hp_mul_lim.mul (tendsto_gridCard_div_unit (fun _ : Fin 1 ↦ a) (fun _ ↦ b))).congr
        fun n ↦ by rw [hS_eq n]; ring
    have heq_enn (n : ℕ) :
        ((S n).card : ℝ≥0∞) * (unitInterval.toNNReal (p n) : ℝ≥0∞) =
          ENNReal.ofReal (((S n).card : ℝ) * (p n : ℝ)) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ← unitInterval.coe_toNNReal (p n), ENNReal.ofReal_coe_nnreal]
    simp_rw [heq_enn]
    rw [← ENNReal.ofReal_toReal (measure_ne_top Λ B), ← Measure.real]
    exact (ENNReal.continuous_ofReal.tendsto (Λ.real B)).comp hreal_lim
  · intro m a b _
    let U := ⋃ j : Fin m, halfOpenIocBox (a j) (b j)
    let S (n : ℕ) := @Finset.filter _ (fun k : Fin (n + 1) ↦ pt n k ∈ U) (Classical.decPred _)
      Finset.univ
    have hU_meas : MeasurableSet U := MeasurableSet.iUnion fun j ↦ measurableSet_halfOpenIocBox _ _
    have hvoid_set (n : ℕ) : {ω | (ξ n ω : Measure (Fin 1 → ℝ)) U = 0} =
        ((S n : Set (Fin (n + 1)))).pi (fun _ ↦ {false}) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, S, Finset.mem_filter,
        Finset.mem_univ, true_and, Set.mem_singleton_iff]
      have heval : (ξ n ω : Measure (Fin 1 → ℝ)) U =
          ∑ k : Fin (n + 1), if ω k = true ∧ pt n k ∈ U then (1 : ℝ≥0∞) else 0 := by
        have hsum : (ξ n ω : Measure (Fin 1 → ℝ)) =
            Measure.sum fun k : Fin (n + 1) ↦
              if ω k = true then Measure.dirac (pt n k) else 0 := by
          rw [Measure.sum_fintype]
          simp only [ξ, LocallyFiniteMeasure.toMeasure_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by cases h : ω k <;> simp [pt]
        rw [hsum, Measure.sum_apply _ hU_meas, tsum_fintype]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hω : ω k <;> by_cases hk : pt n k ∈ U <;>
          simp [hω, hk, Measure.dirac_apply' _ hU_meas]
      rw [heval, Finset.sum_eq_zero_iff]; constructor
      · intro h k hk
        have h0 := h k (Finset.mem_univ k)
        cases hω : ω k <;> simp_all
      · intro h k _; by_cases hk : pt n k ∈ U
        · simp [h k hk]
        · simp [hk]
    have hprob (n : ℕ) : (P n).real {ω | (ξ n ω : Measure (Fin 1 → ℝ)) U = 0} =
        (1 - (p n : ℝ)) ^ (S n).card := by
      rw [hvoid_set n, Measure.real]; dsimp only [P]
      rw [Measure.pi_pi_finset, ENNReal.toReal_prod]
      simp
    change Tendsto (fun n ↦ (P n).real {ω | (ξ n ω : Measure (Fin 1 → ℝ)) U = 0})
      atTop (𝓝 (Real.exp (-Λ.real U)))
    simp_rw [hprob]
    rcases eq_or_ne r 0 with rfl | hr_pos
    · have hp0 (n : ℕ) : (p n : ℝ) = 0 := by simp [p]
      simp [hp0, Λ]
    · have hr_gt : (0 : ℝ) < r := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hr_pos)
      have hcard_p : Tendsto (fun n : ℕ ↦ ((S n).card : ℝ) * (p n : ℝ)) atTop
          (𝓝 ((r : ℝ) * Λ₀.real U)) := by
        have heq (n : ℕ) : ((S n).card : ℝ) * (p n : ℝ) =
            ((n + 1 : ℕ) : ℝ) * (p n : ℝ) * (((S n).card : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
          have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
          field_simp [hn_pos.ne']
        simp_rw [heq]
        exact hp_mul_lim.mul (tendsto_gridCard_div_unit a b)
      have hslope : Tendsto (fun t : ℝ ↦ Real.log (1 - t) / t) (𝓝[≠] 0) (𝓝 (-1)) := by
        have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 :=
          (hasDerivAt_id (0 : ℝ)).const_sub 1
        have hd : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1) 0 := by
          have hcomp := (Real.hasDerivAt_log (by norm_num : (1 : ℝ) - 0 ≠ 0)).comp 0 hsub
          simpa [Function.comp_def] using hcomp
        have hs := hasDerivAt_iff_tendsto_slope.mp hd
        refine hs.congr (fun t ↦ ?_)
        simp [slope_def_field, Real.log_one]
      obtain ⟨N, hN⟩ := exists_nat_gt (2 * (r : ℝ))
      have hp_pos_ev : ∀ᶠ n in atTop, (p n : ℝ) ∈ ({0}ᶜ : Set ℝ) ∧ (p n : ℝ) < 1 / 2 := by
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        have hlt_half : (r : ℝ) / ((n + 1 : ℕ) : ℝ) < 1 / 2 := by
          rw [div_lt_div_iff₀ hn_pos (by norm_num)]
          have : 2 * (r : ℝ) < ((n + 1 : ℕ) : ℝ) :=
            hN.trans_le (by exact_mod_cast hn.trans (Nat.le_succ n))
          linarith
        have hval : (p n : ℝ) = (r : ℝ) / ((n + 1 : ℕ) : ℝ) :=
          congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨by positivity, by linarith⟩)
        rw [hval]; exact ⟨div_ne_zero hr_gt.ne' hn_pos.ne', hlt_half⟩
      have hlog_lim : Tendsto (fun n ↦ ((S n).card : ℝ) * Real.log (1 - (p n : ℝ))) atTop
          (𝓝 (-Λ.real U)) := by
        have hcomp :=
          hslope.comp (tendsto_nhdsWithin_iff.mpr ⟨hp_lim, hp_pos_ev.mono fun _ h ↦ h.1⟩)
        have hprod := hcard_p.mul hcomp
        have hΛ_eq : ((r : ℝ) * Λ₀.real U) * (-1) = -Λ.real U := by
          rw [Measure.real, Measure.real,
            show Λ U = (r : ℝ≥0∞) * Λ₀ U from Measure.coe_nnreal_smul_apply r Λ₀ U,
            ENNReal.toReal_mul, ENNReal.coe_toReal]; ring
        rw [hΛ_eq] at hprod
        exact hprod.congr' (hp_pos_ev.mono fun n ⟨hne0, _⟩ ↦ by
          dsimp only [Function.comp_apply]
          rw [mul_assoc, mul_div_cancel₀ _ hne0])
      exact ((Real.continuous_exp.tendsto _).comp hlog_lim).congr'
        (hp_pos_ev.mono fun n ⟨_, hlt⟩ ↦ by
          dsimp only [Function.comp_apply]
          rw [Real.exp_natCast_mul, Real.exp_log (by linarith)])

end Witness

end ProbabilityTheory
