module

public import PaperLib.Analysis.Polynomial.RecurrenceMontelEnvelope

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Polynomial.RootSum

/-!
# Maximum-Modulus Tie Theorem for Limits of Zeros of Polynomial Recurrences

For an order-$k$ polynomial recurrence sequence $P_n \in \mathbb{C}[X]$ defined by
`Polynomial.linearRecurrenceSeq f init`, this module proves Case~B (the maximum-modulus tie
direction) of the global Beraha--Kahane--Weiss theorem strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* `Polynomial.isLimitOfZeros_of_max_modulus_tie`: under $k \ge 2$, minimality, generic
  separability, and non-proportionality, if at least two distinct characteristic roots of
  $\chi_f(x)$ achieve the maximum modulus at $x \in \mathbb{C}$, then `IsLimitOfZeros
  (linearRecurrenceSeq f init) x`.

## References

* Marilena Jianu, Leonard Daus, Vlad-Florin Dragoi, Valeriu Beiu, *Consecutive k-out-of-n:F
  Systems Have Unbounded Roots*, arXiv:2208.14173 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Polynomial Set
open scoped Polynomial Topology

namespace Polynomial

private lemma infinite_ball_complex_mt (x : ℂ) {r : ℝ} (hr : 0 < r) : (ball x r).Infinite := by
  let ι : ℕ → ℂ := fun n ↦ x + ((r / ((n : ℝ) + 2) : ℝ) : ℂ)
  have hinj : Function.Injective ι := fun m n hmn ↦ by
    have h2 : r / ((m : ℝ) + 2) = r / ((n : ℝ) + 2) :=
      Complex.ofReal_injective (add_left_cancel hmn)
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hdiv : ((n : ℝ) + 2) = ((m : ℝ) + 2) :=
      mul_left_cancel₀ hr.ne' <| by
        calc r * ((n : ℝ) + 2) = r / ((m : ℝ) + 2) * ((m : ℝ) + 2) * ((n : ℝ) + 2) := by
              rw [div_mul_cancel₀ _ hm2.ne']
          _ = r / ((n : ℝ) + 2) * ((n : ℝ) + 2) * ((m : ℝ) + 2) := by
              rw [h2]; ring
          _ = r * ((m : ℝ) + 2) := by rw [div_mul_cancel₀ _ hn2.ne']
    exact_mod_cast add_right_cancel hdiv.symm
  have hmem : range ι ⊆ ball x r := by
    rintro _ ⟨n, rfl⟩
    have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hpos : 0 < r / ((n : ℝ) + 2) := by positivity
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
    exact div_lt_self hr hn2
  exact (infinite_range_of_injective hinj).mono hmem

private lemma extract_zero_free_ball_of_not_isLimitOfZeros_mt {P : ℕ → ℂ[X]} {x : ℂ}
    (hx : ¬ IsLimitOfZeros P x) :
    ∃ (ψ : ℕ → ℕ) (r₀ : ℝ), StrictMono ψ ∧ (∀ m, 1 ≤ ψ m) ∧ 0 < r₀ ∧
      ∀ m, ∀ w ∈ ball x r₀, (P (ψ m)).eval w ≠ 0 := by
  rw [isLimitOfZeros_iff_eventually_exists_isRoot_ball] at hx
  rcases not_forall.mp hx with ⟨r₀, hr₀_not⟩
  rcases not_imp.mp hr₀_not with ⟨hr₀, hnot_ev⟩
  have hfreq : ∃ᶠ n in atTop, ∀ w ∈ ball x r₀, (P n).eval w ≠ 0 :=
    (not_eventually.mp hnot_ev).mono fun _ hn w hw hroot ↦ hn ⟨w, hw, hroot⟩
  obtain ⟨ψ₀, hψ₀_mono, hψ₀_ne⟩ := extraction_of_frequently_atTop hfreq
  let ψ : ℕ → ℕ := fun m ↦ ψ₀ (m + 1)
  have hψ_mono : StrictMono ψ := fun a b hab ↦ hψ₀_mono (Nat.add_lt_add_right hab 1)
  have hψ_ge : ∀ m, 1 ≤ ψ m := fun m ↦ (Nat.le_add_left 1 m).trans (hψ₀_mono.id_le (m + 1))
  exact ⟨ψ, r₀, hψ_mono, hψ_ge, hr₀, fun m w hw ↦ hψ₀_ne (m + 1) w hw⟩

private lemma continuousOn_sum_norm_poly_mt {ι : Type*} (s : Finset ι) (g : ι → ℂ[X])
    (U : Set ℂ) : ContinuousOn (fun w ↦ ∑ i ∈ s, ‖(g i).eval w‖) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    rw [show (fun w ↦ ∑ i ∈ insert a s, ‖(g i).eval w‖) =
        fun w ↦ ‖(g a).eval w‖ + ∑ i ∈ s, ‖(g i).eval w‖ from
      _root_.funext fun _ ↦ Finset.sum_insert ha]
    exact (g a).continuous_aeval.norm.continuousOn.add ih

private lemma analyticOnNhd_coeff_charPoly_mt {k : ℕ} (f : Fin k → ℂ[X]) (i : ℕ) :
    AnalyticOnNhd ℂ (fun w ↦ (linearRecurrenceCharPoly f w).coeff i) Set.univ := by
  rcases lt_trichotomy i k with hik | hik_eq | hki
  · have heq : (fun w ↦ (linearRecurrenceCharPoly f w).coeff i) =
        fun w ↦ -(f ⟨k - 1 - i, by omega⟩).eval w :=
      _root_.funext fun w ↦ coeff_linearRecurrenceCharPoly_of_lt hik f w
    rw [heq]
    exact ((Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr
      (f ⟨k - 1 - i, by omega⟩).differentiable.differentiableOn).neg
  · have heq : (fun w ↦ (linearRecurrenceCharPoly f w).coeff i) = fun _ ↦ (1 : ℂ) := by
      ext w
      have hlc := (monic_linearRecurrenceCharPoly f w).leadingCoeff
      rw [leadingCoeff, natDegree_linearRecurrenceCharPoly] at hlc
      rwa [hik_eq]
    rw [heq]; exact analyticOnNhd_const
  · have heq : (fun w ↦ (linearRecurrenceCharPoly f w).coeff i) = fun _ ↦ (0 : ℂ) := by
      ext w
      refine coeff_eq_zero_of_natDegree_lt ?_
      rwa [natDegree_linearRecurrenceCharPoly]
    rw [heq]; exact analyticOnNhd_const

private lemma analyticOnNhd_fin_sum_mt {ι : Type*} (s : Finset ι) (g : ι → ℂ → ℂ)
    {U : Set ℂ} (hg : ∀ i ∈ s, AnalyticOnNhd ℂ (g i) U) :
    AnalyticOnNhd ℂ (fun x ↦ ∑ i ∈ s, g i x) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticOnNhd_const
  | insert a s ha ih =>
    have hg_eq : (fun x ↦ ∑ i ∈ insert a s, g i x) = fun x ↦ g a x + ∑ i ∈ s, g i x :=
      _root_.funext fun _ ↦ Finset.sum_insert ha
    rw [hg_eq]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma analyticOnNhd_eval_charPoly_comp_mt {k : ℕ} (f : Fin k → ℂ[X])
    {ψ : ℂ → ℂ} {U : Set ℂ} (hψ : AnalyticOnNhd ℂ ψ U) :
    AnalyticOnNhd ℂ (fun w ↦ (linearRecurrenceCharPoly f w).eval (ψ w)) U := by
  have heq : (fun w ↦ (linearRecurrenceCharPoly f w).eval (ψ w)) =
      fun w ↦ ∑ i ∈ Finset.range (k + 1),
        (linearRecurrenceCharPoly f w).coeff i * (ψ w) ^ i := by
    ext w
    exact eval_eq_sum_range' (by rw [natDegree_linearRecurrenceCharPoly]; omega) (ψ w)
  rw [heq]
  refine analyticOnNhd_fin_sum_mt (Finset.range (k + 1)) _ fun i _ ↦ ?_
  exact ((analyticOnNhd_coeff_charPoly_mt f i).mono (Set.subset_univ U)).mul (hψ.pow i)

private lemma analyticOnNhd_divByMonic_coeff_mt {k : ℕ} (f : Fin k → ℂ[X])
    {ψ : ℂ → ℂ} {U : Set ℂ} (hψ : AnalyticOnNhd ℂ ψ U) (m : ℕ) :
    AnalyticOnNhd ℂ
      (fun w ↦ (linearRecurrenceCharPoly f w /ₘ (X - C (ψ w))).coeff m) U := by
  have heq : (fun w ↦ (linearRecurrenceCharPoly f w /ₘ (X - C (ψ w))).coeff m) =
      fun w ↦ ∑ i ∈ Finset.Icc (m + 1) k,
        (ψ w) ^ (i - (m + 1)) * (linearRecurrenceCharPoly f w).coeff i := by
    ext w
    rw [coeff_divByMonic_X_sub_C, natDegree_linearRecurrenceCharPoly]
  rw [heq]
  refine analyticOnNhd_fin_sum_mt (Finset.Icc (m + 1) k) _ fun i _ ↦ ?_
  exact (hψ.pow _).mul ((analyticOnNhd_coeff_charPoly_mt f i).mono (Set.subset_univ U))

private lemma charPoly_root_bound_closedBall {k : ℕ} (_hk : 2 ≤ k) (f : Fin k → ℂ[X]) (x : ℂ) :
    ∃ R_bd : ℝ, 1 ≤ R_bd ∧
      ∀ w ∈ closedBall x 1, ∀ μ : ℂ, (linearRecurrenceCharPoly f w).IsRoot μ → ‖μ‖ ≤ R_bd := by
  obtain ⟨w_bd, -, hw_bd_max⟩ := (isCompact_closedBall x 1).exists_isMaxOn
    (nonempty_closedBall.mpr zero_le_one) (f := fun w ↦ ∑ j : Fin k, ‖(f j).eval w‖)
    (continuousOn_sum_norm_poly_mt Finset.univ f (closedBall x 1))
  let R_bd : ℝ := 1 + ∑ j : Fin k, ‖(f j).eval w_bd‖
  have hRb_ge : 1 ≤ R_bd := by
    have : 0 ≤ ∑ j : Fin k, ‖(f j).eval w_bd‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp [R_bd]; linarith
  refine ⟨R_bd, hRb_ge, fun w hw μ hroot ↦ ?_⟩
  by_cases hμ1 : ‖μ‖ ≤ 1
  · exact hμ1.trans hRb_ge
  · have hμ_gt1 : 1 < ‖μ‖ := lt_of_not_ge hμ1
    have hμ_ge1 : 1 ≤ ‖μ‖ := hμ_gt1.le
    have heq : μ ^ k = ∑ j : Fin k, (f j).eval w * μ ^ (k - 1 - (j : ℕ)) := by
      have hr := IsRoot.def.mp hroot
      rw [linearRecurrenceCharPoly_def, eval_sub, eval_pow, eval_X, eval_finsetSum, sub_eq_zero]
        at hr
      rw [hr]
      exact Finset.sum_congr rfl fun j _ ↦ by simp
    have hpow_pos : 0 < ‖μ‖ ^ (k - 1) := pow_pos (by linarith) _
    have hsum_f : ∑ j : Fin k, ‖(f j).eval w‖ ≤ R_bd := by
      have h2 := (hw_bd_max hw).out; dsimp [R_bd]; linarith
    have hk_eq : (k - 1) + 1 = k := by omega
    have hmul : ‖μ‖ ^ (k - 1) * ‖μ‖ ≤ ‖μ‖ ^ (k - 1) * R_bd := by
      calc ‖μ‖ ^ (k - 1) * ‖μ‖ = ‖μ‖ ^ ((k - 1) + 1) := (pow_succ _ _).symm
        _ = ‖μ ^ k‖ := by rw [hk_eq, norm_pow]
        _ = ‖∑ j : Fin k, (f j).eval w * μ ^ (k - 1 - (j : ℕ))‖ := by rw [heq]
        _ ≤ ∑ j : Fin k, ‖(f j).eval w‖ * ‖μ‖ ^ (k - 1 - (j : ℕ)) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [norm_mul, norm_pow]
        _ ≤ ∑ j : Fin k, ‖(f j).eval w‖ * ‖μ‖ ^ (k - 1) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hμ_ge1 (by omega)) (norm_nonneg _)
        _ = (∑ j : Fin k, ‖(f j).eval w‖) * ‖μ‖ ^ (k - 1) := (Finset.sum_mul _ _ _).symm
        _ ≤ R_bd * ‖μ‖ ^ (k - 1) := mul_le_mul_of_nonneg_right hsum_f hpow_pos.le
        _ = ‖μ‖ ^ (k - 1) * R_bd := mul_comm _ _
    exact (mul_le_mul_iff_right₀ hpow_pos).mp hmul

private lemma charPoly_root_norm_lt_of_near {k : ℕ} (hk : 2 ≤ k) (f : Fin k → ℂ[X]) (x : ℂ)
    {M : ℝ} (hmax_x : ∀ μ : ℂ, (linearRecurrenceCharPoly f x).IsRoot μ → ‖μ‖ ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ w ∈ ball x δ, ∀ μ : ℂ, (linearRecurrenceCharPoly f w).IsRoot μ → ‖μ‖ < M + ε := by
  obtain ⟨R_bd, hRb_ge, hbd⟩ := charPoly_root_bound_closedBall hk f x
  let K_ann : Set ℂ := closedBall (0 : ℂ) R_bd ∩ (ball (0 : ℂ) (M + ε))ᶜ
  by_cases hK_ne : K_ann.Nonempty
  · have hK_cp : IsCompact K_ann :=
      (isCompact_closedBall (0 : ℂ) R_bd).inter_right (isClosed_compl_iff.mpr isOpen_ball)
    have hcont_x : ContinuousOn (fun z : ℂ ↦ ‖(linearRecurrenceCharPoly f x).eval z‖) K_ann :=
      (linearRecurrenceCharPoly f x).continuous_aeval.norm.continuousOn
    obtain ⟨z_min, hz_mem, hz_min⟩ := hK_cp.exists_isMinOn hK_ne hcont_x
    let c₀ : ℝ := ‖(linearRecurrenceCharPoly f x).eval z_min‖
    have hc₀_pos : 0 < c₀ := by
      refine norm_pos_iff.mpr fun h0 ↦ ?_
      have hle_M : ‖z_min‖ ≤ M := hmax_x z_min (IsRoot.def.mpr h0)
      have hnot_ball : z_min ∉ ball (0 : ℂ) (M + ε) := hz_mem.2
      rw [mem_ball, dist_zero_right] at hnot_ball
      linarith
    have hR_pow_pos : 0 < R_bd ^ k := pow_pos (by linarith) k
    have hcont_diff : ContinuousAt (fun w : ℂ ↦ ∑ j : Fin k, ‖(f j).eval w - (f j).eval x‖) x :=
      (continuous_finsetSum Finset.univ fun j _ ↦
        ((f j).continuous_aeval.sub continuous_const).norm).continuousAt
    have hval_x : (∑ j : Fin k, ‖(f j).eval x - (f j).eval x‖) = 0 := by simp
    have hev_small : ∀ᶠ w in 𝓝 x,
        (∑ j : Fin k, ‖(f j).eval w - (f j).eval x‖) < c₀ / R_bd ^ k :=
      hcont_diff.eventually (gt_mem_nhds (show (∑ j : Fin k, ‖(f j).eval x - (f j).eval x‖) <
        c₀ / R_bd ^ k by rw [hval_x]; exact div_pos hc₀_pos hR_pow_pos))
    obtain ⟨δ₀, hδ₀, hball_small⟩ := Metric.eventually_nhds_iff.mp hev_small
    refine ⟨min δ₀ 1, lt_min hδ₀ zero_lt_one, fun w hw μ hroot ↦ ?_⟩
    have hw_1 : w ∈ closedBall x 1 :=
      ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hw)
    have hw_δ₀ : dist w x < δ₀ := (mem_ball.mp hw).trans_le (min_le_left _ _)
    have hμ_bd : ‖μ‖ ≤ R_bd := hbd w hw_1 μ hroot
    by_contra hnot_lt
    have hμ_K : μ ∈ K_ann := by
      refine ⟨mem_closedBall.mpr (by rw [dist_zero_right]; exact hμ_bd), fun hmem ↦ ?_⟩
      rw [mem_ball, dist_zero_right] at hmem
      exact hnot_lt hmem
    have hdiff_le : ‖(linearRecurrenceCharPoly f w).eval μ -
        (linearRecurrenceCharPoly f x).eval μ‖ < c₀ := by
      have hdiff_eq : (linearRecurrenceCharPoly f w).eval μ -
          (linearRecurrenceCharPoly f x).eval μ =
          -∑ j : Fin k, ((f j).eval w - (f j).eval x) * μ ^ (k - 1 - (j : ℕ)) := by
        simp only [linearRecurrenceCharPoly_def, eval_sub, eval_pow, eval_X, eval_finsetSum,
          eval_mul, eval_C]
        rw [← Finset.sum_neg_distrib, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hdiff_eq, norm_neg]
      calc ‖∑ j : Fin k, ((f j).eval w - (f j).eval x) * μ ^ (k - 1 - (j : ℕ))‖
          ≤ ∑ j : Fin k, ‖(f j).eval w - (f j).eval x‖ * ‖μ‖ ^ (k - 1 - (j : ℕ)) := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [norm_mul, norm_pow]
        _ ≤ ∑ j : Fin k, ‖(f j).eval w - (f j).eval x‖ * R_bd ^ k :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
              ((pow_le_pow_left₀ (norm_nonneg _) hμ_bd _).trans
                (pow_le_pow_right₀ hRb_ge (by omega)))
              (norm_nonneg _)
        _ = (∑ j : Fin k, ‖(f j).eval w - (f j).eval x‖) * R_bd ^ k := (Finset.sum_mul _ _ _).symm
        _ < (c₀ / R_bd ^ k) * R_bd ^ k := mul_lt_mul_of_pos_right (hball_small hw_δ₀) hR_pow_pos
        _ = c₀ := div_mul_cancel₀ c₀ hR_pow_pos.ne'
    have hc₀_le : c₀ ≤ ‖(linearRecurrenceCharPoly f x).eval μ‖ := hz_min hμ_K
    have hμ_zero : (linearRecurrenceCharPoly f w).eval μ = 0 := IsRoot.def.mp hroot
    rw [hμ_zero, zero_sub, norm_neg] at hdiff_le
    linarith
  · refine ⟨1, zero_lt_one, fun w hw μ hroot ↦ ?_⟩
    have hμ_bd : ‖μ‖ ≤ R_bd := hbd w (ball_subset_closedBall hw) μ hroot
    by_contra hnot_lt
    exact hK_ne ⟨μ, mem_closedBall.mpr (by rw [dist_zero_right]; exact hμ_bd), fun hmem ↦ by
      rw [mem_ball, dist_zero_right] at hmem; exact hnot_lt hmem⟩

private lemma exists_isRoot_norm_gt_of_near {k : ℕ} (f : Fin k → ℂ[X]) (x μ₀ : ℂ)
    (hroot : (linearRecurrenceCharPoly f x).IsRoot μ₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ w ∈ ball x δ, ∃ μ : ℂ, (linearRecurrenceCharPoly f w).IsRoot μ ∧ ‖μ₀‖ - ε < ‖μ‖ := by
  have hcont : ContinuousAt (fun w ↦ (linearRecurrenceCharPoly f w).eval μ₀) x := by
    have heq : (fun w ↦ (linearRecurrenceCharPoly f w).eval μ₀) =
        fun w ↦ μ₀ ^ k - ∑ j : Fin k, (f j).eval w * μ₀ ^ (k - 1 - (j : ℕ)) := by
      ext w
      simp [linearRecurrenceCharPoly_def, eval_finsetSum]
    rw [heq]
    exact continuousAt_const.sub (continuous_finsetSum Finset.univ fun j _ ↦
      (f j).continuous_aeval.mul continuous_const).continuousAt
  have hev : ∀ᶠ w in 𝓝 x, ‖(linearRecurrenceCharPoly f w).eval μ₀‖ < ε ^ k :=
    hcont.norm.eventually (gt_mem_nhds (show ‖(linearRecurrenceCharPoly f x).eval μ₀‖ < ε ^ k by
      rw [IsRoot.def.mp hroot, norm_zero]; exact pow_pos hε k))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ, hδ, fun w hw ↦ ?_⟩
  obtain ⟨ν, hprod⟩ := PaperLib.Polynomial.exists_splitting_linearRecurrenceCharPoly f w
  have hprod_lt : ∏ j : Fin k, ‖μ₀ - ν j‖ < ε ^ k := by
    have hval := hball (mem_ball.mp hw)
    rw [hprod, eval_prod] at hval
    simpa [norm_prod] using hval
  have hex : ∃ j : Fin k, ‖μ₀ - ν j‖ < ε := by
    by_contra hnot
    push Not at hnot
    have hge : ε ^ k ≤ ∏ j : Fin k, ‖μ₀ - ν j‖ := by
      have hmem : ∀ s : Finset (Fin k), ε ^ s.card ≤ ∏ j ∈ s, ‖μ₀ - ν j‖ := fun s ↦ by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.card_insert_of_notMem ha, pow_succ, Finset.prod_insert ha, mul_comm]
          exact mul_le_mul (hnot a) ih (pow_nonneg hε.le _) (norm_nonneg _)
      simpa using hmem Finset.univ
    linarith
  obtain ⟨j, hj⟩ := hex
  refine ⟨ν j, ?_, ?_⟩
  · rw [IsRoot.def, hprod, eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
  · have htri : ‖μ₀‖ ≤ ‖μ₀ - ν j‖ + ‖ν j‖ := by
      calc ‖μ₀‖ = ‖(μ₀ - ν j) + ν j‖ := by ring_nf
        _ ≤ ‖μ₀ - ν j‖ + ‖ν j‖ := norm_add_le _ _
    linarith

private lemma two_roots_of_prod_eq_and_root {k : ℕ} (lam : Fin k → ℂ)
    {M : ℝ} {i₀ j₀ : Fin k} (hij₀ : i₀ ≠ j₀) (hi₀ : ‖lam i₀‖ = M) (hj₀ : ‖lam j₀‖ = M)
    {h_x : ℂ} (hhx_norm : ‖h_x‖ = M) {Q : ℂ[X]}
    (hprod : ∏ j : Fin k, (X - C (lam j)) = (X - C h_x) * Q) :
    ∃ μ_star : ℂ, Q.IsRoot μ_star ∧ ‖μ_star‖ = M := by
  classical
  by_cases hi : lam i₀ = h_x
  · by_cases hj : lam j₀ = h_x
    · have hQ_ne : Q ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hprod
        have hne : (∏ j : Fin k, (X - C (lam j))) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j _ ↦ X_sub_C_ne_zero (lam j)
        exact hne hprod
      have hroots_lhs : (∏ j : Fin k, (X - C (lam j))).roots = Finset.univ.val.map lam := by
        have hne : (0 : ℂ[X]) ∉ Finset.univ.val.map (fun j : Fin k ↦ X - C (lam j)) := by
          intro h0; obtain ⟨j, _, hj0⟩ := Multiset.mem_map.mp h0
          exact X_sub_C_ne_zero (lam j) hj0
        have hp : (∏ j : Fin k, (X - C (lam j))) =
            (Finset.univ.val.map (fun j : Fin k ↦ X - C (lam j))).prod := by
          simp [Finset.prod_eq_multiset_prod]
        rw [hp, roots_multiset_prod _ hne, Multiset.bind_map]
        simp_rw [roots_X_sub_C]
        exact Multiset.bind_singleton _ _
      have hroots_rhs : ((X - C h_x) * Q).roots = h_x ::ₘ Q.roots := by
        rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero h_x) hQ_ne), roots_X_sub_C]
        simp
      have hcnt : 2 ≤ Multiset.count h_x (h_x ::ₘ Q.roots) := by
        rw [← hroots_rhs, ← hprod, hroots_lhs, Multiset.count_map, ← Finset.filter_val]
        have hsub : {i₀, j₀} ⊆ Finset.univ.filter (fun r : Fin k ↦ h_x = lam r) := by
          intro r hr
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rcases hr with rfl | rfl
          · exact hi.symm
          · exact hj.symm
        calc 2 = ({i₀, j₀} : Finset (Fin k)).card := (Finset.card_pair hij₀).symm
          _ ≤ (Finset.univ.filter fun r : Fin k ↦ h_x = lam r).card := Finset.card_le_card hsub
      rw [Multiset.count_cons_self] at hcnt
      have hmem : h_x ∈ Q.roots := Multiset.count_pos.mp (by omega)
      exact ⟨h_x, (mem_roots hQ_ne).mp hmem, hhx_norm⟩
    · refine ⟨lam j₀, ?_, hj₀⟩
      have hev := congrArg (eval (lam j₀)) hprod
      rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp), eval_mul, eval_sub,
        eval_X, eval_C] at hev
      exact (mul_eq_zero.mp hev.symm).resolve_left (sub_ne_zero.mpr hj)
  · refine ⟨lam i₀, ?_, hi₀⟩
    have hev := congrArg (eval (lam i₀)) hprod
    rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp), eval_mul, eval_sub,
      eval_X, eval_C] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left (sub_ne_zero.mpr hi)

private lemma not_separable_of_mul_X_sub_C_and_isRoot {p Q : ℂ[X]} {a : ℂ}
    (hp : p = (X - C a) * Q) (hQ : Q.IsRoot a) : ¬ p.Separable := by
  intro hsep
  obtain ⟨u, v, huv⟩ := hsep
  have hpa : p.eval a = 0 := by rw [hp, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul]
  have hpda : p.derivative.eval a = 0 := by
    have hder : p.derivative = Q + (X - C a) * Q.derivative := by
      rw [hp, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
    rw [hder, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero,
      IsRoot.def.mp hQ]
  have hev := congrArg (eval a) huv
  simp only [eval_add, eval_mul, hpa, hpda, mul_zero, add_zero, eval_one, zero_ne_one] at hev

private lemma monic_natDegree_divByMonic_X_sub_C {p : ℂ[X]} {a : ℂ} (hp : p.Monic)
    (hr : p.IsRoot a) :
    (p /ₘ (X - C a)).Monic ∧ (p /ₘ (X - C a)).natDegree = p.natDegree - 1 := by
  have hmul : (X - C a) * (p /ₘ (X - C a)) = p := (mul_divByMonic_eq_iff_isRoot).mpr hr
  have hQ0 : p /ₘ (X - C a) ≠ 0 := fun h0 ↦ hp.ne_zero (by rw [← hmul, h0, mul_zero])
  have hlc : (p /ₘ (X - C a)).leadingCoeff = 1 := by
    have h := congrArg leadingCoeff hmul
    rw [leadingCoeff_mul, (monic_X_sub_C a).leadingCoeff, one_mul, hp.leadingCoeff] at h
    exact h
  have hdeg : 1 + (p /ₘ (X - C a)).natDegree = p.natDegree := by
    have h := congrArg natDegree hmul
    rwa [(monic_X_sub_C a).natDegree_mul' hQ0, natDegree_X_sub_C] at h
  exact ⟨hlc, by omega⟩

private lemma multiset_re_eq_one_of_forall_le {r : Multiset ℝ} (hle : ∀ x ∈ r, x ≤ 1)
    (hsum : r.sum = (r.card : ℝ)) : ∀ x ∈ r, x = 1 := by
  induction r using Multiset.induction_on with
  | empty => intro _ hx; simp at hx
  | cons a s ih =>
    intro y hy
    have ha : a ≤ 1 := hle a (Multiset.mem_cons_self _ _)
    have hs_le : s.sum ≤ (s.card : ℝ) := by
      simpa using Multiset.sum_le_card_nsmul s (1 : ℝ)
        fun z hz ↦ hle z (Multiset.mem_cons_of_mem hz)
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one] at hsum
    have ha_eq : a = 1 := by linarith
    have hs_eq : s.sum = (s.card : ℝ) := by linarith
    rcases Multiset.mem_cons.mp hy with rfl | hys
    · exact ha_eq
    · exact ih (fun z hz ↦ hle z (Multiset.mem_cons_of_mem hz)) hs_eq y hys

private lemma sum_multiset_map_mul_conj_re (m : Multiset ℂ) (ζ : ℂ) :
    (m.map fun z ↦ (z * star ζ).re).sum = (m.sum * star ζ).re := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons, ih, ← Complex.add_re, ← add_mul]

private lemma norm_multiset_sum_le_card {m : Multiset ℂ} (hm : ∀ z ∈ m, ‖z‖ ≤ 1) :
    ‖m.sum‖ ≤ (m.card : ℝ) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hm a (Multiset.mem_cons_self _ _)
    have hs := ih fun z hz ↦ hm z (Multiset.mem_cons_of_mem hz)
    simp only [Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    rw [add_comm (s.card : ℝ) 1]
    exact (norm_add_le _ _).trans (add_le_add ha hs)

private lemma eq_of_multiset_norm_le_of_sum_eq {m : Multiset ℂ} {d : ℕ} {ζ : ℂ}
    (hcard : m.card = d) (hnorm : ∀ z ∈ m, ‖z‖ ≤ 1) (hζ : ‖ζ‖ = 1)
    (hsum : m.sum = (d : ℂ) * ζ) : ∀ z ∈ m, z = ζ := by
  have hζ_mul : ζ * star ζ = 1 := by
    have hns : Complex.normSq ζ = 1 := by rw [Complex.normSq_eq_norm_sq, hζ, one_pow]
    simpa [hns] using Complex.mul_conj ζ
  have hm'_le : ∀ r ∈ m.map (fun z ↦ (z * star ζ).re), r ≤ 1 := by
    intro r hr
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hr
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, RCLike.star_def, Complex.norm_conj, hζ, mul_one]
    exact hnorm z hz
  have hm'_sum : (m.map fun z ↦ (z * star ζ).re).sum =
      ((m.map fun z ↦ (z * star ζ).re).card : ℝ) := by
    rw [sum_multiset_map_mul_conj_re, hsum, mul_assoc, hζ_mul, mul_one, Multiset.card_map, hcard]
    simp
  intro z hz
  have hre : (z * star ζ).re = 1 :=
    multiset_re_eq_one_of_forall_le hm'_le hm'_sum _ (Multiset.mem_map_of_mem _ hz)
  have hnorm_w : ‖z * star ζ‖ ≤ 1 := by
    rw [norm_mul, RCLike.star_def, Complex.norm_conj, hζ, mul_one]
    exact hnorm z hz
  have him_sq : (z * star ζ).im ^ 2 ≤ 0 := by
    have hns : Complex.normSq (z * star ζ) ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg (z * star ζ)]
    rw [Complex.normSq_apply, hre] at hns
    linarith
  have him : (z * star ζ).im = 0 := by nlinarith [sq_nonneg (z * star ζ).im]
  have hw1 : z * star ζ = 1 := Complex.ext hre him
  calc z = z * (star ζ * ζ) := by rw [mul_comm (star ζ) ζ, hζ_mul, mul_one]
    _ = (z * star ζ) * ζ := (mul_assoc _ _ _).symm
    _ = ζ := by rw [hw1, one_mul]

private lemma not_separable_of_mul_and_isRoot_deriv {p A B : ℂ[X]} {a : ℂ}
    (hp : p = A * B) (hB : B.eval a = 0) (hBd : B.derivative.eval a = 0) : ¬ p.Separable := by
  intro hsep
  obtain ⟨u, v, huv⟩ := hsep
  have hpa : p.eval a = 0 := by rw [hp, eval_mul, hB, mul_zero]
  have hpda : p.derivative.eval a = 0 := by
    rw [hp, derivative_mul, eval_add, eval_mul, eval_mul, hB, hBd, mul_zero, mul_zero, add_zero]
  have hev := congrArg (eval a) huv
  simp only [eval_add, eval_mul, hpa, hpda, mul_zero, add_zero, eval_one, zero_ne_one] at hev

/-- **Maximum-modulus tie theorem for polynomial recurrences (Case B of Beraha--Kahane--Weiss).**
Let $k \ge 2$ and let $\{P_n\}$ be an order-$k$ polynomial recurrence `linearRecurrenceSeq f init`
satisfying no eventual polynomial recurrence of order $< k$, whose characteristic polynomial
$\chi_f(z)$ is separable at some point, and such that for every unimodular constant $\omega \ne 1$,
cofinitely many $z \in \mathbb{C}$ have $\chi_f(z)$ separable with no pair of nonzero roots $\mu$
and $\omega \mu$. If $\chi_f(x)$ admits a root ordering $\lambda_0, \dots, \lambda_{k-1}$ in which
two distinct indices $i_0 \ne j_0$ tie for the maximum modulus $|\lambda_{i_0}| = |\lambda_{j_0}| =
\max_l |\lambda_l|$, then $x$ is a limit of zeros of $\{P_n\}$. -/
theorem isLimitOfZeros_of_max_modulus_tie {k : ℕ} (hk : 2 ≤ k) (f init : Fin k → ℂ[X])
    (hmin : ∀ m < k, ∀ q : Fin (m + 1) → ℂ[X], (∃ j, q j ≠ 0) → ∀ N : ℕ, ∃ n ≥ N,
      ∑ j : Fin (m + 1), q j * linearRecurrenceSeq f init (n + m - (j : ℕ)) ≠ 0)
    (hsep : ∃ z : ℂ, (linearRecurrenceCharPoly f z).Separable)
    (hnondeg : ∀ ω : ℂ, ‖ω‖ = 1 → ω ≠ 1 → ∃ᶠ z in Filter.cofinite,
      (linearRecurrenceCharPoly f z).Separable ∧
        ∀ μ : ℂ, μ ≠ 0 → (linearRecurrenceCharPoly f z).IsRoot μ →
          ¬ (linearRecurrenceCharPoly f z).IsRoot (ω * μ))
    (x : ℂ) (lam : Fin k → ℂ)
    (hsplit : linearRecurrenceCharPoly f x = ∏ j : Fin k, (X - C (lam j)))
    {i₀ j₀ : Fin k} (hij₀ : i₀ ≠ j₀) (heq₀ : ‖lam i₀‖ = ‖lam j₀‖)
    (hmax₀ : ∀ l : Fin k, ‖lam l‖ ≤ ‖lam i₀‖) :
    IsLimitOfZeros (linearRecurrenceSeq f init) x := by
  classical
  by_contra hnot_lim
  obtain ⟨ψ, r₀, hψ_mono, hψ_ge, hr₀, hzero_free⟩ :=
    extract_zero_free_ball_of_not_isLimitOfZeros_mt hnot_lim
  let M : ℝ := ‖lam i₀‖
  rcases eq_or_lt_of_le (norm_nonneg (lam i₀)) with hM0 | hM_pos
  · have hM_zero : M = 0 := hM0.symm
    have hlam0 : ∀ l : Fin k, lam l = 0 := fun l ↦
      norm_eq_zero.mp (le_antisymm ((hmax₀ l).trans_eq hM_zero) (norm_nonneg _))
    have hchar_X : linearRecurrenceCharPoly f x = X ^ k := by
      rw [hsplit]
      simp [hlam0]
    have hf0 : ∀ j : Fin k, (f j).eval x = 0 := fun j ↦ by
      have hj : (j : ℕ) < k := j.isLt
      have hm : k - 1 - (j : ℕ) < k := by omega
      have hcoeff := coeff_linearRecurrenceCharPoly_of_lt hm f x
      rw [hchar_X, coeff_X_pow] at hcoeff
      have hne : k - 1 - (j : ℕ) ≠ k := by omega
      simp only [hne, ↓reduceIte] at hcoeff
      have hidx : (⟨k - 1 - (k - 1 - (j : ℕ)), by omega⟩ : Fin k) = j := by ext; simp; omega
      rw [hidx] at hcoeff
      exact neg_eq_zero.mp hcoeff.symm
    have hk_le : k ≤ ψ k := hψ_mono.id_le k
    have heval0 : (linearRecurrenceSeq f init (ψ k)).eval x = 0 := by
      rw [linearRecurrenceSeq_of_le f init hk_le, eval_finsetSum]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [eval_mul, hf0 j, zero_mul]
    exact hzero_free k x (mem_ball_self hr₀) heval0
  · let r₁ : ℝ := r₀ / 2
    have hr₁ : 0 < r₁ := half_pos hr₀
    have hr₁_lt : r₁ < r₀ := half_lt_self hr₀
    obtain ⟨G, φ, g, _, hG_pow, hφ_mono, hg_diff, hg_conv⟩ :=
      PaperLib.Polynomial.exists_montel_root_limit_of_zero_free f init x hr₁ hψ_ge
        fun m w hw ↦ hzero_free m w (ball_subset_ball hr₁_lt.le hw)
    have hg_an : AnalyticOnNhd ℂ g (ball x r₁) := hg_diff.analyticOnNhd isOpen_ball
    have hcof := cofinite_separable_linearRecurrenceCharPoly (by omega : 1 ≤ k) f hsep
    have hbad_fin : {w : ℂ | ¬ (linearRecurrenceCharPoly f w).Separable}.Finite :=
      Filter.eventually_cofinite.mp hcof
    let F_other : Finset ℂ := hbad_fin.toFinset.erase x
    have hr₂_ex : ∃ r₂ : ℝ, 0 < r₂ ∧ r₂ ≤ r₁ ∧
        ∀ w ∈ ball x r₂, w ≠ x → (linearRecurrenceCharPoly f w).Separable := by
      by_cases hne : F_other.Nonempty
      · let dmin : ℝ := (F_other.image fun y ↦ dist y x).min' (hne.image _)
        have hdmin_pos : 0 < dmin := by
          rw [Finset.lt_min'_iff]
          intro d hd
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
          exact dist_pos.mpr (Finset.ne_of_mem_erase hy)
        refine ⟨min r₁ dmin, lt_min hr₁ hdmin_pos, min_le_left _ _, fun w hw hwx ↦ ?_⟩
        by_contra hnot_sep
        have hmem_F : w ∈ F_other :=
          Finset.mem_erase.mpr ⟨hwx, hbad_fin.mem_toFinset.mpr hnot_sep⟩
        have hle : dmin ≤ dist w x := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem_F)
        have hlt : dist w x < dmin := (mem_ball.mp hw).trans_le (min_le_right _ _)
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨r₁, hr₁, le_rfl, fun w _ hwx ↦ ?_⟩
        by_contra hnot_sep
        have hmem_F : w ∈ F_other :=
          Finset.mem_erase.mpr ⟨hwx, hbad_fin.mem_toFinset.mpr hnot_sep⟩
        rw [hne] at hmem_F
        exact Finset.notMem_empty _ hmem_F
    obtain ⟨r₂, hr₂, hr₂_le, hr₂_sep⟩ := hr₂_ex
    have hmax_x : ∀ μ : ℂ, (linearRecurrenceCharPoly f x).IsRoot μ → ‖μ‖ ≤ M := fun μ hμ ↦ by
      rw [IsRoot.def, hsplit, eval_prod, Finset.prod_eq_zero_iff] at hμ
      obtain ⟨j, _, hj⟩ := hμ
      rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
      rw [hj]; exact hmax₀ j
    have hg_sep_norm : ∀ w ∈ ball x r₂, w ≠ x →
        (∀ μ : ℂ, (linearRecurrenceCharPoly f w).IsRoot μ → ‖μ‖ ≤ ‖g w‖) ∧
        (∃ μ : ℂ, (linearRecurrenceCharPoly f w).IsRoot μ ∧ ‖μ‖ = ‖g w‖) := fun w hw hwx ↦ by
      have hw₁ : w ∈ ball x r₁ := ball_subset_ball hr₂_le hw
      obtain ⟨δ, μ, hδ, -, -, hμ_root, hprod_w, hg_eq⟩ :=
        PaperLib.Polynomial.norm_eq_sup_charRoot_of_zero_free hk f init hmin hnondeg hψ_mono
          hφ_mono hG_pow hg_diff hg_conv hw₁ (hr₂_sep w hw hwx)
      have hw_loc : w ∈ ball w δ := mem_ball_self hδ
      have hgw_eq := hg_eq w hw_loc
      let huniv : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      constructor
      · intro r hr_root
        rw [IsRoot.def, hprod_w w hw_loc, eval_prod, Finset.prod_eq_zero_iff] at hr_root
        obtain ⟨j, -, hj⟩ := hr_root
        rw [eval_sub, eval_X, eval_C, sub_eq_zero] at hj
        rw [hj, hgw_eq]
        exact Finset.le_sup' (fun l ↦ ‖μ l w‖) (Finset.mem_univ j)
      · obtain ⟨j, -, hj_max⟩ := Finset.exists_max_image Finset.univ (fun l ↦ ‖μ l w‖) huniv
        refine ⟨μ j w, hμ_root w hw_loc j, ?_⟩
        rw [hgw_eq]
        exact (le_antisymm ((Finset.sup'_le_iff huniv _).mpr fun l hl ↦ hj_max l hl)
          (Finset.le_sup' (fun l ↦ ‖μ l w‖) (Finset.mem_univ j))).symm
    have hgx_norm : ‖g x‖ = M := by
      by_contra hne
      let ε : ℝ := |‖g x‖ - M| / 2
      have hε : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
      have hcont_g : ContinuousAt (fun w ↦ ‖g w‖) x :=
        (hg_diff.continuousOn.norm).continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr₁))
      obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.mp
        ((tendsto_nhds.mp hcont_g ε hε))
      obtain ⟨δ₂, hδ₂, hball₂⟩ := charPoly_root_norm_lt_of_near hk f x hmax_x hε
      have hi₀_root : (linearRecurrenceCharPoly f x).IsRoot (lam i₀) := by
        rw [IsRoot.def, hsplit, eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp)
      obtain ⟨δ₃, hδ₃, hball₃⟩ := exists_isRoot_norm_gt_of_near f x (lam i₀) hi₀_root hε
      let δ : ℝ := min r₂ (min δ₁ (min δ₂ δ₃)) / 2
      have hδ_pos : 0 < δ := half_pos (lt_min hr₂ (lt_min hδ₁ (lt_min hδ₂ hδ₃)))
      let w : ℂ := x + (δ : ℂ)
      have hdist_w : dist w x = δ := by
        rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      have hw_r₂ : w ∈ ball x r₂ := mem_ball.mpr (by
        rw [hdist_w]; exact (half_lt_self (lt_min hr₂ (lt_min hδ₁ (lt_min hδ₂ hδ₃)))).trans_le
          (min_le_left _ _))
      have hw_ne : w ≠ x := fun h ↦ hδ_pos.ne' (by rw [← hdist_w, h, dist_self])
      have hw_δ₁ : dist w x < δ₁ := by
        rw [hdist_w]; exact (half_lt_self (lt_min hr₂ (lt_min hδ₁ (lt_min hδ₂ hδ₃)))).trans_le
          ((min_le_right _ _).trans (min_le_left _ _))
      have hw_δ₂ : w ∈ ball x δ₂ := mem_ball.mpr (by
        rw [hdist_w]; exact (half_lt_self (lt_min hr₂ (lt_min hδ₁ (lt_min hδ₂ hδ₃)))).trans_le
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      have hw_δ₃ : w ∈ ball x δ₃ := mem_ball.mpr (by
        rw [hdist_w]; exact (half_lt_self (lt_min hr₂ (lt_min hδ₁ (lt_min hδ₂ hδ₃)))).trans_le
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      obtain ⟨hgw_le, μ_ex, hμ_ex_root, hμ_ex_norm⟩ := hg_sep_norm w hw_r₂ hw_ne
      have hgw_lt : ‖g w‖ < M + ε := by rw [← hμ_ex_norm]; exact hball₂ w hw_δ₂ μ_ex hμ_ex_root
      obtain ⟨μ_gt, hμ_gt_root, hμ_gt_norm⟩ := hball₃ w hw_δ₃
      have hgw_gt : M - ε < ‖g w‖ := hμ_gt_norm.trans_le (hgw_le μ_gt hμ_gt_root)
      have hgw_near : dist ‖g w‖ ‖g x‖ < ε := hball₁ hw_δ₁
      rw [Real.dist_eq] at hgw_near
      have hdiff_lt : |‖g x‖ - M| < 2 * ε := by
        have h1 : ‖g x‖ - M = (‖g x‖ - ‖g w‖) + (‖g w‖ - M) := by ring
        rw [h1]
        have h2 : |‖g x‖ - ‖g w‖| < ε := by rwa [abs_sub_comm]
        have h3 : |‖g w‖ - M| < ε := abs_lt.mpr ⟨by linarith, by linarith⟩
        calc |‖g x‖ - ‖g w‖ + (‖g w‖ - M)|
            ≤ |‖g x‖ - ‖g w‖| + |‖g w‖ - M| := abs_add_le _ _
          _ < ε + ε := add_lt_add h2 h3
          _ = 2 * ε := by ring
      dsimp [ε] at hdiff_lt; linarith
    have hev_g_ne : ∀ᶠ w in 𝓝 x, w ∈ ball x r₂ ∧ g w ≠ 0 :=
      Eventually.and (isOpen_ball.mem_nhds (mem_ball_self hr₂))
        ((hg_an x (mem_ball_self hr₁)).continuousAt.eventually_ne
          (norm_pos_iff.mp (by rw [hgx_norm]; exact hM_pos)))
    obtain ⟨r₃, hr₃, hball_r₃⟩ := Metric.eventually_nhds_iff.mp hev_g_ne
    have hr₃_r₂ : ∀ w ∈ ball x r₃, w ∈ ball x r₂ := fun w hw ↦ (hball_r₃ (mem_ball.mp hw)).1
    have hg_ne₃ : ∀ w ∈ ball x r₃, g w ≠ 0 := fun w hw ↦ (hball_r₃ (mem_ball.mp hw)).2
    have hg_an₃ : AnalyticOnNhd ℂ g (ball x r₃) := fun w hw ↦
      hg_an w (ball_subset_ball hr₂_le (hr₃_r₂ w hw))
    let w₁ : ℂ := x + ((r₃ / 2 : ℝ) : ℂ)
    have hw₁_dist : dist w₁ x = r₃ / 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hr₃).le]
    have hw₁_r₃ : w₁ ∈ ball x r₃ := by rw [mem_ball, hw₁_dist]; exact half_lt_self hr₃
    have hw₁_ne : w₁ ≠ x := fun h ↦ (half_pos hr₃).ne' (by rw [← hw₁_dist, h, dist_self])
    have hw₁_r₂ : w₁ ∈ ball x r₂ := hr₃_r₂ w₁ hw₁_r₃
    obtain ⟨hw₁_le, μ₀, hμ₀_root, hμ₀_norm⟩ := hg_sep_norm w₁ hw₁_r₂ hw₁_ne
    have hμ₀_der : (linearRecurrenceCharPoly f w₁).derivative.eval μ₀ ≠ 0 := by
      obtain ⟨u, v, huv⟩ := hr₂_sep w₁ hw₁_r₂ hw₁_ne
      intro hd0
      have hev := congrArg (eval μ₀) huv
      simp only [eval_add, eval_mul, IsRoot.def.mp hμ₀_root, hd0, mul_zero, add_zero, eval_one,
        zero_ne_one] at hev
    obtain ⟨μ, hμ_an_ev, hμ_val, hμ_root_ev, -⟩ :=
      exists_analytic_isRoot_of_deriv_ne_zero f w₁ μ₀ hμ₀_root hμ₀_der
    have hev_w₁ : ∀ᶠ w in 𝓝 w₁, w ∈ ball x r₃ ∧ w ≠ x ∧ AnalyticAt ℂ μ w ∧
        (linearRecurrenceCharPoly f w).IsRoot (μ w) :=
      Eventually.and (isOpen_ball.mem_nhds hw₁_r₃)
        (Eventually.and (isOpen_ne.mem_nhds hw₁_ne) (hμ_an_ev.and hμ_root_ev))
    obtain ⟨r₄, hr₄, hball_r₄⟩ := Metric.eventually_nhds_iff.mp hev_w₁
    let q : ℂ → ℂ := fun w ↦ μ w / g w
    have hq_diff : DifferentiableOn ℂ q (ball w₁ r₄) :=
      DifferentiableOn.div
        (fun w hw ↦ (hball_r₄ (mem_ball.mp hw)).2.2.1.differentiableAt.differentiableWithinAt)
        (hg_an₃.differentiableOn.mono fun w hw ↦ (hball_r₄ (mem_ball.mp hw)).1)
        fun w hw ↦ hg_ne₃ w (hball_r₄ (mem_ball.mp hw)).1
    have hq_w₁_norm : ‖q w₁‖ = 1 := by
      have hg1 : g w₁ ≠ 0 := hg_ne₃ w₁ hw₁_r₃
      rw [norm_div, hμ_val, hμ₀_norm, div_self (norm_ne_zero_iff.mpr hg1)]
    have hq_max : IsMaxOn (norm ∘ q) (ball w₁ r₄) w₁ := fun w hw ↦ by
      have hw' := hball_r₄ (mem_ball.mp hw)
      have hle := (hg_sep_norm w (hr₃_r₂ w hw'.1) hw'.2.1).1 (μ w) hw'.2.2.2
      change ‖q w‖ ≤ ‖q w₁‖
      rw [hq_w₁_norm, norm_div, div_le_one (norm_pos_iff.mpr (hg_ne₃ w hw'.1))]
      exact hle
    have hq_const : EqOn q (Function.const ℂ (q w₁)) (ball w₁ r₄) :=
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball w₁ r₄).isPreconnected
        isOpen_ball hq_diff (mem_ball_self hr₄) hq_max
    let c₁ : ℂ := q w₁
    let h : ℂ → ℂ := fun w ↦ c₁ * g w
    have hc₁_norm : ‖c₁‖ = 1 := hq_w₁_norm
    have hh_an : AnalyticOnNhd ℂ h (ball x r₃) := fun w hw ↦ analyticAt_const.mul (hg_an₃ w hw)
    have hh_norm : ∀ w ∈ ball x r₃, ‖h w‖ = ‖g w‖ := fun w _ ↦ by
      dsimp [h]; rw [norm_mul, hc₁_norm, one_mul]
    have hh_ne : ∀ w ∈ ball x r₃, h w ≠ 0 := fun w hw ↦
      norm_pos_iff.mp (by rw [hh_norm w hw]; exact norm_pos_iff.mpr (hg_ne₃ w hw))
    have hh_root : ∀ w ∈ ball x r₃, (linearRecurrenceCharPoly f w).IsRoot (h w) := by
      have hE_ev : (fun w ↦ (linearRecurrenceCharPoly f w).eval (h w)) =ᶠ[𝓝 w₁] 0 :=
        Eventually.mp (ball_mem_nhds w₁ hr₄) (Eventually.of_forall fun w hw ↦ by
          have hw' := hball_r₄ (mem_ball.mp hw)
          have hhw : h w = μ w := by
            have hqw : μ w / g w = c₁ := hq_const hw
            dsimp [h]; rw [← hqw, div_mul_cancel₀ _ (hg_ne₃ w hw'.1)]
          simpa [hhw] using IsRoot.def.mp hw'.2.2.2)
      exact fun w hw ↦
        AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (analyticOnNhd_eval_charPoly_comp_mt f hh_an)
          (convex_ball x r₃).isPreconnected hw₁_r₃ hE_ev hw
    let Q : ℂ → ℂ[X] := fun w ↦ linearRecurrenceCharPoly f w /ₘ (X - C (h w))
    have hprod_Q : ∀ w ∈ ball x r₃, (X - C (h w)) * Q w = linearRecurrenceCharPoly f w :=
      fun w hw ↦ (mul_divByMonic_eq_iff_isRoot).mpr (hh_root w hw)
    have hQ_md : ∀ w ∈ ball x r₃, (Q w).Monic ∧ (Q w).natDegree = k - 1 := fun w hw ↦ by
      have hmd := monic_natDegree_divByMonic_X_sub_C (monic_linearRecurrenceCharPoly f w)
        (hh_root w hw)
      rwa [natDegree_linearRecurrenceCharPoly] at hmd
    let c : ℂ → Fin (k - 1) → ℂ := fun w m ↦ (Q w).coeff (m : ℕ) / (h w) ^ (k - 1 - (m : ℕ))
    have hc_an : AnalyticAt ℂ c x := AnalyticAt.pi fun m ↦
      (analyticOnNhd_divByMonic_coeff_mt f hh_an (m : ℕ) x (mem_ball_self hr₃)).div
        ((hh_an x (mem_ball_self hr₃)).pow _)
        (pow_ne_zero _ (hh_ne x (mem_ball_self hr₃)))
    let R : ℂ → ℂ[X] := fun w ↦ TauCeti.Polynomial.monicOfCoeff (c w)
    have hR_comp : ∀ w ∈ ball x r₃, (Q w).comp (C (h w) * X) = C ((h w) ^ (k - 1)) * R w := by
      intro w hw
      refine Polynomial.funext fun ζ ↦ ?_
      have hQw : Q w = TauCeti.Polynomial.monicOfCoeff (fun m : Fin (k - 1) ↦ (Q w).coeff m) :=
        (TauCeti.Polynomial.monicOfCoeff_coeff (hQ_md w hw).1 (hQ_md w hw).2).symm
      rw [eval_comp, eval_mul, eval_C, eval_X, eval_mul, eval_C]
      conv_lhs => rw [hQw, TauCeti.Polynomial.eval_monicOfCoeff]
      conv_rhs => dsimp [R]; rw [TauCeti.Polynomial.eval_monicOfCoeff]
      rw [mul_pow, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm_le : (m : ℕ) ≤ k - 1 := m.isLt.le
      have hpow_ne : (h w) ^ (k - 1 - (m : ℕ)) ≠ 0 := pow_ne_zero _ (hh_ne w hw)
      have hpow_eq : (h w) ^ (k - 1) = (h w) ^ (m : ℕ) * (h w) ^ (k - 1 - (m : ℕ)) := by
        rw [← pow_add, Nat.add_sub_cancel' hm_le]
      dsimp [c]
      rw [mul_pow]
      calc (Q w).coeff (m : ℕ) * ((h w) ^ (m : ℕ) * ζ ^ (m : ℕ))
          = ((h w) ^ (k - 1) * ((Q w).coeff (m : ℕ) / (h w) ^ (k - 1 - (m : ℕ)))) *
              ζ ^ (m : ℕ) := by
            rw [hpow_eq]; field_simp [hpow_ne]
        _ = (h w) ^ (k - 1) * ((Q w).coeff (m : ℕ) / (h w) ^ (k - 1 - (m : ℕ)) *
              ζ ^ (m : ℕ)) := by ring
    have hR_root_iff : ∀ w ∈ ball x r₃, ∀ ζ : ℂ, (R w).IsRoot ζ ↔ (Q w).IsRoot (h w * ζ) := by
      intro w hw ζ
      have hev := congrArg (eval ζ) (hR_comp w hw)
      simp only [eval_comp, eval_mul, eval_C, eval_X] at hev
      have hpow_ne : (h w) ^ (k - 1) ≠ 0 := pow_ne_zero _ (hh_ne w hw)
      rw [IsRoot.def, IsRoot.def, hev, mul_eq_zero, or_iff_right hpow_ne]
    have hR_root_norm_le : ∀ w ∈ ball x r₃, ∀ ζ ∈ (R w).roots, ‖ζ‖ ≤ 1 := fun w hw ζ hζ ↦ by
      have hQ_root : (Q w).IsRoot (h w * ζ) := (hR_root_iff w hw ζ).mp
        ((mem_roots (TauCeti.Polynomial.monic_monicOfCoeff _).ne_zero).mp hζ)
      have hchar_root : (linearRecurrenceCharPoly f w).IsRoot (h w * ζ) := by
        rw [IsRoot.def, ← hprod_Q w hw, eval_mul, IsRoot.def.mp hQ_root, mul_zero]
      have hmul_le : ‖h w * ζ‖ ≤ ‖h w‖ := by
        by_cases hwx : w = x
        · subst hwx; rw [hh_norm w hw, hgx_norm]; exact hmax_x _ hchar_root
        · rw [hh_norm w hw]; exact (hg_sep_norm w (hr₃_r₂ w hw) hwx).1 _ hchar_root
      have hpos : 0 < ‖h w‖ := norm_pos_iff.mpr (hh_ne w hw)
      rw [norm_mul] at hmul_le
      exact (mul_le_iff_le_one_right hpos).mp hmul_le
    have hx_r₃ : x ∈ ball x r₃ := mem_ball_self hr₃
    have hhx_norm : ‖h x‖ = M := by rw [hh_norm x hx_r₃, hgx_norm]
    obtain ⟨μ_star, hμ_star_root, hμ_star_norm⟩ := two_roots_of_prod_eq_and_root lam hij₀ rfl
      heq₀.symm hhx_norm (hsplit.symm.trans (hprod_Q x hx_r₃).symm)
    let ζ_star : ℂ := μ_star / h x
    have hζ_star_norm : ‖ζ_star‖ = 1 := by
      dsimp [ζ_star]; rw [norm_div, hμ_star_norm, hhx_norm, div_self hM_pos.ne']
    have hζ_star_root : (R x).IsRoot ζ_star := by
      rw [hR_root_iff x hx_r₃]
      simpa [ζ_star, mul_div_cancel₀ _ (hh_ne x hx_r₃)] using hμ_star_root
    let d : ℕ := Multiset.count ζ_star (R x).roots
    have hd_pos : 1 ≤ d := Multiset.count_pos.mpr
      ((mem_roots (TauCeti.Polynomial.monic_monicOfCoeff _).ne_zero).mpr hζ_star_root)
    let other : Finset ℂ := (R x).roots.toFinset.erase ζ_star
    have hρ_ex : ∃ ρ : ℝ, 0 < ρ ∧ ∀ z ∈ (R x).roots, z = ζ_star ∨ ρ < dist z ζ_star := by
      by_cases hne : other.Nonempty
      · let dmin : ℝ := (other.image fun z ↦ dist z ζ_star).min' (hne.image _)
        have hdmin_pos : 0 < dmin := by
          rw [Finset.lt_min'_iff]
          intro t ht; obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
          exact dist_pos.mpr (Finset.ne_of_mem_erase hz)
        refine ⟨dmin / 2, half_pos hdmin_pos, fun z hz ↦ ?_⟩
        by_cases hzeq : z = ζ_star
        · exact Or.inl hzeq
        · right
          have hmem : z ∈ other := Finset.mem_erase.mpr ⟨hzeq, Multiset.mem_toFinset.mpr hz⟩
          have hle : dmin ≤ dist z ζ_star := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
          linarith [half_lt_self hdmin_pos]
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        refine ⟨1, zero_lt_one, fun z hz ↦ ?_⟩
        by_cases hzeq : z = ζ_star
        · exact Or.inl hzeq
        · have hmem : z ∈ other := Finset.mem_erase.mpr ⟨hzeq, Multiset.mem_toFinset.mpr hz⟩
          rw [hne] at hmem; exact False.elim (Finset.notMem_empty _ hmem)
    obtain ⟨ρ, hρ, hρ_sep⟩ := hρ_ex
    let U : Set ℂ := ball ζ_star ρ
    have hfront : ∀ z ∈ (Sym.coeffEquiv ℂ (k - 1)).symm (c x), z ∉ frontier U := by
      intro z hz hzf
      rw [← Sym.mem_coe, Sym.coeffEquiv_symm_apply] at hz
      rw [frontier_ball ζ_star hρ.ne', mem_sphere] at hzf
      rcases hρ_sep z hz with rfl | hgt
      · simp [dist_self] at hzf; linarith
      · linarith
    have hRx_filter : (R x).roots.filter (· ∈ U) = Multiset.replicate d ζ_star := by
      refine Multiset.ext.mpr fun z ↦ ?_
      rw [Multiset.count_filter, Multiset.count_replicate]
      by_cases hzeq : z = ζ_star
      · subst hzeq; simp [U, mem_ball_self hρ, d]
      · have hzeq' : ζ_star ≠ z := Ne.symm hzeq
        simp only [hzeq', ↓reduceIte]
        by_cases hz_mem : z ∈ (R x).roots
        · have hgt : ρ < dist z ζ_star := (hρ_sep z hz_mem).resolve_left hzeq
          have hzU : z ∉ U := by rw [mem_ball]; linarith
          simp [hzU]
        · simp [Multiset.count_eq_zero.mpr hz_mem]
    have hcard_an : AnalyticAt ℂ
        (fun w ↦ (((R w).roots.filter (· ∈ U)).card : ℂ)) x := by
      have hsum_one : AnalyticAt ℂ
          (fun c' ↦ ((((Sym.coeffEquiv ℂ (k - 1)).symm c' : Multiset ℂ).filter
            (· ∈ U)).map (fun _ ↦ (1 : ℂ))).sum) (c x) :=
        Sym.analyticAt_sum_map_filter_coeffEquiv_symm hfront fun _ _ _ ↦ analyticAt_const
      refine (hsum_one.comp hc_an).congr (Eventually.of_forall fun w ↦ ?_)
      dsimp only [Function.comp_apply, R]
      rw [Sym.coeffEquiv_symm_apply]
      simp [Multiset.map_const']
    obtain ⟨η₁, hη₁, hball_card⟩ := Metric.eventually_nhds_iff.mp
      ((Metric.tendsto_nhds.mp hcard_an.continuousAt) 1 zero_lt_one)
    have hcard_eq : ∀ w ∈ ball x η₁, ((R w).roots.filter (· ∈ U)).card = d := fun w hw ↦ by
      have hdist := hball_card (mem_ball.mp hw)
      dsimp only at hdist
      have hdx : ((R x).roots.filter (· ∈ U)).card = d := by
        rw [hRx_filter, Multiset.card_replicate]
      rw [hdx, dist_eq_norm, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hdist
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hreal : (((R w).roots.filter (· ∈ U)).card : ℝ) + 1 ≤ (d : ℝ) := by
          exact_mod_cast hlt
        linarith
      · have hreal : (d : ℝ) + 1 ≤ (((R w).roots.filter (· ∈ U)).card : ℝ) := by
          exact_mod_cast hgt
        linarith
    let S : ℂ → ℂ := fun w ↦ ((R w).roots.filter (· ∈ U)).sum
    have hS_an : AnalyticAt ℂ S x := by
      have hsum_id : AnalyticAt ℂ
          (fun c' ↦ ((((Sym.coeffEquiv ℂ (k - 1)).symm c' : Multiset ℂ).filter
            (· ∈ U)).map id).sum) (c x) :=
        Sym.analyticAt_sum_map_filter_coeffEquiv_symm hfront fun z _ _ ↦ analyticAt_id
      refine (hsum_id.comp hc_an).congr (Eventually.of_forall fun w ↦ ?_)
      simp [S, Sym.coeffEquiv_symm_apply, R]
    obtain ⟨η₂, hη₂, hball_S⟩ := Metric.eventually_nhds_iff.mp
      ((isOpen_analyticAt ℂ S).mem_nhds hS_an)
    let η : ℝ := min r₃ (min η₁ η₂)
    have hη : 0 < η := lt_min hr₃ (lt_min hη₁ hη₂)
    have hS_diff : DifferentiableOn ℂ S (ball x η) := fun w hw ↦
      (hball_S ((mem_ball.mp hw).trans_le ((min_le_right _ _).trans
        (min_le_right _ _)))).differentiableAt.differentiableWithinAt
    have hSx : S x = (d : ℂ) * ζ_star := by simp [S, hRx_filter]
    have hS_max : IsMaxOn (norm ∘ S) (ball x η) x := fun w hw ↦ by
      have hw_r₃ : w ∈ ball x r₃ := ball_subset_ball (min_le_left _ _) hw
      have hw_η₁ : w ∈ ball x η₁ := ball_subset_ball
        ((min_le_right _ _).trans (min_le_left _ _)) hw
      have hle_card : ‖S w‖ ≤ (((R w).roots.filter (· ∈ U)).card : ℝ) :=
        norm_multiset_sum_le_card fun z hz ↦
          hR_root_norm_le w hw_r₃ z (Multiset.mem_of_mem_filter hz)
      change ‖S w‖ ≤ ‖S x‖
      rw [hSx, norm_mul, Complex.norm_natCast, hζ_star_norm, mul_one, ← hcard_eq w hw_η₁]
      exact hle_card
    have hS_const : EqOn S (Function.const ℂ (S x)) (ball x η) :=
      Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball x η).isPreconnected
        isOpen_ball hS_diff (mem_ball_self hη) hS_max
    have hd_le_count : ∀ w ∈ ball x η, d ≤ Multiset.count ζ_star (R w).roots := fun w hw ↦ by
      have hw_r₃ : w ∈ ball x r₃ := ball_subset_ball (min_le_left _ _) hw
      have hw_η₁ : w ∈ ball x η₁ := ball_subset_ball
        ((min_le_right _ _).trans (min_le_left _ _)) hw
      have hall_ζ : ∀ z ∈ (R w).roots.filter (· ∈ U), z = ζ_star :=
        eq_of_multiset_norm_le_of_sum_eq (hcard_eq w hw_η₁)
          (fun z hz ↦ hR_root_norm_le w hw_r₃ z (Multiset.mem_of_mem_filter hz))
          hζ_star_norm (by rw [← hSx]; exact hS_const hw)
      have hrep : (R w).roots.filter (· ∈ U) = Multiset.replicate d ζ_star := by
        rw [← hcard_eq w hw_η₁]
        exact Multiset.eq_replicate_card.mpr hall_ζ
      have hle : Multiset.replicate d ζ_star ≤ (R w).roots := by
        rw [← hrep]; exact Multiset.filter_le _ _
      simpa using Multiset.le_iff_count.mp hle ζ_star
    let w₂ : ℂ := x + ((η / 2 : ℝ) : ℂ)
    have hw₂_dist : dist w₂ x = η / 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hη).le]
    have hw₂_η : w₂ ∈ ball x η := by rw [mem_ball, hw₂_dist]; exact half_lt_self hη
    have hw₂_ne : w₂ ≠ x := fun h ↦ (half_pos hη).ne' (by rw [← hw₂_dist, h, dist_self])
    have hw₂_r₃ : w₂ ∈ ball x r₃ := ball_subset_ball (min_le_left _ _) hw₂_η
    have hw₂_sep := hr₂_sep w₂ (hr₃_r₂ w₂ hw₂_r₃) hw₂_ne
    by_cases hd2 : 2 ≤ d
    · have hcnt2 : 2 ≤ Multiset.count ζ_star (R w₂).roots := hd2.trans (hd_le_count w₂ hw₂_η)
      have hrm : 1 < (R w₂).rootMultiplicity ζ_star := by
        rw [← count_roots (R w₂)]; omega
      obtain ⟨hR_ev, hRd_ev⟩ :=
        (one_lt_rootMultiplicity_iff_isRoot (TauCeti.Polynomial.monic_monicOfCoeff _).ne_zero).mp
          hrm
      have hQ_ev : (Q w₂).IsRoot (h w₂ * ζ_star) := (hR_root_iff w₂ hw₂_r₃ ζ_star).mp hR_ev
      have hQd_ev : (Q w₂).derivative.eval (h w₂ * ζ_star) = 0 := by
        have hd_comp := congrArg (fun p : ℂ[X] ↦ p.derivative.eval ζ_star) (hR_comp w₂ hw₂_r₃)
        rw [derivative_comp, derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_mul,
          eval_comp, eval_mul, eval_C, eval_X, derivative_mul, derivative_C, zero_mul, zero_add,
          eval_mul, eval_C, IsRoot.def.mp hRd_ev, mul_zero, derivative_X, eval_one, mul_one]
          at hd_comp
        exact (mul_eq_zero.mp hd_comp).resolve_left (hh_ne w₂ hw₂_r₃)
      exact not_separable_of_mul_and_isRoot_deriv (hprod_Q w₂ hw₂_r₃).symm
        (IsRoot.def.mp hQ_ev) hQd_ev hw₂_sep
    · by_cases hζ1 : ζ_star = 1
      · have hcnt1 : 1 ≤ Multiset.count (1 : ℂ) (R w₂).roots := by
          rw [← hζ1]; exact hd_pos.trans (hd_le_count w₂ hw₂_η)
        have hR1 : (R w₂).IsRoot 1 := (mem_roots
          (TauCeti.Polynomial.monic_monicOfCoeff _).ne_zero).mp (Multiset.count_pos.mp hcnt1)
        have hQ1 : (Q w₂).IsRoot (h w₂) := by
          simpa using (hR_root_iff w₂ hw₂_r₃ 1).mp hR1
        exact not_separable_of_mul_X_sub_C_and_isRoot (hprod_Q w₂ hw₂_r₃).symm hQ1 hw₂_sep
      · have hlast_ne : f ⟨k - 1, by omega⟩ ≠ 0 :=
          last_coeff_ne_zero_of_minimal (by omega : 1 ≤ k) f init hmin
        have hζ_ne : ζ_star ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_star_norm]; exact one_ne_zero)
        refine not_infinite_common_root_mul_of_nondeg (by omega : 1 ≤ k) f hlast_ne ζ_star hζ_ne
          ((hnondeg ζ_star hζ_star_norm hζ1).mono fun z hz ↦ hz.2) (infinite_ball_complex_mt x hη)
          fun w hw ↦ ?_
        have hw_r₃ : w ∈ ball x r₃ := ball_subset_ball (min_le_left _ _) hw
        have hcnt : 1 ≤ Multiset.count ζ_star (R w).roots := hd_pos.trans (hd_le_count w hw)
        have hRζ : (R w).IsRoot ζ_star := (mem_roots
          (TauCeti.Polynomial.monic_monicOfCoeff _).ne_zero).mp (Multiset.count_pos.mp hcnt)
        have hQζ : (Q w).IsRoot (h w * ζ_star) := (hR_root_iff w hw_r₃ ζ_star).mp hRζ
        have hcharζ : (linearRecurrenceCharPoly f w).IsRoot (ζ_star * h w) := by
          rw [IsRoot.def, ← hprod_Q w hw_r₃, eval_mul, mul_comm ζ_star (h w),
            IsRoot.def.mp hQζ, mul_zero]
        exact ⟨h w, hh_root w hw_r₃, hcharζ⟩

end Polynomial
