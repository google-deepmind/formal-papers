module

public import PaperLib.NumericalAnalysis.TimeIntegration.GeneralLinear.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import PaperLib.NumericalAnalysis.TimeIntegration.GeneralLinear.JetDefect
import PaperLib.NumericalAnalysis.TimeIntegration.GeneralLinear.LinearEvolution
import PaperLib.NumericalAnalysis.TimeIntegration.GeneralLinear.SpectralSplit
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Asymptotic Global Error Expansions for Strictly Stable General Linear Methods

Hairer–Nørsett–Wanner global error expansion for strictly stable general linear methods
(Section III.9, Theorem 9.1, pp. 435–437) and shifted stage-component re-expansion.

## Main declarations
- `NumericalAnalysis.GeneralLinearMethod.exists_asymptotic_global_error_expansion`.
- `NumericalAnalysis.GeneralLinearMethod.exists_shifted_component_error_expansion`.

## References

* Imre Fekete, Lajos Lóczi, *Linear multistep methods with repeated global Richardson
  extrapolation*, arXiv:2307.01345 (2023) (source licensed under CC BY 4.0).
-/

public section
universe u
namespace NumericalAnalysis

private lemma iteratedDeriv_add_apply {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m k : ℕ) (f : ℝ → F) : iteratedDeriv m (iteratedDeriv k f) = iteratedDeriv (m + k) f :=
  Nat.rec (by simp) (fun _ ih ↦ by rw [iteratedDeriv_succ, ih, Nat.succ_add, iteratedDeriv_succ]) m

private lemma contDiff_iteratedDeriv_of_add {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n k M : ℕ} {f : ℝ → F} (h : n + k ≤ M) (hf : ContDiff ℝ (M : ℕ) f) :
    ContDiff ℝ (n : ℕ) (iteratedDeriv k f) := by
  have hf_cd := contDiff_nat_iff_iteratedDeriv.mp hf
  exact contDiff_nat_iff_iteratedDeriv.mpr ⟨fun m hm ↦
    iteratedDeriv_add_apply m k f ▸ hf_cd.1 (m + k) (by omega), fun m hm ↦
    iteratedDeriv_add_apply m k f ▸ hf_cd.2 (m + k) (by omega)⟩

private lemma sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (d : ℕ) (g : ℕ → α) :
    ∑ m ∈ Finset.Icc 1 d, g m = ∑ i ∈ Finset.range d, g (i + 1) :=
  Nat.rec (by simp) (fun n ih ↦ by
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), Finset.sum_range_succ, ih]) d

private lemma sum_range_triangle_swap {α : Type*} [AddCommMonoid α] (L : ℕ) (f : ℕ → ℕ → α) :
    (∑ q ∈ Finset.range L, ∑ m ∈ Finset.range (L - q), f q m) =
      ∑ k ∈ Finset.range L, ∑ q ∈ Finset.range (k + 1), f q (k - q) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x ↦ ⟨x.1 + x.2, x.1⟩) (fun y ↦ ⟨y.2, y.1 - y.2⟩) ?_ ?_
    (fun ⟨q, m⟩ _ ↦ Sigma.ext rfl (heq_of_eq (Nat.add_sub_cancel_left q m))) ?_ fun _ _ ↦ by simp
  · rintro ⟨q, m⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_range] at hx ⊢
    omega
  · rintro ⟨k, q⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_range] at hy ⊢
    omega
  · rintro ⟨k, q⟩ hy
    simp only [Finset.mem_sigma, Finset.mem_range] at hy
    exact Sigma.ext (Nat.add_sub_of_le (Nat.lt_succ_iff.mp hy.2)) (heq_of_eq rfl)

private lemma global_taylor_integral_backward {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (g : ℝ → F) (d : ℕ) (a b : ℝ) (hg : ContDiff ℝ (d + 1 : ℕ) g) :
    g b = ∑ m ∈ Finset.range (d + 1), (((b - a) ^ m / (m.factorial : ℝ)) • iteratedDeriv m g a) +
      ∫ s in a..b, ((b - s) ^ d / (d.factorial : ℝ)) • iteratedDeriv (d + 1) g s := by
  rcases eq_or_ne a b with rfl | hab
  · simp [Finset.sum_range_succ']
  have hu : UniqueDiffOn ℝ (Set.uIcc a b) := uniqueDiffOn_uIcc hab
  have hrem := taylor_integral_remainder (x₀ := a) (x := b) (n := d) hg.contDiffOn
  have hpoly : taylorWithinEval g d (Set.uIcc a b) a b =
      ∑ m ∈ Finset.range (d + 1), (((b - a) ^ m / (m.factorial : ℝ)) • iteratedDeriv m g a) := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_le : (m : WithTop ℕ∞) ≤ (d + 1 : ℕ) := by
      exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans (Nat.le_succ d)
    rw [iteratedDerivWithin_eq_iteratedDeriv hu (hg.contDiffAt.of_le hm_le) Set.left_mem_uIcc,
      div_eq_inv_mul]
  rw [hpoly, intervalIntegral.integral_congr fun s hs ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hg.contDiffAt hs]] at hrem
  exact eq_add_of_sub_eq' hrem

private lemma norm_taylor_rem_backward_le {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : ℝ → F) (d : ℕ) (a b B : ℝ) (hba : b ≤ a) (hφ : ∀ s ∈ Set.Icc b a, ‖φ s‖ ≤ B) :
    ‖∫ s in a..b, ((b - s) ^ d / (d.factorial : ℝ)) • φ s‖ ≤
      B * (a - b) ^ (d + 1) / ((d + 1).factorial : ℝ) := by
  rw [intervalIntegral.integral_symm b a, norm_neg]
  have hi : IntervalIntegrable (fun s ↦ ((s - b) ^ d / (d.factorial : ℝ)) * B)
      MeasureTheory.volume b a := Continuous.intervalIntegrable (by fun_prop) b a
  have hdom : ∀ s ∈ Set.Ioc b a, ‖((b - s) ^ d / (d.factorial : ℝ)) • φ s‖ ≤
      ((s - b) ^ d / (d.factorial : ℝ)) * B := fun s hs ↦ by
      have hsb : 0 ≤ s - b := sub_nonneg.mpr hs.1.le
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow, abs_sub_comm, abs_of_nonneg hsb,
        abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hφ s (Set.Ioc_subset_Icc_self hs)) (by positivity)
  have h1 := intervalIntegral.norm_integral_le_of_norm_le hba (Filter.Eventually.of_forall hdom) hi
  have hint_pow : ∫ s in b..a, (s - b) ^ d / (d.factorial : ℝ) =
      (a - b) ^ (d + 1) / ((d + 1).factorial : ℝ) := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun u ↦ u ^ d) b,
      sub_self, integral_pow, zero_pow (Nat.succ_ne_zero d), sub_zero, div_div,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [intervalIntegral.integral_mul_const, hint_pow] at h1
  exact h1.trans_eq (by ring)

private lemma taylor_sub_sum_norm_le {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {K : ℕ} (hK : 1 ≤ K) {g : ℝ → F} {a b B : ℝ} (hab : a ≤ b)
    (hg : ContDiff ℝ (K : ℕ) g) (hB : ∀ s ∈ Set.Icc a b, ‖iteratedDeriv K g s‖ ≤ B) :
    ‖g b - ∑ m ∈ Finset.range K, (((b - a) ^ m / (m.factorial : ℝ)) • iteratedDeriv m g a)‖ ≤
      (B / (K.factorial : ℝ)) * (b - a) ^ K := by
  let d : ℕ := K - 1
  have hd1 : d + 1 = K := by omega
  have htay := global_taylor_integral_backward g d a b (hd1.symm ▸ hg)
  rw [hd1] at htay
  rw [sub_eq_of_eq_add' htay]
  have hi : IntervalIntegrable (fun s ↦ ((b - s) ^ d / (d.factorial : ℝ)) * B)
      MeasureTheory.volume a b := Continuous.intervalIntegrable (by fun_prop) a b
  have hdom : ∀ s ∈ Set.Ioc a b, ‖((b - s) ^ d / (d.factorial : ℝ)) • iteratedDeriv K g s‖ ≤
      ((b - s) ^ d / (d.factorial : ℝ)) * B := fun s hs ↦ by
    have hbs : 0 ≤ b - s := sub_nonneg.mpr hs.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hB s (Set.Ioc_subset_Icc_self hs)) (by positivity)
  have h1 := intervalIntegral.norm_integral_le_of_norm_le hab (Filter.Eventually.of_forall hdom) hi
  have hint_pow : ∫ s in a..b, (b - s) ^ d / (d.factorial : ℝ) =
      (b - a) ^ (d + 1) / ((d + 1).factorial : ℝ) := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ d) b,
      sub_self, integral_pow, zero_pow (Nat.succ_ne_zero d), sub_zero, div_div,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [intervalIntegral.integral_mul_const, hint_pow, hd1] at h1
  exact h1.trans_eq (by ring)

private lemma taylor_at_zero_vanish_Icc {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {p L : ℕ} {g : ℝ → F} {h B : ℝ} (hh : 0 ≤ h)
    (hg : ContDiff ℝ ((p + L) + 1 : ℕ) g) (hzero : ∀ j ≤ p, iteratedDeriv j g 0 = 0)
    (hB : ∀ s ∈ Set.Icc (0 : ℝ) h, ‖iteratedDeriv (p + L + 1) g s‖ ≤ B) :
    ‖g h - ∑ m ∈ Finset.Icc 1 L,
        (h ^ (p + m)) • ((((p + m).factorial : ℝ))⁻¹ • iteratedDeriv (p + m) g 0)‖ ≤
      (B / ((p + L + 1).factorial : ℝ)) * h ^ (p + L + 1) := by
  have hpoly : (∑ j ∈ Finset.range (p + L + 1),
      (((h - 0) ^ j / (j.factorial : ℝ)) • iteratedDeriv j g 0)) = ∑ m ∈ Finset.Icc 1 L,
        (h ^ (p + m)) • ((((p + m).factorial : ℝ))⁻¹ • iteratedDeriv (p + m) g 0) := by
    rw [show p + L + 1 = (p + 1) + L by omega, Finset.sum_range_add, Finset.sum_eq_zero fun j hj ↦
      by rw [hzero j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), smul_zero], zero_add,
      sum_Icc_one_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [sub_zero, show p + 1 + i = p + (i + 1) by omega, smul_smul, div_eq_mul_inv]
  have hr := taylor_sub_sum_norm_le (K := p + L + 1) (by omega) hh hg hB
  rwa [hpoly, sub_zero] at hr

private lemma exists_nonneg_bound_on_compact {X F : Type*} [TopologicalSpace X]
    [NormedAddCommGroup F] {s : Set X} (hs : IsCompact s) {f : X → F} (hf : Continuous f) :
    ∃ B ≥ (0 : ℝ), ∀ x ∈ s, ‖f x‖ ≤ B := by
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨max B 0, le_max_right B 0, fun x hx ↦ (hB x hx).trans (le_max_left B 0)⟩

private lemma exists_step_bound_of_zero_trace {F : Type u} [NormedAddCommGroup F]
    {W : ℝ → ℝ → F} (hW : Continuous (Function.uncurry W)) (hW0 : ∀ t : ℝ, W t 0 = 0)
    {t₀ tFinal h₁ ε : ℝ} (hh₁ : 0 < h₁) (hε : 0 < ε) : ∃ h₂ ∈ Set.Ioc (0 : ℝ) h₁,
      ∀ t ∈ Set.Icc t₀ tFinal, ∀ h ∈ Set.Icc (0 : ℝ) h₂, ‖W t h‖ ≤ ε := by
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (s := Set.Icc t₀ tFinal ×ˢ Set.Icc (0 : ℝ) h₁) hW.continuousOn) ε hε
  refine ⟨min h₁ (δ / 2), ⟨lt_min hh₁ (half_pos hδ_pos), min_le_left _ _⟩, fun t ht_m h hh_m ↦ ?_⟩
  have hdist : dist (t, h) (t, (0 : ℝ)) < δ := by
    rw [Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_nonneg hh_m.1]
    exact max_lt hδ_pos (lt_of_le_of_lt (hh_m.2.trans (min_le_right _ _)) (half_lt_self hδ_pos))
  simpa [Function.uncurry, hW0 t, dist_zero_right] using (hδ_uc (t, h)
    ⟨ht_m, hh_m.1, hh_m.2.trans (min_le_left _ _)⟩ (t, 0) ⟨ht_m, le_rfl, hh₁.le⟩ hdist).le

private lemma fderiv_state_slice_eq {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Φ_ext : ℝ → F → ℝ → F} (hΦ : ContDiff ℝ (1 : ℕ) (fun x : ℝ × F × ℝ ↦ Φ_ext x.1 x.2.1 x.2.2))
    (t : ℝ) (y : F) (h : ℝ) : HasFDerivAt (fun Y : F ↦ Φ_ext t Y h)
      ((fderiv ℝ (fun x : ℝ × F × ℝ ↦ Φ_ext x.1 x.2.1 x.2.2) (t, y, h)).comp
        ((0 : F →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ F).prod (0 : F →L[ℝ] ℝ)))) y := by
  have hout : HasFDerivAt (fun x : ℝ × F × ℝ ↦ Φ_ext x.1 x.2.1 x.2.2)
      (fderiv ℝ (fun x : ℝ × F × ℝ ↦ Φ_ext x.1 x.2.1 x.2.2) (t, y, h)) (t, y, h) :=
    (hΦ.differentiable_one.differentiableAt (x := (t, y, h))).hasFDerivAt
  have hin : HasFDerivAt (fun Y : F ↦ (t, Y, h))
      ((0 : F →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ F).prod (0 : F →L[ℝ] ℝ))) y :=
    (hasFDerivAt_const t y).prodMk ((hasFDerivAt_id y).prodMk (hasFDerivAt_const h y))
  exact hout.comp y hin

private lemma norm_second_diff_le_of_contDiff_two {F : Type u} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {Φ_ext : ℝ → F → ℝ → F}
    (hΦ : ContDiff ℝ (2 : ℕ) (fun x : ℝ × F × ℝ ↦ Φ_ext x.1 x.2.1 x.2.2)) {t₀ tFinal h₁ R_big : ℝ} :
    ∃ M₂ ≥ (0 : ℝ), ∀ t ∈ Set.Icc t₀ tFinal, ∀ h ∈ Set.Icc (0 : ℝ) h₁,
      ∀ Y₁ Y₂ Δ : F, ‖Y₁‖ ≤ R_big → ‖Y₂‖ ≤ R_big → ‖Δ‖ ≤ R_big →
        ‖(Φ_ext t (Y₁ + Δ) h - Φ_ext t Y₁ h) - (Φ_ext t (Y₂ + Δ) h - Φ_ext t Y₂ h)‖ ≤
          M₂ * ‖Y₁ - Y₂‖ * ‖Δ‖ := by
  have hΦ1 := hΦ.of_le (m := (1 : ℕ)) (by exact_mod_cast (by omega : 1 ≤ 2))
  let D_Y : ℝ × F × ℝ → (F →L[ℝ] F) := fun x ↦
    (fderiv ℝ (fun x : ℝ × F × ℝ ↦ Φ_ext x.1 x.2.1 x.2.2) x).comp
      ((0 : F →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ F).prod (0 : F →L[ℝ] ℝ)))
  have hDY_cd : ContDiff ℝ (1 : ℕ) D_Y :=
    (hΦ.fderiv_right (m := (1 : ℕ)) (by exact_mod_cast le_rfl)).clm_comp contDiff_const
  let K_box := Set.Icc t₀ tFinal ×ˢ (Metric.closedBall (0 : F) (2 * R_big) ×ˢ Set.Icc (0 : ℝ) h₁)
  have hK_conv : Convex ℝ K_box :=
    (convex_Icc _ _).prod ((convex_closedBall _ _).prod (convex_Icc _ _))
  obtain ⟨M₂, hM₂_nn, hM₂_le⟩ := exists_nonneg_bound_on_compact
    (isCompact_Icc.prod ((isCompact_closedBall (0 : F) (2 * R_big)).prod isCompact_Icc))
    (hDY_cd.continuous_fderiv one_ne_zero)
  refine ⟨M₂, hM₂_nn, fun t ht_m h hh_m Y₁ Y₂ Δ hY₁ hY₂ hΔ ↦ ?_⟩
  have hmem : ∀ W : F, ‖W‖ ≤ 2 * R_big → (t, W, h) ∈ K_box := fun W hW ↦
    ⟨ht_m, by rwa [Metric.mem_closedBall, dist_zero_right], hh_m⟩
  have hDY_lip : ∀ Y ∈ Metric.closedBall (0 : F) R_big,
      ‖D_Y (t, Y + Δ, h) - D_Y (t, Y, h)‖ ≤ M₂ * ‖Δ‖ := fun Y hY_b ↦ by
    have hY_n : ‖Y‖ ≤ R_big := by simpa [Metric.mem_closedBall, dist_zero_right] using hY_b
    simpa [Prod.norm_def] using hK_conv.norm_image_sub_le_of_norm_fderiv_le
      (fun x _ ↦ hDY_cd.differentiable_one x) hM₂_le
      (hmem Y (by linarith [norm_nonneg Δ])) (hmem (Y + Δ) (by linarith [norm_add_le Y Δ]))
  have hf_d : ∀ Y ∈ Metric.closedBall (0 : F) R_big,
      HasFDerivWithinAt (fun W ↦ Φ_ext t (W + Δ) h - Φ_ext t W h)
        (D_Y (t, Y + Δ, h) - D_Y (t, Y, h)) (Metric.closedBall (0 : F) R_big) Y := fun Y _ ↦ by
    have hc := (fderiv_state_slice_eq hΦ1 t (Y + Δ) h).comp Y ((hasFDerivAt_id Y).add_const Δ)
    rw [ContinuousLinearMap.comp_id] at hc
    exact (hc.sub (fderiv_state_slice_eq hΦ1 t Y h)).hasFDerivWithinAt
  exact ((convex_closedBall (0 : F) R_big).norm_image_sub_le_of_norm_hasFDerivWithin_le hf_d
    hDY_lip (by simpa [Metric.mem_closedBall, dist_zero_right] using hY₂)
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hY₁)).trans_eq (by ring)

private lemma iteratedDeriv_inr_eq {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) {g : ℝ → F} (hg : ContDiff ℝ (k : ℕ) g) :
    iteratedDeriv k (fun s ↦ ((0 : ℝ), g s)) = fun x ↦ (0, iteratedDeriv k g x) := by
  induction k with
  | zero => rfl
  | succ j ih =>
    ext x
    · rw [iteratedDeriv_succ, ih (hg.of_le (by exact_mod_cast Nat.le_succ j))]
      exact ((hasDerivAt_const x (0 : ℝ)).prodMk (((contDiff_nat_iff_iteratedDeriv.mp hg).2 j
        (Nat.lt_succ_self j) x).hasDerivAt)).deriv ▸ rfl
    · rw [iteratedDeriv_succ, ih (hg.of_le (by exact_mod_cast Nat.le_succ j)), iteratedDeriv_succ]
      exact congrArg Prod.snd ((hasDerivAt_const x (0 : ℝ)).prodMk
        (((contDiff_nat_iff_iteratedDeriv.mp hg).2 j (Nat.lt_succ_self j) x).hasDerivAt)).deriv

private lemma stageAction_finset_sum_eq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} (M : Matrix (Fin r) (Fin r) ℝ) {ι : Type*} (s : Finset ι) (f : ι → Fin r → E) :
    stageAction M (∑ k ∈ s, f k) = ∑ k ∈ s, stageAction M (f k) := map_sum (stageActionCLM M) f s

private lemma stageAction_idem_of_mul {E : Type u} [AddCommGroup E] [Module ℝ E]
    {r : ℕ} {P : Matrix (Fin r) (Fin r) ℝ} (hPP : P * P = P) (Y : Fin r → E) :
    stageAction P (stageAction P Y) = stageAction P Y := by rw [← stageAction_mul, hPP]

private lemma stageAction_group_inv_props {E : Type u} [AddCommGroup E] [Module ℝ E]
    {r : ℕ} {B P S : Matrix (Fin r) (Fin r) ℝ}
    (hPS : P * S = 0) (h1BS : (1 - B) * S = 1 - P) {F : Fin r → E} (hPF : stageAction P F = 0) :
    stageAction P (-stageAction S F) = 0 ∧
      ((-stageAction S F) - stageAction B (-stageAction S F)) + F = 0 := by
  have hneg : ∀ (M : Matrix (Fin r) (Fin r) ℝ) (Y : Fin r → E),
      stageAction M (-Y) = -stageAction M Y := fun M Y ↦ by
    simpa using stageAction_sub M (0 : Fin r → E) Y
  refine ⟨by rw [hneg, ← stageAction_mul, hPS, zero_stageAction, neg_zero], ?_⟩
  rw [show (-stageAction S F) - stageAction B (-stageAction S F) = -stageAction ((1 - B) * S) F by
    rw [stageAction_mul, sub_stageAction, stageAction_one, hneg]
    abel, h1BS, sub_stageAction, stageAction_one, hPF, sub_zero, neg_add_cancel]

private lemma stageAction_initial_split_eq {E : Type u} [AddCommGroup E] [Module ℝ E]
    {r : ℕ} (P : Matrix (Fin r) (Fin r) ℝ) {c_k v₀ η₀ : Fin r → E} (hPv : stageAction P v₀ = 0)
    (h1Pη : stageAction (1 - P) η₀ = stageAction (1 - P) (c_k - v₀)) :
    (stageAction P (c_k - η₀) + v₀) + η₀ = c_k := by
  have hsum : ∀ Y : Fin r → E, stageAction P Y + stageAction (1 - P) Y = Y := fun Y ↦ by
    rw [sub_stageAction, stageAction_one]
    abel
  have hη_eq : η₀ = stageAction P η₀ + (stageAction (1 - P) c_k - v₀) := by
    conv_lhs => rw [← hsum η₀]
    rw [h1Pη, stageAction_sub, sub_stageAction 1 P v₀, stageAction_one, hPv, sub_zero]
  conv_lhs => rw [stageAction_sub, show (stageAction P c_k - stageAction P η₀ + v₀) + η₀ =
    stageAction P c_k - stageAction P η₀ + v₀ + (stageAction P η₀ + (stageAction (1 - P) c_k - v₀))
    by rw [← hη_eq]]
  exact (by abel : _ = stageAction P c_k + stageAction (1 - P) c_k).trans (hsum c_k)

private def psiSm {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
    (p : ℕ) (Z : ℝ → ℝ → Fin r → E) (Φ_ext : ℝ → (Fin r → E) → ℝ → (Fin r → E)) (k : ℕ)
    (x : (ℝ × (Fin k → Fin r → E)) × ℝ) : Fin r → E :=
  -x.2 • (Φ_ext x.1.1 (Z x.1.1 x.2 + ∑ q : Fin k, (x.2 ^ (p + q.val)) • x.1.2 q) x.2 -
    Φ_ext x.1.1 (Z x.1.1 x.2) x.2)

private lemma contDiff_psiSm {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {r M : ℕ}
    (p k : ℕ) {Z : ℝ → ℝ → Fin r → E} {Φ_ext : ℝ → (Fin r → E) → ℝ → (Fin r → E)}
    (hZ : ContDiff ℝ (M : ℕ) (Function.uncurry Z))
    (hΦ : ContDiff ℝ (M : ℕ) (fun x : ℝ × (Fin r → E) × ℝ ↦ Φ_ext x.1 x.2.1 x.2.2)) :
    ContDiff ℝ (M : ℕ) (psiSm p Z Φ_ext k) := by
  have hZ_cd : ContDiff ℝ (M : ℕ) (fun x : (ℝ × (Fin k → Fin r → E)) × ℝ ↦ Z x.1.1 x.2) :=
    hZ.comp (contDiff_fst.fst.prodMk contDiff_snd)
  have hsum_cd : ContDiff ℝ (M : ℕ)
      (fun x : (ℝ × (Fin k → Fin r → E)) × ℝ ↦ ∑ q : Fin k, (x.2 ^ (p + q.val)) • x.1.2 q) :=
    ContDiff.sum fun q _ ↦ (contDiff_snd.pow (p + q.val)).smul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ Fin r → E) q).contDiff.comp
        contDiff_fst.snd)
  exact contDiff_snd.neg.smul
    ((hΦ.comp (contDiff_fst.fst.prodMk ((hZ_cd.add hsum_cd).prodMk contDiff_snd))).sub
      (hΦ.comp (contDiff_fst.fst.prodMk (hZ_cd.prodMk contDiff_snd))))

private lemma iteratedDeriv_psiSm_zero {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} (p : ℕ) (Z : ℝ → ℝ → Fin r → E) (Φ_ext : ℝ → (Fin r → E) → ℝ → (Fin r → E))
    (t : ℝ) (u : Fin 0 → Fin r → E) (j : ℕ) :
    iteratedDeriv j (fun s ↦ psiSm p Z Φ_ext 0 ((t, u), s)) 0 = 0 := by
  rw [show (fun s ↦ psiSm p Z Φ_ext 0 ((t, u), s)) = fun _ ↦ (0 : Fin r → E) from
    funext fun _ ↦ by simp [psiSm], iteratedDeriv_const]
  simp

private lemma iteratedDeriv_psiSm_succ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r M p k : ℕ} (hp : 1 ≤ p) (hpkM : p + k + 1 ≤ M)
    {Z : ℝ → ℝ → Fin r → E} {Φ_ext : ℝ → (Fin r → E) → ℝ → (Fin r → E)}
    (hZ : ContDiff ℝ (M : ℕ) (Function.uncurry Z))
    (hΦ : ContDiff ℝ (M : ℕ) (fun x : ℝ × (Fin r → E) × ℝ ↦ Φ_ext x.1 x.2.1 x.2.2))
    (t : ℝ) (u : Fin (k + 1) → Fin r → E) :
    (∀ j ≤ p + k, iteratedDeriv j (fun s ↦ psiSm p Z Φ_ext (k + 1) ((t, u), s)) 0 =
      iteratedDeriv j (fun s ↦ psiSm p Z Φ_ext k ((t, fun q : Fin k ↦ u q.castSucc), s)) 0) ∧
    (((p + k + 1).factorial : ℝ))⁻¹ •
      iteratedDeriv (p + k + 1) (fun s ↦ psiSm p Z Φ_ext (k + 1) ((t, u), s)) 0 =
      -fderiv ℝ (fun Y ↦ Φ_ext t Y 0) (Z t 0) (u (Fin.last k)) + (((p + k + 1).factorial : ℝ))⁻¹ •
        iteratedDeriv (p + k + 1)
          (fun s ↦ psiSm p Z Φ_ext k ((t, fun q : Fin k ↦ u q.castSucc), s)) 0 := by
  let Y_base : ℝ → Fin r → E := fun s ↦ Z t s + ∑ q : Fin k, (s ^ (p + q.val)) • u q.castSucc
  let δ_fn : ℝ → Fin r → E := fun s ↦
    -s • (Φ_ext t (Y_base s + (s ^ (p + k)) • u (Fin.last k)) s - Φ_ext t (Y_base s) s)
  let base_fn : ℝ → Fin r → E := fun s ↦ psiSm p Z Φ_ext k ((t, fun q : Fin k ↦ u q.castSucc), s)
  have hsplit : (fun s ↦ psiSm p Z Φ_ext (k + 1) ((t, u), s)) = fun s ↦ δ_fn s + base_fn s :=
    funext fun s ↦ by
      dsimp [psiSm, δ_fn, base_fn, Y_base]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ← add_assoc]
      rw [← smul_add, sub_add_sub_cancel]
  have hY_cd : ContDiff ℝ (M : ℕ) Y_base := (hZ.comp (contDiff_const.prodMk contDiff_id)).add
    (ContDiff.sum fun q _ ↦ (contDiff_id.pow (p + q.val)).smul contDiff_const)
  have hbase_cd : ContDiff ℝ (M : ℕ) base_fn :=
    (contDiff_psiSm p k hZ hΦ).comp (contDiff_const.prodMk contDiff_id)
  have hδ_cd : ContDiff ℝ (M : ℕ) δ_fn := contDiff_id.neg.smul ((hΦ.comp (contDiff_const.prodMk
    ((hY_cd.add ((contDiff_id.pow (p + k)).smul contDiff_const)).prodMk contDiff_id))).sub
    (hΦ.comp (contDiff_const.prodMk (hY_cd.prodMk contDiff_id))))
  obtain ⟨hδ_zero, hδ_top⟩ := iteratedDeriv_smul_increment_perturbation_zero
    (m := p + k) (M := M) (by omega) hpkM hΦ hY_cd t (u (Fin.last k))
  rw [show Y_base 0 = Z t 0 by
    dsimp [Y_base]
    rw [Finset.sum_eq_zero fun q _ ↦ by rw [zero_pow (by omega : p + q.val ≠ 0), zero_smul],
      add_zero]] at hδ_top
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · have hjM : (j : WithTop ℕ∞) ≤ (M : ℕ) := by exact_mod_cast hj.trans (by omega : p + k ≤ M)
    rw [hsplit, iteratedDeriv_fun_add (hδ_cd.of_le hjM).contDiffAt (hbase_cd.of_le hjM).contDiffAt,
      hδ_zero j hj, zero_add]
  · have hM_le : (p + k + 1 : WithTop ℕ∞) ≤ (M : ℕ) := by exact_mod_cast hpkM
    rw [hsplit, iteratedDeriv_fun_add (hδ_cd.of_le hM_le).contDiffAt
      (hbase_cd.of_le hM_le).contDiffAt, smul_add, hδ_top]

private lemma iteratedDeriv_psiSm_truncate {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r M p : ℕ} (hp : 1 ≤ p) {Z : ℝ → ℝ → Fin r → E}
    {Φ_ext : ℝ → (Fin r → E) → ℝ → (Fin r → E)} (hZ : ContDiff ℝ (M : ℕ) (Function.uncurry Z))
    (hΦ : ContDiff ℝ (M : ℕ) (fun x : ℝ × (Fin r → E) × ℝ ↦ Φ_ext x.1 x.2.1 x.2.2))
    (e : ℕ → ℝ → Fin r → E) (t : ℝ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (hk₂M : p + k₂ ≤ M) :
    ∀ j ≤ p + k₁,
      iteratedDeriv j (fun s ↦ psiSm p Z Φ_ext k₂ ((t, fun q : Fin k₂ ↦ e q.val t), s)) 0 =
        iteratedDeriv j (fun s ↦ psiSm p Z Φ_ext k₁ ((t, fun q : Fin k₁ ↦ e q.val t), s)) 0 := by
  induction k₂ with
  | zero => exact Nat.eq_zero_of_le_zero hk ▸ fun _ _ ↦ rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact fun _ _ ↦ rfl
    · exact fun j hj ↦ ((iteratedDeriv_psiSm_succ hp (by omega : p + m + 1 ≤ M) hZ hΦ t
        (fun q : Fin (m + 1) ↦ e q.val t)).1 j (hj.trans (by omega))).trans
        (ih (Nat.lt_succ_iff.mp hlt) (by omega) j hj)

private noncomputable def pTay {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
    (L : ℕ) (t₀ : ℝ) (e : ℕ → ℝ → Fin r → E) (q : ℕ) (τ : ℝ) : Fin r → E :=
  ∑ l ∈ Finset.range L, (((τ - t₀) ^ l) / (l.factorial : ℝ)) • iteratedDeriv l (e q) t₀

private lemma contDiff_pTay {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
    (M L : ℕ) (t₀ : ℝ) (e : ℕ → ℝ → Fin r → E) (q : ℕ) : ContDiff ℝ (M : ℕ) (pTay L t₀ e q) :=
  ContDiff.sum fun l _ ↦
    (((contDiff_id.sub contDiff_const).pow l).div_const (l.factorial : ℝ)).smul contDiff_const

private noncomputable def psiBl {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
    (p L : ℕ) (t₀ : ℝ) (Z : ℝ → ℝ → Fin r → E) (Φ_ext : ℝ → (Fin r → E) → ℝ → (Fin r → E))
    (e : ℕ → ℝ → Fin r → E) (k : ℕ) (τ s : ℝ) (W : Fin r → E) : Fin r → E :=
  Φ_ext τ (Z τ s + (∑ q : Fin k, (s ^ (p + q.val)) • pTay L t₀ e q.val τ) + W) s -
    Φ_ext τ (Z τ s + ∑ q : Fin k, (s ^ (p + q.val)) • pTay L t₀ e q.val τ) s

private lemma contDiff_psiBl {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {r M : ℕ}
    (p L : ℕ) (t₀ : ℝ) {Z : ℝ → ℝ → Fin r → E} {Φ_ext : ℝ → (Fin r → E) → ℝ → (Fin r → E)}
    (hZ : ContDiff ℝ (M : ℕ) (Function.uncurry Z))
    (hΦ : ContDiff ℝ (M : ℕ) (fun x : ℝ × (Fin r → E) × ℝ ↦ Φ_ext x.1 x.2.1 x.2.2))
    (e : ℕ → ℝ → Fin r → E) (k : ℕ) : ContDiff ℝ (M : ℕ)
      (fun x : ℝ × ℝ × (Fin r → E) ↦ psiBl p L t₀ Z Φ_ext e k x.1 x.2.1 x.2.2) := by
  have hbase : ContDiff ℝ (M : ℕ) (fun x : ℝ × ℝ × (Fin r → E) ↦
      Z x.1 x.2.1 + ∑ q : Fin k, (x.2.1 ^ (p + q.val)) • pTay L t₀ e q.val x.1) :=
    (hZ.comp (contDiff_fst.prodMk contDiff_snd.fst)).add (ContDiff.sum fun q _ ↦
      (contDiff_snd.fst.pow (p + q.val)).smul ((contDiff_pTay M L t₀ e q.val).comp contDiff_fst))
  exact (hΦ.comp (contDiff_fst.prodMk ((hbase.add contDiff_snd.snd).prodMk contDiff_snd.fst))).sub
    (hΦ.comp (contDiff_fst.prodMk (hbase.prodMk contDiff_snd.fst)))

private noncomputable def gBl {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
    (p L : ℕ) (t₀ : ℝ) (Z : ℝ → ℝ → Fin r → E) (Φ_ext : ℝ → (Fin r → E) → ℝ → (Fin r → E))
    (e : ℕ → ℝ → Fin r → E) (η : ℕ → ℕ → Fin r → E) (k n : ℕ) (s : ℝ) : Fin r → E :=
  -s • psiBl p L t₀ Z Φ_ext e k (t₀ + (n : ℝ) * s) s (∑ j : Fin k, (s ^ (p + j.val)) • η j.val n)

private noncomputable def rBl {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
    (p L : ℕ) (t₀ : ℝ) (Z : ℝ → ℝ → Fin r → E) (Φ_ext : ℝ → (Fin r → E) → ℝ → (Fin r → E))
    (e : ℕ → ℝ → Fin r → E) (η : ℕ → ℕ → Fin r → E) (k n : ℕ) : Fin r → E :=
  -(((p + k).factorial : ℝ))⁻¹ • iteratedDeriv (p + k) (gBl p L t₀ Z Φ_ext e η k n) 0

private lemma rBl_congr {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ} (p L : ℕ)
    (t₀ : ℝ) (Z : ℝ → ℝ → Fin r → E) (Φ_ext : ℝ → (Fin r → E) → ℝ → (Fin r → E))
    {e₁ e₂ : ℕ → ℝ → Fin r → E} {η₁ η₂ : ℕ → ℕ → Fin r → E} {k : ℕ} (he : ∀ q < k, e₁ q = e₂ q)
    (hη : ∀ q < k, η₁ q = η₂ q) (n : ℕ) :
    rBl p L t₀ Z Φ_ext e₁ η₁ k n = rBl p L t₀ Z Φ_ext e₂ η₂ k n := by
  have hg : gBl p L t₀ Z Φ_ext e₁ η₁ k n = gBl p L t₀ Z Φ_ext e₂ η₂ k n := funext fun s ↦ by
    have hs1 : (∑ q : Fin k, (s ^ (p + q.val)) • pTay L t₀ e₁ q.val (t₀ + (n : ℝ) * s)) =
        ∑ q : Fin k, (s ^ (p + q.val)) • pTay L t₀ e₂ q.val (t₀ + (n : ℝ) * s) :=
      Finset.sum_congr rfl fun q _ ↦ by
        dsimp [pTay]
        rw [Finset.sum_congr rfl fun _ _ ↦ by rw [he q.val q.isLt]]
    have hs2 : (∑ j : Fin k, (s ^ (p + j.val)) • η₁ j.val n) =
        ∑ j : Fin k, (s ^ (p + j.val)) • η₂ j.val n :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hη j.val j.isLt]
    dsimp [gBl, psiBl]
    rw [hs1, hs2]
  dsimp [rBl]
  rw [hg]

private lemma contDiff_gBl {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {r M : ℕ}
    (p L : ℕ) (t₀ : ℝ) {Z : ℝ → ℝ → Fin r → E} {Φ_ext : ℝ → (Fin r → E) → ℝ → (Fin r → E)}
    (hZ : ContDiff ℝ (M : ℕ) (Function.uncurry Z))
    (hΦ : ContDiff ℝ (M : ℕ) (fun x : ℝ × (Fin r → E) × ℝ ↦ Φ_ext x.1 x.2.1 x.2.2))
    (e : ℕ → ℝ → Fin r → E) (η : ℕ → ℕ → Fin r → E) (k n : ℕ) :
    ContDiff ℝ (M : ℕ) (gBl p L t₀ Z Φ_ext e η k n) := by
  have hsum : ContDiff ℝ (M : ℕ) (fun s : ℝ ↦ ∑ j : Fin k, (s ^ (p + j.val)) • η j.val n) :=
    ContDiff.sum fun j _ ↦ (contDiff_id.pow (p + j.val)).smul contDiff_const
  exact contDiff_id.neg.smul ((contDiff_psiBl p L t₀ hZ hΦ e k).comp
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).prodMk (contDiff_id.prodMk hsum)))

private lemma iteratedDeriv_gBl_truncate {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {r M : ℕ} (p L : ℕ) (hp : 1 ≤ p) (t₀ : ℝ) {Z : ℝ → ℝ → Fin r → E}
    {Φ_ext : ℝ → (Fin r → E) → ℝ → (Fin r → E)} (hZ : ContDiff ℝ (M : ℕ) (Function.uncurry Z))
    (hΦ : ContDiff ℝ (M : ℕ) (fun x : ℝ × (Fin r → E) × ℝ ↦ Φ_ext x.1 x.2.1 x.2.2))
    (e : ℕ → ℝ → Fin r → E) (η : ℕ → ℕ → Fin r → E) (n : ℕ) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hk₂M : p + k₂ ≤ M) : ∀ j ≤ p + k₁, iteratedDeriv j (gBl p L t₀ Z Φ_ext e η k₂ n) 0 =
      iteratedDeriv j (gBl p L t₀ Z Φ_ext e η k₁ n) 0 := by
  induction k₂ with
  | zero => exact Nat.eq_zero_of_le_zero hk ▸ fun _ _ ↦ rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact fun _ _ ↦ rfl
    · intro j hj
      have hpm_le : (p + m + 1 : WithTop ℕ∞) ≤ (M : ℕ) := by exact_mod_cast hk₂M
      let τ : ℝ → ℝ := fun s ↦ t₀ + (n : ℝ) * s
      have hτ : ContDiff ℝ (p + m + 1 : ℕ) τ := contDiff_const.add (contDiff_const.mul contDiff_id)
      let Y_m : ℝ → Fin r → E := fun s ↦
        Z (τ s) s + ∑ q : Fin m, (s ^ (p + q.val)) • pTay L t₀ e q.val (τ s)
      let Δ_m : ℝ → Fin r → E := fun s ↦ ∑ q : Fin m, (s ^ (p + q.val)) • η q.val n
      let w_m : ℝ → Fin r → E := fun s ↦ pTay L t₀ e m (τ s)
      have hYm : ContDiff ℝ (p + m + 1 : ℕ) Y_m :=
        ((hZ.of_le hpm_le).comp (hτ.prodMk contDiff_id)).add (ContDiff.sum fun q _ ↦
          (contDiff_id.pow (p + q.val)).smul ((contDiff_pTay (p + m + 1) L t₀ e q.val).comp hτ))
      have hΔm : ContDiff ℝ (p + m + 1 : ℕ) Δ_m :=
        ContDiff.sum fun q _ ↦ (contDiff_id.pow (p + q.val)).smul contDiff_const
      have hwm : ContDiff ℝ (p + m + 1 : ℕ) w_m := (contDiff_pTay (p + m + 1) L t₀ e m).comp hτ
      let Φ_aux : ℝ → (ℝ × (Fin r → E)) → ℝ → (ℝ × (Fin r → E)) := fun _ z s ↦
        (0, Φ_ext (τ s) ((Y_m s + z.1 • w_m s) + (Δ_m s + z.1 • η m n)) s -
          Φ_ext (τ s) (Y_m s + z.1 • w_m s) s)
      have hYz : ContDiff ℝ (p + m + 1 : ℕ)
          (fun x : ℝ × (ℝ × (Fin r → E)) × ℝ ↦ Y_m x.2.2 + x.2.1.1 • w_m x.2.2) :=
        (hYm.comp contDiff_snd.snd).add (contDiff_snd.fst.fst.smul (hwm.comp contDiff_snd.snd))
      have hΔz : ContDiff ℝ (p + m + 1 : ℕ)
          (fun x : ℝ × (ℝ × (Fin r → E)) × ℝ ↦ Δ_m x.2.2 + x.2.1.1 • η m n) :=
        (hΔm.comp contDiff_snd.snd).add (contDiff_snd.fst.fst.smul contDiff_const)
      have hΦ_aux : ContDiff ℝ (p + m + 1 : ℕ)
          (fun x : ℝ × (ℝ × (Fin r → E)) × ℝ ↦ Φ_aux x.1 x.2.1 x.2.2) :=
        contDiff_const.prodMk (((hΦ.of_le hpm_le).comp ((hτ.comp contDiff_snd.snd).prodMk
          ((hYz.add hΔz).prodMk contDiff_snd.snd))).sub ((hΦ.of_le hpm_le).comp
          ((hτ.comp contDiff_snd.snd).prodMk (hYz.prodMk contDiff_snd.snd))))
      have h0 := (iteratedDeriv_smul_increment_perturbation_zero (F := ℝ × (Fin r → E))
        (m := p + m) (by omega) le_rfl hΦ_aux (Y_base := fun _ ↦ (0, 0)) contDiff_const 0
        ((1 : ℝ), (0 : Fin r → E))).1 j (hj.trans (by omega))
      have hfn : (fun s : ℝ ↦ -s • (Φ_aux 0 ((0, 0) + (s ^ (p + m)) • ((1 : ℝ), 0)) s -
          Φ_aux 0 (0, 0) s)) = fun s ↦
          ((0 : ℝ), gBl p L t₀ Z Φ_ext e η (m + 1) n s - gBl p L t₀ Z Φ_ext e η m n s) :=
        funext fun s ↦ Prod.ext (by simp [Φ_aux]) <| by
          simp only [Φ_aux, Prod.smul_mk, smul_eq_mul, mul_one, smul_zero, Prod.mk_add_mk,
            add_zero, zero_add, zero_smul, Prod.mk_sub_mk, sub_self, gBl, psiBl, smul_sub]
          rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last, ← add_assoc]
          rfl
      have hjM : (j : WithTop ℕ∞) ≤ (M : ℕ) := by exact_mod_cast hj.trans (by omega : p + k₁ ≤ M)
      have hg1_cd := (contDiff_gBl p L t₀ hZ hΦ e η (m + 1) n).of_le hjM
      have hg0_cd := (contDiff_gBl p L t₀ hZ hΦ e η m n).of_le hjM
      rw [hfn, iteratedDeriv_inr_eq j (hg1_cd.sub hg0_cd)] at h0
      have hd_z : iteratedDeriv j (fun s ↦
          gBl p L t₀ Z Φ_ext e η (m + 1) n s - gBl p L t₀ Z Φ_ext e η m n s) 0 = 0 :=
        congrArg Prod.snd h0
      rw [iteratedDeriv_fun_sub hg1_cd.contDiffAt hg0_cd.contDiffAt, sub_eq_zero] at hd_z
      exact hd_z.trans (ih (Nat.lt_succ_iff.mp hlt) (by omega) j hj)

private noncomputable def fSm {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
    (p : ℕ) (Z : ℝ → ℝ → Fin r → E) (Φ_ext : ℝ → (Fin r → E) → ℝ → (Fin r → E))
    (d_coeff : ℕ → ℝ → Fin r → E) (e : ℕ → ℝ → Fin r → E) (m : ℕ) (t : ℝ) : Fin r → E :=
  d_coeff m t +
      (∑ q : Fin m, (((m - q.val).factorial : ℝ))⁻¹ • iteratedDeriv (m - q.val) (e q.val) t) +
    (((p + m).factorial : ℝ))⁻¹ •
      iteratedDeriv (p + m) (fun s ↦ psiSm p Z Φ_ext m ((t, fun q : Fin m ↦ e q.val t), s)) 0

private lemma fSm_congr {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ} (p : ℕ)
    (Z : ℝ → ℝ → Fin r → E) (Φ_ext : ℝ → (Fin r → E) → ℝ → (Fin r → E))
    (d_coeff : ℕ → ℝ → Fin r → E) {e₁ e₂ : ℕ → ℝ → Fin r → E} {m : ℕ} (he : ∀ q < m, e₁ q = e₂ q) :
    fSm p Z Φ_ext d_coeff e₁ m = fSm p Z Φ_ext d_coeff e₂ m := funext fun t ↦ by
  dsimp [fSm]
  rw [Finset.sum_congr rfl fun q _ ↦ by rw [he q.val q.isLt],
    show (fun q : Fin m ↦ e₁ q.val t) = fun q : Fin m ↦ e₂ q.val t from
      funext fun q ↦ by rw [he q.val q.isLt]]

private lemma contDiff_fSm {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {r p L m : ℕ}
    (hmL : m ≤ L) {Z : ℝ → ℝ → Fin r → E} {Φ_ext : ℝ → (Fin r → E) → ℝ → (Fin r → E)}
    {d_coeff e : ℕ → ℝ → Fin r → E} (hZ : ContDiff ℝ (p + 2 * L + 2 : ℕ) (Function.uncurry Z))
    (hΦ : ContDiff ℝ (p + 2 * L + 2 : ℕ) (fun x : ℝ × (Fin r → E) × ℝ ↦ Φ_ext x.1 x.2.1 x.2.2))
    (hd : ContDiff ℝ (2 * L + 2 - m : ℕ) (d_coeff m))
    (he : ∀ q < m, ContDiff ℝ (2 * L + 2 - q : ℕ) (e q)) :
    ContDiff ℝ (2 * L + 2 - m : ℕ) (fSm p Z Φ_ext d_coeff e m) := by
  have hsum_cd : ContDiff ℝ (2 * L + 2 - m : ℕ)
      (fun t ↦ ∑ q : Fin m,
        (((m - q.val).factorial : ℝ))⁻¹ • iteratedDeriv (m - q.val) (e q.val) t) :=
    ContDiff.sum fun q _ ↦ ContDiff.const_smul _ <| contDiff_iteratedDeriv_of_add
      (M := 2 * L + 2 - q.val)
      (Nat.le_of_eq (Nat.sub_add_sub_cancel (by omega) q.isLt.le)) (he q.val q.isLt)
  have he_tup : ContDiff ℝ (2 * L + 2 - m : ℕ) (fun t : ℝ ↦ (t, fun q : Fin m ↦ e q.val t)) :=
    contDiff_id.prodMk (contDiff_pi.mpr fun q ↦
      (he q.val q.isLt).of_le (by exact_mod_cast Nat.sub_le_sub_left q.isLt.le (2 * L + 2)))
  exact (hd.add hsum_cd).add (((contDiff_parametric_iteratedDeriv ((contDiff_psiSm p m hZ hΦ).of_le
    (by exact_mod_cast (by omega : (2 * L + 2 - m) + (p + m) ≤ p + 2 * L + 2)))).comp
    (he_tup.prodMk contDiff_const)).const_smul _)

private lemma continuous_ySub {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {r p : ℕ}
    (K : ℕ) {Z : ℝ → ℝ → Fin r → E} {e : ℕ → ℝ → Fin r → E} (hZ : Continuous (Function.uncurry Z))
    (he : ∀ q < K, ContDiff ℝ (0 : ℕ) (e q)) :
    Continuous (Function.uncurry (fun t h ↦ Z t h + ∑ q ∈ Finset.range K, (h ^ (p + q)) • e q t)) :=
  hZ.add (ContDiff.sum (s := Finset.range K) fun q hq ↦
    (contDiff_snd.pow (p + q)).smul ((he q (Finset.mem_range.mp hq)).comp contDiff_fst)).continuous

private def deltaBl {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ} (p L : ℕ)
    (η : ℕ → ℕ → Fin r → E) (h : ℝ) (n : ℕ) := ∑ q ∈ Finset.range L, (h ^ (p + q)) • η q n

private lemma norm_deltaBl_le {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℕ}
    (p L : ℕ) {η : ℕ → ℕ → Fin r → E} {C_η r_η h : ℝ} (hh0 : 0 ≤ h) (hh1 : h ≤ 1)
    (hη : ∀ q < L, ∀ n : ℕ, ‖η q n‖ ≤ C_η * r_η ^ n) (n : ℕ) :
    ‖deltaBl p L η h n‖ ≤ (L : ℝ) * C_η * r_η ^ n * h ^ p := by
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun _ ↦ h ^ p * (C_η * r_η ^ n))
    fun q hq ↦ ?_)).trans_eq (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hh0 _)]
  exact mul_le_mul (pow_le_pow_of_le_one hh0 hh1 (Nat.le_add_right p q))
    (hη q (Finset.mem_range.mp hq) n) (norm_nonneg _) (pow_nonneg hh0 p)

private lemma exists_inductive_stage_coefficients {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {r p L : ℕ} (hp : 1 ≤ p)
    {t₀ tFinal h_tube C_dec ρ : ℝ} (ht : t₀ < tFinal) (hh_tube : 0 < h_tube)
    (B P S : Matrix (Fin r) (Fin r) ℝ) (hPP : P * P = P) (hBP : B * P = P) (hPB : P * B = P)
    (hPS : P * S = 0) (h1BS : (1 - B) * S = 1 - P) (hC_dec : 1 ≤ C_dec) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1)
    (hPB_pow : ∀ n : ℕ, LinearMultistep.matrixInfNorm ((1 - P) * B ^ n) ≤ C_dec * ρ ^ n)
    {Z : ℝ → ℝ → Fin r → E} {Φ_ext : ℝ → (Fin r → E) → ℝ → (Fin r → E)}
    (hZ : ContDiff ℝ (p + 2 * L + 2 : ℕ) (Function.uncurry Z))
    (hΦ : ContDiff ℝ (p + 2 * L + 2 : ℕ) (fun x : ℝ × (Fin r → E) × ℝ ↦ Φ_ext x.1 x.2.1 x.2.2))
    {d_coeff : ℕ → ℝ → Fin r → E} (hd_cd : ∀ m ≤ L, ContDiff ℝ (2 * L + 2 - m : ℕ) (d_coeff m))
    (c : ℕ → Fin r → E) (k_top : ℕ) : k_top ≤ L →
    ∃ (e : ℕ → ℝ → Fin r → E) (η : ℕ → ℕ → Fin r → E) (C_η r_η : ℝ),
      0 ≤ C_η ∧ r_η ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ q < k_top, ContDiff ℝ (2 * L + 2 - q : ℕ) (e q) ∧ e q t₀ + η q 0 = c q ∧
        (∀ n : ℕ, ‖η q n‖ ≤ C_η * r_η ^ n ∧
          η q (n + 1) - stageAction B (η q n) = rBl p L t₀ Z Φ_ext e η q n) ∧
        ∀ t : ℝ, (e q t - stageAction B (e q t)) +
          (if q = 0 then 0 else fSm p Z Φ_ext d_coeff e q t) = 0) ∧
      (∀ t : ℝ, stageAction P (if k_top = 0 then 0 else fSm p Z Φ_ext d_coeff e k_top t) = 0) := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let J₀ : ℝ → (Fin r → E) →L[ℝ] (Fin r → E) := fun t ↦
    (fderiv ℝ (fun x : ℝ × (Fin r → E) × ℝ ↦ Φ_ext x.1 x.2.1 x.2.2) (t, Z t 0, 0)).comp
      ((0 : (Fin r → E) →L[ℝ] ℝ).prod
        ((ContinuousLinearMap.id ℝ (Fin r → E)).prod (0 : (Fin r → E) →L[ℝ] ℝ)))
  have hZ0_cd := (hZ.of_le (m := (p + 2 * L + 1 : ℕ)) (by exact_mod_cast Nat.le_succ _)).comp
    (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))))
  have hJ₀_cd : ContDiff ℝ (2 * L + 2 : ℕ) J₀ :=
    ((((hΦ : ContDiff ℝ ((p + 2 * L + 1 : ℕ) + 1 : ℕ) _).fderiv_right
      (m := (p + 2 * L + 1 : ℕ)) (by exact_mod_cast le_rfl)).comp
      (contDiff_id.prodMk (hZ0_cd.prodMk contDiff_const))).clm_comp contDiff_const).of_le
      (by exact_mod_cast (by omega : 2 * L + 2 ≤ p + 2 * L + 1))
  have hJ₀_eq : ∀ t : ℝ, fderiv ℝ (fun Y ↦ Φ_ext t Y 0) (Z t 0) = J₀ t := fun t ↦
    (fderiv_state_slice_eq (hΦ.of_le (by exact_mod_cast (by omega : 1 ≤ p + 2 * L + 2)))
      t (Z t 0) 0).fderiv
  induction k_top with
  | zero =>
    exact fun _ ↦ ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, 0, 1 / 2, le_rfl, ⟨by norm_num, by norm_num⟩,
      fun q hq ↦ (Nat.not_lt_zero q hq).elim, fun _ ↦ by simp⟩
  | succ k ih =>
    intro hk1L
    have hkL : k < L := Nat.lt_of_succ_le hk1L
    obtain ⟨e_prev, η_prev, C_prev, r_prev, hC_prev, hr_prev, hprev_all, hP_Fk⟩ := ih hkL.le
    have he_cd : ∀ q < k, ContDiff ℝ (2 * L + 2 - q : ℕ) (e_prev q) := fun q hq ↦ (hprev_all q hq).1
    let F_k : ℝ → Fin r → E := fun t ↦ if k = 0 then 0 else fSm p Z Φ_ext d_coeff e_prev k t
    have hFk_cd : ContDiff ℝ (2 * L + 2 - k : ℕ) F_k := by
      rcases eq_or_ne k 0 with rfl | hk0
      · simpa [F_k] using (contDiff_const : ContDiff ℝ _ (fun _ : ℝ ↦ (0 : Fin r → E)))
      · rw [show F_k = fSm p Z Φ_ext d_coeff e_prev k from funext fun t ↦ by simp [F_k, hk0]]
        exact contDiff_fSm hkL.le hZ hΦ (hd_cd k hkL.le) he_cd
    let v_k : ℝ → Fin r → E := fun t ↦ -stageAction S (F_k t)
    have hvk_cd : ContDiff ℝ (2 * L + 2 - k : ℕ) v_k :=
      ((stageActionCLM (E := E) S).contDiff.comp hFk_cd).neg
    have hvk_props := fun t : ℝ ↦ stageAction_group_inv_props hPS h1BS (hP_Fk t)
    obtain ⟨C_β, hC_β_nn, hC_β_bd⟩ := boundary_layer_jet_deriv_bound
      (M := p + 2 * L + 2) (k := k) (t₀ := t₀) (tFinal := tFinal) (h₁ := h_tube)
      (r₀ := r_prev) (C_η := C_prev) ht hh_tube hr_prev hC_prev
      (contDiff_psiBl p L t₀ hZ hΦ e_prev k) (fun _ _ ↦ by simp [psiBl])
      (η := fun q : Fin k ↦ η_prev q.val) (deg := fun q : Fin k ↦ p + q.val)
      (fun q n ↦ ((hprev_all q.val q.isLt).2.2.1 n).1) (p + k) (by omega)
    obtain ⟨C_poly, hC_poly_ge, r_R, hr_R_sub, hpoly_bd⟩ :=
      poly_geometric_le_geometric hr_prev (p + k)
    have hRk_bd : ∀ n : ℕ, ‖rBl p L t₀ Z Φ_ext e_prev η_prev k n‖ ≤
        ((((p + k).factorial : ℝ))⁻¹ * C_β * C_poly) * r_R ^ n := fun n ↦ by
      have h0 := hC_β_bd n 0 ⟨le_rfl, hh_tube.le⟩ (by simp [ht.le])
      dsimp [rBl]
      rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact ((mul_le_mul_of_nonneg_left h0 (by positivity)).trans (mul_le_mul_of_nonneg_left
        (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hpoly_bd n) hC_β_nn)
        (by positivity))).trans_eq (by ring)
    obtain ⟨η_k, C_ηk, r_ηk, hC_ηk, hr_ηk, hηk_rec, _, h1P_ηk0, hηk_bd⟩ :=
      exists_decaying_stage_recurrence B P hPP hBP hPB hC_dec hρ hPB_pow
        (rBl p L t₀ Z Φ_ext e_prev η_prev k) (by positivity)
        ⟨lt_trans hr_prev.1 hr_R_sub.1, hr_R_sub.2⟩ hRk_bd (c k - v_k t₀)
    let A_op : ℝ → (Fin r → E) →L[ℝ] (Fin r → E) := fun t ↦ (stageActionCLM P).comp (J₀ t)
    have hJ_le : ContDiff ℝ (2 * L + 1 - k : ℕ) J₀ :=
      hJ₀_cd.of_le (by exact_mod_cast (by omega : 2 * L + 1 - k ≤ 2 * L + 2))
    have hA_cd : ContDiff ℝ (2 * L + 1 - k : ℕ) A_op := contDiff_const.clm_comp hJ_le
    let N_prev_k : ℝ → Fin r → E := fun t ↦ (((p + k + 1).factorial : ℝ))⁻¹ •
      iteratedDeriv (p + k + 1)
        (fun s ↦ psiSm p Z Φ_ext k ((t, fun q : Fin k ↦ e_prev q.val t), s)) 0
    have hN_prev_cd : ContDiff ℝ (2 * L + 1 - k : ℕ) N_prev_k := by
      have he_tup : ContDiff ℝ (2 * L + 1 - k : ℕ)
          (fun t : ℝ ↦ (t, fun q : Fin k ↦ e_prev q.val t)) :=
        contDiff_id.prodMk (contDiff_pi.mpr fun q ↦ (he_cd q.val q.isLt).of_le
          (by exact_mod_cast (Nat.sub_le_sub_left q.isLt.le (2 * L + 2) |>.trans' (by omega))))
      exact ((contDiff_parametric_iteratedDeriv ((contDiff_psiSm p k hZ hΦ).of_le
        (by exact_mod_cast (by omega : (2 * L + 1 - k) + (p + k + 1) ≤ p + 2 * L + 2)))).comp
        (he_tup.prodMk contDiff_const)).const_smul _
    let sum_prev_k : ℝ → Fin r → E := fun t ↦
      ∑ q : Fin k,
        (((k + 1 - q.val).factorial : ℝ))⁻¹ • iteratedDeriv (k + 1 - q.val) (e_prev q.val) t
    have hsum_prev_cd : ContDiff ℝ (2 * L + 1 - k : ℕ) sum_prev_k :=
      ContDiff.sum fun q _ ↦ ContDiff.const_smul _ <| contDiff_iteratedDeriv_of_add
        (M := 2 * L + 2 - q.val) (by
          have := q.isLt
          omega) (he_cd q.val q.isLt)
    have hdvk_cd : ContDiff ℝ (2 * L + 1 - k : ℕ) (deriv v_k) := by
      simpa [iteratedDeriv_one] using contDiff_iteratedDeriv_of_add
        (n := 2 * L + 1 - k) (k := 1) (M := 2 * L + 2 - k) (by omega) hvk_cd
    let b_rhs : ℝ → Fin r → E := fun t ↦
      stageAction P (J₀ t (v_k t) - d_coeff (k + 1) t - deriv v_k t - sum_prev_k t - N_prev_k t)
    have hb_cd : ContDiff ℝ (2 * L + 1 - k : ℕ) b_rhs :=
      (stageActionCLM (E := E) P).contDiff.comp (((((hJ_le.clm_apply
        (hvk_cd.of_le (by exact_mod_cast (by omega : 2 * L + 1 - k ≤ 2 * L + 2 - k)))).sub
        ((hd_cd (k + 1) hk1L).of_le (by exact_mod_cast
          (by omega : 2 * L + 1 - k ≤ 2 * L + 2 - (k + 1))))).sub
        hdvk_cd).sub hsum_prev_cd).sub hN_prev_cd)
    obtain ⟨u_k, huk_init, huk_cd_raw, huk_deriv, huk_proj⟩ :=
      exists_stage_projected_linear_ode (2 * L + 1 - k) hA_cd hb_cd P t₀
        (stageAction P (c k - η_k 0)) (stageAction_idem_of_mul hPP _)
        (fun t Y ↦ stageAction_idem_of_mul hPP (J₀ t Y)) (fun _ ↦ stageAction_idem_of_mul hPP _)
    have huk_cd : ContDiff ℝ (2 * L + 2 - k : ℕ) u_k :=
      huk_cd_raw.of_le (by exact_mod_cast (by omega : 2 * L + 2 - k ≤ 2 * L + 1 - k + 1))
    let e_k : ℝ → Fin r → E := fun t ↦ u_k t + v_k t
    let e_next : ℕ → ℝ → Fin r → E := Function.update e_prev k e_k
    let η_next : ℕ → ℕ → Fin r → E := Function.update η_prev k η_k
    have he_agrees : ∀ q < k, e_next q = e_prev q := fun q hq ↦
      Function.update_of_ne (by omega) e_k e_prev
    have hη_agrees : ∀ q < k, η_next q = η_prev q := fun q hq ↦
      Function.update_of_ne (by omega) η_k η_prev
    have he_at_k : e_next k = e_k := Function.update_self k e_k e_prev
    have hη_at_k : η_next k = η_k := Function.update_self k η_k η_prev
    have hC_next : 0 ≤ max C_prev C_ηk := le_max_of_le_left hC_prev
    refine ⟨e_next, η_next, max C_prev C_ηk, max r_prev r_ηk, hC_next,
      ⟨lt_of_lt_of_le hr_prev.1 (le_max_left _ _), max_lt hr_prev.2 hr_ηk.2⟩,
      fun q hq ↦ ?_, fun t ↦ ?_⟩
    · rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hqk | rfl
      · obtain ⟨hq_cd, hq_init, hq_η, hq_alg⟩ := hprev_all q hqk
        refine ⟨he_agrees q hqk ▸ hq_cd,
          (he_agrees q hqk).symm ▸ (hη_agrees q hqk).symm ▸ hq_init, fun n ↦ ⟨?_, ?_⟩, fun t ↦ ?_⟩
        · exact (hη_agrees q hqk).symm ▸ (hq_η n).1.trans (mul_le_mul (le_max_left _ _)
            (pow_le_pow_left₀ hr_prev.1.le (le_max_left _ _) n) (pow_nonneg hr_prev.1.le n) hC_next)
        · rw [hη_agrees q hqk, rBl_congr p L t₀ Z Φ_ext
            (fun i hi ↦ he_agrees i (hi.trans hqk)) (fun i hi ↦ hη_agrees i (hi.trans hqk)) n]
          exact (hq_η n).2
        · rw [he_agrees q hqk]
          rcases eq_or_ne q 0 with rfl | hq0
          · simpa using hq_alg t
          · simp only [hq0, ↓reduceIte,
              fSm_congr p Z Φ_ext d_coeff (fun i hi ↦ he_agrees i (hi.trans hqk))]
            simpa [hq0] using hq_alg t
      · refine ⟨he_at_k ▸ huk_cd.add hvk_cd, ?_, fun n ↦ ⟨?_, ?_⟩, fun t ↦ ?_⟩
        · rw [he_at_k, hη_at_k, show e_k t₀ = stageAction P (c q - η_k 0) + v_k t₀ by
            simp only [e_k, huk_init]]
          exact stageAction_initial_split_eq P (hvk_props t₀).1 h1P_ηk0
        · exact hη_at_k.symm ▸ (hηk_bd n).trans (mul_le_mul (le_max_right _ _)
            (pow_le_pow_left₀ hr_ηk.1.le (le_max_right _ _) n) (pow_nonneg hr_ηk.1.le n) hC_next)
        · rw [hη_at_k, rBl_congr p L t₀ Z Φ_ext he_agrees hη_agrees n]
          exact hηk_rec n
        · have hF_eq : (if q = 0 then 0 else fSm p Z Φ_ext d_coeff e_next q t) = F_k t := by
            rcases eq_or_ne q 0 with rfl | hk0
            · simp [F_k]
            · simp only [hk0, ↓reduceIte, F_k, fSm_congr p Z Φ_ext d_coeff he_agrees]
          rw [he_at_k, hF_eq, show e_k t - stageAction B (e_k t) = v_k t - stageAction B (v_k t) by
            dsimp [e_k]
            rw [stageAction_add, ← huk_proj t, ← stageAction_mul, hBP]
            abel]
          exact (hvk_props t).2
    · simp only [Nat.succ_ne_zero, ↓reduceIte]
      dsimp [fSm]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, Nat.add_sub_cancel_left, Nat.factorial_one,
        Nat.cast_one, inv_one, one_smul, iteratedDeriv_one]
      have hderiv_ek : deriv (e_next k) t = deriv u_k t + deriv v_k t := by
        rw [he_at_k]
        exact ((huk_deriv t).differentiableAt.hasDerivAt.add
          ((hvk_cd.of_le (by exact_mod_cast (by omega : 1 ≤ 2 * L + 2 - k))).differentiable_one
            t).hasDerivAt).deriv
      let W_rhs : Fin r → E := J₀ t (u_k t) +
        (J₀ t (v_k t) - d_coeff (k + 1) t - deriv v_k t - sum_prev_k t - N_prev_k t)
      have hderiv_uk : deriv u_k t = stageAction P W_rhs := by
        rw [(huk_deriv t).deriv]
        dsimp [A_op, b_rhs, W_rhs]
        rw [ContinuousLinearMap.comp_apply, stageActionCLM_apply, ← stageAction_add]
      have hjet_succ := (iteratedDeriv_psiSm_succ hp (by omega : p + k + 1 ≤ p + 2 * L + 2)
        hZ hΦ t (fun q : Fin (k + 1) ↦ e_next q.val t)).2
      rw [show (fun q : Fin k ↦ e_next (q.castSucc).val t) = fun q : Fin k ↦ e_prev q.val t from
          funext fun q ↦ by rw [Fin.val_castSucc, he_agrees q.val q.isLt],
        show e_next (Fin.last k).val t = u_k t + v_k t by rw [Fin.val_last, he_at_k],
        hJ₀_eq t, map_add] at hjet_succ
      rw [Finset.sum_congr rfl fun x : Fin k ↦ fun _ ↦ by rw [he_agrees x.val x.isLt],
        hderiv_ek, ← Nat.add_assoc p k 1, hjet_succ]
      change stageAction P (d_coeff (k + 1) t + (sum_prev_k t + (deriv u_k t + deriv v_k t)) +
        (-(J₀ t (u_k t) + J₀ t (v_k t)) + N_prev_k t)) = 0
      rw [hderiv_uk, show d_coeff (k + 1) t + (sum_prev_k t + (stageAction P W_rhs + deriv v_k t)) +
            (-(J₀ t (u_k t) + J₀ t (v_k t)) + N_prev_k t) =
          stageAction P W_rhs + (d_coeff (k + 1) t + sum_prev_k t + deriv v_k t -
            J₀ t (u_k t) - J₀ t (v_k t) + N_prev_k t) by abel,
        stageAction_add, stageAction_idem_of_mul hPP, ← stageAction_add,
        show W_rhs + (d_coeff (k + 1) t + sum_prev_k t + deriv v_k t -
            J₀ t (u_k t) - J₀ t (v_k t) + N_prev_k t) = 0 by
          dsimp [W_rhs]
          abel, stageAction_zero]

/-- **Hairer–Nørsett–Wanner asymptotic global error expansion for general linear methods**
(Section III.9, Theorem 9.1): for a strictly stable $r$-stage general linear method $G$ ($r \ge 1$)
with local defect $O(h^{p+1})$ and order-$p$, length-$L$ starting expansion, there exist $h^*$ and
$C^{L+1}$ profiles $e_0, \dots, e_{L-1}$ giving an $O(h^{p+L})$ global error expansion. -/
theorem GeneralLinearMethod.exists_asymptotic_global_error_expansion
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r p : ℕ} (L : ℕ) (G : GeneralLinearMethod r E)
    {Z : ℝ → ℝ → Fin r → E} {Y₀ : ℝ → Fin r → E}
    {Ω : Set (ℝ × (Fin r → E) × ℝ)}
    {t₀ tFinal h₀ C_loc C_init : ℝ}
    (hr : 1 ≤ r) (hp : 1 ≤ p) (ht : t₀ < tFinal) (hh₀ : 0 < h₀)
    (hstab : G.IsStrictlyStable)
    (hΩ_open : IsOpen Ω)
    (hΩ_curve : ∀ t ∈ Set.Icc t₀ tFinal, (t, Z t 0, (0 : ℝ)) ∈ Ω)
    (hZ_smooth : ContDiff ℝ (p + 2 * L + 2 : ℕ) (Function.uncurry Z))
    (hΦ_smooth : ContDiffOn ℝ (p + 2 * L + 2 : ℕ)
      (fun x : ℝ × (Fin r → E) × ℝ ↦ G.increment x.1 x.2.1 x.2.2) Ω)
    (hloc : ∀ t ∈ Set.Icc t₀ tFinal, ∀ h ∈ Set.Ioc (0 : ℝ) h₀,
      t + (r : ℝ) * h ≤ tFinal →
      ‖Z (t + h) h - G.step t h (Z t h)‖ ≤ C_loc * h ^ (p + 1))
    (hinit : HasStageStartingExpansion p L Z Y₀ t₀ h₀ C_init) :
    ∃ (hStar : ℝ) (e : ℕ → ℝ → Fin r → E),
      hStar ∈ Set.Ioc (0 : ℝ) h₀ ∧
      (∀ q < L, ContDiff ℝ (L + 1 : ℕ) (e q)) ∧
      ∀ δ > (0 : ℝ), ∃ C_rem ≥ (0 : ℝ),
        ∀ h ∈ Set.Ioc (0 : ℝ) hStar, ∀ N : ℕ,
          t₀ + δ ≤ t₀ + (N : ℝ) * h →
          t₀ + ((N + (r - 1) : ℕ) : ℝ) * h ≤ tFinal →
          ‖G.trajectory t₀ h (Y₀ h) N - Z (t₀ + (N : ℝ) * h) h -
            ∑ q ∈ Finset.range L, (h ^ (p + q)) • e q (t₀ + (N : ℝ) * h)‖ ≤
            C_rem * h ^ (p + L) := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨⟨K, hK_ge1, hK_pow⟩, _, _⟩ := GeneralLinearMethod.isStrictlyStable_iff.mp hstab
  obtain ⟨P, S, C_dec, ρ, hPP, hBP, hPB, hPS, _, h1BS, _, hC_dec, hρ, hPB_pow⟩ :=
    hstab.exists_spectral_split hr
  obtain ⟨c, R₀, hc_init⟩ := hasStageStartingExpansion_iff.mp hinit
  have hZ0_cd := hZ_smooth.comp (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ))))
  obtain ⟨ρ_tube, h_tube, L_Φ, Φ_ext, hρ_pos, hh_tube_mem, hL_Φ_nn, hΦ_ext_cd, hΦ_agree,
    hΦ_lip⟩ := exists_smooth_tube_extension (p + 2 * L + 2) (by omega) ht hh₀ hΩ_open
      hZ0_cd hΩ_curve hΦ_smooth
  obtain ⟨h₁, hh₁_mem, hh₁_Z⟩ := exists_step_bound_of_zero_trace
    (W := fun t h ↦ Z t h - Z t 0) (t₀ := t₀) (tFinal := tFinal)
    (hZ_smooth.continuous.sub (hZ0_cd.continuous.comp continuous_fst))
    (fun _ ↦ sub_self _) hh_tube_mem.1 (half_pos hρ_pos)
  let B : Matrix (Fin r) (Fin r) ℝ := G.propMatrix
  let D_ext : ℝ → ℝ → Fin r → E := fun t h ↦
    Z (t + h) h - (stageAction B (Z t h) + h • Φ_ext t (Z t h) h)
  have hD_ext_cd : ContDiff ℝ (p + 2 * L + 2 : ℕ) (Function.uncurry D_ext) :=
    (hZ_smooth.comp ((contDiff_fst.add contDiff_snd).prodMk contDiff_snd)).sub
      (((stageActionCLM (E := E) B).contDiff.comp hZ_smooth).add (contDiff_snd.smul
        (hΦ_ext_cd.comp (contDiff_fst.prodMk (hZ_smooth.prodMk contDiff_snd)))))
  have hD_zero := iteratedDeriv_defect_eq_zero_on_Icc hr ht hh₁_mem.1
    (hD_ext_cd.of_le (by exact_mod_cast (by omega : p + 1 ≤ p + 2 * L + 2)))
    fun t ht_mem h hh htr ↦ by
      rw [show D_ext t h = Z (t + h) h - G.step t h (Z t h) by
        dsimp [D_ext, B]
        rw [(hΦ_agree t ht_mem (Z t h) ((hh₁_Z t ht_mem h ⟨hh.1.le, hh.2⟩).trans (by linarith))
          h ⟨by linarith [hh.1, hh_tube_mem.1], hh.2.trans hh₁_mem.2⟩).2,
          GeneralLinearMethod.step_apply]]
      exact hloc t ht_mem h ⟨hh.1, hh.2.trans (hh₁_mem.2.trans hh_tube_mem.2)⟩ htr
  let d_coeff := fun m t ↦ (((p + m).factorial : ℝ))⁻¹ • iteratedDeriv (p + m) (D_ext t) 0
  have hd_cd : ∀ m ≤ L, ContDiff ℝ (2 * L + 2 - m : ℕ) (d_coeff m) := fun m hmL ↦
    ((contDiff_parametric_iteratedDeriv (hD_ext_cd.of_le
      (by exact_mod_cast (by omega : (2 * L + 2 - m) + (p + m) ≤ p + 2 * L + 2)))).comp
      (contDiff_id.prodMk contDiff_const)).const_smul _
  obtain ⟨e, η, C_η, r_η, hC_η, hr_η, h_ind, hP_FL⟩ :=
    exists_inductive_stage_coefficients hp ht hh_tube_mem.1 B P S
      hPP hBP hPB hPS h1BS hC_dec hρ hPB_pow hZ_smooth hΦ_ext_cd hd_cd c L le_rfl
  have he_cd : ∀ q < L, ContDiff ℝ (2 * L + 2 - q : ℕ) (e q) := fun q hq ↦ (h_ind q hq).1
  have hη_bd : ∀ q < L, ∀ n : ℕ, ‖η q n‖ ≤ C_η * r_η ^ n := fun q hq n ↦ ((h_ind q hq).2.2.1 n).1
  let F_L : ℝ → Fin r → E := fun t ↦ if L = 0 then 0 else fSm p Z Φ_ext d_coeff e L t
  let v_L : ℝ → Fin r → E := fun t ↦ -stageAction S (F_L t)
  have hvL_cd : ContDiff ℝ (L + 2 : ℕ) v_L := by
    have hFL_cd : ContDiff ℝ (L + 2 : ℕ) F_L := by
      rcases eq_or_ne L 0 with rfl | hL0
      · simpa [F_L] using (contDiff_const : ContDiff ℝ (2 : ℕ) (fun _ : ℝ ↦ (0 : Fin r → E)))
      · rw [show F_L = fSm p Z Φ_ext d_coeff e L from funext fun t ↦ by simp [F_L, hL0]]
        exact (contDiff_fSm le_rfl hZ_smooth hΦ_ext_cd (hd_cd L le_rfl) he_cd).of_le
          (by exact_mod_cast (by omega : L + 2 ≤ 2 * L + 2 - L))
    exact ((stageActionCLM (E := E) S).contDiff.comp hFL_cd).neg
  let e_f : ℕ → ℝ → Fin r → E := Function.update e L v_L
  have hef_lt : ∀ q < L, e_f q = e q := fun q hq ↦ Function.update_of_ne (by omega) v_L e
  have hef_L : e_f L = v_L := Function.update_self L v_L e
  have hef_cd : ∀ q ≤ L, ContDiff ℝ (L + 2 : ℕ) (e_f q) := fun q hq ↦ by
    rcases lt_or_eq_of_le hq with h | rfl
    · exact hef_lt q h ▸ (he_cd q h).of_le (by exact_mod_cast (by omega : L + 2 ≤ 2 * L + 2 - q))
    · exact hef_L ▸ hvL_cd
  have hef_alg : ∀ q ≤ L, ∀ t : ℝ, (e_f q t - stageAction B (e_f q t)) +
      (if q = 0 then 0 else fSm p Z Φ_ext d_coeff e_f q t) = 0 := fun q hq t ↦ by
    have hf_eq : (if q = 0 then 0 else fSm p Z Φ_ext d_coeff e_f q t) =
        (if q = 0 then 0 else fSm p Z Φ_ext d_coeff e q t) := by
      rcases eq_or_ne q 0 with rfl | hq0
      · simp
      · simp only [hq0, ↓reduceIte,
          fSm_congr p Z Φ_ext d_coeff (fun i hi ↦ hef_lt i (hi.trans_le hq))]
    rw [hf_eq]
    rcases lt_or_eq_of_le hq with hlt | rfl
    · exact hef_lt q hlt ▸ (h_ind q hlt).2.2.2 t
    · exact hef_L ▸ (stageAction_group_inv_props hPS h1BS (hP_FL t)).2
  let ySm_f := fun t h ↦ Z t h + ∑ q ∈ Finset.range (L + 1), (h ^ (p + q)) • e_f q t
  have hySm_cont := continuous_ySub (p := p) (L + 1) hZ_smooth.continuous fun q hq ↦
    (hef_cd q (Nat.lt_succ_iff.mp hq)).of_le (by exact_mod_cast Nat.zero_le _)
  obtain ⟨M_vL, hMvL_nn, hMvL_le⟩ := exists_nonneg_bound_on_compact
    (isCompact_Icc (a := t₀) (b := tFinal)) hvL_cd.continuous
  obtain ⟨h_a, hha_mem, hha_sm⟩ := exists_step_bound_of_zero_trace
    (W := fun t h ↦ ySm_f t h - Z t 0) (t₀ := t₀) (tFinal := tFinal)
    (hySm_cont.sub (hZ0_cd.continuous.comp continuous_fst))
    (fun _ ↦ by
      dsimp [ySm_f]
      rw [Finset.sum_eq_zero fun q _ ↦ by rw [zero_pow (by omega : p + q ≠ 0), zero_smul],
        add_zero, sub_self]) hh₁_mem.1 (by positivity : 0 < ρ_tube / 4)
  let h₂ : ℝ := min (min h_a 1) (ρ_tube / (4 * ((L : ℝ) * C_η + 1)))
  have hh₂_pos : 0 < h₂ := lt_min (lt_min hha_mem.1 zero_lt_one) (div_pos hρ_pos (by positivity))
  have hh₂_one : h₂ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hh₂_tube : h₂ ≤ h_tube :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans (hha_mem.2.trans hh₁_mem.2)
  let K_th : Set (ℝ × ℝ) := Set.Icc t₀ tFinal ×ˢ Set.Icc (0 : ℝ) h₂
  have hK_th : IsCompact K_th := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C_unif, hC_unif_nn, hsm_bd⟩ : ∃ C_unif ≥ (0 : ℝ), ∀ t ∈ Set.Icc t₀ tFinal,
      ∀ h ∈ Set.Ioc (0 : ℝ) h₂,
        ‖ySm_f (t + h) h - (stageAction B (ySm_f t h) + h • Φ_ext t (ySm_f t h) h)‖ ≤
          C_unif * h ^ (p + L + 1) := by
    obtain ⟨B_D, hB_D_nn, hB_D_le⟩ := exists_nonneg_bound_on_compact hK_th
      (contDiff_parametric_iteratedDeriv (hD_ext_cd.of_le
        (by exact_mod_cast (by omega : (L + 1) + (p + L + 1) ≤ p + 2 * L + 2)))).continuous
    have he_shift : ∀ q : Fin (L + 1), ∃ C_q ≥ (0 : ℝ), ∀ t ∈ Set.Icc t₀ tFinal,
        ∀ h ∈ Set.Ioc (0 : ℝ) h₂,
          ‖(h ^ (p + q.val)) • (e_f q.val (t + h) - stageAction B (e_f q.val t)) -
            ((h ^ (p + q.val)) • (e_f q.val t - stageAction B (e_f q.val t)) +
              ∑ s ∈ Finset.Icc 1 (L - q.val),
                ((h ^ (p + q.val + s)) / (s.factorial : ℝ)) • iteratedDeriv s (e_f q.val) t)‖ ≤
          C_q * h ^ (p + L + 1) := fun q ↦ by
      obtain ⟨C_q, hCq_nn, hCq⟩ := pow_smul_shift_sub_taylor_bound (p + q.val) (L - q.val)
        ((hef_cd q.val (Nat.lt_succ_iff.mp q.isLt)).of_le
          (by exact_mod_cast (by omega : L - q.val + 1 ≤ L + 2)))
        (stageActionCLM B) (t₀ := t₀) (tFinal := tFinal) hh₂_pos
      exact ⟨C_q, hCq_nn, fun t ht_mem h hh ↦ by
        simpa [show p + q.val + (L - q.val) + 1 = p + L + 1 by omega] using hCq t ht_mem h hh⟩
    have he_vec_cont : Continuous (fun t : ℝ ↦ (t, fun q : Fin (L + 1) ↦ e_f q.val t)) :=
      continuous_id.prodMk (continuous_pi fun q ↦
        (hef_cd q.val (Nat.lt_succ_iff.mp q.isLt)).continuous)
    obtain ⟨B_Ψ, hB_Ψ_nn, hB_Ψ_le⟩ := exists_nonneg_bound_on_compact hK_th
      ((contDiff_parametric_iteratedDeriv ((contDiff_psiSm p (L + 1) hZ_smooth hΦ_ext_cd).of_le
        (by exact_mod_cast (by omega : (L + 1) + (p + L + 1) ≤ p + 2 * L + 2)))).continuous.comp
        ((he_vec_cont.comp continuous_fst).prodMk continuous_snd))
    refine ⟨B_D / ((p + L + 1).factorial : ℝ) + (∑ q : Fin (L + 1), (he_shift q).choose) +
      B_Ψ / ((p + L + 1).factorial : ℝ), add_nonneg (add_nonneg (by positivity)
      (Finset.sum_nonneg fun q _ ↦ (he_shift q).choose_spec.1)) (by positivity),
      fun t ht_mem h hh ↦ ?_⟩
    let S_D : Fin r → E := ∑ m ∈ Finset.Icc 1 L, (h ^ (p + m)) • d_coeff m t
    let S_e0 := ∑ q ∈ Finset.range (L + 1), (h ^ (p + q)) • (e_f q t - stageAction B (e_f q t))
    let S_ed : Fin r → E := ∑ q ∈ Finset.range (L + 1), ∑ s ∈ Finset.Icc 1 (L - q),
      ((h ^ (p + q + s)) / (s.factorial : ℝ)) • iteratedDeriv s (e_f q) t
    let S_Ψ : Fin r → E := ∑ m ∈ Finset.Icc 1 L, (h ^ (p + m)) • ((((p + m).factorial : ℝ))⁻¹ •
      iteratedDeriv (p + m) (fun s ↦ psiSm p Z Φ_ext m ((t, fun q : Fin m ↦ e_f q.val t), s)) 0)
    have hcancel_poly : S_D + (S_e0 + S_ed) + S_Ψ = 0 := by
      have hreindex : S_ed = ∑ m ∈ Finset.Icc 1 L, (h ^ (p + m)) •
          ∑ q : Fin m,
            (((m - q.val).factorial : ℝ))⁻¹ • iteratedDeriv (m - q.val) (e_f q.val) t := by
        dsimp [S_ed]
        rw [Finset.sum_range_succ, Nat.sub_self, show Finset.Icc 1 0 = ∅ by simp, Finset.sum_empty,
          add_zero, Finset.sum_congr rfl fun q _ ↦ sum_Icc_one_eq_sum_range (L - q) _,
          sum_range_triangle_swap L, sum_Icc_one_eq_sum_range L]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Fin.sum_univ_eq_sum_range (fun q ↦ (((k + 1 - q).factorial : ℝ))⁻¹ •
          iteratedDeriv (k + 1 - q) (e_f q) t) (k + 1), Finset.smul_sum]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqk : q ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        rw [show k - q + 1 = k + 1 - q by omega,
          show p + q + (k + 1 - q) = p + (k + 1) by omega, smul_smul, div_eq_mul_inv]
      have ha0 := hef_alg 0 (Nat.zero_le L) t
      simp only [↓reduceIte, add_zero] at ha0
      rw [show S_D + (S_e0 + S_ed) + S_Ψ = S_e0 + (S_D + S_ed + S_Ψ) by abel,
        show S_e0 = ∑ m ∈ Finset.Icc 1 L, (h ^ (p + m)) • (e_f m t - stageAction B (e_f m t)) by
          dsimp [S_e0]
          rw [Finset.sum_range_succ', ha0, smul_zero, add_zero, sum_Icc_one_eq_sum_range], hreindex]
      dsimp [S_D, S_Ψ]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      simp only [Finset.mem_Icc] at hm
      rw [← smul_add, ← smul_add, ← smul_add]
      have hm_c := hef_alg m hm.2 t
      simp only [show m ≠ 0 by omega, ↓reduceIte, fSm] at hm_c
      rw [hm_c, smul_zero]
    let rem₁ : Fin r → E := D_ext t h - S_D
    let rem₂ : Fin r → E := ∑ q ∈ Finset.range (L + 1),
      ((h ^ (p + q)) • (e_f q (t + h) - stageAction B (e_f q t)) -
        ((h ^ (p + q)) • (e_f q t - stageAction B (e_f q t)) + ∑ s ∈ Finset.Icc 1 (L - q),
          ((h ^ (p + q + s)) / (s.factorial : ℝ)) • iteratedDeriv s (e_f q) t))
    let rem₃ : Fin r → E :=
      psiSm p Z Φ_ext (L + 1) ((t, fun q : Fin (L + 1) ↦ e_f q.val t), h) - S_Ψ
    have hres_decomp : ySm_f (t + h) h - (stageAction B (ySm_f t h) + h • Φ_ext t (ySm_f t h) h) =
        rem₁ + rem₂ + rem₃ := by
      have hB_y : stageAction B (ySm_f t h) = stageAction B (Z t h) +
          ∑ q ∈ Finset.range (L + 1), (h ^ (p + q)) • stageAction B (e_f q t) := by
        dsimp [ySm_f]
        rw [stageAction_add, stageAction_finset_sum_eq]
        exact congrArg _ (Finset.sum_congr rfl fun q _ ↦ stageAction_smul B _ _)
      have hsum_e : (∑ q ∈ Finset.range (L + 1), (h ^ (p + q)) • e_f q (t + h)) -
          (∑ q ∈ Finset.range (L + 1), (h ^ (p + q)) • stageAction B (e_f q t)) = ∑ q ∈
          Finset.range (L + 1), (h ^ (p + q)) • (e_f q (t + h) - stageAction B (e_f q t)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun q _ ↦ (smul_sub _ _ _).symm
      have hpsi_eq : -(h • Φ_ext t (ySm_f t h) h) + h • Φ_ext t (Z t h) h =
          psiSm p Z Φ_ext (L + 1) ((t, fun q : Fin (L + 1) ↦ e_f q.val t), h) := by
        dsimp [psiSm, ySm_f]
        rw [Fin.sum_univ_eq_sum_range (fun q ↦ (h ^ (p + q)) • e_f q t) (L + 1), neg_smul, smul_sub]
        abel
      calc
        ySm_f (t + h) h - (stageAction B (ySm_f t h) + h • Φ_ext t (ySm_f t h) h)
            = (D_ext t h + (∑ q ∈ Finset.range (L + 1), (h ^ (p + q)) •
                (e_f q (t + h) - stageAction B (e_f q t))) + psiSm p Z Φ_ext (L + 1)
                ((t, fun q : Fin (L + 1) ↦ e_f q.val t), h)) - (S_D + (S_e0 + S_ed) + S_Ψ) := by
            rw [hcancel_poly, sub_zero]
            dsimp [ySm_f]
            rw [hB_y, show D_ext t h = Z (t + h) h - (stageAction B (Z t h) + h • Φ_ext t (Z t h) h)
              from rfl, ← hsum_e, ← hpsi_eq]
            abel
        _ = rem₁ + rem₂ + rem₃ := by
            dsimp [rem₁, rem₂, rem₃, S_e0, S_ed]
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
            abel
    have hb₁ : ‖rem₁‖ ≤ (B_D / ((p + L + 1).factorial : ℝ)) * h ^ (p + L + 1) :=
      taylor_at_zero_vanish_Icc hh.1.le ((hD_ext_cd.of_le (by exact_mod_cast
        (by omega : p + L + 1 ≤ p + 2 * L + 2))).comp (contDiff_const.prodMk contDiff_id))
        (hD_zero t ht_mem) fun s hs ↦ hB_D_le (t, s) ⟨ht_mem, hs.1, hs.2.trans hh.2⟩
    have hb₂ : ‖rem₂‖ ≤ (∑ q : Fin (L + 1), (he_shift q).choose) * h ^ (p + L + 1) := by
      dsimp [rem₂]
      rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦
        (he_shift q).choose_spec.2 t ht_mem h hh)
    have hb₃ : ‖rem₃‖ ≤ (B_Ψ / ((p + L + 1).factorial : ℝ)) * h ^ (p + L + 1) := by
      let g_ψ := fun s ↦ psiSm p Z Φ_ext (L + 1) ((t, fun q : Fin (L + 1) ↦ e_f q.val t), s)
      have hgψ_cd : ContDiff ℝ ((p + L) + 1 : ℕ) g_ψ := ((contDiff_psiSm p (L + 1)
        hZ_smooth hΦ_ext_cd).of_le (by exact_mod_cast (by omega : p + L + 1 ≤ p + 2 * L + 2))).comp
          (contDiff_const.prodMk contDiff_id)
      have hzero_ψ : ∀ j ≤ p, iteratedDeriv j g_ψ 0 = 0 := fun j hj ↦ by
        have htr := iteratedDeriv_psiSm_truncate hp hZ_smooth hΦ_ext_cd e_f t (Nat.zero_le (L + 1))
          (by omega) j hj
        rwa [iteratedDeriv_psiSm_zero] at htr
      have hb := taylor_at_zero_vanish_Icc hh.1.le hgψ_cd hzero_ψ
        fun s hs ↦ hB_Ψ_le (t, s) ⟨ht_mem, hs.1, hs.2.trans hh.2⟩
      rwa [show (∑ m ∈ Finset.Icc 1 L,
          (h ^ (p + m)) • ((((p + m).factorial : ℝ))⁻¹ • iteratedDeriv (p + m) g_ψ 0)) = S_Ψ from
        Finset.sum_congr rfl fun m hm ↦ by
          rw [show iteratedDeriv (p + m) g_ψ 0 = _ from iteratedDeriv_psiSm_truncate hp
            hZ_smooth hΦ_ext_cd e_f t ((Finset.mem_Icc.mp hm).2.trans (Nat.le_succ L))
            (by omega) (p + m) le_rfl]] at hb
    rw [hres_decomp]
    have htri := (norm_add_le (rem₁ + rem₂) rem₃).trans (add_le_add (norm_add_le rem₁ rem₂) le_rfl)
    exact (htri.trans (add_le_add (add_le_add hb₁ hb₂) hb₃)).trans_eq (by ring)
  obtain ⟨C_bl, hC_bl_nn, r_bl, hr_bl, hbl_bd⟩ : ∃ C_bl ≥ (0 : ℝ), ∃ r_bl ∈ Set.Ioo (0 : ℝ) 1,
      ∀ h ∈ Set.Ioc (0 : ℝ) h₂, ∀ n : ℕ, t₀ + (n : ℝ) * h ≤ tFinal →
        ‖(deltaBl p L η h (n + 1) - stageAction B (deltaBl p L η h n)) +
          (-h • (Φ_ext (t₀ + (n : ℝ) * h) (ySm_f (t₀ + (n : ℝ) * h) h + deltaBl p L η h n) h -
            Φ_ext (t₀ + (n : ℝ) * h) (ySm_f (t₀ + (n : ℝ) * h) h) h))‖ ≤
          C_bl * r_bl ^ n * h ^ (p + L) := by
    obtain ⟨B_sm, _, hBsm_le⟩ := exists_nonneg_bound_on_compact hK_th hySm_cont
    obtain ⟨B_poly, _, hBpoly_le⟩ := exists_nonneg_bound_on_compact hK_th
      (continuous_ySub L hZ_smooth.continuous fun q _ ↦ contDiff_pTay 0 L t₀ e q)
    have hdL_bounds : ∀ q : Fin L, ∃ B_q ≥ (0 : ℝ), ∀ τ ∈ Set.Icc t₀ tFinal,
        ‖iteratedDeriv L (e q.val) τ‖ ≤ B_q := fun q ↦ exists_nonneg_bound_on_compact
          (isCompact_Icc (a := t₀) (b := tFinal)) (contDiff_iteratedDeriv_of_add (n := 0)
            (M := 2 * L + 2 - q.val) (by simpa using Nat.le_sub_of_add_le (by linarith [q.isLt]))
            (he_cd q.val q.isLt)).continuous
    let R_big : ℝ := max B_sm (max B_poly ((L : ℝ) * C_η))
    obtain ⟨M₂, hM₂_nn, hM₂_bd⟩ := norm_second_diff_le_of_contDiff_two
      (hΦ_ext_cd.of_le (by exact_mod_cast (by omega : 2 ≤ p + 2 * L + 2)))
      (t₀ := t₀) (tFinal := tFinal) (h₁ := h₂) (R_big := R_big)
    obtain ⟨C_βL, hC_βL_nn, hC_βL_bd⟩ := boundary_layer_jet_deriv_bound
      (M := p + 2 * L + 2) (k := L) (t₀ := t₀) (tFinal := tFinal) (h₁ := h₂)
      (r₀ := r_η) (C_η := C_η) ht hh₂_pos hr_η hC_η
      (contDiff_psiBl p L t₀ hZ_smooth hΦ_ext_cd e L) (fun _ _ ↦ by simp [psiBl])
      (η := fun q : Fin L ↦ η q.val) (deg := fun q : Fin L ↦ p + q.val)
      (fun q n ↦ hη_bd q.val q.isLt n) (p + L) (by omega)
    obtain ⟨C_polyA, hC_polyA_ge, r_A, hr_A_sub, hpolyA⟩ := poly_geometric_le_geometric hr_η L
    obtain ⟨C_polyB, hC_polyB_ge, r_B, hr_B_sub, hpolyB⟩ := poly_geometric_le_geometric hr_η (p + L)
    let r_bl : ℝ := max r_A r_B
    have hr_η_pos : 0 < r_η := hr_η.1
    have hr_A : r_A ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hr_η_pos hr_A_sub.1, hr_A_sub.2⟩
    have hr_B : r_B ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_trans hr_η_pos hr_B_sub.1, hr_B_sub.2⟩
    let C_tay : ℝ := (∑ q : Fin L, (hdL_bounds q).choose / (L.factorial : ℝ)) + M_vL
    have hC_tay_nn : 0 ≤ C_tay := add_nonneg (Finset.sum_nonneg fun q _ ↦
      div_nonneg (hdL_bounds q).choose_spec.1 (Nat.cast_nonneg _)) hMvL_nn
    refine ⟨M₂ * C_tay * ((L : ℝ) * C_η) * C_polyA + (C_βL / ((p + L).factorial : ℝ)) * C_polyB,
      by positivity, r_bl, ⟨lt_of_lt_of_le hr_A.1 (le_max_left _ _), max_lt hr_A.2 hr_B.2⟩,
      fun h hh n htn_end ↦ ?_⟩
    have hh_pos : 0 < h := hh.1
    have hh_one : h ≤ 1 := hh.2.trans hh₂_one
    let t_n : ℝ := t₀ + (n : ℝ) * h
    have htn_Icc : t_n ∈ Set.Icc t₀ tFinal :=
      ⟨by linarith [mul_nonneg (Nat.cast_nonneg n) hh_pos.le], htn_end⟩
    have hth_mem : (t_n, h) ∈ K_th := ⟨htn_Icc, hh_pos.le, hh.2⟩
    let Y_poly_n : Fin r → E := Z t_n h + ∑ q ∈ Finset.range L, (h ^ (p + q)) • pTay L t₀ e q t_n
    let Δ_n : Fin r → E := deltaBl p L η h n
    have hΔ_norm_r : ‖Δ_n‖ ≤ ((L : ℝ) * C_η) * r_η ^ n :=
      (norm_deltaBl_le p L hh_pos.le hh_one hη_bd n).trans
        (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hh_pos.le hh_one))
    have hΔ_norm_big : ‖Δ_n‖ ≤ R_big :=
      (hΔ_norm_r.trans (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ hr_η_pos.le hr_η.2.le))).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hYdiff_le : ‖ySm_f t_n h - Y_poly_n‖ ≤ C_tay * (((n : ℝ) + 1) ^ L) * h ^ (p + L) := by
      have hs : (∑ q : Fin L, (h ^ (p + q.val)) • e q.val t_n) -
          (∑ q : Fin L, (h ^ (p + q.val)) • pTay L t₀ e q.val t_n) =
          ∑ q : Fin L, (h ^ (p + q.val)) • (e q.val t_n - pTay L t₀ e q.val t_n) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun q _ ↦ (smul_sub _ _ _).symm
      rw [show ySm_f t_n h - Y_poly_n =
          (∑ q : Fin L, (h ^ (p + q.val)) • (e q.val t_n - pTay L t₀ e q.val t_n)) +
            (h ^ (p + L)) • v_L t_n by
        dsimp [ySm_f, Y_poly_n]
        rw [Finset.sum_range_succ, hef_L,
          Finset.sum_congr rfl fun q hq ↦ by rw [hef_lt q (Finset.mem_range.mp hq)],
          ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range, ← hs]
        abel]
      have hsum_tay : ‖∑ q : Fin L, (h ^ (p + q.val)) • (e q.val t_n - pTay L t₀ e q.val t_n)‖ ≤
          (∑ q : Fin L, (hdL_bounds q).choose / (L.factorial : ℝ)) * (((n : ℝ) + 1) ^ L) *
            h ^ (p + L) := by
        rw [Finset.sum_mul, Finset.sum_mul]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
        have hrem := taylor_sub_sum_norm_le (Fin.pos q) htn_Icc.1
          ((he_cd q.val q.isLt).of_le
            (by exact_mod_cast
              (Nat.le_sub_of_add_le (by linarith [q.isLt]) : L ≤ 2 * L + 2 - q.val)))
          fun s hs ↦ (hdL_bounds q).choose_spec.2 s ⟨hs.1, hs.2.trans htn_Icc.2⟩
        have htn_pow : (t_n - t₀) ^ L ≤ (((n : ℝ) + 1) ^ L) * h ^ L :=
          (pow_le_pow_left₀ (sub_nonneg.mpr htn_Icc.1) (by
            dsimp [t_n]
            linarith) L).trans_eq (mul_pow _ _ L)
        dsimp only [pTay]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hh_pos _)]
        exact ((mul_le_mul (pow_le_pow_of_le_one hh_pos.le hh_one (Nat.le_add_right p q.val)) hrem
          (norm_nonneg _) (pow_nonneg hh_pos.le p)).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htn_pow
            (div_nonneg (hdL_bounds q).choose_spec.1 (Nat.cast_nonneg _)))
            (pow_nonneg hh_pos.le p))).trans_eq (by
              rw [pow_add h p L]
              ring)
      have hv_tay : ‖(h ^ (p + L)) • v_L t_n‖ ≤ M_vL * (((n : ℝ) + 1) ^ L) * h ^ (p + L) := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hh_pos _), mul_comm]
        exact (mul_le_mul_of_nonneg_right (hMvL_le t_n htn_Icc) (pow_nonneg hh_pos.le _)).trans
          (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hMvL_nn
            (one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]))) (pow_nonneg hh_pos.le _))
      exact ((norm_add_le _ _).trans (add_le_add hsum_tay hv_tay)).trans_eq
        (by simp only [C_tay, add_mul])
    let termA : Fin r → E := -h • ((Φ_ext t_n (ySm_f t_n h + Δ_n) h - Φ_ext t_n (ySm_f t_n h) h) -
      (Φ_ext t_n (Y_poly_n + Δ_n) h - Φ_ext t_n Y_poly_n h))
    let termB : Fin r → E := (∑ k ∈ Finset.range L, (h ^ (p + k)) • rBl p L t₀ Z Φ_ext e η k n) +
      gBl p L t₀ Z Φ_ext e η L n h
    have hbl_decomp : (deltaBl p L η h (n + 1) - stageAction B Δ_n) +
        (-h • (Φ_ext t_n (ySm_f t_n h + Δ_n) h - Φ_ext t_n (ySm_f t_n h) h)) = termA + termB := by
      have hrec_sum : deltaBl p L η h (n + 1) - stageAction B Δ_n =
          ∑ k ∈ Finset.range L, (h ^ (p + k)) • rBl p L t₀ Z Φ_ext e η k n := by
        dsimp [Δ_n, deltaBl]
        rw [stageAction_finset_sum_eq, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k hk ↦ by
          rw [stageAction_smul, ← smul_sub, ((h_ind k (Finset.mem_range.mp hk)).2.2.1 n).2]
      have hgL_eq : gBl p L t₀ Z Φ_ext e η L n h =
          -h • (Φ_ext t_n (Y_poly_n + Δ_n) h - Φ_ext t_n Y_poly_n h) := by
        dsimp [gBl, psiBl, Y_poly_n, Δ_n, deltaBl, t_n]
        rw [Fin.sum_univ_eq_sum_range (fun q ↦ (h ^ (p + q)) • pTay L t₀ e q (t₀ + (n : ℝ) * h)) L,
          Fin.sum_univ_eq_sum_range (fun j ↦ (h ^ (p + j)) • η j n) L]
      dsimp [termB]
      rw [hrec_sum, show -h • (Φ_ext t_n (ySm_f t_n h + Δ_n) h - Φ_ext t_n (ySm_f t_n h) h) =
          termA + gBl p L t₀ Z Φ_ext e η L n h by
        rw [hgL_eq]
        dsimp [termA]
        rw [← smul_add, sub_add_cancel]]
      abel
    have htermA_le : ‖termA‖ ≤
        (M₂ * C_tay * ((L : ℝ) * C_η) * C_polyA) * r_bl ^ n * h ^ (p + L) := by
      have hmvt := hM₂_bd t_n htn_Icc h ⟨hh_pos.le, hh.2⟩ (ySm_f t_n h) Y_poly_n Δ_n
        ((hBsm_le _ hth_mem).trans (le_max_left _ _))
        ((hBpoly_le _ hth_mem).trans ((le_max_left _ _).trans (le_max_right _ _))) hΔ_norm_big
      dsimp [termA]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hh_pos]
      have hprod : M₂ * ‖ySm_f t_n h - Y_poly_n‖ * ‖Δ_n‖ ≤
          (M₂ * C_tay * ((L : ℝ) * C_η)) * ((((n : ℝ) + 1) ^ L) * r_η ^ n) * h ^ (p + L) :=
        (mul_le_mul (mul_le_mul_of_nonneg_left hYdiff_le hM₂_nn) hΔ_norm_r
          (norm_nonneg _) (by positivity)).trans_eq (by ring)
      calc
        h * ‖(Φ_ext t_n (ySm_f t_n h + Δ_n) h - Φ_ext t_n (ySm_f t_n h) h) -
            (Φ_ext t_n (Y_poly_n + Δ_n) h - Φ_ext t_n Y_poly_n h)‖
            ≤ 1 * ((M₂ * C_tay * ((L : ℝ) * C_η)) * ((((n : ℝ) + 1) ^ L) * r_η ^ n) *
                h ^ (p + L)) := mul_le_mul hh_one (hmvt.trans hprod) (norm_nonneg _) zero_le_one
        _ ≤ (M₂ * C_tay * ((L : ℝ) * C_η)) * (C_polyA * r_A ^ n) * h ^ (p + L) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hpolyA n) (by positivity)) (pow_nonneg hh_pos.le _)
        _ ≤ (M₂ * C_tay * ((L : ℝ) * C_η) * C_polyA) * r_bl ^ n * h ^ (p + L) := by
            rw [show (M₂ * C_tay * ((L : ℝ) * C_η)) * (C_polyA * r_A ^ n) =
              (M₂ * C_tay * ((L : ℝ) * C_η) * C_polyA) * r_A ^ n by ring]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_A.1.le (le_max_left _ _) n)
                (by positivity)) (pow_nonneg hh_pos.le _)
    have htermB_le : ‖termB‖ ≤
        ((C_βL / ((p + L).factorial : ℝ)) * C_polyB) * r_bl ^ n * h ^ (p + L) := by
      have hpL_eq : (p - 1 + L) + 1 = p + L := by omega
      have hg_cd : ContDiff ℝ ((p - 1 + L) + 1 : ℕ) (gBl p L t₀ Z Φ_ext e η L n) :=
        (contDiff_gBl p L t₀ hZ_smooth hΦ_ext_cd e η L n).of_le
          (by exact_mod_cast (by omega : (p - 1 + L) + 1 ≤ p + 2 * L + 2))
      have hg_z : ∀ j ≤ p - 1, iteratedDeriv j (gBl p L t₀ Z Φ_ext e η L n) 0 = 0 := fun j hj ↦ by
        rw [iteratedDeriv_gBl_truncate p L hp t₀ hZ_smooth hΦ_ext_cd e η n (Nat.zero_le L)
          (by omega) j (by omega), show gBl p L t₀ Z Φ_ext e η 0 n = fun _ ↦ (0 : Fin r → E)
            from funext fun _ ↦ by simp [gBl, psiBl], iteratedDeriv_const]
        simp
      have hvan := taylor_at_zero_vanish_Icc (p := p - 1) (L := L)
        (B := C_βL * (((n : ℝ) + 1) ^ (p + L)) * r_η ^ n) hh_pos.le hg_cd hg_z fun s hs ↦ by
          rw [hpL_eq]
          exact hC_βL_bd n s ⟨hs.1, hs.2.trans hh.2⟩
            (by linarith [mul_le_mul_of_nonneg_left hs.2 (Nat.cast_nonneg (α := ℝ) n)])
      rw [hpL_eq, sum_Icc_one_eq_sum_range L] at hvan
      have hsum_eq : (∑ k ∈ Finset.range L,
          (h ^ (p - 1 + (k + 1))) • ((((p - 1 + (k + 1)).factorial : ℝ))⁻¹ •
            iteratedDeriv (p - 1 + (k + 1)) (gBl p L t₀ Z Φ_ext e η L n) 0)) =
          ∑ k ∈ Finset.range L, -((h ^ (p + k)) • rBl p L t₀ Z Φ_ext e η k n) :=
        Finset.sum_congr rfl fun k hk ↦ by
          have hpk : p - 1 + (k + 1) = p + k := by omega
          dsimp [rBl]
          rw [hpk, iteratedDeriv_gBl_truncate p L hp t₀ hZ_smooth hΦ_ext_cd e η n
            (Finset.mem_range.mp hk).le (by omega) (p + k) le_rfl, neg_smul, smul_neg, neg_neg]
      rw [show gBl p L t₀ Z Φ_ext e η L n h - ∑ k ∈ Finset.range L,
          (h ^ (p - 1 + (k + 1))) • ((((p - 1 + (k + 1)).factorial : ℝ))⁻¹ •
            iteratedDeriv (p - 1 + (k + 1)) (gBl p L t₀ Z Φ_ext e η L n) 0) = termB by
        dsimp [termB]
        rw [hsum_eq, Finset.sum_neg_distrib]
        abel] at hvan
      calc
        ‖termB‖ ≤ (C_βL / ((p + L).factorial : ℝ)) * ((((n : ℝ) + 1) ^ (p + L)) * r_η ^ n) *
            h ^ (p + L) := hvan.trans_eq (by ring)
        _ ≤ (C_βL / ((p + L).factorial : ℝ)) * (C_polyB * r_B ^ n) * h ^ (p + L) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hpolyB n) (by positivity)) (pow_nonneg hh_pos.le _)
        _ ≤ ((C_βL / ((p + L).factorial : ℝ)) * C_polyB) * r_bl ^ n * h ^ (p + L) := by
            rw [show (C_βL / ((p + L).factorial : ℝ)) * (C_polyB * r_B ^ n) =
              ((C_βL / ((p + L).factorial : ℝ)) * C_polyB) * r_B ^ n by ring]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_B.1.le (le_max_right _ _) n)
                (by positivity)) (pow_nonneg hh_pos.le _)
    change ‖(deltaBl p L η h (n + 1) - stageAction B Δ_n) +
      (-h • (Φ_ext t_n (ySm_f t_n h + Δ_n) h - Φ_ext t_n (ySm_f t_n h) h))‖ ≤ _
    rw [hbl_decomp]
    exact ((norm_add_le _ _).trans (add_le_add htermA_le htermB_le)).trans_eq (by ring)
  let Y_hat : ℝ → ℕ → Fin r → E := fun h n ↦ ySm_f (t₀ + (n : ℝ) * h) h + deltaBl p L η h n
  have htube_hat : ∀ h ∈ Set.Ioc (0 : ℝ) h₂, ∀ n : ℕ,
      t₀ + (n : ℝ) * h ≤ tFinal → ‖Y_hat h n - Z (t₀ + (n : ℝ) * h) 0‖ ≤ ρ_tube / 2 := by
    intro h hh n htn
    have hh_pos : 0 < h := hh.1
    have hsm_in := hha_sm (t₀ + (n : ℝ) * h)
      ⟨by linarith [mul_nonneg (Nat.cast_nonneg n) hh_pos.le], htn⟩ h
      ⟨hh_pos.le, hh.2.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
    have h1 : ‖deltaBl p L η h n‖ ≤ ((L : ℝ) * C_η + 1) * h :=
      (norm_deltaBl_le p L hh_pos.le (hh.2.trans hh₂_one) hη_bd n).trans
        ((mul_le_mul (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hr_η.1.le hr_η.2.le))
          (by simpa using pow_le_pow_of_le_one hh_pos.le (hh.2.trans hh₂_one) hp)
          (pow_nonneg hh_pos.le p) (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by linarith) hh_pos.le))
    have hne : (L : ℝ) * C_η + 1 ≠ 0 := by positivity
    have hΔ_in : ‖deltaBl p L η h n‖ ≤ ρ_tube / 4 :=
      (h1.trans (mul_le_mul_of_nonneg_left (hh.2.trans (min_le_right _ _))
        (by positivity))).trans_eq (by field_simp [hne])
    rw [show Y_hat h n - Z (t₀ + (n : ℝ) * h) 0 =
      (ySm_f (t₀ + (n : ℝ) * h) h - Z (t₀ + (n : ℝ) * h) 0) + deltaBl p L η h n by
        dsimp [Y_hat]
        abel]
    linarith [norm_add_le (ySm_f (t₀ + (n : ℝ) * h) h - Z (t₀ + (n : ℝ) * h) 0)
      (deltaBl p L η h n)]
  have hinit_hat : ∀ h ∈ Set.Ioc (0 : ℝ) h₂,
      ‖Y₀ h - Y_hat h 0‖ ≤ (max C_init 0 + ‖v_L t₀‖) * h ^ (p + L) := fun h hh ↦ by
    obtain ⟨heq, hR₀⟩ := hc_init h ⟨hh.1, hh.2.trans (hh₂_tube.trans hh_tube_mem.2)⟩
    have hsum_c : (∑ q ∈ Finset.range L, (h ^ (p + q)) • e_f q t₀) + ∑ q ∈ Finset.range L,
        (h ^ (p + q)) • η q 0 = ∑ q ∈ Finset.range L, (h ^ (p + q)) • c q := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q hq ↦ by
        have hqL : q < L := Finset.mem_range.mp hq
        rw [hef_lt q hqL, ← smul_add, (h_ind q hqL).2.1]
    rw [show Y₀ h - Y_hat h 0 = (h ^ (p + L)) • (R₀ h - v_L t₀) by
      rw [show Y_hat h 0 = Z t₀ h + (∑ q ∈ Finset.range L, (h ^ (p + q)) • c q) +
          (h ^ (p + L)) • v_L t₀ by
        dsimp [Y_hat, ySm_f, deltaBl]
        simp only [Nat.cast_zero, zero_mul, add_zero]
        rw [Finset.sum_range_succ, hef_L, ← hsum_c]
        abel, eq_add_of_sub_eq' heq, smul_sub]
      abel, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hh.1 (p + L)), mul_comm]
    exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
      (add_le_add (hR₀.trans (le_max_left C_init 0)) le_rfl)) (pow_nonneg hh.1.le _)
  have hstep_hat : ∀ h ∈ Set.Ioc (0 : ℝ) h₂, ∀ n : ℕ, t₀ + ((n + r : ℕ) : ℝ) * h ≤ tFinal →
      ‖Y_hat h (n + 1) - G.step (t₀ + (n : ℝ) * h) h (Y_hat h n)‖ ≤
        C_unif * h ^ (p + L + 1) + C_bl * r_bl ^ n * h ^ (p + L) := fun h hh n htnr ↦ by
    have hnr : (n : ℝ) ≤ ((n + r : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n r
    have htn_end : t₀ + (n : ℝ) * h ≤ tFinal := by linarith [mul_le_mul_of_nonneg_right hnr hh.1.le]
    have htn_Icc : t₀ + (n : ℝ) * h ∈ Set.Icc t₀ tFinal :=
      ⟨by linarith [mul_nonneg (Nat.cast_nonneg n) hh.1.le], htn_end⟩
    have hstep_eq : G.step (t₀ + (n : ℝ) * h) h (Y_hat h n) =
        stageAction B (Y_hat h n) + h • Φ_ext (t₀ + (n : ℝ) * h) (Y_hat h n) h := by
      rw [GeneralLinearMethod.step_apply, (hΦ_agree _ htn_Icc (Y_hat h n)
        ((htube_hat h hh n htn_end).trans (by linarith)) h
        ⟨by linarith [hh.1, hh_tube_mem.1], hh.2.trans hh₂_tube⟩).2]
    rw [show Y_hat h (n + 1) - G.step (t₀ + (n : ℝ) * h) h (Y_hat h n) =
      (ySm_f ((t₀ + (n : ℝ) * h) + h) h - (stageAction B (ySm_f (t₀ + (n : ℝ) * h) h) +
        h • Φ_ext (t₀ + (n : ℝ) * h) (ySm_f (t₀ + (n : ℝ) * h) h) h)) +
      ((deltaBl p L η h (n + 1) - stageAction B (deltaBl p L η h n)) +
        (-h • (Φ_ext (t₀ + (n : ℝ) * h) (ySm_f (t₀ + (n : ℝ) * h) h + deltaBl p L η h n) h -
          Φ_ext (t₀ + (n : ℝ) * h) (ySm_f (t₀ + (n : ℝ) * h) h) h))) by
      rw [hstep_eq]
      dsimp [Y_hat]
      rw [show t₀ + ((n + 1 : ℕ) : ℝ) * h = (t₀ + (n : ℝ) * h) + h by
        rw [Nat.cast_add, Nat.cast_one]
        ring, stageAction_add, neg_smul, smul_sub]
      abel]
    exact (norm_add_le _ _).trans (add_le_add (hsm_bd _ htn_Icc h hh) (hbl_bd h hh n htn_end))
  obtain ⟨hStar, hhStar_h₂, C_tot, hC_tot_nn, htraj⟩ := discrete_gronwall_tube_trajectory_bound
    hr (by omega : 1 ≤ p + L) G ht hh₂_pos hK_ge1 hK_pow hρ_pos hL_Φ_nn (by positivity)
    hC_unif_nn hC_bl_nn hr_bl (Z₀ := fun t ↦ Z t 0) (Y₀ := Y₀) (Y_hat := Y_hat)
    (fun t ht_m Y₁ Y₂ hY₁ hY₂ h hh ↦ by
      have hh_Icc : h ∈ Set.Icc (-h_tube) h_tube :=
        ⟨by linarith [hh.1, hh_tube_mem.1], hh.2.trans hh₂_tube⟩
      rw [← (hΦ_agree t ht_m Y₁ hY₁ h hh_Icc).2, ← (hΦ_agree t ht_m Y₂ hY₂ h hh_Icc).2]
      exact hΦ_lip t ht_m Y₁ Y₂ hY₁ hY₂ h ⟨hh.1.le, hh.2.trans hh₂_tube⟩)
    htube_hat hinit_hat hstep_hat
  refine ⟨hStar, e, ⟨hhStar_h₂.1, hhStar_h₂.2.trans (hh₂_tube.trans hh_tube_mem.2)⟩, fun q hq ↦
    (he_cd q hq).of_le (by exact_mod_cast (by omega : L + 1 ≤ 2 * L + 2 - q)), fun δ hδ ↦ ?_⟩
  obtain ⟨C_δ, hC_δ_nn, haway⟩ := geometric_le_step_pow_of_away hr_η hδ L
  refine ⟨C_tot + M_vL + (L : ℝ) * C_η * C_δ, by positivity, fun h hh N hN_low hN_high ↦ ?_⟩
  have hh_one : h ≤ 1 := hh.2.trans (hhStar_h₂.2.trans hh₂_one)
  have hNr : (N : ℝ) ≤ ((N + (r - 1) : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N (r - 1)
  have htN_Icc : t₀ + (N : ℝ) * h ∈ Set.Icc t₀ tFinal :=
    ⟨by linarith [mul_nonneg (Nat.cast_nonneg N) hh.1.le],
     by linarith [mul_le_mul_of_nonneg_right hNr hh.1.le]⟩
  let t₁ : Fin r → E := G.trajectory t₀ h (Y₀ h) N - Y_hat h N
  let t₂ : Fin r → E := (h ^ (p + L)) • v_L (t₀ + (N : ℝ) * h)
  let t₃ : Fin r → E := deltaBl p L η h N
  have hb_vL : ‖t₂‖ ≤ M_vL * h ^ (p + L) := by
    dsimp [t₂]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hh.1 _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hMvL_le _ htN_Icc) (pow_nonneg hh.1.le _)
  have hb_Δ : ‖t₃‖ ≤ ((L : ℝ) * C_η * C_δ) * h ^ (p + L) :=
    ((norm_deltaBl_le p L hh.1.le hh_one hη_bd N).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (haway hh.1 (by linarith)) (by positivity))
      (pow_nonneg hh.1.le p))).trans_eq (by
        rw [pow_add h p L]
        ring)
  have hySm_split : ySm_f (t₀ + (N : ℝ) * h) h = Z (t₀ + (N : ℝ) * h) h +
      (∑ q ∈ Finset.range L, (h ^ (p + q)) • e q (t₀ + (N : ℝ) * h)) + t₂ := by
    dsimp [ySm_f, t₂]
    rw [Finset.sum_range_succ, hef_L,
      Finset.sum_congr rfl fun q hq ↦ by rw [hef_lt q (Finset.mem_range.mp hq)], add_assoc]
  rw [show G.trajectory t₀ h (Y₀ h) N - Z (t₀ + (N : ℝ) * h) h -
      ∑ q ∈ Finset.range L, (h ^ (p + q)) • e q (t₀ + (N : ℝ) * h) = (t₁ + t₂) + t₃ by
    dsimp [t₁, t₃, Y_hat]
    rw [hySm_split]
    abel]
  have htri := (norm_add_le (t₁ + t₂) t₃).trans (add_le_add (norm_add_le t₁ t₂) le_rfl)
  exact (htri.trans (add_le_add (add_le_add (htraj h hh N hN_high) hb_vL) hb_Δ)).trans_eq (by ring)

/-- Shifted stage-component global error expansion corollary: under the hypotheses of
`GeneralLinearMethod.exists_asymptotic_global_error_expansion`, for any stage index $i$, there
exist $h^* \in (0, h_0]$ and $C^{L + 1 - q}$ profiles $e_{\mathrm{comp}, q}$ giving an $O(h^{p+L})$
expansion of stage $i$ at shifted step $N = n - (r - 1)$ around $t^* = t_0 + n h$. -/
theorem GeneralLinearMethod.exists_shifted_component_error_expansion
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r p : ℕ} (L : ℕ) (G : GeneralLinearMethod r E) (i : Fin r)
    {Z : ℝ → ℝ → Fin r → E} {Y₀ : ℝ → Fin r → E}
    {Ω : Set (ℝ × (Fin r → E) × ℝ)}
    {t₀ tFinal h₀ C_loc C_init : ℝ}
    (hr : 1 ≤ r) (hp : 1 ≤ p) (ht : t₀ < tFinal) (hh₀ : 0 < h₀)
    (hstab : G.IsStrictlyStable)
    (hΩ_open : IsOpen Ω)
    (hΩ_curve : ∀ t ∈ Set.Icc t₀ tFinal, (t, Z t 0, (0 : ℝ)) ∈ Ω)
    (hZ_smooth : ContDiff ℝ (p + 2 * L + 2 : ℕ) (Function.uncurry Z))
    (hΦ_smooth : ContDiffOn ℝ (p + 2 * L + 2 : ℕ)
      (fun x : ℝ × (Fin r → E) × ℝ ↦ G.increment x.1 x.2.1 x.2.2) Ω)
    (hloc : ∀ t ∈ Set.Icc t₀ tFinal, ∀ h ∈ Set.Ioc (0 : ℝ) h₀,
      t + (r : ℝ) * h ≤ tFinal →
      ‖Z (t + h) h - G.step t h (Z t h)‖ ≤ C_loc * h ^ (p + 1))
    (hinit : HasStageStartingExpansion p L Z Y₀ t₀ h₀ C_init) :
    ∃ (hStar : ℝ) (eComp : ℕ → ℝ → E),
      hStar ∈ Set.Ioc (0 : ℝ) h₀ ∧
      (∀ q < L, ContDiff ℝ (L + 1 - q : ℕ) (eComp q)) ∧
      ∀ δ > (0 : ℝ), ∃ hδ ∈ Set.Ioc (0 : ℝ) hStar, ∃ C_rem ≥ (0 : ℝ),
        ∀ h ∈ Set.Ioc (0 : ℝ) hδ, ∀ n : ℕ,
          t₀ + δ ≤ t₀ + (n : ℝ) * h →
          t₀ + (n : ℝ) * h ≤ tFinal →
          r - 1 ≤ n ∧
            ‖G.trajectory t₀ h (Y₀ h) (n - (r - 1)) i -
              Z (t₀ + ((n - (r - 1) : ℕ) : ℝ) * h) h i -
              ∑ q ∈ Finset.range L,
                (h ^ (p + q)) • eComp q (t₀ + (n : ℝ) * h)‖ ≤
              C_rem * h ^ (p + L) := by
  have _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  obtain ⟨hStar, e, hhStar, he_smooth, he_bound⟩ :=
    G.exists_asymptotic_global_error_expansion L hr hp ht hh₀ hstab hΩ_open hΩ_curve
      hZ_smooth hΦ_smooth hloc hinit
  let σ : ℝ := ((r - 1 : ℕ) : ℝ)
  let f : ℕ → ℝ → E := fun q t ↦ e q t i
  have hf_smooth : ∀ q < L, ContDiff ℝ (L + 1 : ℕ) (f q) := fun q hq ↦
    (contDiff_pi.mp (he_smooth q hq)) i
  let eComp : ℕ → ℝ → E := fun k t ↦ ∑ q ∈ Finset.range (k + 1),
    (((-σ) ^ (k - q) / ((k - q).factorial : ℝ)) • iteratedDeriv (k - q) (f q) t)
  have heComp_smooth : ∀ k < L, ContDiff ℝ (L + 1 - k : ℕ) (eComp k) := fun k hk ↦
    ContDiff.sum fun q hq ↦ ContDiff.const_smul _ <| by
      have hqk : q ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      exact contDiff_iteratedDeriv_of_add (M := L + 1) (by omega) (hf_smooth q (by omega))
  have hbound_deriv : ∀ q : Fin L, ∃ B ≥ (0 : ℝ),
      ∀ s ∈ Set.Icc t₀ tFinal, ‖iteratedDeriv (L - q.val) (f q.val) s‖ ≤ B := fun q ↦
    exists_nonneg_bound_on_compact isCompact_Icc
      ((contDiff_nat_iff_iteratedDeriv.mp (hf_smooth q.val q.isLt)).1 (L - q.val) (by omega))
  refine ⟨hStar, eComp, hhStar, heComp_smooth, fun δ hδ_pos ↦ ?_⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  obtain ⟨C₁, hC₁_nonneg, hC₁_bound⟩ := he_bound (δ / 2) (half_pos hδ_pos)
  have hσ_nonneg : 0 ≤ σ := Nat.cast_nonneg _
  refine ⟨min hStar (δ / (2 * (r : ℝ))),
    ⟨lt_min hhStar.1 (div_pos hδ_pos (by positivity)), min_le_left _ _⟩,
    C₁ + ∑ q : Fin L, (hbound_deriv q).choose * σ ^ (L - q.val) / ((L - q.val).factorial : ℝ),
    add_nonneg hC₁_nonneg (Finset.sum_nonneg fun q _ ↦
      div_nonneg (mul_nonneg (hbound_deriv q).choose_spec.1 (pow_nonneg hσ_nonneg _))
        (Nat.cast_nonneg _)),
    fun h hh n hn_low hn_high ↦ ?_⟩
  have hσ_le_r : σ ≤ (r : ℝ) := by
    dsimp [σ]
    exact_mod_cast Nat.sub_le r 1
  have hσh_le_half : σ * h ≤ δ / 2 :=
    ((mul_le_mul_of_nonneg_right hσ_le_r hh.1.le).trans
      (mul_le_mul_of_nonneg_left (hh.2.trans (min_le_right _ _)) hr_pos.le)).trans_eq
      (by field_simp [hr_pos.ne'])
  have hr_le_n : r - 1 ≤ n := by
    have hlt_cast : σ < (n : ℝ) :=
      lt_of_mul_lt_mul_right (by linarith : σ * h < (n : ℝ) * h) hh.1.le
    dsimp [σ] at hlt_cast
    exact Nat.le_of_lt (by exact_mod_cast hlt_cast)
  refine ⟨hr_le_n, ?_⟩
  let N : ℕ := n - (r - 1)
  have hNn : N + (r - 1) = n := Nat.sub_add_cancel hr_le_n
  let tStar : ℝ := t₀ + (n : ℝ) * h
  let tN : ℝ := t₀ + (N : ℝ) * h
  have htN_eq : tN = tStar - σ * h := by
    simp only [tN, tStar, σ, show (n : ℝ) = (N : ℝ) + ((r - 1 : ℕ) : ℝ) by exact_mod_cast hNn.symm]
    ring
  have hmain_i := (norm_le_pi_norm _ i).trans
    (hC₁_bound h ⟨hh.1, hh.2.trans (min_le_left _ _)⟩ N (by linarith) (hNn.symm ▸ hn_high))
  simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply] at hmain_i
  change ‖G.trajectory t₀ h (Y₀ h) N i - Z tN h i -
      ∑ q ∈ Finset.range L, (h ^ (p + q)) • f q tN‖ ≤ C₁ * h ^ (p + L) at hmain_i
  let Rem : ℕ → E := fun q ↦ ∫ s in tStar..tN,
    (((tN - s) ^ (L - 1 - q) / ((L - 1 - q).factorial : ℝ)) • iteratedDeriv (L - q) (f q) s)
  have htaylor_sum : (∑ q ∈ Finset.range L, (h ^ (p + q)) • f q tN) =
      (∑ k ∈ Finset.range L, (h ^ (p + k)) • eComp k tStar) +
        ∑ q ∈ Finset.range L, (h ^ (p + q)) • Rem q := by
    have hexp : ∀ q ∈ Finset.range L, (h ^ (p + q)) • f q tN =
        (∑ m ∈ Finset.range (L - q), (h ^ (p + (q + m))) •
          (((-σ) ^ m / (m.factorial : ℝ)) • iteratedDeriv m (f q) tStar)) +
        (h ^ (p + q)) • Rem q := fun q hq ↦ by
      have hqL : q < L := Finset.mem_range.mp hq
      have htay := global_taylor_integral_backward (f q) (L - 1 - q) tStar tN
        ((hf_smooth q hqL).of_le (by exact_mod_cast (by omega : L - 1 - q + 1 ≤ L + 1)))
      rw [show L - 1 - q + 1 = L - q by omega,
        show tN - tStar = -σ * h by linarith [htN_eq]] at htay
      rw [htay, smul_add, Finset.smul_sum]
      refine congrArg (· + (h ^ (p + q)) • Rem q) (Finset.sum_congr rfl fun m _ ↦ ?_)
      rw [smul_smul, smul_smul, mul_pow, ← Nat.add_assoc p q m, pow_add h (p + q) m]
      exact congrArg (· • iteratedDeriv m (f q) tStar) (by ring)
    rw [Finset.sum_congr rfl hexp, Finset.sum_add_distrib]
    refine congrArg (· + ∑ q ∈ Finset.range L, (h ^ (p + q)) • Rem q) ?_
    rw [sum_range_triangle_swap L fun q m ↦
      (h ^ (p + (q + m))) • (((-σ) ^ m / (m.factorial : ℝ)) • iteratedDeriv m (f q) tStar)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [eComp, Finset.smul_sum]
    exact Finset.sum_congr rfl fun q hq ↦ by
      rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq))]
  have hrem_norm : ‖∑ q ∈ Finset.range L, (h ^ (p + q)) • Rem q‖ ≤
      (∑ q : Fin L, (hbound_deriv q).choose * σ ^ (L - q.val) / ((L - q.val).factorial : ℝ)) *
        h ^ (p + L) := by
    rw [← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
    have hR := norm_taylor_rem_backward_le (iteratedDeriv (L - q.val) (f q.val)) (L - 1 - q.val)
      tStar tN (hbound_deriv q).choose (by linarith [mul_nonneg hσ_nonneg hh.1.le]) fun s hs ↦
        (hbound_deriv q).choose_spec.2 s ⟨by linarith [hs.1], hs.2.trans hn_high⟩
    rw [show L - 1 - q.val + 1 = L - q.val by omega,
      show tStar - tN = σ * h by linarith [htN_eq]] at hR
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hh.1 (p + q.val))]
    exact (mul_le_mul_of_nonneg_left hR (pow_nonneg hh.1.le _)).trans_eq (by
      rw [mul_pow, ← show (p + q.val) + (L - q.val) = p + L by omega, pow_add]
      ring)
  rw [show G.trajectory t₀ h (Y₀ h) (n - (r - 1)) i - Z (t₀ + ((n - (r - 1) : ℕ) : ℝ) * h) h i -
      ∑ k ∈ Finset.range L, (h ^ (p + k)) • eComp k (t₀ + (n : ℝ) * h) =
      (G.trajectory t₀ h (Y₀ h) N i - Z tN h i - ∑ q ∈ Finset.range L, (h ^ (p + q)) • f q tN) +
        ∑ q ∈ Finset.range L, (h ^ (p + q)) • Rem q by
      dsimp [N, tN, tStar, f]
      rw [htaylor_sum]
      abel]
  exact ((norm_add_le _ _).trans (add_le_add hmain_i hrem_norm)).trans_eq (by ring)

end NumericalAnalysis
