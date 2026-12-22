module

public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Hilbert-Space Absolute Continuity, Continuous Opial Convergence, and Dissipative Asymptotics

Infinite-dimensional real Hilbert-space calculus and asymptotic convergence tools for continuous-
time monotone operator flows (with zero `[FiniteDimensional]` or `[SeparableSpace]` assumptions):

1. **Komura–Brézis characterization of Hilbert-space absolutely continuous curves**: equivalence
   between `ε`–`δ` absolute continuity on `[a, b]` and Bochner indefinite integral representation,
   almost-everywhere differentiability and FTC, inner-product and half-norm-square calculus,
   monotone-operator derivative nonnegativity, continuous-RHS everywhere-differentiability upgrades
   on `[t₀, ∞)`, and `C¹` monotone time-rescalings.
2. **Continuous-time Opial convergence**: weak convergence `x t ⇀ x_star ∈ S` as `t → +∞` from
   anchor-distance convergence and weak sequential cluster-point membership in `S`.
3. **Dissipative limsup differential inequality and Cesàro integral vanishing**: explicit `sSup`
   upper bounds, unconditional `EReal` limsup comparison, real-valued limsup comparison under
   `BddBelow`, and weighted Cesàro integral vanishing `(γ t)⁻¹ * ∫ r in t₀..t, γ r * h r → 0`.
4. **Infinite-dimensional and hypothesis-sharpness witnesses**: Komura witness on infinite-
   dimensional `lp (fun _ : ℕ ↦ ℝ) 2`, `BddBelow` sharpness via `-Real.exp`, and weak-cluster-point
   sharpness via planar rotation on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- Komura–Brézis Hilbert AC calculus:
  `MonotoneEquation.absolutelyContinuousOnInterval_iff_exists_integral_eq`,
  `MonotoneEquation.AbsolutelyContinuousOnInterval.ae_differentiableAt_Ioo`,
  `MonotoneEquation.AbsolutelyContinuousOnInterval.ae_differentiableAt`,
  `MonotoneEquation.AbsolutelyContinuousOnInterval.intervalIntegrable_deriv`,
  `MonotoneEquation.AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`,
  `MonotoneEquation.AbsolutelyContinuousOnInterval.integral_deriv_eq_sub_of_mem_Icc`,
  `MonotoneEquation.AbsolutelyContinuousOnInterval.inner`,
  `MonotoneEquation.AbsolutelyContinuousOnInterval.half_norm_sq`,
  `MonotoneEquation.AbsolutelyContinuousOnInterval.norm_sq_div_two`,
  `MonotoneEquation.AbsolutelyContinuousOnInterval.ae_hasDerivAt_inner_Ioo`,
  `MonotoneEquation.AbsolutelyContinuousOnInterval.ae_hasDerivAt_inner`,
  `MonotoneEquation.AbsolutelyContinuousOnInterval.ae_deriv_inner`,
  `MonotoneEquation.AbsolutelyContinuousOnInterval.ae_hasDerivAt_half_norm_sq`,
  `MonotoneEquation.AbsolutelyContinuousOnInterval.ae_deriv_half_norm_sq`,
  `MonotoneEquation.AbsolutelyContinuousOnInterval.ae_deriv_norm_sq_div_two`,
  `MonotoneEquation.inner_nonneg_of_isMonotoneOperator_of_hasDerivWithinAt_Ici`,
  `MonotoneEquation.inner_nonneg_of_isMonotoneOperator_of_hasDerivAt`,
  `MonotoneEquation.inner_deriv_nonneg_of_isMonotoneOperator`,
  `MonotoneEquation.eq_add_integral_of_ae_deriv_eq`,
  `MonotoneEquation.hasDerivWithinAt_Ici_of_ae_deriv_eq_of_continuousOn`,
  `MonotoneEquation.derivWithin_Ici_of_ae_deriv_eq_of_continuousOn`,
  `MonotoneEquation.hasDerivAt_of_ae_deriv_eq_of_continuousOn`,
  `MonotoneEquation.deriv_eq_of_ae_deriv_eq_of_continuousOn`,
  `MonotoneEquation.absolutelyContinuousOnInterval_comp_of_hasDerivAt`,
  `MonotoneEquation.ae_hasDerivAt_comp_of_hasDerivAt`,
  `MonotoneEquation.ae_deriv_comp_of_hasDerivAt`,
  `MonotoneEquation.ae_deriv_comp_Ioo_of_hasDerivAt`,
  `MonotoneEquation.absolutelyContinuousOnInterval_comp_of_contDiffOn`,
  `MonotoneEquation.ae_deriv_comp_of_contDiffOn`,
  `MonotoneEquation.ae_deriv_comp_Ioo_of_contDiffOn`,
  `MonotoneEquation.absolutelyContinuousOnInterval_comp_of_contDiffOn_pos`,
  `MonotoneEquation.ae_deriv_comp_of_contDiffOn_pos`,
  `MonotoneEquation.ae_deriv_comp_Ioo_of_contDiffOn_pos`.
- Continuous-time Opial convergence:
  `MonotoneEquation.isBounded_image_Ici_of_tendsto_norm_sub`,
  `MonotoneEquation.eq_of_tendsto_toWeakSpace_of_tendsto_norm_sub`,
  `MonotoneEquation.continuous_opial_existsUnique`,
  `MonotoneEquation.continuous_opial`.
- Dissipative limsup & Cesàro integral vanishing:
  `MonotoneEquation.tendsto_integral_atTop_iff_not_integrableOn_Ici`,
  `MonotoneEquation.le_max_sSup_of_deriv_add_mul_le`,
  `MonotoneEquation.bddAbove_image_Ici_of_deriv_add_mul_le`,
  `MonotoneEquation.isBounded_image_Ici_of_deriv_add_mul_le`,
  `MonotoneEquation.limsup_ereal_le_of_deriv_add_mul_le`,
  `MonotoneEquation.limsup_ereal_le_of_deriv_add_mul_le_of_not_integrableOn`,
  `MonotoneEquation.limsup_le_of_deriv_add_mul_le`,
  `MonotoneEquation.limsup_le_of_deriv_add_mul_le_of_isBounded`,
  `MonotoneEquation.intervalIntegrable_mul_of_integrableOn_Ici_of_monotoneOn`,
  `MonotoneEquation.tendsto_inv_mul_integral_mul_zero`.
- Benchmark & sharpness witnesses:
  `MonotoneEquation.not_finiteDimensional_lp_nat_two`,
  `MonotoneEquation.komura_lp_nat_two_witness`,
  `MonotoneEquation.dissipative_limsup_not_bddBelow_witness`,
  `MonotoneEquation.continuous_opial_planar_rotation_sharpness_witness`.

## References

* Radu Ioan Boț, Dang-Khoa Nguyen, *Tikhonov regularization of monotone operator flows not only
  ensures strong convergence of the trajectories but also speeds up the vanishing of the
  residuals*, arXiv:2406.00852 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology InnerProductSpace ENNReal NNReal

namespace MonotoneEquation

/-! ### Section 1: Komura–Brézis Characterization of Hilbert-Space Absolutely Continuous Curves -/

section KomuraPartOne

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma countable_of_hilbertBasis_separable
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [SeparableSpace K]
    {ι : Type*} (e : HilbertBasis ι ℝ K) : Countable ι := by
  have hdisj : Pairwise fun i j : ι ↦
      Disjoint (Metric.ball (e i) (1 / 2 : ℝ)) (Metric.ball (e j) (1 / 2 : ℝ)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    have hdist : dist (e i) (e j) < 1 := calc
      dist (e i) (e j) ≤ dist (e i) z + dist z (e j) := dist_triangle _ _ _
      _ = dist z (e i) + dist z (e j) := by rw [dist_comm (e i) z]
      _ < 1 / 2 + 1 / 2 := add_lt_add (Metric.mem_ball.mp hzi) (Metric.mem_ball.mp hzj)
      _ = 1 := by norm_num
    rw [dist_eq_norm] at hdist
    have hsq : ‖e i - e j‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, e.orthonormal.1 i, e.orthonormal.1 j, e.orthonormal.2 hij]
      norm_num
    linarith [sq_lt_sq' (by linarith [norm_nonneg (e i - e j)]) hdist]
  exact Pairwise.countable_of_isOpen_disjoint hdisj (fun _ ↦ Metric.isOpen_ball)
    fun i ↦ ⟨e i, Metric.mem_ball_self (by positivity)⟩

private lemma exists_monotone_variation_lip
    {E : Type*} [SeminormedAddCommGroup E] {u : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hu : AbsolutelyContinuousOnInterval u a b) :
    ∃ V : ℝ → ℝ, Monotone V ∧
      ∀ x y, a ≤ x → x ≤ y → y ≤ b → ‖u y - u x‖ ≤ V y - V x := by
  have hbv : BoundedVariationOn u (Set.Icc a b) := by
    simpa only [uIcc_of_le hab] using hu.boundedVariationOn
  let clamp : ℝ → ℝ := fun t ↦ min (max t a) b
  have hclamp_mono : Monotone clamp := fun x y hxy ↦ min_le_min_right b (max_le_max_right a hxy)
  let V : ℝ → ℝ := fun t ↦ (eVariationOn u (Set.Icc a (clamp t))).toReal
  have hvar_ne_top : ∀ t, eVariationOn u (Set.Icc a (clamp t)) ≠ ⊤ :=
    fun t ↦ hbv.mono fun _ hx ↦ ⟨hx.1, hx.2.trans (min_le_right _ _)⟩
  refine ⟨V, fun x y hxy ↦ ENNReal.toReal_mono (hvar_ne_top y)
    (eVariationOn.mono u (Set.Icc_subset_Icc_right (hclamp_mono hxy))), ?_⟩
  intro x y hax hxy hyb
  have hcx : clamp x = x := by
    dsimp only [clamp]
    rw [max_eq_left hax, min_eq_left (hxy.trans hyb)]
  have hcy : clamp y = y := by
    dsimp only [clamp]
    rw [max_eq_left (hax.trans hxy), min_eq_left hyb]
  have hadd : eVariationOn u (Set.Icc a x) + eVariationOn u (Set.Icc x y) =
      eVariationOn u (Set.Icc a y) := by
    simpa using eVariationOn.Icc_add_Icc u (s := Set.univ) hax hxy trivial
  have hxy_ne : eVariationOn u (Set.Icc x y) ≠ ⊤ := hbv.mono (Set.Icc_subset_Icc hax hyb)
  have hax_ne : eVariationOn u (Set.Icc a x) ≠ ⊤ :=
    hbv.mono (Set.Icc_subset_Icc_right (hxy.trans hyb))
  have hV_sub : V y - V x = (eVariationOn u (Set.Icc x y)).toReal := by
    dsimp only [V]
    rw [hcx, hcy, ← hadd, ENNReal.toReal_add hax_ne hxy_ne, add_sub_cancel_left]
  rw [hV_sub, ← dist_eq_norm, dist_edist]
  exact ENNReal.toReal_mono hxy_ne (eVariationOn.edist_le u ⟨hxy, le_rfl⟩ ⟨le_rfl, hxy⟩)

private lemma hasDerivAt_ae_of_eq_add_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {u g : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hg : IntervalIntegrable g volume a b)
    (hu_eq : ∀ t ∈ Set.Icc a b, u t = u a + ∫ s in a..t, g s) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), HasDerivAt u (g t) t := by
  rcases hab.eq_or_lt with rfl | _
  · simp
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hg.ae_hasDerivAt_integral] with t ht ht_mem
  have ht_uIcc : t ∈ uIcc a b := (uIcc_of_le hab).symm ▸ Ioo_subset_Icc_self ht_mem
  have h_int : HasDerivAt (fun x ↦ u a + ∫ s in a..x, g s) (g t) t := by
    simpa using (ht ht_uIcc a left_mem_uIcc).const_add (u a)
  refine h_int.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with x hx
  exact hu_eq x (Ioo_subset_Icc_self hx)

private lemma exists_integral_eq_of_absolutelyContinuousOnInterval
    {u : ℝ → H} {a b : ℝ} (hab : a ≤ b) (hu : AbsolutelyContinuousOnInterval u a b) :
    ∃ g : ℝ → H, IntervalIntegrable g volume a b ∧
      ∀ t ∈ Set.Icc a b, u t = u a + ∫ s in a..t, g s := by
  rcases hab.eq_or_lt with rfl | _
  · refine ⟨0, IntervalIntegrable.refl, fun t ht ↦ ?_⟩
    rw [Set.Icc_self, Set.mem_singleton_iff] at ht
    simp [ht]
  have hu_cont : ContinuousOn (fun t ↦ u t - u a) (Set.Icc a b) :=
    ((uIcc_of_le hab ▸ hu.continuousOn) : ContinuousOn u (Set.Icc a b)).sub continuousOn_const
  let S₀ : Set H := (fun t ↦ u t - u a) '' Set.Icc a b
  let H₀ : Submodule ℝ H := (Submodule.span ℝ S₀).topologicalClosure
  have : CompleteSpace H₀ := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hS₀_sep : IsSeparable S₀ := by
    rw [show S₀ = Set.range ((Set.Icc a b).domRestrict (fun t ↦ u t - u a)) from
      (Set.range_domRestrict _ _).symm]
    exact isSeparable_range hu_cont.domRestrict
  have : SeparableSpace H₀ :=
    (Submodule.topologicalClosure_coe (Submodule.span ℝ S₀) ▸ hS₀_sep.span.closure).separableSpace
  obtain ⟨ι, e, -⟩ := exists_hilbertBasis ℝ H₀
  have : Countable ι := countable_of_hilbertBasis_separable e
  have hmem_H₀ : ∀ t ∈ Set.Icc a b, u t - u a ∈ H₀ := fun t ht ↦
    Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨t, ht, rfl⟩)
  obtain ⟨V, hV_mono, hV_lip⟩ := exists_monotone_variation_lip hab hu
  let coord : ι → ℝ → ℝ := fun i t ↦ ⟪(e i : H), u t - u a⟫_ℝ
  have hcoord_ac : ∀ i : ι, AbsolutelyContinuousOnInterval (coord i) a b := fun i ↦
    (innerSL ℝ (e i : H)).lipschitzWith.comp_absolutelyContinuousOnInterval
      (hu.sub (LipschitzWith.const (u a)).lipschitzOnWith.absolutelyContinuousOnInterval)
  have hae_coord : ∀ᵐ s, ∀ i : ι, s ∈ uIcc a b → DifferentiableAt ℝ (coord i) s :=
    ae_all_iff.mpr fun i ↦ (hcoord_ac i).ae_differentiableAt
  have hae_bessel : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)),
      Memℓp (fun i : ι ↦ deriv (coord i) s) 2 ∧
        ∀ (hlp : Memℓp (fun i : ι ↦ deriv (coord i) s) 2),
          ‖(⟨fun i : ι ↦ deriv (coord i) s, hlp⟩ : lp (fun _ : ι ↦ ℝ) 2)‖ ≤ deriv V s := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hV_mono.ae_differentiableAt, hae_coord] with s hsV hsc hs_mem
    have hs_uIcc : s ∈ uIcc a b := (uIcc_of_le hab).symm ▸ Ioo_subset_Icc_self hs_mem
    have hderivV_nn : 0 ≤ deriv V s := hV_mono.deriv_nonneg
    have hsum_le : ∀ F : Finset ι,
        ∑ i ∈ F, ‖deriv (coord i) s‖ ^ (2 : ℝ≥0∞).toReal ≤ (deriv V s) ^ (2 : ℝ≥0∞).toReal := by
      intro F
      rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
      simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]
      have h_ev : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h ∧ s + h ≤ b := by
        filter_upwards [eventually_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
          (Iio_mem_nhds (sub_pos.mpr hs_mem.2))] with h hh1 hh2
        exact ⟨hh1, by linarith⟩
      have h_ineq : ∀ᶠ h : ℝ in 𝓝[>] 0,
          ∑ i ∈ F, (slope (coord i) s (s + h)) ^ 2 ≤ (slope V s (s + h)) ^ 2 := by
        filter_upwards [h_ev] with h ⟨hh_pos, hsh_b⟩
        have hdiff_mem : h⁻¹ • (u (s + h) - u s) ∈ H₀ := by
          rw [show u (s + h) - u s = (u (s + h) - u a) - (u s - u a) by abel]
          exact H₀.smul_mem h⁻¹ (H₀.sub_mem (hmem_H₀ _ ⟨by linarith [hs_mem.1], hsh_b⟩)
            (hmem_H₀ _ (Ioo_subset_Icc_self hs_mem)))
        let dq : H₀ := ⟨h⁻¹ • (u (s + h) - u s), hdiff_mem⟩
        have hdq_in : ∀ i : ι, ⟪e i, dq⟫_ℝ = slope (coord i) s (s + h) := fun i ↦ by
          change ⟪(e i : H), h⁻¹ • (u (s + h) - u s)⟫_ℝ = _
          rw [real_inner_smul_right,
            show u (s + h) - u s = (u (s + h) - u a) - (u s - u a) by abel, inner_sub_right]
          simp [coord, slope_def_field, div_eq_inv_mul]
        have hdq_nm : ‖dq‖ ≤ slope V s (s + h) := by
          change ‖h⁻¹ • (u (s + h) - u s)‖ ≤ _
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hh_pos, slope_def_field,
            add_sub_cancel_left, div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left
            (hV_lip s (s + h) hs_mem.1.le (by linarith) hsh_b) (inv_nonneg.mpr hh_pos.le)
        calc ∑ i ∈ F, (slope (coord i) s (s + h)) ^ 2
            = ∑ i ∈ F, ‖⟪e i, dq⟫_ℝ‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
              rw [hdq_in i, Real.norm_eq_abs, sq_abs]
          _ ≤ ‖dq‖ ^ 2 := e.orthonormal.sum_inner_products_le dq
          _ ≤ (slope V s (s + h)) ^ 2 := sq_le_sq' (by linarith [norm_nonneg dq]) hdq_nm
      have htend_add : Tendsto (fun h : ℝ ↦ s + h) (𝓝[>] 0) (𝓝[≠] s) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc : Tendsto (fun h : ℝ ↦ s + h) (𝓝 0) (𝓝 (s + 0)) :=
            tendsto_const_nhds.add tendsto_id
          rw [add_zero] at hc
          exact hc.mono_left nhdsWithin_le_nhds
        · filter_upwards [eventually_mem_nhdsWithin] with h hh
          have hh_pos : 0 < h := hh
          exact ne_of_gt (lt_add_of_pos_right s hh_pos)
      exact le_of_tendsto_of_tendsto
        (tendsto_finsetSum F fun i _ ↦
          ((hsc i hs_uIcc).hasDerivAt.tendsto_slope.comp htend_add).pow 2)
        ((hsV.hasDerivAt.tendsto_slope.comp htend_add).pow 2) h_ineq
    exact ⟨memℓp_gen' hsum_le, fun _ ↦ lp.norm_le_of_forall_sum_le (by norm_num) hderivV_nn hsum_le⟩
  let g₀ : ℝ → H₀ := fun s ↦ ∑' i : ι, deriv (coord i) s • e i
  have hg₀_meas : StronglyMeasurable g₀ :=
    StronglyMeasurable.tsum fun i ↦ (stronglyMeasurable_deriv (coord i)).smul_const (e i)
  have hg₀_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc a b)),
      ‖g₀ s‖ ≤ deriv V s ∧ ∀ i : ι, ⟪e i, g₀ s⟫_ℝ = deriv (coord i) s := by
    rw [restrict_Ioc_eq_restrict_Icc, ← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [hae_bessel] with s ⟨hlp, hnorm⟩
    let v_lp : lp (fun _ : ι ↦ ℝ) 2 := ⟨fun i ↦ deriv (coord i) s, hlp⟩
    have hg₀_eq : g₀ s = e.repr.symm v_lp := (e.hasSum_repr_symm v_lp).tsum_eq
    refine ⟨by rw [hg₀_eq, LinearIsometryEquiv.norm_map]; exact hnorm hlp, fun i ↦ ?_⟩
    rw [hg₀_eq, ← e.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hg₀_int : IntervalIntegrable g₀ volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (hV_mono.monotoneOn _).intervalIntegrable_deriv).mono' hg₀_meas.aestronglyMeasurable
      (by filter_upwards [hg₀_ae] with s hs; exact hs.1)
  let g : ℝ → H := fun s ↦ (g₀ s : H)
  have hg_int : IntervalIntegrable g volume a b :=
    intervalIntegrable_iff.mpr (H₀.subtypeL.integrable_comp hg₀_int.def')
  refine ⟨g, hg_int, fun t ht ↦ ?_⟩
  have hsub_uIcc : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le hab]
    exact Set.Icc_subset_Icc_right ht.2
  have hg₀_int_t : IntervalIntegrable g₀ volume a t := hg₀_int.mono_set hsub_uIcc
  have hw₀_eq : (∫ s in a..t, g₀ s) = ⟨u t - u a, hmem_H₀ t ht⟩ := by
    apply e.repr.injective
    ext i
    rw [e.repr_apply_apply, e.repr_apply_apply]
    have hcomm := (innerSL ℝ (e i)).intervalIntegral_comp_comm hg₀_int_t
    simp only [innerSL_apply_apply] at hcomm
    rw [← hcomm]
    have hcongr : ∫ s in a..t, ⟪e i, g₀ s⟫_ℝ = ∫ s in a..t, deriv (coord i) s := by
      refine intervalIntegral.integral_congr_ae_restrict ?_
      rw [uIoc_of_le ht.1]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Set.Ioc_subset_Ioc_right ht.2) hg₀_ae] with s hs using hs.2 i
    rw [hcongr, ((hcoord_ac i).mono hsub_uIcc).integral_deriv_eq_sub]
    simp [coord]
  have hg_eq : ∫ s in a..t, g s = u t - u a := by
    change ∫ s in a..t, H₀.subtypeL (g₀ s) = u t - u a
    rw [H₀.subtypeL.intervalIntegral_comp_comm hg₀_int_t, hw₀_eq]
    rfl
  rw [hg_eq, add_sub_cancel]

/-- **Komura–Brézis Radon–Nikodym theorem**: for `a ≤ b`, `u : ℝ → H` into a real Hilbert space is
absolutely continuous on `[a, b]` iff `u t = u a + ∫ s in a..t, g s` on `[a, b]` for some Bochner
interval-integrable `g : ℝ → H`. -/
theorem absolutelyContinuousOnInterval_iff_exists_integral_eq
    {u : ℝ → H} {a b : ℝ} (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval u a b ↔
      ∃ g : ℝ → H, IntervalIntegrable g volume a b ∧
        ∀ t ∈ Set.Icc a b, u t = u a + ∫ s in a..t, g s := by
  refine ⟨exists_integral_eq_of_absolutelyContinuousOnInterval hab, ?_⟩
  rintro ⟨g, hg, hu_eq⟩
  refine ((LipschitzWith.const (u a)).lipschitzOnWith.absolutelyContinuousOnInterval.add
    (hg.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)).congr ?_
  rw [uIcc_of_le hab]
  exact fun t ht ↦ (hu_eq t ht).symm

/-- Every absolutely continuous curve `u : ℝ → H` in a real Hilbert space is differentiable almost
everywhere on `(a, b)`. -/
theorem AbsolutelyContinuousOnInterval.ae_differentiableAt_Ioo
    {u : ℝ → H} {a b : ℝ} (hu : AbsolutelyContinuousOnInterval u a b) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), DifferentiableAt ℝ u t := by
  rcases le_or_gt a b with hab | hba
  · obtain ⟨g, hg, hu_eq⟩ := (absolutelyContinuousOnInterval_iff_exists_integral_eq hab).mp hu
    filter_upwards [hasDerivAt_ae_of_eq_add_integral hab hg hu_eq] with _ ht
    exact ht.differentiableAt
  · simp [Set.Ioo_eq_empty (not_lt.mpr hba.le)]

/-- Every absolutely continuous curve `u : ℝ → H` in a real Hilbert space is differentiable almost
everywhere on `[a, b]`. -/
theorem AbsolutelyContinuousOnInterval.ae_differentiableAt
    {u : ℝ → H} {a b : ℝ} (hu : AbsolutelyContinuousOnInterval u a b) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc a b)), DifferentiableAt ℝ u t := by
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact AbsolutelyContinuousOnInterval.ae_differentiableAt_Ioo hu

/-- For an absolutely continuous curve `u : ℝ → H` in a real Hilbert space, `deriv u` is Bochner
interval integrable on `a..b`. -/
theorem AbsolutelyContinuousOnInterval.intervalIntegrable_deriv
    {u : ℝ → H} {a b : ℝ} (hu : AbsolutelyContinuousOnInterval u a b) :
    IntervalIntegrable (deriv u) volume a b := by
  wlog hab : a ≤ b generalizing a b
  · exact (this hu.symm (le_of_not_ge hab)).symm
  obtain ⟨g, hg, hu_eq⟩ := (absolutelyContinuousOnInterval_iff_exists_integral_eq hab).mp hu
  refine hg.congr_ae ?_
  rw [Filter.EventuallyEq, uIoc_of_le hab, restrict_Ioc_eq_restrict_Icc,
    ← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [hasDerivAt_ae_of_eq_add_integral hab hg hu_eq] with _ ht using ht.deriv.symm

/-- Fundamental theorem of calculus for a Hilbert-space absolutely continuous curve `u : ℝ → H`:
`∫ s in a..b, deriv u s = u b - u a`. -/
theorem AbsolutelyContinuousOnInterval.integral_deriv_eq_sub
    {u : ℝ → H} {a b : ℝ} (hu : AbsolutelyContinuousOnInterval u a b) :
    ∫ s in a..b, deriv u s = u b - u a := by
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, this hu.symm (le_of_not_ge hab), neg_sub]
  obtain ⟨g, hg, hu_eq⟩ := (absolutelyContinuousOnInterval_iff_exists_integral_eq hab).mp hu
  have hcongr : ∫ s in a..b, deriv u s = ∫ s in a..b, g s := by
    refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le hab, restrict_Ioc_eq_restrict_Icc, ← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [hasDerivAt_ae_of_eq_add_integral hab hg hu_eq] with _ ht using ht.deriv
  rw [hcongr, hu_eq b ⟨hab, le_rfl⟩, add_sub_cancel_left]

/-- Subinterval FTC for a Hilbert-space absolutely continuous curve: for every `t ∈ [a, b]`,
`∫ s in a..t, deriv u s = u t - u a`. -/
theorem AbsolutelyContinuousOnInterval.integral_deriv_eq_sub_of_mem_Icc
    {u : ℝ → H} {a b : ℝ} (hu : AbsolutelyContinuousOnInterval u a b)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ∫ s in a..t, deriv u s = u t - u a := by
  have hsub : uIcc a t ⊆ uIcc a b := by
    rw [uIcc_of_le ht.1, uIcc_of_le (ht.1.trans ht.2)]
    exact Set.Icc_subset_Icc_right ht.2
  exact AbsolutelyContinuousOnInterval.integral_deriv_eq_sub (hu.mono hsub)

end KomuraPartOne

section KomuraPartTwo

/-- The scalar inner-product pairing `t ↦ ⟪u t, w t⟫_ℝ` of two absolutely continuous curves in a
real inner product space is absolutely continuous. -/
theorem AbsolutelyContinuousOnInterval.inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u w : ℝ → E} {a b : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b) (hw : AbsolutelyContinuousOnInterval w a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ⟪u t, w t⟫_ℝ) a b :=
  (hu.prodMk hw).comp_of_contDiffAt (φ := fun p : E × E ↦ ⟪p.1, p.2⟫_ℝ)
    fun _ _ ↦ contDiff_inner.contDiffAt

/-- For an absolutely continuous curve `u : ℝ → E` in a real inner product space,
`t ↦ (1 / 2 : ℝ) * ‖u t‖ ^ 2` is absolutely continuous. -/
theorem AbsolutelyContinuousOnInterval.half_norm_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : ℝ → E} {a b : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ (1 / 2 : ℝ) * ‖u t‖ ^ 2) a b :=
  ((AbsolutelyContinuousOnInterval.inner hu hu).const_mul (1 / 2 : ℝ)).congr
    fun _ _ ↦ by simp

/-- For an absolutely continuous curve `u : ℝ → E` in a real inner product space,
`t ↦ ‖u t‖ ^ 2 / 2` is absolutely continuous. -/
theorem AbsolutelyContinuousOnInterval.norm_sq_div_two
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {u : ℝ → E} {a b : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ‖u t‖ ^ 2 / 2) a b :=
  (AbsolutelyContinuousOnInterval.half_norm_sq hu).congr fun _ _ ↦ by ring

section HilbertProductRule

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Almost-everywhere `HasDerivAt` product rule on `(a, b)` for `t ↦ ⟪u t, w t⟫_ℝ`. -/
theorem AbsolutelyContinuousOnInterval.ae_hasDerivAt_inner_Ioo
    {u w : ℝ → H} {a b : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b) (hw : AbsolutelyContinuousOnInterval w a b) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)),
      HasDerivAt (fun s ↦ ⟪u s, w s⟫_ℝ) (⟪deriv u t, w t⟫_ℝ + ⟪u t, deriv w t⟫_ℝ) t := by
  filter_upwards [AbsolutelyContinuousOnInterval.ae_differentiableAt_Ioo hu,
    AbsolutelyContinuousOnInterval.ae_differentiableAt_Ioo hw] with _ htu htw
  rw [add_comm]
  exact htu.hasDerivAt.inner ℝ htw.hasDerivAt

/-- Almost-everywhere `HasDerivAt` product rule on `[a, b]` for `t ↦ ⟪u t, w t⟫_ℝ`. -/
theorem AbsolutelyContinuousOnInterval.ae_hasDerivAt_inner
    {u w : ℝ → H} {a b : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b) (hw : AbsolutelyContinuousOnInterval w a b) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
      HasDerivAt (fun s ↦ ⟪u s, w s⟫_ℝ) (⟪deriv u t, w t⟫_ℝ + ⟪u t, deriv w t⟫_ℝ) t := by
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact AbsolutelyContinuousOnInterval.ae_hasDerivAt_inner_Ioo hu hw

/-- Almost-everywhere derivative formula on `[a, b]` for `t ↦ ⟪u t, w t⟫_ℝ`. -/
theorem AbsolutelyContinuousOnInterval.ae_deriv_inner
    {u w : ℝ → H} {a b : ℝ}
    (hu : AbsolutelyContinuousOnInterval u a b) (hw : AbsolutelyContinuousOnInterval w a b) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
      deriv (fun s ↦ ⟪u s, w s⟫_ℝ) t = ⟪deriv u t, w t⟫_ℝ + ⟪u t, deriv w t⟫_ℝ := by
  filter_upwards [AbsolutelyContinuousOnInterval.ae_hasDerivAt_inner hu hw] with _ ht using ht.deriv

/-- Almost-everywhere `HasDerivAt` chain rule on `[a, b]` for `t ↦ (1 / 2 : ℝ) * ‖u t‖ ^ 2`. -/
theorem AbsolutelyContinuousOnInterval.ae_hasDerivAt_half_norm_sq
    {u : ℝ → H} {a b : ℝ} (hu : AbsolutelyContinuousOnInterval u a b) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖u s‖ ^ 2) ⟪u t, deriv u t⟫_ℝ t := by
  filter_upwards [AbsolutelyContinuousOnInterval.ae_hasDerivAt_inner hu hu] with t ht
  have hmul := ht.const_mul (1 / 2 : ℝ)
  rw [show (1 / 2 : ℝ) * (⟪deriv u t, u t⟫_ℝ + ⟪u t, deriv u t⟫_ℝ) = ⟪u t, deriv u t⟫_ℝ by
    rw [real_inner_comm (deriv u t) (u t)]; ring] at hmul
  exact hmul.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)

/-- Almost-everywhere derivative formula on `[a, b]` for `t ↦ (1 / 2 : ℝ) * ‖u t‖ ^ 2`. -/
theorem AbsolutelyContinuousOnInterval.ae_deriv_half_norm_sq
    {u : ℝ → H} {a b : ℝ} (hu : AbsolutelyContinuousOnInterval u a b) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
      deriv (fun s ↦ (1 / 2 : ℝ) * ‖u s‖ ^ 2) t = ⟪u t, deriv u t⟫_ℝ := by
  filter_upwards [AbsolutelyContinuousOnInterval.ae_hasDerivAt_half_norm_sq hu] with _ ht
  exact ht.deriv

/-- Almost-everywhere derivative formula on `[a, b]` for `t ↦ ‖u t‖ ^ 2 / 2`. -/
theorem AbsolutelyContinuousOnInterval.ae_deriv_norm_sq_div_two
    {u : ℝ → H} {a b : ℝ} (hu : AbsolutelyContinuousOnInterval u a b) :
    ∀ᵐ t ∂(volume.restrict (Set.Icc a b)),
      deriv (fun s ↦ ‖u s‖ ^ 2 / 2) t = ⟪u t, deriv u t⟫_ℝ := by
  filter_upwards [AbsolutelyContinuousOnInterval.ae_hasDerivAt_half_norm_sq hu] with _ ht
  exact (ht.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by ring)).deriv

end HilbertProductRule

end KomuraPartTwo

section KomuraPartThree

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `M : E → E` is a monotone operator (`IsMonotoneOperator M`) and both `x` and `M ∘ x` have
right derivatives `x'` and `y'` at `t`, then `0 ≤ ⟪x', y'⟫_ℝ`. -/
theorem inner_nonneg_of_isMonotoneOperator_of_hasDerivWithinAt_Ici
    {M : E → E} (hM : IsMonotoneOperator M) {x : ℝ → E} {x' y' : E} {t : ℝ}
    (hx : HasDerivWithinAt x x' (Set.Ici t) t)
    (hMx : HasDerivWithinAt (M ∘ x) y' (Set.Ici t) t) :
    0 ≤ ⟪x', y'⟫_ℝ := by
  have hsdiff : Set.Ici t \ {t} = Set.Ioi t := by
    ext u
    simp [lt_iff_le_and_ne]
  have hx_s : Tendsto (slope x t) (𝓝[>] t) (𝓝 x') := by
    simpa only [hsdiff] using hasDerivWithinAt_iff_tendsto_slope.mp hx
  have hMx_s : Tendsto (slope (M ∘ x) t) (𝓝[>] t) (𝓝 y') := by
    simpa only [hsdiff] using hasDerivWithinAt_iff_tendsto_slope.mp hMx
  refine ge_of_tendsto (hx_s.inner hMx_s) ?_
  filter_upwards [eventually_mem_nhdsWithin] with s hs
  have hpos : 0 < s - t := sub_pos.mpr hs
  rw [slope, slope, vsub_eq_sub, real_inner_smul_left, real_inner_smul_right,
    Function.comp_apply, Function.comp_apply, real_inner_comm]
  exact mul_nonneg (inv_nonneg.mpr hpos.le)
    (mul_nonneg (inv_nonneg.mpr hpos.le) (isMonotoneOperator_iff.mp hM (x s) (x t)))

/-- If `M : E → E` is monotone and `HasDerivAt x x' t` and `HasDerivAt (M ∘ x) y' t`, then
`0 ≤ ⟪x', y'⟫_ℝ`. -/
theorem inner_nonneg_of_isMonotoneOperator_of_hasDerivAt
    {M : E → E} (hM : IsMonotoneOperator M) {x : ℝ → E} {x' y' : E} {t : ℝ}
    (hx : HasDerivAt x x' t) (hMx : HasDerivAt (M ∘ x) y' t) :
    0 ≤ ⟪x', y'⟫_ℝ :=
  inner_nonneg_of_isMonotoneOperator_of_hasDerivWithinAt_Ici hM
    hx.hasDerivWithinAt hMx.hasDerivWithinAt

/-- If `M : E → E` is monotone and both `x` and `M ∘ x` are differentiable at `t`, then
`0 ≤ ⟪deriv x t, deriv (M ∘ x) t⟫_ℝ`. -/
theorem inner_deriv_nonneg_of_isMonotoneOperator
    {M : E → E} (hM : IsMonotoneOperator M) {x : ℝ → E} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hMx : DifferentiableAt ℝ (M ∘ x) t) :
    0 ≤ ⟪deriv x t, deriv (M ∘ x) t⟫_ℝ :=
  inner_nonneg_of_isMonotoneOperator_of_hasDerivAt hM hx.hasDerivAt hMx.hasDerivAt

end KomuraPartThree

section KomuraPartFour

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- If `x : ℝ → H` is locally absolutely continuous on `[t₀, ∞)` and `deriv x = F` a.e. on
`[t₀, ∞)`, then `x t = x t₀ + ∫ s in t₀..t, F s` for all `t ≥ t₀`. -/
theorem eq_add_integral_of_ae_deriv_eq
    {x F : ℝ → H} {t₀ : ℝ}
    (hx : ∀ T ≥ t₀, AbsolutelyContinuousOnInterval x t₀ T)
    (hderiv : ∀ᵐ t ∂(volume.restrict (Set.Ici t₀)), deriv x t = F t)
    {t : ℝ} (ht : t₀ ≤ t) :
    x t = x t₀ + ∫ s in t₀..t, F s := by
  have hcongr : ∫ s in t₀..t, deriv x s = ∫ s in t₀..t, F s := by
    refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le ht]
    exact ae_restrict_of_ae_restrict_of_subset (fun _ hs ↦ hs.1.le) hderiv
  rw [← hcongr, AbsolutelyContinuousOnInterval.integral_deriv_eq_sub (hx t ht), add_sub_cancel]

/-- Continuous-RHS upgrade on `[t₀, ∞)`: if `x : ℝ → H` is locally absolutely continuous on
`[t₀, ∞)`, `F` is continuous on `[t₀, ∞)`, and `deriv x = F` a.e. on `[t₀, ∞)`, then
`HasDerivWithinAt x (F t) (Set.Ici t₀) t` holds for every `t ≥ t₀`. -/
theorem hasDerivWithinAt_Ici_of_ae_deriv_eq_of_continuousOn
    {x F : ℝ → H} {t₀ : ℝ}
    (hx : ∀ T ≥ t₀, AbsolutelyContinuousOnInterval x t₀ T)
    (hF : ContinuousOn F (Set.Ici t₀))
    (hderiv : ∀ᵐ t ∂(volume.restrict (Set.Ici t₀)), deriv x t = F t)
    {t : ℝ} (ht : t₀ ≤ t) :
    HasDerivWithinAt x (F t) (Set.Ici t₀) t := by
  rcases ht.eq_or_lt with rfl | ht_lt
  · have hmeas : StronglyMeasurableAtFilter F (𝓝[>] t₀) :=
      (hF.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi t₀
    have hint_d : HasDerivWithinAt (fun u ↦ x t₀ + ∫ s in t₀..u, F s) (F t₀) (Set.Ici t₀) t₀ := by
      simpa using (intervalIntegral.integral_hasDerivWithinAt_right
        IntervalIntegrable.refl hmeas ((hF t₀ le_rfl).mono Ioi_subset_Ici_self)).const_add (x t₀)
    exact hint_d.congr (fun u hu ↦ eq_add_integral_of_ae_deriv_eq hx hderiv hu) (by simp)
  · have hint : IntervalIntegrable F volume t₀ t :=
      (hF.mono (by rw [uIcc_of_le ht]; exact fun _ hs ↦ hs.1)).intervalIntegrable
    have hmeas : StronglyMeasurableAtFilter F (𝓝 t) :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi (hF.mono Ioi_subset_Ici_self) t ht_lt
    have hint_d : HasDerivAt (fun u ↦ x t₀ + ∫ s in t₀..u, F s) (F t) t := by
      simpa using (intervalIntegral.integral_hasDerivAt_right hint hmeas
        ((hF t ht).continuousAt (Ici_mem_nhds ht_lt))).const_add (x t₀)
    refine (hint_d.congr_of_eventuallyEq ?_).hasDerivWithinAt
    filter_upwards [Ici_mem_nhds ht_lt] with u hu
    exact eq_add_integral_of_ae_deriv_eq hx hderiv hu

/-- Under the hypotheses of `hasDerivWithinAt_Ici_of_ae_deriv_eq_of_continuousOn`,
`derivWithin x (Set.Ici t₀) t = F t` holds at every `t ≥ t₀`. -/
theorem derivWithin_Ici_of_ae_deriv_eq_of_continuousOn
    {x F : ℝ → H} {t₀ : ℝ}
    (hx : ∀ T ≥ t₀, AbsolutelyContinuousOnInterval x t₀ T)
    (hF : ContinuousOn F (Set.Ici t₀))
    (hderiv : ∀ᵐ t ∂(volume.restrict (Set.Ici t₀)), deriv x t = F t)
    {t : ℝ} (ht : t₀ ≤ t) :
    derivWithin x (Set.Ici t₀) t = F t :=
  (hasDerivWithinAt_Ici_of_ae_deriv_eq_of_continuousOn hx hF hderiv ht).derivWithin
    (uniqueDiffOn_Ici t₀ t ht)

/-- Under the hypotheses of `hasDerivWithinAt_Ici_of_ae_deriv_eq_of_continuousOn`,
`HasDerivAt x (F t) t` holds at every `t > t₀`. -/
theorem hasDerivAt_of_ae_deriv_eq_of_continuousOn
    {x F : ℝ → H} {t₀ : ℝ}
    (hx : ∀ T ≥ t₀, AbsolutelyContinuousOnInterval x t₀ T)
    (hF : ContinuousOn F (Set.Ici t₀))
    (hderiv : ∀ᵐ t ∂(volume.restrict (Set.Ici t₀)), deriv x t = F t)
    {t : ℝ} (ht : t₀ < t) :
    HasDerivAt x (F t) t :=
  (hasDerivWithinAt_Ici_of_ae_deriv_eq_of_continuousOn hx hF hderiv ht.le).hasDerivAt
    (Ici_mem_nhds ht)

/-- Under the hypotheses of `hasDerivWithinAt_Ici_of_ae_deriv_eq_of_continuousOn`,
`deriv x t = F t` holds everywhere on `(t₀, ∞)`. -/
theorem deriv_eq_of_ae_deriv_eq_of_continuousOn
    {x F : ℝ → H} {t₀ : ℝ}
    (hx : ∀ T ≥ t₀, AbsolutelyContinuousOnInterval x t₀ T)
    (hF : ContinuousOn F (Set.Ici t₀))
    (hderiv : ∀ᵐ t ∂(volume.restrict (Set.Ici t₀)), deriv x t = F t)
    {t : ℝ} (ht : t₀ < t) :
    deriv x t = F t :=
  (hasDerivAt_of_ae_deriv_eq_of_continuousOn hx hF hderiv ht).deriv

private lemma comp_time_rescaling_integral_eq
    {u : ℝ → H} {τ τ' : ℝ → ℝ} {s₀ S : ℝ} (hs : s₀ ≤ S)
    (hu : AbsolutelyContinuousOnInterval u (τ s₀) (τ S))
    (hτ_cont : ContinuousOn τ (Set.Icc s₀ S))
    (hτ_deriv : ∀ s ∈ Set.Ioo s₀ S, HasDerivAt τ (τ' s) s)
    (hτ'_nonneg : ∀ s ∈ Set.Ioo s₀ S, 0 ≤ τ' s) :
    IntervalIntegrable (fun v ↦ τ' v • deriv u (τ v)) volume s₀ S ∧
      ∀ s ∈ Set.Icc s₀ S, u (τ s) = u (τ s₀) + ∫ v in s₀..s, τ' v • deriv u (τ v) := by
  have hτ_mono : MonotoneOn τ (Set.Icc s₀ S) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ S) hτ_cont ?_ ?_
    · rw [interior_Icc]; exact fun z hz ↦ (hτ_deriv z hz).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro z hz; simpa only [(hτ_deriv z hz).deriv] using hτ'_nonneg z hz
  have hτ_uIcc : ContinuousOn τ (uIcc s₀ S) := by rwa [uIcc_of_le hs]
  have hint_comp : IntervalIntegrable (fun v ↦ τ' v • deriv u (τ v)) volume s₀ S :=
    (intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonneg hτ_uIcc
      (by simpa only [min_eq_left hs, max_eq_right hs] using hτ_deriv)
      (by simpa only [min_eq_left hs, max_eq_right hs] using hτ'_nonneg)).mpr
      (AbsolutelyContinuousOnInterval.intervalIntegrable_deriv hu)
  refine ⟨hint_comp, fun s hs_mem ↦ ?_⟩
  have hτs_mem : τ s ∈ Set.Icc (τ s₀) (τ S) :=
    ⟨hτ_mono ⟨le_rfl, hs⟩ hs_mem hs_mem.1, hτ_mono hs_mem ⟨hs, le_rfl⟩ hs_mem.2⟩
  have hτ_cont_s : ContinuousOn τ (uIcc s₀ s) :=
    (uIcc_of_le hs_mem.1).symm ▸ hτ_cont.mono (Set.Icc_subset_Icc_right hs_mem.2)
  have hchg := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := deriv u) hτ_cont_s
    (by simpa only [min_eq_left hs_mem.1, max_eq_right hs_mem.1] using
      fun z hz ↦ hτ_deriv z (Set.Ioo_subset_Ioo_right hs_mem.2 hz))
    (by simpa only [min_eq_left hs_mem.1, max_eq_right hs_mem.1] using
      fun z hz ↦ hτ'_nonneg z (Set.Ioo_subset_Ioo_right hs_mem.2 hz))
  simp only [Function.comp_apply] at hchg
  rw [hchg, AbsolutelyContinuousOnInterval.integral_deriv_eq_sub_of_mem_Icc hu hτs_mem,
    add_sub_cancel]

/-- Monotone differentiable time-rescaling preserves Hilbert-space absolute continuity on `[s₀, S]`
(`s₀ ≤ S`). -/
theorem absolutelyContinuousOnInterval_comp_of_hasDerivAt
    {u : ℝ → H} {τ τ' : ℝ → ℝ} {s₀ S : ℝ} (hs : s₀ ≤ S)
    (hu : AbsolutelyContinuousOnInterval u (τ s₀) (τ S))
    (hτ_cont : ContinuousOn τ (Set.Icc s₀ S))
    (hτ_deriv : ∀ s ∈ Set.Ioo s₀ S, HasDerivAt τ (τ' s) s)
    (hτ'_nonneg : ∀ s ∈ Set.Ioo s₀ S, 0 ≤ τ' s) :
    AbsolutelyContinuousOnInterval (u ∘ τ) s₀ S := by
  obtain ⟨hint, heq⟩ := comp_time_rescaling_integral_eq hs hu hτ_cont hτ_deriv hτ'_nonneg
  exact (absolutelyContinuousOnInterval_iff_exists_integral_eq hs).mpr ⟨_, hint, heq⟩

/-- Almost-everywhere `HasDerivAt` chain rule on `[s₀, S]` for `u ∘ τ`. -/
theorem ae_hasDerivAt_comp_of_hasDerivAt
    {u : ℝ → H} {τ τ' : ℝ → ℝ} {s₀ S : ℝ} (hs : s₀ ≤ S)
    (hu : AbsolutelyContinuousOnInterval u (τ s₀) (τ S))
    (hτ_cont : ContinuousOn τ (Set.Icc s₀ S))
    (hτ_deriv : ∀ s ∈ Set.Ioo s₀ S, HasDerivAt τ (τ' s) s)
    (hτ'_nonneg : ∀ s ∈ Set.Ioo s₀ S, 0 ≤ τ' s) :
    ∀ᵐ s ∂(volume.restrict (Set.Icc s₀ S)), HasDerivAt (u ∘ τ) (τ' s • deriv u (τ s)) s := by
  obtain ⟨hint, heq⟩ := comp_time_rescaling_integral_eq hs hu hτ_cont hτ_deriv hτ'_nonneg
  rw [← restrict_Ioo_eq_restrict_Icc]
  exact hasDerivAt_ae_of_eq_add_integral hs hint heq

/-- Almost-everywhere derivative chain rule on `[s₀, S]` for `u ∘ τ`. -/
theorem ae_deriv_comp_of_hasDerivAt
    {u : ℝ → H} {τ τ' : ℝ → ℝ} {s₀ S : ℝ} (hs : s₀ ≤ S)
    (hu : AbsolutelyContinuousOnInterval u (τ s₀) (τ S))
    (hτ_cont : ContinuousOn τ (Set.Icc s₀ S))
    (hτ_deriv : ∀ s ∈ Set.Ioo s₀ S, HasDerivAt τ (τ' s) s)
    (hτ'_nonneg : ∀ s ∈ Set.Ioo s₀ S, 0 ≤ τ' s) :
    ∀ᵐ s ∂(volume.restrict (Set.Icc s₀ S)), deriv (u ∘ τ) s = τ' s • deriv u (τ s) := by
  filter_upwards [ae_hasDerivAt_comp_of_hasDerivAt hs hu hτ_cont hτ_deriv hτ'_nonneg] with _ h
  exact h.deriv

/-- Almost-everywhere derivative chain rule on `(s₀, S)` for `u ∘ τ`. -/
theorem ae_deriv_comp_Ioo_of_hasDerivAt
    {u : ℝ → H} {τ τ' : ℝ → ℝ} {s₀ S : ℝ} (hs : s₀ ≤ S)
    (hu : AbsolutelyContinuousOnInterval u (τ s₀) (τ S))
    (hτ_cont : ContinuousOn τ (Set.Icc s₀ S))
    (hτ_deriv : ∀ s ∈ Set.Ioo s₀ S, HasDerivAt τ (τ' s) s)
    (hτ'_nonneg : ∀ s ∈ Set.Ioo s₀ S, 0 ≤ τ' s) :
    ∀ᵐ s ∂(volume.restrict (Set.Ioo s₀ S)), deriv (u ∘ τ) s = τ' s • deriv u (τ s) := by
  rw [restrict_Ioo_eq_restrict_Icc]
  exact ae_deriv_comp_of_hasDerivAt hs hu hτ_cont hτ_deriv hτ'_nonneg

/-- `ContDiffOn ℝ 1` monotone time-rescaling preserves Hilbert-space absolute continuity on
`[s₀, S]` (`s₀ ≤ S`). -/
theorem absolutelyContinuousOnInterval_comp_of_contDiffOn
    {u : ℝ → H} {τ : ℝ → ℝ} {s₀ S : ℝ} (hs : s₀ ≤ S)
    (hu : AbsolutelyContinuousOnInterval u (τ s₀) (τ S))
    (hτ : ContDiffOn ℝ 1 τ (Set.Icc s₀ S))
    (hτ'_nonneg : ∀ s ∈ Set.Ioo s₀ S, 0 ≤ deriv τ s) :
    AbsolutelyContinuousOnInterval (u ∘ τ) s₀ S :=
  absolutelyContinuousOnInterval_comp_of_hasDerivAt hs hu hτ.continuousOn
    (fun s hs_m ↦ ((hτ.differentiableOn one_ne_zero s (Ioo_subset_Icc_self hs_m)).differentiableAt
      (Icc_mem_nhds hs_m.1 hs_m.2)).hasDerivAt) hτ'_nonneg

/-- Almost-everywhere `derivWithin` chain rule on `[s₀, S]` (`s₀ ≤ S`) under a `ContDiffOn ℝ 1`
monotone time-rescaling `τ`. -/
theorem ae_deriv_comp_of_contDiffOn
    {u : ℝ → H} {τ : ℝ → ℝ} {s₀ S : ℝ} (hs : s₀ ≤ S)
    (hu : AbsolutelyContinuousOnInterval u (τ s₀) (τ S))
    (hτ : ContDiffOn ℝ 1 τ (Set.Icc s₀ S))
    (hτ'_nonneg : ∀ s ∈ Set.Ioo s₀ S, 0 ≤ deriv τ s) :
    ∀ᵐ s ∂(volume.restrict (Set.Icc s₀ S)),
      deriv (u ∘ τ) s = derivWithin τ (Set.Icc s₀ S) s • deriv u (τ s) := by
  rw [← restrict_Ioo_eq_restrict_Icc]
  have hae := ae_deriv_comp_Ioo_of_hasDerivAt hs hu hτ.continuousOn
    (fun s hs_m ↦ ((hτ.differentiableOn one_ne_zero s (Ioo_subset_Icc_self hs_m)).differentiableAt
      (Icc_mem_nhds hs_m.1 hs_m.2)).hasDerivAt) hτ'_nonneg
  rw [ae_restrict_iff' measurableSet_Ioo] at hae ⊢
  filter_upwards [hae] with s hs_eq hs_m
  rw [hs_eq hs_m, derivWithin_of_mem_nhds (Icc_mem_nhds hs_m.1 hs_m.2)]

/-- Almost-everywhere `deriv` chain rule on `(s₀, S)` (`s₀ ≤ S`) under a `ContDiffOn ℝ 1`
monotone time-rescaling `τ`. -/
theorem ae_deriv_comp_Ioo_of_contDiffOn
    {u : ℝ → H} {τ : ℝ → ℝ} {s₀ S : ℝ} (hs : s₀ ≤ S)
    (hu : AbsolutelyContinuousOnInterval u (τ s₀) (τ S))
    (hτ : ContDiffOn ℝ 1 τ (Set.Icc s₀ S))
    (hτ'_nonneg : ∀ s ∈ Set.Ioo s₀ S, 0 ≤ deriv τ s) :
    ∀ᵐ s ∂(volume.restrict (Set.Ioo s₀ S)), deriv (u ∘ τ) s = deriv τ s • deriv u (τ s) :=
  ae_deriv_comp_Ioo_of_hasDerivAt hs hu hτ.continuousOn
    (fun s hs_m ↦ ((hτ.differentiableOn one_ne_zero s (Ioo_subset_Icc_self hs_m)).differentiableAt
      (Icc_mem_nhds hs_m.1 hs_m.2)).hasDerivAt) hτ'_nonneg

/-- Strictly increasing `ContDiffOn ℝ 1` time-rescaling on `[s₀, S]` (`s₀ < S`) preserves
Hilbert-space absolute continuity. -/
theorem absolutelyContinuousOnInterval_comp_of_contDiffOn_pos
    {u : ℝ → H} {τ : ℝ → ℝ} {s₀ S : ℝ} (hs : s₀ < S)
    (hu : AbsolutelyContinuousOnInterval u (τ s₀) (τ S))
    (hτ : ContDiffOn ℝ 1 τ (Set.Icc s₀ S))
    (hτ_pos : ∀ s ∈ Set.Icc s₀ S, 0 < derivWithin τ (Set.Icc s₀ S) s) :
    AbsolutelyContinuousOnInterval (u ∘ τ) s₀ S :=
  absolutelyContinuousOnInterval_comp_of_contDiffOn hs.le hu hτ fun s hs_m ↦ by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hs_m.1 hs_m.2)]
    exact (hτ_pos s (Ioo_subset_Icc_self hs_m)).le

/-- Almost-everywhere `derivWithin` chain rule on `[s₀, S]` (`s₀ < S`) under a strictly increasing
`ContDiffOn ℝ 1` time-rescaling `τ`. -/
theorem ae_deriv_comp_of_contDiffOn_pos
    {u : ℝ → H} {τ : ℝ → ℝ} {s₀ S : ℝ} (hs : s₀ < S)
    (hu : AbsolutelyContinuousOnInterval u (τ s₀) (τ S))
    (hτ : ContDiffOn ℝ 1 τ (Set.Icc s₀ S))
    (hτ_pos : ∀ s ∈ Set.Icc s₀ S, 0 < derivWithin τ (Set.Icc s₀ S) s) :
    ∀ᵐ s ∂(volume.restrict (Set.Icc s₀ S)),
      deriv (u ∘ τ) s = derivWithin τ (Set.Icc s₀ S) s • deriv u (τ s) :=
  ae_deriv_comp_of_contDiffOn hs.le hu hτ fun s hs_m ↦ by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hs_m.1 hs_m.2)]
    exact (hτ_pos s (Ioo_subset_Icc_self hs_m)).le

/-- Almost-everywhere `deriv` chain rule on `(s₀, S)` (`s₀ < S`) under a strictly increasing
`ContDiffOn ℝ 1` time-rescaling `τ`. -/
theorem ae_deriv_comp_Ioo_of_contDiffOn_pos
    {u : ℝ → H} {τ : ℝ → ℝ} {s₀ S : ℝ} (hs : s₀ < S)
    (hu : AbsolutelyContinuousOnInterval u (τ s₀) (τ S))
    (hτ : ContDiffOn ℝ 1 τ (Set.Icc s₀ S))
    (hτ_pos : ∀ s ∈ Set.Icc s₀ S, 0 < derivWithin τ (Set.Icc s₀ S) s) :
    ∀ᵐ s ∂(volume.restrict (Set.Ioo s₀ S)), deriv (u ∘ τ) s = deriv τ s • deriv u (τ s) :=
  ae_deriv_comp_Ioo_of_contDiffOn hs.le hu hτ fun s hs_m ↦ by
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hs_m.1 hs_m.2)]
    exact (hτ_pos s (Ioo_subset_Icc_self hs_m)).le

end KomuraPartFour

/-! ### Section 2: Continuous-Time Opial Convergence -/

section ContinuousOpial

/-- Eventual norm boundedness of a continuous-time trajectory `x : ℝ → E` from existence of an
anchor limit `lim_{t → +∞} ‖x t - ξ‖` for `ξ ∈ S`. -/
theorem isBounded_image_Ici_of_tendsto_norm_sub
    {E : Type*} [NormedAddCommGroup E] {S : Set E} (hS : S.Nonempty) {x : ℝ → E}
    (hlim : ∀ ξ ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - ξ‖) atTop (𝓝 l)) :
    ∃ T₀ : ℝ, Bornology.IsBounded (x '' Set.Ici T₀) := by
  obtain ⟨ξ₀, hξ₀⟩ := hS
  obtain ⟨l₀, hl₀⟩ := hlim ξ₀ hξ₀
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hl₀ 1 zero_lt_one
  refine ⟨T₀, isBounded_iff_forall_norm_le.mpr ⟨|l₀| + 1 + ‖ξ₀‖, ?_⟩⟩
  rintro _ ⟨t, ht, rfl⟩
  have hdist : |‖x t - ξ₀‖ - l₀| < 1 := by simpa [Real.dist_eq] using hT₀ t ht
  calc ‖x t‖ = ‖(x t - ξ₀) + ξ₀‖ := by abel_nf
    _ ≤ ‖x t - ξ₀‖ + ‖ξ₀‖ := norm_add_le _ _
    _ ≤ |l₀| + 1 + ‖ξ₀‖ := by linarith [abs_le.mp hdist.le, le_abs_self l₀]

/-- Uniqueness of weak sequential cluster points in `S` for `x : ℝ → E` when anchor distances
`‖x t - ξ‖` converge as `t → +∞`. -/
theorem eq_of_tendsto_toWeakSpace_of_tendsto_norm_sub
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {S : Set E} {x : ℝ → E}
    (hlim : ∀ ξ ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - ξ‖) atTop (𝓝 l))
    {u₁ u₂ : ℕ → ℝ} (hu₁ : Tendsto u₁ atTop atTop) (hu₂ : Tendsto u₂ atTop atTop)
    {z₁ z₂ : E} (hz₁ : z₁ ∈ S) (hz₂ : z₂ ∈ S)
    (hw₁ : Tendsto (fun k ↦ toWeakSpace ℝ E (x (u₁ k))) atTop (𝓝 (toWeakSpace ℝ E z₁)))
    (hw₂ : Tendsto (fun k ↦ toWeakSpace ℝ E (x (u₂ k))) atTop (𝓝 (toWeakSpace ℝ E z₂))) :
    z₁ = z₂ := by
  obtain ⟨l₁, hl₁⟩ := hlim z₁ hz₁
  obtain ⟨l₂, hl₂⟩ := hlim z₂ hz₂
  have hdiff : Tendsto (fun t ↦ ‖x t - z₁‖ ^ 2 - ‖x t - z₂‖ ^ 2) atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) :=
    (hl₁.pow 2).sub (hl₂.pow 2)
  have hid (w : E) : ‖w - z₁‖ ^ 2 - ‖w - z₂‖ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, w⟫_ℝ := by
    rw [norm_sub_sq_real w z₁, norm_sub_sq_real w z₂]
    have hin : ⟪w, z₁⟫_ℝ - ⟪w, z₂⟫_ℝ = ⟪z₁ - z₂, w⟫_ℝ := by
      rw [← inner_sub_right, real_inner_comm]
    linarith
  have hu₁_in : Tendsto (fun k ↦ ⟪z₁ - z₂, x (u₁ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₁⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw₁) (innerSL ℝ (z₁ - z₂))
  have hu₂_in : Tendsto (fun k ↦ ⟪z₁ - z₂, x (u₂ k)⟫_ℝ) atTop (𝓝 ⟪z₁ - z₂, z₂⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw₂) (innerSL ℝ (z₁ - z₂))
  have heq₁ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₁⟫_ℝ :=
    tendsto_nhds_unique (hdiff.comp hu₁)
      ((tendsto_const_nhds.sub (hu₁_in.const_mul 2)).congr fun k ↦ (hid (x (u₁ k))).symm)
  have heq₂ : l₁ ^ 2 - l₂ ^ 2 = ‖z₁‖ ^ 2 - ‖z₂‖ ^ 2 - 2 * ⟪z₁ - z₂, z₂⟫_ℝ :=
    tendsto_nhds_unique (hdiff.comp hu₂)
      ((tendsto_const_nhds.sub (hu₂_in.const_mul 2)).congr fun k ↦ (hid (x (u₂ k))).symm)
  have hzero : ⟪z₁ - z₂, z₁ - z₂⟫_ℝ = 0 := by rw [inner_sub_right]; linarith
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- **Continuous-Time Opial Lemma** (unique-limit form): in a real Hilbert space `H`, if `S ⊆ H`
is nonempty, `‖x t - ξ‖` converges as `t → +∞` for every `ξ ∈ S`, and every weak sequential cluster
point of `x t` as `t → +∞` lies in `S`, then `x t` converges weakly to a unique `x_star ∈ S`. -/
theorem continuous_opial_existsUnique
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : Set H} (hS : S.Nonempty) {x : ℝ → H}
    (hlim : ∀ ξ ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - ξ‖) atTop (𝓝 l))
    (hcluster : ∀ u : ℕ → ℝ, Tendsto u atTop atTop → ∀ x_hat : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (u k))) atTop (𝓝 (toWeakSpace ℝ H x_hat)) → x_hat ∈ S) :
    ∃! x_star : H, x_star ∈ S ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H x_star)) := by
  obtain ⟨T₀, hbdd⟩ := isBounded_image_Ici_of_tendsto_norm_sub hS hlim
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' (x '' Set.Ici T₀))) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hbdd
  have hextract : ∀ u : ℕ → ℝ, Tendsto u atTop atTop →
      ∃ z ∈ S, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
        Tendsto (fun k ↦ toWeakSpace ℝ H (x (u (ψ k)))) atTop (𝓝 (toWeakSpace ℝ H z)) := by
    intro u hu
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.eventually_ge_atTop T₀)
    obtain ⟨z, φ, hφ, hlim_z⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
        (u := fun k ↦ x (u (k + N))) fun k ↦ ⟨u (k + N), hN (k + N) (Nat.le_add_left N k), rfl⟩
    let ψ : ℕ → ℕ := fun k ↦ φ k + N
    have hψ : StrictMono ψ := fun _ _ hmn ↦ Nat.add_lt_add_right (hφ hmn) N
    exact ⟨z, hcluster (u ∘ ψ) (hu.comp hψ.tendsto_atTop) z hlim_z, ψ, hψ, hlim_z⟩
  obtain ⟨x_star, hx_mem, ψ₀, hψ₀, hlim₀⟩ :=
    hextract (fun k : ℕ ↦ (k : ℝ)) tendsto_natCast_atTop_atTop
  have hu₀ : Tendsto (fun k : ℕ ↦ ((ψ₀ k : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hψ₀.tendsto_atTop
  have hfull : Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H x_star)) := by
    refine tendsto_of_seq_tendsto fun u hu ↦ tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨z, hz_mem, ψ, hψ, hlim_z⟩ := hextract (u ∘ ν) (hu.comp hν)
    have hz_eq := eq_of_tendsto_toWeakSpace_of_tendsto_norm_sub hlim
      ((hu.comp hν).comp hψ.tendsto_atTop) hu₀ hz_mem hx_mem hlim_z hlim₀
    exact ⟨ψ, hz_eq ▸ hlim_z⟩
  exact ⟨x_star, ⟨hx_mem, hfull⟩, fun _ ⟨_, hy⟩ ↦
    (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy hfull)⟩

/-- **Continuous-Time Opial Lemma**: in a real Hilbert space `H`, if `S ⊆ H` is nonempty,
`‖x t - ξ‖` converges as `t → +∞` for every `ξ ∈ S`, and every weak sequential cluster point of
`x t` as `t → +∞` belongs to `S`, then `x t` converges weakly to some `x_star ∈ S` as `t → +∞`. -/
theorem continuous_opial
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : Set H} (hS : S.Nonempty) {x : ℝ → H}
    (hlim : ∀ ξ ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - ξ‖) atTop (𝓝 l))
    (hcluster : ∀ u : ℕ → ℝ, Tendsto u atTop atTop → ∀ x_hat : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (u k))) atTop (𝓝 (toWeakSpace ℝ H x_hat)) → x_hat ∈ S) :
    ∃ x_star ∈ S,
      Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H x_star)) := by
  obtain ⟨x_star, ⟨hx_mem, hx_lim⟩, -⟩ := continuous_opial_existsUnique hS hlim hcluster
  exact ⟨x_star, hx_mem, hx_lim⟩

end ContinuousOpial

/-! ### Section 3: Dissipative Limsup Differential Inequality and Cesàro Integral Vanishing -/

section DissipativeLimsupCesaro

/-- For locally interval-integrable `ε ≥ 0` on `[t₀, ∞)`, `∫ u in t₀..t, ε u → +∞` iff `ε` is not
integrable on `[t₀, ∞)`. -/
theorem tendsto_integral_atTop_iff_not_integrableOn_Ici
    {ε : ℝ → ℝ} {t₀ : ℝ}
    (hε_nonneg : ∀ t ≥ t₀, 0 ≤ ε t)
    (hε_int : ∀ T ≥ t₀, IntervalIntegrable ε volume t₀ T) :
    Tendsto (fun t ↦ ∫ u in t₀..t, ε u) atTop atTop ↔ ¬ IntegrableOn ε (Set.Ici t₀) volume := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨fun htop hint ↦ not_tendsto_nhds_of_tendsto_atTop htop _
    (intervalIntegral_tendsto_integral_Ioi t₀ hint tendsto_id), fun hnot_int ↦ ?_⟩
  let I : ℝ → ℝ := fun t ↦ ∫ u in t₀..t, ε u
  have hI_mono : MonotoneOn I (Set.Ici t₀) := fun s hs t ht hst ↦ by
    dsimp only [I]
    have hsp := intervalIntegral.integral_add_adjacent_intervals (hε_int s hs)
      ((hε_int t ht).mono_set
        (by rw [uIcc_of_le hst, uIcc_of_le ht]; exact Set.Icc_subset_Icc_left hs))
    have hnn : 0 ≤ ∫ u in s..t, ε u :=
      intervalIntegral.integral_nonneg hst fun u hu ↦ hε_nonneg u (hs.trans hu.1)
    linarith
  rw [tendsto_atTop]
  intro B
  by_contra! hB
  have hbdd_ev : ∀ᶠ t : ℝ in atTop, ∫ u in t₀..t, ‖ε u‖ ≤ B := by
    filter_upwards [eventually_ge_atTop t₀] with t ht
    obtain ⟨T, hTt, hIT⟩ := (frequently_atTop.mp hB) t
    have heq : ∫ u in t₀..t, ‖ε u‖ = I t := intervalIntegral.integral_congr fun u hu ↦
      Real.norm_of_nonneg (hε_nonneg u ((uIcc_of_le ht ▸ hu).1))
    exact heq ▸ le_trans (hI_mono ht (ht.trans hTt) hTt) hIT.le
  have hfi : ∀ t : ℝ, IntegrableOn ε (Set.Ioc t₀ t) volume := fun t ↦
    (le_or_gt t₀ t).elim
      (fun ht ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp (hε_int t ht))
      fun ht ↦ Set.Ioc_eq_empty (not_lt.mpr ht.le) ▸ integrableOn_empty
  exact hnot_int (integrableOn_Ioi_of_intervalIntegral_norm_bounded B t₀ hfi tendsto_id hbdd_ev)

private lemma dissipative_convex_comb_le
    {h g ε : ℝ → ℝ} {t₀ T₁ t M₁ : ℝ}
    (hh : ∀ T ≥ t₀, AbsolutelyContinuousOnInterval h t₀ T)
    (hε_nonneg : ∀ s ≥ t₀, 0 ≤ ε s)
    (hε_int : ∀ T ≥ t₀, IntervalIntegrable ε volume t₀ T)
    (hineq : ∀ᵐ s ∂(volume.restrict (Set.Ici t₀)), deriv h s + ε s * h s ≤ ε s * g s)
    (hT₁ : t₀ ≤ T₁) (ht : T₁ ≤ t) (hg_le : ∀ s ∈ Set.Icc T₁ t, g s ≤ M₁) :
    let E : ℝ → ℝ := fun r ↦ Real.exp (∫ u in t₀..r, ε u)
    0 < E T₁ ∧ E T₁ ≤ E t ∧ h t ≤ (E T₁ / E t) * h T₁ + (1 - E T₁ / E t) * M₁ := by
  intro E
  have ht₀_t : t₀ ≤ t := hT₁.trans ht
  have hE_pos : ∀ r, 0 < E r := fun _ ↦ Real.exp_pos _
  have hI_le : ∫ u in t₀..T₁, ε u ≤ ∫ u in t₀..t, ε u := by
    have hsp := intervalIntegral.integral_add_adjacent_intervals (hε_int T₁ hT₁)
      ((hε_int t ht₀_t).mono_set
        (by rw [uIcc_of_le ht, uIcc_of_le ht₀_t]; exact Set.Icc_subset_Icc_left hT₁))
    have hnn : 0 ≤ ∫ u in T₁..t, ε u :=
      intervalIntegral.integral_nonneg ht fun u hu ↦ hε_nonneg u (hT₁.trans hu.1)
    linarith
  refine ⟨hE_pos T₁, Real.exp_le_exp.mpr hI_le, ?_⟩
  rcases ht.eq_or_lt with rfl | _
  · rw [div_self (hE_pos T₁).ne', sub_self, one_mul, zero_mul, add_zero]
  let I : ℝ → ℝ := fun r ↦ ∫ u in t₀..r, ε u
  have hI_ac : AbsolutelyContinuousOnInterval I t₀ t :=
    (hε_int t ht₀_t).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hE_ac : AbsolutelyContinuousOnInterval E t₀ t :=
    hI_ac.comp_of_contDiffAt (φ := Real.exp) fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hsub : uIcc T₁ t ⊆ uIcc t₀ t := by
    rw [uIcc_of_le ht, uIcc_of_le ht₀_t]; exact Set.Icc_subset_Icc_left hT₁
  have hE_sub : AbsolutelyContinuousOnInterval E T₁ t := hE_ac.mono hsub
  have hEh_sub : AbsolutelyContinuousOnInterval (fun r ↦ E r * h r) T₁ t :=
    (hE_ac.mul (hh t ht₀_t)).mono hsub
  have hae_le : (deriv fun r ↦ E r * h r) ≤ᵐ[volume.restrict (Set.Icc T₁ t)]
      fun s ↦ M₁ * deriv E s := by
    have hsub_ioo : Set.Ioo T₁ t ⊆ Set.Ici t₀ := fun _ hs ↦ hT₁.trans hs.1.le
    have hineq_ioo := ae_restrict_of_ae_restrict_of_subset hsub_ioo hineq
    rw [Filter.EventuallyLE, ← restrict_Ioo_eq_restrict_Icc]
    rw [ae_restrict_iff' measurableSet_Ioo] at hineq_ioo ⊢
    filter_upwards [(hε_int t ht₀_t).ae_hasDerivAt_integral, (hh t ht₀_t).ae_differentiableAt,
      hineq_ioo] with s hsI hsh hsin hs_m
    have hs_u : s ∈ uIcc t₀ t := (uIcc_of_le ht₀_t).symm ▸ ⟨hT₁.trans hs_m.1.le, hs_m.2.le⟩
    have hE_d : HasDerivAt E (E s * ε s) s := (hsI hs_u t₀ left_mem_uIcc).exp
    have hEh_d : HasDerivAt (fun r ↦ E r * h r) (E s * ε s * h s + E s * deriv h s) s :=
      hE_d.mul (hsh hs_u).hasDerivAt
    rw [hEh_d.deriv, hE_d.deriv, show E s * ε s * h s + E s * deriv h s =
      E s * (deriv h s + ε s * h s) by ring]
    calc E s * (deriv h s + ε s * h s)
        ≤ E s * (ε s * g s) := mul_le_mul_of_nonneg_left (hsin hs_m) (hE_pos s).le
      _ ≤ E s * (ε s * M₁) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hg_le s (Ioo_subset_Icc_self hs_m))
            (hε_nonneg s (hT₁.trans hs_m.1.le))) (hE_pos s).le
      _ = M₁ * (E s * ε s) := by ring
  have hint_mono := intervalIntegral.integral_mono_ae_restrict ht
    hEh_sub.intervalIntegrable_deriv (hE_sub.intervalIntegrable_deriv.const_mul M₁) hae_le
  rw [hEh_sub.integral_deriv_eq_sub, intervalIntegral.integral_const_mul,
    hE_sub.integral_deriv_eq_sub] at hint_mono
  have hEt_pos : 0 < E t := hE_pos t
  have h_ht : h t ≤ (E T₁ * h T₁ + (E t - E T₁) * M₁) / E t :=
    (le_div_iff₀ hEt_pos).mpr (by linarith)
  refine h_ht.trans_eq ?_
  have hne : E t ≠ 0 := hEt_pos.ne'
  field_simp [hne]

/-- Explicit `sSup` upper bound on `[t₀, ∞)` from `deriv h t + ε t * h t ≤ ε t * g t` a.e. -/
theorem le_max_sSup_of_deriv_add_mul_le
    {h g ε : ℝ → ℝ} {t₀ : ℝ}
    (hh : ∀ T ≥ t₀, AbsolutelyContinuousOnInterval h t₀ T)
    (hε_nonneg : ∀ t ≥ t₀, 0 ≤ ε t)
    (hε_int : ∀ T ≥ t₀, IntervalIntegrable ε volume t₀ T)
    (hineq : ∀ᵐ t ∂(volume.restrict (Set.Ici t₀)), deriv h t + ε t * h t ≤ ε t * g t)
    (hg_bdd : BddAbove (g '' Set.Ici t₀)) {t : ℝ} (ht : t₀ ≤ t) :
    h t ≤ max (h t₀) (sSup (g '' Set.Ici t₀)) := by
  let M₀ : ℝ := sSup (g '' Set.Ici t₀)
  obtain ⟨hE₀_pos, hE_le, hcomb⟩ := dissipative_convex_comb_le hh hε_nonneg hε_int hineq le_rfl ht
    fun s hs ↦ le_csSup hg_bdd ⟨s, hs.1, rfl⟩
  set θ := Real.exp (∫ u in t₀..t₀, ε u) / Real.exp (∫ u in t₀..t, ε u)
  have hθ_nn : 0 ≤ θ := div_nonneg hE₀_pos.le (hE₀_pos.trans_le hE_le).le
  have hθ_le : θ ≤ 1 := (div_le_one (hE₀_pos.trans_le hE_le)).mpr hE_le
  calc h t ≤ θ * h t₀ + (1 - θ) * M₀ := hcomb
    _ ≤ θ * max (h t₀) M₀ + (1 - θ) * max (h t₀) M₀ :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hθ_nn)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (sub_nonneg.mpr hθ_le))
    _ = max (h t₀) M₀ := by ring

/-- Upper boundedness of `h` on `[t₀, ∞)` under `le_max_sSup_of_deriv_add_mul_le`. -/
theorem bddAbove_image_Ici_of_deriv_add_mul_le
    {h g ε : ℝ → ℝ} {t₀ : ℝ}
    (hh : ∀ T ≥ t₀, AbsolutelyContinuousOnInterval h t₀ T)
    (hε_nonneg : ∀ t ≥ t₀, 0 ≤ ε t)
    (hε_int : ∀ T ≥ t₀, IntervalIntegrable ε volume t₀ T)
    (hineq : ∀ᵐ t ∂(volume.restrict (Set.Ici t₀)), deriv h t + ε t * h t ≤ ε t * g t)
    (hg_bdd : BddAbove (g '' Set.Ici t₀)) :
    BddAbove (h '' Set.Ici t₀) :=
  ⟨max (h t₀) (sSup (g '' Set.Ici t₀)), by
    rintro _ ⟨t, ht, rfl⟩
    exact le_max_sSup_of_deriv_add_mul_le hh hε_nonneg hε_int hineq hg_bdd ht⟩

/-- Two-sided boundedness of `h` on `[t₀, ∞)` when `g` is bounded above and `h` is bounded below. -/
theorem isBounded_image_Ici_of_deriv_add_mul_le
    {h g ε : ℝ → ℝ} {t₀ : ℝ}
    (hh : ∀ T ≥ t₀, AbsolutelyContinuousOnInterval h t₀ T)
    (hε_nonneg : ∀ t ≥ t₀, 0 ≤ ε t)
    (hε_int : ∀ T ≥ t₀, IntervalIntegrable ε volume t₀ T)
    (hineq : ∀ᵐ t ∂(volume.restrict (Set.Ici t₀)), deriv h t + ε t * h t ≤ ε t * g t)
    (hg_bdd : BddAbove (g '' Set.Ici t₀)) (hh_below : BddBelow (h '' Set.Ici t₀)) :
    Bornology.IsBounded (h '' Set.Ici t₀) :=
  isBounded_iff_bddBelow_bddAbove.mpr
    ⟨hh_below, bddAbove_image_Ici_of_deriv_add_mul_le hh hε_nonneg hε_int hineq hg_bdd⟩

/-- **Dissipative limsup differential inequality in `EReal`** (unconditional, zero `BddBelow` or
`BddAbove` assumptions needed): when `∫ u in t₀..t, ε u → +∞`,
`limsup_{t → +∞} (h t : EReal) ≤ limsup_{t → +∞} (g t : EReal)`. -/
theorem limsup_ereal_le_of_deriv_add_mul_le
    {h g ε : ℝ → ℝ} {t₀ : ℝ}
    (hh : ∀ T ≥ t₀, AbsolutelyContinuousOnInterval h t₀ T)
    (hε_nonneg : ∀ t ≥ t₀, 0 ≤ ε t)
    (hε_int : ∀ T ≥ t₀, IntervalIntegrable ε volume t₀ T)
    (hineq : ∀ᵐ t ∂(volume.restrict (Set.Ici t₀)), deriv h t + ε t * h t ≤ ε t * g t)
    (hε_div : Tendsto (fun t ↦ ∫ u in t₀..t, ε u) atTop atTop) :
    Filter.limsup (fun t ↦ (h t : EReal)) atTop ≤
      Filter.limsup (fun t ↦ (g t : EReal)) atTop := by
  rw [Filter.limsup_le_iff]
  intro b hb
  rcases eq_or_ne b ⊤ with rfl | _
  · exact Eventually.of_forall fun t ↦ EReal.coe_lt_top (h t)
  obtain ⟨q, hbq, hqb⟩ := exists_between hb
  lift q to ℝ using ⟨(hqb.trans_le le_top).ne, fun hbot ↦ not_lt_bot (hbot ▸ hbq)⟩
  obtain ⟨p, hbp, hpq⟩ := exists_between hbq
  lift p to ℝ using ⟨(hpq.trans (EReal.coe_lt_top q)).ne, fun hbot ↦ not_lt_bot (hbot ▸ hbp)⟩
  obtain ⟨T₀', hT₀'⟩ := eventually_atTop.mp
    ((eventually_lt_of_limsup_lt hbp).mono fun _ hs ↦ EReal.coe_lt_coe_iff.mp hs)
  let T₁ : ℝ := max t₀ T₀'
  let E : ℝ → ℝ := fun r ↦ Real.exp (∫ u in t₀..r, ε u)
  have hE_top : Tendsto E atTop atTop := Real.tendsto_exp_atTop.comp hε_div
  have hdiv_zero : Tendsto (fun t ↦ E T₁ / E t) atTop (𝓝 0) := by
    have hinv : Tendsto (fun t ↦ (E t)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hE_top
    simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := E T₁)).mul hinv
  have hrhs_tend : Tendsto (fun t ↦ (E T₁ / E t) * h T₁ + (1 - E T₁ / E t) * p) atTop (𝓝 p) := by
    simpa using (hdiv_zero.mul_const (h T₁)).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv_zero).mul_const p)
  filter_upwards [eventually_ge_atTop T₁,
    hrhs_tend.eventually (Iio_mem_nhds (EReal.coe_lt_coe_iff.mp hpq))] with t ht ht_lt
  obtain ⟨-, -, hcomb⟩ := dissipative_convex_comb_le hh hε_nonneg hε_int hineq (le_max_left _ _) ht
    fun s hs ↦ (hT₀' s ((le_max_right _ _).trans hs.1)).le
  exact (EReal.coe_lt_coe_iff.mpr (hcomb.trans_lt ht_lt)).trans hqb

/-- Variant of `limsup_ereal_le_of_deriv_add_mul_le` under `¬ IntegrableOn ε (Set.Ici t₀)`. -/
theorem limsup_ereal_le_of_deriv_add_mul_le_of_not_integrableOn
    {h g ε : ℝ → ℝ} {t₀ : ℝ}
    (hh : ∀ T ≥ t₀, AbsolutelyContinuousOnInterval h t₀ T)
    (hε_nonneg : ∀ t ≥ t₀, 0 ≤ ε t)
    (hε_int : ∀ T ≥ t₀, IntervalIntegrable ε volume t₀ T)
    (hineq : ∀ᵐ t ∂(volume.restrict (Set.Ici t₀)), deriv h t + ε t * h t ≤ ε t * g t)
    (hε_not_int : ¬ IntegrableOn ε (Set.Ici t₀) volume) :
    Filter.limsup (fun t ↦ (h t : EReal)) atTop ≤
      Filter.limsup (fun t ↦ (g t : EReal)) atTop :=
  limsup_ereal_le_of_deriv_add_mul_le hh hε_nonneg hε_int hineq
    ((tendsto_integral_atTop_iff_not_integrableOn_Ici hε_nonneg hε_int).mpr hε_not_int)

private lemma ereal_coe_limsup_eq
    {f : ℝ → ℝ} {t₀ : ℝ} (h_above : BddAbove (f '' Set.Ici t₀))
    (h_below : BddBelow (f '' Set.Ici t₀)) :
    ((Filter.limsup f atTop : ℝ) : EReal) = Filter.limsup (fun t ↦ (f t : EReal)) atTop := by
  obtain ⟨B, hB⟩ := h_above
  obtain ⟨A, hA⟩ := h_below
  have hf_bdd : IsBoundedUnder (· ≤ ·) atTop f := isBoundedUnder_of_eventually_le (a := B)
    (by filter_upwards [eventually_ge_atTop t₀] with t ht using hB ⟨t, ht, rfl⟩)
  have hf_cobdd : IsCoboundedUnder (· ≤ ·) atTop f := isCoboundedUnder_le_of_eventually_le atTop
    (x := A) (by filter_upwards [eventually_ge_atTop t₀] with t ht using hA ⟨t, ht, rfl⟩)
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    rcases eq_or_ne c ⊤ with rfl | hc_top
    · exact le_top
    lift c to ℝ using ⟨hc_top, fun hbot ↦ not_lt_bot (hbot ▸ hc)⟩
    exact EReal.coe_le_coe_iff.mpr (limsup_le_of_le hf_cobdd
      ((eventually_lt_of_limsup_lt hc).mono fun _ ht ↦ (EReal.coe_lt_coe_iff.mp ht).le))
  · rw [Filter.limsup_le_iff]
    intro c hc
    rcases eq_or_ne c ⊤ with rfl | _
    · exact Eventually.of_forall fun t ↦ EReal.coe_lt_top (f t)
    obtain ⟨d, hld, hdc⟩ := exists_between hc
    lift d to ℝ using ⟨(hdc.trans_le le_top).ne, fun hbot ↦ not_lt_bot (hbot ▸ hld)⟩
    filter_upwards [eventually_lt_of_limsup_lt (EReal.coe_lt_coe_iff.mp hld) hf_bdd] with _ ht
    exact (EReal.coe_lt_coe_iff.mpr ht).trans hdc

/-- **Real-valued dissipative limsup differential inequality**: under `BddAbove`/`BddBelow` on `g`
and `BddBelow` on `h`, `Filter.limsup h atTop ≤ Filter.limsup g atTop` in `ℝ`. -/
theorem limsup_le_of_deriv_add_mul_le
    {h g ε : ℝ → ℝ} {t₀ : ℝ}
    (hh : ∀ T ≥ t₀, AbsolutelyContinuousOnInterval h t₀ T)
    (hε_nonneg : ∀ t ≥ t₀, 0 ≤ ε t)
    (hε_int : ∀ T ≥ t₀, IntervalIntegrable ε volume t₀ T)
    (hineq : ∀ᵐ t ∂(volume.restrict (Set.Ici t₀)), deriv h t + ε t * h t ≤ ε t * g t)
    (hε_div : Tendsto (fun t ↦ ∫ u in t₀..t, ε u) atTop atTop)
    (hg_above : BddAbove (g '' Set.Ici t₀)) (hg_below : BddBelow (g '' Set.Ici t₀))
    (hh_below : BddBelow (h '' Set.Ici t₀)) :
    Filter.limsup h atTop ≤ Filter.limsup g atTop := by
  rw [← EReal.coe_le_coe_iff,
    ereal_coe_limsup_eq (bddAbove_image_Ici_of_deriv_add_mul_le hh hε_nonneg hε_int hineq hg_above)
      hh_below, ereal_coe_limsup_eq hg_above hg_below]
  exact limsup_ereal_le_of_deriv_add_mul_le hh hε_nonneg hε_int hineq hε_div

/-- Specialization of `limsup_le_of_deriv_add_mul_le` under `Bornology.IsBounded (g '' Ici t₀)`. -/
theorem limsup_le_of_deriv_add_mul_le_of_isBounded
    {h g ε : ℝ → ℝ} {t₀ : ℝ}
    (hh : ∀ T ≥ t₀, AbsolutelyContinuousOnInterval h t₀ T)
    (hε_nonneg : ∀ t ≥ t₀, 0 ≤ ε t)
    (hε_int : ∀ T ≥ t₀, IntervalIntegrable ε volume t₀ T)
    (hineq : ∀ᵐ t ∂(volume.restrict (Set.Ici t₀)), deriv h t + ε t * h t ≤ ε t * g t)
    (hε_div : Tendsto (fun t ↦ ∫ u in t₀..t, ε u) atTop atTop)
    (hg_bdd : Bornology.IsBounded (g '' Set.Ici t₀)) (hh_below : BddBelow (h '' Set.Ici t₀)) :
    Filter.limsup h atTop ≤ Filter.limsup g atTop :=
  limsup_le_of_deriv_add_mul_le hh hε_nonneg hε_int hineq hε_div
    hg_bdd.bddAbove hg_bdd.bddBelow hh_below

/-- Local interval integrability of `r ↦ γ r * h r` on `[t₀, t]` for integrable `h ≥ 0` and
nondecreasing `γ ≥ 0` on `[t₀, ∞)`. -/
theorem intervalIntegrable_mul_of_integrableOn_Ici_of_monotoneOn
    {h γ : ℝ → ℝ} {t₀ : ℝ}
    (hh_nonneg : ∀ t ≥ t₀, 0 ≤ h t) (hh_int : IntegrableOn h (Set.Ici t₀) volume)
    (hγ_nonneg : ∀ t ≥ t₀, 0 ≤ γ t) (hγ_mono : MonotoneOn γ (Set.Ici t₀))
    {t : ℝ} (ht : t₀ ≤ t) :
    IntervalIntegrable (fun r ↦ γ r * h r) volume t₀ t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hsub : Set.Ioc t₀ t ⊆ Set.Ici t₀ := fun _ hr ↦ hr.1.le
  have hh_ioc : IntegrableOn h (Set.Ioc t₀ t) volume := hh_int.mono_set hsub
  have hγ_meas : AEStronglyMeasurable γ (volume.restrict (Set.Ioc t₀ t)) :=
    (aemeasurable_restrict_of_monotoneOn measurableSet_Ioc
      (hγ_mono.mono hsub)).aestronglyMeasurable
  refine (hh_ioc.const_mul (γ t)).mono' (hγ_meas.mul hh_ioc.aestronglyMeasurable) ?_
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards with r hr
  rw [Real.norm_of_nonneg (mul_nonneg (hγ_nonneg r hr.1.le) (hh_nonneg r hr.1.le))]
  exact mul_le_mul_of_nonneg_right (hγ_mono hr.1.le ht hr.2) (hh_nonneg r hr.1.le)

/-- **Weighted Cesàro integral vanishing**: for integrable `h ≥ 0` on `[t₀, ∞)` and nondecreasing
`γ ≥ 0` with `γ t → +∞`, `(γ t)⁻¹ * ∫ r in t₀..t, γ r * h r → 0` as `t → +∞`. -/
theorem tendsto_inv_mul_integral_mul_zero
    {h γ : ℝ → ℝ} {t₀ : ℝ}
    (hh_nonneg : ∀ t ≥ t₀, 0 ≤ h t) (hh_int : IntegrableOn h (Set.Ici t₀) volume)
    (hγ_nonneg : ∀ t ≥ t₀, 0 ≤ γ t) (hγ_mono : MonotoneOn γ (Set.Ici t₀))
    (hγ_top : Tendsto γ atTop atTop) :
    Tendsto (fun t ↦ (γ t)⁻¹ * ∫ r in t₀..t, γ r * h r) atTop (𝓝 0) := by
  have h_imp := intervalIntegral_tendsto_integral_Ioi t₀
    (Iff.mp integrableOn_Ici_iff_integrableOn_Ioi hh_int) tendsto_id
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨T_raw, hT_raw⟩ := Metric.tendsto_atTop.mp h_imp (δ / 4) (by positivity)
  let T₁ : ℝ := max t₀ T_raw
  have hT₁_t₀ : t₀ ≤ T₁ := le_max_left _ _
  have htail_small : ∀ t ≥ T₁, ∫ r in T₁..t, h r < δ / 2 := fun t ht ↦ by
    have hh_01 : IntervalIntegrable h volume t₀ T₁ :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT₁_t₀).mpr
        (hh_int.mono_set fun _ hr ↦ hr.1.le)
    have hh_1t : IntervalIntegrable h volume T₁ t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
        (hh_int.mono_set fun _ hr ↦ hT₁_t₀.trans hr.1.le)
    have hsp := intervalIntegral.integral_add_adjacent_intervals hh_01 hh_1t
    have hd1 := hT_raw t ((le_max_right _ _).trans ht)
    have hd2 := hT_raw T₁ (le_max_right _ _)
    rw [Real.dist_eq] at hd1 hd2
    dsimp only [id] at hd1 hd2
    linarith [abs_lt.mp hd1, abs_lt.mp hd2]
  let C₁ : ℝ := ∫ r in t₀..T₁, γ r * h r
  have hhead_tend : Tendsto (fun t ↦ (γ t)⁻¹ * C₁) atTop (𝓝 0) := by
    have hinv : Tendsto (fun t ↦ (γ t)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hγ_top
    simpa only [zero_mul] using hinv.mul_const C₁
  obtain ⟨T₂, hT₂⟩ := Metric.tendsto_atTop.mp hhead_tend (δ / 2) (by positivity)
  obtain ⟨T₃, hT₃⟩ := eventually_atTop.mp (hγ_top.eventually_gt_atTop 0)
  refine ⟨max T₁ (max T₂ T₃), fun t ht ↦ ?_⟩
  have ht₁ : T₁ ≤ t := (le_max_left _ _).trans ht
  have ht₂ : T₂ ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht
  have hγt_pos : 0 < γ t := hT₃ t (((le_max_right _ _).trans (le_max_right _ _)).trans ht)
  have ht_t₀ : t₀ ≤ t := hT₁_t₀.trans ht₁
  have hint_0_t := intervalIntegrable_mul_of_integrableOn_Ici_of_monotoneOn
    hh_nonneg hh_int hγ_nonneg hγ_mono ht_t₀
  have hint_0_T₁ := intervalIntegrable_mul_of_integrableOn_Ici_of_monotoneOn
    hh_nonneg hh_int hγ_nonneg hγ_mono hT₁_t₀
  have hint_T₁_t : IntervalIntegrable (fun r ↦ γ r * h r) volume T₁ t := hint_0_t.mono_set
    (by rw [uIcc_of_le ht₁, uIcc_of_le ht_t₀]; exact Set.Icc_subset_Icc_left hT₁_t₀)
  have hsp := intervalIntegral.integral_add_adjacent_intervals hint_0_T₁ hint_T₁_t
  have hnn : 0 ≤ (γ t)⁻¹ * ∫ r in t₀..t, γ r * h r :=
    mul_nonneg (inv_nonneg.mpr hγt_pos.le) (intervalIntegral.integral_nonneg ht_t₀
      fun r hr ↦ mul_nonneg (hγ_nonneg r hr.1) (hh_nonneg r hr.1))
  have hh_1t : IntervalIntegrable h volume T₁ t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁).mpr
      (hh_int.mono_set fun _ hr ↦ hT₁_t₀.trans hr.1.le)
  have htail_bd : ∫ r in T₁..t, γ r * h r ≤ γ t * ∫ r in T₁..t, h r := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ht₁ hint_T₁_t (hh_1t.const_mul (γ t)) fun r hr ↦
      mul_le_mul_of_nonneg_right (hγ_mono (hT₁_t₀.trans hr.1) ht_t₀ hr.2)
        (hh_nonneg r (hT₁_t₀.trans hr.1))
  have hhead_lt : (γ t)⁻¹ * C₁ < δ / 2 := by
    have hd := hT₂ t ht₂; rw [Real.dist_eq, sub_zero] at hd; exact (le_abs_self _).trans_lt hd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn, ← hsp, mul_add]
  have htail_mul : (γ t)⁻¹ * ∫ r in T₁..t, γ r * h r ≤ ∫ r in T₁..t, h r := by
    calc (γ t)⁻¹ * ∫ r in T₁..t, γ r * h r
        ≤ (γ t)⁻¹ * (γ t * ∫ r in T₁..t, h r) :=
          mul_le_mul_of_nonneg_left htail_bd (inv_nonneg.mpr hγt_pos.le)
      _ = ∫ r in T₁..t, h r := inv_mul_cancel_left₀ hγt_pos.ne' _
  linarith [htail_small t ht₁]

end DissipativeLimsupCesaro

/-! ### Section 4: Infinite-Dimensional and Sharpness Witnesses -/

section Witnesses

/-- The real sequence space `lp (fun _ : ℕ ↦ ℝ) 2` is genuinely infinite-dimensional over `ℝ`. -/
theorem not_finiteDimensional_lp_nat_two :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro _
  let b : HilbertBasis ℕ ℝ (lp (fun _ : ℕ ↦ ℝ) 2) := default
  have : Finite ℕ := b.orthonormal.linearIndependent.finite
  exact not_finite ℕ

/-- **Infinite-dimensional Komura witness** on `lp (fun _ : ℕ ↦ ℝ) 2`: `u t = (t ^ 2 / 2) • v₀`
with `v₀ n = (1 / 2) ^ n` satisfies `AbsolutelyContinuousOnInterval u 0 1`, Bochner integrability
of `deriv u`, and `∫ s in (0 : ℝ)..1, deriv u s = u 1 - u 0 ≠ 0` with all coordinates positive. -/
theorem komura_lp_nat_two_witness :
    ¬ FiniteDimensional ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ∧
      ∃ u : ℝ → lp (fun _ : ℕ ↦ ℝ) 2,
        AbsolutelyContinuousOnInterval u 0 1 ∧
          IntervalIntegrable (deriv u) volume 0 1 ∧
            (∫ s in (0 : ℝ)..1, deriv u s) = u 1 - u 0 ∧
              u 1 - u 0 ≠ 0 ∧ ∀ n : ℕ, 0 < (u 1 : ℕ → ℝ) n := by
  refine ⟨not_finiteDimensional_lp_nat_two, ?_⟩
  have hlp : Memℓp (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) 2 := by
    refine memℓp_gen ?_
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num]
    exact (summable_geometric_of_lt_one (by positivity) (show (1 / 4 : ℝ) < 1 by norm_num)).congr
      fun n ↦ by rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, sq, ← mul_pow]; norm_num
  let v₀ : lp (fun _ : ℕ ↦ ℝ) 2 := ⟨fun n ↦ (1 / 2 : ℝ) ^ n, hlp⟩
  let u : ℝ → lp (fun _ : ℕ ↦ ℝ) 2 := fun t ↦ (t ^ 2 / 2 : ℝ) • v₀
  have hu_ac : AbsolutelyContinuousOnInterval u 0 1 :=
    (((contDiff_id.pow 2).div_const 2).contDiffOn.absolutelyContinuousOnInterval).smul
      (LipschitzWith.const v₀).lipschitzOnWith.absolutelyContinuousOnInterval
  have hu1_pos : ∀ n : ℕ, 0 < (u 1 : ℕ → ℝ) n := fun n ↦ by
    change 0 < ((1 : ℝ) ^ 2 / 2) * (1 / 2 : ℝ) ^ n; positivity
  have hne : u 1 - u 0 ≠ 0 := fun hzero ↦ by
    have h0 : (u 0 : ℕ → ℝ) 0 = 0 := by change ((0 : ℝ) ^ 2 / 2) * (1 / 2 : ℝ) ^ 0 = 0; norm_num
    have heq : (u 1 : ℕ → ℝ) 0 = (u 0 : ℕ → ℝ) 0 :=
      congr_arg (fun v : lp (fun _ : ℕ ↦ ℝ) 2 ↦ (v : ℕ → ℝ) 0) (sub_eq_zero.mp hzero)
    linarith [hu1_pos 0]
  exact ⟨u, hu_ac, AbsolutelyContinuousOnInterval.intervalIntegrable_deriv hu_ac,
    AbsolutelyContinuousOnInterval.integral_deriv_eq_sub hu_ac, hne, hu1_pos⟩

/-- **Sharpness of `BddBelow` in the real dissipative limsup inequality**: `h t = -Real.exp t`,
`ε t = 1`, `g t = 0` on `[0, ∞)` satisfy all dissipative differential hypotheses and have extended
limsup `⊥`, while failing `BddBelow (h '' Set.Ici 0)`. -/
theorem dissipative_limsup_not_bddBelow_witness :
    let h : ℝ → ℝ := fun t ↦ -Real.exp t
    let ε : ℝ → ℝ := fun _ ↦ 1
    let g : ℝ → ℝ := fun _ ↦ 0
    (∀ T ≥ (0 : ℝ), AbsolutelyContinuousOnInterval h 0 T) ∧
      (∀ t ≥ (0 : ℝ), 0 ≤ ε t) ∧
      (∀ T ≥ (0 : ℝ), IntervalIntegrable ε volume 0 T) ∧
      Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, ε u) atTop atTop ∧
      (∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))), deriv h t + ε t * h t ≤ ε t * g t) ∧
      BddAbove (h '' Set.Ici (0 : ℝ)) ∧
      Filter.limsup (fun t ↦ (h t : EReal)) atTop = ⊥ ∧
      ¬ BddBelow (h '' Set.Ici (0 : ℝ)) := by
  intro h ε g
  have hh_ac : ∀ T ≥ (0 : ℝ), AbsolutelyContinuousOnInterval h 0 T := fun _ _ ↦
    Real.contDiff_exp.neg.contDiffOn.absolutelyContinuousOnInterval
  have hε_nn : ∀ t ≥ (0 : ℝ), 0 ≤ ε t := fun _ _ ↦ zero_le_one
  have hε_int : ∀ T ≥ (0 : ℝ), IntervalIntegrable ε volume 0 T := fun _ _ ↦ intervalIntegrable_const
  have hε_div : Tendsto (fun t ↦ ∫ u in (0 : ℝ)..t, ε u) atTop atTop :=
    tendsto_id.congr fun t ↦ by simp [ε]
  have hineq : ∀ᵐ t ∂(volume.restrict (Set.Ici (0 : ℝ))), deriv h t + ε t * h t ≤ ε t * g t :=
    Eventually.of_forall fun t ↦ by
      have hd : deriv h t = -Real.exp t := (Real.hasDerivAt_exp t).neg.deriv
      rw [hd]; dsimp only [h, ε, g]; linarith [Real.exp_pos t]
  have hh_bdd : BddAbove (h '' Set.Ici (0 : ℝ)) :=
    bddAbove_image_Ici_of_deriv_add_mul_le hh_ac hε_nn hε_int hineq
      ⟨0, by rintro _ ⟨_, _, rfl⟩; exact le_rfl⟩
  have hlimsup_bot : Filter.limsup (fun t ↦ (h t : EReal)) atTop = ⊥ := by
    rw [eq_bot_iff, Filter.limsup_le_iff]
    intro b hb
    rcases eq_or_ne b ⊤ with rfl | hb_top
    · exact Eventually.of_forall fun t ↦ EReal.coe_lt_top (h t)
    lift b to ℝ using ⟨hb_top, hb.ne'⟩
    filter_upwards [Real.tendsto_exp_atTop.eventually_gt_atTop (-b)] with t ht
    exact EReal.coe_lt_coe_iff.mpr (by dsimp only [h]; linarith)
  have hnot_below : ¬ BddBelow (h '' Set.Ici (0 : ℝ)) := by
    rintro ⟨L, hL⟩
    obtain ⟨T, hT⟩ := eventually_atTop.mp (Real.tendsto_exp_atTop.eventually_gt_atTop (-L))
    linarith [hL ⟨max 0 T, le_max_left _ _, rfl⟩, hT (max 0 T) (le_max_right _ _)]
  exact ⟨hh_ac, hε_nn, hε_int, hε_div, hineq, hh_bdd, hlimsup_bot, hnot_below⟩

/-- **Sharpness of the weak-cluster-point hypothesis in continuous Opial**: the planar rotation
`x t = !₂[Real.cos t, Real.sin t]` on `EuclideanSpace ℝ (Fin 2)` with `S = {0}` has convergent
anchor distances (`‖x t - ξ‖ = 1`), yet violates weak-cluster-point membership and fails weak
convergence as `t → +∞`. -/
theorem continuous_opial_planar_rotation_sharpness_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let S : Set E := {0}
    let x : ℝ → E := fun t ↦ WithLp.toLp 2 ![Real.cos t, Real.sin t]
    S.Nonempty ∧
      (∀ ξ ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - ξ‖) atTop (𝓝 l)) ∧
      ¬ (∀ u : ℕ → ℝ, Tendsto u atTop atTop → ∀ x_hat : E,
          Tendsto (fun k ↦ toWeakSpace ℝ E (x (u k))) atTop (𝓝 (toWeakSpace ℝ E x_hat)) →
            x_hat ∈ S) ∧
      ¬ ∃ x_star : E,
          Tendsto (fun t ↦ toWeakSpace ℝ E (x t)) atTop (𝓝 (toWeakSpace ℝ E x_star)) := by
  intro E S x
  have hnorm_one : ∀ t : ℝ, ‖x t‖ = 1 := fun t ↦ by
    have hsq : ‖x t‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, x, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
      exact Real.cos_sq_add_sin_sq t
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (x t)])
  have hlim : ∀ ξ ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - ξ‖) atTop (𝓝 l) := fun ξ hξ ↦ by
    rw [Set.mem_singleton_iff.mp hξ]
    exact ⟨1, by simp [hnorm_one]⟩
  let e₁ : E := WithLp.toLp 2 ![1, 0]
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by
    have hval : (e₁ : Fin 2 → ℝ) 0 = 0 := by simp [h0]
    simp [e₁] at hval
  let u₁ : ℕ → ℝ := fun k ↦ 2 * Real.pi * (k : ℝ)
  have hu₁_top : Tendsto u₁ atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  have hxu₁ : ∀ k : ℕ, x (u₁ k) = e₁ := fun k ↦ by
    ext i; fin_cases i
    · change Real.cos (2 * Real.pi * (k : ℝ)) = 1
      rw [mul_comm]; exact Real.cos_nat_mul_two_pi k
    · change Real.sin (2 * Real.pi * (k : ℝ)) = 0
      rw [show 2 * Real.pi * (k : ℝ) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi (2 * k)
  have hnot_cl : ¬ (∀ u : ℕ → ℝ, Tendsto u atTop atTop → ∀ x_hat : E,
      Tendsto (fun k ↦ toWeakSpace ℝ E (x (u k))) atTop (𝓝 (toWeakSpace ℝ E x_hat)) →
        x_hat ∈ S) := fun hcl ↦
    he₁_ne (Set.mem_singleton_iff.mp
      (hcl u₁ hu₁_top e₁ (by simpa only [hxu₁] using tendsto_const_nhds)))
  have hnot_conv : ¬ ∃ x_star : E,
      Tendsto (fun t ↦ toWeakSpace ℝ E (x t)) atTop (𝓝 (toWeakSpace ℝ E x_star)) := by
    rintro ⟨x_star, hx_star⟩
    have heval : Tendsto (fun t ↦ ⟪e₁, x t⟫_ℝ) atTop (𝓝 ⟪e₁, x_star⟫_ℝ) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx_star) (innerSL ℝ e₁)
    let u₂ : ℕ → ℝ := fun k ↦ 2 * Real.pi * (k : ℝ) + Real.pi
    have hu₂_top : Tendsto u₂ atTop atTop := hu₁_top.atTop_add tendsto_const_nhds
    have hin₁ : ∀ k : ℕ, ⟪e₁, x (u₁ k)⟫_ℝ = 1 := fun k ↦ by
      rw [hxu₁ k, PiLp.inner_apply]; simp [e₁, Fin.sum_univ_two]
    have hin₂ : ∀ k : ℕ, ⟪e₁, x (u₂ k)⟫_ℝ = -1 := fun k ↦ by
      rw [PiLp.inner_apply]
      simp only [Fin.sum_univ_two, e₁, x, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, RCLike.inner_apply, conj_trivial, mul_one, mul_zero, add_zero, u₂]
      rw [Real.cos_add_pi, mul_comm (2 * Real.pi) (k : ℝ), Real.cos_nat_mul_two_pi]
    have hl₁ : ⟪e₁, x_star⟫_ℝ = 1 := tendsto_nhds_unique (heval.comp hu₁_top)
      ((tendsto_const_nhds (x := (1 : ℝ))).congr fun k ↦ (hin₁ k).symm)
    have hl₂ : ⟪e₁, x_star⟫_ℝ = -1 := tendsto_nhds_unique (heval.comp hu₂_top)
      ((tendsto_const_nhds (x := (-1 : ℝ))).congr fun k ↦ (hin₂ k).symm)
    linarith
  exact ⟨Set.singleton_nonempty 0, hlim, hnot_cl, hnot_conv⟩

end Witnesses

end MonotoneEquation
