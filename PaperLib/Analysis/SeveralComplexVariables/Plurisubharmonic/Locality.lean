module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexDomain

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import PaperLib.Analysis.SeveralComplexVariablesDbar.LeviExhaustionProof
import PaperLib.Data.EReal.ENNReal
import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Locality, Sublevel Pseudoconvexity, Liouville Theorem, and Planar Hopf Lemma

Global-from-local and rigidity properties of `EReal`-valued plurisubharmonic functions
(`Complex.IsPlurisubharmonicOn`) on complex normed spaces: locality via planar Poisson majorants
and Lipschitz Baire approximation, openness and pseudoconvexity of strict sublevel sets and
connected components, Liouville's theorem for bounded-above entire plurisubharmonic functions,
the planar Hopf lemma on the closed unit disc (with outer-annulus growth for `C¹` functions),
and a sharpness witness (`z ↦ ‖z‖ ^ 2`).

## Main declarations

* `Complex.isPlurisubharmonicOn_of_locally`: locality of `Complex.IsPlurisubharmonicOn`.
* `Complex.isOpen_sublevel_of_upperSemicontinuousOn`: openness of strict sublevel sets.
* `Complex.IsPseudoconvex.connectedComponentIn`: pseudoconvexity of connected components.
* `Complex.isPshConvex_sublevel_of_isPlurisubharmonicOn`,
  `Complex.isPseudoconvex_sublevel_of_isPlurisubharmonicOn`: plurisubharmonic convexity and
  pseudoconvexity of strict sublevel sets of entire plurisubharmonic functions.
* `Complex.IsPlurisubharmonicOn.eq_const_of_bddAbove_complex`,
  `Complex.IsPlurisubharmonicOn.eq_const_of_bddAbove_univ`: Liouville theorem.
* `Complex.IsPlurisubharmonicOn.exists_pos_le_sub_mul_one_sub_norm_of_lt_on_ball`,
  `Complex.IsPlurisubharmonicOn.exists_gt_on_outer_annulus_of_contDiffOn_one`: planar Hopf lemma
  and outer-annulus growth for `C¹` functions.
* `Complex.exists_isPlurisubharmonicOn_univ_not_const`: sharpness witness for Liouville's theorem.

## References

* Tobias Harz, *On smoothing of plurisubharmonic functions on unbounded domains*,
  arXiv:2104.14448 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open ContinuousLinearMap (lsmul)
open scoped ContDiff Convolution ENNReal Topology

namespace Complex

/-! ### Shared `EReal` shift and upper semicontinuity helpers -/

section Helpers

private lemma add_neg_coe_le_zero {a : EReal} {c : ℝ} (h : a ≤ (c : EReal)) :
    a + ((-c : ℝ) : EReal) ≤ 0 :=
  (add_le_add h le_rfl).trans_eq (by rw [← EReal.coe_add, add_neg_cancel, EReal.coe_zero])

private lemma le_of_add_neg_coe_le_zero {a : EReal} {c : ℝ} (h : a + ((-c : ℝ) : EReal) ≤ 0) :
    a ≤ (c : EReal) := by
  have h1 := (EReal.add_le_add_iff_coe_right c).2 h
  rwa [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero, zero_add] at h1

private lemma upperSemicontinuousOn_add_coe {X : Type*} [TopologicalSpace X] {u : X → EReal}
    {f : X → ℝ} {S : Set X} (hu : UpperSemicontinuousOn u S) (hf : ContinuousOn f S) :
    UpperSemicontinuousOn (fun x ↦ u x + (f x : EReal)) S :=
  hu.add' ((EReal.continuous_coe_iff.2 continuous_id).comp_continuousOn hf).upperSemicontinuousOn
    fun _ _ ↦ EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

end Helpers

/-! ### Locality of plurisubharmonicity -/

section Locality

private lemma circleMap_surj_sphere {ζ : ℂ} (hζ : ζ ∈ sphere (0 : ℂ) 1) :
    ∃ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), circleMap 0 1 θ = ζ := by
  have hnorm : ‖ζ‖ = 1 := by simpa using hζ
  have harg := arg_mem_Ioc ζ
  by_cases hpos : 0 < arg ζ
  · exact ⟨arg ζ, ⟨hpos, by linarith [harg.2, Real.pi_pos]⟩,
      by simpa [circleMap, hnorm] using norm_mul_exp_arg_mul_I ζ⟩
  · refine ⟨arg ζ + 2 * Real.pi, ⟨by linarith [harg.1, Real.pi_pos], by linarith⟩, ?_⟩
    simp only [circleMap, zero_add, ofReal_one, one_mul, ofReal_add, ofReal_mul, ofReal_ofNat]
    rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one]
    simpa [hnorm] using norm_mul_exp_arg_mul_I ζ

private lemma integral_norm_sq_add_circleMap (ζ₀ : ℂ) (ρ : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), ‖ζ₀ + circleMap 0 1 θ * (ρ : ℂ)‖ ^ 2) =
      (2 * Real.pi) * (‖ζ₀‖ ^ 2 + ρ ^ 2) := by
  have hpt : ∀ θ : ℝ, ‖ζ₀ + circleMap 0 1 θ * (ρ : ℂ)‖ ^ 2 =
      (‖ζ₀‖ ^ 2 + ρ ^ 2) + (2 * ρ * ζ₀.re) * Real.cos θ + (2 * ρ * ζ₀.im) * Real.sin θ := by
    intro θ
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    have hre : (ζ₀ + circleMap 0 1 θ * (ρ : ℂ)).re = ζ₀.re + ρ * Real.cos θ := by
      simp [circleMap, exp_ofReal_mul_I_re]; ring
    have him : (ζ₀ + circleMap 0 1 θ * (ρ : ℂ)).im = ζ₀.im + ρ * Real.sin θ := by
      simp [circleMap, exp_ofReal_mul_I_im]; ring
    rw [hre, him]; nlinarith [Real.cos_sq_add_sin_sq θ]
  simp_rw [hpt]
  have hi2 : IntervalIntegrable (fun θ ↦ (2 * ρ * ζ₀.re) * Real.cos θ) volume 0 (2 * Real.pi) :=
    (Real.continuous_cos.const_mul _).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun θ ↦ (2 * ρ * ζ₀.im) * Real.sin θ) volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.const_mul _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add hi2) hi3,
    intervalIntegral.integral_add intervalIntegrable_const hi2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos, integral_sin]
  simp [smul_eq_mul]

private lemma local_max_principle_unitDisc {w : ℂ → EReal}
    (hw_top : ∀ ζ ∈ closedBall (0 : ℂ) 1, w ζ < ⊤)
    (hw_usc : UpperSemicontinuousOn w (closedBall (0 : ℂ) 1))
    (hw_loc : ∀ ζ ∈ ball (0 : ℂ) 1, ∃ ρ > 0, closedBall ζ ρ ⊆ ball (0 : ℂ) 1 ∧
      IsPlurisubharmonicOn w (closedBall ζ ρ))
    (hw_sph : ∀ ζ ∈ sphere (0 : ℂ) 1, w ζ ≤ 0) :
    ∀ ζ ∈ closedBall (0 : ℂ) 1, w ζ ≤ 0 := by
  have hle_eps : ∀ ε : ℝ, 0 < ε → ∀ ζ ∈ closedBall (0 : ℂ) 1, w ζ ≤ (ε : EReal) := by
    intro ε hε
    let F : ℂ → EReal := fun ζ ↦ w ζ + ((ε * ‖ζ‖ ^ 2 : ℝ) : EReal)
    have hF_usc : UpperSemicontinuousOn F (closedBall 0 1) := upperSemicontinuousOn_add_coe hw_usc
      (by fun_prop : Continuous fun ζ : ℂ ↦ ε * ‖ζ‖ ^ 2).continuousOn
    obtain ⟨ζ₀, hζ₀_cb, hζ₀_max⟩ :=
      hF_usc.exists_isMaxOn (nonempty_closedBall.2 zero_le_one) (isCompact_closedBall 0 1)
    have hF_le_eps : F ζ₀ ≤ (ε : EReal) := by
      rcases eq_bot_or_bot_lt (F ζ₀) with hbot | hbot
      · rw [hbot]; exact bot_le
      · have hF_top : F ζ₀ < ⊤ :=
          (EReal.add_ne_top (hw_top ζ₀ hζ₀_cb).ne (EReal.coe_ne_top _)).lt_top
        obtain ⟨m, hm⟩ : ∃ m : ℝ, F ζ₀ = (m : EReal) :=
          ⟨(F ζ₀).toReal, (EReal.coe_toReal hF_top.ne hbot.ne').symm⟩
        have hζ₀_not_ball : ζ₀ ∉ ball (0 : ℂ) 1 := fun hζ₀_b ↦ by
          obtain ⟨ρ, hρ, hcb_ρ, hw_ρ⟩ := hw_loc ζ₀ hζ₀_b
          have hD : (fun ξ : ℂ ↦ ζ₀ + ξ • (ρ : ℂ)) '' closedBall (0 : ℂ) 1 ⊆ closedBall ζ₀ ρ := by
            rintro _ ⟨ξ, hξ, rfl⟩
            rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, smul_eq_mul, norm_mul,
              Complex.norm_of_nonneg hρ.le]
            exact mul_le_of_le_one_left hρ.le (mem_closedBall_zero_iff.1 hξ)
          have hpt : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi),
              w (ζ₀ + circleMap 0 1 θ • (ρ : ℂ)) ≤
                ((m - ε * ‖ζ₀ + circleMap 0 1 θ * (ρ : ℂ)‖ ^ 2 : ℝ) : EReal) := fun θ _ ↦ by
            have hmem : ζ₀ + circleMap 0 1 θ • (ρ : ℂ) ∈ closedBall (0 : ℂ) 1 :=
              ball_subset_closedBall (hcb_ρ (hD (mem_image_of_mem _
                (sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ)))))
            have hle : w (ζ₀ + circleMap 0 1 θ * (ρ : ℂ)) +
                ((ε * ‖ζ₀ + circleMap 0 1 θ * (ρ : ℂ)‖ ^ 2 : ℝ) : EReal) ≤ (m : EReal) := by
              simpa only [F, smul_eq_mul, hm] using isMaxOn_iff.1 hζ₀_max _ hmem
            have h1 := (EReal.add_le_add_iff_coe_right
              (-(ε * ‖ζ₀ + circleMap 0 1 θ * (ρ : ℂ)‖ ^ 2))).2 hle
            rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero,
              ← EReal.coe_add, ← sub_eq_add_neg] at h1
            simpa only [smul_eq_mul] using h1
          have hdef := hw_ρ.deficit_lintegral_le (mem_closedBall_self hρ.le) hD (M := m)
            fun θ hθ ↦ (hpt θ hθ).trans (EReal.coe_le_coe_iff.2
              (by nlinarith [sq_nonneg ‖ζ₀ + circleMap 0 1 θ * (ρ : ℂ)‖]))
          obtain ⟨w₀, hw₀⟩ : ∃ w₀ : ℝ, w ζ₀ = (w₀ : EReal) :=
            ⟨(w ζ₀).toReal, (EReal.coe_toReal (hw_top ζ₀ hζ₀_cb).ne
              fun h ↦ hbot.ne' (by simp [F, h])).symm⟩
          have hm_eq : w₀ + ε * ‖ζ₀‖ ^ 2 = m := EReal.coe_eq_coe_iff.1 (by
            simpa only [F, hw₀, ← EReal.coe_add] using hm)
          have hlint_eq : (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
                ENNReal.ofReal (ε * ‖ζ₀ + circleMap 0 1 θ * (ρ : ℂ)‖ ^ 2)) =
              ENNReal.ofReal ((2 * Real.pi) * (ε * (‖ζ₀‖ ^ 2 + ρ ^ 2))) := by
            rw [← ofReal_integral_eq_lintegral_ofReal ((by fun_prop : Continuous fun θ : ℝ ↦
                  ε * ‖ζ₀ + circleMap 0 1 θ * (ρ : ℂ)‖ ^ 2).intervalIntegrable 0 (2 * Real.pi)).1
                (ae_restrict_of_forall_mem measurableSet_Ioc fun θ _ ↦ by positivity),
              ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
              intervalIntegral.integral_const_mul, integral_norm_sq_add_circleMap]; congr 1; ring
          have hchain : ENNReal.ofReal (ε * (‖ζ₀‖ ^ 2 + ρ ^ 2)) ≤ ENNReal.ofReal (ε * ‖ζ₀‖ ^ 2) :=
            calc ENNReal.ofReal (ε * (‖ζ₀‖ ^ 2 + ρ ^ 2))
                = (ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
                      ENNReal.ofReal (ε * ‖ζ₀ + circleMap 0 1 θ * (ρ : ℂ)‖ ^ 2) := by
                  rw [hlint_eq, ENNReal.ofReal_mul Real.two_pi_pos.le, ← mul_assoc,
                    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne'
                      ENNReal.ofReal_ne_top, one_mul]
              _ ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ * ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
                      ((m : EReal) - w (ζ₀ + circleMap 0 1 θ • (ρ : ℂ))).toENNReal :=
                  mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_Ioc fun θ hθ ↦ by
                    have hsub := EReal.sub_le_sub (le_refl (m : EReal)) (hpt θ hθ)
                    rw [← EReal.coe_sub, sub_sub_cancel] at hsub
                    simpa only [EReal.real_coe_toENNReal] using EReal.toENNReal_le_toENNReal hsub)
                    zero_le
              _ ≤ ((m : EReal) - w ζ₀).toENNReal := hdef
              _ = ENNReal.ofReal (ε * ‖ζ₀‖ ^ 2) := by
                  rw [hw₀, ← EReal.coe_sub, EReal.real_coe_toENNReal]; congr 1; linarith
          nlinarith [(ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hchain, sq_pos_of_pos hρ]
        have hζ₀_sph : ζ₀ ∈ sphere (0 : ℂ) 1 := mem_sphere_zero_iff_norm.2
          (le_antisymm (mem_closedBall_zero_iff.1 hζ₀_cb) (not_lt.1 (by simpa using hζ₀_not_ball)))
        dsimp only [F]
        rw [mem_sphere_zero_iff_norm.1 hζ₀_sph, one_pow, mul_one]
        exact (add_le_add (hw_sph ζ₀ hζ₀_sph) le_rfl).trans_eq (zero_add _)
    exact fun ζ hζ ↦ ((le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity))).trans
      (isMaxOn_iff.1 hζ₀_max ζ hζ)).trans hF_le_eps
  intro ζ hζ
  rcases eq_bot_or_bot_lt (w ζ) with hbot | hbot
  · rw [hbot]; exact bot_le
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, w ζ = (r : EReal) :=
      ⟨(w ζ).toReal, (EReal.coe_toReal (hw_top ζ hζ).ne hbot.ne').symm⟩
    rw [hr, ← EReal.coe_zero, EReal.coe_le_coe_iff]
    by_contra! hpos
    linarith [EReal.coe_le_coe_iff.1 (hr ▸ hle_eps (r / 2) (half_pos hpos) ζ hζ)]

private lemma exists_planarPoissonExtension_unitDisc {g : ℂ → ℝ}
    (hg : ContinuousOn g (sphere (0 : ℂ) 1)) :
    ∃ P : ℂ → ℝ, ContinuousOn P (closedBall 0 1) ∧ ContDiffOn ℝ 2 P (ball 0 1) ∧
      (∀ w ∈ ball (0 : ℂ) 1, TauCeti.leviForm P w = 0) ∧
      (∀ ζ ∈ sphere (0 : ℂ) 1, P ζ = g ζ) ∧ P 0 = Real.circleAverage g 0 1 := by
  classical
  have hg_abs : ContinuousOn g (sphere 0 |(1 : ℝ)|) := by simpa using hg
  let P : ℂ → ℝ := (ball (0 : ℂ) 1).piecewise (TauCeti.planarPoissonIntegral g 0 1) g
  have hPb : ∀ ζ ∈ ball (0 : ℂ) 1, P ζ = TauCeti.planarPoissonIntegral g 0 1 ζ :=
    fun ζ hζ ↦ piecewise_eq_of_mem _ _ _ hζ
  have hPs : ∀ ζ ∈ sphere (0 : ℂ) 1, P ζ = g ζ := fun ζ hζ ↦ piecewise_eq_of_notMem _ _ _ (by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.1 hζ]; exact lt_irrefl 1)
  have hhar := TauCeti.harmonicOnNhd_planarPoissonIntegral hg_abs.circleIntegrable'
  have hgc : CircleIntegrable (fun ζ ↦ (g ζ : ℂ)) 0 1 := by
    have hgi := hg_abs.circleIntegrable'
    simp only [CircleIntegrable, intervalIntegrable_iff] at hgi ⊢
    exact ofRealCLM.integrable_comp hgi
  have hF := analyticOnNhd_circleAverage_herglotzRieszKernel_smul hgc
  have hcompl : ∀ w ∈ ball (0 : ℂ) 1, w ∈ (sphere (0 : ℂ) |(1 : ℝ)|)ᶜ := fun w hw ↦ by
    simp only [mem_compl_iff, mem_sphere_zero_iff_norm, abs_one]
    exact (mem_ball_zero_iff.1 hw).ne
  have heq_ball : ∀ w ∈ ball (0 : ℂ) 1, P =ᶠ[𝓝 w] TauCeti.planarPoissonIntegral g 0 1 :=
    fun w hw ↦ Filter.mem_of_superset (isOpen_ball.mem_nhds hw) fun y hy ↦ hPb y hy
  refine ⟨P, ?_, fun w hw ↦
      ((hhar w (hcompl w hw)).1.congr_of_eventuallyEq (heq_ball w hw)).contDiffWithinAt,
    ?_, hPs, ?_⟩
  · intro ζ hζ
    by_cases hζb : ζ ∈ ball (0 : ℂ) 1
    · exact ((hhar ζ (hcompl ζ hζb)).1.continuousAt.congr (heq_ball ζ hζb).symm).continuousWithinAt
    · have hζs : ζ ∈ sphere (0 : ℂ) 1 :=
        mem_sphere_zero_iff_norm.2 (le_antisymm (by simpa using hζ) (by simpa using hζb))
      rw [ContinuousWithinAt, hPs ζ hζs, ← ball_union_sphere, nhdsWithin_union]
      have ht := TauCeti.tendsto_planarPoissonIntegral hg_abs (by simpa using hζs)
      simp only [abs_one] at ht
      exact (ht.congr' (eventually_nhdsWithin_iff.2
        (Eventually.of_forall fun w hw ↦ (hPb w hw).symm))).sup
        ((hg ζ hζs).tendsto.congr' (eventually_nhdsWithin_iff.2
          (Eventually.of_forall fun w hw ↦ (hPs w hw).symm)))
  · intro w hw
    have heq2 : TauCeti.planarPoissonIntegral g 0 1 =ᶠ[𝓝 w]
        fun z ↦ (Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 z ζ • (g ζ : ℂ)) 0 1).re := by
      filter_upwards [isClosed_sphere.isOpen_compl.mem_nhds (hcompl w hw)] with z hz
      rw [TauCeti.planarPoissonIntegral_def, poissonKernel_eq_re_herglotzRieszKernel]
      exact (re_circleAverage_herglotzRieszKernel_smul hg_abs.circleIntegrable' hz).symm
    rw [TauCeti.leviForm_congr_of_eventuallyEq ((heq_ball w hw).trans heq2)]
    exact TauCeti.leviForm_re_eq_zero (hF w (hcompl w hw)).contDiffAt
  · rw [hPb 0 (mem_ball_self zero_lt_one), TauCeti.planarPoissonIntegral_def]
    exact Real.circleAverage_congr_sphere fun ζ hζ ↦ by
      simp [poissonKernel_def, show ‖ζ‖ = 1 by simpa using hζ]

private lemma le_circleAverage_of_locally_psh_unitDisc {g : ℂ → EReal}
    (hg_top : ∀ ζ ∈ closedBall (0 : ℂ) 1, g ζ < ⊤)
    (hg_usc : UpperSemicontinuousOn g (closedBall (0 : ℂ) 1))
    (hg_loc : ∀ ζ ∈ ball (0 : ℂ) 1, ∃ ρ > 0, closedBall ζ ρ ⊆ ball (0 : ℂ) 1 ∧
      IsPlurisubharmonicOn g (closedBall ζ ρ))
    {h : ℂ → ℝ} (hh_cont : ContinuousOn h (sphere (0 : ℂ) 1))
    (hgh : ∀ ζ ∈ sphere (0 : ℂ) 1, g ζ ≤ (h ζ : EReal)) :
    g 0 ≤ ((Real.circleAverage h 0 1 : ℝ) : EReal) := by
  obtain ⟨P, hP_cont, hP_c2, hP_levi, hP_sph, hP0⟩ := exists_planarPoissonExtension_unitDisc hh_cont
  have hnegP_psh : IsPlurisubharmonicOn (fun ζ : ℂ ↦ ((-P ζ : ℝ) : EReal)) (ball 0 1) := by
    refine (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_ball hP_c2.neg).2 fun w hw v ↦ ?_
    change 0 ≤ (TauCeti.leviForm (-P) w v v).re
    rw [TauCeti.leviForm_neg, hP_levi w hw]; simp
  have hw0 := local_max_principle_unitDisc (w := fun ζ ↦ g ζ + ((-P ζ : ℝ) : EReal))
    (fun ζ hζ ↦ (EReal.add_ne_top (hg_top ζ hζ).ne (EReal.coe_ne_top _)).lt_top)
    (upperSemicontinuousOn_add_coe hg_usc hP_cont.neg)
    (fun ζ hζ ↦ by
      obtain ⟨ρ, hρ, hcb, hgρ⟩ := hg_loc ζ hζ
      exact ⟨ρ, hρ, hcb, hgρ.add (hnegP_psh.mono hcb)⟩)
    (fun ζ hζ ↦ by rw [hP_sph ζ hζ]; exact add_neg_coe_le_zero (hgh ζ hζ))
    0 (mem_closedBall_self zero_le_one)
  simpa only [hP0] using le_of_add_neg_coe_le_zero hw0

private lemma exists_lipschitz_approx_on_sphere {g : ℂ → EReal}
    (hg_top : ∀ ζ ∈ closedBall (0 : ℂ) 1, g ζ < ⊤)
    (hg_usc : UpperSemicontinuousOn g (closedBall (0 : ℂ) 1))
    {M : ℝ} (hM : ∀ ζ ∈ sphere (0 : ℂ) 1, g ζ ≤ (M : EReal)) :
    ∃ h : ℕ → ℂ → ℝ,
      (∀ n, Continuous (h n)) ∧
      (∀ n, ∀ ζ ∈ sphere (0 : ℂ) 1, g ζ ≤ (h n ζ : EReal)) ∧
      (∀ n ζ, h n ζ ≤ M) ∧ (∀ n ζ, h (n + 1) ζ ≤ h n ζ) ∧
      (∀ ζ ∈ sphere (0 : ℂ) 1, (⨅ n : ℕ, (h n ζ : EReal)) = g ζ) := by
  classical
  let f : ℕ → ℂ → ℝ := fun n w ↦
    if g w = ⊥ then M - (n : ℝ) else max (M - (n : ℝ)) (g w).toReal
  have hf_le_M : ∀ n, ∀ w ∈ sphere (0 : ℂ) 1, f n w ≤ M := fun n w hw ↦ by
    dsimp only [f]; split_ifs with hbot
    · linarith [Nat.cast_nonneg (α := ℝ) n]
    · exact max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (EReal.coe_le_coe_iff.1
        ((EReal.coe_toReal (hg_top w (sphere_subset_closedBall hw)).ne hbot).symm ▸ hM w hw))
  have hg_le_f : ∀ n, ∀ w ∈ sphere (0 : ℂ) 1, g w ≤ (f n w : EReal) := fun n w hw ↦ by
    dsimp only [f]; split_ifs with hbot
    · rw [hbot]; exact bot_le
    · rw [← EReal.coe_toReal (hg_top w (sphere_subset_closedBall hw)).ne hbot, EReal.coe_le_coe_iff]
      exact le_max_right _ _
  have hf_anti : ∀ n w, f (n + 1) w ≤ f n w := fun n w ↦ by
    dsimp only [f]; split_ifs
    · push_cast; linarith
    · exact max_le_max_right _ (by push_cast; linarith)
  let S : ℕ → ℂ → Set ℝ := fun n ζ ↦ (fun w : ℂ ↦ f n w - (n : ℝ) * dist ζ w) '' sphere (0 : ℂ) 1
  have hS_ne : ∀ n ζ, (S n ζ).Nonempty := fun n ζ ↦ ⟨_, ⟨(1 : ℂ), by simp, rfl⟩⟩
  have hS_ub : ∀ n ζ, ∀ x ∈ S n ζ, x ≤ M := fun n ζ _ ⟨w, hw, hr⟩ ↦ by
    rw [← hr]; linarith [hf_le_M n w hw, mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
      (dist_nonneg (x := ζ) (y := w))]
  let h : ℕ → ℂ → ℝ := fun n ζ ↦ sSup (S n ζ)
  have hlip : ∀ n ζ₁ ζ₂, h n ζ₁ ≤ h n ζ₂ + (n : ℝ) * dist ζ₁ ζ₂ := fun n ζ₁ ζ₂ ↦
    csSup_le (hS_ne n ζ₁) fun _ ⟨w, hw, hr⟩ ↦ by
      rw [← hr]
      have hle_sup := le_csSup ⟨M, hS_ub n ζ₂⟩ (show f n w - (n : ℝ) * dist ζ₂ w ∈ S n ζ₂ from
        ⟨w, hw, rfl⟩)
      have htri : dist ζ₂ w ≤ dist ζ₁ ζ₂ + dist ζ₁ w := by
        simpa [dist_comm ζ₂ ζ₁] using dist_triangle ζ₂ ζ₁ w
      nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hh_ge_g : ∀ n, ∀ ζ ∈ sphere (0 : ℂ) 1, g ζ ≤ (h n ζ : EReal) := fun n ζ hζ ↦
    (hg_le_f n ζ hζ).trans (EReal.coe_le_coe_iff.2
      (by simpa [dist_self] using le_csSup ⟨M, hS_ub n ζ⟩ ⟨ζ, hζ, rfl⟩))
  refine ⟨h, fun n ↦ (LipschitzWith.of_dist_le_mul (K := (n : NNReal)) fun ζ₁ ζ₂ ↦ by
      rw [Real.dist_eq, abs_le, NNReal.coe_natCast]
      have h21 : h n ζ₂ ≤ h n ζ₁ + (n : ℝ) * dist ζ₁ ζ₂ := by
        simpa [dist_comm ζ₂ ζ₁] using hlip n ζ₂ ζ₁
      exact ⟨by linarith, by linarith [hlip n ζ₁ ζ₂]⟩).continuous,
    hh_ge_g, fun n ζ ↦ csSup_le (hS_ne n ζ) (hS_ub n ζ), fun n ζ ↦
      csSup_le (hS_ne (n + 1) ζ) fun _ ⟨w, hw, hr⟩ ↦ by
        rw [← hr]
        have hle_sup := le_csSup ⟨M, hS_ub n ζ⟩ (show f n w - (n : ℝ) * dist ζ w ∈ S n ζ from
          ⟨w, hw, rfl⟩)
        have h2 : (n : ℝ) * dist ζ w ≤ ((n + 1 : ℕ) : ℝ) * dist ζ w :=
          mul_le_mul_of_nonneg_right (by push_cast; linarith) dist_nonneg
        linarith [hf_anti n w],
    fun ζ hζ ↦ le_antisymm ?_ (le_iInf fun n ↦ hh_ge_g n ζ hζ)⟩
  by_contra! hlt
  obtain ⟨q, hgq, hq_inf⟩ := EReal.exists_rat_btwn_of_lt hlt
  let t : ℝ := (q : ℝ)
  have hgt : g ζ < (t : EReal) := by exact_mod_cast hgq
  have ht_inf : (t : EReal) < ⨅ n : ℕ, (h n ζ : EReal) := by exact_mod_cast hq_inf
  obtain ⟨δ, hδ_pos, hδ_lt⟩ :=
    Metric.mem_nhdsWithin_iff.1 (hg_usc ζ (sphere_subset_closedBall hζ) (t : EReal) hgt)
  obtain ⟨n₁, hn₁⟩ := exists_nat_ge (M - t); obtain ⟨n₂, hn₂⟩ := exists_nat_ge ((M - t) / δ)
  let n : ℕ := max n₁ n₂
  have hn_le1 : M - (n : ℝ) ≤ t := by
    have : (n₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 (le_max_left n₁ n₂); linarith
  have hn_le2 : M - (n : ℝ) * δ ≤ t := by
    linarith [(div_le_iff₀ hδ_pos).1 (hn₂.trans (Nat.cast_le.2 (le_max_right n₁ n₂)))]
  have hhn_le_t : h n ζ ≤ t := csSup_le (hS_ne n ζ) fun _ ⟨w, hw, hr⟩ ↦ by
    rw [← hr]
    by_cases hdw : dist ζ w < δ
    · have hgw_lt : g w < (t : EReal) :=
        hδ_lt ⟨by simpa [mem_ball, dist_comm] using hdw, sphere_subset_closedBall hw⟩
      have hfw_le : f n w ≤ t := by
        dsimp only [f]; split_ifs with hbot
        · exact hn_le1
        · exact max_le hn_le1 (EReal.coe_lt_coe_iff.1
            ((EReal.coe_toReal (hg_top w (sphere_subset_closedBall hw)).ne hbot).symm ▸ hgw_lt)).le
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (dist_nonneg (x := ζ) (y := w))]
    · push Not at hdw
      linarith [hf_le_M n w hw, mul_le_mul_of_nonneg_left hdw (Nat.cast_nonneg (α := ℝ) n)]
  exact ((iInf_le (fun k : ℕ ↦ (h k ζ : EReal)) n).trans (EReal.coe_le_coe_iff.2 hhn_le_t)).not_gt
    ht_inf

/-- **Locality of plurisubharmonicity.** Let `U ⊆ V` be an open subset of a complex normed space.
If every point `z ∈ U` admits an open neighborhood `W ⊆ U` on which `u : V → EReal` is
plurisubharmonic, then `u` is plurisubharmonic on `U`. -/
theorem isPlurisubharmonicOn_of_locally {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {u : V → EReal} {U : Set V} (hU : IsOpen U)
    (hloc : ∀ z ∈ U, ∃ W : Set V, IsOpen W ∧ z ∈ W ∧ W ⊆ U ∧ IsPlurisubharmonicOn u W) :
    IsPlurisubharmonicOn u U := by
  have htop : ∀ z ∈ U, u z < ⊤ := fun z hz ↦ by
    obtain ⟨W, _, hzW, _, huW⟩ := hloc z hz; exact huW.lt_top hzW
  have husc : UpperSemicontinuousOn u U := fun z hz y hy ↦ by
    obtain ⟨W, hW_open, hzW, _, huW⟩ := hloc z hz
    have hW_ev := huW.upperSemicontinuousOn z hzW y hy
    rw [nhdsWithin_eq_nhds.2 (hW_open.mem_nhds hzW)] at hW_ev
    rwa [nhdsWithin_eq_nhds.2 (hU.mem_nhds hz)]
  refine ⟨htop, husc, fun z _ v hD M hM ↦ ?_⟩
  let g : ℂ → EReal := fun ζ ↦ u (z + ζ • v)
  have hg_top : ∀ ζ ∈ closedBall (0 : ℂ) 1, g ζ < ⊤ :=
    fun ζ hζ ↦ htop _ (hD (mem_image_of_mem _ hζ))
  have hg_usc : UpperSemicontinuousOn g (closedBall (0 : ℂ) 1) :=
    husc.comp (by fun_prop : Continuous fun ζ : ℂ ↦ z + ζ • v).continuousOn
      fun ζ hζ ↦ hD (mem_image_of_mem _ hζ)
  have hg_loc : ∀ ζ ∈ ball (0 : ℂ) 1, ∃ ρ > 0, closedBall ζ ρ ⊆ ball (0 : ℂ) 1 ∧
      IsPlurisubharmonicOn g (closedBall ζ ρ) := fun ζ hζ ↦ by
    obtain ⟨W, hW_open, hzW, _, huW⟩ :=
      hloc (z + ζ • v) (hD (mem_image_of_mem _ (ball_subset_closedBall hζ)))
    let L : ℂ →L[ℂ] V := (ContinuousLinearMap.id ℂ ℂ).smulRight v
    have hpull : IsPlurisubharmonicOn g {w : ℂ | L w + z ∈ W} := by
      have h1 := huW.comp_continuousLinearMap_add_const L z
      rwa [show (fun w : ℂ ↦ u (L w + z)) = g from funext fun w ↦ by simp [L, g, add_comm]] at h1
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1
      ((hW_open.preimage (L.continuous.add continuous_const)).inter isOpen_ball)
      ζ ⟨by simpa [L, add_comm] using hzW, hζ⟩
    exact ⟨r / 2, half_pos hr_pos,
      (closedBall_subset_ball (half_lt_self hr_pos)).trans (hr_sub.trans inter_subset_right),
      hpull.mono ((closedBall_subset_ball (half_lt_self hr_pos)).trans
        (hr_sub.trans inter_subset_left))⟩
  obtain ⟨h, hh_cont, hh_ge_g, hh_le_M, hh_anti, hh_iInf⟩ :=
    exists_lipschitz_approx_on_sphere hg_top hg_usc fun ζ hζ ↦ by
      obtain ⟨θ, hθ, rfl⟩ := circleMap_surj_sphere hζ; exact hM θ hθ
  have hstep : ∀ n : ℕ, (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        ((M : EReal) - (h n (circleMap 0 1 θ) : EReal)).toENNReal) ≤
      ((M : EReal) - g 0).toENNReal := fun n ↦ by
    have havg := le_circleAverage_of_locally_psh_unitDisc hg_top hg_usc hg_loc
      (hh_cont n).continuousOn (hh_ge_g n)
    have hγ_cont : Continuous fun θ : ℝ ↦ h n (circleMap 0 1 θ) := (hh_cont n).comp (by fun_prop)
    have hint : IntegrableOn (fun θ ↦ M - h n (circleMap 0 1 θ)) (Ioc 0 (2 * Real.pi)) :=
      ((continuous_const.sub hγ_cont).intervalIntegrable 0 (2 * Real.pi)).1
    have hlint : (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
          ((M : EReal) - (h n (circleMap 0 1 θ) : EReal)).toENNReal) =
        ENNReal.ofReal (∫ θ in (0 : ℝ)..(2 * Real.pi), (M - h n (circleMap 0 1 θ))) := by
      simp_rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
      rw [← ofReal_integral_eq_lintegral_ofReal hint
          (ae_restrict_of_forall_mem measurableSet_Ioc fun θ _ ↦ sub_nonneg.2 (hh_le_M n _)),
        intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rw [hlint, ← ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
      ← ENNReal.ofReal_mul (inv_nonneg.2 Real.two_pi_pos.le),
      intervalIntegral.integral_sub intervalIntegrable_const
        (hγ_cont.intervalIntegrable 0 (2 * Real.pi)),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul, ← smul_eq_mul (2 * Real.pi)⁻¹,
      ← Real.circleAverage_def, ← EReal.real_coe_toENNReal, EReal.coe_sub]
    exact EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl havg)
  have hmeas : ∀ n : ℕ, Measurable fun θ : ℝ ↦
      ((M : EReal) - (h n (circleMap 0 1 θ) : EReal)).toENNReal := fun n ↦ by
    rw [show (fun θ : ℝ ↦ ((M : EReal) - (h n (circleMap 0 1 θ) : EReal)).toENNReal) =
        fun θ : ℝ ↦ ENNReal.ofReal (M - h n (circleMap 0 1 θ)) from
        funext fun θ ↦ by rw [← EReal.coe_sub, EReal.real_coe_toENNReal]]
    exact (ENNReal.continuous_ofReal.comp
      (continuous_const.sub ((hh_cont n).comp (by fun_prop)))).measurable
  have hmono : Monotone fun (n : ℕ) (θ : ℝ) ↦
      ((M : EReal) - (h n (circleMap 0 1 θ) : EReal)).toENNReal :=
    monotone_nat_of_le_succ fun n θ ↦
      EReal.toENNReal_le_toENNReal (EReal.sub_le_sub le_rfl (EReal.coe_le_coe_iff.2 (hh_anti n _)))
  rw [show u z = g 0 by simp [g]]
  change (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), ((M : EReal) - g (circleMap 0 1 θ)).toENNReal) ≤
    ((M : EReal) - g 0).toENNReal
  simp_rw [fun θ ↦ show ((M : EReal) - g (circleMap 0 1 θ)).toENNReal =
      ⨆ n : ℕ, ((M : EReal) - (h n (circleMap 0 1 θ) : EReal)).toENNReal by
    rw [← hh_iInf (circleMap 0 1 θ) (circleMap_mem_sphere 0 zero_le_one θ),
      EReal.coe_sub_iInf, EReal.toENNReal_iSup]]
  rw [lintegral_iSup hmeas hmono, ENNReal.mul_iSup]
  exact iSup_le hstep

end Locality

/-! ### Openness and pseudoconvexity of sublevel sets and connected components -/

section SublevelAndComponents

/-- If `U` is open in a topological space `X` and `u : X → EReal` is upper semicontinuous on `U`,
then every strict sublevel set `{x ∈ U | u x < c}` is open in `X`. -/
theorem isOpen_sublevel_of_upperSemicontinuousOn {X : Type*} [TopologicalSpace X]
    {u : X → EReal} {U : Set X} (hU : IsOpen U) (hu : UpperSemicontinuousOn u U) (c : EReal) :
    IsOpen {x ∈ U | u x < c} := by
  obtain ⟨V, hV_open, hV_eq⟩ := upperSemicontinuousOn_iff_preimage_Iio.1 hu c
  exact (show {x ∈ U | u x < c} = U ∩ V by rw [← hV_eq]; rfl) ▸ hU.inter hV_open

/-- Every connected component `connectedComponentIn Ω z₀` of a pseudoconvex open set `Ω ⊆ V` is
pseudoconvex. -/
theorem IsPseudoconvex.connectedComponentIn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {Ω : Set V} (hΩ : IsPseudoconvex Ω) (z₀ : V) :
    IsPseudoconvex (_root_.connectedComponentIn Ω z₀) := by
  by_cases hz₀ : z₀ ∈ Ω
  · obtain ⟨hopen, ψ, hψ_cont, hψ_psh, hψ_exh⟩ := hΩ
    let C : Set V := _root_.connectedComponentIn Ω z₀
    have hC_sub : C ⊆ Ω := connectedComponentIn_subset Ω z₀
    refine ⟨hopen.connectedComponentIn, ψ, hψ_cont.mono hC_sub, hψ_psh.mono hC_sub, fun c ↦ ?_⟩
    have hrel : closure C ∩ Ω = C := Subset.antisymm (fun x ⟨hx_cl, hxΩ⟩ ↦ by
      obtain ⟨y, hyx, hyC⟩ := mem_closure_iff.1 hx_cl (_root_.connectedComponentIn Ω x)
        hopen.connectedComponentIn (mem_connectedComponentIn hxΩ)
      have heq : _root_.connectedComponentIn Ω z₀ = _root_.connectedComponentIn Ω x :=
        (connectedComponentIn_eq (show y ∈ _root_.connectedComponentIn Ω z₀ from hyC)).trans
          (connectedComponentIn_eq hyx).symm
      change x ∈ _root_.connectedComponentIn Ω z₀; rw [heq]; exact mem_connectedComponentIn hxΩ)
      (subset_inter subset_closure hC_sub)
    change IsCompact {z ∈ C | ψ z ≤ c}
    rw [show {z ∈ C | ψ z ≤ c} = closure C ∩ {z ∈ Ω | ψ z ≤ c} from Set.ext fun z ↦
      ⟨fun ⟨hzC, hle⟩ ↦ ⟨subset_closure hzC, hC_sub hzC, hle⟩,
        fun ⟨hz_cl, hzΩ, hle⟩ ↦ ⟨hrel ▸ ⟨hz_cl, hzΩ⟩, hle⟩⟩]
    exact (hψ_exh c).inter_left isClosed_closure
  · rw [connectedComponentIn_eq_empty hz₀]; exact isPseudoconvex_empty

private lemma norm_sq_le_sum_norm_sq {d : ℕ} (y : Fin d → ℂ) :
    ‖y‖ ^ 2 ≤ ∑ j : Fin d, ‖y j‖ ^ 2 := by
  have hnorm : ‖y‖ ≤ Real.sqrt (∑ j : Fin d, ‖y j‖ ^ 2) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j ↦ Real.le_sqrt_of_sq_le
      (Finset.single_le_sum (f := fun k ↦ ‖y k‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
  exact (pow_le_pow_left₀ (norm_nonneg y) hnorm 2).trans_eq
    (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma isPlurisubharmonicOn_sum_norm_sq {d : ℕ} {Ω : Set (Fin d → ℂ)} (hΩ : IsOpen Ω) :
    IsPlurisubharmonicOn (fun z : Fin d → ℂ ↦ ((∑ j : Fin d, ‖z j‖ ^ 2 : ℝ) : EReal)) Ω := by
  have h : ∀ s : Finset (Fin d),
      IsPlurisubharmonicOn (fun z : Fin d → ℂ ↦ ((∑ j ∈ s, ‖z j‖ ^ 2 : ℝ) : EReal)) Ω := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using isPlurisubharmonicOn_coe_const 0 Ω
    | insert a s ha ih =>
      have hcoord : IsPlurisubharmonicOn (fun z : Fin d → ℂ ↦ ((‖z a‖ ^ 2 : ℝ) : EReal)) Ω :=
        (isPlurisubharmonicOn_norm_rpow hΩ (ContinuousLinearMap.proj a).differentiableOn
          two_pos).congr fun z _ ↦ by simp
      exact (hcoord.add ih).congr fun z _ ↦ by
        simp only [Pi.add_apply, Finset.sum_insert ha, EReal.coe_add]
  exact h Finset.univ

private noncomputable def circleRotMeasEquiv (d : ℕ) (θ : ℝ) : (Fin d → ℂ) ≃ᵐ (Fin d → ℂ) :=
  Homeomorph.toMeasurableEquiv
    { toFun := fun y ↦ circleMap 0 1 θ • y
      invFun := fun y ↦ circleMap 0 1 (-θ) • y
      left_inv := fun y ↦ by ext j; simp [circleMap, ← mul_assoc, ← exp_add]
      right_inv := fun y ↦ by ext j; simp [circleMap, ← mul_assoc, ← exp_add]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

private lemma measurePreserving_circleRotMeasEquiv (d : ℕ) (θ : ℝ) :
    MeasurePreserving (circleRotMeasEquiv d θ)
      (volume : Measure (Fin d → ℂ)) (volume : Measure (Fin d → ℂ)) :=
  volume_preserving_pi fun _ : Fin d ↦
    ({ toFun := fun z ↦ circleMap 0 1 θ * z, invFun := fun z ↦ circleMap 0 1 (-θ) * z
       map_add' := fun x y ↦ mul_add _ x y, map_smul' := fun r z ↦ by simp [Complex.real_smul]; ring
       left_inv := fun z ↦ by simp [circleMap, ← mul_assoc, ← exp_add]
       right_inv := fun z ↦ by simp [circleMap, ← mul_assoc, ← exp_add]
       norm_map' := fun z ↦ by simp [circleMap, norm_exp_ofReal_mul_I] } :
      ℂ ≃ₗᵢ[ℝ] ℂ).measurePreserving

private lemma exists_radial_mollifier (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ κ : (Fin d → ℂ) → ℝ, ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧ (∀ y, 0 ≤ κ y) ∧
      (∫ y, κ y ∂(volume : Measure (Fin d → ℂ)) = 1) ∧
      (∀ y, y ∉ closedBall (0 : Fin d → ℂ) r → κ y = 0) ∧
      (∀ θ : ℝ, ∀ y : Fin d → ℂ, κ (circleMap 0 1 θ • y) = κ y) := by
  let q : (Fin d → ℂ) → ℝ := fun y ↦ ∑ j : Fin d, ‖y j‖ ^ 2
  let ρ₀ : (Fin d → ℂ) → ℝ := fun y ↦ expNegInvGlue (r ^ 2 - q y)
  have hρ₀_sm : ContDiff ℝ ∞ ρ₀ := (expNegInvGlue.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_const.sub (.sum fun j _ ↦ (contDiff_norm_sq ℂ).comp (contDiff_apply ℝ _ j)))
  have hρ₀_zero : ∀ y, y ∉ closedBall (0 : Fin d → ℂ) r → ρ₀ y = 0 := fun y hy ↦ by
    have hr_lt : r < ‖y‖ := not_le.1 (by simpa [mem_closedBall_zero_iff] using hy)
    exact expNegInvGlue.zero_of_nonpos (by nlinarith [norm_sq_le_sum_norm_sq y, sq_nonneg ‖y‖])
  have hρ₀_cpt : HasCompactSupport ρ₀ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 r) fun y hy ↦ by
      by_contra hnot; exact hy (hρ₀_zero y hnot)
  have hI_pos : 0 < ∫ y, ρ₀ y ∂(volume : Measure (Fin d → ℂ)) := by
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ expNegInvGlue.nonneg _)
      (hρ₀_sm.continuous.integrable_of_hasCompactSupport hρ₀_cpt)]
    exact (isOpen_ne_fun hρ₀_sm.continuous continuous_const).measure_pos volume
      ⟨0, (show 0 < ρ₀ 0 by simpa [ρ₀, q] using expNegInvGlue.pos_of_pos (sq_pos_of_pos hr)).ne'⟩
  let I : ℝ := ∫ y, ρ₀ y ∂(volume : Measure (Fin d → ℂ))
  refine ⟨fun y ↦ I⁻¹ * ρ₀ y, contDiff_const.mul hρ₀_sm, hρ₀_cpt.mul_left,
    fun y ↦ mul_nonneg (inv_nonneg.2 hI_pos.le) (expNegInvGlue.nonneg _),
    by rw [integral_const_mul, inv_mul_cancel₀ hI_pos.ne'],
    fun y hy ↦ by simp [hρ₀_zero y hy], fun θ y ↦ ?_⟩
  have hq_rot : q (circleMap 0 1 θ • y) = q y :=
    Finset.sum_congr rfl fun j _ ↦ by simp [circleMap, norm_exp_ofReal_mul_I]
  simp [ρ₀, hq_rot]

private lemma upperSemicontinuous_of_coe {V : Type*} [TopologicalSpace V] {v : V → ℝ}
    (hv : UpperSemicontinuousOn (fun z ↦ (v z : EReal)) univ) : UpperSemicontinuous v := by
  intro x y hxy
  have hev := hv x (mem_univ x) (y : EReal) (EReal.coe_lt_coe_iff.2 hxy)
  rw [nhdsWithin_univ] at hev; exact hev.mono fun _ hz ↦ EReal.coe_lt_coe_iff.1 hz

private lemma exists_bound_on_compact_of_usc_bddBelow {V : Type*} [TopologicalSpace V]
    {v : V → ℝ} (hv_usc : UpperSemicontinuous v) {b₀ : ℝ} (hb₀ : ∀ z, b₀ ≤ v z)
    {K : Set V} (hK : IsCompact K) :
    ∃ B : ℝ, ∀ z ∈ K, ‖v z‖ ≤ B := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  · obtain ⟨x₀, _, hmax⟩ := (hv_usc.upperSemicontinuousOn K).exists_isMaxOn hne hK
    refine ⟨max |b₀| |v x₀|, fun z hz ↦ ?_⟩
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [neg_abs_le b₀, le_max_left |b₀| |v x₀|, hb₀ z],
      (isMaxOn_iff.1 hmax z hz).trans ((le_abs_self _).trans (le_max_right |b₀| |v x₀|))⟩

private lemma le_circleAverage_of_isPlurisubharmonicOn_usc_bddBelow {d : ℕ} {v : (Fin d → ℂ) → ℝ}
    (hv_psh : IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) univ)
    {b₀ : ℝ} (hb₀ : ∀ z, b₀ ≤ v z) (z w : Fin d → ℂ) :
    v z ≤ (2 * Real.pi)⁻¹ *
      ∫ θ in Ioc (0 : ℝ) (2 * Real.pi), v (z + circleMap 0 1 θ • w) := by
  have hv_usc : UpperSemicontinuous v := upperSemicontinuous_of_coe hv_psh.upperSemicontinuousOn
  obtain ⟨B, hB⟩ := exists_bound_on_compact_of_usc_bddBelow hv_usc hb₀
    ((isCompact_closedBall (0 : ℂ) 1).image (by fun_prop : Continuous fun ζ : ℂ ↦ z + ζ • w))
  let M : ℝ := max B (v z)
  have hM_θ : ∀ θ ∈ Ioc (0 : ℝ) (2 * Real.pi), v (z + circleMap 0 1 θ • w) ≤ M := fun θ _ ↦
    ((le_abs_self _).trans (by
      simpa [Real.norm_eq_abs] using hB _ ⟨circleMap 0 1 θ,
        sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ), rfl⟩)).trans
      (le_max_left B (v z))
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have hv_int : Integrable (fun θ : ℝ ↦ v (z + circleMap 0 1 θ • w)) ν :=
    (integrable_const (μ := ν) (c := max B 0)).mono'
      (hv_usc.measurable.comp (by fun_prop : Continuous fun θ : ℝ ↦
        z + circleMap 0 1 θ • w).measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun θ _ ↦
        (hB _ ⟨circleMap 0 1 θ, sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one θ),
          rfl⟩).trans (le_max_left B 0))
  have hdef := hv_psh.deficit_lintegral_le (mem_univ z) (subset_univ _) (M := M)
    fun θ hθ ↦ EReal.coe_le_coe_iff.2 (hM_θ θ hθ)
  have hlint : (∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi),
        ((M : EReal) - (v (z + circleMap 0 1 θ • w) : EReal)).toENNReal) =
      ENNReal.ofReal (∫ θ in Ioc (0 : ℝ) (2 * Real.pi), (M - v (z + circleMap 0 1 θ • w))) := by
    simp_rw [← EReal.coe_sub, EReal.real_coe_toENNReal]
    exact (ofReal_integral_eq_lintegral_ofReal ((integrable_const (μ := ν) (c := M)).sub hv_int)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ ↦ sub_nonneg.2 (hM_θ θ hθ))).symm
  rw [hlint, ← ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.2 Real.two_pi_pos.le),
    ← EReal.coe_sub, EReal.real_coe_toENNReal] at hdef
  have hineq := (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (le_max_right B (v z)))).1 hdef
  rw [integral_sub (integrable_const (μ := ν) (c := M)) hv_int, setIntegral_const,
    Real.volume_real_Ioc_of_le Real.two_pi_pos.le, sub_zero, smul_eq_mul, mul_sub,
    ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul] at hineq
  linarith

private lemma integrable_mul_usc_prod {d : ℕ} {κ v : (Fin d → ℂ) → ℝ} {r : ℝ}
    (hκ_cont : Continuous κ) (hκ_zero : ∀ y, y ∉ closedBall (0 : Fin d → ℂ) r → κ y = 0)
    (hv_usc : UpperSemicontinuous v) {b₀ : ℝ} (hb₀ : ∀ z, b₀ ≤ v z)
    {φ : (Fin d → ℂ) × ℝ → Fin d → ℂ} (hφ_cont : Continuous φ)
    {K : Set (Fin d → ℂ)} (hK : IsCompact K)
    (hφ_mem : ∀ y ∈ closedBall (0 : Fin d → ℂ) r, ∀ θ : ℝ, φ (y, θ) ∈ K) :
    Integrable (fun p : (Fin d → ℂ) × ℝ ↦ κ p.1 * v (φ p))
      ((volume : Measure (Fin d → ℂ)).prod (volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)))) := by
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  obtain ⟨Mκ, hMκ⟩ := (isCompact_closedBall (0 : Fin d → ℂ) r).exists_bound_of_continuousOn
    hκ_cont.continuousOn
  obtain ⟨Bv, hBv⟩ := exists_bound_on_compact_of_usc_bddBelow hv_usc hb₀ hK
  let S_prod : Set ((Fin d → ℂ) × ℝ) := closedBall (0 : Fin d → ℂ) r ×ˢ Set.univ
  have hprod_fin : ((volume : Measure (Fin d → ℂ)).prod ν) S_prod < ⊤ := by
    rw [Measure.prod_prod, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top measure_closedBall_lt_top
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)
  have hdom : Integrable (S_prod.indicator fun _ ↦ max Mκ 0 * max Bv 0)
      ((volume : Measure (Fin d → ℂ)).prod ν) :=
    (integrable_indicator_iff (isClosed_closedBall.measurableSet.prod MeasurableSet.univ)).2
      (integrableOn_const hprod_fin.ne)
  refine hdom.mono' ((hκ_cont.comp continuous_fst).measurable.mul
    (hv_usc.measurable.comp hφ_cont.measurable)).aestronglyMeasurable (.of_forall fun ⟨y, θ⟩ ↦ ?_)
  by_cases hy : y ∈ closedBall (0 : Fin d → ℂ) r
  · rw [indicator_of_mem (⟨hy, trivial⟩ : (y, θ) ∈ S_prod), norm_mul]
    exact mul_le_mul ((hMκ y hy).trans (le_max_left _ _))
      ((hBv _ (hφ_mem y hy θ)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  · simp [indicator_of_notMem (fun h : (y, θ) ∈ S_prod ↦ hy h.1), hκ_zero y hy]

private lemma exists_mollified_psh_majorant {d : ℕ} {v : (Fin d → ℂ) → ℝ}
    (hv_psh : IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) univ)
    {b₀ : ℝ} (hb₀ : ∀ z, b₀ ≤ v z) {r : ℝ} (hr : 0 < r) :
    ∃ vSm : (Fin d → ℂ) → ℝ, Continuous vSm ∧ IsPlurisubharmonicOn (fun z ↦ (vSm z : EReal)) univ ∧
      (∀ z, v z ≤ vSm z) ∧ ∀ (z : Fin d → ℂ) (M : ℝ),
        (∀ y ∈ closedBall (0 : Fin d → ℂ) r, v (z - y) ≤ M) → vSm z ≤ M := by
  have hv_usc : UpperSemicontinuous v := upperSemicontinuous_of_coe hv_psh.upperSemicontinuousOn
  have hv_locInt : LocallyIntegrable v (volume : Measure (Fin d → ℂ)) :=
    locallyIntegrable_iff.2 fun S hS ↦ by
      obtain ⟨B, hB⟩ := exists_bound_on_compact_of_usc_bddBelow hv_usc hb₀ hS
      exact (integrableOn_const (hs := hS.measure_lt_top.ne) (C := max B 0)).mono'
        hv_usc.measurable.aestronglyMeasurable
        (ae_restrict_of_forall_mem hS.measurableSet fun z hz ↦ (hB z hz).trans (le_max_left B 0))
  obtain ⟨κ, hκ_sm, hκ_cpt, hκ_nn, hκ_int, hκ_zero, hκ_rot⟩ := exists_radial_mollifier d hr
  have hκ_intable := hκ_sm.continuous.integrable_of_hasCompactSupport (μ := volume) hκ_cpt
  let vSm : (Fin d → ℂ) → ℝ := κ ⋆[lsmul ℝ ℝ, (volume : Measure (Fin d → ℂ))] v
  have hvSm_sm : ContDiff ℝ ∞ vSm := hκ_cpt.contDiff_convolution_left (lsmul ℝ ℝ) hκ_sm hv_locInt
  have hvSm_eq (z) : vSm z = ∫ y, κ y * v (z - y) ∂(volume : Measure (Fin d → ℂ)) := by
    simp [vSm, convolution_def]
  have hint_conv (z : Fin d → ℂ) :
      Integrable (fun y ↦ κ y * v (z - y)) (volume : Measure (Fin d → ℂ)) := by
    obtain ⟨Bv, hBv⟩ :=
      exists_bound_on_compact_of_usc_bddBelow hv_usc hb₀ (isCompact_closedBall z r)
    refine (hκ_intable.mul_const (max Bv 0)).mono' (hκ_sm.continuous.measurable.mul
      (hv_usc.measurable.comp (continuous_const.sub continuous_id).measurable)).aestronglyMeasurable
      (.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ closedBall (0 : Fin d → ℂ) r
    · rw [norm_mul, Real.norm_of_nonneg (hκ_nn y)]
      exact mul_le_mul_of_nonneg_left ((hBv _ (by
        simpa [mem_closedBall, dist_eq_norm] using mem_closedBall_zero_iff.1 hy)).trans
        (le_max_left Bv 0)) (hκ_nn y)
    · rw [hκ_zero y hy, zero_mul, norm_zero, zero_mul]
  let ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  refine ⟨vSm, hvSm_sm.continuous, ?_, ?_, fun z M hM ↦ ?_⟩
  · refine (isPlurisubharmonicOn_coe_iff hvSm_sm.continuous.continuousOn).2 fun z _ w _ ↦ ?_
    let F : (Fin d → ℂ) → ℝ → ℝ := fun y θ ↦ κ y * v (z + circleMap 0 1 θ • w - y)
    have hF_int : Integrable (Function.uncurry F) ((volume : Measure (Fin d → ℂ)).prod ν) :=
      integrable_mul_usc_prod hκ_sm.continuous hκ_zero hv_usc hb₀ (by fun_prop)
        (((isCompact_closedBall 0 r).prod (isCompact_sphere 0 1)).image
          (by fun_prop : Continuous fun p : (Fin d → ℂ) × ℂ ↦ z + p.2 • w - p.1))
        fun y hy θ ↦ ⟨(y, circleMap 0 1 θ), ⟨hy, circleMap_mem_sphere 0 zero_le_one θ⟩, rfl⟩
    calc vSm z = ∫ y, κ y * v (z - y) ∂(volume : Measure (Fin d → ℂ)) := hvSm_eq z
      _ ≤ ∫ y, (2 * Real.pi)⁻¹ * ∫ θ, F y θ ∂ν ∂(volume : Measure (Fin d → ℂ)) :=
          integral_mono (hint_conv z) (hF_int.integral_prod_left.const_mul _) fun y ↦ by
            have havg := le_circleAverage_of_isPlurisubharmonicOn_usc_bddBelow hv_psh hb₀ (z - y) w
            have hfeq : (fun θ : ℝ ↦ F y θ) = fun θ ↦ κ y * v ((z - y) + circleMap 0 1 θ • w) :=
              funext fun θ ↦ by dsimp only [F]; congr 2; abel
            rw [hfeq, integral_const_mul, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹, mul_assoc]
            exact mul_le_mul_of_nonneg_left havg (hκ_nn y)
      _ = (2 * Real.pi)⁻¹ * ∫ θ, ∫ y, F y θ ∂(volume : Measure (Fin d → ℂ)) ∂ν := by
          rw [integral_const_mul, integral_integral_swap hF_int]
      _ = Real.circleAverage (fun ζ ↦ vSm (z + ζ • w)) 0 1 := by
          rw [Real.circleAverage_def, smul_eq_mul,
            intervalIntegral.integral_of_le Real.two_pi_pos.le]
          congr 1
  · intro z
    let G : (Fin d → ℂ) → ℝ → ℝ := fun y θ ↦ κ y * v (z + circleMap 0 1 θ • (-y))
    have hG_int : Integrable (Function.uncurry G) ((volume : Measure (Fin d → ℂ)).prod ν) :=
      integrable_mul_usc_prod hκ_sm.continuous hκ_zero hv_usc hb₀ (by fun_prop)
        (isCompact_closedBall z r) fun y hy θ ↦ by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_neg]
          simpa [circleMap, norm_exp_ofReal_mul_I] using mem_closedBall_zero_iff.1 hy
    have hrot_eq (θ : ℝ) : ∫ y, G y θ ∂(volume : Measure (Fin d → ℂ)) = vSm z := by
      rw [hvSm_eq z, ← (measurePreserving_circleRotMeasEquiv d θ).integral_comp'
        (g := fun y : Fin d → ℂ ↦ κ y * v (z - y))]
      exact integral_congr_ae (.of_forall fun y ↦ by
        change κ y * v (z + circleMap 0 1 θ • (-y)) =
          κ (circleMap 0 1 θ • y) * v (z - circleMap 0 1 θ • y)
        rw [hκ_rot θ y, smul_neg, ← sub_eq_add_neg])
    calc v z = ∫ y, κ y * v z ∂(volume : Measure (Fin d → ℂ)) := by
          rw [integral_mul_const, hκ_int, one_mul]
      _ ≤ ∫ y, (2 * Real.pi)⁻¹ * ∫ θ, G y θ ∂ν ∂(volume : Measure (Fin d → ℂ)) :=
          integral_mono (hκ_intable.mul_const _) (hG_int.integral_prod_left.const_mul _) fun y ↦ by
            dsimp only [G]
            rw [integral_const_mul, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (le_circleAverage_of_isPlurisubharmonicOn_usc_bddBelow hv_psh hb₀ z (-y)) (hκ_nn y)
      _ = (2 * Real.pi)⁻¹ * ∫ θ, ∫ y, G y θ ∂(volume : Measure (Fin d → ℂ)) ∂ν := by
          rw [integral_const_mul, integral_integral_swap hG_int]
      _ = vSm z := by
          simp_rw [hrot_eq]
          rw [setIntegral_const, Real.volume_real_Ioc_of_le Real.two_pi_pos.le, sub_zero,
            smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]
  · rw [hvSm_eq z]
    calc ∫ y, κ y * v (z - y) ∂(volume : Measure (Fin d → ℂ))
        ≤ ∫ y, κ y * M ∂(volume : Measure (Fin d → ℂ)) :=
          integral_mono (hint_conv z) (hκ_intable.mul_const _) fun y ↦ by
            by_cases hy : y ∈ closedBall (0 : Fin d → ℂ) r
            · exact mul_le_mul_of_nonneg_left (hM y hy) (hκ_nn y)
            · rw [hκ_zero y hy, zero_mul, zero_mul]
      _ = M := by rw [integral_mul_const, hκ_int, one_mul]

private lemma isPshConvex_sublevel_fin {d : ℕ} {u : (Fin d → ℂ) → EReal}
    (hu : IsPlurisubharmonicOn u univ) (c : ℝ) :
    IsPshConvex {z : Fin d → ℂ | u z < (c : EReal)} := by
  let Ω : Set (Fin d → ℂ) := {z : Fin d → ℂ | u z < (c : EReal)}
  have hΩ_open : IsOpen Ω := by
    simpa [Ω] using isOpen_sublevel_of_upperSemicontinuousOn isOpen_univ hu.upperSemicontinuousOn
      (c : EReal)
  intro K hKΩ hKc
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · rw [pshHull_empty]; exact isCompact_empty
  obtain ⟨z₀, hz₀K, hz₀_max⟩ :=
    (hu.upperSemicontinuousOn.mono (subset_univ K)).exists_isMaxOn hKne hKc
  obtain ⟨η, hη_pos, hz₀_le⟩ : ∃ η : ℝ, 0 < η ∧ u z₀ ≤ ((c - 2 * η : ℝ) : EReal) := by
    rcases eq_bot_or_bot_lt (u z₀) with hbot | hbot
    · exact ⟨1, zero_lt_one, by rw [hbot]; exact bot_le⟩
    · obtain ⟨m, hm⟩ : ∃ m : ℝ, u z₀ = (m : EReal) :=
        ⟨(u z₀).toReal, (EReal.coe_toReal (hu.ne_top (mem_univ z₀)) hbot.ne').symm⟩
      have hmc : m < c := EReal.coe_lt_coe_iff.1 (hm ▸ hKΩ hz₀K)
      exact ⟨(c - m) / 2, half_pos (sub_pos.2 hmc), by rw [hm, EReal.coe_le_coe_iff]; linarith⟩
  let U₁ : Set (Fin d → ℂ) := {z : Fin d → ℂ | u z < ((c - η : ℝ) : EReal)}
  have hU₁_open : IsOpen U₁ := by
    simpa [U₁] using isOpen_sublevel_of_upperSemicontinuousOn isOpen_univ hu.upperSemicontinuousOn
      ((c - η : ℝ) : EReal)
  obtain ⟨ε, hε_pos, hthick⟩ := hKc.exists_thickening_subset_open hU₁_open fun z hz ↦
    ((isMaxOn_iff.1 hz₀_max z hz).trans hz₀_le).trans_lt (EReal.coe_lt_coe_iff.2 (by linarith))
  let b₀ : ℝ := c - 2 * η
  let v : (Fin d → ℂ) → ℝ := fun z ↦ (max (u z) (b₀ : EReal)).toReal
  have hv_coe : ∀ z, (v z : EReal) = max (u z) (b₀ : EReal) := fun z ↦
    EReal.coe_toReal (max_lt_iff.2 ⟨hu.lt_top (mem_univ z), EReal.coe_lt_top b₀⟩).ne
      ((EReal.bot_lt_coe b₀).trans_le (le_max_right _ _)).ne'
  obtain ⟨vSm, hvSm_cont, hvSm_psh, hv_le_vSm, hvSm_bound⟩ := exists_mollified_psh_majorant
    ((hu.max (isPlurisubharmonicOn_coe_const b₀ univ)).congr fun z _ ↦ (hv_coe z).symm)
    (fun z ↦ EReal.coe_le_coe_iff.1 ((hv_coe z).symm ▸ le_max_right _ _)) (half_pos hε_pos)
  have hvSm_K : ∀ z ∈ K, vSm z ≤ c - η := fun z hzK ↦ hvSm_bound z (c - η) fun y hy ↦ by
    have hdist : dist (z - y) z < ε := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact (mem_closedBall_zero_iff.1 hy).trans_lt (half_lt_self hε_pos)
    have hzy_U₁ : z - y ∈ U₁ := hthick (Metric.mem_thickening_iff.2 ⟨z, hzK, hdist⟩)
    rw [← EReal.coe_le_coe_iff, hv_coe]
    exact max_le hzy_U₁.le (EReal.coe_le_coe_iff.2 (by dsimp [b₀]; linarith))
  have hclosed : IsClosed (pshHull Ω K) := closure_subset_iff_isClosed.1
    ((subset_inter Subset.rfl fun z hz_cl ↦ by
      have hvSm_le : vSm z ≤ c - η :=
        (isClosed_le hvSm_cont continuous_const).closure_subset_iff.2
          (fun w (hw : w ∈ pshHull Ω K) ↦ hw.2 vSm hvSm_cont.continuousOn
            (hvSm_psh.mono (subset_univ Ω)) (c - η) hvSm_K) hz_cl
      exact (((le_max_left _ _).trans_eq (hv_coe z).symm).trans
        (EReal.coe_le_coe_iff.2 ((hv_le_vSm z).trans hvSm_le))).trans_lt
        (EReal.coe_lt_coe_iff.2 (by linarith))).trans_eq (closure_pshHull_inter_eq hΩ_open K))
  let q : (Fin d → ℂ) → ℝ := fun z ↦ ∑ j : Fin d, ‖z j‖ ^ 2
  have hq_cont : Continuous q := by fun_prop
  obtain ⟨w_max, _, hw_max⟩ := hKc.exists_isMaxOn hKne hq_cont.continuousOn
  refine Metric.isCompact_of_isClosed_isBounded hclosed
    ((isBounded_closedBall (x := (0 : Fin d → ℂ)) (r := max 1 (q w_max))).subset fun z hz ↦ ?_)
  rw [mem_closedBall_zero_iff]
  have hqz : q z ≤ q w_max := hz.2 q hq_cont.continuousOn
    (isPlurisubharmonicOn_sum_norm_sq hΩ_open) (q w_max) fun w hw ↦ hw_max hw
  by_cases h1 : ‖z‖ ≤ 1
  · exact h1.trans (le_max_left _ _)
  · exact (by nlinarith [norm_sq_le_sum_norm_sq z] : ‖z‖ ≤ q w_max).trans (le_max_right _ _)

/-- Every strict sublevel set `{z : V | u z < (c : EReal)}` of an entire plurisubharmonic function
on a finite-dimensional complex normed space `V` is plurisubharmonically convex. -/
theorem isPshConvex_sublevel_of_isPlurisubharmonicOn {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] {u : V → EReal}
    (hu : IsPlurisubharmonicOn u univ) (c : ℝ) :
    IsPshConvex {z : V | u z < (c : EReal)} := by
  let e : V ≃L[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := (Module.finBasis ℂ V).equivFunL
  rw [← isPshConvex_image_continuousLinearEquiv e,
    show e '' {z : V | u z < (c : EReal)} = {w | u (e.symm w) < (c : EReal)} from Set.ext fun w ↦
      ⟨by rintro ⟨z, hz, rfl⟩; simpa using hz, fun hw ↦ ⟨e.symm w, hw, e.apply_symm_apply w⟩⟩]
  exact isPshConvex_sublevel_fin
    (by simpa using hu.comp_continuousLinearMap (e.symm : (Fin (Module.finrank ℂ V) → ℂ) →L[ℂ] V)) c

/-- Every strict sublevel set `{z : V | u z < (c : EReal)}` of an entire plurisubharmonic function
on a finite-dimensional complex normed space `V` is pseudoconvex. -/
theorem isPseudoconvex_sublevel_of_isPlurisubharmonicOn {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [FiniteDimensional ℂ V] {u : V → EReal}
    (hu : IsPlurisubharmonicOn u univ) (c : ℝ) :
    IsPseudoconvex {z : V | u z < (c : EReal)} := by
  let Ω : Set V := {z : V | u z < (c : EReal)}
  have hΩ_open : IsOpen Ω := by
    simpa [Ω] using isOpen_sublevel_of_upperSemicontinuousOn isOpen_univ hu.upperSemicontinuousOn c
  let e : V ≃L[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := (Module.finBasis ℂ V).equivFunL
  rw [← isPseudoconvex_image_continuousLinearEquiv e]
  exact (hasSmoothStrictlyPshExhaustion_of_isPshConvex (e.toHomeomorph.isOpenMap Ω hΩ_open)
    ((isPshConvex_image_continuousLinearEquiv e).2
      (isPshConvex_sublevel_of_isPlurisubharmonicOn hu c))).isPseudoconvex

end SublevelAndComponents

/-! ### Liouville theorem and planar Hopf lemma -/

section LiouvilleAndHopf

private lemma isPlurisubharmonicOn_neg_log_norm_sub (z₀ : ℂ) :
    IsPlurisubharmonicOn (fun z : ℂ ↦ ((-Real.log ‖z - z₀‖ : ℝ) : EReal)) {z : ℂ | z ≠ z₀} := by
  have hsub_ne : ∀ w ∈ {z : ℂ | z ≠ z₀}, w - z₀ ≠ 0 := fun _ hw ↦ sub_ne_zero.2 hw
  exact (isPlurisubharmonicOn_log_ofReal_norm isOpen_ne
    ((differentiable_id.sub_const z₀).differentiableOn.inv hsub_ne)).congr fun w hw ↦ by
    simp only [Pi.inv_apply, id_eq, norm_inv]
    rw [ENNReal.log_ofReal_of_pos (inv_pos.2 (norm_pos_iff.2 (hsub_ne w hw))), Real.log_inv]

private lemma frontier_annulus_subset (z₀ : ℂ) (r R : ℝ) :
    frontier {z : ℂ | r ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ R} ⊆
      {z : ℂ | ‖z - z₀‖ = r ∨ ‖z - z₀‖ = R} := by
  let K : Set ℂ := {z : ℂ | r ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ R}
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
  have hU_sub : {z : ℂ | r < ‖z - z₀‖ ∧ ‖z - z₀‖ < R} ⊆ interior K :=
    interior_maximal (fun _ hz ↦ ⟨hz.1.le, hz.2.le⟩)
      ((isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
        (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const))
  intro z hz; rw [hK_closed.frontier_eq] at hz
  rcases eq_or_lt_of_le hz.1.1 with hr | hr
  · exact Or.inl hr.symm
  · rcases eq_or_lt_of_le hz.1.2 with hR | hR
    · exact Or.inr hR
    · exact (hz.2 (hU_sub ⟨hr, hR⟩)).elim

private lemma le_annulus_log_barrier {u : ℂ → EReal} {z₀ : ℂ} {r R a b : ℝ}
    (hr : 0 < r) (hrR : r < R) (hab : a ≤ b)
    (hu_usc : UpperSemicontinuousOn u {z : ℂ | r ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ R})
    (hu_psh : IsPlurisubharmonicOn u (interior {z : ℂ | r ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ R}))
    (ha : ∀ z : ℂ, ‖z - z₀‖ = r → u z ≤ (a : EReal))
    (hb : ∀ z : ℂ, ‖z - z₀‖ = R → u z ≤ (b : EReal)) :
    ∀ z : ℂ, r ≤ ‖z - z₀‖ → ‖z - z₀‖ ≤ R →
      u z ≤ ((a + ((b - a) / Real.log (R / r)) * Real.log (‖z - z₀‖ / r) : ℝ) : EReal) := by
  let K : Set ℂ := {z : ℂ | r ≤ ‖z - z₀‖ ∧ ‖z - z₀‖ ≤ R}
  have hK_cpt : IsCompact K := (isCompact_closedBall z₀ R).of_isClosed_subset
    ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
    fun z hz ↦ by simpa [mem_closedBall, dist_eq_norm] using hz.2
  have hlogR_pos : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr).2 hrR)
  let α : ℝ := (b - a) / Real.log (R / r)
  let h : ℂ → ℝ := fun z ↦ a + α * Real.log (‖z - z₀‖ / r)
  have hne_K : ∀ z ∈ K, z ≠ z₀ := fun z hz heq ↦ by
    have : ‖z - z₀‖ = 0 := by simp [heq]
    linarith [hz.1]
  have hh_cont : ContinuousOn h K := continuousOn_const.add (continuousOn_const.mul
    ((((continuous_id.sub continuous_const).norm.div_const r).continuousOn).log fun z hz ↦
      (div_pos (norm_pos_iff.2 (sub_ne_zero.2 (hne_K z hz))) hr).ne'))
  let w : ℂ → EReal := fun z ↦ u z + ((-h z : ℝ) : EReal)
  have hneg_h_psh : IsPlurisubharmonicOn (fun z : ℂ ↦ ((-h z : ℝ) : EReal)) {z : ℂ | z ≠ z₀} :=
    ((isPlurisubharmonicOn_coe_const (-a + α * Real.log r) {z : ℂ | z ≠ z₀}).add
      ((isPlurisubharmonicOn_neg_log_norm_sub z₀).const_mul
        (div_nonneg (sub_nonneg.2 hab) hlogR_pos.le))).congr fun z hz ↦ by
      have hpos : 0 < ‖z - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
      dsimp only [Pi.add_apply, h]
      rw [← EReal.coe_mul, ← EReal.coe_add, Real.log_div hpos.ne' hr.ne']; congr 1; ring
  have hw_psh : IsPlurisubharmonicOn w (interior K) :=
    hu_psh.add (hneg_h_psh.mono fun z hz ↦ hne_K z (interior_subset hz))
  obtain ⟨z_star, hz_fr, hz_max⟩ := hw_psh.exists_mem_frontier_forall_le hK_cpt
    ⟨z₀ + (r : ℂ), by simp [K, abs_of_pos hr, hrR.le]⟩
    (upperSemicontinuousOn_add_coe hu_usc hh_cont.neg)
  have hw_star : w z_star ≤ 0 := by
    rcases frontier_annulus_subset z₀ r R hz_fr with hnorm | hnorm
    · have hh_eq : h z_star = a := by simp [h, hnorm, div_self hr.ne']
      dsimp only [w]; rw [hh_eq]; exact add_neg_coe_le_zero (ha z_star hnorm)
    · have hh_eq : h z_star = b := by
        dsimp only [h, α]; rw [hnorm, div_mul_cancel₀ _ hlogR_pos.ne']; ring
      dsimp only [w]; rw [hh_eq]; exact add_neg_coe_le_zero (hb z_star hnorm)
  exact fun z hzr hzR ↦ le_of_add_neg_coe_le_zero ((hz_max z ⟨hzr, hzR⟩).trans hw_star)

/-- **Liouville theorem for plurisubharmonic functions on `ℂ`.** Every bounded-above
plurisubharmonic function on `univ : Set ℂ` is constant. -/
theorem IsPlurisubharmonicOn.eq_const_of_bddAbove_complex {u : ℂ → EReal}
    (hu : IsPlurisubharmonicOn u univ) {M : ℝ} (hM : ∀ z : ℂ, u z ≤ (M : EReal)) :
    ∀ z w : ℂ, u z = u w := by
  suffices hle : ∀ z₀ z₁ : ℂ, u z₁ ≤ u z₀ from fun z w ↦ le_antisymm (hle w z) (hle z w)
  intro z₀ z₁; by_contra! hlt
  obtain ⟨q₁, hzq₁, hq₁z⟩ := EReal.exists_rat_btwn_of_lt hlt
  obtain ⟨q₂, hq₁q₂, hq₂z⟩ := EReal.exists_rat_btwn_of_lt hq₁z
  let A : ℝ := (q₁ : ℝ); let B : ℝ := (q₂ : ℝ)
  have hAB : A < B := Rat.cast_lt.2 (by exact_mod_cast hq₁q₂)
  have hu₀A : u z₀ < (A : EReal) := by exact_mod_cast hzq₁
  have hBu₁ : (B : EReal) < u z₁ := by exact_mod_cast hq₂z
  have hAM : A ≤ M := by linarith [EReal.coe_lt_coe_iff.1 (hBu₁.trans_le (hM z₁))]
  have husc₀ := hu.upperSemicontinuousOn z₀ (mem_univ z₀) (A : EReal) hu₀A
  rw [nhdsWithin_univ] at husc₀
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := Metric.eventually_nhds_iff.1 husc₀
  let r₀ : ℝ := ‖z₁ - z₀‖
  have hr₀_pos : 0 < r₀ := norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ hlt.ne (congrArg u h).symm)
  let r : ℝ := min (δ / 2) (r₀ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (half_pos hr₀_pos)
  have hr_lt_r₀ : r < r₀ := (min_le_right _ _).trans_lt (half_lt_self hr₀_pos)
  let c₀ : ℝ := Real.log (r₀ / r)
  have hc₀_pos : 0 < c₀ := Real.log_pos ((one_lt_div hr_pos).2 hr_lt_r₀)
  let L : ℝ := Max.max (c₀ + 1) ((M - A) * c₀ / (B - A) + 1)
  have hL_gt_c₀ : c₀ < L := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  let R : ℝ := r * Real.exp L
  have hR_div : R / r = Real.exp L := mul_div_cancel_left₀ (Real.exp L) hr_pos.ne'
  have hr₀_lt_R : r₀ < R := (div_lt_div_iff_of_pos_right hr_pos).1
    (by rw [hR_div, ← Real.exp_log (div_pos hr₀_pos hr_pos)]; exact Real.exp_lt_exp.2 hL_gt_c₀)
  have hu₁_le := le_annulus_log_barrier hr_pos (hr_lt_r₀.trans hr₀_lt_R) hAM
    (hu.upperSemicontinuousOn.mono (subset_univ _)) (hu.mono (subset_univ _))
    (fun z hnorm ↦ (hδ_lt (by
      rw [dist_eq_norm, hnorm]; exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos))).le)
    (fun z _ ↦ hM z) z₁ hr_lt_r₀.le hr₀_lt_R.le
  have hh₁_lt : A + ((M - A) / Real.log (R / r)) * Real.log (‖z₁ - z₀‖ / r) < B := by
    rw [hR_div, Real.log_exp]
    have hmul : (M - A) * c₀ < L * (B - A) :=
      (div_lt_iff₀ (sub_pos.2 hAB)).1 (lt_of_lt_of_le (by linarith) (le_max_right _ _))
    have hdiv : (M - A) / L * c₀ < B - A := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (hc₀_pos.trans hL_gt_c₀)]; linarith
    dsimp only [c₀, r₀] at hdiv ⊢; linarith
  exact (hBu₁.trans_le hu₁_le).not_ge (EReal.coe_le_coe_iff.2 hh₁_lt.le)

/-- **Liouville theorem for plurisubharmonic functions on an arbitrary complex normed space `V`.**
Every bounded-above plurisubharmonic function on `univ : Set V` is constant. -/
theorem IsPlurisubharmonicOn.eq_const_of_bddAbove_univ {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] {u : V → EReal} (hu : IsPlurisubharmonicOn u univ) {M : ℝ}
    (hM : ∀ z : V, u z ≤ (M : EReal)) :
    ∀ z w : V, u z = u w := fun z w ↦ by
  let L : ℂ →L[ℂ] V := (ContinuousLinearMap.id ℂ ℂ).smulRight (w - z)
  have hg : IsPlurisubharmonicOn (fun ζ : ℂ ↦ u (L ζ + z)) univ := by
    simpa using hu.comp_continuousLinearMap_add_const L z
  simpa [L] using hg.eq_const_of_bddAbove_complex (M := M) (fun ζ ↦ hM (L ζ + z)) 0 1

/-- **Planar Hopf lemma on the closed unit disc.** If `v : ℂ → ℝ` is continuous on
`closedBall (0 : ℂ) 1`, plurisubharmonic on `ball (0 : ℂ) 1`, and satisfies `v z < M` on
`ball (0 : ℂ) 1`, then there exists `c > 0` such that `v z ≤ M - c * (1 - ‖z‖)` for all
`z ∈ closedBall (0 : ℂ) 1`. -/
theorem IsPlurisubharmonicOn.exists_pos_le_sub_mul_one_sub_norm_of_lt_on_ball {v : ℂ → ℝ}
    (hv_cont : ContinuousOn v (closedBall 0 1))
    (hv_psh : IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) (ball 0 1))
    {M : ℝ} (hv_lt : ∀ z ∈ ball (0 : ℂ) 1, v z < M) :
    ∃ c : ℝ, 0 < c ∧ ∀ z ∈ closedBall (0 : ℂ) 1, v z ≤ M - c * (1 - ‖z‖) := by
  have hv_le_M : ∀ z ∈ closedBall (0 : ℂ) 1, v z ≤ M := fun z hz ↦ by
    have hne : (𝓝[ball (0 : ℂ) 1] z).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (by rwa [closure_ball (0 : ℂ) one_ne_zero])
    exact le_of_tendsto
      ((hv_cont z hz).tendsto.mono_left (nhdsWithin_mono z ball_subset_closedBall))
      (eventually_nhdsWithin_of_forall fun w hw ↦ (hv_lt w hw).le)
  have hcb_half_sub : closedBall (0 : ℂ) (1 / 2) ⊆ ball (0 : ℂ) 1 :=
    closedBall_subset_ball (by norm_num)
  obtain ⟨z₀, hz₀_mem, hz₀_max⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_isMaxOn
    (nonempty_closedBall.2 (by norm_num)) (hv_cont.mono (hcb_half_sub.trans ball_subset_closedBall))
  let δ : ℝ := M - v z₀
  have hδ_pos : 0 < δ := sub_pos.2 (hv_lt z₀ (hcb_half_sub hz₀_mem))
  have hv_inner : ∀ z ∈ closedBall (0 : ℂ) (1 / 2), v z ≤ M - δ := fun z hz ↦ by
    have := isMaxOn_iff.1 hz₀_max z hz; dsimp only [δ]; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hδ_le_α : δ ≤ δ / Real.log 2 := (le_div_iff₀ hlog2_pos).2 (by
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
  have hK_sub_cb : {z : ℂ | (1 / 2 : ℝ) ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ 1} ⊆ closedBall (0 : ℂ) 1 :=
    fun z hz ↦ by simpa [mem_closedBall_zero_iff] using hz.2
  have hbarr := le_annulus_log_barrier (z₀ := (0 : ℂ)) (r := 1 / 2) (R := 1) (a := M - δ) (b := M)
    (by norm_num) (by norm_num) (by linarith)
    ((EReal.continuous_coe_iff.2 continuous_id).comp_continuousOn
      (hv_cont.mono hK_sub_cb)).upperSemicontinuousOn
    (hv_psh.mono ((interior_mono hK_sub_cb).trans_eq (interior_closedBall 0 one_ne_zero)))
    (fun z hz ↦ EReal.coe_le_coe_iff.2 (hv_inner z (by rw [sub_zero] at hz; simp [hz])))
    (fun z hz ↦ EReal.coe_le_coe_iff.2 (hv_le_M z (by rw [sub_zero] at hz; simp [hz])))
  refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
  have hnorm_le : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
  by_cases hhalf : ‖z‖ ≤ 1 / 2
  · nlinarith [hv_inner z (mem_closedBall_zero_iff.2 hhalf), norm_nonneg z]
  · push Not at hhalf
    have h1 := EReal.coe_le_coe_iff.1 (hbarr z (by simpa using hhalf.le) (by simpa using hnorm_le))
    dsimp only [Function.comp_apply, id_eq] at h1
    have hlog_eq : Real.log (‖z - 0‖ / (1 / 2)) = Real.log ‖z‖ + Real.log 2 := by
      rw [sub_zero, show ‖z‖ / (1 / 2) = ‖z‖ * 2 by ring, Real.log_mul (by linarith) two_ne_zero]
    let α : ℝ := δ / Real.log 2
    rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num, hlog_eq,
      show (M - δ) + (M - (M - δ)) / Real.log 2 * (Real.log ‖z‖ + Real.log 2) =
        M + α * Real.log ‖z‖ by dsimp [α]; field_simp [hlog2_pos.ne']; ring] at h1
    have hmul : α * Real.log ‖z‖ ≤ α * (‖z‖ - 1) := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < ‖z‖)) (div_nonneg hδ_pos.le hlog2_pos.le)
    have hmul2 : δ * (1 - ‖z‖) ≤ α * (1 - ‖z‖) :=
      mul_le_mul_of_nonneg_right hδ_le_α (sub_nonneg.2 hnorm_le)
    linarith only [h1, hmul, hmul2]

/-- **Outer-annulus growth from the planar Hopf lemma for `C¹` functions.** If `v : ℂ → ℝ` is `C¹`
on an open neighborhood `U` of `closedBall (0 : ℂ) 1`, plurisubharmonic on `ball (0 : ℂ) 1`, equal
to `M` on `sphere (0 : ℂ) 1`, and strictly less than `M` on `ball (0 : ℂ) 1`, then there exists
`δ > 0` such that `M < v z` whenever `1 < ‖z‖ < 1 + δ`. -/
theorem IsPlurisubharmonicOn.exists_gt_on_outer_annulus_of_contDiffOn_one {v : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hcb : closedBall (0 : ℂ) 1 ⊆ U) (hv_c1 : ContDiffOn ℝ 1 v U)
    (hv_psh : IsPlurisubharmonicOn (fun z ↦ (v z : EReal)) (ball 0 1))
    {M : ℝ} (hv_sph : ∀ z ∈ sphere (0 : ℂ) 1, v z = M)
    (hv_lt : ∀ z ∈ ball (0 : ℂ) 1, v z < M) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < 1 + δ → M < v z := by
  obtain ⟨c, hc_pos, hc_le⟩ :=
    hv_psh.exists_pos_le_sub_mul_one_sub_norm_of_lt_on_ball (hv_c1.continuousOn.mono hcb) hv_lt
  have hderiv_ge : ∀ ζ ∈ sphere (0 : ℂ) 1, c ≤ fderiv ℝ v ζ ζ := fun ζ hζ ↦ by
    let g : ℝ → ℝ := fun t ↦ v (t • ζ)
    have hsm : HasDerivAt (fun t : ℝ ↦ t • ζ) ζ 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const ζ
    have hfv : HasFDerivAt v (fderiv ℝ v ((1 : ℝ) • ζ)) ((1 : ℝ) • ζ) := by
      rw [one_smul]; exact ((hv_c1.differentiableOn one_ne_zero).differentiableAt
        (hU.mem_nhds (hcb (sphere_subset_closedBall hζ)))).hasFDerivAt
    have hg1 : HasDerivAt g (fderiv ℝ v ζ ζ) 1 := by
      have hcomp := hfv.comp_hasDerivAt 1 hsm; rwa [one_smul] at hcomp
    have htend : Tendsto (slope g 1) (𝓝[<] (1 : ℝ)) (𝓝 (fderiv ℝ v ζ ζ)) :=
      hg1.tendsto_slope.mono_left (nhdsWithin_mono 1 fun _ ht ↦ ne_of_lt ht)
    refine ge_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ⟨ht0, ht1⟩
    have hnorm_t : ‖t • ζ‖ = t := by
      rw [norm_smul, Real.norm_of_nonneg ht0.le, mem_sphere_zero_iff_norm.1 hζ, mul_one]
    have hgt : g t ≤ M - c * (1 - t) := by
      have h1 := hc_le (t • ζ) (mem_closedBall_zero_iff.2 (hnorm_t.le.trans ht1.le))
      rwa [hnorm_t] at h1
    rw [slope_def_field, show g 1 = M by simpa [g] using hv_sph ζ hζ,
      le_div_iff_of_neg (sub_neg.2 ht1)]
    nlinarith
  let W : Set (ℂ × ℝ) := {p : ℂ × ℝ | p.2 • p.1 ∈ U}
  let D : ℂ × ℝ → ℝ := fun p ↦ fderiv ℝ v (p.2 • p.1) p.1
  have hV_open : IsOpen (W ∩ D ⁻¹' Ioi (c / 2)) :=
    (((hv_c1.continuousOn_fderiv_of_isOpen hU le_rfl).comp
      (continuous_snd.smul continuous_fst).continuousOn fun _ hp ↦ hp).clm_apply
      continuousOn_fst).isOpen_inter_preimage
      (hU.preimage (continuous_snd.smul continuous_fst)) isOpen_Ioi
  obtain ⟨U₁, U₂, _, hU₂_open, hsph_U₁, h1_U₂, hU₁U₂⟩ :=
    generalized_tube_lemma (isCompact_sphere (0 : ℂ) 1) (isCompact_singleton (x := (1 : ℝ)))
      hV_open (by
        rintro ⟨ζ, t⟩ ⟨hζ, ht⟩; dsimp only at hζ ht; rw [mem_singleton_iff.1 ht]
        refine ⟨by simpa [W] using hcb (sphere_subset_closedBall hζ), ?_⟩
        change c / 2 < fderiv ℝ v ((1 : ℝ) • ζ) ζ; rw [one_smul]; linarith [hderiv_ge ζ hζ])
  obtain ⟨δ, hδ_pos, hball_U₂⟩ := Metric.isOpen_iff.1 hU₂_open 1 (h1_U₂ rfl)
  refine ⟨δ, hδ_pos, fun z hz_gt hz_lt ↦ ?_⟩
  let r : ℝ := ‖z‖; have hr_pos : 0 < r := zero_lt_one.trans hz_gt
  let ζ : ℂ := (r⁻¹ : ℝ) • z
  have hζ_sph : ζ ∈ sphere (0 : ℂ) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr_pos.le),
      inv_mul_cancel₀ hr_pos.ne']
  have hmem_V : ∀ t ∈ Icc (1 : ℝ) r, (ζ, t) ∈ W ∩ D ⁻¹' Ioi (c / 2) := fun t ⟨ht1, htr⟩ ↦
    hU₁U₂ ⟨hsph_U₁ hζ_sph, hball_U₂ (by
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 ht1)]; linarith)⟩
  let g : ℝ → ℝ := fun t ↦ v (t • ζ)
  have hg_deriv : ∀ t ∈ Icc (1 : ℝ) r, HasDerivAt g (fderiv ℝ v (t • ζ) ζ) t := fun t ht ↦
    (((hv_c1.differentiableOn one_ne_zero).differentiableAt
      (hU.mem_nhds (hmem_V t ht).1)).hasFDerivAt).comp_hasDerivAt t
      (by simpa using (hasDerivAt_id t).smul_const ζ)
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ fderiv ℝ v (t • ζ) ζ)
    hz_gt (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hg_deriv t (Ioo_subset_Icc_self ht))
  have hpos_d : c / 2 < fderiv ℝ v (t₀ • ζ) ζ := (hmem_V t₀ (Ioo_subset_Icc_self ht₀_mem)).2
  rw [show g r = v z by dsimp only [g, ζ]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul],
    show g 1 = M by simpa [g] using hv_sph ζ hζ_sph] at ht₀_eq
  have hsub_pos : 0 < v z - M := (div_pos_iff_of_pos_right (sub_pos.2 hz_gt)).1
    ((half_pos hc_pos).trans (hpos_d.trans_eq ht₀_eq))
  linarith only [hsub_pos]

end LiouvilleAndHopf

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Sharpness witness for the Liouville theorem.** The function `z ↦ ((‖z‖ ^ 2 : ℝ) : EReal)` is
plurisubharmonic on all of `ℂ` and nonconstant, showing that the global upper-bound hypothesis
cannot be dropped in `Complex.IsPlurisubharmonicOn.eq_const_of_bddAbove_complex`. -/
theorem exists_isPlurisubharmonicOn_univ_not_const :
    ∃ u : ℂ → EReal, IsPlurisubharmonicOn u univ ∧ ∃ z w : ℂ, u z ≠ u w := by
  refine ⟨fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : EReal), ?_, 0, 1, ?_⟩
  · exact (isPlurisubharmonicOn_norm_rpow isOpen_univ differentiableOn_id two_pos).congr
      fun z _ ↦ by simp
  · intro h
    simp at h

end Witnesses

end Complex
