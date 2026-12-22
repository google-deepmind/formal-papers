module

public import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
public import PaperLib.Analysis.Complex.UnivalentDistortion.KoebeRadius
public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Bi-Univalent Functions, Inverse Taylor Coefficients, and the Mocanu Combination Operator

Develops four components of geometric function theory on `Metric.ball (0 : ℂ) 1`:
(1) Cauchy and Schwarz Taylor-coefficient bounds and second-order composition/subordination
formulas (`Complex.norm_taylorCoeffZero_le_of_norm_le`,
`Complex.taylorCoeffZero_comp_zero_one_two`);
(2) inverse Taylor coefficients up to order `4` (`b₂ = -a₂`, `b₃ = 2a₂² - a₃`,
`b₄ = -(5a₂³ - 5a₂ a₃ + a₄)`) with Koebe in-radius and `B(0, 1/4)` inverse series for
`Complex.IsSchlicht`; (3) the bi-univalent class $\Sigma$ (`Complex.IsBiUnivalent`), canonical
inverse `Complex.biUnivalentInv`, Möbius membership, and non-membership of `Complex.koebeFun`;
and (4) Mocanu's operator `Complex.mocanuOp`, holomorphy on `Complex.IsSchlicht`, Maclaurin
coefficients up to order `2`, and closed-form evaluation on `w ↦ w / (1 - c * w)`.

## Main declarations

- `Complex.norm_taylorCoeffZero_le_of_norm_le`, `Complex.IsSchwarzMap.norm_taylorCoeffZero_le_one`,
  `Complex.taylorCoeffZero_comp_zero_one_two`,
  `Complex.IsSubordinate.exists_isSchwarzMap_taylorCoeffZero`
- `Complex.IsNormalizedAnalytic.taylorCoeffZero_localInv_two`,
  `Complex.IsNormalizedAnalytic.taylorCoeffZero_localInv_three`,
  `Complex.IsNormalizedAnalytic.taylorCoeffZero_localInv_four`,
  `Complex.IsSchlicht.rightInvOn_invFunOn_ball_koebeRadius`,
  `Complex.IsSchlicht.hasSum_invFunOn_ball_quarter`
- `Complex.IsBiUnivalent`, `Complex.biUnivalentInv`,
  `Complex.IsBiUnivalent.isBiUnivalent_biUnivalentInv`,
  `Complex.IsBiUnivalent.taylorCoeffZero_biUnivalentInv_four`,
  `Complex.isBiUnivalent_div_one_sub_mul`, `Complex.not_isBiUnivalent_koebeFun`
- `Complex.mocanuOp`, `Complex.IsSchlicht.differentiableOn_mocanuOp`,
  `Complex.IsNormalizedAnalytic.taylorCoeffZero_mocanuOp_one`,
  `Complex.IsNormalizedAnalytic.taylorCoeffZero_mocanuOp_two`,
  `Complex.mocanuOp_div_one_sub_mul`

## References

* Şahsene Altınkaya, Sibel Yalçın, *Chebyshev polynomial coefficient bounds for a subclass of
  bi-univalent functions*, arXiv:1605.08224 (2016) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set Topology

namespace Complex

/-! ### Cauchy and Schwarz Taylor bounds and composition formulas -/

section CauchySchwarzComp

/-- **Cauchy Taylor-coefficient bound.** If `f : ℂ → ℂ` is complex differentiable on
`Metric.ball (0 : ℂ) 1` and satisfies `‖f z‖ ≤ M` (`0 ≤ M`) throughout `Metric.ball (0 : ℂ) 1`,
then `‖taylorCoeffZero f n‖ ≤ M` for every `n : ℕ`. -/
theorem norm_taylorCoeffZero_le_of_norm_le {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ M) (n : ℕ) :
    ‖taylorCoeffZero f n‖ ≤ M := by
  rcases hM.eq_or_lt with rfl | hM_pos
  · have hev : f =ᶠ[𝓝 (0 : ℂ)] 0 :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
        fun z hz ↦ norm_le_zero_iff.mp (hbound z hz)
    rw [taylorCoeffZero_def, hev.iteratedDeriv_eq n]; simp
  · have hle_on : ∀ r ∈ Set.Ioo (0 : ℝ) 1, ‖taylorCoeffZero f n‖ * r ^ n ≤ M := fun r hr ↦ by
      have hdc : DiffContOnCl ℂ f (Metric.ball 0 r) :=
        ⟨hf.mono (Metric.ball_subset_ball hr.2.le), by
          rw [closure_ball (0 : ℂ) hr.1.ne']
          exact (hf.mono (Metric.closedBall_subset_ball hr.2)).continuousOn⟩
      have hca := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr.1 hdc
        fun z hz ↦ hbound z
          (Metric.closedBall_subset_ball hr.2 (Metric.sphere_subset_closedBall hz))
      have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have hdiv : ‖taylorCoeffZero f n‖ ≤ M / r ^ n := by
        rw [taylorCoeffZero_def, norm_div, Complex.norm_natCast, div_le_iff₀ hfac_pos]
        exact hca.trans_eq (by ring)
      exact (le_div_iff₀ (pow_pos hr.1 n)).mp hdiv
    have hcont : ContinuousAt (fun r : ℝ ↦ ‖taylorCoeffZero f n‖ * r ^ n) 1 := by fun_prop
    have htend : Tendsto (fun r : ℝ ↦ ‖taylorCoeffZero f n‖ * r ^ n) (𝓝[<] (1 : ℝ))
        (𝓝 (‖taylorCoeffZero f n‖ * (1 : ℝ) ^ n)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hlim := le_of_tendsto htend (Filter.eventually_of_mem (Ioo_mem_nhdsLT one_pos) hle_on)
    simpa [hM_pos.le] using hlim

/-- Every Schwarz map has vanishing zeroth Taylor coefficient at the origin. -/
theorem IsSchwarzMap.taylorCoeffZero_zero {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    taylorCoeffZero ω 0 = 0 := by
  rw [_root_.Complex.taylorCoeffZero_zero, hω.map_zero]

/-- **Schwarz Taylor-coefficient bound.** Every Schwarz map `ω` satisfies
`‖taylorCoeffZero ω n‖ ≤ 1` for every `n : ℕ`. -/
theorem IsSchwarzMap.norm_taylorCoeffZero_le_one {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) (n : ℕ) :
    ‖taylorCoeffZero ω n‖ ≤ 1 :=
  norm_taylorCoeffZero_le_of_norm_le hω.differentiableOn zero_le_one
    (fun _ hz ↦ (mem_ball_zero_iff.mp (hω.mapsTo hz)).le) n

/-- Taylor coefficients at `0` depend only on restriction to `Metric.ball (0 : ℂ) 1`. -/
theorem taylorCoeffZero_congr_ball {f₁ f₂ : ℂ → ℂ} (h : Set.EqOn f₁ f₂ (Metric.ball 0 1))
    (n : ℕ) : taylorCoeffZero f₁ n = taylorCoeffZero f₂ n := by
  have hev : f₁ =ᶠ[𝓝 (0 : ℂ)] f₂ :=
    h.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  rw [taylorCoeffZero_def, taylorCoeffZero_def, hev.iteratedDeriv_eq n]

/-- Second Taylor coefficient at `0`: `taylorCoeffZero f 2 = iteratedDeriv 2 f 0 / 2`. -/
theorem taylorCoeffZero_two (f : ℂ → ℂ) : taylorCoeffZero f 2 = iteratedDeriv 2 f 0 / 2 := by
  rw [taylorCoeffZero_def]; norm_num

/-- Third Taylor coefficient at `0`: `taylorCoeffZero f 3 = iteratedDeriv 3 f 0 / 6`. -/
theorem taylorCoeffZero_three (f : ℂ → ℂ) : taylorCoeffZero f 3 = iteratedDeriv 3 f 0 / 6 := by
  rw [taylorCoeffZero_def]; norm_num

/-- Fourth Taylor coefficient at `0`: `taylorCoeffZero f 4 = iteratedDeriv 4 f 0 / 24`. -/
theorem taylorCoeffZero_four (f : ℂ → ℂ) : taylorCoeffZero f 4 = iteratedDeriv 4 f 0 / 24 := by
  rw [taylorCoeffZero_def]; norm_num

/-- Second-order Taylor coefficients of a composition `G ∘ ω` where `G` is holomorphic on
`Metric.ball (0 : ℂ) 1` and `ω` is a Schwarz map. -/
theorem taylorCoeffZero_comp_zero_one_two {G ω : ℂ → ℂ}
    (hG : DifferentiableOn ℂ G (Metric.ball 0 1)) (hω : IsSchwarzMap ω) :
    taylorCoeffZero (G ∘ ω) 0 = G 0 ∧
      taylorCoeffZero (G ∘ ω) 1 = taylorCoeffZero G 1 * taylorCoeffZero ω 1 ∧
      taylorCoeffZero (G ∘ ω) 2 =
        taylorCoeffZero G 1 * taylorCoeffZero ω 2 +
          taylorCoeffZero G 2 * (taylorCoeffZero ω 1) ^ 2 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hG1 := hG.deriv isOpen_ball
  have hω1 := hω.differentiableOn.deriv isOpen_ball
  have hd : ∀ {F : ℂ → ℂ}, DifferentiableOn ℂ F (Metric.ball 0 1) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt F (deriv F z) z :=
    fun hF _ hz ↦ (hF.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hdu_ev : deriv (G ∘ ω) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ deriv G (ω z) * deriv ω z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    exact ((hd hG _ (hω.mapsTo hz)).comp z (hd hω.differentiableOn z hz)).deriv
  have hc0 : taylorCoeffZero (G ∘ ω) 0 = G 0 := by
    rw [_root_.Complex.taylorCoeffZero_zero, Function.comp_apply, hω.map_zero]
  have hc1 : taylorCoeffZero (G ∘ ω) 1 = taylorCoeffZero G 1 * taylorCoeffZero ω 1 := by
    have h1 := hdu_ev.self_of_nhds
    dsimp only at h1
    rw [_root_.Complex.taylorCoeffZero_one, _root_.Complex.taylorCoeffZero_one,
      _root_.Complex.taylorCoeffZero_one, h1, hω.map_zero]
  have hc2 : taylorCoeffZero (G ∘ ω) 2 =
      taylorCoeffZero G 1 * taylorCoeffZero ω 2 +
        taylorCoeffZero G 2 * (taylorCoeffZero ω 1) ^ 2 := by
    have hG2 : HasDerivAt (deriv G) (deriv (deriv G) 0) (ω 0) := by
      rw [hω.map_zero]; exact hd hG1 0 h0
    have hω2 : HasDerivAt (deriv ω) (deriv (deriv ω) 0) 0 := hd hω1 0 h0
    have hEq := hdu_ev.deriv_eq.trans ((hG2.comp 0 (hd hω.differentiableOn 0 h0)).mul hω2).deriv
    dsimp only [Function.comp_apply] at hEq
    rw [hω.map_zero] at hEq
    rw [taylorCoeffZero_two, taylorCoeffZero_two, taylorCoeffZero_two,
      _root_.Complex.taylorCoeffZero_one, _root_.Complex.taylorCoeffZero_one,
      iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_succ, iteratedDeriv_one, hEq]
    ring
  exact ⟨hc0, hc1, hc2⟩

/-- **Subordination Taylor-coefficient identities.** If `IsSubordinate F G` and `G` is holomorphic
on `Metric.ball (0 : ℂ) 1`, there exists a Schwarz map `ω` witnessing `F = G ∘ ω` on
`Metric.ball (0 : ℂ) 1` and expressing `taylorCoeffZero F k` (`k = 0, 1, 2`) in terms of `G` and
`ω`. -/
theorem IsSubordinate.exists_isSchwarzMap_taylorCoeffZero {F G : ℂ → ℂ}
    (hsub : IsSubordinate F G) (hG : DifferentiableOn ℂ G (Metric.ball 0 1)) :
    ∃ ω : ℂ → ℂ, IsSchwarzMap ω ∧ Set.EqOn F (G ∘ ω) (Metric.ball 0 1) ∧
      taylorCoeffZero F 0 = G 0 ∧
      taylorCoeffZero F 1 = taylorCoeffZero G 1 * taylorCoeffZero ω 1 ∧
      taylorCoeffZero F 2 =
        taylorCoeffZero G 1 * taylorCoeffZero ω 2 +
          taylorCoeffZero G 2 * (taylorCoeffZero ω 1) ^ 2 := by
  obtain ⟨ω, hω, heq⟩ := isSubordinate_iff.mp hsub
  obtain ⟨hc0, hc1, hc2⟩ := taylorCoeffZero_comp_zero_one_two hG hω
  exact ⟨ω, hω, heq,
    (taylorCoeffZero_congr_ball heq 0).trans hc0,
    (taylorCoeffZero_congr_ball heq 1).trans hc1,
    (taylorCoeffZero_congr_ball heq 2).trans hc2⟩

end CauchySchwarzComp

/-! ### Local inverse Taylor coefficients up to order 4 and Koebe inverse series -/

section LocalInverseTaylor

/-- Every function in `Complex.IsNormalizedAnalytic` has `taylorCoeffZero f 0 = 0`. -/
theorem IsNormalizedAnalytic.taylorCoeffZero_eq_zero {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    taylorCoeffZero f 0 = 0 := by
  rw [_root_.Complex.taylorCoeffZero_zero, hf.map_zero]

/-- Every function in `Complex.IsNormalizedAnalytic` has `taylorCoeffZero f 1 = 1`. -/
theorem IsNormalizedAnalytic.taylorCoeffZero_eq_one {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    taylorCoeffZero f 1 = 1 := by
  rw [_root_.Complex.taylorCoeffZero_one, hf.deriv_zero]

/-- Every local holomorphic inverse `g` at `0` of `f ∈ Complex.IsNormalizedAnalytic` satisfies
`taylorCoeffZero g 0 = 0`. -/
theorem IsNormalizedAnalytic.taylorCoeffZero_localInv_zero {f g : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hg : IsLocalInverseAtZero f g) :
    taylorCoeffZero g 0 = 0 := by
  have heq := hf.eq_eventuallyEq_of_isLocalInverseAtZero hg hf.localInvZero_spec
  rw [_root_.Complex.taylorCoeffZero_zero, heq.self_of_nhds,
    (isLocalInverseAtZero_iff.mp hf.localInvZero_spec).2.1]

/-- Every local holomorphic inverse `g` at `0` of `f ∈ Complex.IsNormalizedAnalytic` satisfies
`taylorCoeffZero g 1 = 1`. -/
theorem IsNormalizedAnalytic.taylorCoeffZero_localInv_one {f g : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hg : IsLocalInverseAtZero f g) :
    taylorCoeffZero g 1 = 1 := by
  rw [_root_.Complex.taylorCoeffZero_one, hf.deriv_localInv_zero hg]

/-- Every local holomorphic inverse `g` at `0` of `f ∈ Complex.IsNormalizedAnalytic` satisfies
`taylorCoeffZero g 2 = -taylorCoeffZero f 2`. -/
theorem IsNormalizedAnalytic.taylorCoeffZero_localInv_two {f g : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hg : IsLocalInverseAtZero f g) :
    taylorCoeffZero g 2 = -taylorCoeffZero f 2 := by
  rw [taylorCoeffZero_two, taylorCoeffZero_two, hf.iteratedDeriv_two_localInv_zero_div_two hg]

/-- Every local holomorphic inverse `g` at `0` of `f ∈ Complex.IsNormalizedAnalytic` satisfies
`taylorCoeffZero g 3 = 2 * taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3`. -/
theorem IsNormalizedAnalytic.taylorCoeffZero_localInv_three {f g : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hg : IsLocalInverseAtZero f g) :
    taylorCoeffZero g 3 = 2 * taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 := by
  rw [taylorCoeffZero_three, taylorCoeffZero_two, taylorCoeffZero_three,
    hf.iteratedDeriv_three_localInv_zero_div_six hg]

private lemma analyticAt_zero_of_isLocalInverseAtZero {f g : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hg : IsLocalInverseAtZero f g) : AnalyticAt ℂ g 0 := by
  have hf_an : AnalyticAt ℂ f 0 :=
    hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hd : deriv f 0 ≠ 0 := by rw [hf.deriv_zero]; exact one_ne_zero
  let g₀ := hf_an.hasStrictDerivAt.localInverse f (deriv f 0) 0 hd
  have hg₀_an : AnalyticAt ℂ g₀ 0 := by
    have h := hf_an.analyticAt_localInverse hd
    rwa [hf.map_zero] at h
  have hg₀_inv : IsLocalInverseAtZero f g₀ := by
    refine isLocalInverseAtZero_iff.mpr ⟨hg₀_an.differentiableAt, ?_, ?_⟩
    · simpa [g₀, HasStrictDerivAt.localInverse, hf.map_zero] using
        HasStrictFDerivAt.localInverse_apply_image
          (hf_an.hasStrictDerivAt.hasStrictFDerivAt_equiv hd)
    · have h := hf_an.hasStrictDerivAt.eventually_right_inverse hd
      rwa [hf.map_zero] at h
  exact hg₀_an.congr (hf.eq_eventuallyEq_of_isLocalInverseAtZero hg₀_inv hg)

/-- Fourth-order inverse Taylor coefficient formula: for every `f ∈ Complex.IsNormalizedAnalytic`
and every local holomorphic inverse `g` of `f` at `0`,
`b₄ = -(5 a₂^3 - 5 a₂ a₃ + a₄)`. -/
theorem IsNormalizedAnalytic.taylorCoeffZero_localInv_four {f g : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (hg : IsLocalInverseAtZero f g) :
    taylorCoeffZero g 4 =
      -(5 * taylorCoeffZero f 2 ^ 3 - 5 * taylorCoeffZero f 2 * taylorCoeffZero f 3 +
        taylorCoeffZero f 4) := by
  have hf_an : AnalyticAt ℂ f 0 :=
    hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hg_an : AnalyticAt ℂ g 0 := analyticAt_zero_of_isLocalInverseAtZero hf hg
  have hg0 : g 0 = 0 := (isLocalInverseAtZero_iff.mp hg).2.1
  have hcomp_ev : (f ∘ g) =ᶠ[𝓝 (0 : ℂ)] id := (isLocalInverseAtZero_iff.mp hg).2.2
  let f₁ := deriv f; let f₂ := deriv f₁; let f₃ := deriv f₂; let f₄ := deriv f₃
  let g₁ := deriv g; let g₂ := deriv g₁; let g₃ := deriv g₂; let g₄ := deriv g₃
  have hf1_an := hf_an.deriv; have hf2_an := hf1_an.deriv; have hf3_an := hf2_an.deriv
  have hg1_an := hg_an.deriv; have hg2_an := hg1_an.deriv; have hg3_an := hg2_an.deriv
  have hf_ev : ∀ᶠ z in 𝓝 (0 : ℂ),
      AnalyticAt ℂ f z ∧ AnalyticAt ℂ f₁ z ∧ AnalyticAt ℂ f₂ z ∧ AnalyticAt ℂ f₃ z :=
    hf_an.eventually_analyticAt.and (hf1_an.eventually_analyticAt.and
      (hf2_an.eventually_analyticAt.and hf3_an.eventually_analyticAt))
  have hg_ev : ∀ᶠ w in 𝓝 (0 : ℂ),
      AnalyticAt ℂ g w ∧ AnalyticAt ℂ g₁ w ∧ AnalyticAt ℂ g₂ w ∧ AnalyticAt ℂ g₃ w :=
    hg_an.eventually_analyticAt.and (hg1_an.eventually_analyticAt.and
      (hg2_an.eventually_analyticAt.and hg3_an.eventually_analyticAt))
  have hgt : Tendsto g (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa [hg0] using hg_an.continuousAt.tendsto
  have hfg_ev : ∀ᶠ w in 𝓝 (0 : ℂ),
      AnalyticAt ℂ f (g w) ∧ AnalyticAt ℂ f₁ (g w) ∧ AnalyticAt ℂ f₂ (g w) ∧
        AnalyticAt ℂ f₃ (g w) :=
    hgt.eventually hf_ev
  have hd1_ev : (fun w ↦ f₁ (g w) * g₁ w) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 1 := by
    filter_upwards [hfg_ev, hg_ev, hcomp_ev.eventuallyEq_nhds] with w hfw hgw hev
    exact ((hfw.1.differentiableAt.hasDerivAt.comp w
      hgw.1.differentiableAt.hasDerivAt).deriv.symm).trans (hev.deriv_eq.trans (deriv_id w))
  have hd2_ev : (fun w ↦ f₂ (g w) * g₁ w ^ 2 + f₁ (g w) * g₂ w) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 0 := by
    filter_upwards [hfg_ev, hg_ev, hd1_ev.eventuallyEq_nhds] with w hfw hgw hev
    have hL : HasDerivAt (fun x ↦ f₁ (g x) * g₁ x) (f₂ (g w) * g₁ w ^ 2 + f₁ (g w) * g₂ w) w :=
      ((hfw.2.1.differentiableAt.hasDerivAt.comp w
        hgw.1.differentiableAt.hasDerivAt).fun_mul hgw.2.1.differentiableAt.hasDerivAt).congr_deriv
        (by dsimp only [Function.comp_apply, f₂, g₁, g₂]; ring)
    exact hL.deriv.symm.trans (hev.deriv_eq.trans (deriv_const w (1 : ℂ)))
  have hd3_ev : (fun w ↦ f₃ (g w) * g₁ w ^ 3 + 3 * f₂ (g w) * g₁ w * g₂ w + f₁ (g w) * g₃ w)
      =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 0 := by
    filter_upwards [hfg_ev, hg_ev, hd2_ev.eventuallyEq_nhds] with w hfw hgw hev
    have ht1 := (hfw.2.2.1.differentiableAt.hasDerivAt.comp w
      hgw.1.differentiableAt.hasDerivAt).fun_mul (hgw.2.1.differentiableAt.hasDerivAt.fun_pow 2)
    have ht2 := (hfw.2.1.differentiableAt.hasDerivAt.comp w
      hgw.1.differentiableAt.hasDerivAt).fun_mul hgw.2.2.1.differentiableAt.hasDerivAt
    have hL : HasDerivAt (fun x ↦ f₂ (g x) * g₁ x ^ 2 + f₁ (g x) * g₂ x)
        (f₃ (g w) * g₁ w ^ 3 + 3 * f₂ (g w) * g₁ w * g₂ w + f₁ (g w) * g₃ w) w :=
      (ht1.fun_add ht2).congr_deriv
        (by dsimp only [Function.comp_apply, f₂, f₃, g₁, g₂, g₃]; simp only [Nat.cast_ofNat]; ring)
    exact hL.deriv.symm.trans (hev.deriv_eq.trans (deriv_const w (0 : ℂ)))
  have hd4 : f₄ 0 * g₁ 0 ^ 4 + 6 * f₃ 0 * g₁ 0 ^ 2 * g₂ 0 + 3 * f₂ 0 * g₂ 0 ^ 2 +
      4 * f₂ 0 * g₁ 0 * g₃ 0 + f₁ 0 * g₄ 0 = 0 := by
    have ht1 := ((hg0.symm ▸ hf3_an.differentiableAt.hasDerivAt).comp 0
      hg_an.differentiableAt.hasDerivAt).fun_mul (hg1_an.differentiableAt.hasDerivAt.fun_pow 3)
    have ht2 := ((((hg0.symm ▸ hf2_an.differentiableAt.hasDerivAt).comp 0
      hg_an.differentiableAt.hasDerivAt).const_mul (3 : ℂ)).fun_mul
      hg1_an.differentiableAt.hasDerivAt).fun_mul hg2_an.differentiableAt.hasDerivAt
    have ht3 := ((hg0.symm ▸ hf1_an.differentiableAt.hasDerivAt).comp 0
      hg_an.differentiableAt.hasDerivAt).fun_mul hg3_an.differentiableAt.hasDerivAt
    have hL : HasDerivAt
        (fun x ↦ f₃ (g x) * g₁ x ^ 3 + 3 * f₂ (g x) * g₁ x * g₂ x + f₁ (g x) * g₃ x)
        (f₄ 0 * g₁ 0 ^ 4 + 6 * f₃ 0 * g₁ 0 ^ 2 * g₂ 0 + 3 * f₂ 0 * g₂ 0 ^ 2 +
          4 * f₂ 0 * g₁ 0 * g₃ 0 + f₁ 0 * g₄ 0) 0 :=
      ((ht1.fun_add ht2).fun_add ht3).congr_deriv (by
        dsimp only [Function.comp_apply, f₂, f₃, f₄, g₁, g₂, g₃, g₄]
        simp only [hg0, Nat.cast_ofNat]; ring)
    exact hL.deriv.symm.trans (hd3_ev.deriv_eq.trans (deriv_const 0 0))
  have hg1_val : g₁ 0 = 1 := hf.deriv_localInv_zero hg
  have hf1_val : f₁ 0 = 1 := hf.deriv_zero
  have hf2_eq : f₂ 0 = 2 * taylorCoeffZero f 2 := by
    rw [taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one]; ring
  have hf3_eq : f₃ 0 = 6 * taylorCoeffZero f 3 := by
    rw [taylorCoeffZero_three, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]; ring
  have hf4_eq : f₄ 0 = 24 * taylorCoeffZero f 4 := by
    rw [taylorCoeffZero_four, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
      iteratedDeriv_one]; ring
  have hg2_eq : g₂ 0 = -2 * taylorCoeffZero f 2 := by
    have h := hf.iteratedDeriv_two_localInv_zero_div_two hg
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one] at h
    change g₂ 0 / 2 = -(f₂ 0 / 2) at h; rw [hf2_eq] at h; linear_combination 2 * h
  have hg3_eq : g₃ 0 = 12 * taylorCoeffZero f 2 ^ 2 - 6 * taylorCoeffZero f 3 := by
    have h := hf.iteratedDeriv_three_localInv_zero_div_six hg
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ,
      iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one] at h
    change g₃ 0 / 6 = 2 * (f₂ 0 / 2) ^ 2 - f₃ 0 / 6 at h
    rw [hf2_eq, hf3_eq] at h; linear_combination 6 * h
  rw [hg1_val, hf1_val, hf2_eq, hf3_eq, hf4_eq, hg2_eq, hg3_eq] at hd4
  rw [taylorCoeffZero_four, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_one]
  change g₄ 0 / 24 = _; linear_combination hd4 / 24

/-- For `f ∈ Complex.IsSchlicht`, `Function.invFunOn f (Metric.ball 0 1)` is a left inverse to `f`
on `Metric.ball (0 : ℂ) 1`. -/
theorem IsSchlicht.leftInvOn_invFunOn_ball {f : ℂ → ℂ} (hf : IsSchlicht f) :
    Set.LeftInvOn (Function.invFunOn f (Metric.ball 0 1)) f (Metric.ball 0 1) :=
  fun _ hz ↦ hf.injOn.leftInvOn_invFunOn hz

/-- For `f ∈ Complex.IsSchlicht`, `Function.invFunOn f (Metric.ball 0 1)` is a right inverse to `f`
on the Koebe in-radius disc `Metric.ball 0 (koebeRadius (f '' Metric.ball 0 1))`. -/
theorem IsSchlicht.rightInvOn_invFunOn_ball_koebeRadius {f : ℂ → ℂ} (hf : IsSchlicht f) :
    Set.RightInvOn (Function.invFunOn f (Metric.ball 0 1)) f
      (Metric.ball 0 (koebeRadius (f '' Metric.ball 0 1))) := by
  intro w hw
  obtain ⟨z, hz, rfl⟩ := ball_koebeRadius_subset (f '' Metric.ball 0 1) hw
  rw [hf.injOn.leftInvOn_invFunOn hz]

/-- By Koebe's one-quarter theorem, for `f ∈ Complex.IsSchlicht`,
`Function.invFunOn f (Metric.ball 0 1)` is a right inverse to `f` on `Metric.ball 0 (1 / 4)`. -/
theorem IsSchlicht.rightInvOn_invFunOn_ball_quarter {f : ℂ → ℂ} (hf : IsSchlicht f) :
    Set.RightInvOn (Function.invFunOn f (Metric.ball 0 1)) f (Metric.ball 0 (1 / 4)) :=
  hf.rightInvOn_invFunOn_ball_koebeRadius.mono
    (Metric.ball_subset_ball (quarter_le_koebeRadius_of_isSchlicht hf))

/-- Convergent Taylor series expansion of `Function.invFunOn f (Metric.ball 0 1)` on
`Metric.ball (0 : ℂ) (1 / 4)` for `f ∈ Complex.IsSchlicht`. -/
theorem IsSchlicht.hasSum_invFunOn_ball_quarter {f : ℂ → ℂ} (hf : IsSchlicht f) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) (1 / 4)) :
    HasSum (fun n : ℕ ↦ taylorCoeffZero (Function.invFunOn f (Metric.ball 0 1)) n * w ^ n)
      (Function.invFunOn f (Metric.ball 0 1) w) := by
  have hdiff : DifferentiableOn ℂ (Function.invFunOn f (Metric.ball 0 1)) (Metric.ball 0 (1 / 4)) :=
    (DifferentiableOn.invFunOn hf.differentiableOn isOpen_ball hf.injOn).mono
      (ball_one_fourth_subset_image_of_isSchlicht hf)
  exact (Complex.hasSum_taylorSeries_on_ball hdiff hw).congr_fun fun n ↦ by
    simp only [taylorCoeffZero_def, sub_zero, smul_eq_mul, div_eq_inv_mul]
    ring

end LocalInverseTaylor

/-! ### Bi-univalent class $\Sigma$ -/

section BiUnivalentClass

/-- The bi-univalent class $\Sigma$: normalized schlicht functions `f ∈ Complex.IsSchlicht` whose
local inverse at `0` admits a univalent continuation `g ∈ Complex.IsSchlicht` on
`Metric.ball (0 : ℂ) 1`. -/
def IsBiUnivalent (f : ℂ → ℂ) : Prop :=
  IsSchlicht f ∧ ∃ g : ℂ → ℂ, IsSchlicht g ∧ IsLocalInverseAtZero f g

/-- Definitional characterization of `Complex.IsBiUnivalent`. -/
theorem isBiUnivalent_def {f : ℂ → ℂ} :
    IsBiUnivalent f ↔ IsSchlicht f ∧ ∃ g : ℂ → ℂ, IsSchlicht g ∧ IsLocalInverseAtZero f g :=
  Iff.rfl

/-- Characterization of `Complex.IsBiUnivalent`. -/
@[simp, grind =]
theorem isBiUnivalent_iff {f : ℂ → ℂ} :
    IsBiUnivalent f ↔ IsSchlicht f ∧ ∃ g : ℂ → ℂ, IsSchlicht g ∧ IsLocalInverseAtZero f g :=
  Iff.rfl

/-- Every bi-univalent function belongs to `Complex.IsSchlicht`. -/
theorem IsBiUnivalent.isSchlicht {f : ℂ → ℂ} (hf : IsBiUnivalent f) : IsSchlicht f := hf.1

/-- Every bi-univalent function belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsBiUnivalent.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsBiUnivalent f) :
    IsNormalizedAnalytic f :=
  hf.isSchlicht.isNormalizedAnalytic

/-- Membership in `Complex.IsBiUnivalent` is preserved by agreement on `Metric.ball (0 : ℂ) 1`. -/
theorem IsBiUnivalent.congr {f₁ f₂ : ℂ → ℂ} (hf : IsBiUnivalent f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsBiUnivalent f₂ := by
  obtain ⟨hsch, g, hg, hinv⟩ := isBiUnivalent_iff.mp hf
  have hinv' := isLocalInverseAtZero_iff.mp hinv
  have hg_mem : ∀ᶠ w in 𝓝 (0 : ℂ), g w ∈ Metric.ball (0 : ℂ) 1 :=
    hinv'.1.continuousAt.eventually
      (isOpen_ball.mem_nhds (by rw [hinv'.2.1]; exact mem_ball_self one_pos))
  refine isBiUnivalent_iff.mpr ⟨hsch.congr heq, g, hg, isLocalInverseAtZero_iff.mpr
    ⟨hinv'.1, hinv'.2.1, ?_⟩⟩
  filter_upwards [hg_mem, hinv'.2.2] with w hw hfg
  rw [Function.comp_apply, ← heq hw]
  exact hfg

/-- Symmetry of local holomorphic inversion at `0` for `f ∈ Complex.IsSchlicht`: if
`IsLocalInverseAtZero f g`, then `IsLocalInverseAtZero g f`. -/
theorem IsSchlicht.isLocalInverseAtZero_symm {f g : ℂ → ℂ} (hf : IsSchlicht f)
    (hfg : IsLocalInverseAtZero f g) : IsLocalInverseAtZero g f := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf_diff : DifferentiableAt ℂ f 0 :=
    hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds h0)
  have heq : g =ᶠ[𝓝 (0 : ℂ)] Function.invFunOn f (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.eq_eventuallyEq_of_isLocalInverseAtZero hfg
      hf.isLocalInverseAtZero_invFunOn
  have hcomp : (g ∘ f) =ᶠ[𝓝 (0 : ℂ)] id := by
    have hft : Tendsto f (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
      simpa [hf.map_zero] using hf_diff.continuousAt.tendsto
    have hf_mem : ∀ᶠ z in 𝓝 (0 : ℂ), g (f z) = Function.invFunOn f (Metric.ball 0 1) (f z) :=
      hft.eventually heq
    filter_upwards [isOpen_ball.mem_nhds h0, hf_mem] with z hz hgf
    rw [Function.comp_apply, hgf, hf.leftInvOn_invFunOn_ball hz, id_eq]
  exact isLocalInverseAtZero_iff.mpr ⟨hf_diff, hf.map_zero, hcomp⟩

/-- Uniqueness on `Metric.ball (0 : ℂ) 1`: any two holomorphic continuations `g₁, g₂` on
`Metric.ball (0 : ℂ) 1` of a local inverse of `f ∈ Complex.IsSchlicht` at `0` agree throughout
`Metric.ball (0 : ℂ) 1`. -/
theorem IsSchlicht.eqOn_of_isLocalInverseAtZero {f g₁ g₂ : ℂ → ℂ} (hf : IsSchlicht f)
    (hg₁ : DifferentiableOn ℂ g₁ (Metric.ball 0 1))
    (hg₂ : DifferentiableOn ℂ g₂ (Metric.ball 0 1))
    (h₁ : IsLocalInverseAtZero f g₁) (h₂ : IsLocalInverseAtZero f g₂) :
    Set.EqOn g₁ g₂ (Metric.ball 0 1) :=
  (hg₁.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (hg₂.analyticOnNhd isOpen_ball) (convex_ball (0 : ℂ) 1).isPreconnected
    (mem_ball_self one_pos) (hf.isNormalizedAnalytic.eq_eventuallyEq_of_isLocalInverseAtZero h₁ h₂)

/-- Every holomorphic continuation `g` on `Metric.ball (0 : ℂ) 1` of a local inverse of
`f ∈ Complex.IsSchlicht` agrees with `Function.invFunOn f (Metric.ball 0 1)` on
`Metric.ball (0 : ℂ) (1 / 4)`. -/
theorem IsSchlicht.eqOn_invFunOn_ball_quarter_of_isLocalInverseAtZero {f g : ℂ → ℂ}
    (hf : IsSchlicht f) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hinv : IsLocalInverseAtZero f g) :
    Set.EqOn g (Function.invFunOn f (Metric.ball 0 1)) (Metric.ball 0 (1 / 4)) := by
  have hsub : Metric.ball (0 : ℂ) (1 / 4) ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.ball_subset_ball (by norm_num)
  have hdiff_inv : DifferentiableOn ℂ (Function.invFunOn f (Metric.ball 0 1))
      (Metric.ball 0 (1 / 4)) :=
    (DifferentiableOn.invFunOn hf.differentiableOn isOpen_ball hf.injOn).mono
      (ball_one_fourth_subset_image_of_isSchlicht hf)
  exact ((hg.mono hsub).analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
    (hdiff_inv.analyticOnNhd isOpen_ball) (convex_ball (0 : ℂ) (1 / 4)).isPreconnected
    (mem_ball_self (by norm_num))
    (hf.isNormalizedAnalytic.eq_eventuallyEq_of_isLocalInverseAtZero hinv
      hf.isLocalInverseAtZero_invFunOn)

/-- Canonical choice of a global univalent inverse `g ∈ Complex.IsSchlicht` for a bi-univalent
function `f` (defaulting to `id` off `Complex.IsBiUnivalent`). -/
noncomputable def biUnivalentInv (f : ℂ → ℂ) : ℂ → ℂ := by
  classical exact if h : IsBiUnivalent f then Classical.choose h.2 else id

/-- Definitional formula for `Complex.biUnivalentInv`. -/
theorem biUnivalentInv_def (f : ℂ → ℂ) :
    biUnivalentInv f = by
      classical exact if h : IsBiUnivalent f then Classical.choose h.2 else id := rfl

/-- For `hf : IsBiUnivalent f`, `biUnivalentInv f` belongs to `Complex.IsSchlicht`. -/
theorem IsBiUnivalent.isSchlicht_biUnivalentInv {f : ℂ → ℂ} (hf : IsBiUnivalent f) :
    IsSchlicht (biUnivalentInv f) := by
  classical
  simp only [biUnivalentInv_def, hf, ↓reduceDIte]
  exact (Classical.choose_spec hf.2).1

/-- For `hf : IsBiUnivalent f`, `biUnivalentInv f` is a local holomorphic inverse of `f` at `0`.
-/
theorem IsBiUnivalent.isLocalInverseAtZero_biUnivalentInv {f : ℂ → ℂ} (hf : IsBiUnivalent f) :
    IsLocalInverseAtZero f (biUnivalentInv f) := by
  classical
  simp only [biUnivalentInv_def, hf, ↓reduceDIte]
  exact (Classical.choose_spec hf.2).2

/-- Involution symmetry of $\Sigma$: if `f` is bi-univalent, then `biUnivalentInv f` is also
bi-univalent. -/
theorem IsBiUnivalent.isBiUnivalent_biUnivalentInv {f : ℂ → ℂ} (hf : IsBiUnivalent f) :
    IsBiUnivalent (biUnivalentInv f) :=
  isBiUnivalent_iff.mpr ⟨hf.isSchlicht_biUnivalentInv, f, hf.isSchlicht,
    hf.isSchlicht.isLocalInverseAtZero_symm hf.isLocalInverseAtZero_biUnivalentInv⟩

/-- Any holomorphic continuation `g` on `Metric.ball (0 : ℂ) 1` of a local inverse of
`hf : IsBiUnivalent f` agrees with `biUnivalentInv f` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsBiUnivalent.eqOn_biUnivalentInv {f g : ℂ → ℂ} (hf : IsBiUnivalent f)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hinv : IsLocalInverseAtZero f g) :
    Set.EqOn g (biUnivalentInv f) (Metric.ball 0 1) :=
  hf.isSchlicht.eqOn_of_isLocalInverseAtZero hg hf.isSchlicht_biUnivalentInv.differentiableOn hinv
    hf.isLocalInverseAtZero_biUnivalentInv

/-- Second Taylor coefficient of `biUnivalentInv f`: `b₂ = -a₂`. -/
theorem IsBiUnivalent.taylorCoeffZero_biUnivalentInv_two {f : ℂ → ℂ} (hf : IsBiUnivalent f) :
    taylorCoeffZero (biUnivalentInv f) 2 = -taylorCoeffZero f 2 :=
  hf.isNormalizedAnalytic.taylorCoeffZero_localInv_two hf.isLocalInverseAtZero_biUnivalentInv

/-- Third Taylor coefficient of `biUnivalentInv f`: `b₃ = 2 a₂^2 - a₃`. -/
theorem IsBiUnivalent.taylorCoeffZero_biUnivalentInv_three {f : ℂ → ℂ} (hf : IsBiUnivalent f) :
    taylorCoeffZero (biUnivalentInv f) 3 =
      2 * taylorCoeffZero f 2 ^ 2 - taylorCoeffZero f 3 :=
  hf.isNormalizedAnalytic.taylorCoeffZero_localInv_three hf.isLocalInverseAtZero_biUnivalentInv

/-- Fourth Taylor coefficient of `biUnivalentInv f`: `b₄ = -(5 a₂^3 - 5 a₂ a₃ + a₄)`. -/
theorem IsBiUnivalent.taylorCoeffZero_biUnivalentInv_four {f : ℂ → ℂ} (hf : IsBiUnivalent f) :
    taylorCoeffZero (biUnivalentInv f) 4 =
      -(5 * taylorCoeffZero f 2 ^ 3 - 5 * taylorCoeffZero f 2 * taylorCoeffZero f 3 +
        taylorCoeffZero f 4) :=
  hf.isNormalizedAnalytic.taylorCoeffZero_localInv_four hf.isLocalInverseAtZero_biUnivalentInv

/-- The identity map belongs to `Complex.IsBiUnivalent`. -/
theorem isBiUnivalent_id : IsBiUnivalent id :=
  isBiUnivalent_iff.mpr ⟨isSchlicht_id, id, isSchlicht_id,
    isLocalInverseAtZero_iff.mpr ⟨differentiableAt_id, rfl, EventuallyEq.rfl⟩⟩

private lemma one_sub_mul_ne_zero_of_norm_le_one {c z : ℂ} (hc : ‖c‖ ≤ 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - c * z ≠ 0 := by
  have hcz : ‖c * z‖ < 1 := by
    rw [norm_mul]
    calc ‖c‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hc (norm_nonneg z)
      _ < 1 := by simpa using mem_ball_zero_iff.mp hz
  exact (isUnit_one_sub_of_norm_lt_one hcz).ne_zero

private lemma hasDerivAt_div_one_sub_mul (c : ℂ) {z : ℂ} (hz : 1 - c * z ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ w / (1 - c * w)) (1 / (1 - c * z) ^ 2) z := by
  have hden : HasDerivAt (fun w : ℂ ↦ 1 - c * w) (-c) z := by
    simpa using ((hasDerivAt_id' z).const_mul c).const_sub (1 : ℂ)
  exact ((hasDerivAt_id' z).fun_div hden hz).congr_deriv (by field_simp [hz]; ring)

private lemma isSchlicht_div_one_sub_mul {c : ℂ} (hc : ‖c‖ ≤ 1) :
    IsSchlicht (fun z : ℂ ↦ z / (1 - c * z)) := by
  refine isSchlicht_iff.mpr ⟨fun z hz ↦ (hasDerivAt_div_one_sub_mul c
      (one_sub_mul_ne_zero_of_norm_le_one hc hz)).differentiableAt.differentiableWithinAt,
    ?_, by simp, ?_⟩
  · intro z₁ hz₁ z₂ hz₂ heq
    have h1 := one_sub_mul_ne_zero_of_norm_le_one hc hz₁
    have h2 := one_sub_mul_ne_zero_of_norm_le_one hc hz₂
    rw [div_eq_div_iff h1 h2] at heq
    linear_combination heq
  · simpa using (hasDerivAt_div_one_sub_mul c
      (one_sub_mul_ne_zero_of_norm_le_one hc (mem_ball_self one_pos))).deriv

/-- For every `c : ℂ`, `w ↦ w / (1 + c * w)` is a local holomorphic inverse at `0` of
`z ↦ z / (1 - c * z)`. -/
theorem isLocalInverseAtZero_div_one_add_mul (c : ℂ) :
    IsLocalInverseAtZero (fun z : ℂ ↦ z / (1 - c * z)) (fun w : ℂ ↦ w / (1 + c * w)) := by
  have hden_ev : ∀ᶠ w in 𝓝 (0 : ℂ), 1 + c * w ≠ 0 := by
    have hcont : ContinuousAt (fun w : ℂ ↦ 1 + c * w) 0 := by fun_prop
    exact hcont.eventually_ne (by simp)
  have hdiff : DifferentiableAt ℂ (fun w : ℂ ↦ w / (1 + c * w)) 0 := by
    have h1 : HasDerivAt (fun w : ℂ ↦ 1 + c * w) c 0 := by
      simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul c).const_add (1 : ℂ)
    exact ((hasDerivAt_id' (0 : ℂ)).fun_div h1 (by simp)).differentiableAt
  refine isLocalInverseAtZero_iff.mpr ⟨hdiff, by simp, ?_⟩
  filter_upwards [hden_ev] with w hw
  have hid : 1 - c * (w / (1 + c * w)) = (1 + c * w)⁻¹ := by
    field_simp [hw]
    ring
  rw [Function.comp_apply, hid, id_eq, div_inv_eq_mul, div_mul_cancel₀ _ hw]

/-- For every `c : ℂ` with `‖c‖ ≤ 1`, the Möbius map `z ↦ z / (1 - c * z)` belongs to
`Complex.IsBiUnivalent`. -/
theorem isBiUnivalent_div_one_sub_mul {c : ℂ} (hc : ‖c‖ ≤ 1) :
    IsBiUnivalent (fun z : ℂ ↦ z / (1 - c * z)) := by
  have hg_sch : IsSchlicht (fun w : ℂ ↦ w / (1 + c * w)) :=
    (isSchlicht_div_one_sub_mul (by simpa using hc : ‖-c‖ ≤ 1)).congr
      fun w _ ↦ by simp [sub_eq_add_neg, neg_mul]
  exact isBiUnivalent_iff.mpr
    ⟨isSchlicht_div_one_sub_mul hc, fun w ↦ w / (1 + c * w), hg_sch,
      isLocalInverseAtZero_div_one_add_mul c⟩

/-- The Koebe function `Complex.koebeFun` is not bi-univalent: `koebeFun ∈ S \ Σ`. -/
theorem not_isBiUnivalent_koebeFun : ¬ IsBiUnivalent koebeFun := by
  intro hbi
  obtain ⟨-, g, hg, hinv⟩ := isBiUnivalent_iff.mp hbi
  have hinv' := isLocalInverseAtZero_iff.mp hinv
  have hg_mem : ∀ᶠ w in 𝓝 (0 : ℂ), g w ∈ Metric.ball (0 : ℂ) 1 :=
    hinv'.1.continuousAt.eventually
      (isOpen_ball.mem_nhds (by rw [hinv'.2.1]; exact mem_ball_self one_pos))
  have heq_ev : (fun w : ℂ ↦ w * (1 - g w) ^ 2) =ᶠ[𝓝 (0 : ℂ)] g := by
    filter_upwards [hg_mem, hinv'.2.2] with w hw hfg
    have h1g : 1 - g w ≠ 0 :=
      (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hw)).ne_zero
    have hk : g w / (1 - g w) ^ 2 = w := by simpa [koebeFun_apply] using hfg
    rw [div_eq_iff (pow_ne_zero 2 h1g)] at hk
    exact hk.symm
  have hL_diff : DifferentiableOn ℂ (fun w : ℂ ↦ w * (1 - g w) ^ 2) (Metric.ball 0 1) :=
    differentiableOn_id.mul (((differentiableOn_const 1).sub hg.differentiableOn).pow 2)
  have hEqOn : Set.EqOn (fun w : ℂ ↦ w * (1 - g w) ^ 2) g (Metric.ball 0 1) :=
    (hL_diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (hg.differentiableOn.analyticOnNhd isOpen_ball) (convex_ball (0 : ℂ) 1).isPreconnected
      (mem_ball_self one_pos) heq_ev
  let w₀ : ℂ := -(1 / 4 : ℂ)
  have hw₀ : w₀ ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num [w₀]
  have hval : w₀ * (1 - g w₀) ^ 2 = g w₀ := hEqOn hw₀
  have hsq : (1 + g w₀) ^ 2 = 0 := by dsimp [w₀] at hval; linear_combination -4 * hval
  have hg_val : g w₀ = -1 := by linear_combination sq_eq_zero_iff.mp hsq
  have hg_d : HasDerivAt g (deriv g w₀) w₀ :=
    (hg.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hw₀)).hasDerivAt
  have hL_d : HasDerivAt (fun w : ℂ ↦ w * (1 - g w) ^ 2)
      (1 * (1 - g w₀) ^ 2 + w₀ * (2 * (1 - g w₀) ^ 1 * (-deriv g w₀))) w₀ :=
    (hasDerivAt_id' w₀).fun_mul ((hg_d.const_sub 1).pow 2)
  have hderiv_eq : 1 * (1 - g w₀) ^ 2 + w₀ * (2 * (1 - g w₀) ^ 1 * (-deriv g w₀)) =
      deriv g w₀ :=
    hL_d.deriv.symm.trans
      ((hEqOn.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw₀)).deriv_eq.trans hg_d.deriv)
  rw [hg_val] at hderiv_eq
  have h4 : (4 : ℂ) = 0 := by dsimp [w₀] at hderiv_eq; linear_combination hderiv_eq
  norm_num at h4

/-- Positive non-vacuity witness for `Complex.IsBiUnivalent`. -/
theorem exists_isBiUnivalent : ∃ f : ℂ → ℂ, IsBiUnivalent f :=
  ⟨id, isBiUnivalent_id⟩

/-- Separation witness: `Complex.IsBiUnivalent` is a strict subclass of `Complex.IsSchlicht`. -/
theorem exists_isSchlicht_not_isBiUnivalent : ∃ f : ℂ → ℂ, IsSchlicht f ∧ ¬ IsBiUnivalent f :=
  ⟨koebeFun, isSchlicht_koebeFun, not_isBiUnivalent_koebeFun⟩

end BiUnivalentClass

/-! ### Mocanu combination operator -/

section MocanuOperator

/-- Mocanu's $\alpha$-convex combination operator
$\mathcal{M}_\alpha(f)(z) = (1 - \alpha) \frac{f'(z)}{\Delta_0 f(z)} +
\alpha \left(1 + \frac{z f''(z)}{f'(z)}\right)$. -/
noncomputable def mocanuOp (α : ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 - α) * (deriv f z / dslope f 0 z) + α * (1 + z * deriv (deriv f) z / deriv f z)

/-- Definitional formula for `Complex.mocanuOp`. -/
theorem mocanuOp_def (α : ℂ) (f : ℂ → ℂ) :
    mocanuOp α f = fun z ↦
      (1 - α) * (deriv f z / dslope f 0 z) + α * (1 + z * deriv (deriv f) z / deriv f z) :=
  rfl

/-- Pointwise evaluation formula for `Complex.mocanuOp`. -/
@[simp 900, grind =]
theorem mocanuOp_apply (α : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    mocanuOp α f z =
      (1 - α) * (deriv f z / dslope f 0 z) + α * (1 + z * deriv (deriv f) z / deriv f z) := by
  rw [mocanuOp]

/-- Specialization of `Complex.mocanuOp` at `α = 0`: the starlike quotient `f'(z) / Δ₀ f(z)`. -/
@[simp]
theorem mocanuOp_zero_left (f : ℂ → ℂ) (z : ℂ) :
    mocanuOp 0 f z = deriv f z / dslope f 0 z := by
  rw [mocanuOp_apply]
  simp

/-- Specialization of `Complex.mocanuOp` at `α = 1`: the convex quotient
`1 + z * f''(z) / f'(z)`. -/
@[simp]
theorem mocanuOp_one_left (f : ℂ → ℂ) (z : ℂ) :
    mocanuOp 1 f z = 1 + z * deriv (deriv f) z / deriv f z := by
  rw [mocanuOp_apply]
  simp

/-- Away from `0`, when `f 0 = 0`, `mocanuOp α f z` equals
`(1 - α) * (z * deriv f z / f z) + α * (1 + z * deriv (deriv f) z / deriv f z)`. -/
theorem mocanuOp_of_ne_zero (α : ℂ) {f : ℂ → ℂ} (hf0 : f 0 = 0) {z : ℂ} (hz : z ≠ 0) :
    mocanuOp α f z =
      (1 - α) * (z * deriv f z / f z) + α * (1 + z * deriv (deriv f) z / deriv f z) := by
  rw [mocanuOp_apply, dslope_of_ne _ hz, slope_def_field, hf0, sub_zero, sub_zero,
    div_div_eq_mul_div, mul_comm (deriv f z) z]

/-- For every `f ∈ Complex.IsNormalizedAnalytic` and every `α : ℂ`, `mocanuOp α f 0 = 1`. -/
theorem IsNormalizedAnalytic.mocanuOp_zero_right {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (α : ℂ) : mocanuOp α f 0 = 1 := by
  rw [mocanuOp_apply, dslope_same, hf.deriv_zero, div_one, zero_mul, zero_div, add_zero]
  ring

/-- `Complex.mocanuOp α` depends on `f` only through its restriction to `Metric.ball (0 : ℂ) 1`. -/
theorem mocanuOp_congr_ball (α : ℂ) {f₁ f₂ : ℂ → ℂ}
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (mocanuOp α f₁) (mocanuOp α f₂) (Metric.ball 0 1) := by
  have hd1 : Set.EqOn (deriv f₁) (deriv f₂) (Metric.ball 0 1) := fun z hz ↦
    (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  have hd2 : Set.EqOn (deriv (deriv f₁)) (deriv (deriv f₂)) (Metric.ball 0 1) := fun z hz ↦
    (hd1.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hds : Set.EqOn (dslope f₁ 0) (dslope f₂ 0) (Metric.ball 0 1) := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [dslope_same, dslope_same, hd1 h0]
    · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field,
        heq hz, heq h0]
  intro z hz
  rw [mocanuOp_apply, mocanuOp_apply, hd1 hz, hds hz, hd2 hz]

/-- For every `f ∈ Complex.IsSchlicht` and every `α : ℂ`, `mocanuOp α f` is complex
differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem IsSchlicht.differentiableOn_mocanuOp {f : ℂ → ℂ} (hf : IsSchlicht f) (α : ℂ) :
    DifferentiableOn ℂ (mocanuOp α f) (Metric.ball 0 1) := by
  have hdf1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.differentiableOn.deriv isOpen_ball
  have hdf2 : DifferentiableOn ℂ (deriv (deriv f)) (Metric.ball 0 1) := hdf1.deriv isOpen_ball
  have hds : DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn_dslope
  have hne_d : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0 := fun z hz ↦
    TauCeti.deriv_ne_zero_of_injOn hf.differentiableOn isOpen_ball hf.injOn hz
  have hne_q : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0 := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [dslope_same, hf.deriv_zero]; exact one_ne_zero
    · rw [hf.isNormalizedAnalytic.dslope_eq_div hz0]
      exact div_ne_zero
        (fun hfz ↦ hz0 (hf.injOn hz (mem_ball_self one_pos) (hfz.trans hf.map_zero.symm))) hz0
  rw [mocanuOp_def]
  exact ((differentiableOn_const (1 - α)).mul (hdf1.div hds hne_q)).add
    ((differentiableOn_const α).mul
      ((differentiableOn_const 1).add ((differentiableOn_id.mul hdf2).div hdf1 hne_d)))

private lemma mocanuOp_derivs_zero {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) (α : ℂ) :
    mocanuOp α f 0 = 1 ∧
      deriv (mocanuOp α f) 0 = (1 + α) * taylorCoeffZero f 2 ∧
      iteratedDeriv 2 (mocanuOp α f) 0 / 2 =
        2 * (1 + 2 * α) * taylorCoeffZero f 3 - (1 + 3 * α) * taylorCoeffZero f 2 ^ 2 := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf_an : AnalyticAt ℂ f 0 := hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0)
  let q := dslope f 0; let f₁ := deriv f; let f₂ := deriv f₁; let f₃ := deriv f₂
  let q₁ := deriv q; let q₂ := deriv q₁
  have hq_an : AnalyticAt ℂ q 0 := hf.differentiableOn_dslope.analyticAt (isOpen_ball.mem_nhds h0)
  have hf1_an := hf_an.deriv; have hf2_an := hf1_an.deriv; have hf3_an := hf2_an.deriv
  have hq1_an := hq_an.deriv; have hq2_an := hq1_an.deriv
  have hq0 : q 0 = 1 := hf.dslope_zero
  have hf1_0 : f₁ 0 = 1 := hf.deriv_zero
  let S : ℂ → ℂ := fun z ↦ f₁ z / q z
  let C : ℂ → ℂ := fun z ↦ 1 + z * f₂ z / f₁ z
  have hS_an : AnalyticAt ℂ S 0 := hf1_an.div hq_an (by rw [hq0]; exact one_ne_zero)
  have hC_an : AnalyticAt ℂ C 0 :=
    analyticAt_const.add ((analyticAt_id.mul hf2_an).div hf1_an (by rw [hf1_0]; exact one_ne_zero))
  have hS0 : S 0 = 1 := by simp [S, hf1_0, hq0]
  have hC0 : C 0 = 1 := by simp [C]
  have hfq_eq : (fun z ↦ z * q z) = f := funext fun z ↦ (hf.eq_mul_dslope z).symm
  have hf1_ev : f₁ =ᶠ[𝓝 (0 : ℂ)] fun z ↦ q z + z * q₁ z := by
    filter_upwards [hq_an.eventually_analyticAt] with z hz
    have hmul : HasDerivAt (fun w ↦ w * q w) (1 * q z + z * deriv q z) z :=
      (hasDerivAt_id' z).fun_mul hz.differentiableAt.hasDerivAt
    rw [hfq_eq, one_mul] at hmul; exact hmul.deriv
  have hf2_ev : f₂ =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 2 * q₁ z + z * q₂ z := by
    filter_upwards [hq_an.eventually_analyticAt, hq1_an.eventually_analyticAt,
      hf1_ev.eventuallyEq_nhds] with z hz hzq1 hev
    have hL : HasDerivAt (fun w ↦ q w + w * q₁ w) (2 * q₁ z + z * q₂ z) z :=
      (hz.differentiableAt.hasDerivAt.fun_add
        ((hasDerivAt_id' z).fun_mul hzq1.differentiableAt.hasDerivAt)).congr_deriv
        (by dsimp only [q₁, q₂]; ring)
    exact hev.deriv_eq.trans hL.deriv
  have hq1_0 : q₁ 0 = taylorCoeffZero f 2 := by
    have h := hf2_ev.self_of_nhds; simp only [zero_mul, add_zero] at h
    rw [taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one]
    have h' : f₂ 0 = 2 * q₁ 0 := h; linear_combination -h' / 2
  have hq2_0 : q₂ 0 = 2 * taylorCoeffZero f 3 := by
    have hL : HasDerivAt (fun w ↦ 2 * q₁ w + w * q₂ w) (3 * q₂ 0) 0 :=
      ((hq1_an.differentiableAt.hasDerivAt.const_mul (2 : ℂ)).fun_add
        ((hasDerivAt_id' (0 : ℂ)).fun_mul hq2_an.differentiableAt.hasDerivAt)).congr_deriv
        (by dsimp only [q₂]; ring)
    have hEq : f₃ 0 = 3 * q₂ 0 := hf2_ev.deriv_eq.trans hL.deriv
    rw [taylorCoeffZero_three, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    change q₂ 0 = 2 * (f₃ 0 / 6); linear_combination -hEq / 3
  have hf2_0 : f₂ 0 = 2 * taylorCoeffZero f 2 := by
    rw [taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one]; ring
  have hf3_0 : f₃ 0 = 6 * taylorCoeffZero f 3 := by
    rw [taylorCoeffZero_three, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]; ring
  have hSq_ev : (fun z ↦ S z * q z) =ᶠ[𝓝 (0 : ℂ)] f₁ := by
    filter_upwards [hq_an.continuousAt.eventually_ne (by rw [hq0]; exact one_ne_zero)] with z hz
    dsimp [S]; exact div_mul_cancel₀ _ hz
  have hS1_ev : (fun z ↦ deriv S z * q z + S z * q₁ z) =ᶠ[𝓝 (0 : ℂ)] f₂ := by
    filter_upwards [hS_an.eventually_analyticAt, hq_an.eventually_analyticAt,
      hSq_ev.eventuallyEq_nhds] with z hSz hqz hev
    exact (hSz.differentiableAt.hasDerivAt.fun_mul
      hqz.differentiableAt.hasDerivAt).deriv.symm.trans hev.deriv_eq
  have hS1_0 : deriv S 0 = taylorCoeffZero f 2 := by
    have h := hS1_ev.self_of_nhds
    simp only [hq0, mul_one, hS0, one_mul, hq1_0, hf2_0] at h; linear_combination h
  have hS2_0 : deriv (deriv S) 0 = 4 * taylorCoeffZero f 3 - 2 * taylorCoeffZero f 2 ^ 2 := by
    have hL := (hS_an.deriv.differentiableAt.hasDerivAt.fun_mul
      hq_an.differentiableAt.hasDerivAt).fun_add
      (hS_an.differentiableAt.hasDerivAt.fun_mul hq1_an.differentiableAt.hasDerivAt)
    have hEq : deriv (deriv S) 0 * q 0 + deriv S 0 * q₁ 0 +
        (deriv S 0 * q₁ 0 + S 0 * q₂ 0) = f₃ 0 := hL.deriv.symm.trans hS1_ev.deriv_eq
    rw [hq0, hS0, hS1_0, hq1_0, hq2_0, hf3_0] at hEq; linear_combination hEq
  have hCf_ev : (fun z ↦ (C z - 1) * f₁ z) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ z * f₂ z := by
    filter_upwards [hf1_an.continuousAt.eventually_ne (by rw [hf.deriv_zero]; exact one_ne_zero)]
      with z hz
    dsimp [C]; rw [add_sub_cancel_left, div_mul_cancel₀ _ hz]
  have hC1_ev : (fun z ↦ deriv C z * f₁ z + (C z - 1) * f₂ z) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ f₂ z + z * f₃ z := by
    filter_upwards [hC_an.eventually_analyticAt, hf1_an.eventually_analyticAt,
      hf2_an.eventually_analyticAt, hCf_ev.eventuallyEq_nhds] with z hCz hf1z hf2z hev
    have hL := (hCz.differentiableAt.hasDerivAt.sub_const 1).fun_mul
      hf1z.differentiableAt.hasDerivAt
    have hR : HasDerivAt (fun w ↦ w * f₂ w) (f₂ z + z * f₃ z) z :=
      ((hasDerivAt_id' z).fun_mul hf2z.differentiableAt.hasDerivAt).congr_deriv
        (by dsimp only [f₃]; ring)
    exact hL.deriv.symm.trans (hev.deriv_eq.trans hR.deriv)
  have hC1_0 : deriv C 0 = 2 * taylorCoeffZero f 2 := by
    have h := hC1_ev.self_of_nhds
    simp only [hf1_0, mul_one, hC0, sub_self, zero_mul, add_zero, hf2_0] at h; exact h
  have hC2_0 : deriv (deriv C) 0 = 12 * taylorCoeffZero f 3 - 8 * taylorCoeffZero f 2 ^ 2 := by
    have hL := (hC_an.deriv.differentiableAt.hasDerivAt.fun_mul
      hf1_an.differentiableAt.hasDerivAt).fun_add
      ((hC_an.differentiableAt.hasDerivAt.sub_const 1).fun_mul
        hf2_an.differentiableAt.hasDerivAt)
    have hR : HasDerivAt (fun w ↦ f₂ w + w * f₃ w) (2 * f₃ 0) 0 :=
      (hf2_an.differentiableAt.hasDerivAt.fun_add
        ((hasDerivAt_id' (0 : ℂ)).fun_mul hf3_an.differentiableAt.hasDerivAt)).congr_deriv
        (by dsimp only [f₃]; ring)
    have hEq : deriv (deriv C) 0 * f₁ 0 + deriv C 0 * f₂ 0 +
        (deriv C 0 * f₂ 0 + (C 0 - 1) * f₃ 0) = 2 * f₃ 0 :=
      hL.deriv.symm.trans (hC1_ev.deriv_eq.trans hR.deriv)
    rw [hf1_0, hC0, hC1_0, hf2_0, hf3_0] at hEq; linear_combination hEq
  have hm_eq : mocanuOp α f = fun z ↦ (1 - α) * S z + α * C z := by
    ext z; rw [mocanuOp_apply]
  have hm1 : deriv (mocanuOp α f) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ (1 - α) * deriv S z + α * deriv C z := by
    filter_upwards [hS_an.eventually_analyticAt, hC_an.eventually_analyticAt] with z hSz hCz
    rw [hm_eq]
    exact ((hSz.differentiableAt.hasDerivAt.const_mul (1 - α)).fun_add
      (hCz.differentiableAt.hasDerivAt.const_mul α)).deriv
  have hm2 : deriv (deriv (mocanuOp α f)) 0 =
      (1 - α) * deriv (deriv S) 0 + α * deriv (deriv C) 0 := by
    have hR := (hS_an.deriv.differentiableAt.hasDerivAt.const_mul (1 - α)).fun_add
      (hC_an.deriv.differentiableAt.hasDerivAt.const_mul α)
    exact hm1.deriv_eq.trans hR.deriv
  refine ⟨hf.mocanuOp_zero_right α, ?_, ?_⟩
  · have h := hm1.self_of_nhds; dsimp only at h; rw [h, hS1_0, hC1_0]; ring
  · rw [iteratedDeriv_succ, iteratedDeriv_one, hm2, hS2_0, hC2_0]; ring

/-- For `f ∈ Complex.IsNormalizedAnalytic` and `α : ℂ`,
`taylorCoeffZero (mocanuOp α f) 0 = 1`. -/
theorem IsNormalizedAnalytic.taylorCoeffZero_mocanuOp_zero {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (α : ℂ) : taylorCoeffZero (mocanuOp α f) 0 = 1 := by
  rw [_root_.Complex.taylorCoeffZero_zero, (mocanuOp_derivs_zero hf α).1]

/-- For `f ∈ Complex.IsNormalizedAnalytic` and `α : ℂ`,
`taylorCoeffZero (mocanuOp α f) 1 = (1 + α) * taylorCoeffZero f 2`. -/
theorem IsNormalizedAnalytic.taylorCoeffZero_mocanuOp_one {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (α : ℂ) :
    taylorCoeffZero (mocanuOp α f) 1 = (1 + α) * taylorCoeffZero f 2 := by
  rw [_root_.Complex.taylorCoeffZero_one, (mocanuOp_derivs_zero hf α).2.1]

/-- For `f ∈ Complex.IsNormalizedAnalytic` and `α : ℂ`,
`taylorCoeffZero (mocanuOp α f) 2 = 2 * (1 + 2 * α) * a₃ - (1 + 3 * α) * a₂ ^ 2`. -/
theorem IsNormalizedAnalytic.taylorCoeffZero_mocanuOp_two {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f) (α : ℂ) :
    taylorCoeffZero (mocanuOp α f) 2 =
      2 * (1 + 2 * α) * taylorCoeffZero f 3 - (1 + 3 * α) * taylorCoeffZero f 2 ^ 2 := by
  rw [taylorCoeffZero_two, (mocanuOp_derivs_zero hf α).2.2]

/-- Closed-form evaluation of Mocanu's operator on `w ↦ w / (1 - c * w)` (`‖c‖ ≤ 1`) throughout
`Metric.ball (0 : ℂ) 1`. -/
theorem mocanuOp_div_one_sub_mul {α c z : ℂ} (hc : ‖c‖ ≤ 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    mocanuOp α (fun w ↦ w / (1 - c * w)) z = (1 + α * c * z) / (1 - c * z) := by
  let f : ℂ → ℂ := fun w ↦ w / (1 - c * w)
  have hden : ∀ w ∈ Metric.ball (0 : ℂ) 1, 1 - c * w ≠ 0 := fun _ hw ↦
    one_sub_mul_ne_zero_of_norm_le_one hc hw
  have hd1_ev : deriv f =ᶠ[𝓝 z] fun w ↦ 1 / (1 - c * w) ^ 2 := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (hasDerivAt_div_one_sub_mul c (hden w hw)).deriv
  have hd1 : deriv f z = 1 / (1 - c * z) ^ 2 := hd1_ev.self_of_nhds
  have hd2 : deriv (deriv f) z = 2 * c / (1 - c * z) ^ 3 := by
    have hlin : HasDerivAt (fun w : ℂ ↦ 1 - c * w) (-c) z := by
      simpa using ((hasDerivAt_id' z).const_mul c).const_sub (1 : ℂ)
    have hpow : HasDerivAt (fun w : ℂ ↦ (1 - c * w) ^ 2)
        (2 * (1 - c * z) ^ 1 * (-c)) z := hlin.pow 2
    have hdiv : HasDerivAt (fun w : ℂ ↦ 1 / (1 - c * w) ^ 2)
        (2 * c / (1 - c * z) ^ 3) z :=
      ((hasDerivAt_const z (1 : ℂ)).fun_div hpow (pow_ne_zero 2 (hden z hz))).congr_deriv
        (by field_simp [hden z hz]; ring)
    exact hd1_ev.deriv_eq.trans hdiv.deriv
  have hds : dslope f 0 z = 1 / (1 - c * z) := by
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same, hd1]
      simp
    · rw [dslope_of_ne _ hz0, slope_def_field]
      have hf0 : f 0 = 0 := by simp [f]
      rw [hf0, sub_zero, sub_zero]
      dsimp [f]
      field_simp [hz0, hden z hz]
  rw [mocanuOp_apply, hd1, hd2, hds]
  have hcz : 1 - c * z ≠ 0 := hden z hz
  field_simp [hcz]
  ring

end MocanuOperator

end Complex
