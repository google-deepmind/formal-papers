module

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.Basic
public import TauCeti.Analysis.Complex.Poisson.Integral

import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
import PaperLib.Data.EReal.ENNReal
import PaperLib.Data.EReal.Lattice
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-!
# Potential Theory and Smooth Radial Mollification for Subharmonic Functions

This module develops potential-theoretic integrability and monotone smooth radial mollification
for arbitrary (possibly singular, `EReal`-valued, not identically `-∞`) plurisubharmonic functions
on `ℂ` under standard Lean axioms: Baire decreasing Lipschitz approximation on compact subsets,
Poisson domination, a.e. finiteness and local integrability, circle integrability and monotonicity
of circle averages, and global decreasing `C^∞` plurisubharmonic regularization.

## Main declarations

* `Complex.exists_antitone_lipschitz_tendsto_of_upperSemicontinuousOn`: Baire decreasing
  `k`-Lipschitz approximation on nonempty compact subsets of `ℂ`.
* `Complex.IsPlurisubharmonicOn.le_planarPoissonIntegral`, `.ae_ne_bot`,
  `.locallyIntegrable_toReal`, `.circleIntegrable_toReal`, `.le_planarPoissonIntegral_toReal`,
  `.le_circleAverage_toReal`, `.circleAverage_toReal_mono`: potential theory for `EReal`
  subharmonic functions on `ℂ`.
* `Complex.exists_contDiff_subharmonic_mollification`: global smooth monotone radial mollification.

## References

* Adi Glücksam, Shira Tanny, *On the (Dis)connection Between Growth and Primitive Periodic
  Points*, arXiv:2503.20034 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped ContDiff Convolution ENNReal NNReal Pointwise Topology

namespace Complex

/-! ### Baire Decreasing Lipschitz Approximation on Compact Sets -/

section BaireApproximation

private lemma exists_real_upper_bound_of_usc_compact {K : Set ℂ} (hK : IsCompact K)
    {u : ℂ → EReal} (hu_top : ∀ x ∈ K, u x < ⊤) (hu_usc : UpperSemicontinuousOn u K) :
    ∃ M : ℝ, ∀ x ∈ K, u x ≤ (M : EReal) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, by simp⟩
  · obtain ⟨x₀, hx₀, hmax⟩ := hu_usc.exists_isMaxOn hne hK
    rcases eq_bot_or_bot_lt (u x₀) with hbot | hbot
    · exact ⟨0, fun x hx ↦ (isMaxOn_iff.1 hmax x hx).trans (hbot.trans_le (by simp))⟩
    · lift u x₀ to ℝ using ⟨(hu_top x₀ hx₀).ne, hbot.ne'⟩ with r hr
      exact ⟨r, fun x hx ↦ (isMaxOn_iff.1 hmax x hx).trans_eq hr.symm⟩

/-- **Baire decreasing Lipschitz approximation on compact subsets of `ℂ`.**
For nonempty compact `S ⊆ ℂ` and upper semicontinuous `u : ℂ → EReal` with `u < ⊤` on `S`, there
is an antitone sequence `ψ : ℕ → ℂ → ℝ` of `k`-Lipschitz functions with `u ≤ ψ k` and `ψ k → u`
on `S`. -/
theorem exists_antitone_lipschitz_tendsto_of_upperSemicontinuousOn {S : Set ℂ}
    (hS_cpt : IsCompact S) (hS_ne : S.Nonempty) {u : ℂ → EReal}
    (hu_usc : UpperSemicontinuousOn u S) (hu_top : ∀ x ∈ S, u x < ⊤) :
    ∃ ψ : ℕ → ℂ → ℝ, (∀ k : ℕ, LipschitzWith (k : ℝ≥0) (ψ k)) ∧ (∀ k x, ψ (k + 1) x ≤ ψ k x) ∧
      (∀ k, ∀ x ∈ S, u x ≤ (ψ k x : EReal)) ∧
      (∀ x ∈ S, Tendsto (fun k ↦ (ψ k x : EReal)) atTop (𝓝 (u x))) := by
  obtain ⟨M, hM⟩ := exists_real_upper_bound_of_usc_compact hS_cpt hu_top hu_usc
  let M₀ : ℝ := max M 0; let f : ℕ → ℂ → ℝ := fun k y ↦ (max (u y) ((-(k : ℝ) : ℝ) : EReal)).toReal
  let ψ : ℕ → ℂ → ℝ := fun k x ↦ sSup ((fun y ↦ f k y - (k : ℝ) * dist x y) '' S)
  have hf_coe (k : ℕ) {y : ℂ} (hy : y ∈ S) :
      ((f k y : ℝ) : EReal) = max (u y) ((-(k : ℝ) : ℝ) : EReal) :=
    EReal.coe_toReal (max_lt (hu_top y hy) (EReal.coe_lt_top _)).ne
      ((EReal.bot_lt_coe _).trans_le (le_max_right _ _)).ne'
  have hf_le_M₀ (k : ℕ) {y : ℂ} (hy : y ∈ S) : f k y ≤ M₀ := by
    rw [← EReal.coe_le_coe_iff, hf_coe k hy]
    exact max_le ((hM y hy).trans (EReal.coe_le_coe_iff.2 (le_max_left M 0)))
      (EReal.coe_le_coe_iff.2 (by linarith [Nat.cast_nonneg (α := ℝ) k, le_max_right M 0]))
  have hterm_le (k : ℕ) (x : ℂ) {y : ℂ} (hy : y ∈ S) : f k y - (k : ℝ) * dist x y ≤ ψ k x :=
    le_csSup ⟨M₀, fun _ ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸ by
      linarith [hf_le_M₀ k hw, mul_nonneg (Nat.cast_nonneg (α := ℝ) k)
        (dist_nonneg (x := x) (y := w))]⟩ ⟨y, hy, rfl⟩
  have hlip (k : ℕ) : LipschitzWith (k : ℝ≥0) (ψ k) := LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
    have hle_dir (a b : ℂ) : ψ k a - ψ k b ≤ (k : ℝ) * dist a b := by
      rw [sub_le_iff_le_add']
      refine csSup_le (hS_ne.image _) fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ ?_
      have htri : dist b y - dist a y ≤ dist a b := by linarith [dist_triangle b a y, dist_comm b a]
      linarith [hterm_le k b hy, mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg (α := ℝ) k)]
    rw [Real.dist_eq, NNReal.coe_natCast, abs_le]
    have h2 := hle_dir x₂ x₁; rw [dist_comm] at h2; exact ⟨by linarith, hle_dir x₁ x₂⟩
  have hanti (k : ℕ) (x : ℂ) : ψ (k + 1) x ≤ ψ k x :=
    csSup_le (hS_ne.image _) fun _ ⟨y, hy, hy_eq⟩ ↦ hy_eq ▸ by
      have hf_le : f (k + 1) y ≤ f k y := by
        rw [← EReal.coe_le_coe_iff, hf_coe (k + 1) hy, hf_coe k hy]
        exact max_le_max le_rfl (EReal.coe_le_coe_iff.2 (by push_cast; linarith))
      have hdist : 0 ≤ dist x y := dist_nonneg
      exact (show f (k + 1) y - ((k + 1 : ℕ) : ℝ) * dist x y ≤ f k y - (k : ℝ) * dist x y by
        push_cast; nlinarith).trans (hterm_le k x hy)
  have hge (k : ℕ) {x : ℂ} (hx : x ∈ S) : u x ≤ (ψ k x : EReal) :=
    (le_max_left _ _).trans ((hf_coe k hx).symm.trans_le
      (EReal.coe_le_coe_iff.2 (by simpa [dist_self] using hterm_le k x hx)))
  refine ⟨ψ, hlip, hanti, fun k x hx ↦ hge k hx, fun x hx ↦ tendsto_order.2
    ⟨fun b hb ↦ Eventually.of_forall fun k ↦ hb.trans_le (hge k hx), fun a ha ↦ ?_⟩⟩
  obtain ⟨q, hq₁, hq₂⟩ := EReal.exists_rat_btwn_of_lt ha; let r : ℝ := (q : ℝ)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 (hu_usc x hx (r : EReal) (by exact_mod_cast hq₁)))
  obtain ⟨K₁, hK₁⟩ := exists_nat_ge (-r); obtain ⟨K₂, hK₂⟩ := exists_nat_ge ((M₀ - r) / δ)
  refine (eventually_ge_atTop (max K₁ K₂)).mono fun k hk ↦ ?_
  have hk₁ : -r ≤ (k : ℝ) := hK₁.trans (Nat.cast_le.2 ((le_max_left K₁ K₂).trans hk))
  have hk₂ : (M₀ - r) / δ ≤ (k : ℝ) := hK₂.trans (Nat.cast_le.2 ((le_max_right K₁ K₂).trans hk))
  refine (EReal.coe_le_coe_iff.2 (csSup_le (hS_ne.image _) ?_)).trans_lt (by exact_mod_cast hq₂)
  rintro _ ⟨y, hy, rfl⟩
  by_cases hdist : dist x y < δ
  · have hfy : f k y ≤ r := by
      rw [← EReal.coe_le_coe_iff, hf_coe k hy]
      exact max_le (hδ (by simpa [dist_comm] using hdist) hy).le
        (EReal.coe_le_coe_iff.2 (by linarith))
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (dist_nonneg (x := x) (y := y))]
  · have hkd : M₀ - r ≤ (k : ℝ) * δ := (div_le_iff₀ hδ_pos).1 hk₂
    linarith [hf_le_M₀ k hy,
      mul_le_mul_of_nonneg_left (not_lt.1 hdist) (Nat.cast_nonneg (α := ℝ) k)]

end BaireApproximation

/-! ### Poisson Domination, Local Integrability, and Circle-Average Monotonicity -/

section SubharmonicPotentialTheory

private lemma upperSemicontinuous_of_psh_univ {u : ℂ → EReal}
    (hu : IsPlurisubharmonicOn u Set.univ) : UpperSemicontinuous u := fun x y hy ↦ by
  simpa [nhdsWithin_univ] using hu.upperSemicontinuousOn x (mem_univ x) y hy

private lemma circleAverage_affine_eq {f : ℂ → ℝ} (z v : ℂ) :
    Real.circleAverage (fun ζ ↦ f (z + ζ • v)) 0 1 = Real.circleAverage f z ‖v‖ := by
  rw [Real.circleAverage_def, Real.circleAverage_eq_integral_add (arg v)]
  refine congrArg _ (intervalIntegral.integral_congr fun θ _ ↦ congrArg f ?_)
  simp only [circleMap, zero_add, ofReal_one, one_mul, smul_eq_mul]
  rw [show ((θ + arg v : ℝ) : ℂ) * I = (θ : ℂ) * I + (arg v : ℂ) * I by push_cast; ring,
    Complex.exp_add]
  linear_combination Complex.exp ((θ : ℂ) * I) * (Complex.norm_mul_exp_arg_mul_I v).symm

private lemma isPlurisubharmonicOn_of_harmonicOnNhd {H : ℂ → ℝ} {U : Set ℂ}
    (hH : HarmonicOnNhd H U) : IsPlurisubharmonicOn (fun z ↦ (H z : EReal)) U := by
  refine (isPlurisubharmonicOn_coe_iff hH.continuousOn).2 fun z _ v hD ↦ ?_
  by_cases hv : v = 0
  · subst hv; simp [Real.circleAverage_const]
  · rw [circleAverage_affine_eq z v]
    refine (hH.mono fun w hw ↦ ?_).circleAverage_eq.ge
    rw [abs_of_nonneg (norm_nonneg v)] at hw
    refine hD ⟨(w - z) / v, ?_, by
      dsimp only; rw [smul_eq_mul, div_mul_cancel₀ _ hv, add_sub_cancel]⟩
    rw [mem_closedBall_zero_iff, norm_div]
    exact (div_le_one (norm_pos_iff.2 hv)).2 (by simpa [mem_closedBall, dist_eq_norm] using hw)

/-- **Poisson domination for `EReal` subharmonic functions on `ℂ`.**
If `u : ℂ → EReal` is plurisubharmonic on `U`, `closedBall z R ⊆ U` (`0 < R`), and `ψ : ℂ → ℝ`
is continuous on `sphere z R` with `u ≤ ψ` on `sphere z R`, then `u w` is bounded above by
`planarPoissonIntegral ψ z R w` for every `w ∈ ball z R`. -/
private theorem IsPlurisubharmonicOn.le_planarPoissonIntegral {u : ℂ → EReal} {U : Set ℂ}
    (hu : IsPlurisubharmonicOn u U) {z : ℂ} {R : ℝ} (hR : 0 < R) (hcb : closedBall z R ⊆ U)
    {ψ : ℂ → ℝ} (hψ : ContinuousOn ψ (sphere z R))
    (hle : ∀ ξ ∈ sphere z R, u ξ ≤ (ψ ξ : EReal)) :
    ∀ w ∈ ball z R, u w ≤ (TauCeti.planarPoissonIntegral ψ z R w : EReal) := by
  classical
  have hR_abs : |R| = R := abs_of_pos hR
  let P := TauCeti.planarPoissonIntegral ψ z R; let h := fun w ↦ if w ∈ ball z R then P w else ψ w
  have hP_harm : HarmonicOnNhd P (ball z R) :=
    (TauCeti.harmonicOnNhd_planarPoissonIntegral (hR_abs ▸ hψ).circleIntegrable').mono fun w hw ↦ by
      rw [mem_compl_iff, hR_abs]; exact Set.disjoint_right.mp sphere_disjoint_ball hw
  have hh_cont : ContinuousOn h (closedBall z R) := fun w hw ↦ by
    by_cases hwb : w ∈ ball z R
    · exact ((hP_harm w hwb).1.continuousAt.congr (Filter.mem_of_superset
        (isOpen_ball.mem_nhds hwb) fun y hy ↦ by
          change P y = h y; simp only [h, hy, ↓reduceIte])).continuousWithinAt
    · have hws : w ∈ sphere z R := by rw [← closedBall_sdiff_ball]; exact ⟨hw, hwb⟩
      have hw_val : h w = ψ w := by simp only [h, hwb, ↓reduceIte]
      have h0 := TauCeti.tendsto_planarPoissonIntegral (hR_abs.symm ▸ hψ) (hR_abs.symm ▸ hws)
      rw [hR_abs] at h0
      rw [ContinuousWithinAt, show closedBall z R = ball z R ∪ sphere z R by
        ext y; simp only [mem_closedBall, mem_union, mem_ball, mem_sphere]; exact le_iff_lt_or_eq,
        nhdsWithin_union]
      refine (hw_val ▸ h0.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ by
        simp only [h, P, hy, ↓reduceIte])).sup (hw_val ▸ (hψ w hws).congr'
        (eventually_nhdsWithin_of_forall fun y hy ↦ by
          have hyb : y ∉ ball z R := Set.disjoint_left.mp sphere_disjoint_ball hy
          simp only [h, hyb, ↓reduceIte]))
  let v : ℂ → EReal := fun w ↦ u w + ((-h w : ℝ) : EReal)
  have hv_usc : UpperSemicontinuousOn v (closedBall z R) :=
    (hu.upperSemicontinuousOn.mono hcb).add'
      ((EReal.continuous_coe_iff.2 continuous_id).comp_continuousOn
        hh_cont.neg).upperSemicontinuousOn
      fun w hw ↦ EReal.continuousAt_add (.inl (hu.ne_top (hcb hw))) (.inr (EReal.coe_ne_top _))
  have hv_psh : IsPlurisubharmonicOn v (interior (closedBall z R)) := by
    rw [interior_closedBall z hR.ne']
    exact (hu.mono (ball_subset_closedBall.trans hcb)).add
      ((isPlurisubharmonicOn_of_harmonicOnNhd hP_harm.neg).congr fun w hw ↦ by
        simp only [h, hw, ↓reduceIte, Pi.neg_apply])
  obtain ⟨ξ₀, hξ₀_fr, hmax⟩ := hv_psh.exists_mem_frontier_forall_le
    (isCompact_closedBall z R) (nonempty_closedBall.2 hR.le) hv_usc
  rw [frontier_closedBall z hR.ne'] at hξ₀_fr
  have hvξ₀ : v ξ₀ ≤ 0 := by
    have hnot : ξ₀ ∉ ball z R := Set.disjoint_left.mp sphere_disjoint_ball hξ₀_fr
    simp only [v, h, hnot, ↓reduceIte]
    have h1 := add_le_add (hle ξ₀ hξ₀_fr) (le_refl ((-ψ ξ₀ : ℝ) : EReal))
    rwa [← EReal.coe_add, add_neg_cancel, EReal.coe_zero] at h1
  intro w hw; have hvw : v w ≤ 0 := (hmax w (ball_subset_closedBall hw)).trans hvξ₀
  simp only [v, h, hw, ↓reduceIte] at hvw
  rcases eq_bot_or_bot_lt (u w) with hbot | hbot
  · simp [hbot]
  · lift u w to ℝ using ⟨hu.ne_top (hcb (ball_subset_closedBall hw)), hbot.ne'⟩ with r
    rw [← EReal.coe_add, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hvw
    exact EReal.coe_le_coe_iff.2 (by linarith)

private lemma setLIntegral_Ioo_neg_pi_pi_eq_Ioc {g : ℝ → ℝ≥0∞}
    (hg : Function.Periodic g (2 * Real.pi)) :
    ∫⁻ θ in Ioo (-Real.pi) Real.pi, g θ = ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), g θ := by
  rw [setLIntegral_congr Ioo_ae_eq_Ioc,
    ← Ioc_union_Ioc_eq_Ioc (neg_nonpos.2 Real.pi_pos.le) Real.pi_pos.le,
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl),
    ← Ioc_union_Ioc_eq_Ioc Real.pi_pos.le (by linarith [Real.pi_pos] : Real.pi ≤ 2 * Real.pi),
    lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), add_comm]
  congr 1
  have hshift : (fun θ : ℝ ↦ θ + 2 * Real.pi) ⁻¹' Ioc Real.pi (2 * Real.pi) = Ioc (-Real.pi) 0 := by
    ext θ; simp only [mem_preimage, mem_Ioc]
    constructor <;> intro ⟨a, b⟩ <;> constructor <;> linarith
  have hmp_res := hshift ▸
    (measurePreserving_add_right volume (2 * Real.pi)).restrict_preimage measurableSet_Ioc
  rw [← hmp_res.lintegral_comp_emb (measurableEmbedding_addRight (2 * Real.pi)) g]
  exact lintegral_congr fun θ ↦ (hg θ).symm

private lemma polarCoord_symm_eq_circleMap (r θ : ℝ) :
    Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := by
  rw [Complex.polarCoord_symm_apply, circleMap, zero_add, Complex.exp_mul_I,
    Complex.ofReal_cos, Complex.ofReal_sin]

private lemma continuous_complex_polarCoord_symm : Continuous Complex.polarCoord.symm := by
  rw [show (Complex.polarCoord.symm : ℝ × ℝ → ℂ) = fun p ↦ circleMap 0 p.1 p.2 from
    funext fun p ↦ polarCoord_symm_eq_circleMap p.1 p.2]; fun_prop

private lemma integrableOn_ball_toReal_and_ae_ne_bot {u : ℂ → EReal}
    (hu : IsPlurisubharmonicOn u Set.univ) {z₀ : ℂ} (hz₀ : u z₀ ≠ ⊥) (R : ℝ) :
    (∀ᵐ w ∂volume.restrict (ball z₀ R), u w ≠ ⊥) ∧
      IntegrableOn (fun w ↦ (u w).toReal) (ball z₀ R) volume := by
  have hu_meas : Measurable u := (upperSemicontinuous_of_psh_univ hu).measurable
  obtain ⟨M, hM⟩ := exists_real_upper_bound_of_usc_compact (isCompact_closedBall z₀ R)
    (fun w _ ↦ hu.lt_top (mem_univ w)) (hu.upperSemicontinuousOn.mono (subset_univ _))
  let F : ℂ → ℝ≥0∞ := fun w ↦ ((M : EReal) - u w).toENNReal
  have hF_meas : Measurable F :=
    EReal.continuous_toENNReal.measurable.comp (measurable_const.sub hu_meas)
  have hF_ball_lt : ∫⁻ w in ball z₀ R, F w ∂volume < ⊤ := by
    let g : ℂ → ℝ≥0∞ := (ball (0 : ℂ) R).indicator fun ζ ↦ F (z₀ + ζ)
    have hg_meas : Measurable g :=
      (hF_meas.comp (measurable_const.add measurable_id)).indicator measurableSet_ball
    have hshift : ∫⁻ w in ball z₀ R, F w ∂volume = ∫⁻ ζ, g ζ ∂volume := by
      rw [← lintegral_indicator measurableSet_ball,
        ← lintegral_add_left_eq_self (fun w ↦ (ball z₀ R).indicator F w) z₀]
      refine lintegral_congr fun ζ ↦ ?_
      have hiff : z₀ + ζ ∈ ball z₀ R ↔ ζ ∈ ball (0 : ℂ) R := by simp [mem_ball, dist_eq_norm]
      by_cases hζ : ζ ∈ ball (0 : ℂ) R <;> simp [g, hζ, hiff]
    have hpm : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 • g (Complex.polarCoord.symm p) :=
      (ENNReal.measurable_ofReal.comp measurable_fst).mul
        (hg_meas.comp continuous_complex_polarCoord_symm.measurable)
    rw [hshift, ← Complex.lintegral_comp_polarCoord_symm g,
      show polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi from rfl,
      Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hpm.aemeasurable]
    have hinner_le : ∀ r ∈ Ioi (0 : ℝ),
        ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * g (Complex.polarCoord.symm (r, θ)) ≤
          (Ioo (0 : ℝ) R).indicator (fun _ ↦
            ENNReal.ofReal R * (ENNReal.ofReal (2 * Real.pi) * F z₀)) r := fun r hr ↦ by
      have hθm : Measurable fun θ : ℝ ↦ g (Complex.polarCoord.symm (r, θ)) :=
        hg_meas.comp (continuous_complex_polarCoord_symm.comp
          (continuous_const.prodMk continuous_id)).measurable
      rw [lintegral_const_mul _ hθm]
      by_cases hrR : r < R
      · rw [indicator_of_mem (⟨hr, hrR⟩ : r ∈ Ioo (0 : ℝ) R)]
        simp_rw [show ∀ θ : ℝ, g (Complex.polarCoord.symm (r, θ)) = F (z₀ + circleMap 0 r θ) from
          fun θ ↦ by
            rw [polarCoord_symm_eq_circleMap]
            exact indicator_of_mem (by
              rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr]; exact hrR) _]
        rw [setLIntegral_Ioo_neg_pi_pi_eq_Ioc fun θ ↦ by rw [periodic_circleMap 0 r θ]]
        have hdef := hu.deficit_lintegral_le (mem_univ z₀) (v := (r : ℂ)) (subset_univ _) (M := M)
          fun θ _ ↦ hM _ (by
            rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, smul_eq_mul, norm_mul,
              norm_circleMap_zero, abs_of_pos zero_lt_one, one_mul, Complex.norm_of_nonneg hr.le]
            exact hrR.le)
        simp_rw [show ∀ θ : ℝ, z₀ + circleMap 0 1 θ • (r : ℂ) = z₀ + circleMap 0 r θ from
          fun θ ↦ by simp [circleMap, smul_eq_mul]; ring] at hdef
        refine mul_le_mul (ENNReal.ofReal_le_ofReal hrR.le) ?_ zero_le zero_le
        calc ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), F (z₀ + circleMap 0 r θ)
            = ENNReal.ofReal (2 * Real.pi) * ((ENNReal.ofReal (2 * Real.pi))⁻¹ *
                ∫⁻ θ in Ioc (0 : ℝ) (2 * Real.pi), F (z₀ + circleMap 0 r θ)) := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 Real.two_pi_pos).ne'
                ENNReal.ofReal_ne_top, one_mul]
          _ ≤ ENNReal.ofReal (2 * Real.pi) * F z₀ := mul_le_mul_of_nonneg_left hdef zero_le
      · rw [indicator_of_notMem (fun h ↦ hrR h.2 : r ∉ Ioo (0 : ℝ) R)]
        simp_rw [show ∀ θ : ℝ, g (Complex.polarCoord.symm (r, θ)) = 0 from fun θ ↦ by
          rw [polarCoord_symm_eq_circleMap]
          exact indicator_of_notMem (by
            rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr]; exact hrR) _]; simp
    have hFz₀_lt : F z₀ < ⊤ := by
      dsimp only [F]; lift u z₀ to ℝ using ⟨hu.ne_top (mem_univ z₀), hz₀⟩ with a₀
      rw [← EReal.coe_sub, EReal.real_coe_toENNReal]; exact ENNReal.ofReal_lt_top
    calc ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal r • g (Complex.polarCoord.symm (r, θ))
        ≤ ENNReal.ofReal R * (ENNReal.ofReal (2 * Real.pi) * F z₀) * volume (Ioo (0 : ℝ) R) := by
          refine ((setLIntegral_mono' measurableSet_Ioi fun r hr ↦ by
            simpa only [smul_eq_mul] using hinner_le r hr).trans
            (setLIntegral_le_lintegral _ _)).trans_eq ?_
          rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const]
      _ < ⊤ := by
          rw [Real.volume_Ioo, sub_zero]
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hFz₀_lt)) ENNReal.ofReal_lt_top
  have hae_ne : ∀ᵐ w ∂volume.restrict (ball z₀ R), u w ≠ ⊥ := by
    filter_upwards [ae_lt_top hF_meas hF_ball_lt.ne] with w hw hbot; simp [F, hbot] at hw
  have hsub_int : IntegrableOn (fun w ↦ M - (u w).toReal) (ball z₀ R) volume :=
    ⟨(measurable_const.sub hu_meas.ereal_toReal).aestronglyMeasurable, by
      have hae_en : (fun w ↦ ‖M - (u w).toReal‖ₑ) =ᵐ[volume.restrict (ball z₀ R)] F := by
        filter_upwards [hae_ne, ae_restrict_mem measurableSet_ball] with w hw hwb
        have hcoe : ((u w).toReal : EReal) = u w := EReal.coe_toReal (hu.ne_top (mem_univ w)) hw
        rw [Real.eNorm_eq_ofReal (sub_nonneg.2 (EReal.coe_le_coe_iff.1
          (hcoe.trans_le (hM w (ball_subset_closedBall hwb)))))]
        dsimp only [F]; conv_rhs => rw [← hcoe, ← EReal.coe_sub, EReal.real_coe_toENNReal]
      rw [HasFiniteIntegral, lintegral_congr_ae hae_en]; exact hF_ball_lt⟩
  exact ⟨hae_ne, ((integrableOn_const (C := M) measure_ball_lt_top.ne (by simp)).sub
    hsub_int).congr (ae_of_all _ fun w ↦ by simp)⟩

/-- **Almost-everywhere finiteness of `EReal` subharmonic functions on `ℂ`.** -/
theorem IsPlurisubharmonicOn.ae_ne_bot {u : ℂ → EReal}
    (hu : IsPlurisubharmonicOn u Set.univ) (hne : ∃ z₀, u z₀ ≠ ⊥) :
    ∀ᵐ w ∂volume, u w ≠ ⊥ := by
  obtain ⟨z₀, hz₀⟩ := hne
  have huniv : (Set.univ : Set ℂ) = ⋃ n : ℕ, ball z₀ ((n : ℝ) + 1) := by
    ext w; simp only [mem_univ, mem_iUnion, mem_ball, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_gt (dist w z₀); exact ⟨n, by linarith⟩
  rw [← Measure.restrict_univ (μ := volume), huniv,
    ae_restrict_iff' (MeasurableSet.iUnion fun _ ↦ measurableSet_ball), ae_iff,
    show {w | ¬(w ∈ ⋃ n : ℕ, ball z₀ ((n : ℝ) + 1) → u w ≠ ⊥)} =
      ⋃ n : ℕ, {w | w ∈ ball z₀ ((n : ℝ) + 1) ∧ u w = ⊥} by
      ext w; simp only [mem_ofPred_eq, mem_iUnion, not_imp, not_not]
      exact ⟨fun ⟨⟨n, hn⟩, hb⟩ ↦ ⟨n, hn, hb⟩, fun ⟨n, hn, hb⟩ ↦ ⟨⟨n, hn⟩, hb⟩⟩,
    measure_iUnion_null_iff]
  intro n; have hae := (integrableOn_ball_toReal_and_ae_ne_bot hu hz₀ ((n : ℝ) + 1)).1
  rw [ae_restrict_iff' measurableSet_ball, ae_iff] at hae; simpa [not_imp] using hae

/-- **Local integrability of `EReal` subharmonic functions on `ℂ`.** -/
theorem IsPlurisubharmonicOn.locallyIntegrable_toReal {u : ℂ → EReal}
    (hu : IsPlurisubharmonicOn u Set.univ) (hne : ∃ z₀, u z₀ ≠ ⊥) :
    LocallyIntegrable (fun w ↦ (u w).toReal) volume := by
  obtain ⟨z₀, hz₀⟩ := hne; intro z
  exact ⟨ball z 1, ball_mem_nhds z zero_lt_one,
    (integrableOn_ball_toReal_and_ae_ne_bot hu hz₀ (dist z z₀ + 2)).2.mono_set fun w hw ↦ by
      rw [mem_ball] at hw ⊢; linarith [dist_triangle w z z₀]⟩

private lemma sub_planarPoissonIntegral_eq {f : ℂ → ℝ} {z w : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : CircleIntegrable f z R) (hw : w ∈ ball z R) (M' : ℝ) :
    M' - TauCeti.planarPoissonIntegral f z R w =
      Real.circleAverage (fun ξ ↦ poissonKernel z w ξ * (M' - f ξ)) z R := by
  have h1 := TauCeti.planarPoissonIntegral_sub_const hf (abs_of_pos hR ▸ hw) M'
  have hsm := Real.circleAverage_fun_smul (a := (-1 : ℝ))
    (f := fun ξ ↦ poissonKernel z w ξ * (f ξ - M')) (c := z) (R := R)
  rw [Real.circleAverage_congr_sphere (f₂ := fun ξ ↦ poissonKernel z w ξ * (M' - f ξ))
    fun ξ _ ↦ by simp only [smul_eq_mul]; ring, smul_eq_mul] at hsm; linarith

private lemma circle_toReal_properties {u : ℂ → EReal}
    (hu : IsPlurisubharmonicOn u Set.univ) (hne : ∃ z₀, u z₀ ≠ ⊥) (z : ℂ) {R : ℝ} (hR : 0 < R) :
    (∀ᵐ θ ∂volume.restrict (Ioc (0 : ℝ) (2 * Real.pi)), u (circleMap z R θ) ≠ ⊥) ∧
      CircleIntegrable (fun w ↦ (u w).toReal) z R ∧
      ∀ w ∈ ball z R,
        u w ≤ (TauCeti.planarPoissonIntegral (fun ξ ↦ (u ξ).toReal) z R w : EReal) := by
  have hR_abs : |R| = R := abs_of_pos hR
  obtain ⟨ψ, hψ_lip, hψ_anti, hψ_ge, hψ_lim⟩ :=
    exists_antitone_lipschitz_tendsto_of_upperSemicontinuousOn (isCompact_sphere z R)
      ⟨z + (R : ℂ), by simp [abs_of_pos hR]⟩
      (hu.upperSemicontinuousOn.mono (subset_univ _)) (fun x _ ↦ hu.lt_top (mem_univ x))
  have hψ_cont (k : ℕ) : Continuous (ψ k) := (hψ_lip k).continuous
  have hψ_anti_le {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) (ξ : ℂ) : ψ k₂ ξ ≤ ψ k₁ ξ :=
    antitone_nat_of_succ_le (f := fun n ↦ ψ n ξ) (fun n ↦ hψ_anti n ξ) h
  obtain ⟨M, hM⟩ := (isCompact_sphere z R).exists_bound_of_continuousOn (hψ_cont 0).continuousOn
  let M' : ℝ := max M 0; let μI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have hψ_le_M' (k : ℕ) (ξ : ℂ) (hξ : ξ ∈ sphere z R) : ψ k ξ ≤ M' :=
    (hψ_anti_le (Nat.zero_le k) ξ).trans
      (((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hM ξ hξ)).trans (le_max_left M 0))
  have hu_meas : Measurable u := (upperSemicontinuous_of_psh_univ hu).measurable
  have hlint_u_lt : ∫⁻ θ, ((M' : EReal) - u (circleMap z R θ)).toENNReal ∂μI < ⊤ := by
    obtain ⟨w₀, hw₀_ball, hw₀_ne⟩ : ∃ w₀ ∈ ball z R, u w₀ ≠ ⊥ := by
      have hpos : 0 < volume (ball z R) := isOpen_ball.measure_pos volume (nonempty_ball.2 hR)
      by_contra! hall; exact hpos.ne' (measure_mono_null (fun w hw ↦ hall w hw)
        (by simpa [ae_iff] using hu.ae_ne_bot hne))
    have hw₀_norm : ‖w₀ - z‖ < R := mem_ball_iff_norm.1 hw₀_ball
    let c₀ : ℝ := (R - ‖w₀ - z‖) / (R + ‖w₀ - z‖)
    have hc₀_pos : 0 < c₀ := div_pos (by linarith) (by linarith [norm_nonneg (w₀ - z)])
    have hc₀_le : ∀ ξ ∈ sphere z R, c₀ ≤ poissonKernel z w₀ ξ := fun ξ hξ ↦ by
      rw [poissonKernel_def, mem_sphere_iff_norm.1 hξ, sub_sub_sub_cancel_right]
      have hdist_le : ‖ξ - w₀‖ ≤ R + ‖w₀ - z‖ := by
        calc ‖ξ - w₀‖ = ‖(ξ - z) - (w₀ - z)‖ := by ring_nf
          _ ≤ ‖ξ - z‖ + ‖w₀ - z‖ := norm_sub_le _ _
          _ = R + ‖w₀ - z‖ := by rw [mem_sphere_iff_norm.1 hξ]
      have hden_pos : 0 < ‖ξ - w₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ by
        rw [h] at hξ; exact (mem_sphere_iff_norm.1 hξ).not_lt hw₀_norm))
      have halg : c₀ = (R ^ 2 - ‖w₀ - z‖ ^ 2) / (R + ‖w₀ - z‖) ^ 2 := by
        have hpos : R + ‖w₀ - z‖ ≠ 0 := by linarith [norm_nonneg (w₀ - z)]
        dsimp only [c₀]; field_simp [hpos]; ring
      exact halg.trans_le (div_le_div_of_nonneg_left (by nlinarith [norm_nonneg (w₀ - z)] :
        0 ≤ R ^ 2 - ‖w₀ - z‖ ^ 2) hden_pos (pow_le_pow_left₀ (norm_nonneg _) hdist_le 2))
    let a₀ : ℝ := (u w₀).toReal
    have hlint_k (k : ℕ) : ∫⁻ θ, ENNReal.ofReal (M' - ψ k (circleMap z R θ)) ∂μI ≤
        ENNReal.ofReal (2 * Real.pi * (M' - a₀) / c₀) := by
      have ha₀_le : a₀ ≤ TauCeti.planarPoissonIntegral (ψ k) z R w₀ := EReal.coe_le_coe_iff.1
        ((EReal.coe_toReal (hu.ne_top (mem_univ w₀)) hw₀_ne).trans_le
          (hu.le_planarPoissonIntegral hR (subset_univ _) (hψ_cont k).continuousOn
            (hψ_ge k) w₀ hw₀_ball))
      have hsub_eq := sub_planarPoissonIntegral_eq hR
        (hψ_cont k).continuousOn.circleIntegrable' hw₀_ball M'
      have hK_cont := TauCeti.continuousOn_poissonKernel (c := z) (w := w₀)
        (Set.disjoint_right.mp sphere_disjoint_ball (hR_abs.symm ▸ hw₀_ball))
      have hc_avg_le : c₀ * Real.circleAverage (fun ξ ↦ M' - ψ k ξ) z R ≤ M' - a₀ := by
        rw [← smul_eq_mul, ← Real.circleAverage_fun_smul]
        have hmono : Real.circleAverage (fun ξ ↦ c₀ • (M' - ψ k ξ)) z R ≤
            Real.circleAverage (fun ξ ↦ poissonKernel z w₀ ξ * (M' - ψ k ξ)) z R :=
          Real.circleAverage_mono (continuousOn_const.mul
              (continuousOn_const.sub (hψ_cont k).continuousOn)).circleIntegrable'
            (hK_cont.mul (continuousOn_const.sub (hψ_cont k).continuousOn)).circleIntegrable'
            fun ξ hξ ↦ mul_le_mul_of_nonneg_right (hc₀_le ξ (hR_abs ▸ hξ))
              (sub_nonneg.2 (hψ_le_M' k ξ (hR_abs ▸ hξ)))
        linarith
      have hint_k : Integrable (fun θ ↦ M' - ψ k (circleMap z R θ)) μI :=
        ((continuous_const.sub ((hψ_cont k).comp (continuous_circleMap z R))).intervalIntegrable
          0 (2 * Real.pi)).1
      rw [← ofReal_integral_eq_lintegral_ofReal hint_k
        (ae_of_all _ fun θ ↦ sub_nonneg.2 (hψ_le_M' k _ (circleMap_mem_sphere z hR.le θ)))]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le]
        at hc_avg_le
      rw [le_div_iff₀ hc₀_pos]
      calc (∫ θ, (M' - ψ k (circleMap z R θ)) ∂μI) * c₀
          = 2 * Real.pi * (c₀ * ((2 * Real.pi)⁻¹ * ∫ θ, (M' - ψ k (circleMap z R θ)) ∂μI)) := by
            field_simp [Real.two_pi_pos.ne']
        _ ≤ 2 * Real.pi * (M' - a₀) := mul_le_mul_of_nonneg_left hc_avg_le Real.two_pi_pos.le
    simp_rw [show ∀ θ : ℝ, ((M' : EReal) - u (circleMap z R θ)).toENNReal =
        ⨆ k : ℕ, ENNReal.ofReal (M' - ψ k (circleMap z R θ)) from fun θ ↦ by
      have hinf_eq : (⨅ k : ℕ, (ψ k (circleMap z R θ) : EReal)) = u (circleMap z R θ) :=
        tendsto_nhds_unique
          (tendsto_atTop_iInf fun _ _ h ↦ EReal.coe_le_coe_iff.2 (hψ_anti_le h _))
          (hψ_lim _ (circleMap_mem_sphere z hR.le θ))
      rw [← hinf_eq, EReal.coe_sub_iInf, EReal.toENNReal_iSup]
      exact iSup_congr fun k ↦ by rw [← EReal.coe_sub, EReal.real_coe_toENNReal]]
    have hm_k (k : ℕ) : Measurable fun θ : ℝ ↦ ENNReal.ofReal (M' - ψ k (circleMap z R θ)) :=
      (measurable_const.sub ((hψ_cont k).measurable.comp
        (continuous_circleMap z R).measurable)).ennreal_ofReal
    rw [lintegral_iSup hm_k
      (fun _ _ h θ ↦ ENNReal.ofReal_le_ofReal (sub_le_sub_left (hψ_anti_le h _) M'))]
    exact (iSup_le hlint_k).trans_lt ENNReal.ofReal_lt_top
  have hae_ne : ∀ᵐ θ ∂μI, u (circleMap z R θ) ≠ ⊥ := by
    filter_upwards [ae_lt_top (EReal.continuous_toENNReal.measurable.comp
      (measurable_const.sub (hu_meas.comp (continuous_circleMap z R).measurable)))
      hlint_u_lt.ne] with θ hθ hbot; simp [hbot] at hθ
  have hsub_u_int : Integrable (fun θ ↦ M' - (u (circleMap z R θ)).toReal) μI :=
    ⟨(measurable_const.sub
      (hu_meas.comp (continuous_circleMap z R).measurable).ereal_toReal).aestronglyMeasurable, by
      have hae_en : (fun θ ↦ ‖M' - (u (circleMap z R θ)).toReal‖ₑ) =ᵐ[μI]
          fun θ ↦ ((M' : EReal) - u (circleMap z R θ)).toENNReal := by
        filter_upwards [hae_ne] with θ hθ
        have hξ := circleMap_mem_sphere z hR.le θ
        have hcoe : ((u (circleMap z R θ)).toReal : EReal) = u (circleMap z R θ) :=
          EReal.coe_toReal (hu.ne_top (mem_univ _)) hθ
        rw [Real.eNorm_eq_ofReal (sub_nonneg.2 (EReal.coe_le_coe_iff.1
          (hcoe.trans_le ((hψ_ge 0 _ hξ).trans (EReal.coe_le_coe_iff.2 (hψ_le_M' 0 _ hξ))))))]
        conv_rhs => rw [← hcoe, ← EReal.coe_sub, EReal.real_coe_toENNReal]
      rw [HasFiniteIntegral, lintegral_congr_ae hae_en]; exact hlint_u_lt⟩
  have hu_circ : CircleIntegrable (fun w ↦ (u w).toReal) z R := by
    rw [CircleIntegrable, intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
    exact ((integrableOn_const (C := M') (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
      (by simp)).sub hsub_u_int).congr (ae_of_all _ fun θ ↦ by simp)
  refine ⟨hae_ne, hu_circ, fun w hw ↦ ?_⟩
  have hP_lim : Tendsto (fun k ↦ TauCeti.planarPoissonIntegral (ψ k) z R w) atTop
      (𝓝 (TauCeti.planarPoissonIntegral (fun ξ ↦ (u ξ).toReal) z R w)) := by
    have hK_cont : ContinuousOn (poissonKernel z w) (sphere z |R|) :=
      TauCeti.continuousOn_poissonKernel (Set.disjoint_right.mp sphere_disjoint_ball
        (hR_abs.symm ▸ hw))
    obtain ⟨CK, hCK⟩ := (isCompact_sphere z |R|).exists_bound_of_continuousOn hK_cont
    have hlim_sub : Tendsto (fun k ↦ ∫ θ, poissonKernel z w (circleMap z R θ) *
          (M' - ψ k (circleMap z R θ)) ∂μI) atTop
        (𝓝 (∫ θ, poissonKernel z w (circleMap z R θ) *
          (M' - (u (circleMap z R θ)).toReal) ∂μI)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun θ ↦ max CK 0 * (M' - (u (circleMap z R θ)).toReal))
        (fun k ↦ ((hK_cont.comp_continuous (continuous_circleMap z R) fun θ ↦
          hR_abs.symm ▸ circleMap_mem_sphere z hR.le θ).mul (continuous_const.sub
            ((hψ_cont k).comp (continuous_circleMap z R)))).aestronglyMeasurable)
        (hsub_u_int.const_mul _) (fun k ↦ ?_) (by
          filter_upwards [hae_ne] with θ hθ
          exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (EReal.tendsto_coe.1
            ((EReal.coe_toReal (hu.ne_top (mem_univ _)) hθ).symm ▸
              hψ_lim _ (circleMap_mem_sphere z hR.le θ)))))
      filter_upwards [hae_ne] with θ hθ
      have hξ := circleMap_mem_sphere z hR.le θ
      have hK_nn := TauCeti.poissonKernel_nonneg ((mem_ball_iff_norm.1 hw).le.trans
        (mem_sphere_iff_norm.1 hξ).ge)
      have hK_le : poissonKernel z w (circleMap z R θ) ≤ max CK 0 := (le_abs_self _).trans
        ((by simpa [Real.norm_eq_abs] using hCK _ (hR_abs.symm ▸ hξ) :
          |poissonKernel z w (circleMap z R θ)| ≤ CK).trans (le_max_left CK 0))
      have hge_u : (u (circleMap z R θ)).toReal ≤ ψ k (circleMap z R θ) := EReal.coe_le_coe_iff.1
        ((EReal.coe_toReal (hu.ne_top (mem_univ _)) hθ).trans_le (hψ_ge k _ hξ))
      have hle_M : ψ k (circleMap z R θ) ≤ M' := hψ_le_M' k _ hξ
      rw [Real.norm_of_nonneg (mul_nonneg hK_nn (sub_nonneg.2 hle_M))]
      exact mul_le_mul hK_le (sub_le_sub_left hge_u M') (sub_nonneg.2 hle_M) (le_max_right CK 0)
    have heq_P (f : ℂ → ℝ) (hf : CircleIntegrable f z R) :
        TauCeti.planarPoissonIntegral f z R w = M' - (2 * Real.pi)⁻¹ *
          ∫ θ, poissonKernel z w (circleMap z R θ) * (M' - f (circleMap z R θ)) ∂μI := by
      have h1 := sub_planarPoissonIntegral_eq hR hf hw M'
      rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le]
        at h1; linarith
    rw [heq_P _ hu_circ]; simp_rw [fun k ↦ heq_P (ψ k) (hψ_cont k).continuousOn.circleIntegrable']
    exact tendsto_const_nhds.sub (hlim_sub.const_mul _)
  exact ge_of_tendsto (EReal.tendsto_coe.2 hP_lim) (Eventually.of_forall fun k ↦
    hu.le_planarPoissonIntegral hR (subset_univ _) (hψ_cont k).continuousOn (hψ_ge k) w hw)

/-- **Circle integrability of `EReal` subharmonic functions on `ℂ`.** -/
theorem IsPlurisubharmonicOn.circleIntegrable_toReal {u : ℂ → EReal}
    (hu : IsPlurisubharmonicOn u Set.univ) (hne : ∃ z₀, u z₀ ≠ ⊥) (z : ℂ) {R : ℝ} (hR : 0 < R) :
    CircleIntegrable (fun w ↦ (u w).toReal) z R := (circle_toReal_properties hu hne z hR).2.1

/-- **Poisson integral domination for `EReal` subharmonic functions on `ℂ`.** -/
theorem IsPlurisubharmonicOn.le_planarPoissonIntegral_toReal {u : ℂ → EReal}
    (hu : IsPlurisubharmonicOn u Set.univ) (hne : ∃ z₀, u z₀ ≠ ⊥) {z w : ℂ} {R : ℝ} (hR : 0 < R)
    (hw : w ∈ ball z R) :
    u w ≤ (TauCeti.planarPoissonIntegral (fun ξ ↦ (u ξ).toReal) z R w : EReal) :=
  (circle_toReal_properties hu hne z hR).2.2 w hw

private lemma planarPoissonIntegral_center (f : ℂ → ℝ) (z : ℂ) {R : ℝ} (hR : 0 < R) :
    TauCeti.planarPoissonIntegral f z R z = Real.circleAverage f z R := by
  rw [TauCeti.planarPoissonIntegral_def]; refine Real.circleAverage_congr_sphere fun ξ hξ ↦ ?_
  have hnorm : ‖ξ - z‖ = R := by simpa [abs_of_pos hR] using mem_sphere_iff_norm.1 hξ
  change poissonKernel z z ξ * f ξ = f ξ
  rw [poissonKernel_def, sub_self, norm_zero, sub_zero, hnorm, zero_pow two_ne_zero, sub_zero,
    div_self (pow_ne_zero 2 hR.ne'), one_mul]

/-- **Mean-value inequality for `EReal` subharmonic functions on `ℂ`.** -/
private theorem IsPlurisubharmonicOn.le_circleAverage_toReal {u : ℂ → EReal}
    (hu : IsPlurisubharmonicOn u Set.univ) (hne : ∃ z₀, u z₀ ≠ ⊥) (z : ℂ) {R : ℝ} (hR : 0 < R) :
    u z ≤ ((Real.circleAverage (fun w ↦ (u w).toReal) z R : ℝ) : EReal) :=
  planarPoissonIntegral_center _ z hR ▸ hu.le_planarPoissonIntegral_toReal hne hR (mem_ball_self hR)

/-- **Monotonicity of circle averages for `EReal` subharmonic functions on `ℂ`.** -/
theorem IsPlurisubharmonicOn.circleAverage_toReal_mono {u : ℂ → EReal}
    (hu : IsPlurisubharmonicOn u Set.univ) (hne : ∃ z₀, u z₀ ≠ ⊥) (z : ℂ) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂) :
    Real.circleAverage (fun w ↦ (u w).toReal) z r₁ ≤
      Real.circleAverage (fun w ↦ (u w).toReal) z r₂ := by
  rcases hle.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hr₂ : 0 < r₂ := hr₁.trans hlt
    obtain ⟨hae₁, hci₁, -⟩ := circle_toReal_properties hu hne z hr₁
    obtain ⟨-, hci₂, hP₂⟩ := circle_toReal_properties hu hne z hr₂
    let P : ℂ → ℝ := TauCeti.planarPoissonIntegral (fun ξ ↦ (u ξ).toReal) z r₂
    have hP_harm : HarmonicOnNhd P (closedBall z |r₁|) :=
      (TauCeti.harmonicOnNhd_planarPoissonIntegral hci₂).mono fun w hw ↦ by
        rw [mem_compl_iff, mem_sphere_iff_norm, abs_of_pos hr₂]
        rw [mem_closedBall_iff_norm, abs_of_pos hr₁] at hw; linarith
    refine le_trans ?_ (hP_harm.circleAverage_eq.trans (planarPoissonIntegral_center _ z hr₂)).le
    rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul,
      intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
    refine mul_le_mul_of_nonneg_left (integral_mono_ae
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).1 hci₁)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le).1
        (hP_harm.continuousOn.mono sphere_subset_closedBall).circleIntegrable') ?_)
      (inv_nonneg.2 Real.two_pi_pos.le)
    filter_upwards [hae₁] with θ hθ
    exact EReal.coe_le_coe_iff.1 ((EReal.coe_toReal (hu.ne_top (mem_univ _)) hθ).trans_le
      (hP₂ _ (by
        rw [mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hr₁]
        exact hlt)))

end SubharmonicPotentialTheory

/-! ### Global Smooth Radial Mollification of `EReal` Subharmonic Functions on `ℂ` -/

section RadialMollification

private noncomputable def unitBump1D : ContDiffBump (0 : ℝ) :=
  { rIn := 1 / 4, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }

private noncomputable def radBump1D (w : ℂ) : ℝ := unitBump1D (‖w‖ ^ 2)

private noncomputable def radKern1D (w : ℂ) : ℝ := radBump1D w / ∫ t : ℂ, radBump1D t ∂volume

private noncomputable def radKernScaled (ε : ℝ) (w : ℂ) : ℝ := (ε ^ 2)⁻¹ * radKern1D (ε⁻¹ • w)

private noncomputable def subharmonicMollify (u : ℂ → EReal) (ε : ℝ) (z : ℂ) : ℝ :=
  ∫ w : ℂ, radKernScaled ε w * (u (z - w)).toReal ∂volume

private lemma tsupport_radBump1D_subset : tsupport radBump1D ⊆ closedBall (0 : ℂ) 1 :=
  closure_minimal (fun w hw ↦ by
    rw [mem_closedBall_zero_iff]; by_contra hlt
    refine Function.mem_support.1 hw (unitBump1D.zero_of_le_dist ?_)
    rw [dist_zero_right, Real.norm_of_nonneg (sq_nonneg ‖w‖)]
    change 1 ≤ ‖w‖ ^ 2; nlinarith [le_of_not_ge hlt]) isClosed_closedBall

private lemma integral_radBump1D_pos : 0 < ∫ w : ℂ, radBump1D w ∂volume := by
  have hsm : ContDiff ℝ ∞ radBump1D := unitBump1D.contDiff.comp (contDiff_norm_sq ℂ)
  have hcpt := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) 1)
    ((subset_tsupport _).trans tsupport_radBump1D_subset)
  exact MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hsm.continuous
    (hsm.continuous.integrable_of_hasCompactSupport hcpt) (fun _ ↦ unitBump1D.nonneg) (by
      have h0 : radBump1D 0 = 1 := by
        simp only [radBump1D, norm_zero, zero_pow two_ne_zero]
        exact unitBump1D.one_of_mem_closedBall (mem_closedBall_self unitBump1D.rIn_pos.le)
      rw [h0]; exact one_ne_zero)

private lemma contDiff_radKernScaled (ε : ℝ) : ContDiff ℝ ∞ (radKernScaled ε) :=
  contDiff_const.mul (((unitBump1D.contDiff.comp (contDiff_norm_sq ℂ)).div_const _).comp
    (contDiff_const_smul ε⁻¹))

private lemma radKernScaled_nonneg (ε : ℝ) (w : ℂ) : 0 ≤ radKernScaled ε w :=
  mul_nonneg (inv_nonneg.2 (sq_nonneg ε)) (div_nonneg unitBump1D.nonneg integral_radBump1D_pos.le)

private lemma tsupport_radKernScaled_subset {ε : ℝ} (hε : 0 < ε) :
    tsupport (radKernScaled ε) ⊆ closedBall (0 : ℂ) ε :=
  closure_minimal (fun w hw ↦ by
    have hle := mem_closedBall_zero_iff.1 (tsupport_radBump1D_subset (subset_tsupport radBump1D
      fun h0 ↦ Function.mem_support.1 hw (by
        rw [radKernScaled, radKern1D, h0, zero_div, mul_zero])))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hε.le)] at hle
    exact mem_closedBall_zero_iff.2 ((inv_mul_le_one₀ hε).1 hle)) isClosed_closedBall

private lemma hasCompactSupport_radKernScaled {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (radKernScaled ε) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε)
    ((subset_tsupport _).trans (tsupport_radKernScaled_subset hε))

private lemma radKernScaled_eq_zero_of_notMem {ε : ℝ} (hε : 0 < ε) {w : ℂ}
    (hw : w ∉ closedBall (0 : ℂ) ε) : radKernScaled ε w = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm ↦ hw (tsupport_radKernScaled_subset hε hm)

private lemma integral_radKernScaled {ε : ℝ} (hε : 0 < ε) :
    ∫ w : ℂ, radKernScaled ε w ∂volume = 1 := by
  have hk1 : ∫ w : ℂ, radKern1D w ∂volume = 1 := by
    simp only [radKern1D, integral_div]; exact div_self integral_radBump1D_pos.ne'
  simp only [radKernScaled, integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume radKern1D hε.le,
    Complex.finrank_real_complex, smul_eq_mul, hk1, mul_one,
    inv_mul_cancel₀ (pow_ne_zero 2 hε.ne')]

private lemma integrable_radKernScaled_mul_of_integrableOn {g : ℂ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hg : IntegrableOn g (closedBall (0 : ℂ) ε) volume) :
    Integrable (fun w : ℂ ↦ radKernScaled ε w * g w) volume := by
  rw [show (fun w : ℂ ↦ radKernScaled ε w * g w) =
      (closedBall (0 : ℂ) ε).indicator (fun w ↦ radKernScaled ε w * g w) by
    ext w; by_cases hw : w ∈ closedBall (0 : ℂ) ε
    · simp only [indicator_of_mem hw]
    · simp only [indicator_of_notMem hw, radKernScaled_eq_zero_of_notMem hε hw, zero_mul],
    integrable_indicator_iff measurableSet_closedBall]
  exact hg.continuousOn_mul (contDiff_radKernScaled ε).continuous.continuousOn
    (isCompact_closedBall 0 ε)

private lemma integrable_radKernScaled_mul_sub {f : ℂ → ℝ} (hf_loc : LocallyIntegrable f volume)
    {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    Integrable (fun w : ℂ ↦ radKernScaled ε w * f (z - w)) volume :=
  integrable_radKernScaled_mul_of_integrableOn hε (by
    rw [← show (fun w : ℂ ↦ z - w) ⁻¹' closedBall z ε = closedBall (0 : ℂ) ε by
      ext w; simp [mem_closedBall, dist_eq_norm]]
    exact ((Measure.measurePreserving_sub_left volume z).integrableOn_comp_preimage
      (measurableEmbedding_subLeft z)).2 (hf_loc.integrableOn_isCompact (isCompact_closedBall z ε)))

private lemma subharmonicMollify_polar {f : ℂ → ℝ} (hf_meas : Measurable f)
    (hf_loc : LocallyIntegrable f volume) {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    IntegrableOn (fun s : ℝ ↦
        (2 * Real.pi * s * radKern1D (s : ℂ)) * Real.circleAverage f z (ε * s)) (Ioi 0) volume ∧
      (∫ w : ℂ, radKernScaled ε w * f (z - w) ∂volume) =
        ∫ s in Ioi (0 : ℝ),
          (2 * Real.pi * s * radKern1D (s : ℂ)) * Real.circleAverage f z (ε * s) := by
  let F : ℂ → ℝ := fun w ↦ radKernScaled ε w * f (z + w)
  have hneg : ∫ w : ℂ, radKernScaled ε w * f (z - w) ∂volume = ∫ w : ℂ, F w ∂volume := by
    rw [← integral_neg_eq_self F]
    exact integral_congr_ae (ae_of_all _ fun w ↦ by
      simp only [F, radKernScaled, radKern1D, radBump1D, smul_neg, norm_neg, sub_eq_add_neg])
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  have hF_int : Integrable F volume := integrable_radKernScaled_mul_of_integrableOn hε (by
    rw [← show (fun w : ℂ ↦ z + w) ⁻¹' closedBall z ε = closedBall (0 : ℂ) ε by
      ext w; simp [mem_closedBall, dist_eq_norm]]
    exact ((measurePreserving_add_left volume z).integrableOn_comp_preimage
      (measurableEmbedding_addLeft z)).2 (hf_loc.integrableOn_isCompact (isCompact_closedBall z ε)))
  have hprod_int' : Integrable (fun p : ℝ × ℝ ↦ p.1 • F (Complex.polarCoord.symm p))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← htarget]
    refine ⟨(measurable_fst.smul (((contDiff_radKernScaled ε).continuous.measurable.mul
      (hf_meas.comp (measurable_const.add measurable_id))).comp
        continuous_complex_polarCoord_symm.measurable)).aestronglyMeasurable, ?_⟩
    have hae : (fun p : ℝ × ℝ ↦ ‖p.1 • F (Complex.polarCoord.symm p)‖ₑ) =ᵐ[
        volume.restrict polarCoord.target]
        fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 • ‖F (Complex.polarCoord.symm p)‖ₑ := by
      filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with p hp
      rw [eNorm_smul, Real.eNorm_eq_ofReal (le_of_lt hp.1), smul_eq_mul]
    rw [HasFiniteIntegral, lintegral_congr_ae hae, Complex.lintegral_comp_polarCoord_symm
      (fun w ↦ ‖F w‖ₑ)]
    exact hF_int.2
  let H : ℝ → ℝ := fun r ↦ ∫ θ in Ioo (-Real.pi) Real.pi, r • F (Complex.polarCoord.symm (r, θ))
  have hH_int : IntegrableOn H (Ioi 0) volume := hprod_int'.integral_prod_left
  have hH_eq : ∀ r ∈ Ioi (0 : ℝ), H r =
      (2 * Real.pi * r * (ε ^ 2)⁻¹ * radKern1D ((ε⁻¹ * r : ℝ) : ℂ)) *
        Real.circleAverage f z r := fun r hr ↦ by
    have hpt : ∀ θ : ℝ, r • F (Complex.polarCoord.symm (r, θ)) =
        (r * (ε ^ 2)⁻¹ * radKern1D ((ε⁻¹ * r : ℝ) : ℂ)) * f (circleMap z r θ) := fun θ ↦ by
      rw [polarCoord_symm_eq_circleMap]
      have hnorm : ‖ε⁻¹ • circleMap 0 r θ‖ = ‖((ε⁻¹ * r : ℝ) : ℂ)‖ := by
        rw [norm_smul, norm_circleMap_zero, Real.norm_of_nonneg (inv_nonneg.2 hε.le),
          abs_of_pos hr, Complex.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hε.le) hr.le)]
      have hcm : z + circleMap 0 r θ = circleMap z r θ := by simp [circleMap]
      simp only [F, radKernScaled, radKern1D, radBump1D, smul_eq_mul, hnorm, hcm]; ring
    have hθ_int : ∫ θ in Ioo (-Real.pi) Real.pi, f (circleMap z r θ) =
        2 * Real.pi * Real.circleAverage f z r := by
      rw [setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
      have hshift := (show Function.Periodic (fun θ : ℝ ↦ f (circleMap z r θ)) (2 * Real.pi) from
        fun θ ↦ by dsimp only; rw [periodic_circleMap z r θ]).intervalIntegral_add_eq (-Real.pi) 0
      rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
      rw [hshift, Real.circleAverage_def, smul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
    simp_rw [H, hpt, integral_const_mul, hθ_int]; ring
  have hscale_congr : (fun s : ℝ ↦ ε * H (ε * s)) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      fun s : ℝ ↦ (2 * Real.pi * s * radKern1D (s : ℂ)) * Real.circleAverage f z (ε * s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [hH_eq (ε * s) (mul_pos hε hs), show ε⁻¹ * (ε * s) = s by field_simp [hε.ne']]
    field_simp [hε.ne']
  refine ⟨(((integrableOn_Ioi_comp_mul_left_iff H 0 hε).2
    (by simpa [mul_zero] using hH_int)).const_mul ε).congr hscale_congr, ?_⟩
  rw [hneg, ← Complex.integral_comp_polarCoord_symm F, htarget, Measure.volume_eq_prod,
    ← Measure.prod_restrict, MeasureTheory.integral_prod _ hprod_int',
    show (∫ r in Ioi (0 : ℝ), H r) = ∫ r in Ioi (ε * 0), H r by simp [mul_zero],
    ← integral_comp_mul_left_Ioi' H 0 hε, smul_eq_mul, ← integral_const_mul]
  exact integral_congr_ae hscale_congr

private lemma isPlurisubharmonicOn_subharmonicMollify {u : ℂ → EReal}
    (hu : IsPlurisubharmonicOn u Set.univ) (hne : ∃ z₀, u z₀ ≠ ⊥) {ε : ℝ} (hε : 0 < ε) :
    IsPlurisubharmonicOn (fun z ↦ (subharmonicMollify u ε z : EReal)) Set.univ := by
  have hu_loc := hu.locallyIntegrable_toReal hne
  have hu_sm : ContDiff ℝ ∞ (subharmonicMollify u ε) :=
    (hasCompactSupport_radKernScaled hε).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_radKernScaled ε) hu_loc
  have hu_meas : Measurable (fun w : ℂ ↦ (u w).toReal) :=
    (upperSemicontinuous_of_psh_univ hu).measurable.ereal_toReal
  refine (isPlurisubharmonicOn_coe_iff hu_sm.continuous.continuousOn).2 fun z _ v _ ↦ ?_
  by_cases hv : v = 0
  · subst hv; simp [Real.circleAverage_const]
  · let μI : Measure ℝ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
    let G : ℝ × ℂ → ℝ := fun p ↦ radKernScaled ε p.2 * (u (z + circleMap 0 1 p.1 • v - p.2)).toReal
    have hG_meas : Measurable G :=
      ((contDiff_radKernScaled ε).continuous.measurable.comp measurable_snd).mul
        (hu_meas.comp ((measurable_const.add
          (((continuous_circleMap 0 1).measurable.comp measurable_fst).smul measurable_const)).sub
            measurable_snd))
    have hG_int : Integrable G (μI.prod volume) := by
      refine ⟨hG_meas.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod _ hG_meas.eNorm.aemeasurable]
      obtain ⟨Cρ, hCρ⟩ := (isCompact_closedBall (0 : ℂ) ε).exists_bound_of_continuousOn
        (contDiff_radKernScaled ε).continuous.continuousOn
      let C : ℝ := max Cρ 0; let B : ℝ≥0∞ := ∫⁻ y in closedBall z (ε + ‖v‖), ‖(u y).toReal‖ₑ ∂volume
      have hB_lt : B < ⊤ := (hu_loc.integrableOn_isCompact (isCompact_closedBall z (ε + ‖v‖))).2
      have hinner (θ : ℝ) : ∫⁻ w : ℂ, ‖G (θ, w)‖ₑ ∂volume ≤ ENNReal.ofReal C * B := by
        let cθ : ℂ := z + circleMap 0 1 θ • v
        have hm_ind : Measurable fun w : ℂ ↦
            (closedBall (0 : ℂ) ε).indicator (fun w ↦ ‖(u (cθ - w)).toReal‖ₑ) w :=
          (hu_meas.comp (measurable_const.sub measurable_id)).eNorm.indicator
            measurableSet_closedBall
        calc ∫⁻ w : ℂ, ‖G (θ, w)‖ₑ ∂volume
            ≤ ENNReal.ofReal C *
                ∫⁻ w in closedBall (0 : ℂ) ε, ‖(u (cθ - w)).toReal‖ₑ ∂volume := by
              rw [← lintegral_indicator measurableSet_closedBall, ← lintegral_const_mul _ hm_ind]
              refine lintegral_mono fun w ↦ ?_
              by_cases hw : w ∈ closedBall (0 : ℂ) ε
              · rw [indicator_of_mem hw]; simp only [G, cθ, eNorm_mul]
                refine mul_le_mul_of_nonneg_right ?_ zero_le
                rw [Real.eNorm_eq_ofReal (radKernScaled_nonneg ε w)]
                exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans
                  ((by simpa [Real.norm_eq_abs] using hCρ w hw :
                    |radKernScaled ε w| ≤ Cρ).trans (le_max_left Cρ 0)))
              · rw [indicator_of_notMem hw, mul_zero]
                simp [G, radKernScaled_eq_zero_of_notMem hε hw]
          _ = ENNReal.ofReal C * ∫⁻ y in closedBall cθ ε, ‖(u y).toReal‖ₑ ∂volume := by
              congr 1; rw [← lintegral_indicator measurableSet_closedBall,
                ← lintegral_indicator measurableSet_closedBall,
                ← lintegral_sub_left_eq_self (fun y ↦ (closedBall cθ ε).indicator
                  (fun y ↦ ‖(u y).toReal‖ₑ) y) cθ]
              exact lintegral_congr fun w ↦ by
                have hiff : cθ - w ∈ closedBall cθ ε ↔ w ∈ closedBall (0 : ℂ) ε := by
                  simp [mem_closedBall, dist_eq_norm]
                by_cases hw : w ∈ closedBall (0 : ℂ) ε <;> simp [hw, hiff]
          _ ≤ ENNReal.ofReal C * B := mul_le_mul_of_nonneg_left (lintegral_mono_set fun y hy ↦ by
              rw [mem_closedBall] at hy ⊢; exact (dist_triangle y cθ z).trans (add_le_add hy (by
                simp [cθ, dist_eq_norm, norm_circleMap_zero]))) zero_le
      calc ∫⁻ θ, ∫⁻ w, ‖G (θ, w)‖ₑ ∂volume ∂μI
          ≤ ENNReal.ofReal C * B * volume (Ioc (0 : ℝ) (2 * Real.pi)) :=
            (lintegral_mono hinner).trans_eq (by rw [lintegral_const]; simp [μI])
        _ < ⊤ := by
            rw [Real.volume_Ioc, sub_zero]
            exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB_lt)
              ENNReal.ofReal_lt_top
    rw [Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    change subharmonicMollify u ε z ≤ (2 * Real.pi)⁻¹ * ∫ θ, ∫ w, G (θ, w) ∂volume ∂μI
    rw [MeasureTheory.integral_integral_swap hG_int, ← integral_const_mul]
    have hrhs_eq : (fun w : ℂ ↦ (2 * Real.pi)⁻¹ * ∫ θ, G (θ, w) ∂μI) =
        fun w : ℂ ↦ radKernScaled ε w * Real.circleAverage (fun y ↦ (u y).toReal) (z - w) ‖v‖ := by
      ext w
      simp only [G, show ∀ θ : ℝ, z + circleMap 0 1 θ • v - w = (z - w) + circleMap 0 1 θ • v from
        fun θ ↦ by ring, integral_const_mul]
      rw [← mul_assoc, mul_comm (2 * Real.pi)⁻¹, mul_assoc, ← circleAverage_affine_eq (z - w) v,
        Real.circleAverage_def, smul_eq_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rw [hrhs_eq]
    refine integral_mono_ae (integrable_radKernScaled_mul_sub hu_loc hε z)
      (by rw [← hrhs_eq]; exact hG_int.integral_prod_right.const_mul _) ?_
    filter_upwards [(Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving.ae
      (hu.ae_ne_bot hne)] with w hw
    exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.1
      ((EReal.coe_toReal (hu.ne_top (mem_univ _)) hw).trans_le
        (hu.le_circleAverage_toReal hne (z - w) (norm_pos_iff.2 hv)))) (radKernScaled_nonneg ε w)

/-- **Global smooth radial mollification of `EReal` subharmonic functions on `ℂ`.**
For any `u : ℂ → EReal` plurisubharmonic on `Set.univ` and not identically `⊥`, there exists a
family `U : ℝ → ℂ → ℝ` such that for all `0 < ε`, `U ε` is `C^∞`, plurisubharmonic on `Set.univ`,
dominates `u`, increases monotonically with `ε`, and decreases pointwise to `u` along
`ε_n = (n + 1)⁻¹`. -/
theorem exists_contDiff_subharmonic_mollification {u : ℂ → EReal}
    (hu : IsPlurisubharmonicOn u Set.univ) (hne : ∃ z₀, u z₀ ≠ ⊥) :
    ∃ U : ℝ → ℂ → ℝ, (∀ ε, 0 < ε → ContDiff ℝ ∞ (U ε)) ∧
      (∀ ε, 0 < ε → IsPlurisubharmonicOn (fun z ↦ (U ε z : EReal)) Set.univ) ∧
      (∀ ε, 0 < ε → ∀ z, u z ≤ (U ε z : EReal)) ∧
      (∀ ε₁ ε₂, 0 < ε₁ → ε₁ ≤ ε₂ → ∀ z, U ε₁ z ≤ U ε₂ z) ∧
      (∀ z, Tendsto (fun n : ℕ ↦ (U ((n : ℝ) + 1)⁻¹ z : EReal)) atTop (𝓝 (u z))) := by
  have hu_loc := hu.locallyIntegrable_toReal hne; have hu_usc := upperSemicontinuous_of_psh_univ hu
  have hu_meas : Measurable (fun w : ℂ ↦ (u w).toReal) := hu_usc.measurable.ereal_toReal
  have hwt_nn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ 2 * Real.pi * s * radKern1D (s : ℂ) := fun s hs ↦
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (le_of_lt hs))
      (div_nonneg unitBump1D.nonneg integral_radBump1D_pos.le)
  have hge (ε : ℝ) (hε : 0 < ε) (z : ℂ) : u z ≤ (subharmonicMollify u ε z : EReal) := by
    rcases eq_bot_or_bot_lt (u z) with hbot | hbot
    · simp [hbot]
    · lift u z to ℝ using ⟨hu.ne_top (mem_univ z), hbot.ne'⟩ with a ha
      rw [EReal.coe_le_coe_iff, subharmonicMollify]
      obtain ⟨hint, heq⟩ := subharmonicMollify_polar hu_meas hu_loc hε z
      obtain ⟨hw_int, hw_one⟩ := subharmonicMollify_polar (f := fun _ : ℂ ↦ (1 : ℝ))
        measurable_const (locallyIntegrable_const (1 : ℝ)) zero_lt_one 0
      simp only [Real.circleAverage_const, mul_one, integral_radKernScaled zero_lt_one]
        at hw_int hw_one
      rw [heq, ← one_mul a, hw_one, ← integral_mul_const]
      exact setIntegral_mono_on (hw_int.mul_const a) hint measurableSet_Ioi fun s hs ↦
        mul_le_mul_of_nonneg_left
          (EReal.coe_le_coe_iff.1 (ha ▸ hu.le_circleAverage_toReal hne z (mul_pos hε hs)))
          (hwt_nn s hs)
  refine ⟨subharmonicMollify u,
    fun ε hε ↦ (hasCompactSupport_radKernScaled hε).contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (contDiff_radKernScaled ε) hu_loc,
    fun ε hε ↦ isPlurisubharmonicOn_subharmonicMollify hu hne hε, hge,
    fun ε₁ ε₂ hε₁ hle z ↦ ?_, fun z ↦ tendsto_order.2
      ⟨fun b hb ↦ Eventually.of_forall fun n ↦ hb.trans_le (hge _ (by positivity) z),
        fun a ha ↦ ?_⟩⟩
  · obtain ⟨hint₁, heq₁⟩ := subharmonicMollify_polar hu_meas hu_loc hε₁ z
    obtain ⟨hint₂, heq₂⟩ := subharmonicMollify_polar hu_meas hu_loc (hε₁.trans_le hle) z
    rw [subharmonicMollify, subharmonicMollify, heq₁, heq₂]
    exact setIntegral_mono_on hint₁ hint₂ measurableSet_Ioi fun s hs ↦
      mul_le_mul_of_nonneg_left (hu.circleAverage_toReal_mono hne z (mul_pos hε₁ hs)
        (mul_le_mul_of_nonneg_right hle (le_of_lt hs))) (hwt_nn s hs)
  · obtain ⟨q, hq₁, hq₂⟩ := EReal.exists_rat_btwn_of_lt ha; let r : ℝ := (q : ℝ)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1
      (hu_usc z (r : EReal) (by exact_mod_cast hq₁))
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
    refine (eventually_ge_atTop N).mono fun n hn ↦ ?_
    let ε : ℝ := ((n : ℝ) + 1)⁻¹; have hε_pos : 0 < ε := by positivity
    have hε_lt : ε < δ := by
      have h1 : ε < δ / 2 := by
        dsimp only [ε]; rw [inv_lt_comm₀ (by positivity) (half_pos hδ_pos), inv_div]
        linarith [hN, (Nat.cast_le (α := ℝ)).2 hn]
      linarith
    have hle_r : subharmonicMollify u ε z ≤ r := by
      rw [← one_mul r, ← integral_radKernScaled hε_pos, ← integral_mul_const]
      refine integral_mono_ae (integrable_radKernScaled_mul_sub hu_loc hε_pos z)
        (((contDiff_radKernScaled ε).continuous.integrable_of_hasCompactSupport
          (hasCompactSupport_radKernScaled hε_pos)).mul_const r) ?_
      filter_upwards [(Measure.measurePreserving_sub_left volume z).quasiMeasurePreserving.ae
        (hu.ae_ne_bot hne)] with w hw
      by_cases hwb : w ∈ closedBall (0 : ℂ) ε
      · refine mul_le_mul_of_nonneg_left ?_ (radKernScaled_nonneg ε w)
        have hdist : dist (z - w) z < δ := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          exact (mem_closedBall_zero_iff.1 hwb).trans_lt hε_lt
        exact EReal.coe_le_coe_iff.1
          ((EReal.coe_toReal (hu.ne_top (mem_univ _)) hw).trans_le (hδ hdist).le)
      · simp [radKernScaled_eq_zero_of_notMem hε_pos hwb]
    exact (EReal.coe_le_coe_iff.2 hle_r).trans_lt (by exact_mod_cast hq₂)

end RadialMollification

end Complex
