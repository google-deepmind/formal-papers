module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.Diffusion.LocalAdditiveSDE
public import PaperLib.Probability.ReversibleDiffusion.Basic
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

import PaperLib.Probability.ReversibleDiffusion.Ergodicity
import PaperLib.Probability.ReversibleDiffusion.Lyapunov
import PaperLib.Probability.ReversibleDiffusion.LyonsZheng
import PaperLib.Probability.ReversibleDiffusion.Realization
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Bounded-Interval Ergodic Diffusions via Speed-Density Calculus and Lamperti Lift

This module establishes stationary probability existence, interval-supported uniqueness, and
continuous-time total-variation ergodicity for one-dimensional diffusions on bounded open intervals
`(l, r)` via symmetric divergence-form calculus on `EuclideanSpace ℝ (Fin 1)` and the $C^2$
bounded-interval Lamperti diffeomorphism from
`PaperLib.Probability.Diffusion.LocalAdditiveSDE`:

1. **One-dimensional `IsLocHolderHessian` and symmetric divergence-form identities**:
   `ProbabilityTheory.isLocHolderHessian_comp_fin_one`,
   `ProbabilityTheory.isLocHolderHessian_comp_fin_one_of_contDiff_three`,
   `ProbabilityTheory.contDiff_exp_two_integral`,
   `ProbabilityTheory.isLocHolderHessian_exp_two_integral_fin_one`,
   `ProbabilityTheory.divFormDrift_exp_two_integral_fin_one`, and
   `ProbabilityTheory.divFormGenerator_exp_two_integral_fin_one` (under standard Lean axioms).
2. **Speed-density integrability under restoring endpoint drifts**:
   `ProbabilityTheory.integrable_exp_two_integral_of_eventually_ge_pos_le_neg` proves Lebesgue
   integrability of $y \mapsto \exp(2 \int_0^y \tilde{b}(u)\,\mathrm{d}u)$ whenever continuous
   $\tilde{b}$ is bounded below by $c_- > 0$ near $-\infty$ and bounded above by $-c_+ < 0$ near
   $+\infty$ (under standard Lean axioms).
3. **Bounded-interval Lamperti ergodic diffusion existence** (`@[megatheorem_corollary]`):
   `ProbabilityTheory.exists_boundedInterval_ergodic_diffusion` lifts the non-explosive reversible
   diffusion on `EuclideanSpace ℝ (Fin 1)` through `ProbabilityTheory.boundedIntervalLampertiInv`
   onto `(l, r)`, yielding a strongly predictable `(l, r)`-valued Brownian `IsItoProcess`, Markov
   semigroup `κ`, unique `(l, r)`-supported invariant probability `μ_inf`, and total-variation
   convergence `tvDist (P.map (X t)) μ_inf → 0`.
4. **Unmarked witnesses (under standard Lean axioms)**:
   `ProbabilityTheory.isLocHolderHessian_gaussian_fin_one` and
   `ProbabilityTheory.not_integrable_exp_two_integral_zero`.

## References

* Sebastian Builes, Jhoana P Romero-Leiton, Leon A. Valencia, *A comparative study of three
  mathematical approaches applied to the reversal of AMR*, arXiv:2411.05235 (2024) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

/-! ### 1. One-Dimensional `IsLocHolderHessian` and Symmetric Generator Identities -/

section FinOneCalculus

private def finOneProjCLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ where
  toFun z := z 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0

private lemma eucPartial_finOneProj (i : Fin 1) (z : EuclideanSpace ℝ (Fin 1)) :
    eucPartial i (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) z = 1 := by
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  change fderiv ℝ finOneProjCLM z (EuclideanSpace.single 0 1) = 1
  rw [finOneProjCLM.fderiv]
  change (EuclideanSpace.single 0 (1 : ℝ)) 0 = 1
  simp

private lemma eucPartial_comp_finOne {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    (i : Fin 1) (z : EuclideanSpace ℝ (Fin 1)) :
    eucPartial i (fun w : EuclideanSpace ℝ (Fin 1) ↦ g (w 0)) z = deriv g (z 0) := by
  change eucPartial i (fun w ↦ g (finOneProjCLM w)) z = _
  rw [eucPartial_comp_scalar i (hg (z 0)) finOneProjCLM.differentiableAt]
  change deriv g (z 0) * eucPartial i (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) z = _
  rw [eucPartial_finOneProj i z, mul_one]

private lemma eucHessian_comp_finOne {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (i j : Fin 1) (z : EuclideanSpace ℝ (Fin 1)) :
    eucHessian i j (fun w : EuclideanSpace ℝ (Fin 1) ↦ g (w 0)) z = deriv (deriv g) (z 0) := by
  have hd1 : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv g) := (hg.deriv' (n := 1)).differentiable one_ne_zero
  rw [eucHessian_apply, funext (eucPartial_comp_finOne hd1 j), eucPartial_comp_finOne hd2 i z]

/-- Lifting a $C^2(\mathbb{R})$ function with locally Lipschitz second derivative along `z ↦ z 0`
yields `IsLocHolderHessian` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem isLocHolderHessian_comp_fin_one {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hlip : ∀ R : ℝ, 0 < R → ∃ K : ℝ≥0, LipschitzOnWith K (deriv (deriv g)) (Icc (-R) R)) :
    IsLocHolderHessian (fun z : EuclideanSpace ℝ (Fin 1) ↦ g (z 0)) := by
  refine ⟨hg.comp (finOneProjCLM.contDiff.of_le le_top), 1, zero_lt_one, le_rfl, fun R hR i j ↦ ?_⟩
  obtain ⟨K, hK⟩ := hlip R hR
  refine ⟨K, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hmem : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R, z 0 ∈ Icc (-R) R :=
    fun z hz ↦ abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le z 0).trans
      (mem_closedBall_zero_iff.mp hz))
  have hed : edist (z₁ 0) (z₂ 0) ≤ edist z₁ z₂ := by
    rw [edist_dist, edist_dist]
    exact ENNReal.ofReal_le_ofReal (by simpa [dist_eq_norm] using PiLp.norm_apply_le (z₁ - z₂) 0)
  rw [eucHessian_comp_finOne hg i j z₁, eucHessian_comp_finOne hg i j z₂, NNReal.coe_one,
    ENNReal.rpow_one]
  exact (hK (hmem z₁ hz₁) (hmem z₂ hz₂)).trans (by gcongr)

/-- Every $C^3(\mathbb{R})$ scalar function lifts to `IsLocHolderHessian` on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem isLocHolderHessian_comp_fin_one_of_contDiff_three {g : ℝ → ℝ} (hg : ContDiff ℝ 3 g) :
    IsLocHolderHessian (fun z : EuclideanSpace ℝ (Fin 1) ↦ g (z 0)) := by
  refine isLocHolderHessian_comp_fin_one (hg.of_le (by norm_num)) fun R _ ↦ ?_
  have hd2 : ContDiff ℝ 1 (deriv (deriv g)) := (hg.deriv' (n := 2)).deriv' (n := 1)
  obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (-R) R)).exists_bound_of_continuousOn
    (hd2.continuous_deriv le_rfl).continuousOn
  refine ⟨(max M 0).toNNReal, Convex.lipschitzOnWith_of_nnNorm_deriv_le
    (fun x _ ↦ hd2.differentiable one_ne_zero x) (fun x hx ↦ ?_) (convex_Icc (-R) R)⟩
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (le_max_right M 0), coe_nnNorm]
  exact (hM x hx).trans (le_max_left M 0)

/-- The exponential speed potential $x \mapsto \exp(2 \int_0^x \tilde{b}(u)\,\mathrm{d}u)$ is
$C^3(\mathbb{R})$ whenever $\tilde{b} \in C^2(\mathbb{R})$. -/
theorem contDiff_exp_two_integral {b_tilde : ℝ → ℝ} (hb : ContDiff ℝ 2 b_tilde) :
    ContDiff ℝ 3 (fun x : ℝ ↦ Real.exp (2 * ∫ u in (0 : ℝ)..x, b_tilde u)) := by
  let I : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, b_tilde u
  have hI_deriv : ∀ x, HasDerivAt I (b_tilde x) x := fun x ↦
    (hb.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hI_cd : ContDiff ℝ 3 I := by
    rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hI_deriv x).differentiableAt, by simp, ?_⟩
    rwa [show deriv I = b_tilde from funext fun x ↦ (hI_deriv x).deriv]
  exact Real.contDiff_exp.comp (contDiff_const.mul hI_cd)

/-- For $\tilde{b} \in C^2(\mathbb{R})$, the lifted exponential speed potential on
`EuclideanSpace ℝ (Fin 1)` satisfies `IsLocHolderHessian`. -/
theorem isLocHolderHessian_exp_two_integral_fin_one {b_tilde : ℝ → ℝ}
    (hb : ContDiff ℝ 2 b_tilde) :
    IsLocHolderHessian
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (2 * ∫ u in (0 : ℝ)..(z 0), b_tilde u)) :=
  isLocHolderHessian_comp_fin_one_of_contDiff_three (contDiff_exp_two_integral hb)

/-- The symmetric divergence-form drift associated with $\pi(z) = \exp(2 \int_0^{z_0}
\tilde{b}(u)\,\mathrm{d}u)$ and constant diffusivity $a \equiv 1/2$ equals $\tilde{b}(z_0)$. -/
theorem divFormDrift_exp_two_integral_fin_one {b_tilde : ℝ → ℝ}
    (hb : Continuous b_tilde) (z : EuclideanSpace ℝ (Fin 1)) :
    divFormDrift
      (fun w : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (2 * ∫ u in (0 : ℝ)..(w 0), b_tilde u))
      (fun _ ↦ 1 / 2) z 0 = b_tilde (z 0) := by
  let π₀ : ℝ → ℝ := fun x ↦ Real.exp (2 * ∫ u in (0 : ℝ)..x, b_tilde u)
  have hπ₀_deriv : ∀ x, HasDerivAt π₀ (π₀ x * (2 * b_tilde x)) x := fun x ↦
    ((hb.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul 2).exp
  have hπ₀_diff : Differentiable ℝ π₀ := fun x ↦ (hπ₀_deriv x).differentiableAt
  rw [divFormDrift_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eucGrad_const,
    PiLp.zero_apply, add_zero, eucGrad_coord, eucPartial_comp_finOne hπ₀_diff 0 z,
    (hπ₀_deriv (z 0)).deriv]
  change ((1 / 2 : ℝ) / π₀ (z 0)) * (π₀ (z 0) * (2 * b_tilde (z 0))) = b_tilde (z 0)
  have hne : π₀ (z 0) ≠ 0 := Real.exp_ne_zero _
  field_simp [hne]

/-- The symmetric divergence-form generator $\mathcal{L}_{\pi, 1/2}$ acts on lifted $C^2$
functions $w \mapsto \varphi(w_0)$ as $\tilde{b}(z_0)\varphi'(z_0) + \frac{1}{2}\varphi''(z_0)$. -/
theorem divFormGenerator_exp_two_integral_fin_one {b_tilde φ : ℝ → ℝ}
    (hb : Continuous b_tilde) (hφ : ContDiff ℝ 2 φ) (z : EuclideanSpace ℝ (Fin 1)) :
    divFormGenerator
      (fun w : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (2 * ∫ u in (0 : ℝ)..(w 0), b_tilde u))
      (fun _ ↦ 1 / 2) (fun w ↦ φ (w 0)) z =
      b_tilde (z 0) * deriv φ (z 0) + (1 / 2 : ℝ) * deriv (deriv φ) (z 0) := by
  let π : EuclideanSpace ℝ (Fin 1) → ℝ := fun w ↦ Real.exp (2 * ∫ u in (0 : ℝ)..(w 0), b_tilde u)
  have hφ_diff : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  rw [divFormGenerator_apply, PiLp.inner_apply, Fin.sum_univ_one]
  change (eucGrad (fun w ↦ φ (w 0)) z 0 * divFormDrift π (fun _ ↦ 1 / 2) z 0) +
    (1 / 2 : ℝ) * eucLaplacian (fun w ↦ φ (w 0)) z = _
  rw [divFormDrift_exp_two_integral_fin_one hb z, eucGrad_coord,
    eucPartial_comp_finOne hφ_diff 0 z, eucLaplacian_apply, Fin.sum_univ_one,
    eucHessian_comp_finOne hφ 0 0 z]
  ring

end FinOneCalculus

/-! ### 2. Speed-Density Integrability Under Restoring Endpoint Drifts -/

section SpeedDensityIntegrability

/-- **Speed-density integrability under restoring endpoint drifts**: if continuous `b_tilde : ℝ → ℝ`
satisfies `c_neg ≤ b_tilde y` for all `y ≤ A` and `b_tilde y ≤ -c_pos` for all `y ≥ B` with
`c_neg > 0` and `c_pos > 0`, then $y \mapsto \exp(2 \int_0^y \tilde{b}(u)\,\mathrm{d}u)$ is
Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_exp_two_integral_of_eventually_ge_pos_le_neg
    {b_tilde : ℝ → ℝ} (hb : Continuous b_tilde)
    {c_neg c_pos A B : ℝ} (hc_neg : 0 < c_neg) (hc_pos : 0 < c_pos)
    (h_neg : ∀ y ≤ A, c_neg ≤ b_tilde y) (h_pos : ∀ y ≥ B, b_tilde y ≤ -c_pos) :
    Integrable (fun y : ℝ ↦ Real.exp (2 * ∫ u in (0 : ℝ)..y, b_tilde u)) volume := by
  let f : ℝ → ℝ := fun y ↦ Real.exp (2 * ∫ u in (0 : ℝ)..y, b_tilde u)
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun y ↦
    (((hb.integral_hasStrictDerivAt 0 y).hasDerivAt.const_mul 2).exp).continuousAt
  let A' : ℝ := min A 0
  let B' : ℝ := max B 0
  have hcov : (univ : Set ℝ) = Iic A' ∪ Icc A' B' ∪ Ioi B' := by
    ext y; simp only [mem_univ, mem_union, mem_Iic, mem_Icc, mem_Ioi, true_iff]
    by_cases h1 : y ≤ A'
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : y ≤ B'
      · exact Or.inl (Or.inr ⟨le_of_not_ge h1, h2⟩)
      · exact Or.inr (lt_of_not_ge h2)
  rw [← integrableOn_univ, hcov]
  refine ((?h_left : IntegrableOn f (Iic A') volume).union
    (hf_cont.continuousOn.integrableOn_compact isCompact_Icc)).union ?h_right
  case h_left =>
    let C₂ : ℝ := Real.exp (2 * (∫ u in (0 : ℝ)..A', b_tilde u) - 2 * c_neg * A')
    refine ((integrableOn_exp_mul_Iic (a := 2 * c_neg) (by positivity) A').const_mul C₂).mono'
      hf_cont.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Iic fun y (hy : y ≤ A') ↦ ?_)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hb.intervalIntegrable (μ := volume) 0 y) (hb.intervalIntegrable (μ := volume) y A')
    have hlow : (A' - y) * c_neg ≤ ∫ u in y..A', b_tilde u :=
      calc (A' - y) * c_neg = ∫ _ in y..A', c_neg := by simp
        _ ≤ ∫ u in y..A', b_tilde u := intervalIntegral.integral_mono_on hy intervalIntegrable_const
            (hb.intervalIntegrable (μ := volume) y A') fun u hu ↦
              h_neg u (hu.2.trans (min_le_left A 0))
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  case h_right =>
    let C₁ : ℝ := Real.exp (2 * (∫ u in (0 : ℝ)..B', b_tilde u) + 2 * c_pos * B')
    refine ((integrableOn_exp_mul_Ioi (a := -2 * c_pos) (by linarith) B').const_mul C₁).mono'
      hf_cont.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : B' < y) ↦ ?_)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hb.intervalIntegrable (μ := volume) 0 B') (hb.intervalIntegrable (μ := volume) B' y)
    have hupp : ∫ u in B'..y, b_tilde u ≤ (y - B') * (-c_pos) :=
      calc ∫ u in B'..y, b_tilde u ≤ ∫ _ in B'..y, (-c_pos) :=
            intervalIntegral.integral_mono_on hy.le (hb.intervalIntegrable (μ := volume) B' y)
              intervalIntegrable_const fun u hu ↦ h_pos u ((le_max_left B 0).trans hu.1)
        _ = (y - B') * (-c_pos) := by simp
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)

end SpeedDensityIntegrability

/-! ### 3. Bounded-Interval Ergodic Diffusion Existence via Lamperti Lift -/

section BoundedIntervalErgodicDiffusion

private def finOneEquiv : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun z := z 0
  invFun y := EuclideanSpace.single 0 y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv z := by ext i; fin_cases i; simp
  right_inv y := by simp
  norm_map' z := by
    change ‖z 0‖ = ‖z‖
    rw [Real.norm_eq_abs, PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs]

private lemma norm_finOne (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |z 0| :=
  (finOneEquiv.norm_map z).symm.trans (Real.norm_eq_abs (z 0))

private lemma isNonExplosive_of_integrable_const_half
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {π : EuclideanSpace ℝ (Fin 1) → ℝ}
    {ℱ : Filtration ℝ≥0 mΩ} {P : EuclideanSpace ℝ (Fin 1) → Measure Ω}
    {Z : ℝ → Ω → EuclideanSpace ℝ (Fin 1)}
    {tdens : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ}
    (hdiff : IsLocalDivFormDiffusion π (fun _ ↦ 1 / 2) ℱ P Z)
    (hpre : HasPreExplosionTransitionDensity π P Z tdens)
    (hπ_cont : Continuous π) (hπ_pos : ∀ z, 0 < π z) (hπ_int : Integrable π volume) :
    IsNonExplosiveProcess P (ballExplosionTime Z) := by
  let ψ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hψ_cd : ContDiff ℝ 2 ψ := ψ.contDiff
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc : IsCompact (Icc (-2 : ℝ) 2)).exists_bound_of_continuousOn
    (hψ_cd.continuous_deriv one_le_two).continuousOn
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hψ'_bd : ∀ s : ℝ, |deriv ψ s| ≤ M := fun s ↦ by
    by_cases hs : |s| ≤ 2
    · exact (Real.norm_eq_abs _ ▸ hM₀ s (abs_le.mp hs)).trans (le_max_left M₀ 0)
    · have hev : ψ =ᶠ[𝓝 s] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(continuous_abs.isOpen_preimage _ isOpen_Ioi).mem_nhds (not_le.mp hs)]
          with r hr
        exact ψ.zero_of_le_dist (by simpa [Real.dist_eq] using hr.le)
      rw [((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev).deriv, abs_zero]
      exact hM_nn
  have hI_pos : 0 < ∫ z, π z := integral_pos_of_continuous_pos hπ_cont hπ_pos hπ_int
  refine hdiff.isNonExplosive_of_dirichlet_decay hpre hπ_cont hπ_pos fun R₀ hR₀ ε hε ↦ ?_
  let L : ℝ := max (R₀ + 1) (M * Real.sqrt ((∫ z, π z) / (2 * ε)) + 1)
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hR₀_lt_L : R₀ < L := lt_of_lt_of_le (lt_add_one R₀) (le_max_left _ _)
  let R : ℝ := 2 * L
  let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ ψ (z 0 / L)
  have hu_cd : ContDiff ℝ 2 u := hψ_cd.comp ((finOneProjCLM.contDiff.of_le le_top).div_const L)
  have hu1 : ∀ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) R₀, u z = 1 := fun z hz ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_finOne] at hz
    refine ψ.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hL_pos]
    exact div_le_one_of_le₀ (hz.le.trans hR₀_lt_L.le) hL_pos.le
  have hu0 : ∀ z : EuclideanSpace ℝ (Fin 1), R ≤ ‖z‖ → u z = 0 := fun z hz ↦ by
    rw [norm_finOne] at hz
    refine ψ.zero_of_le_dist ?_
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hL_pos]
    rwa [le_div_iff₀ hL_pos]
  have hgrad_bd : ∀ z : EuclideanSpace ℝ (Fin 1), ‖eucGrad u z‖ ^ 2 ≤ (M / L) ^ 2 := fun z ↦ by
    have hg_diff : Differentiable ℝ (fun y : ℝ ↦ ψ (y / L)) :=
      (hψ_cd.differentiable (by norm_num)).comp (differentiable_id.div_const L)
    have hderiv_s : deriv (fun y : ℝ ↦ ψ (y / L)) (z 0) = deriv ψ (z 0 / L) / L := by
      have h1 := (hψ_cd.differentiable (by norm_num) (z 0 / L)).hasDerivAt
      have h2 : HasDerivAt (fun y : ℝ ↦ y / L) (1 / L) (z 0) := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id (z 0)).mul_const L⁻¹
      have hcomp : HasDerivAt (fun y : ℝ ↦ ψ (y / L)) (deriv ψ (z 0 / L) / L) (z 0) := by
        simpa only [Function.comp_def, div_eq_mul_inv, one_mul] using h1.comp (z 0) h2
      exact hcomp.deriv
    rw [norm_finOne, eucGrad_coord, eucPartial_comp_finOne hg_diff 0 z, hderiv_s, abs_div,
      abs_of_pos hL_pos]
    exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (hψ'_bd _) hL_pos.le) 2
  refine ⟨R, by dsimp [R]; linarith, u, hu_cd, hu1, hu0, ?_⟩
  have hpt_nn : ∀ z, 0 ≤ π z * (1 / 2 : ℝ) * ‖eucGrad u z‖ ^ 2 := fun z ↦ by positivity [hπ_pos z]
  have hpt_le : ∀ z, π z * (1 / 2 : ℝ) * ‖eucGrad u z‖ ^ 2 ≤
      ((1 / 2 : ℝ) * (M / L) ^ 2) * π z := fun z ↦ by
    linarith [mul_le_mul_of_nonneg_left (hgrad_bd z)
      (mul_nonneg (hπ_pos z).le (by norm_num : (0 : ℝ) ≤ 1 / 2))]
  have hint_all : Integrable (fun z ↦ π z * (1 / 2 : ℝ) * ‖eucGrad u z‖ ^ 2) volume := by
    have hcont_g : Continuous (fun z ↦ π z * (1 / 2 : ℝ) * ‖eucGrad u z‖ ^ 2) :=
      (hπ_cont.mul continuous_const).mul
        ((continuous_norm.comp (continuous_eucGrad (hu_cd.of_le one_le_two))).pow 2)
    refine (hπ_int.const_mul ((1 / 2 : ℝ) * (M / L) ^ 2)).mono' hcont_g.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hpt_nn z)]; exact hpt_le z
  have hML_le : (1 / 2 : ℝ) * (M / L) ^ 2 * ∫ z, π z ≤ ε := by
    have hsqrt_le : M * Real.sqrt ((∫ z, π z) / (2 * ε)) < L :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hdiv_le : M / L ≤ 1 / Real.sqrt ((∫ z, π z) / (2 * ε)) := by
      by_cases hM0 : M = 0
      · simp [hM0]
      · have hsq_pos : 0 < Real.sqrt ((∫ z, π z) / (2 * ε)) := Real.sqrt_pos.mpr (by positivity)
        rw [div_le_div_iff₀ hL_pos hsq_pos, one_mul]; exact hsqrt_le.le
    have hsq_le : (M / L) ^ 2 ≤ 2 * ε / ∫ z, π z :=
      calc (M / L) ^ 2 ≤ (1 / Real.sqrt ((∫ z, π z) / (2 * ε))) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hdiv_le 2
        _ = 1 / ((∫ z, π z) / (2 * ε)) := by rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
        _ = 2 * ε / ∫ z, π z := one_div_div _ _
    calc (1 / 2 : ℝ) * (M / L) ^ 2 * ∫ z, π z
        ≤ (1 / 2 : ℝ) * (2 * ε / ∫ z, π z) * ∫ z, π z := by gcongr
      _ = ε := by field_simp [hI_pos.ne']
  calc ∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (2 * R),
        π z * (1 / 2 : ℝ) * ‖eucGrad u z‖ ^ 2
      ≤ ∫ z, π z * (1 / 2 : ℝ) * ‖eucGrad u z‖ ^ 2 :=
        setIntegral_le_integral hint_all (Eventually.of_forall hpt_nn)
    _ ≤ ∫ z, ((1 / 2 : ℝ) * (M / L) ^ 2) * π z :=
        integral_mono hint_all (hπ_int.const_mul _) hpt_le
    _ = (1 / 2 : ℝ) * (M / L) ^ 2 * ∫ z, π z := integral_const_mul _ _
    _ ≤ ε := hML_le

/-- **Bounded-Interval Ergodic Diffusion Existence via Lamperti Lift**:
given $x_0 \in (l, r)$, a $C^2$ strictly positive volatility $\sigma$ on $(l, r)$ whose Lamperti
transform maps $(l, r)$ onto $\mathbb{R}$, and a $C^2(\mathbb{R})$ reduced drift $\tilde{b}$
matching $b(x)/\sigma(x) - \frac{1}{2}\sigma'(x)$ on $(l, r)$ with integrable speed density
$\pi(y) = \exp(2 \int_0^y \tilde{b}(u)\,\mathrm{d}u)$, there exist a filtered probability space
$(\Omega, \mathcal{F}, (\mathcal{F}_t), \mathbb{P})$, continuous driving Brownian motion $W$ pushing
$\mathbb{P}$ forward to `canonicalWienerMeasure`, strongly predictable $(l, r)$-valued Itô process
$X$ solving $\mathrm{d}X_t = b(X_t)\,\mathrm{d}t + \sigma(X_t)\,\mathrm{d}W_t$ from $X_0 = x_0$,
Markov transition semigroup $(\kappa_t)$, and stationary probability measure $\mu_\infty$ supported
on $(l, r)$ that is uniquely invariant among probability measures supported on $(l, r)$ and attracts
the marginal law of $X_t$ in total variation as $t \to \infty$. -/
@[megatheorem_corollary]
theorem exists_boundedInterval_ergodic_diffusion
    {l r x₀ : ℝ} (hx₀ : x₀ ∈ Ioo l r) {b σ b_tilde : ℝ → ℝ}
    (hσ_reg : ContDiffOn ℝ 2 σ (Ioo l r)) (hσ_pos : ∀ x ∈ Ioo l r, 0 < σ x)
    (hbot : Tendsto (lampertiTransform σ x₀) (𝓝[>] l) atBot)
    (htop : Tendsto (lampertiTransform σ x₀) (𝓝[<] r) atTop)
    (hb_tilde_reg : ContDiff ℝ 2 b_tilde)
    (hb_tilde_eq : ∀ x ∈ Ioo l r,
      b_tilde (lampertiTransform σ x₀ x) = b x / σ x - (1 / 2 : ℝ) * deriv σ x)
    (hπ_int : Integrable (fun y : ℝ ↦ Real.exp (2 * ∫ u in (0 : ℝ)..y, b_tilde u)) volume) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω),
      let _ : MeasurableSpace Ω := mΩ
      ∃ (P : Measure Ω) (_ : IsProbabilityMeasure P) (ℱ : Filtration ℝ≥0 mΩ)
        (W X : ℝ≥0 → Ω → ℝ) (hcW : ∀ ω, Continuous (fun t ↦ W t ω))
        (κ : ℝ → Kernel ℝ ℝ) (μ_inf : Measure ℝ) (_ : IsProbabilityMeasure μ_inf),
        P.map (fun ω ↦ (⟨fun t ↦ W t ω, hcW ω⟩ : C(ℝ≥0, ℝ))) = canonicalWienerMeasure ∧
        (∀ t ω, X t ω ∈ Ioo l r) ∧
        (∀ ω, X 0 ω = x₀) ∧
        IsItoProcess ℱ W P X (fun t ω ↦ b (X t ω)) (fun t ω ↦ σ (X t ω)) ∧
        (∀ t : ℝ≥0, P.map (X t) = κ (t : ℝ) x₀) ∧
        IsMarkovSemigroup κ ∧
        μ_inf (Ioo l r)ᶜ = 0 ∧
        (∀ t : ℝ, 0 ≤ t → (κ t).Invariant μ_inf) ∧
        (∀ Δ : ℝ, 0 < Δ → ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
          ν (Ioo l r)ᶜ = 0 → (κ Δ).Invariant ν → ν = μ_inf) ∧
        Tendsto (fun t : ℝ≥0 ↦ tvDist (P.map (X t)) μ_inf) atTop (𝓝 0) := by
  classical
  have hσ_c1 : ContDiffOn ℝ 1 σ (Ioo l r) := hσ_reg.of_le one_le_two
  have hσ_cont : ContinuousOn σ (Ioo l r) := hσ_reg.continuousOn
  let Ψ : ℝ → ℝ := boundedIntervalLampertiInv l r σ x₀
  have hΨ_mem : ∀ y : ℝ, Ψ y ∈ Ioo l r := boundedIntervalLampertiInv_mem_Ioo hx₀ σ
  have hΨ_zero : Ψ 0 = x₀ := boundedIntervalLampertiInv_zero hx₀ hσ_cont hσ_pos
  have hΛ_Ψ : ∀ y : ℝ, lampertiTransform σ x₀ (Ψ y) = y :=
    lampertiTransform_boundedIntervalLampertiInv hx₀ hσ_cont hσ_pos hbot htop
  have hΨ_Λ : ∀ x ∈ Ioo l r, Ψ (lampertiTransform σ x₀ x) = x :=
    fun _ hx ↦ boundedIntervalLampertiInv_lampertiTransform hx₀ hσ_cont hσ_pos hx
  have hΨ_cont : Continuous Ψ :=
    continuous_boundedIntervalLampertiInv hx₀ hσ_cont hσ_pos hbot htop
  let π : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦
    Real.exp (2 * ∫ u in (0 : ℝ)..(z 0), b_tilde u)
  let a : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1 / 2
  have hπ_reg : IsLocHolderHessian π := isLocHolderHessian_exp_two_integral_fin_one hb_tilde_reg
  have hπ_pos : ∀ z, 0 < π z := fun _ ↦ Real.exp_pos _
  have hπ_cont : Continuous π := hπ_reg.contDiff.continuous
  have ha_reg : IsLocHolderHessian a :=
    isLocHolderHessian_comp_fin_one_of_contDiff_three (g := fun _ ↦ 1 / 2) contDiff_const
  have ha_pos : ∀ z, 0 < a z := fun _ ↦ by norm_num [a]
  have hπ_int_fin1 : Integrable π volume := by
    change Integrable ((fun y : ℝ ↦ Real.exp (2 * ∫ u in (0 : ℝ)..y, b_tilde u)) ∘ finOneEquiv)
      volume
    exact (finOneEquiv.measurePreserving.integrable_comp_emb
      finOneEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr hπ_int
  obtain ⟨Ω, mΩ, ℱ_Z, P_Z, Z, tdens, hdiff, hpre⟩ :=
    exists_localDivFormDiffusion_with_preExplosionDensity zero_lt_one hπ_reg hπ_pos ha_reg ha_pos
  let _ : MeasurableSpace Ω := mΩ
  have hnonexp : IsNonExplosiveProcess P_Z (ballExplosionTime Z) :=
    isNonExplosive_of_integrable_const_half hdiff hpre hπ_cont hπ_pos hπ_int_fin1
  have hdens : HasReversibleTransitionDensity π P_Z Z tdens :=
    hpre.toHasReversibleTransitionDensity hnonexp
  let z₀ : EuclideanSpace ℝ (Fin 1) := finOneEquiv.symm 0
  let P : Measure Ω := P_Z z₀
  let _ : IsProbabilityMeasure P := hdiff.isProb z₀
  obtain ⟨𝒢, W, hW, hcW, hW0, hZ_dds⟩ :=
    (hdiff.nonExplosive_properties hnonexp).2.2.2 finOneProjCLM z₀
      (finOneProjCLM.contDiff.of_le le_top)
  have hb_tilde_lip : LocallyLipschitz b_tilde := (hb_tilde_reg.of_le one_le_two).locallyLipschitz
  let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ localAdditiveSDESolution b_tilde 0 (fun s ↦ W s ω) t
  have hZ_sol : ∀ᵐ ω ∂P,
      SolvesPathwiseAdditiveSDE b_tilde 0 (fun t ↦ W t ω) (fun t ↦ Z (t : ℝ) ω 0) := by
    filter_upwards [hZ_dds] with ω ⟨_, hZ_cont, hZ_eq⟩
    refine solvesPathwiseAdditiveSDE_iff.mpr
      ⟨finOneProjCLM.continuous.comp
        (hZ_cont.comp_continuous NNReal.continuous_coe fun s ↦ s.coe_nonneg), fun t ↦ ?_⟩
    have hs := hZ_eq (t : ℝ) t.coe_nonneg
    have hz₀_val : finOneProjCLM z₀ = 0 := by simp [finOneProjCLM, z₀]
    have hgen_eq : ∫ u in (0 : ℝ)..(t : ℝ), divFormGenerator π a finOneProjCLM (Z u ω) =
        ∫ u in (0 : ℝ)..(t : ℝ), b_tilde (Z u.toNNReal ω 0) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le t.coe_nonneg] at hu
      have h1 := divFormGenerator_exp_two_integral_fin_one hb_tilde_reg.continuous
        (φ := id) contDiff_id (Z u ω)
      rw [deriv_id', deriv_const] at h1
      simp only [id_eq, mul_one, mul_zero, add_zero] at h1
      change divFormGenerator π a (fun w ↦ w 0) (Z u ω) = _
      rw [h1, Real.coe_toNNReal u hu.1]
    have hqv_eq : (∫ u in (0 : ℝ)..(t : ℝ),
        2 * a (Z u ω) * ‖eucGrad finOneProjCLM (Z u ω)‖ ^ 2).toNNReal = t := by
      have hgrad1 : ∀ z, ‖eucGrad finOneProjCLM z‖ ^ 2 = 1 := fun z ↦ by
        rw [norm_finOne, eucGrad_coord, show (finOneProjCLM : EuclideanSpace ℝ (Fin 1) → ℝ) =
          fun w ↦ w 0 from rfl, eucPartial_finOneProj 0 z, abs_one, one_pow]
      simp_rw [hgrad1, show ∀ z, 2 * a z * (1 : ℝ) = 1 from fun _ ↦ by norm_num [a]]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, Real.toNNReal_coe]
    rw [hz₀_val, sub_zero, hgen_eq, hqv_eq] at hs
    have hZ_sub : Z (t : ℝ) ω 0 - ∫ u in (0 : ℝ)..(t : ℝ), b_tilde (Z u.toNNReal ω 0) = W t ω := hs
    linarith [hW0 ω]
  have hZY_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Z (t : ℝ) ω 0 = Y t ω := by
    filter_upwards [hZ_sol] with ω hω t
    exact congrFun (eq_localAdditiveSDESolution_of_solvesPathwiseAdditiveSDE
      hb_tilde_lip (hcW ω) hω) t
  have hY_sol : ∀ᵐ ω ∂P, SolvesPathwiseAdditiveSDE b_tilde 0 (fun t ↦ W t ω) (fun t ↦ Y t ω) := by
    filter_upwards [hZ_sol, hZY_ae] with ω hω hZY
    exact hω.congr (fun _ ↦ rfl) (fun _ ↦ rfl) hZY
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ Ψ (Y t ω)
  have hX_ito : IsItoProcess 𝒢 W P X (fun t ω ↦ b (X t ω)) (fun t ω ↦ σ (X t ω)) :=
    isItoProcess_boundedIntervalLampertiInv_of_ae_solves hW hcW hx₀ hσ_c1 hσ_pos
      hbot htop hb_tilde_lip hb_tilde_eq hY_sol
  let decode : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ Ψ (z 0)
  have hdecode_meas : Measurable decode := hΨ_cont.measurable.comp finOneEquiv.continuous.measurable
  let encScalar : ℝ → ℝ := fun x ↦ if x ∈ Ioo l r then lampertiTransform σ x₀ x else 0
  have hencScalar_meas : Measurable encScalar := by
    refine measurable_of_isOpen fun V hV ↦ ?_
    have hpre_V : encScalar ⁻¹' V =
        (Ioo l r ∩ lampertiTransform σ x₀ ⁻¹' V) ∪
          ((Ioo l r)ᶜ ∩ if (0 : ℝ) ∈ V then univ else ∅) := by
      ext x
      by_cases hx : x ∈ Ioo l r <;> by_cases h0 : (0 : ℝ) ∈ V <;>
        (simp only [mem_preimage, encScalar, mem_union, mem_inter_iff, mem_compl_iff, hx, h0,
          ↓reduceIte, mem_univ, mem_empty_iff_false]; tauto)
    rw [hpre_V]
    refine ((continuousOn_lampertiTransform_Ioo hx₀ hσ_cont hσ_pos).isOpen_inter_preimage
      isOpen_Ioo hV).measurableSet.union (isOpen_Ioo.measurableSet.compl.inter ?_)
    split_ifs <;> simp
  let enc : ℝ → EuclideanSpace ℝ (Fin 1) := fun x ↦ finOneEquiv.symm (encScalar x)
  have henc_meas : Measurable enc := finOneEquiv.symm.continuous.measurable.comp hencScalar_meas
  have henc_decode : ∀ z : EuclideanSpace ℝ (Fin 1), enc (decode z) = z := fun z ↦ by
    have hmem : decode z ∈ Ioo l r := hΨ_mem (z 0)
    simp only [enc, encScalar, hmem, ↓reduceIte, decode, hΛ_Ψ]
    exact finOneEquiv.symm_apply_apply z
  have hdecode_enc : ∀ x ∈ Ioo l r, decode (enc x) = x := fun x hx ↦ by
    simp only [enc, encScalar, hx, ↓reduceIte, decode]
    change Ψ (finOneEquiv (finOneEquiv.symm (lampertiTransform σ x₀ x))) = x
    rw [finOneEquiv.apply_symm_apply]; exact hΨ_Λ x hx
  let κ_Z := diffusionTransitionKernel P_Z Z hdiff.measurable_prob hdiff.measurable_X
  have hsemi_Z : IsMarkovSemigroup κ_Z := hdiff.isMarkovSemigroup_diffusionTransitionKernel hnonexp
  obtain ⟨hZ_markov, hZ_zero, hZ_add⟩ := isMarkovSemigroup_iff.mp hsemi_Z
  let κ : ℝ → Kernel ℝ ℝ := fun t ↦
    { toFun := fun x ↦
        if 0 ≤ t ∧ x ∈ Ioo l r then (κ_Z t (enc x)).map decode else Measure.dirac x
      measurable' := Measure.measurable_of_measurable_coe _ fun A hA ↦ by
        by_cases ht : 0 ≤ t
        · have hpiece : (fun x : ℝ ↦
              (if 0 ≤ t ∧ x ∈ Ioo l r then (κ_Z t (enc x)).map decode else Measure.dirac x) A) =
              (Ioo l r).piecewise (fun x ↦ (κ_Z t (enc x)) (decode ⁻¹' A))
                (fun x ↦ Measure.dirac x A) := by
            ext x; by_cases hx : x ∈ Ioo l r <;>
              simp [ht, hx, Set.piecewise, Measure.map_apply hdecode_meas hA]
          rw [hpiece]
          exact Measurable.piecewise measurableSet_Ioo
            (((κ_Z t).measurable_coe (hA.preimage hdecode_meas)).comp henc_meas)
            ((Measure.measurable_coe hA).comp Measure.measurable_dirac)
        · have hdir : (fun x : ℝ ↦
              (if 0 ≤ t ∧ x ∈ Ioo l r then (κ_Z t (enc x)).map decode else Measure.dirac x) A) =
              fun x ↦ Measure.dirac x A := by ext x; simp [ht]
          rw [hdir]
          exact (Measure.measurable_coe hA).comp Measure.measurable_dirac }
  have hκ_apply_Ioo : ∀ {t : ℝ}, 0 ≤ t → ∀ {x : ℝ}, x ∈ Ioo l r →
      κ t x = (κ_Z t (enc x)).map decode := fun {t} ht {x} hx ↦ by
    simp only [κ, Kernel.coe_mk, ht, hx, and_self, ↓reduceIte]
  have hκ_apply_notMem : ∀ (t : ℝ) {x : ℝ}, x ∉ Ioo l r →
      κ t x = Measure.dirac x := fun t {x} hx ↦ by
    simp only [κ, Kernel.coe_mk, hx, and_false, ↓reduceIte]
  have hκ_markov : ∀ {t : ℝ}, 0 ≤ t → IsMarkovKernel (κ t) := fun {t} ht ↦ by
    have := hZ_markov t ht
    refine ⟨fun x ↦ ?_⟩
    by_cases hx : x ∈ Ioo l r
    · rw [hκ_apply_Ioo ht hx]
      exact (Measure.isProbabilityMeasure_map_iff hdecode_meas.aemeasurable).mpr inferInstance
    · rw [hκ_apply_notMem t hx]; infer_instance
  have hsemi : IsMarkovSemigroup κ := by
    refine isMarkovSemigroup_iff.mpr ⟨fun t ht ↦ hκ_markov ht, ?_, fun s hs t ht ↦ ?_⟩
    · ext x A hA
      by_cases hx : x ∈ Ioo l r
      · rw [hκ_apply_Ioo le_rfl hx, hZ_zero, Kernel.id_apply, Kernel.id_apply,
          Measure.map_apply hdecode_meas hA, Measure.dirac_apply' _ (hA.preimage hdecode_meas),
          Measure.dirac_apply' _ hA]
        simp [Set.indicator_apply, hdecode_enc x hx]
      · rw [hκ_apply_notMem 0 hx, Kernel.id_apply]
    · have := hκ_markov hs
      have := hκ_markov ht
      have := hZ_markov s hs
      have := hZ_markov t ht
      ext x A hA
      by_cases hx : x ∈ Ioo l r
      · rw [hκ_apply_Ioo (add_nonneg hs ht) hx, hZ_add s hs t ht,
          Kernel.comp_apply' _ _ _ hA, hκ_apply_Ioo hs hx,
          lintegral_map ((κ t).measurable_coe hA) hdecode_meas,
          Measure.map_apply hdecode_meas hA, Kernel.comp_apply' _ _ _ (hA.preimage hdecode_meas)]
        refine lintegral_congr fun z ↦ ?_
        rw [hκ_apply_Ioo ht (hΨ_mem (z 0)), henc_decode z, Measure.map_apply hdecode_meas hA]
      · rw [hκ_apply_notMem (s + t) hx, Kernel.comp_apply' _ _ _ hA, hκ_apply_notMem s hx,
          lintegral_dirac' _ ((κ t).measurable_coe hA), hκ_apply_notMem t hx]
  let μ_Z : Measure (EuclideanSpace ℝ (Fin 1)) := lebesgueDensityMeasure π
  let _ : IsProbabilityMeasure μ_Z :=
    isProbabilityMeasure_lebesgueDensityMeasure hπ_cont hπ_pos hπ_int_fin1
  let μ_inf : Measure ℝ := μ_Z.map decode
  let _ : IsProbabilityMeasure μ_inf :=
    (Measure.isProbabilityMeasure_map_iff hdecode_meas.aemeasurable).mpr inferInstance
  have hμ_supp : μ_inf (Ioo l r)ᶜ = 0 := by
    rw [Measure.map_apply hdecode_meas isOpen_Ioo.measurableSet.compl]
    have hpre_empty : decode ⁻¹' (Ioo l r)ᶜ = ∅ := by ext z; simp [decode, hΨ_mem (z 0)]
    simp [hpre_empty]
  have hμ_inv : ∀ t : ℝ, 0 ≤ t → (κ t).Invariant μ_inf := fun t ht ↦ by
    have := hκ_markov ht
    have := hZ_markov t ht
    have hinv_Z := hdens.invariant_lebesgueDensityMeasure hdiff hπ_cont hπ_pos hπ_int_fin1 ht
    ext A hA
    rw [Measure.bind_apply hA (κ t).aemeasurable,
      lintegral_map ((κ t).measurable_coe hA) hdecode_meas]
    have hcongr : (fun z ↦ κ t (decode z) A) = fun z ↦ κ_Z t z (decode ⁻¹' A) := by
      ext z; rw [hκ_apply_Ioo ht (hΨ_mem (z 0)), henc_decode z, Measure.map_apply hdecode_meas hA]
    rw [hcongr, ← Measure.bind_apply (hA.preimage hdecode_meas) (κ_Z t).aemeasurable]
    change ((κ_Z t) ∘ₘ μ_Z) (decode ⁻¹' A) = μ_inf A
    rw [hinv_Z.def, Measure.map_apply hdecode_meas hA]
  have hμ_uniq : ∀ Δ : ℝ, 0 < Δ → ∀ ν : Measure ℝ, IsProbabilityMeasure ν →
      ν (Ioo l r)ᶜ = 0 → (κ Δ).Invariant ν → ν = μ_inf := by
    intro Δ hΔ ν hν_prob hν_supp hν_inv
    let _ : IsProbabilityMeasure ν := hν_prob
    have := hκ_markov hΔ.le
    have := hZ_markov Δ hΔ.le
    let ν_Z : Measure (EuclideanSpace ℝ (Fin 1)) := ν.map enc
    let _ : IsProbabilityMeasure ν_Z :=
      (Measure.isProbabilityMeasure_map_iff henc_meas.aemeasurable).mpr inferInstance
    have hae_Ioo : ∀ᵐ x ∂ν, x ∈ Ioo l r := ae_iff.mpr hν_supp
    have hνZ_inv : (κ_Z Δ).Invariant ν_Z := by
      ext B hB
      rw [Measure.bind_apply hB (κ_Z Δ).aemeasurable,
        lintegral_map ((κ_Z Δ).measurable_coe hB) henc_meas]
      let A : Set ℝ := enc ⁻¹' B ∩ Ioo l r
      have hA : MeasurableSet A := (hB.preimage henc_meas).inter isOpen_Ioo.measurableSet
      have hdecode_pre_A : decode ⁻¹' A = B := by
        ext z; simp only [A, mem_preimage, mem_inter_iff, henc_decode z, hΨ_mem (z 0), and_true,
          decode]
      have hae_eq : (fun x ↦ κ_Z Δ (enc x) B) =ᵐ[ν] fun x ↦ κ Δ x A := by
        filter_upwards [hae_Ioo] with x hx
        rw [hκ_apply_Ioo hΔ.le hx, Measure.map_apply hdecode_meas hA, hdecode_pre_A]
      rw [lintegral_congr_ae hae_eq, ← Measure.bind_apply hA (κ Δ).aemeasurable]
      change ((κ Δ) ∘ₘ ν) A = ν_Z B
      rw [hν_inv.def, Measure.map_apply henc_meas hB]
      dsimp only [A]; rw [inter_comm]
      exact ν.measure_inter_eq_of_ae hae_Ioo
    have hνZ_eq : ν_Z = μ_Z :=
      hdens.unique_invariant_probability hdiff hπ_cont hπ_pos hπ_int_fin1 hΔ hνZ_inv
    have hmap_eq : ν_Z.map decode = μ_inf := by rw [hνZ_eq]
    rw [Measure.map_map hdecode_meas henc_meas] at hmap_eq
    have hid_ae : (decode ∘ enc) =ᵐ[ν] id := hae_Ioo.mono fun x hx ↦ hdecode_enc x hx
    rwa [Measure.map_congr hid_ae, Measure.map_id] at hmap_eq
  have henc_x₀ : enc x₀ = z₀ := by simp [enc, encScalar, lampertiTransform_self, z₀]
  have hlaw_X : ∀ t : ℝ≥0, P.map (X t) = κ (t : ℝ) x₀ := fun t ↦ by
    have hae_t : X t =ᵐ[P] decode ∘ Z (t : ℝ) := by
      filter_upwards [hZY_ae] with ω hω; simp [X, decode, hω t]
    rw [Measure.map_congr hae_t, hκ_apply_Ioo t.coe_nonneg hx₀, henc_x₀,
      diffusionTransitionKernel_of_nonneg hdiff.measurable_prob hdiff.measurable_X t.coe_nonneg z₀,
      Measure.map_map hdecode_meas (hdiff.measurable_X (t : ℝ))]
  have htv_lim : Tendsto (fun t : ℝ≥0 ↦ tvDist (P.map (X t)) μ_inf) atTop (𝓝 0) := by
    have hZ_nn : Tendsto (fun t : ℝ≥0 ↦ tvDist ((P_Z z₀).map (Z (t : ℝ))) μ_Z) atTop (𝓝 0) :=
      (hdens.tendsto_measureTheory_tvDist_lebesgueDensityMeasure hdiff hnonexp
        hπ_cont hπ_pos hπ_int_fin1 z₀).comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    refine squeeze_zero (fun _ ↦ tvDist_nonneg) (fun t ↦ ?_) hZ_nn
    let _ : IsProbabilityMeasure ((P_Z z₀).map (Z (t : ℝ))) :=
      hdiff.isProbabilityMeasure_map_X (t : ℝ) z₀
    rw [hlaw_X t, hκ_apply_Ioo t.coe_nonneg hx₀, henc_x₀,
      diffusionTransitionKernel_of_nonneg hdiff.measurable_prob hdiff.measurable_X t.coe_nonneg z₀]
    let κ_dec : Kernel (EuclideanSpace ℝ (Fin 1)) ℝ := Kernel.deterministic decode hdecode_meas
    rw [show ((P_Z z₀).map (Z (t : ℝ))).map decode = κ_dec ∘ₘ ((P_Z z₀).map (Z (t : ℝ))) from
      (Measure.deterministic_comp_eq_map hdecode_meas).symm,
      show μ_inf = κ_dec ∘ₘ μ_Z from (Measure.deterministic_comp_eq_map hdecode_meas).symm]
    exact tvDist_comp_le κ_dec (by rw [measure_univ, measure_univ])
  exact ⟨Ω, mΩ, P, inferInstance, 𝒢, W, X, hcW, κ, μ_inf, inferInstance,
    map_continuousPath_eq_canonicalWienerMeasure hW.toIsPreBrownianReal hcW,
    fun t ω ↦ hΨ_mem (Y t ω), fun ω ↦ by simp [X, Y, hΨ_zero],
    hX_ito, hlaw_X, hsemi, hμ_supp, hμ_inv, hμ_uniq, htv_lim⟩

end BoundedIntervalErgodicDiffusion

/-! ### 4. Domain-Authentic Witnesses Under Standard Lean Axioms -/

section Witnesses

/-- **Gaussian 1D `IsLocHolderHessian` witness**: the standard Gaussian density
$z \mapsto \exp(-z_0^2 / 2)$ on `EuclideanSpace ℝ (Fin 1)` satisfies `IsLocHolderHessian`. -/
theorem isLocHolderHessian_gaussian_fin_one :
    IsLocHolderHessian (fun z : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-(z 0) ^ 2 / 2)) :=
  isLocHolderHessian_comp_fin_one_of_contDiff_three
    (Real.contDiff_exp.comp ((((contDiff_id (𝕜 := ℝ)).pow 2).neg).div_const 2))

/-- **Flat-density non-integrability sharpness**: for zero reduced drift $\tilde{b} \equiv 0$, the
speed density $y \mapsto \exp(2 \int_0^y 0\,\mathrm{d}u) = 1$ fails to be Lebesgue integrable on
$\mathbb{R}$. -/
theorem not_integrable_exp_two_integral_zero :
    ¬ Integrable (fun y : ℝ ↦ Real.exp (2 * ∫ _ in (0 : ℝ)..y, (0 : ℝ))) volume := by
  simp [integrable_const_iff, isFiniteMeasure_iff]

end Witnesses

end ProbabilityTheory

end
