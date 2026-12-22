module

public import PaperLib.Dynamics.Melnikov.AperiodicSection
public import TauCeti.Analysis.ODE.LyapunovPerron.Local

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

/-!
# Planar Saddle Dichotomy, Parameterized Contractions, and Homoclinic Decay

This module develops the foundational contraction, regularity, and unperturbed homoclinic decay
results for planar aperiodic Melnikov theory:
1. Closed-subset invariance and Fréchet differentiability of fixed points of parameterized Banach
   contractions, together with quadratic Taylor remainder bounds and scalar implicit
   differentiation.
2. Uniform `C³` Hamiltonian and `C²` vector-field bounds on compact closures `closure U ⊆ V`.
3. Diagonal planar saddle linearizations with unit dichotomy constant, conservation of energy, and
   two-sided exponential decay of unperturbed homoclinic orbits.

## Main declarations

* `Dynamics.fixedPoint_mem_of_isClosed`: closed-subset invariance for Banach contractions.
* `Dynamics.norm_image_sub_fderiv_le_sq`: quadratic Taylor remainder bound on closed balls.
* `Dynamics.hasFDerivAt_fixedPoint_of_contracting`: Fréchet differentiability and variational
  fixed-point equation for parameterized Banach contractions.
* `Dynamics.hasDerivAt_implicit_scalar`: scalar implicit differentiation.
* `Dynamics.contDiffOn_hamiltonianVectorField_std`,
  `Dynamics.exists_compactClosure_hamiltonian_bounds`,
  `Dynamics.uncurry_perturbation_lipschitz_bounds`: regularity and Lipschitz bounds on `H`, `X_H`,
  and `g`.
* `Dynamics.diagSaddleCLM`, `Dynamics.diagStableProj`,
  `Dynamics.exists_homoclinic_decay_and_energy`: diagonal planar saddle dichotomy and two-sided
  exponential decay of unperturbed homoclinic orbits.

## References

* W. A. Coppel, *Dichotomies in Stability Theory*, Lecture Notes in Math. 629, Springer, 1978.
* N. Malhotra and S. Wiggins, *Geometric structures, lobe dynamics, and Lagrangian transport in
  flows with aperiodic time-dependence, with applications to Rossby wave flow*, J. Nonlinear Sci.
  8 (1998), 401–456.
* Stephen Wiggins, *Lobe Dynamics, Phase-Space Transport, and Non-Adiabatic Leakage Thresholds
  in the Nonautonomous Kerr-Cat Qubit*, arXiv:2604.24042 (2026) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open Filter MeasureTheory Metric NormedSpace Set Topology
open scoped NNReal InnerProductSpace

namespace Dynamics

/-! ### 1. Parameterized Banach Contractions and Scalar Implicit Differentiation -/

section ParameterizedContraction

/-- If a contraction `Φ` preserves a closed subset `S` containing `x₀`, its unique fixed point lies
in `S`. -/
theorem fixedPoint_mem_of_isClosed {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X]
    {q : ℝ≥0} {Φ : X → X} (hΦ : ContractingWith q Φ) {S : Set X} (hS : IsClosed S)
    {x₀ : X} (hx₀ : x₀ ∈ S) (hmaps : MapsTo Φ S S) :
    ContractingWith.fixedPoint Φ hΦ ∈ S := by
  have hmem : ∀ n : ℕ, (Φ^[n]) x₀ ∈ S := by
    intro n
    induction n with
    | zero => exact hx₀
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hmaps ih
  exact hS.mem_of_tendsto (hΦ.tendsto_iterate_fixedPoint x₀) (Eventually.of_forall hmem)

/-- Quadratic Taylor remainder bound on a closed ball from a Lipschitz derivative estimate. -/
theorem norm_image_sub_fderiv_le_sq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E → E →L[ℝ] F}
    {x₀ : E} {R L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ z ∈ closedBall x₀ R, HasFDerivAt f (f' z) z)
    (hlip : ∀ z ∈ closedBall x₀ R, ‖f' z - f' x₀‖ ≤ L * ‖z - x₀‖)
    {y : E} (hy : y ∈ closedBall x₀ R) :
    ‖f y - f x₀ - f' x₀ (y - x₀)‖ ≤ L * ‖y - x₀‖ ^ 2 := by
  let r : ℝ := ‖y - x₀‖
  have hr_nn : 0 ≤ r := norm_nonneg _
  have hr_le : r ≤ R := by simpa [r, dist_eq_norm] using mem_closedBall.1 hy
  have hsub : closedBall x₀ r ⊆ closedBall x₀ R := closedBall_subset_closedBall hr_le
  let g : E → F := fun z ↦ f z - f' x₀ (z - x₀)
  have hg_deriv : ∀ z ∈ closedBall x₀ r,
      HasFDerivWithinAt g (f' z - f' x₀) (closedBall x₀ r) z := by
    intro z hz
    have h1 := (hf z (hsub hz)).hasFDerivWithinAt (s := closedBall x₀ r)
    have h2 := ((f' x₀).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const x₀)).hasFDerivWithinAt (s := closedBall x₀ r)
    exact (h1.sub h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
  have hg_bd : ∀ z ∈ closedBall x₀ r, ‖f' z - f' x₀‖ ≤ L * r := by
    intro z hz
    have hz_norm : ‖z - x₀‖ ≤ r := by simpa [dist_eq_norm] using mem_closedBall.1 hz
    exact (hlip z (hsub hz)).trans (mul_le_mul_of_nonneg_left hz_norm hL)
  have hx₀_mem : x₀ ∈ closedBall x₀ r := mem_closedBall_self hr_nn
  have hy_mem : y ∈ closedBall x₀ r := by simp [r, dist_eq_norm]
  have hmv := (convex_closedBall x₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    hg_deriv hg_bd hx₀_mem hy_mem
  have hgx₀ : g x₀ = f x₀ := by simp [g]
  have hgy : g y - g x₀ = f y - f x₀ - f' x₀ (y - x₀) := by
    rw [hgx₀]
    dsimp only [g]
    abel
  rw [hgy] at hmv
  exact hmv.trans_eq (by
    dsimp only [r]
    ring)

/-- Fréchet differentiability and variational fixed-point identity for the fixed point of a
parameterized Banach contraction `T : P × X → X`. -/
theorem hasFDerivAt_fixedPoint_of_contracting
    {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {q : ℝ≥0} {T : P × X → X} (hT : ∀ p : P, ContractingWith q (fun x ↦ T (p, x)))
    {p₀ : P} {L_P : ℝ} (_hLP : 0 ≤ L_P)
    (hlip_p : ∀ᶠ p in 𝓝 p₀,
      ‖T (p, ContractingWith.fixedPoint _ (hT p₀)) -
        T (p₀, ContractingWith.fixedPoint _ (hT p₀))‖ ≤ L_P * ‖p - p₀‖)
    {A_P : P →L[ℝ] X} {A_X : X →L[ℝ] X}
    (hAX : ‖A_X‖ ≤ (q : ℝ))
    (hderiv : HasFDerivAt T (A_P.coprod A_X) (p₀, ContractingWith.fixedPoint _ (hT p₀))) :
    ∃ D : P →L[ℝ] X,
      HasFDerivAt (fun p ↦ ContractingWith.fixedPoint _ (hT p)) D p₀ ∧
      (∀ v : P, D v = A_P v + A_X (D v)) ∧
      (∀ v : P, ‖D v‖ ≤ ‖A_P v‖ / (1 - (q : ℝ))) := by
  let z : P → X := fun p ↦ ContractingWith.fixedPoint _ (hT p)
  have hq_lt : (q : ℝ) < 1 := by exact_mod_cast (hT p₀).1
  have h1q_pos : 0 < 1 - (q : ℝ) := sub_pos.2 hq_lt
  have hlin_con : ∀ v : P, ContractingWith q (fun w : X ↦ A_P v + A_X w) := by
    intro v
    refine ⟨(hT p₀).1, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub]
    exact (A_X.le_opNorm (w₁ - w₂)).trans
      (mul_le_mul_of_nonneg_right hAX (norm_nonneg _))
  let dFun : P → X := fun v ↦ ContractingWith.fixedPoint _ (hlin_con v)
  have hd_fix : ∀ v : P, dFun v = A_P v + A_X (dFun v) := fun v ↦
    ((hlin_con v).fixedPoint_isFixedPt).symm
  have hd_norm : ∀ v : P, ‖dFun v‖ ≤ ‖A_P v‖ / (1 - (q : ℝ)) := by
    intro v
    have h1 : ‖dFun v‖ ≤ ‖A_P v‖ + (q : ℝ) * ‖dFun v‖ := by
      calc ‖dFun v‖ = ‖A_P v + A_X (dFun v)‖ := congrArg norm (hd_fix v)
        _ ≤ ‖A_P v‖ + ‖A_X (dFun v)‖ := norm_add_le _ _
        _ ≤ ‖A_P v‖ + (q : ℝ) * ‖dFun v‖ := by
          gcongr
          exact (A_X.le_opNorm _).trans (mul_le_mul_of_nonneg_right hAX (norm_nonneg _))
    rw [le_div_iff₀ h1q_pos]
    linarith
  have hd_add : ∀ u v : P, dFun (u + v) = dFun u + dFun v := by
    intro u v
    refine ((hlin_con (u + v)).fixedPoint_unique ?_).symm
    change A_P (u + v) + A_X (dFun u + dFun v) = dFun u + dFun v
    rw [map_add, map_add]
    conv_rhs => rw [hd_fix u, hd_fix v]
    abel
  have hd_smul : ∀ (c : ℝ) (v : P), dFun (c • v) = c • dFun v := by
    intro c v
    refine ((hlin_con (c • v)).fixedPoint_unique ?_).symm
    change A_P (c • v) + A_X (c • dFun v) = c • dFun v
    rw [map_smul, map_smul, ← smul_add, ← hd_fix v]
  let D : P →L[ℝ] X := LinearMap.mkContinuous
    { toFun := dFun
      map_add' := hd_add
      map_smul' := hd_smul }
    (‖A_P‖ / (1 - (q : ℝ)))
    (fun v ↦ (hd_norm v).trans
      ((div_le_div_of_nonneg_right (A_P.le_opNorm v) h1q_pos.le).trans_eq
        (div_mul_eq_mul_div _ _ _).symm))
  have hD_apply : ∀ v : P, D v = dFun v := fun _ ↦ rfl
  have hz_lip : ∀ᶠ p in 𝓝 p₀, ‖z p - z p₀‖ ≤ (L_P / (1 - (q : ℝ))) * ‖p - p₀‖ := by
    filter_upwards [hlip_p] with p hp
    have hfix_p : z p = T (p, z p) := ((hT p).fixedPoint_isFixedPt).symm
    have hfix_0 : z p₀ = T (p₀, z p₀) := ((hT p₀).fixedPoint_isFixedPt).symm
    have hstep : ‖T (p, z p) - T (p, z p₀)‖ ≤ (q : ℝ) * ‖z p - z p₀‖ := by
      simpa [dist_eq_norm] using (hT p).2.dist_le_mul (z p) (z p₀)
    have htri : ‖z p - z p₀‖ ≤ (q : ℝ) * ‖z p - z p₀‖ + L_P * ‖p - p₀‖ := by
      calc ‖z p - z p₀‖ = ‖(T (p, z p) - T (p, z p₀)) + (T (p, z p₀) - T (p₀, z p₀))‖ := by
            rw [← hfix_p, ← hfix_0]
            congr 1
            abel
        _ ≤ ‖T (p, z p) - T (p, z p₀)‖ + ‖T (p, z p₀) - T (p₀, z p₀)‖ := norm_add_le _ _
        _ ≤ (q : ℝ) * ‖z p - z p₀‖ + L_P * ‖p - p₀‖ := add_le_add hstep hp
    have hsub : (1 - (q : ℝ)) * ‖z p - z p₀‖ ≤ L_P * ‖p - p₀‖ := by linarith
    exact ((le_div_iff₀ h1q_pos).2 (by linarith)).trans_eq (div_mul_eq_mul_div _ _ _).symm
  refine ⟨D, ?_, fun v ↦ hd_fix v, fun v ↦ hd_norm v⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let M_lip : ℝ := max 1 (L_P / (1 - (q : ℝ)))
  have hM_pos : 0 < M_lip := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hc' : 0 < c * (1 - (q : ℝ)) / M_lip := div_pos (mul_pos hc h1q_pos) hM_pos
  have hT_o := Asymptotics.isLittleO_iff.1
    (hasFDerivAt_iff_isLittleO_nhds_zero.1 hderiv) hc'
  have hshift : Tendsto (fun h : P ↦ p₀ + h) (𝓝 0) (𝓝 p₀) := by
    have h0 := (tendsto_const_nhds (x := p₀)).add (tendsto_id (x := 𝓝 (0 : P)))
    rwa [add_zero] at h0
  have hcont_pair : Tendsto (fun h : P ↦ (h, z (p₀ + h) - z p₀)) (𝓝 0) (𝓝 (0, 0)) := by
    refine tendsto_id.prodMk_nhds (tendsto_zero_iff_norm_tendsto_zero.2 ?_)
    have hlim : Tendsto (fun h : P ↦ (L_P / (1 - (q : ℝ))) * ‖h‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : P)).const_mul (L_P / (1 - (q : ℝ)))
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hshift.eventually hz_lip] with h hh
    rw [norm_norm]
    rwa [add_sub_cancel_left] at hh
  filter_upwards [hshift.eventually hz_lip, hcont_pair.eventually hT_o] with h hh_lip hh_rem
  have hpair_norm : ‖(h, z (p₀ + h) - z p₀)‖ ≤ M_lip * ‖h‖ := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · exact le_mul_of_one_le_left (norm_nonneg h) (le_max_left _ _)
    · rw [add_sub_cancel_left] at hh_lip
      exact hh_lip.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg h))
  let rem : X := T (p₀ + h, z (p₀ + h)) - T (p₀, z p₀) -
    (A_P h + A_X (z (p₀ + h) - z p₀))
  have hrem_bd : ‖rem‖ ≤ (c * (1 - (q : ℝ)) / M_lip) * ‖(h, z (p₀ + h) - z p₀)‖ := by
    have hsum : z p₀ + (z (p₀ + h) - z p₀) = z (p₀ + h) := add_sub_cancel _ _
    have hpt : (p₀, z p₀) + (h, z (p₀ + h) - z p₀) = (p₀ + h, z (p₀ + h)) := by
      ext
      · rfl
      · exact hsum
    change ‖T ((p₀, z p₀) + (h, z (p₀ + h) - z p₀)) - T (p₀, z p₀) -
      (A_P.coprod A_X) (h, z (p₀ + h) - z p₀)‖ ≤ _ at hh_rem
    rwa [hpt, ContinuousLinearMap.coprod_apply] at hh_rem
  have hδz_eq : z (p₀ + h) - z p₀ = A_P h + A_X (z (p₀ + h) - z p₀) + rem := by
    have h1 : z (p₀ + h) = T (p₀ + h, z (p₀ + h)) := ((hT (p₀ + h)).fixedPoint_isFixedPt).symm
    have h0 : z p₀ = T (p₀, z p₀) := ((hT p₀).fixedPoint_isFixedPt).symm
    dsimp only [rem]
    conv_lhs => rw [h1, h0]
    abel
  have hdiff_eq : z (p₀ + h) - z p₀ - D h = A_X (z (p₀ + h) - z p₀ - D h) + rem := by
    rw [hD_apply, map_sub]
    conv_lhs => rw [hδz_eq, hd_fix h]
    abel
  have hnorm_diff : ‖z (p₀ + h) - z p₀ - D h‖ ≤
      (q : ℝ) * ‖z (p₀ + h) - z p₀ - D h‖ + ‖rem‖ := by
    calc ‖z (p₀ + h) - z p₀ - D h‖
        = ‖A_X (z (p₀ + h) - z p₀ - D h) + rem‖ := congrArg norm hdiff_eq
      _ ≤ ‖A_X (z (p₀ + h) - z p₀ - D h)‖ + ‖rem‖ := norm_add_le _ _
      _ ≤ (q : ℝ) * ‖z (p₀ + h) - z p₀ - D h‖ + ‖rem‖ := by
        gcongr
        exact (A_X.le_opNorm _).trans (mul_le_mul_of_nonneg_right hAX (norm_nonneg _))
  have hrem_h : ‖rem‖ ≤ c * (1 - (q : ℝ)) * ‖h‖ := by
    calc ‖rem‖ ≤ (c * (1 - (q : ℝ)) / M_lip) * (M_lip * ‖h‖) :=
          hrem_bd.trans (mul_le_mul_of_nonneg_left hpair_norm hc'.le)
      _ = c * (1 - (q : ℝ)) * ‖h‖ := by field_simp [hM_pos.ne']
  have h1q_mul : (1 - (q : ℝ)) * ‖z (p₀ + h) - z p₀ - D h‖ ≤
      (1 - (q : ℝ)) * (c * ‖h‖) := by
    linarith
  exact le_of_mul_le_mul_left h1q_mul h1q_pos

/-- Scalar implicit differentiation: if `G(τ, d τ) = 0` near `t₀`, `d` is locally Lipschitz at
`t₀`, and `G` is Fréchet differentiable at `(t₀, d t₀)` with nonzero second partial derivative,
then `d` is differentiable at `t₀` with derivative `-a_t / a_d`. -/
theorem hasDerivAt_implicit_scalar {G : ℝ × ℝ → ℝ} {d : ℝ → ℝ} {t₀ L a_t a_d : ℝ}
    (_hL : 0 ≤ L) (had : a_d ≠ 0)
    (hzero : ∀ᶠ τ in 𝓝 t₀, G (τ, d τ) = 0 ∧ |d τ - d t₀| ≤ L * |τ - t₀|)
    (hG : HasFDerivAt G
      (a_t • ContinuousLinearMap.fst ℝ ℝ ℝ + a_d • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (t₀, d t₀)) :
    HasDerivAt d (-a_t / a_d) t₀ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  let M : ℝ := max 1 L
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have had_pos : 0 < |a_d| := abs_pos.2 had
  have hc' : 0 < c * |a_d| / M := div_pos (mul_pos hc had_pos) hM_pos
  have hG_o := Asymptotics.isLittleO_iff.1
    (hasFDerivAt_iff_isLittleO_nhds_zero.1 hG) hc'
  have hshift : Tendsto (fun h : ℝ ↦ t₀ + h) (𝓝 0) (𝓝 t₀) := by
    have h0 := (tendsto_const_nhds (x := t₀)).add (tendsto_id (x := 𝓝 (0 : ℝ)))
    rwa [add_zero] at h0
  have hcont_pair : Tendsto (fun h : ℝ ↦ (h, d (t₀ + h) - d t₀)) (𝓝 0) (𝓝 (0, 0)) := by
    refine tendsto_id.prodMk_nhds (tendsto_zero_iff_norm_tendsto_zero.2 ?_)
    have hlim : Tendsto (fun h : ℝ ↦ L * ‖h‖) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : ℝ)).const_mul L
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hshift.eventually hzero] with h hh
    simpa [Real.norm_eq_abs, add_sub_cancel_left] using hh.2
  filter_upwards [hshift.eventually hzero, hcont_pair.eventually hG_o] with h hh_z hh_rem
  have h0_at : G (t₀, d t₀) = 0 := (hzero.self_of_nhds).1
  have hpair_norm : ‖(h, d (t₀ + h) - d t₀)‖ ≤ M * ‖h‖ := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    refine max_le ?_ ?_
    · exact le_mul_of_one_le_left (abs_nonneg h) (le_max_left _ _)
    · have hl := hh_z.2
      rw [add_sub_cancel_left] at hl
      exact hl.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg h))
  have hrem : |G (t₀ + h, d (t₀ + h)) - G (t₀, d t₀) -
      (a_t * h + a_d * (d (t₀ + h) - d t₀))| ≤
      (c * |a_d| / M) * ‖(h, d (t₀ + h) - d t₀)‖ := by
    have hpt : (t₀, d t₀) + (h, d (t₀ + h) - d t₀) = (t₀ + h, d (t₀ + h)) := by
      ext
      · rfl
      · exact add_sub_cancel _ _
    change ‖G ((t₀, d t₀) + (h, d (t₀ + h) - d t₀)) - G (t₀, d t₀) -
      (a_t • ContinuousLinearMap.fst ℝ ℝ ℝ + a_d • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (h, d (t₀ + h) - d t₀)‖ ≤ _ at hh_rem
    rw [hpt, Real.norm_eq_abs] at hh_rem
    simpa [smul_eq_mul] using hh_rem
  rw [hh_z.1, h0_at, sub_self, zero_sub, abs_neg] at hrem
  have hlin : |a_t * h + a_d * (d (t₀ + h) - d t₀)| ≤ c * |a_d| * ‖h‖ := by
    calc |a_t * h + a_d * (d (t₀ + h) - d t₀)|
        ≤ (c * |a_d| / M) * (M * ‖h‖) :=
          hrem.trans (mul_le_mul_of_nonneg_left hpair_norm hc'.le)
      _ = c * |a_d| * ‖h‖ := by field_simp [hM_pos.ne']
  rw [Real.norm_eq_abs, smul_eq_mul]
  have heq : d (t₀ + h) - d t₀ - h * (-a_t / a_d) =
      (a_t * h + a_d * (d (t₀ + h) - d t₀)) / a_d := by
    field_simp [had]
    ring
  rw [heq, abs_div]
  exact (div_le_iff₀ had_pos).2 (by simpa [Real.norm_eq_abs, mul_assoc, mul_comm |a_d|] using hlin)

end ParameterizedContraction

/-! ### 2. Smoothness and Uniform Bounds on `H`, `X_H`, and `g` -/

section SmoothBounds

/-- On an open set `V` where `H` is `C³`, the standard planar Hamiltonian vector field `X_H`
satisfies `X_H x = (fderiv ℝ H x (0, 1), -fderiv ℝ H x (1, 0))` and is `C²` on `V`. -/
theorem contDiffOn_hamiltonianVectorField_std {H : ℝ × ℝ → ℝ} {V : Set (ℝ × ℝ)}
    (hV_open : IsOpen V) (hH : ContDiffOn ℝ 3 H V) :
    ContDiffOn ℝ 2 (TauCeti.stdSymplecticForm.hamiltonianVectorField H) V ∧
      ∀ x ∈ V, TauCeti.stdSymplecticForm.hamiltonianVectorField H x =
        (fderiv ℝ H x (0, 1), -fderiv ℝ H x (1, 0)) := by
  have hfd : ContDiffOn ℝ 2 (fderiv ℝ H) V :=
    hH.fderiv_of_isOpen hV_open (by norm_num)
  have hform : ∀ x ∈ V, TauCeti.stdSymplecticForm.hamiltonianVectorField H x =
      (fderiv ℝ H x (0, 1), -fderiv ℝ H x (1, 0)) := by
    intro x hx
    have hdiff : DifferentiableAt ℝ H x :=
      (hH.differentiableOn (by norm_num) x hx).differentiableAt (hV_open.mem_nhds hx)
    have hcoprod : fderiv ℝ H x =
        (innerSL ℝ (fderiv ℝ H x (1, 0))).coprod (innerSL ℝ (fderiv ℝ H x (0, 1))) := by
      refine ContinuousLinearMap.ext fun v ↦ ?_
      have hv : v = v.1 • (1, 0) + v.2 • (0, 1) := by
        ext
        · simp
        · simp
      calc fderiv ℝ H x v
          = fderiv ℝ H x (v.1 • (1, 0) + v.2 • (0, 1)) := by rw [← hv]
        _ = v.1 * fderiv ℝ H x (1, 0) + v.2 * fderiv ℝ H x (0, 1) := by
            rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        _ = ((innerSL ℝ (fderiv ℝ H x (1, 0))).coprod
              (innerSL ℝ (fderiv ℝ H x (0, 1)))) v := by
            simp [ContinuousLinearMap.coprod_apply, coe_innerSL_apply, RCLike.inner_apply]
    have hhas : HasFDerivAt H
        ((innerSL ℝ (fderiv ℝ H x (1, 0))).coprod (innerSL ℝ (fderiv ℝ H x (0, 1)))) x := by
      rw [← hcoprod]
      exact hdiff.hasFDerivAt
    exact TauCeti.stdSymplecticForm_hamiltonianVectorField hhas
  have hpair : ContDiffOn ℝ 2
      (fun x : ℝ × ℝ ↦ (fderiv ℝ H x (0, 1), -fderiv ℝ H x (1, 0))) V :=
    (hfd.clm_apply contDiffOn_const).prodMk (hfd.clm_apply contDiffOn_const).neg
  exact ⟨hpair.congr hform, hform⟩

/-- Uniform bounds and convex-ball Lipschitz estimates for `H` and `X_H` on a bounded open set
`U` with `closure U ⊆ V`. -/
theorem exists_compactClosure_hamiltonian_bounds
    {H : ℝ × ℝ → ℝ} {U V : Set (ℝ × ℝ)}
    (hU_bdd : Bornology.IsBounded U) (hV_open : IsOpen V)
    (hUV : closure U ⊆ V) (hH : ContDiffOn ℝ 3 H V) :
    let X_H := TauCeti.stdSymplecticForm.hamiltonianVectorField H
    ∃ M_H : ℝ, 0 < M_H ∧
      (∀ x ∈ closure U, ‖H x‖ ≤ M_H ∧ ‖fderiv ℝ H x‖ ≤ M_H ∧
        ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ M_H ∧
        ‖fderiv ℝ (fderiv ℝ (fderiv ℝ H)) x‖ ≤ M_H ∧
        ‖X_H x‖ ≤ M_H ∧ ‖fderiv ℝ X_H x‖ ≤ M_H ∧
        ‖fderiv ℝ (fderiv ℝ X_H) x‖ ≤ M_H) ∧
      (∀ q : ℝ × ℝ, ∀ r : ℝ, closedBall q r ⊆ U →
        (∀ x ∈ closedBall q r, ∀ y ∈ closedBall q r,
          |H x - H y| ≤ M_H * ‖x - y‖ ∧
          ‖fderiv ℝ H x - fderiv ℝ H y‖ ≤ M_H * ‖x - y‖ ∧
          ‖fderiv ℝ (fderiv ℝ H) x - fderiv ℝ (fderiv ℝ H) y‖ ≤ M_H * ‖x - y‖ ∧
          ‖X_H x - X_H y‖ ≤ M_H * ‖x - y‖ ∧
          ‖fderiv ℝ X_H x - fderiv ℝ X_H y‖ ≤ M_H * ‖x - y‖)) := by
  intro X_H
  have hK : IsCompact (closure U) := hU_bdd.isCompact_closure
  have hX_c2 : ContDiffOn ℝ 2 X_H V := (contDiffOn_hamiltonianVectorField_std hV_open hH).1
  have hdH_c2 : ContDiffOn ℝ 2 (fderiv ℝ H) V := hH.fderiv_of_isOpen hV_open (by norm_num)
  have hd2H_c1 : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ H)) V :=
    hdH_c2.fderiv_of_isOpen hV_open (by norm_num)
  have hd3H_c0 : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ (fderiv ℝ H))) V :=
    hd2H_c1.fderiv_of_isOpen hV_open (by norm_num)
  have hdX_c1 : ContDiffOn ℝ 1 (fderiv ℝ X_H) V := hX_c2.fderiv_of_isOpen hV_open (by norm_num)
  have hd2X_c0 : ContDiffOn ℝ 0 (fderiv ℝ (fderiv ℝ X_H)) V :=
    hdX_c1.fderiv_of_isOpen hV_open (by norm_num)
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn (hH.continuousOn.mono hUV)
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn (hdH_c2.continuousOn.mono hUV)
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn (hd2H_c1.continuousOn.mono hUV)
  obtain ⟨B₃, hB₃⟩ := hK.exists_bound_of_continuousOn (hd3H_c0.continuousOn.mono hUV)
  obtain ⟨BX₀, hBX₀⟩ := hK.exists_bound_of_continuousOn (hX_c2.continuousOn.mono hUV)
  obtain ⟨BX₁, hBX₁⟩ := hK.exists_bound_of_continuousOn (hdX_c1.continuousOn.mono hUV)
  obtain ⟨BX₂, hBX₂⟩ := hK.exists_bound_of_continuousOn (hd2X_c0.continuousOn.mono hUV)
  let M_H : ℝ := max 1 (max B₀ (max B₁ (max B₂ (max B₃ (max BX₀ (max BX₁ BX₂))))))
  have hM_pos : 0 < M_H := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hbd : ∀ x ∈ closure U, ‖H x‖ ≤ M_H ∧ ‖fderiv ℝ H x‖ ≤ M_H ∧
      ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ M_H ∧
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ H)) x‖ ≤ M_H ∧
      ‖X_H x‖ ≤ M_H ∧ ‖fderiv ℝ X_H x‖ ≤ M_H ∧
      ‖fderiv ℝ (fderiv ℝ X_H) x‖ ≤ M_H := by
    intro x hx
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hB₀ x hx).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hB₁ x hx).trans ((le_max_left _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))
    · exact (hB₂ x hx).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _))))
    · exact (hB₃ x hx).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
    · exact (hBX₀ x hx).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _))))))
    · exact (hBX₁ x hx).trans ((le_max_left _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))))))
    · exact (hBX₂ x hx).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
          ((le_max_right _ _).trans (le_max_right _ _)))))))
  refine ⟨M_H, hM_pos, hbd, fun q r hball x hx y hy ↦ ?_⟩
  have hmem_V : ∀ z ∈ closedBall q r, z ∈ V := fun z hz ↦ hUV (subset_closure (hball hz))
  have hmem_cl : ∀ z ∈ closedBall q r, z ∈ closure U := fun z hz ↦ subset_closure (hball hz)
  have hconv := convex_closedBall q r
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa [Real.norm_eq_abs] using hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ ((hH.differentiableOn (by norm_num) z (hmem_V z hz)).differentiableAt
        (hV_open.mem_nhds (hmem_V z hz))).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz ↦ (hbd z (hmem_cl z hz)).2.1) hy hx
  · exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ ((hdH_c2.differentiableOn (by norm_num) z (hmem_V z hz)).differentiableAt
        (hV_open.mem_nhds (hmem_V z hz))).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz ↦ (hbd z (hmem_cl z hz)).2.2.1) hy hx
  · exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ ((hd2H_c1.differentiableOn (by norm_num) z (hmem_V z hz)).differentiableAt
        (hV_open.mem_nhds (hmem_V z hz))).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz ↦ (hbd z (hmem_cl z hz)).2.2.2.1) hy hx
  · exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ ((hX_c2.differentiableOn (by norm_num) z (hmem_V z hz)).differentiableAt
        (hV_open.mem_nhds (hmem_V z hz))).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz ↦ (hbd z (hmem_cl z hz)).2.2.2.2.2.1) hy hx
  · exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ ((hdX_c1.differentiableOn (by norm_num) z (hmem_V z hz)).differentiableAt
        (hV_open.mem_nhds (hmem_V z hz))).hasFDerivAt.hasFDerivWithinAt)
      (fun z hz ↦ (hbd z (hmem_cl z hz)).2.2.2.2.2.2) hy hx

/-- Joint Lipschitz bounds on `g` and `fderiv ℝ (Function.uncurry g)` over `ℝ × closedBall q r`
whenever `closedBall q r ⊆ U ⊆ closure U ⊆ V`. -/
theorem uncurry_perturbation_lipschitz_bounds
    {V U : Set (ℝ × ℝ)} (hV_open : IsOpen V) (hUV : closure U ⊆ V)
    {g : ℝ → (ℝ × ℝ) → ℝ × ℝ}
    (hg_smooth : ContDiffOn ℝ 2 (Function.uncurry g) (Set.univ ×ˢ V))
    {M_g : ℝ} (_hMg : 0 ≤ M_g)
    (hg_d1 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (Function.uncurry g) (t, u)‖ ≤ M_g)
    (hg_d2 : ∀ t : ℝ, ∀ u ∈ U, ‖fderiv ℝ (fderiv ℝ (Function.uncurry g)) (t, u)‖ ≤ M_g)
    {q : ℝ × ℝ} {r : ℝ} (hball : closedBall q r ⊆ U)
    {t₁ t₂ : ℝ} {u₁ u₂ : ℝ × ℝ} (hu₁ : u₁ ∈ closedBall q r) (hu₂ : u₂ ∈ closedBall q r) :
    ‖g t₁ u₁ - g t₂ u₂‖ ≤ M_g * (|t₁ - t₂| + ‖u₁ - u₂‖) ∧
      ‖fderiv ℝ (Function.uncurry g) (t₁, u₁) - fderiv ℝ (Function.uncurry g) (t₂, u₂)‖ ≤
        M_g * (|t₁ - t₂| + ‖u₁ - u₂‖) := by
  let S : Set (ℝ × (ℝ × ℝ)) := Set.univ ×ˢ closedBall q r
  have hS_conv : Convex ℝ S := convex_univ.prod (convex_closedBall q r)
  have hUV_open : IsOpen ((Set.univ : Set ℝ) ×ˢ V) := isOpen_univ.prod hV_open
  have hS_sub_U : ∀ p ∈ S, p.2 ∈ U := fun _ hp ↦ hball hp.2
  have hS_sub_V : ∀ p ∈ S, p ∈ Set.univ ×ˢ V :=
    fun p hp ↦ ⟨mem_univ p.1, hUV (subset_closure (hS_sub_U p hp))⟩
  have hfg_c1 : ContDiffOn ℝ 1 (fderiv ℝ (Function.uncurry g)) (Set.univ ×ˢ V) :=
    hg_smooth.fderiv_of_isOpen hUV_open (by norm_num)
  have hp₁ : (t₁, u₁) ∈ S := ⟨mem_univ t₁, hu₁⟩
  have hp₂ : (t₂, u₂) ∈ S := ⟨mem_univ t₂, hu₂⟩
  have hnorm_le : ‖(t₁, u₁) - (t₂, u₂)‖ ≤ |t₁ - t₂| + ‖u₁ - u₂‖ := by
    rw [Prod.mk_sub_mk, Prod.norm_def, Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (abs_nonneg _))
  have hMg_nn : 0 ≤ M_g := (norm_nonneg _).trans (hg_d1 t₁ u₁ (hball hu₁))
  constructor
  · have h1 := hS_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := Function.uncurry g)
      (fun p hp ↦ ((hg_smooth.differentiableOn (by norm_num) p (hS_sub_V p hp)).differentiableAt
        (hUV_open.mem_nhds (hS_sub_V p hp))).hasFDerivAt.hasFDerivWithinAt)
      (fun p hp ↦ hg_d1 p.1 p.2 (hS_sub_U p hp)) hp₂ hp₁
    exact h1.trans (mul_le_mul_of_nonneg_left hnorm_le hMg_nn)
  · have h2 := hS_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fderiv ℝ (Function.uncurry g))
      (fun p hp ↦ ((hfg_c1.differentiableOn (by norm_num) p (hS_sub_V p hp)).differentiableAt
        (hUV_open.mem_nhds (hS_sub_V p hp))).hasFDerivAt.hasFDerivWithinAt)
      (fun p hp ↦ hg_d2 p.1 p.2 (hS_sub_U p hp)) hp₂ hp₁
    exact h2.trans (mul_le_mul_of_nonneg_left hnorm_le hMg_nn)

end SmoothBounds

/-! ### 3. Diagonal Planar Saddle Linearization and Unperturbed Homoclinic Decay -/

section DiagonalSaddle

/-- Diagonal continuous linear map `(v₁, v₂) ↦ (lam₁ * v₁, lam₂ * v₂)` on `ℝ × ℝ`. -/
noncomputable def diagSaddleCLM (lam₁ lam₂ : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (lam₁ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (lam₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Coordinate evaluation of `Dynamics.diagSaddleCLM`. -/
@[simp]
theorem diagSaddleCLM_apply (lam₁ lam₂ : ℝ) (v : ℝ × ℝ) :
    diagSaddleCLM lam₁ lam₂ v = (lam₁ * v.1, lam₂ * v.2) := rfl

/-- Stable coordinate projection `(v₁, v₂) ↦ (v₁, 0)` on `ℝ × ℝ`. -/
noncomputable def diagStableProj : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0

/-- Coordinate evaluation of `Dynamics.diagStableProj`. -/
@[simp]
theorem diagStableProj_apply (v : ℝ × ℝ) :
    diagStableProj v = (v.1, 0) := rfl

/-- `diagStableProj` is idempotent. -/
theorem isIdempotentElem_diagStableProj : IsIdempotentElem diagStableProj := by
  rw [IsIdempotentElem]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  ext
  · rfl
  · rfl

/-- `diagSaddleCLM lam₁ lam₂` commutes with `diagStableProj`. -/
theorem commute_diagSaddleCLM_diagStableProj (lam₁ lam₂ : ℝ) :
    Commute (diagSaddleCLM lam₁ lam₂) diagStableProj := by
  rw [Commute, SemiconjBy]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  ext
  · simp [mul_apply_eq_comp]
  · simp [mul_apply_eq_comp]

/-- Explicit action of `exp (t • diagSaddleCLM lam₁ lam₂)` on `diagStableProj v`. -/
theorem exp_diagSaddleCLM_stable (lam₁ lam₂ t : ℝ) (v : ℝ × ℝ) :
    NormedSpace.exp (t • diagSaddleCLM lam₁ lam₂) (diagStableProj v) =
      (Real.exp (lam₁ * t) * v.1, 0) := by
  have heig : (t • diagSaddleCLM lam₁ lam₂) (diagStableProj v) =
      (lam₁ * t) • diagStableProj v := by
    ext
    · simp only [smul_apply, diagSaddleCLM_apply, diagStableProj_apply,
        Prod.smul_fst, smul_eq_mul]
      ring
    · simp
  rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul _ heig, Real.exp_eq_exp_ℝ]
  ext
  · simp
  · simp

/-- Explicit action of `exp (t • diagSaddleCLM lam₁ lam₂)` on `v - diagStableProj v`. -/
theorem exp_diagSaddleCLM_unstable (lam₁ lam₂ t : ℝ) (v : ℝ × ℝ) :
    NormedSpace.exp (t • diagSaddleCLM lam₁ lam₂) (v - diagStableProj v) =
      (0, Real.exp (lam₂ * t) * v.2) := by
  have heig : (t • diagSaddleCLM lam₁ lam₂) (v - diagStableProj v) =
      (lam₂ * t) • (v - diagStableProj v) := by
    ext
    · simp
    · simp only [smul_apply, diagSaddleCLM_apply, diagStableProj_apply,
        Prod.snd_sub, Prod.smul_snd, smul_eq_mul, sub_zero]
      ring
  rw [ContinuousLinearMap.exp_apply_of_apply_eq_smul _ heig, Real.exp_eq_exp_ℝ]
  ext
  · simp
  · simp

/-- Forward exponential dichotomy bound with `K = 1` for `diagSaddleCLM lam₁ lam₂`. -/
theorem norm_exp_diagSaddleCLM_stable_le {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ < 0) (hlam₂ : 0 < lam₂)
    {t : ℝ} (ht : 0 ≤ t) (v : ℝ × ℝ) :
    ‖NormedSpace.exp (t • diagSaddleCLM lam₁ lam₂) (diagStableProj v)‖ ≤
      (1 : ℝ≥0) * Real.exp (-((Real.toNNReal (min (-lam₁) lam₂) : ℝ≥0) : ℝ) * t) * ‖v‖ := by
  have hα_pos : 0 < min (-lam₁) lam₂ := lt_min (neg_pos.2 hlam₁) hlam₂
  rw [exp_diagSaddleCLM_stable, Prod.norm_def, Real.norm_eq_abs, norm_zero,
    max_eq_left (abs_nonneg _), abs_mul, abs_of_pos (Real.exp_pos _),
    Real.coe_toNNReal _ hα_pos.le, NNReal.coe_one, one_mul]
  have hexp : Real.exp (lam₁ * t) ≤ Real.exp (-min (-lam₁) lam₂ * t) := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ ht)
    linarith [min_le_left (-lam₁) lam₂]
  have hv : |v.1| ≤ ‖v‖ := le_max_left _ _
  exact mul_le_mul hexp hv (abs_nonneg _) (Real.exp_pos _).le

/-- Backward exponential dichotomy bound with `K = 1` for `diagSaddleCLM lam₁ lam₂`. -/
theorem norm_exp_diagSaddleCLM_unstable_le {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ < 0) (hlam₂ : 0 < lam₂)
    {t : ℝ} (ht : t ≤ 0) (v : ℝ × ℝ) :
    ‖NormedSpace.exp (t • diagSaddleCLM lam₁ lam₂) (v - diagStableProj v)‖ ≤
      (1 : ℝ≥0) * Real.exp (((Real.toNNReal (min (-lam₁) lam₂) : ℝ≥0) : ℝ) * t) * ‖v‖ := by
  have hα_pos : 0 < min (-lam₁) lam₂ := lt_min (neg_pos.2 hlam₁) hlam₂
  rw [exp_diagSaddleCLM_unstable, Prod.norm_def, norm_zero, Real.norm_eq_abs,
    max_eq_right (abs_nonneg _), abs_mul, abs_of_pos (Real.exp_pos _),
    Real.coe_toNNReal _ hα_pos.le, NNReal.coe_one, one_mul]
  have hexp : Real.exp (lam₂ * t) ≤ Real.exp (min (-lam₁) lam₂ * t) := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right ?_ ht)
    exact min_le_right (-lam₁) lam₂
  have hv : |v.2| ≤ ‖v‖ := le_max_right _ _
  exact mul_le_mul hexp hv (abs_nonneg _) (Real.exp_pos _).le

/-- Conservation of Hamiltonian energy, critical-point vanishing `fderiv ℝ H p₀ = 0`, and
two-sided exponential decay at rate `min (-lam₁) lam₂ / 2` along an unperturbed homoclinic
orbit `u_h`. -/
theorem exists_homoclinic_decay_and_energy
    {H : ℝ × ℝ → ℝ} {U V : Set (ℝ × ℝ)}
    (hU_bdd : Bornology.IsBounded U) (hV_open : IsOpen V)
    (hUV : closure U ⊆ V) (hH : ContDiffOn ℝ 3 H V)
    {p₀ : ℝ × ℝ} {u_h : ℝ → ℝ × ℝ} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hp₀_mem : closedBall p₀ δ₀ ⊆ U)
    (hu_mem : ∀ t : ℝ, closedBall (u_h t) δ₀ ⊆ U)
    {e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)} {lam₁ lam₂ : ℝ}
    (hX_p₀ : TauCeti.stdSymplecticForm.hamiltonianVectorField H p₀ = 0)
    (hlam₁ : lam₁ < 0) (hlam₂ : 0 < lam₂)
    (hconj : ∀ v : ℝ × ℝ,
      fderiv ℝ (TauCeti.stdSymplecticForm.hamiltonianVectorField H) p₀ (e v) =
        e (lam₁ * v.1, lam₂ * v.2))
    (hhom : IsHomoclinicOrbit (TauCeti.stdSymplecticForm.hamiltonianVectorField H) p₀ u_h) :
    let X_H := TauCeti.stdSymplecticForm.hamiltonianVectorField H
    let α₀ := min (-lam₁) lam₂
    fderiv ℝ H p₀ = 0 ∧
      (∀ t : ℝ, H (u_h t) = H p₀) ∧
      ∃ C_hom > 0, ∀ t : ℝ,
        ‖u_h t - p₀‖ ≤ C_hom * Real.exp (-(α₀ / 2) * |t|) ∧
        ‖X_H (u_h t)‖ ≤ C_hom * Real.exp (-(α₀ / 2) * |t|) ∧
        ‖fderiv ℝ H (u_h t)‖ ≤ C_hom * Real.exp (-(α₀ / 2) * |t|) := by
  intro X_H α₀
  have hfd_p₀ : fderiv ℝ H p₀ = 0 :=
    (TauCeti.SymplecticForm.hamiltonianVectorField_eq_zero_iff
      TauCeti.stdSymplecticForm H p₀).1 hX_p₀
  have hp₀_V : p₀ ∈ V := hUV (subset_closure (hp₀_mem (mem_closedBall_self hδ₀.le)))
  have hu_V : ∀ t : ℝ, u_h t ∈ V :=
    fun t ↦ hUV (subset_closure (hu_mem t (mem_closedBall_self hδ₀.le)))
  have hH_const : ∀ t : ℝ, H (u_h t) = H (u_h 0) := by
    intro t
    exact TauCeti.SymplecticForm.apply_eq_of_hasDerivWithinAt_hamiltonianVectorField
      TauCeti.stdSymplecticForm isPreconnected_univ
      (fun s _ ↦ (hhom.hasDerivAt s).hasDerivWithinAt)
      (fun s _ ↦ (hH.differentiableOn (by norm_num) (u_h s) (hu_V s)).differentiableAt
        (hV_open.mem_nhds (hu_V s)))
      (mem_univ 0) (mem_univ t)
  have hH_eq_p₀ : ∀ t : ℝ, H (u_h t) = H p₀ := by
    have hcont_p₀ : ContinuousAt H p₀ :=
      hH.continuousOn.continuousAt (hV_open.mem_nhds hp₀_V)
    have htend : Tendsto (fun s : ℝ ↦ H (u_h s)) atTop (𝓝 (H p₀)) :=
      hcont_p₀.tendsto.comp hhom.tendsto_atTop
    have htend_const : Tendsto (fun s : ℝ ↦ H (u_h s)) atTop (𝓝 (H (u_h 0))) := by
      simpa only [hH_const] using (tendsto_const_nhds (x := H (u_h 0)))
    have h0_eq : H (u_h 0) = H p₀ := tendsto_nhds_unique htend_const htend
    exact fun t ↦ (hH_const t).trans h0_eq
  obtain ⟨M_H, hMH_pos, hMH_bd, hMH_lip⟩ :=
    exists_compactClosure_hamiltonian_bounds hU_bdd hV_open hUV hH
  have hX_c2 : ContDiffOn ℝ 2 X_H V := (contDiffOn_hamiltonianVectorField_std hV_open hH).1
  have hα₀_pos : 0 < α₀ := lt_min (neg_pos.2 hlam₁) hlam₂
  let A := diagSaddleCLM lam₁ lam₂
  let P := diagStableProj
  let N₀ : (ℝ × ℝ) → (ℝ × ℝ) := fun w ↦
    e.symm (X_H (p₀ + e w) - X_H p₀ - fderiv ℝ X_H p₀ (e w))
  have hN₀_zero : N₀ 0 = 0 := by simp [N₀]
  let Ne_norm : ℝ := ‖(e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖
  let Nes_norm : ℝ := ‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))‖
  let L_coef : ℝ := Nes_norm * M_H * Ne_norm ^ 2 + 1
  have hL_pos : 0 < L_coef := by positivity
  let r_e : ℝ := min (δ₀ / (Ne_norm + 1)) (α₀ / (16 * L_coef))
  have hr_e_pos : 0 < r_e := lt_min (div_pos hδ₀ (by positivity)) (div_pos hα₀_pos (by positivity))
  have hr_e_ball : ∀ w ∈ closedBall (0 : ℝ × ℝ) r_e, p₀ + e w ∈ closedBall p₀ δ₀ := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    have hw' : ‖w‖ ≤ δ₀ / (Ne_norm + 1) :=
      (mem_closedBall_zero_iff.1 hw).trans (min_le_left _ _)
    calc ‖e w‖ ≤ Ne_norm * ‖w‖ := (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm w
      _ ≤ (Ne_norm + 1) * ‖w‖ := by
          gcongr
          linarith
      _ ≤ (Ne_norm + 1) * (δ₀ / (Ne_norm + 1)) :=
          mul_le_mul_of_nonneg_left hw' (by positivity)
      _ = δ₀ := mul_div_cancel₀ _ (by positivity)
  let ε_lip : ℝ≥0 := Real.toNNReal (L_coef * r_e)
  have hN₀_lip : LipschitzOnWith ε_lip N₀ (closedBall 0 r_e) := by
    refine (convex_closedBall (0 : ℝ × ℝ) r_e).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (f' := fun w ↦ (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp
        ((fderiv ℝ X_H (p₀ + e w) - fderiv ℝ X_H p₀).comp (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))))
      (fun w hw ↦ ?_) (fun w hw ↦ ?_)
    · have hwV : p₀ + e w ∈ V := hUV (subset_closure (hp₀_mem (hr_e_ball w hw)))
      have hX_d : HasFDerivAt X_H (fderiv ℝ X_H (p₀ + e w)) (p₀ + e w) :=
        ((hX_c2.differentiableOn (by norm_num) _ hwV).differentiableAt
          (hV_open.mem_nhds hwV)).hasFDerivAt
      have hcomp1 : HasFDerivAt (fun z ↦ X_H (p₀ + e z))
          ((fderiv ℝ X_H (p₀ + e w)).comp (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) w :=
        hX_d.comp w ((e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.const_add p₀)
      have hcomp2 : HasFDerivAt (fun z ↦ fderiv ℝ X_H p₀ (e z))
          ((fderiv ℝ X_H p₀).comp (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ))) w :=
        (fderiv ℝ X_H p₀).hasFDerivAt.comp w (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt
      have hsub := (hcomp1.sub_const (X_H p₀)).sub hcomp2
      exact ((e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.comp w
        hsub).hasFDerivWithinAt.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp)
    · rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity)]
      have hw_norm : ‖w‖ ≤ r_e := mem_closedBall_zero_iff.1 hw
      have hdiff_dX : ‖fderiv ℝ X_H (p₀ + e w) - fderiv ℝ X_H p₀‖ ≤ M_H * Ne_norm * r_e := by
        have hl := (hMH_lip p₀ δ₀ hp₀_mem (p₀ + e w) (hr_e_ball w hw) p₀
          (mem_closedBall_self hδ₀.le)).2.2.2.2
        rw [add_sub_cancel_left] at hl
        calc ‖fderiv ℝ X_H (p₀ + e w) - fderiv ℝ X_H p₀‖
            ≤ M_H * ‖e w‖ := hl
          _ ≤ M_H * (Ne_norm * ‖w‖) :=
              mul_le_mul_of_nonneg_left ((e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm w) hMH_pos.le
          _ ≤ M_H * (Ne_norm * r_e) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hw_norm (norm_nonneg _)) hMH_pos.le
          _ = M_H * Ne_norm * r_e := by ring
      calc ‖(e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).comp
              ((fderiv ℝ X_H (p₀ + e w) - fderiv ℝ X_H p₀).comp (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))‖
          ≤ Nes_norm * (‖fderiv ℝ X_H (p₀ + e w) - fderiv ℝ X_H p₀‖ * Ne_norm) :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
        _ ≤ Nes_norm * ((M_H * Ne_norm * r_e) * Ne_norm) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hdiff_dX (norm_nonneg _)) (norm_nonneg _)
        _ ≤ L_coef * r_e := by
            dsimp only [L_coef]
            nlinarith [hr_e_pos]
  have hsmall_real : 2 * (1 : ℝ) * (((ε_lip * 2 : ℝ≥0) : ℝ)) < α₀ - α₀ / 2 := by
    rw [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ (by positivity)]
    have hre_le : r_e ≤ α₀ / (16 * L_coef) := min_le_right _ _
    have h1 : 4 * (L_coef * r_e) ≤ α₀ / 4 := by
      calc 4 * (L_coef * r_e) ≤ 4 * (L_coef * (α₀ / (16 * L_coef))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hre_le hL_pos.le) (by norm_num)
        _ = α₀ / 4 := by
            field_simp [hL_pos.ne']
            ring
    linarith
  have hsmall_gap : 2 * ((1 : ℝ≥0) : ℝ) * (((ε_lip * 2 : ℝ≥0) : ℝ)) <
      ((Real.toNNReal (min (-lam₁) lam₂) : ℝ≥0) : ℝ) - α₀ / 2 := by
    rw [NNReal.coe_one, Real.coe_toNNReal _ hα₀_pos.le]
    exact hsmall_real
  have hden_pos : 0 < 1 - 2 * 1 * ((ε_lip * 2 : ℝ≥0) : ℝ) / (α₀ - α₀ / 2) := by
    have hdiv : 2 * 1 * ((ε_lip * 2 : ℝ≥0) : ℝ) / (α₀ - α₀ / 2) < 1 :=
      (div_lt_one (by linarith)).2 hsmall_real
    linarith
  let w_h : ℝ → ℝ × ℝ := fun t ↦ e.symm (u_h t - p₀)
  have hw_deriv : ∀ t : ℝ, HasDerivAt w_h (A (w_h t) + N₀ (w_h t)) t := by
    intro t
    have hd := (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t
      ((hhom.hasDerivAt t).sub_const p₀)
    refine hd.congr_deriv ?_
    have he_wh : p₀ + e (w_h t) = u_h t := by simp [w_h]
    have hA_wh : e (A (w_h t)) = fderiv ℝ X_H p₀ (e (w_h t)) := (hconj (w_h t)).symm
    dsimp only [N₀, X_H] at hX_p₀ hA_wh ⊢
    rw [he_wh, hX_p₀, sub_zero, map_sub, ← hA_wh, ContinuousLinearEquiv.symm_apply_apply]
    abel
  have hw_top : Tendsto w_h atTop (𝓝 0) := by
    have h0 := (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).continuous.tendsto 0
    rw [map_zero] at h0
    exact h0.comp (by simpa using hhom.tendsto_atTop.sub_const p₀)
  have hw_bot : Tendsto w_h atBot (𝓝 0) := by
    have h0 := (e.symm : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).continuous.tendsto 0
    rw [map_zero] at h0
    exact h0.comp (by simpa using hhom.tendsto_atBot.sub_const p₀)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hw_top.norm.eventually
    (gt_mem_nhds (by simpa using hr_e_pos)))
  obtain ⟨T₂, hT₂⟩ := eventually_atBot.1 (hw_bot.norm.eventually
    (gt_mem_nhds (by simpa using hr_e_pos)))
  let T₀ : ℝ := max 1 (max T₁ (-T₂))
  have hw_fwd_maps : MapsTo (fun s ↦ w_h (T₀ + s)) (Ici 0) (closedBall 0 r_e) := by
    intro s hs
    rw [mem_closedBall_zero_iff]
    refine (hT₁ (T₀ + s) ?_).le
    have h1 : T₁ ≤ T₀ := (le_max_left T₁ (-T₂)).trans (le_max_right 1 _)
    linarith [mem_Ici.1 hs]
  have hw_fwd_curve : IsIntegralCurveOn (fun s ↦ w_h (T₀ + s))
      (fun _ z ↦ A z + (N₀ ∘ TauCeti.radialRetraction r_e) z) (Ici 0) :=
    (ContinuousLinearMap.isIntegralCurveOn_comp_radialRetraction_iff hw_fwd_maps).1
      (fun s _ ↦ ((hw_deriv (T₀ + s)).comp_const_add T₀ s).hasDerivWithinAt)
  have h_fwd_dec : ∀ s : ℝ, 0 ≤ s → ‖w_h (T₀ + s)‖ ≤
      (1 : ℝ) / (1 - 2 * 1 * ((ε_lip * 2 : ℝ≥0) : ℝ) / (α₀ - α₀ / 2)) *
        Real.exp (-(α₀ / 2) * s) * r_e := by
    intro s hs
    have hbd := ContinuousLinearMap.norm_le_of_isIntegralCurveOn_of_bounded
      (hs := fun τ hτ v ↦ norm_exp_diagSaddleCLM_stable_le hlam₁ hlam₂ hτ v)
      (hu := fun τ hτ v ↦ norm_exp_diagSaddleCLM_unstable_le hlam₁ hlam₂ hτ v)
      (hN := hN₀_lip.comp_radialRetraction hr_e_pos.le)
      (by simp [hN₀_zero]) isIdempotentElem_diagStableProj
      (commute_diagSaddleCLM_diagStableProj lam₁ lam₂)
      (by positivity : 0 ≤ α₀ / 2) hsmall_gap hw_fwd_curve (B := r_e)
      (fun τ hτ ↦ mem_closedBall_zero_iff.1 (hw_fwd_maps hτ)) hs
    rw [Real.coe_toNNReal _ hα₀_pos.le, NNReal.coe_one] at hbd
    have hw0 : ‖w_h (T₀ + 0)‖ ≤ r_e := mem_closedBall_zero_iff.1 (hw_fwd_maps (mem_Ici.2 le_rfl))
    exact hbd.trans (mul_le_mul_of_nonneg_left hw0 (by positivity))
  have hw_bwd_maps : MapsTo (fun s ↦ w_h (-T₀ - s)) (Ici 0) (closedBall 0 r_e) := by
    intro s hs
    rw [mem_closedBall_zero_iff]
    refine (hT₂ (-T₀ - s) ?_).le
    have h1 : -T₂ ≤ T₀ := (le_max_right T₁ (-T₂)).trans (le_max_right 1 _)
    linarith [mem_Ici.1 hs]
  let Q := ContinuousLinearMap.id ℝ (ℝ × ℝ) - P
  have hQ_idem : IsIdempotentElem Q := isIdempotentElem_diagStableProj.one_sub
  have hAQ_comm : Commute (-A) Q :=
    ((Commute.one_right A).sub_right (commute_diagSaddleCLM_diagStableProj lam₁ lam₂)).neg_left
  have hs_rev : ∀ τ : ℝ, 0 ≤ τ → ∀ v : ℝ × ℝ,
      ‖NormedSpace.exp (τ • (-A)) (Q v)‖ ≤
        (1 : ℝ≥0) * Real.exp (-((Real.toNNReal (min (-lam₁) lam₂) : ℝ≥0) : ℝ) * τ) * ‖v‖ := by
    intro τ hτ v
    simpa only [Q, sub_apply, ContinuousLinearMap.id_apply, smul_neg,
      neg_smul, neg_neg, mul_neg, neg_mul] using
      norm_exp_diagSaddleCLM_unstable_le hlam₁ hlam₂ (neg_nonpos.2 hτ) v
  have hu_rev : ∀ τ : ℝ, τ ≤ 0 → ∀ v : ℝ × ℝ,
      ‖NormedSpace.exp (τ • (-A)) (v - Q v)‖ ≤
        (1 : ℝ≥0) * Real.exp (((Real.toNNReal (min (-lam₁) lam₂) : ℝ≥0) : ℝ) * τ) * ‖v‖ := by
    intro τ hτ v
    simpa only [Q, sub_apply, ContinuousLinearMap.id_apply, sub_sub_cancel,
      smul_neg, neg_smul, neg_neg, mul_neg, neg_mul] using
      norm_exp_diagSaddleCLM_stable_le hlam₁ hlam₂ (neg_nonneg.2 hτ) v
  have hw_bwd_curve : IsIntegralCurveOn (fun s ↦ w_h (-T₀ - s))
      (fun _ z ↦ (-A) z + ((-N₀) ∘ TauCeti.radialRetraction r_e) z) (Ici 0) :=
    (ContinuousLinearMap.isIntegralCurveOn_comp_radialRetraction_iff hw_bwd_maps).1
      (fun s _ ↦ by
        have h1 : HasDerivAt (fun r : ℝ ↦ -T₀ - r) (-1) s := (hasDerivAt_id s).const_sub (-T₀)
        have h2 := (hw_deriv (-T₀ - s)).scomp s h1
        refine h2.hasDerivWithinAt.congr_deriv ?_
        simp only [neg_apply, Pi.neg_apply, neg_one_smul, neg_add])
  have h_bwd_dec : ∀ s : ℝ, 0 ≤ s → ‖w_h (-T₀ - s)‖ ≤
      (1 : ℝ) / (1 - 2 * 1 * ((ε_lip * 2 : ℝ≥0) : ℝ) / (α₀ - α₀ / 2)) *
        Real.exp (-(α₀ / 2) * s) * r_e := by
    intro s hs
    have hN_neg_lip : LipschitzOnWith ε_lip (-N₀) (closedBall 0 r_e) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
      have hneg : (-N₀) x - (-N₀) y = -(N₀ x - N₀ y) := by
        simp only [Pi.neg_apply]
        abel
      rw [dist_eq_norm, dist_eq_norm, hneg, norm_neg]
      simpa [dist_eq_norm] using hN₀_lip.dist_le_mul x hx y hy
    have hbd := ContinuousLinearMap.norm_le_of_isIntegralCurveOn_of_bounded
      (hs := hs_rev) (hu := hu_rev)
      (hN := hN_neg_lip.comp_radialRetraction hr_e_pos.le)
      (by simp [hN₀_zero]) hQ_idem hAQ_comm
      (by positivity : 0 ≤ α₀ / 2) hsmall_gap hw_bwd_curve (B := r_e)
      (fun τ hτ ↦ mem_closedBall_zero_iff.1 (hw_bwd_maps hτ)) hs
    rw [Real.coe_toNNReal _ hα₀_pos.le, NNReal.coe_one] at hbd
    have hw0 : ‖w_h (-T₀ - 0)‖ ≤ r_e :=
      mem_closedBall_zero_iff.1 (hw_bwd_maps (mem_Ici.2 le_rfl))
    exact hbd.trans (mul_le_mul_of_nonneg_left hw0 (by positivity))
  have hu_cont : Continuous u_h :=
    continuous_iff_continuousAt.2 fun t ↦ (hhom.hasDerivAt t).continuousAt
  obtain ⟨B_mid, hB_mid⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hu_cont.sub continuous_const).continuousOn : ContinuousOn (fun t ↦ u_h t - p₀) (Icc (-T₀) T₀))
  let K_tail : ℝ := Ne_norm *
    ((1 : ℝ) / (1 - 2 * 1 * ((ε_lip * 2 : ℝ≥0) : ℝ) / (α₀ - α₀ / 2)) * r_e) *
      Real.exp ((α₀ / 2) * T₀)
  let C_u : ℝ := max 1 (max (max B_mid 0 * Real.exp ((α₀ / 2) * T₀)) K_tail)
  have hCu_pos : 0 < C_u := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hu_dec : ∀ t : ℝ, ‖u_h t - p₀‖ ≤ C_u * Real.exp (-(α₀ / 2) * |t|) := by
    intro t
    rcases lt_or_ge (|t|) T₀ with hmid | htail
    · have ht_icc : t ∈ Icc (-T₀) T₀ := abs_le.1 hmid.le
      have h1 : ‖u_h t - p₀‖ ≤ max B_mid 0 := (hB_mid t ht_icc).trans (le_max_left _ _)
      have hexp1 : 1 ≤ Real.exp ((α₀ / 2) * T₀ - (α₀ / 2) * |t|) :=
        Real.one_le_exp (by nlinarith [hmid.le])
      calc ‖u_h t - p₀‖ ≤ max B_mid 0 * Real.exp ((α₀ / 2) * T₀ - (α₀ / 2) * |t|) :=
            h1.trans (le_mul_of_one_le_right (le_max_right B_mid 0) hexp1)
        _ = (max B_mid 0 * Real.exp ((α₀ / 2) * T₀)) * Real.exp (-(α₀ / 2) * |t|) := by
            rw [sub_eq_add_neg, Real.exp_add, ← mul_assoc, neg_mul]
        _ ≤ C_u * Real.exp (-(α₀ / 2) * |t|) :=
            mul_le_mul_of_nonneg_right
              ((le_max_left _ _).trans (le_max_right _ _)) (Real.exp_pos _).le
    · rcases le_total 0 t with ht0 | ht0
      · rw [abs_of_nonneg ht0] at htail ⊢
        have hs : 0 ≤ t - T₀ := sub_nonneg.2 htail
        have hew : u_h t - p₀ = e (w_h (T₀ + (t - T₀))) := by
          rw [add_sub_cancel]
          simp [w_h]
        rw [hew]
        calc ‖e (w_h (T₀ + (t - T₀)))‖
            ≤ Ne_norm * ‖w_h (T₀ + (t - T₀))‖ := (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _
          _ ≤ Ne_norm * ((1 : ℝ) / (1 - 2 * 1 * ((ε_lip * 2 : ℝ≥0) : ℝ) / (α₀ - α₀ / 2)) *
                Real.exp (-(α₀ / 2) * (t - T₀)) * r_e) :=
              mul_le_mul_of_nonneg_left (h_fwd_dec (t - T₀) hs) (norm_nonneg _)
          _ = K_tail * Real.exp (-(α₀ / 2) * t) := by
              dsimp only [K_tail]
              rw [show -(α₀ / 2) * (t - T₀) = (α₀ / 2) * T₀ + -(α₀ / 2) * t by ring, Real.exp_add]
              ring
          _ ≤ C_u * Real.exp (-(α₀ / 2) * t) :=
              mul_le_mul_of_nonneg_right
                ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le
      · rw [abs_of_nonpos ht0] at htail ⊢
        have hs : 0 ≤ -t - T₀ := sub_nonneg.2 htail
        have hew : u_h t - p₀ = e (w_h (-T₀ - (-t - T₀))) := by
          rw [show -T₀ - (-t - T₀) = t by ring]
          simp [w_h]
        rw [hew]
        calc ‖e (w_h (-T₀ - (-t - T₀)))‖
            ≤ Ne_norm * ‖w_h (-T₀ - (-t - T₀))‖ := (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)).le_opNorm _
          _ ≤ Ne_norm * ((1 : ℝ) / (1 - 2 * 1 * ((ε_lip * 2 : ℝ≥0) : ℝ) / (α₀ - α₀ / 2)) *
                Real.exp (-(α₀ / 2) * (-t - T₀)) * r_e) :=
              mul_le_mul_of_nonneg_left (h_bwd_dec (-t - T₀) hs) (norm_nonneg _)
          _ = K_tail * Real.exp (-(α₀ / 2) * (-t)) := by
              dsimp only [K_tail]
              rw [show -(α₀ / 2) * (-t - T₀) = (α₀ / 2) * T₀ + -(α₀ / 2) * (-t) by ring,
                Real.exp_add]
              ring
          _ ≤ C_u * Real.exp (-(α₀ / 2) * (-t)) :=
              mul_le_mul_of_nonneg_right
                ((le_max_right _ _).trans (le_max_right _ _)) (Real.exp_pos _).le
  let C_hom : ℝ := max C_u (M_H * max C_u (C_u / δ₀))
  have hChom_pos : 0 < C_hom := lt_of_lt_of_le hCu_pos (le_max_left _ _)
  refine ⟨hfd_p₀, hH_eq_p₀, C_hom, hChom_pos, fun t ↦ ?_⟩
  have hu_t := hu_dec t
  have hu_cl : u_h t ∈ closure U := subset_closure (hu_mem t (mem_closedBall_self hδ₀.le))
  refine ⟨hu_t.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le), ?_, ?_⟩
  · rcases le_or_gt ‖u_h t - p₀‖ δ₀ with h_in | h_out
    · have hmem : u_h t ∈ closedBall p₀ δ₀ := by rwa [mem_closedBall, dist_eq_norm]
      have hl := (hMH_lip p₀ δ₀ hp₀_mem (u_h t) hmem p₀ (mem_closedBall_self hδ₀.le)).2.2.2.1
      dsimp only [X_H] at hX_p₀ hl ⊢
      rw [hX_p₀, sub_zero] at hl
      calc ‖X_H (u_h t)‖ ≤ M_H * (C_u * Real.exp (-(α₀ / 2) * |t|)) :=
            hl.trans (mul_le_mul_of_nonneg_left hu_t hMH_pos.le)
        _ = (M_H * C_u) * Real.exp (-(α₀ / 2) * |t|) := by ring
        _ ≤ C_hom * Real.exp (-(α₀ / 2) * |t|) :=
            mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_left (le_max_left _ _) hMH_pos.le).trans (le_max_right _ _))
              (Real.exp_pos _).le
    · have h1 : 1 ≤ (C_u / δ₀) * Real.exp (-(α₀ / 2) * |t|) := by
        have hdiv : 1 ≤ ‖u_h t - p₀‖ / δ₀ := (one_le_div hδ₀).2 h_out.le
        exact hdiv.trans ((div_le_div_of_nonneg_right hu_t hδ₀.le).trans_eq
          (mul_div_right_comm C_u _ δ₀))
      calc ‖X_H (u_h t)‖ ≤ M_H * 1 := by linarith [(hMH_bd (u_h t) hu_cl).2.2.2.2.1]
        _ ≤ M_H * ((C_u / δ₀) * Real.exp (-(α₀ / 2) * |t|)) :=
            mul_le_mul_of_nonneg_left h1 hMH_pos.le
        _ = (M_H * (C_u / δ₀)) * Real.exp (-(α₀ / 2) * |t|) := by ring
        _ ≤ C_hom * Real.exp (-(α₀ / 2) * |t|) :=
            mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_left (le_max_right _ _) hMH_pos.le).trans (le_max_right _ _))
              (Real.exp_pos _).le
  · rcases le_or_gt ‖u_h t - p₀‖ δ₀ with h_in | h_out
    · have hmem : u_h t ∈ closedBall p₀ δ₀ := by rwa [mem_closedBall, dist_eq_norm]
      have hl := (hMH_lip p₀ δ₀ hp₀_mem (u_h t) hmem p₀ (mem_closedBall_self hδ₀.le)).2.1
      rw [hfd_p₀, sub_zero] at hl
      calc ‖fderiv ℝ H (u_h t)‖ ≤ M_H * (C_u * Real.exp (-(α₀ / 2) * |t|)) :=
            hl.trans (mul_le_mul_of_nonneg_left hu_t hMH_pos.le)
        _ = (M_H * C_u) * Real.exp (-(α₀ / 2) * |t|) := by ring
        _ ≤ C_hom * Real.exp (-(α₀ / 2) * |t|) :=
            mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_left (le_max_left _ _) hMH_pos.le).trans (le_max_right _ _))
              (Real.exp_pos _).le
    · have h1 : 1 ≤ (C_u / δ₀) * Real.exp (-(α₀ / 2) * |t|) := by
        have hdiv : 1 ≤ ‖u_h t - p₀‖ / δ₀ := (one_le_div hδ₀).2 h_out.le
        exact hdiv.trans ((div_le_div_of_nonneg_right hu_t hδ₀.le).trans_eq
          (mul_div_right_comm C_u _ δ₀))
      calc ‖fderiv ℝ H (u_h t)‖ ≤ M_H * 1 := by linarith [(hMH_bd (u_h t) hu_cl).2.1]
        _ ≤ M_H * ((C_u / δ₀) * Real.exp (-(α₀ / 2) * |t|)) :=
            mul_le_mul_of_nonneg_left h1 hMH_pos.le
        _ = (M_H * (C_u / δ₀)) * Real.exp (-(α₀ / 2) * |t|) := by ring
        _ ≤ C_hom * Real.exp (-(α₀ / 2) * |t|) :=
            mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_left (le_max_right _ _) hMH_pos.le).trans (le_max_right _ _))
              (Real.exp_pos _).le

end DiagonalSaddle

end Dynamics
