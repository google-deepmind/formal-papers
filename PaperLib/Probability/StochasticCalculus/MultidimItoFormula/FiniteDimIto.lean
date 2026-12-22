module

public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.FiniteDimCovariation

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Finite-Dimensional Multidimensional `C²` Itô Formulas

General finite-dimensional continuous Brownian semimartingale calculus on raw filtrations `ℱ`
(without right-continuity or null-completion hypotheses), stated cleanly via Fréchet derivatives
`fderiv ℝ F` and `fderiv ℝ (fderiv ℝ F)` on both finite product spaces `κ → ℝ` (`[Fintype κ]`)
and arbitrary finite-dimensional real normed spaces `E`:

1. **Multidimensional `C²` Itô formulas on `κ → ℝ` (`[Fintype κ]`)**:
   global `ContDiff ℝ 2` and open-domain `ContDiffOn ℝ 2` Itô formulas
   (`ito_formula_contDiff_pi`, `ito_formula_contDiff_pi_predictable`,
   `ito_formula_contDiff_pi_all_time`, `ito_formula_contDiffOn_pi`, and
   `ito_formula_contDiffOn_pi_predictable`).
2. **Coordinate-free `C²` Itô formulas on finite-dimensional real normed spaces**:
   `ito_formula_contDiff_finiteDim`, `ito_formula_contDiff_finiteDim_predictable`,
   `ito_formula_contDiff_finiteDim_all_time`, `ito_formula_contDiffOn_finiteDim`, and
   `ito_formula_contDiffOn_finiteDim_predictable`.
3. **Non-vacuity witness on two-dimensional Wiener space**:
   `exists_multidim_ito_squared_norm_witness` instantiating `ito_formula_contDiff_pi` on
   `piGluedWienerProcess (Fin 2)` for `F x = ∑ a : Fin 2, (x a) ^ 2`.

## Main declarations

* `ProbabilityTheory.IsFilteredIndepPreBrownian`:
  `ito_formula_contDiff_pi`, `ito_formula_contDiff_pi_predictable`,
  `ito_formula_contDiff_pi_all_time`, `ito_formula_contDiffOn_pi`,
  `ito_formula_contDiffOn_pi_predictable`, `ito_formula_contDiff_finiteDim`,
  `ito_formula_contDiff_finiteDim_predictable`, `ito_formula_contDiff_finiteDim_all_time`,
  `ito_formula_contDiffOn_finiteDim`, `ito_formula_contDiffOn_finiteDim_predictable`.
* `ProbabilityTheory`: `exists_multidim_ito_squared_norm_witness`.

## References

* Kevin Kamm, Stefano Pagliarani, Andrea Pascucci, *On the Stochastic Magnus Expansion and Its
  Application to SPDEs*, arXiv:2001.01098 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### Section 1: Finite-product `κ → ℝ` Taylor remainder and `C²` Itô formulas -/

section PiItoFormulas

private lemma nnvolume_restrict_Iic_eq_Ioc (t : ℝ≥0) :
    nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integral_Iic_eq_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Iic t, f s ∂nnvolume = ∫ s in Ioc 0 t, f s ∂nnvolume := by
  rw [nnvolume_restrict_Iic_eq_Ioc]

private lemma integrableOn_Iic_iff_Ioc {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    IntegrableOn f (Iic t) nnvolume ↔ IntegrableOn f (Ioc 0 t) nnvolume := by
  simp only [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc]

private lemma clm_pi_apply_eq_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    (L : (κ → ℝ) →L[ℝ] ℝ) (v : κ → ℝ) :
    L v = ∑ a : κ, L (Pi.single a 1) * v a := by
  have hv : v = ∑ a : κ, v a • Pi.single a (1 : ℝ) := by
    ext b; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [L.map_smul, smul_eq_mul, mul_comm]

private lemma clm_bilin_pi_apply_eq_sum {κ : Type*} [Fintype κ] [DecidableEq κ]
    (B : (κ → ℝ) →L[ℝ] (κ → ℝ) →L[ℝ] ℝ) (v w : κ → ℝ) :
    B v w = ∑ a : κ, ∑ c : κ, B (Pi.single a 1) (Pi.single c 1) * (v a * w c) := by
  rw [clm_pi_apply_eq_sum (B v) w]
  have heq : ∀ c : κ, (B v) (Pi.single c 1) =
      ∑ a : κ, B (Pi.single a 1) (Pi.single c 1) * v a := fun c ↦ by
    simpa [ContinuousLinearMap.flip_apply] using
      clm_pi_apply_eq_sum (B.flip (Pi.single c (1 : ℝ))) v
  simp_rw [heq, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring

private lemma ae_continuousOn_multidim_rhs {ι Ω : Type*} [Fintype ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P) (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i, LocallyBrownianIntegrable ℱ P (H i))
    {d : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hd : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ d s ω) (Iic T) nnvolume) :
    ∀ᵐ ω ∂P, ContinuousOn
      (fun t ↦ multiLocalItoIntegral hB H t ω + ∫ s in Iic t, d s ω ∂nnvolume) (Icc 0 T) := by
  filter_upwards [ae_all_iff.mpr fun i ↦
      (hB.coord_isFilteredPreBrownianReal i).ae_continuous_localItoIntegral (hc i) (hH i),
    hd] with ω hM hdω
  have hcont_M : Continuous (fun t ↦ multiLocalItoIntegral hB H t ω) := by
    simp only [multiLocalItoIntegral_apply]
    exact continuous_finsetSum Finset.univ fun i _ ↦ hM i
  have h := (continuousOn_and_boundedVariationOn_integral_Ioc
    ((integrableOn_Iic_iff_Ioc T).mp hdω)).1
  exact hcont_M.continuousOn.add (h.congr fun t ht ↦ by
    dsimp only; rw [min_eq_left ht.2, integral_Iic_eq_Ioc])

private lemma second_order_taylor_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} (hF : ContDiff ℝ 2 F) {R : ℝ} (_hR : 0 ≤ R) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ Metric.closedBall (0 : E) R, ∀ x' ∈ Metric.closedBall (0 : E) R,
      ‖x' - x‖ ≤ δ →
      |F x' - F x - fderiv ℝ F x (x' - x) -
          (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ F) x (x' - x) (x' - x)| ≤
        ε * ‖x' - x‖ ^ 2 := by
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  have hf2 : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) le_rfl).continuous
  obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff_le.mp
    ((isCompact_closedBall (0 : E) R).uniformContinuousOn_of_continuous hf2.continuousOn)
    (2 * ε) (by positivity)
  refine ⟨δ, hδ, fun x hx x' hx' hdx ↦ ?_⟩
  rcases eq_or_ne x' x with rfl | _
  · simp
  let v : E := x' - x
  let γ : ℝ → E := fun u ↦ x + u • v
  let g : ℝ → ℝ := fun u ↦ F (γ u)
  have hγ_cd : ContDiff ℝ 2 γ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hg_cd : ContDiff ℝ 2 g := hF.comp hγ_cd
  have hγ_mem (u : ℝ) (hu : u ∈ Set.Icc 0 1) : γ u ∈ Metric.closedBall (0 : E) R := by
    have hconv := convex_closedBall (0 : E) R
    have h_eq : γ u = (1 - u) • x + u • x' := by
      dsimp only [γ, v]; rw [sub_smul, one_smul, smul_sub]; abel
    rw [h_eq]
    exact hconv hx hx' (sub_nonneg.mpr hu.2) hu.1 (by ring)
  have hg1 (u : ℝ) : HasDerivAt g (fderiv ℝ F (γ u) v) u := by
    have hγu : HasDerivAt γ v u :=
      (((hasDerivAt_id u).smul_const v).const_add x).congr_deriv (one_smul ℝ v)
    exact ((hF.differentiable (by norm_num)).differentiableAt).hasFDerivAt.comp_hasDerivAt u hγu
  have hg1_eq : deriv g = fun u ↦ fderiv ℝ F (γ u) v := funext fun u ↦ (hg1 u).deriv
  have hg2 (u : ℝ) : HasDerivAt (deriv g) (fderiv ℝ (fderiv ℝ F) (γ u) v v) u := by
    rw [hg1_eq]
    have hγu : HasDerivAt γ v u :=
      (((hasDerivAt_id u).smul_const v).const_add x).congr_deriv (one_smul ℝ v)
    have hdf1 : DifferentiableAt ℝ (fderiv ℝ F) (γ u) :=
      ((hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt
    have hcomp := hdf1.hasFDerivAt.comp_hasDerivAt u hγu
    exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt u hcomp).congr_deriv rfl
  obtain ⟨θ, hθ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (x₀ := (0 : ℝ)) (x := (1 : ℝ)) zero_ne_one (n := 1) hg_cd.contDiffOn
  have htaylor : taylorWithinEval g 1 (Set.uIcc 0 1) 0 1 = g 0 + deriv g 0 * (1 - 0) := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    simp only [zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, pow_one,
      iteratedDerivWithin_one, smul_eq_mul]
    rw [((hg_cd.differentiable two_ne_zero) 0).hasDerivAt.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_uIcc zero_ne_one 0 left_mem_uIcc)]; ring
  rw [htaylor] at hrem
  change g 1 - (g 0 + deriv g 0 * (1 - 0)) =
    iteratedDeriv 2 g θ * (1 - 0) ^ 2 / ↑(2 : ℕ).factorial at hrem
  rw [iteratedDeriv_succ, iteratedDeriv_one, hg1_eq,
    show deriv (fun u ↦ fderiv ℝ F (γ u) v) = fun u ↦ fderiv ℝ (fderiv ℝ F) (γ u) v v from
      funext fun u ↦ (hg1_eq ▸ hg2 u).deriv,
    show g 1 = F x' by simp [g, γ, v], show g 0 = F x by simp [g, γ],
    sub_zero, one_pow, mul_one, show ((2 : ℕ).factorial : ℝ) = 2 by norm_num] at hrem
  dsimp only at hrem
  have hθ01 : θ ∈ Set.Icc (0 : ℝ) 1 := by
    rw [uIoo_of_lt zero_lt_one] at hθ; exact ⟨hθ.1.le, hθ.2.le⟩
  have hdist : dist (γ θ) x ≤ δ := by
    change dist (x + θ • v) x ≤ δ
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ01.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) hθ01.2).trans hdx
  have hnorm_diff : ‖fderiv ℝ (fderiv ℝ F) (γ θ) - fderiv ℝ (fderiv ℝ F) x‖ ≤ 2 * ε := by
    simpa only [dist_eq_norm] using hosc (γ θ) (hγ_mem θ hθ01) x hx hdist
  have hbilin : |fderiv ℝ (fderiv ℝ F) (γ θ) v v - fderiv ℝ (fderiv ℝ F) x v v| ≤
      (2 * ε) * ‖v‖ ^ 2 := by
    have heq : fderiv ℝ (fderiv ℝ F) (γ θ) v v - fderiv ℝ (fderiv ℝ F) x v v =
        (fderiv ℝ (fderiv ℝ F) (γ θ) - fderiv ℝ (fderiv ℝ F) x) v v := rfl
    rw [heq, ← Real.norm_eq_abs]
    exact (((fderiv ℝ (fderiv ℝ F) (γ θ) - fderiv ℝ (fderiv ℝ F) x) v).le_opNorm v).trans
      ((mul_le_mul_of_nonneg_right
        ((fderiv ℝ (fderiv ℝ F) (γ θ) - fderiv ℝ (fderiv ℝ F) x).le_opNorm v)
        (norm_nonneg v)).trans (by
          rw [sq, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hnorm_diff (norm_nonneg v)) (norm_nonneg v)))
  have hrem' : F x' - F x - fderiv ℝ F x v - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ F) x v v =
      (1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ F) (γ θ) v v - fderiv ℝ (fderiv ℝ F) x v v) := by
    change _ = _ at hrem
    have h0 : γ 0 = x := by simp [γ]
    rw [h0] at hrem
    linarith
  rw [hrem', abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  nlinarith

private lemma pi_norm_sq_le_sum_sq {κ : Type*} [Fintype κ] (v : κ → ℝ) :
    ‖v‖ ^ 2 ≤ ∑ a : κ, (v a) ^ 2 := by
  by_cases hκ : Nonempty κ
  · rw [Pi.norm_def]
    obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      fun a ↦ ‖v a‖₊
    have heq : (Finset.univ.sup fun a ↦ ‖v a‖₊ : ℝ≥0) = ‖v a₀‖₊ := ha₀
    rw [heq, coe_nnNorm]
    have : ‖v a₀‖ ^ 2 = (v a₀) ^ 2 := by rw [Real.norm_eq_abs, sq_abs]
    simpa [this] using
      Finset.single_le_sum (fun a _ ↦ sq_nonneg (v a)) (Finset.mem_univ a₀)
  · rw [not_nonempty_iff] at hκ
    have hv0 : v = 0 := funext fun a ↦ (IsEmpty.false a).elim
    simp [hv0]

private lemma integrableOn_continuousOn_mul {g h : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hg : ContinuousOn g (Icc 0 t)) (hh : IntegrableOn h (Iic t) nnvolume) :
    IntegrableOn (fun s ↦ g s * h s) (Iic t) nnvolume := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine (hh.norm.const_mul C).mono'
    ((hg.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic
      |>.mul hh.aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right
        (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩) (abs_nonneg _))

private lemma integrableOn_mul_of_sq_integrableOn {f g : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hf : IntegrableOn (fun s ↦ (f s) ^ 2) (Ioc 0 t) nnvolume)
    (hg : IntegrableOn (fun s ↦ (g s) ^ 2) (Ioc 0 t) nnvolume)
    (hf_sm : AEStronglyMeasurable f (nnvolume.restrict (Iic t)))
    (hg_sm : AEStronglyMeasurable g (nnvolume.restrict (Iic t))) :
    IntegrableOn (fun s ↦ f s * g s) (Iic t) nnvolume := by
  have hf' : IntegrableOn (fun s ↦ (f s) ^ 2) (Iic t) nnvolume :=
    (integrableOn_Iic_iff_Ioc t).mpr hf
  have hg' : IntegrableOn (fun s ↦ (g s) ^ 2) (Iic t) nnvolume :=
    (integrableOn_Iic_iff_Ioc t).mpr hg
  refine ((hf'.add hg').div_const 2).mono' (hf_sm.mul hg_sm) (.of_forall fun s ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|f s| - |g s|), sq_abs (f s), sq_abs (g s)]

private lemma integrableOn_pi_ito_drift {ι κ : Type*} [Fintype ι] [Fintype κ]
    {F : (κ → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) {X b : κ → ℝ≥0 → ℝ} {σ : κ → ι → ℝ≥0 → ℝ}
    {t : ℝ≥0} (hcX : ∀ a, Continuous (X a)) (hb : ∀ a, IntegrableOn (b a) (Iic t) nnvolume)
    (hσ : ∀ a i, IntegrableOn (fun s ↦ (σ a i s) ^ 2) (Ioc 0 t) nnvolume)
    (hσ_sm : ∀ a i, AEStronglyMeasurable (σ a i) (nnvolume.restrict (Iic t))) :
    IntegrableOn (fun s ↦
      fderiv ℝ F (fun a ↦ X a s) (fun a ↦ b a s) +
      (1 / 2 : ℝ) * ∑ i : ι,
        fderiv ℝ (fderiv ℝ F) (fun a ↦ X a s) (fun a ↦ σ a i s) (fun a ↦ σ a i s))
      (Iic t) nnvolume := by
  classical
  have hcX_pi : Continuous (fun s (a : κ) ↦ X a s) := continuous_pi hcX
  have hf1 : Continuous (fun x : κ → ℝ ↦ fderiv ℝ F x) :=
    (hF.fderiv_right (m := 1) (by norm_num)).continuous
  have hf2 : Continuous (fun x : κ → ℝ ↦ fderiv ℝ (fderiv ℝ F) x) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) le_rfl).continuous
  have h1 : IntegrableOn (fun s ↦ fderiv ℝ F (fun a ↦ X a s) (fun a ↦ b a s)) (Iic t) nnvolume := by
    rw [show (fun s ↦ fderiv ℝ F (fun a ↦ X a s) (fun a ↦ b a s)) =
        fun s ↦ ∑ a : κ, fderiv ℝ F (fun d ↦ X d s) (Pi.single a 1) * b a s from
      funext fun s ↦ clm_pi_apply_eq_sum _ _]
    exact integrable_finsetSum Finset.univ fun a _ ↦
      integrableOn_continuousOn_mul ((hf1.clm_apply continuous_const).comp hcX_pi).continuousOn
        (hb a)
  have h2 : IntegrableOn (fun s ↦ (1 / 2 : ℝ) * ∑ i : ι,
      fderiv ℝ (fderiv ℝ F) (fun a ↦ X a s) (fun a ↦ σ a i s) (fun a ↦ σ a i s))
      (Iic t) nnvolume := by
    rw [show (fun s ↦ (1 / 2 : ℝ) * ∑ i : ι,
        fderiv ℝ (fderiv ℝ F) (fun a ↦ X a s) (fun a ↦ σ a i s) (fun a ↦ σ a i s)) =
        fun s ↦ (1 / 2 : ℝ) * ∑ i : ι, ∑ a : κ, ∑ c : κ,
          fderiv ℝ (fderiv ℝ F) (fun d ↦ X d s) (Pi.single a 1) (Pi.single c 1) *
            (σ a i s * σ c i s) from
      funext fun s ↦ congrArg ((1 / 2 : ℝ) * ·)
        (Finset.sum_congr rfl fun i _ ↦ clm_bilin_pi_apply_eq_sum _ _ _)]
    refine (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun c _ ↦ ?_).const_mul (1 / 2 : ℝ)
    exact integrableOn_continuousOn_mul
      (((hf2.clm_apply continuous_const).clm_apply continuous_const).comp hcX_pi).continuousOn
      (integrableOn_mul_of_sq_integrableOn (hσ a i) (hσ c i) (hσ_sm a i) (hσ_sm c i))
  exact h1.add h2

private lemma integrableOn_pi_ito_drift_on {ι κ : Type*} [Fintype ι] [Fintype κ]
    {V : Set (κ → ℝ)} (hV : IsOpen V) {F : (κ → ℝ) → ℝ} (hF : ContDiffOn ℝ 2 F V)
    {X b : κ → ℝ≥0 → ℝ} {σ : κ → ι → ℝ≥0 → ℝ} {t T : ℝ≥0} (ht : t ≤ T)
    (hcX : ∀ a, Continuous (X a)) (hmem : ∀ s ≤ T, (fun a ↦ X a s) ∈ V)
    (hb : ∀ a, IntegrableOn (b a) (Iic T) nnvolume)
    (hσ : ∀ a i, IntegrableOn (fun s ↦ (σ a i s) ^ 2) (Ioc 0 T) nnvolume)
    (hσ_sm : ∀ a i, AEStronglyMeasurable (σ a i) (nnvolume.restrict (Iic t))) :
    IntegrableOn (fun s ↦
      fderiv ℝ F (fun a ↦ X a s) (fun a ↦ b a s) +
      (1 / 2 : ℝ) * ∑ i : ι,
        fderiv ℝ (fderiv ℝ F) (fun a ↦ X a s) (fun a ↦ σ a i s) (fun a ↦ σ a i s))
      (Iic t) nnvolume := by
  classical
  have hcX_pi : Continuous (fun s (a : κ) ↦ X a s) := continuous_pi hcX
  have hcd1 : ContDiffOn ℝ 1 (fun x ↦ fderivWithin ℝ F V x) V :=
    hF.fderivWithin hV.uniqueDiffOn (m := 1) (by norm_cast)
  have hf1 : ContinuousOn (fun x : κ → ℝ ↦ fderiv ℝ F x) V :=
    hcd1.continuousOn.congr fun x hx ↦ by dsimp only; rw [fderivWithin_of_isOpen hV hx]
  have hf2 : ContinuousOn (fun x : κ → ℝ ↦ fderiv ℝ (fderiv ℝ F) x) V := by
    have hcd2 : ContDiffOn ℝ 0 (fun x ↦ fderivWithin ℝ (fderivWithin ℝ F V) V x) V :=
      hcd1.fderivWithin hV.uniqueDiffOn (m := 0) le_rfl
    exact hcd2.continuousOn.congr fun x hx ↦ by
      dsimp only
      have hev : fderivWithin ℝ F V =ᶠ[𝓝 x] fderiv ℝ F :=
        Filter.eventually_of_mem (hV.mem_nhds hx) fun y hy ↦ fderivWithin_of_isOpen hV hy
      rw [fderivWithin_of_isOpen hV hx, hev.fderiv_eq]
  have hmap : MapsTo (fun s (a : κ) ↦ X a s) (Icc 0 t) V := fun s hs ↦ hmem s (hs.2.trans ht)
  have h1 : IntegrableOn (fun s ↦ fderiv ℝ F (fun a ↦ X a s) (fun a ↦ b a s)) (Iic t) nnvolume := by
    rw [show (fun s ↦ fderiv ℝ F (fun a ↦ X a s) (fun a ↦ b a s)) =
        fun s ↦ ∑ a : κ, fderiv ℝ F (fun d ↦ X d s) (Pi.single a 1) * b a s from
      funext fun s ↦ clm_pi_apply_eq_sum _ _]
    exact integrable_finsetSum Finset.univ fun a _ ↦
      integrableOn_continuousOn_mul
        ((hf1.clm_apply continuousOn_const).comp hcX_pi.continuousOn hmap)
        ((hb a).mono_set (Iic_subset_Iic.mpr ht))
  have h2 : IntegrableOn (fun s ↦ (1 / 2 : ℝ) * ∑ i : ι,
      fderiv ℝ (fderiv ℝ F) (fun a ↦ X a s) (fun a ↦ σ a i s) (fun a ↦ σ a i s))
      (Iic t) nnvolume := by
    rw [show (fun s ↦ (1 / 2 : ℝ) * ∑ i : ι,
        fderiv ℝ (fderiv ℝ F) (fun a ↦ X a s) (fun a ↦ σ a i s) (fun a ↦ σ a i s)) =
        fun s ↦ (1 / 2 : ℝ) * ∑ i : ι, ∑ a : κ, ∑ c : κ,
          fderiv ℝ (fderiv ℝ F) (fun d ↦ X d s) (Pi.single a 1) (Pi.single c 1) *
            (σ a i s * σ c i s) from
      funext fun s ↦ congrArg ((1 / 2 : ℝ) * ·)
        (Finset.sum_congr rfl fun i _ ↦ clm_bilin_pi_apply_eq_sum _ _ _)]
    refine (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun c _ ↦ ?_).const_mul (1 / 2 : ℝ)
    exact integrableOn_continuousOn_mul
      (((hf2.clm_apply continuousOn_const).clm_apply continuousOn_const).comp
        hcX_pi.continuousOn hmap)
      (integrableOn_mul_of_sq_integrableOn ((hσ a i).mono_set (Ioc_subset_Ioc_right ht))
        ((hσ c i).mono_set (Ioc_subset_Ioc_right ht)) (hσ_sm a i) (hσ_sm c i))
  exact h1.add h2

private lemma locallyBrownianIntegrable_finset_sum_pi {ι α Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} (s : Finset α) {H : α → ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ a ∈ s, ∀ i, LocallyBrownianIntegrable ℱ P (H a i)) (i : ι) :
    LocallyBrownianIntegrable ℱ P (fun u ω ↦ ∑ a ∈ s, H a i u ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using
      (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P) (ξ := fun _ ↦ (0 : ℝ))).mpr
        stronglyMeasurable_const
  | insert a s ha ih =>
    have h1 := hH a (Finset.mem_insert_self a s) i
    have h2 := ih fun b hb i' ↦ hH b (Finset.mem_insert_of_mem hb) i'
    have heq : (fun u ω ↦ ∑ b ∈ insert a s, H b i u ω) =
        H a i + fun u ω ↦ ∑ b ∈ s, H b i u ω := by
      ext u ω; simp [Finset.sum_insert ha]
    rw [heq]
    exact h1.add h2

private lemma multiLocalItoIntegral_finset_sum_indist {ι α Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω)) (s : Finset α)
    {H : α → ι → ℝ≥0 → Ω → ℝ} (hH : ∀ a ∈ s, ∀ i, LocallyBrownianIntegrable ℱ P (H a i)) :
    multiLocalItoIntegral hB (fun i u ω ↦ ∑ a ∈ s, H a i u ω) ≡ᵐ[P]
      fun u ω ↦ ∑ a ∈ s, multiLocalItoIntegral hB (H a) u ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [ae_all_iff.mpr fun i ↦
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_zero_indist (hc i)]
      with ω h0 u
    simp only [Finset.sum_empty, multiLocalItoIntegral_apply]
    exact Finset.sum_eq_zero fun i _ ↦ h0 i u
  | insert a s ha ih =>
    have hsum_loc (i : ι) : LocallyBrownianIntegrable ℱ P (fun u ω ↦ ∑ b ∈ s, H b i u ω) :=
      locallyBrownianIntegrable_finset_sum_pi s
        (fun b hb i' ↦ hH b (Finset.mem_insert_of_mem hb) i') i
    have hadd := hB.multiLocalItoIntegral_add_ae_eq hc
      (hH a (Finset.mem_insert_self a s)) hsum_loc
    have h_ih := ih fun b hb ↦ hH b (Finset.mem_insert_of_mem hb)
    have hcong : multiLocalItoIntegral hB (fun i u ω ↦ ∑ b ∈ insert a s, H b i u ω) =
        multiLocalItoIntegral hB (fun i ↦ H a i + fun u ω ↦ ∑ b ∈ s, H b i u ω) := by
      congr 1; ext i u ω; simp [Finset.sum_insert ha]
    rw [hcong]
    filter_upwards [hadd, h_ih] with ω h1 h2 u
    simp only [Pi.add_apply, Finset.sum_insert ha] at h1 ⊢
    rw [h1 u, h2 u]

private lemma ito_formula_contDiff_pi_fixed_time
    {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {F : (κ → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (t : ℝ≥0)
    {X b : κ → ℝ≥0 → Ω → ℝ} {σ : κ → ι → ℝ≥0 → Ω → ℝ}
    (hX_ad : ∀ a, Adapted ℱ (X a)) (hX_cont : ∀ a, ∀ᵐ ω ∂P, Continuous (fun s ↦ X a s ω))
    (hσ : ∀ a i, LocallyBrownianIntegrable ℱ P (σ a i))
    (hb : ∀ a, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b a s ω) (Iic t) nnvolume)
    (hX : ∀ a, ∀ᵐ ω ∂P, ∀ s ≤ t,
      X a s ω = X a 0 ω + multiLocalItoIntegral hB (σ a) s ω + ∫ u in Iic s, b a u ω ∂nnvolume) :
    (fun ω ↦ F (fun a ↦ X a t ω) - F (fun a ↦ X a 0 ω)) =ᵐ[P] fun ω ↦
      multiLocalItoIntegral hB
        (fun i s ω' ↦ fderiv ℝ F (fun a ↦ predictableLeftSample (X a) s ω') (fun a ↦ σ a i s ω'))
        t ω +
      ∫ s in Iic t,
        (fderiv ℝ F (fun a ↦ X a s ω) (fun a ↦ b a s ω) +
          (1 / 2 : ℝ) * ∑ i : ι,
            fderiv ℝ (fderiv ℝ F) (fun a ↦ X a s ω)
              (fun a ↦ σ a i s ω) (fun a ↦ σ a i s ω)) ∂nnvolume := by
  classical
  have := hB.isProbabilityMeasure
  have hf1 : Continuous (fun x : κ → ℝ ↦ fderiv ℝ F x) :=
    (hF.fderiv_right (m := 1) (by norm_num)).continuous
  have hf2 : Continuous (fun x : κ → ℝ ↦ fderiv ℝ (fderiv ℝ F) x) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) le_rfl).continuous
  let G (a : κ) (s : ℝ≥0) (ω : Ω) : ℝ := fderiv ℝ F (fun c ↦ X c s ω) (Pi.single a (1 : ℝ))
  have hG_ad (a : κ) : Adapted ℱ (G a) := fun s ↦ by
    have hX_pi : Measurable[ℱ s] (fun ω (c : κ) ↦ X c s ω) := by
      let : MeasurableSpace Ω := ℱ s
      exact Measurable.of_eval fun c ↦ hX_ad c s
    have hm : Measurable[ℱ s] (G a s) := (hf1.clm_apply continuous_const).measurable.comp hX_pi
    exact hm
  have hG_cont (a : κ) : ∀ᵐ ω ∂P, Continuous (fun s ↦ G a s ω) :=
    (ae_all_iff.mpr hX_cont).mono fun ω hcX ↦
      (hf1.clm_apply continuous_const).comp (continuous_pi hcX)
  have hS_sum : TendstoInMeasure P
      (fun m ω ↦ ∑ k ∈ Finset.range (2 ^ m),
        fderiv ℝ F (fun a ↦ X a (((k : ℝ≥0) * t) / (2 ^ m : ℝ≥0)) ω)
          (fun a ↦ X a ((((k + 1 : ℕ) : ℝ≥0) * t) / (2 ^ m : ℝ≥0)) ω -
            X a (((k : ℝ≥0) * t) / (2 ^ m : ℝ≥0)) ω))
      atTop
      (fun ω ↦ ∑ a : κ,
        (multiLocalItoIntegral hB (fun i s ω' ↦ predictableLeftSample (G a) s ω' * σ a i s ω') t ω +
          ∫ s in Iic t, G a s ω * b a s ω ∂nnvolume)) := by
    have hS (a : κ) := hB.tendstoInMeasure_dyadic_riemannIto_multiLocal hc (hG_ad a) (hG_cont a)
      (hX_ad a) (hσ a) (hb a) (hX a)
    refine (tendstoInMeasure_finset_sum_real Finset.univ fun a _ ↦ hS a).congr_left
      fun m ↦ .of_forall fun ω ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ (clm_pi_apply_eq_sum _ _).symm
  have hG_loc (a : κ) (i : ι) : LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ predictableLeftSample (G a) s ω * σ a i s ω) :=
    (hσ a i).mul_continuous_predictable
      (isStronglyPredictable_predictableLeftSample fun s ↦ (hG_ad a s).stronglyMeasurable)
      ((hG_cont a).mono fun ω hcG ↦ hcG.congr fun s ↦
        (predictableLeftSample_eq_of_continuous hcG s).symm)
  have hH_loc (i : ι) : LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ fderiv ℝ F (fun a ↦ predictableLeftSample (X a) s ω) (fun a ↦ σ a i s ω)) :=
    locallyBrownianIntegrable_fderiv_pi_comp hF hX_ad hX_cont fun a ↦ hσ a i
  have hM_sum_ind := multiLocalItoIntegral_finset_sum_indist hB hc (Finset.univ : Finset κ)
    fun a _ i ↦ hG_loc a i
  have hM_congr_ind : multiLocalItoIntegral hB
      (fun i s ω' ↦ ∑ a : κ, predictableLeftSample (G a) s ω' * σ a i s ω') ≡ᵐ[P]
      multiLocalItoIntegral hB
        (fun i s ω' ↦
          fderiv ℝ F (fun a ↦ predictableLeftSample (X a) s ω') (fun a ↦ σ a i s ω')) := by
    refine hB.multiLocalItoIntegral_congr_ae_eq hc
      (locallyBrownianIntegrable_finset_sum_pi (Finset.univ : Finset κ) fun a _ i ↦ hG_loc a i)
      (fun i ↦ (hH_loc i).isStronglyPredictable)
      (fun i _ ↦ (ae_all_iff.mpr hX_cont).mono fun ω hcX ↦ .of_forall fun s ↦ ?_)
    have hcG (a : κ) : Continuous (fun u ↦ G a u ω) :=
      (hf1.clm_apply continuous_const).comp (continuous_pi fun c ↦ hcX c)
    simp_rw [fun a ↦ predictableLeftSample_eq_of_continuous (hcG a) s,
      fun a ↦ predictableLeftSample_eq_of_continuous (hcX a) s]
    exact (clm_pi_apply_eq_sum _ _).symm
  have hgrid (m : ℕ) := isGridPartition_uniformNNRealGrid t m
  have hmesh : Tendsto (fun m ↦ (partitionMesh (uniformNNRealGrid t m) : ℝ)) atTop (𝓝 0) := by
    simpa only [NNReal.coe_zero] using
      NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid t)
  obtain ⟨φ, hφ, hqv⟩ := hB.exists_strictMono_ae_quadVar_and_cross_semimartingale hc
    hσ hb hX hgrid hmesh
  obtain ⟨ψ, hψ, hS_ae⟩ := (hS_sum.comp hφ.tendsto_atTop).exists_seq_tendsto_ae
  have hσ_sm (a : κ) (i : ι) (ω : Ω) :
      AEStronglyMeasurable (fun s ↦ σ a i s ω) (nnvolume.restrict (Iic t)) :=
    (((hσ a i).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  filter_upwards [ae_all_iff.mpr hX_cont, ae_all_iff.mpr hb,
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦ (hσ a i).ae_integrableOn_sq,
    hqv, hS_ae, hM_sum_ind.ae_eq_eval t, hM_congr_ind.ae_eq_eval t]
    with ω hcX hbω hσsq ⟨hqv_self, hqv_cross⟩ hSω hM_sum hM_congr
  have hX_pi_cont : Continuous (fun s (a : κ) ↦ X a s ω) := continuous_pi hcX
  obtain ⟨R, hR_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hX_pi_cont.continuousOn (s := Icc 0 t))
  have hR_nn : 0 ≤ R := (norm_nonneg _).trans (hR_bd (0 : ℝ≥0) ⟨le_rfl, zero_le⟩)
  let τ (k : ℕ) := uniformNNRealGrid t (φ (ψ k))
  let dX (k : ℕ) (l : Fin (2 ^ (φ (ψ k)))) (a : κ) : ℝ :=
    X a (τ k l.succ) ω - X a (τ k l.castSucc) ω
  have hS1_lim : Tendsto (fun k ↦ ∑ l : Fin (2 ^ (φ (ψ k))),
      fderiv ℝ F (fun a ↦ X a (τ k l.castSucc) ω) (dX k l)) atTop
      (𝓝 (multiLocalItoIntegral hB
        (fun i s ω' ↦ fderiv ℝ F (fun a ↦ predictableLeftSample (X a) s ω')
          (fun a ↦ σ a i s ω')) t ω +
        ∫ s in Iic t, fderiv ℝ F (fun a ↦ X a s ω) (fun a ↦ b a s ω) ∂nnvolume)) := by
    have hdrift_sum : (∑ a : κ, ∫ s in Iic t, G a s ω * b a s ω ∂nnvolume) =
        ∫ s in Iic t, fderiv ℝ F (fun a ↦ X a s ω) (fun a ↦ b a s ω) ∂nnvolume := by
      have hint_a (a : κ) : IntegrableOn (fun s ↦ G a s ω * b a s ω) (Iic t) nnvolume :=
        integrableOn_continuousOn_mul
          ((hf1.clm_apply continuous_const).comp hX_pi_cont).continuousOn (hbω a)
      rw [← integral_finsetSum Finset.univ fun a _ ↦ hint_a a]
      exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ (clm_pi_apply_eq_sum _ _).symm
    have hlim_eq : (∑ a : κ,
        (multiLocalItoIntegral hB (fun i s ω' ↦ predictableLeftSample (G a) s ω' * σ a i s ω') t ω +
          ∫ s in Iic t, G a s ω * b a s ω ∂nnvolume)) =
        multiLocalItoIntegral hB
          (fun i s ω' ↦ fderiv ℝ F (fun a ↦ predictableLeftSample (X a) s ω')
            (fun a ↦ σ a i s ω')) t ω +
        ∫ s in Iic t, fderiv ℝ F (fun a ↦ X a s ω) (fun a ↦ b a s ω) ∂nnvolume := by
      rw [Finset.sum_add_distrib, ← hM_sum, hM_congr, hdrift_sum]
    rw [← hlim_eq]
    refine hSω.congr fun k ↦ ?_
    change (∑ l ∈ Finset.range (2 ^ (φ (ψ k))), _) = _
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [τ, uniformNNRealGrid_apply, Fin.val_castSucc]; rfl
  have hS2_lim : Tendsto (fun k ↦ (1 / 2 : ℝ) * ∑ l : Fin (2 ^ (φ (ψ k))),
      fderiv ℝ (fderiv ℝ F) (fun a ↦ X a (τ k l.castSucc) ω) (dX k l) (dX k l)) atTop
      (𝓝 (∫ s in Iic t, (1 / 2 : ℝ) * ∑ i : ι,
        fderiv ℝ (fderiv ℝ F) (fun a ↦ X a s ω)
          (fun a ↦ σ a i s ω) (fun a ↦ σ a i s ω) ∂nnvolume)) := by
    have hcross_term (a c : κ) :
        Tendsto (fun k ↦ ∑ l : Fin (2 ^ (φ (ψ k))),
          fderiv ℝ (fderiv ℝ F) (fun d ↦ X d (τ k l.castSucc) ω)
            (Pi.single a (1 : ℝ)) (Pi.single c (1 : ℝ)) * (dX k l a * dX k l c)) atTop
          (𝓝 (∫ s in Iic t,
            fderiv ℝ (fderiv ℝ F) (fun d ↦ X d s ω)
              (Pi.single a (1 : ℝ)) (Pi.single c (1 : ℝ)) *
              (∑ i : ι, σ a i s ω * σ c i s ω) ∂nnvolume)) := by
      let h : ℝ → ℝ := fun r ↦
        fderiv ℝ (fderiv ℝ F) (fun d ↦ X d r.toNNReal ω)
          (Pi.single a (1 : ℝ)) (Pi.single c (1 : ℝ))
      have hh : ContinuousOn h (Icc 0 (t : ℝ)) :=
        (((hf2.clm_apply continuous_const).clm_apply continuous_const).comp
          (hX_pi_cont.comp continuous_real_toNNReal)).continuousOn
      have hlim := (hqv_cross a c h hh).comp hψ.tendsto_atTop
      have h_rhs : (∫ s in Iic t, h (s : ℝ) * ∑ i : ι, σ a i s ω * σ c i s ω ∂nnvolume) =
          ∫ s in Iic t,
            fderiv ℝ (fderiv ℝ F) (fun d ↦ X d s ω)
              (Pi.single a (1 : ℝ)) (Pi.single c (1 : ℝ)) *
              (∑ i : ι, σ a i s ω * σ c i s ω) ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by
          dsimp only [h]; rw [Real.toNNReal_coe]
      rw [h_rhs] at hlim
      refine hlim.congr fun k ↦ ?_
      change (∑ l, h (τ k l.castSucc : ℝ) * (dX k l a * dX k l c)) = _
      exact Finset.sum_congr rfl fun l _ ↦ by dsimp only [h]; rw [Real.toNNReal_coe]
    have hsum_lim := (tendsto_finsetSum Finset.univ fun a _ ↦
      tendsto_finsetSum Finset.univ fun c _ ↦ hcross_term a c).const_mul (1 / 2 : ℝ)
    have hint_mul_ac (a c : κ) : IntegrableOn (fun s ↦
        fderiv ℝ (fderiv ℝ F) (fun d ↦ X d s ω) (Pi.single a (1 : ℝ)) (Pi.single c (1 : ℝ)) *
          (∑ i : ι, σ a i s ω * σ c i s ω)) (Iic t) nnvolume :=
      integrableOn_continuousOn_mul
        (((hf2.clm_apply continuous_const).clm_apply continuous_const).comp hX_pi_cont).continuousOn
        (integrable_finsetSum Finset.univ fun i _ ↦
          integrableOn_mul_of_sq_integrableOn (hσsq a i t) (hσsq c i t) (hσ_sm a i ω) (hσ_sm c i ω))
    have hrhs_eq : (1 / 2 : ℝ) * ∑ a : κ, ∑ c : κ, ∫ s in Iic t,
        fderiv ℝ (fderiv ℝ F) (fun d ↦ X d s ω) (Pi.single a (1 : ℝ)) (Pi.single c (1 : ℝ)) *
          (∑ i : ι, σ a i s ω * σ c i s ω) ∂nnvolume =
        ∫ s in Iic t, (1 / 2 : ℝ) * ∑ i : ι,
          fderiv ℝ (fderiv ℝ F) (fun a ↦ X a s ω)
            (fun a ↦ σ a i s ω) (fun a ↦ σ a i s ω) ∂nnvolume := by
      have h_in (a : κ) : (∑ c : κ, ∫ s in Iic t,
          fderiv ℝ (fderiv ℝ F) (fun d ↦ X d s ω) (Pi.single a (1 : ℝ)) (Pi.single c (1 : ℝ)) *
            (∑ i : ι, σ a i s ω * σ c i s ω) ∂nnvolume) =
          ∫ s in Iic t, ∑ c : κ,
            fderiv ℝ (fderiv ℝ F) (fun d ↦ X d s ω) (Pi.single a (1 : ℝ)) (Pi.single c (1 : ℝ)) *
              (∑ i : ι, σ a i s ω * σ c i s ω) ∂nnvolume :=
        (integral_finsetSum Finset.univ fun c _ ↦ hint_mul_ac a c).symm
      simp_rw [h_in]
      rw [← integral_finsetSum Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun c _ ↦ hint_mul_ac a c, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ congrArg ((1 / 2 : ℝ) * ·) ?_
      have heq_s : (∑ i : ι, fderiv ℝ (fderiv ℝ F) (fun a ↦ X a s ω)
          (fun a ↦ σ a i s ω) (fun a ↦ σ a i s ω)) =
          ∑ i : ι, ∑ a : κ, ∑ c : κ,
            fderiv ℝ (fderiv ℝ F) (fun d ↦ X d s ω) (Pi.single a (1 : ℝ)) (Pi.single c (1 : ℝ)) *
              (σ a i s ω * σ c i s ω) :=
        Finset.sum_congr rfl fun i _ ↦ clm_bilin_pi_apply_eq_sum _ _ _
      rw [heq_s]
      have hcomm : (∑ a : κ, ∑ c : κ,
          fderiv ℝ (fderiv ℝ F) (fun d ↦ X d s ω) (Pi.single a (1 : ℝ)) (Pi.single c (1 : ℝ)) *
            ∑ i : ι, σ a i s ω * σ c i s ω) =
          ∑ a : κ, ∑ i : ι, ∑ c : κ,
            fderiv ℝ (fderiv ℝ F) (fun d ↦ X d s ω) (Pi.single a (1 : ℝ)) (Pi.single c (1 : ℝ)) *
              (σ a i s ω * σ c i s ω) :=
        Finset.sum_congr rfl fun a _ ↦ by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
      rw [hcomm, Finset.sum_comm]
    rw [hrhs_eq] at hsum_lim
    refine hsum_lim.congr fun k ↦ congrArg ((1 / 2 : ℝ) * ·) ?_
    have h1 : (∑ a : κ, ∑ c : κ, ∑ l : Fin (2 ^ (φ (ψ k))),
        fderiv ℝ (fderiv ℝ F) (fun d ↦ X d (τ k l.castSucc) ω)
          (Pi.single a (1 : ℝ)) (Pi.single c (1 : ℝ)) * (dX k l a * dX k l c)) =
        ∑ a : κ, ∑ l : Fin (2 ^ (φ (ψ k))), ∑ c : κ,
          fderiv ℝ (fderiv ℝ F) (fun d ↦ X d (τ k l.castSucc) ω)
            (Pi.single a (1 : ℝ)) (Pi.single c (1 : ℝ)) * (dX k l a * dX k l c) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ ↦ (clm_bilin_pi_apply_eq_sum _ (dX k l) (dX k l)).symm
  let Rem (k : ℕ) : ℝ := ∑ l : Fin (2 ^ (φ (ψ k))),
    (F (fun a ↦ X a (τ k l.succ) ω) - F (fun a ↦ X a (τ k l.castSucc) ω) -
      fderiv ℝ F (fun a ↦ X a (τ k l.castSucc) ω) (dX k l) -
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ F) (fun a ↦ X a (τ k l.castSucc) ω) (dX k l) (dX k l))
  have hRem_zero : Tendsto Rem atTop (𝓝 0) := by
    choose Va hVa_qv _ using hqv_self
    let L : ℝ := (∑ a : κ, (Va a (t : ℝ) - Va a 0)) + 1
    have hL_pos : 0 < L := by
      have hnn : 0 ≤ ∑ a : κ, (Va a (t : ℝ) - Va a 0) :=
        Finset.sum_nonneg fun a _ ↦ sub_nonneg.mpr ((Va a).mono t.coe_nonneg)
      linarith
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨δ, hδ, hrem⟩ := second_order_taylor_ball hF hR_nn
      (div_pos hε (mul_pos two_pos hL_pos))
    obtain ⟨η, hη, hosc⟩ := Metric.uniformContinuousOn_iff_le.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hX_pi_cont.continuousOn) δ hδ
    have hmesh_sub : Tendsto (fun k ↦ (partitionMesh (τ k) : ℝ)) atTop (𝓝 0) :=
      hmesh.comp (hφ.comp hψ).tendsto_atTop
    have hqv_lim : Tendsto (fun k ↦ ∑ a : κ,
        covariationSum (fun s ↦ X a s ω) (fun s ↦ X a s ω) (τ k)) atTop
        (𝓝 (∑ a : κ, (Va a (t : ℝ) - Va a 0))) := by
      refine tendsto_finsetSum Finset.univ fun a _ ↦ ?_
      have hqv_k := ((hasPathwiseQuadVarAlong_comp_nat (hVa_qv a) hψ).tendsto_covariationSum_self
        t.coe_nonneg)
      refine hqv_k.congr fun k ↦ ?_
      simp only [covariationSum_def, Real.toNNReal_coe]; rfl
    filter_upwards [hmesh_sub.eventually (Iic_mem_nhds hη),
      hqv_lim.eventually (Iic_mem_nhds (lt_add_one (∑ a : κ, (Va a (t : ℝ) - Va a 0))))]
      with k hk_mesh hk_qv
    rw [Real.dist_eq, sub_zero]
    calc |Rem k|
        ≤ ∑ l : Fin (2 ^ (φ (ψ k))), (ε / (2 * L)) * ‖dX k l‖ ^ 2 := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
          have hmem0 : (fun a ↦ X a (τ k l.castSucc) ω) ∈ Metric.closedBall (0 : κ → ℝ) R := by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact hR_bd (τ k l.castSucc) ((hgrid (φ (ψ k))).mem_Icc l.castSucc)
          have hmem1 : (fun a ↦ X a (τ k l.succ) ω) ∈ Metric.closedBall (0 : κ → ℝ) R := by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact hR_bd (τ k l.succ) ((hgrid (φ (ψ k))).mem_Icc l.succ)
          have hdx_le : ‖(fun a ↦ X a (τ k l.succ) ω) - (fun a ↦ X a (τ k l.castSucc) ω)‖ ≤ δ := by
            refine hosc (τ k l.succ) ((hgrid (φ (ψ k))).mem_Icc l.succ)
              (τ k l.castSucc) ((hgrid (φ (ψ k))).mem_Icc l.castSucc) ?_
            have hd : dist (τ k l.succ) (τ k l.castSucc) ≤ (partitionMesh (τ k) : ℝ) := by
              rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr
                ((hgrid (φ (ψ k))).monotone (Fin.castSucc_le_succ l))))]
              exact coe_sub_coe_le_partitionMesh (hgrid (φ (ψ k))).monotone l
            exact hd.trans hk_mesh
          exact hrem _ hmem0 _ hmem1 hdx_le
      _ ≤ ∑ l : Fin (2 ^ (φ (ψ k))), (ε / (2 * L)) * ∑ a : κ, (dX k l a) ^ 2 := by
          refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
            (pi_norm_sq_le_sum_sq (dX k l)) (div_nonneg hε.le (by positivity))
      _ = (ε / (2 * L)) * ∑ a : κ,
            covariationSum (fun s ↦ X a s ω) (fun s ↦ X a s ω) (τ k) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          refine congrArg ((ε / (2 * L)) * ·) (Finset.sum_congr rfl fun a _ ↦ ?_)
          change (∑ l : Fin (2 ^ (φ (ψ k))), (dX k l a) ^ 2) =
            covariationSum (fun s ↦ X a s ω) (fun s ↦ X a s ω) (τ k)
          rw [covariationSum_self]
      _ ≤ (ε / (2 * L)) * L :=
          mul_le_mul_of_nonneg_left hk_qv (div_nonneg hε.le (by positivity))
      _ < ε := by rw [show ε / (2 * L) * L = ε / 2 by field_simp]; exact half_lt_self hε
  have htel (k : ℕ) : F (fun a ↦ X a t ω) - F (fun a ↦ X a 0 ω) =
      (∑ l : Fin (2 ^ (φ (ψ k))), fderiv ℝ F (fun a ↦ X a (τ k l.castSucc) ω) (dX k l)) +
      (1 / 2 : ℝ) * (∑ l : Fin (2 ^ (φ (ψ k))),
        fderiv ℝ (fderiv ℝ F) (fun a ↦ X a (τ k l.castSucc) ω) (dX k l) (dX k l)) +
      Rem k := by
    have hsum_F : ∑ l : Fin (2 ^ (φ (ψ k))),
        (F (fun a ↦ X a (τ k l.succ) ω) - F (fun a ↦ X a (τ k l.castSucc) ω)) =
        F (fun a ↦ X a t ω) - F (fun a ↦ X a 0 ω) := by
      have htel_fin : ∀ {n : ℕ} (f : Fin (n + 1) → ℝ),
          ∑ l : Fin n, (f l.succ - f l.castSucc) = f (Fin.last n) - f 0 := by
        intro n; induction n with
        | zero => intro f; simp
        | succ n ih =>
          intro f
          rw [Fin.sum_univ_castSucc]
          have hih := ih (fun j ↦ f j.castSucc)
          simp only [Fin.castSucc_succ, Fin.castSucc_zero] at hih
          simp only [Fin.succ_last]; linarith
      rw [htel_fin (fun j ↦ F (fun a ↦ X a (τ k j) ω))]
      dsimp only [τ]
      rw [(hgrid (φ (ψ k))).last_eq, (hgrid (φ (ψ k))).zero_eq]
    rw [← hsum_F, Finset.mul_sum]; dsimp only [Rem]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hconst_lim : Tendsto (fun _ : ℕ ↦ F (fun a ↦ X a t ω) - F (fun a ↦ X a 0 ω)) atTop
      (𝓝 (F (fun a ↦ X a t ω) - F (fun a ↦ X a 0 ω))) := tendsto_const_nhds
  have hsum_lim : Tendsto (fun k ↦
      (∑ l : Fin (2 ^ (φ (ψ k))), fderiv ℝ F (fun a ↦ X a (τ k l.castSucc) ω) (dX k l)) +
      (1 / 2 : ℝ) * (∑ l : Fin (2 ^ (φ (ψ k))),
        fderiv ℝ (fderiv ℝ F) (fun a ↦ X a (τ k l.castSucc) ω) (dX k l) (dX k l)) +
      Rem k) atTop
      (𝓝 ((multiLocalItoIntegral hB
        (fun i s ω' ↦ fderiv ℝ F (fun a ↦ predictableLeftSample (X a) s ω')
          (fun a ↦ σ a i s ω')) t ω +
        ∫ s in Iic t, fderiv ℝ F (fun a ↦ X a s ω) (fun a ↦ b a s ω) ∂nnvolume) +
        (∫ s in Iic t, (1 / 2 : ℝ) * ∑ i : ι,
          fderiv ℝ (fderiv ℝ F) (fun a ↦ X a s ω)
            (fun a ↦ σ a i s ω) (fun a ↦ σ a i s ω) ∂nnvolume) + 0)) :=
    (hS1_lim.add hS2_lim).add hRem_zero
  simp_rw [← htel] at hsum_lim
  have heq := tendsto_nhds_unique hconst_lim hsum_lim
  have h_all_int := integrableOn_pi_ito_drift hF hcX hbω (fun a i ↦ hσsq a i t)
    (fun a i ↦ hσ_sm a i ω)
  have h1_int : IntegrableOn (fun s ↦ fderiv ℝ F (fun a ↦ X a s ω) (fun a ↦ b a s ω))
      (Iic t) nnvolume := by
    rw [show (fun s ↦ fderiv ℝ F (fun a ↦ X a s ω) (fun a ↦ b a s ω)) =
        fun s ↦ ∑ a : κ, G a s ω * b a s ω from funext fun s ↦ clm_pi_apply_eq_sum _ _]
    exact integrable_finsetSum Finset.univ fun a _ ↦
      integrableOn_continuousOn_mul ((hf1.clm_apply continuous_const).comp hX_pi_cont).continuousOn
        (hbω a)
  have h2_int : IntegrableOn (fun s ↦ (1 / 2 : ℝ) * ∑ i : ι,
      fderiv ℝ (fderiv ℝ F) (fun a ↦ X a s ω) (fun a ↦ σ a i s ω) (fun a ↦ σ a i s ω))
      (Iic t) nnvolume := by
    have hsub := h_all_int.sub h1_int
    exact hsub.congr (.of_forall fun s ↦ by dsimp only [Pi.sub_apply]; ring)
  rw [heq, add_zero, add_assoc, ← integral_add h1_int h2_int]

end PiItoFormulas

namespace ProbabilityTheory.IsFilteredIndepPreBrownian

section PiFormulas

variable {ι κ Ω : Type*} [Fintype ι] [Fintype κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}

/-- **Multidimensional `C²` Itô formula on `κ → ℝ` (`[Fintype κ]`)**:
simultaneous `P`-almost-sure identity for all `t ≤ T` on a raw filtration `ℱ`. -/
theorem ito_formula_contDiff_pi
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {F : (κ → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) {T : ℝ≥0}
    {X b : κ → ℝ≥0 → Ω → ℝ} {σ : κ → ι → ℝ≥0 → Ω → ℝ}
    (hX_ad : ∀ a, Adapted ℱ (X a)) (hX_cont : ∀ a, ∀ᵐ ω ∂P, Continuous (fun s ↦ X a s ω))
    (hσ : ∀ a i, LocallyBrownianIntegrable ℱ P (σ a i))
    (hb : ∀ a, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b a s ω) (Iic T) nnvolume)
    (hX : ∀ a, ∀ᵐ ω ∂P, ∀ t ≤ T,
      X a t ω = X a 0 ω + multiLocalItoIntegral hB (σ a) t ω + ∫ s in Iic t, b a s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (fun a ↦ X a t ω) - F (fun a ↦ X a 0 ω) =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ fderiv ℝ F (fun a ↦ predictableLeftSample (X a) s ω') (fun a ↦ σ a i s ω'))
        t ω +
      ∫ s in Iic t,
        (fderiv ℝ F (fun a ↦ X a s ω) (fun a ↦ b a s ω) +
          (1 / 2 : ℝ) * ∑ i : ι,
            fderiv ℝ (fderiv ℝ F) (fun a ↦ X a s ω)
              (fun a ↦ σ a i s ω) (fun a ↦ σ a i s ω)) ∂nnvolume := by
  have hH_loc (i : ι) : LocallyBrownianIntegrable ℱ P
      (fun s ω ↦ fderiv ℝ F (fun a ↦ predictableLeftSample (X a) s ω) (fun a ↦ σ a i s ω)) :=
    locallyBrownianIntegrable_fderiv_pi_comp hF hX_ad hX_cont fun a ↦ hσ a i
  have hσ_sm (a : κ) (i : ι) (ω : Ω) :
      AEStronglyMeasurable (fun s ↦ σ a i s ω) (nnvolume.restrict (Iic T)) :=
    (((hσ a i).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hd_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦
      fderiv ℝ F (fun a ↦ X a s ω) (fun a ↦ b a s ω) +
      (1 / 2 : ℝ) * ∑ i : ι,
        fderiv ℝ (fderiv ℝ F) (fun a ↦ X a s ω) (fun a ↦ σ a i s ω) (fun a ↦ σ a i s ω))
      (Iic T) nnvolume := by
    filter_upwards [ae_all_iff.mpr hX_cont, ae_all_iff.mpr hb,
      ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦ (hσ a i).ae_integrableOn_sq]
      with ω hcX hbω hσsq
    exact integrableOn_pi_ito_drift hF hcX hbω (fun a i ↦ hσsq a i T) (fun a i ↦ hσ_sm a i ω)
  have hfix (t : ℝ≥0) (ht : t ≤ T) := ito_formula_contDiff_pi_fixed_time hB hc hF t hX_ad hX_cont
    hσ (fun a ↦ (hb a).mono fun _ h ↦ h.mono_set (Iic_subset_Iic.mpr ht))
    (fun a ↦ (hX a).mono fun _ h s hs ↦ h s (hs.trans ht))
  exact ae_forall_Iic_of_rat_and_T
    ((ae_all_iff.mpr hX_cont).mono fun _ hcX ↦
      ((hF.continuous.comp (continuous_pi hcX)).sub continuous_const).continuousOn)
    (ae_continuousOn_multidim_rhs hB hc hH_loc hd_int)
    (hfix T le_rfl) (hfix 0 zero_le) fun q hq ↦ hfix ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)

/-- Strongly predictable specialization of `ito_formula_contDiff_pi` where `X` appears directly
inside `multiLocalItoIntegral`. -/
theorem ito_formula_contDiff_pi_predictable
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {F : (κ → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) {T : ℝ≥0}
    {X b : κ → ℝ≥0 → Ω → ℝ} {σ : κ → ι → ℝ≥0 → Ω → ℝ}
    (hX_pred : ∀ a, IsStronglyPredictable ℱ (X a))
    (hX_cont : ∀ a, ∀ᵐ ω ∂P, Continuous (fun s ↦ X a s ω))
    (hσ : ∀ a i, LocallyBrownianIntegrable ℱ P (σ a i))
    (hb : ∀ a, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b a s ω) (Iic T) nnvolume)
    (hX : ∀ a, ∀ᵐ ω ∂P, ∀ t ≤ T,
      X a t ω = X a 0 ω + multiLocalItoIntegral hB (σ a) t ω + ∫ s in Iic t, b a s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (fun a ↦ X a t ω) - F (fun a ↦ X a 0 ω) =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ fderiv ℝ F (fun a ↦ X a s ω') (fun a ↦ σ a i s ω')) t ω +
      ∫ s in Iic t,
        (fderiv ℝ F (fun a ↦ X a s ω) (fun a ↦ b a s ω) +
          (1 / 2 : ℝ) * ∑ i : ι,
            fderiv ℝ (fderiv ℝ F) (fun a ↦ X a s ω)
              (fun a ↦ σ a i s ω) (fun a ↦ σ a i s ω)) ∂nnvolume := by
  have hX_ad (a : κ) : Adapted ℱ (X a) := fun s ↦ ((hX_pred a).stronglyAdapted s).measurable
  have hcongr := hB.multiLocalItoIntegral_congr_ae_eq hc
    (fun i ↦ locallyBrownianIntegrable_fderiv_pi_comp hF hX_ad hX_cont fun a ↦ hσ a i)
    (fun i ↦ (locallyBrownianIntegrable_fderiv_pi_comp_predictable hF hX_pred hX_cont
      fun a ↦ hσ a i).isStronglyPredictable)
    (fun _ _ ↦ (ae_all_iff.mpr hX_cont).mono fun _ hcX ↦ .of_forall fun s ↦ by
      rw [show (fun a ↦ predictableLeftSample (X a) s _) = fun a ↦ X a s _ from
        funext fun a ↦ predictableLeftSample_eq_of_continuous (hcX a) s])
  filter_upwards [hB.ito_formula_contDiff_pi hc hF hX_ad hX_cont hσ hb hX, hcongr]
    with ω hito heq t ht
  rw [← heq t]; exact hito t ht

/-- Global all-time multidimensional `C²` Itô formula on `κ → ℝ` (`∀ᵐ ω ∂P, ∀ t : ℝ≥0, ...`). -/
theorem ito_formula_contDiff_pi_all_time
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {F : (κ → ℝ) → ℝ} (hF : ContDiff ℝ 2 F)
    {X b : κ → ℝ≥0 → Ω → ℝ} {σ : κ → ι → ℝ≥0 → Ω → ℝ}
    (hX_ad : ∀ a, Adapted ℱ (X a)) (hX_cont : ∀ a, ∀ᵐ ω ∂P, Continuous (fun s ↦ X a s ω))
    (hσ : ∀ a i, LocallyBrownianIntegrable ℱ P (σ a i))
    (hb : ∀ a, ∀ T : ℝ≥0, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b a s ω) (Iic T) nnvolume)
    (hX : ∀ a, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X a t ω = X a 0 ω + multiLocalItoIntegral hB (σ a) t ω + ∫ s in Iic t, b a s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, F (fun a ↦ X a t ω) - F (fun a ↦ X a 0 ω) =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ fderiv ℝ F (fun a ↦ predictableLeftSample (X a) s ω') (fun a ↦ σ a i s ω'))
        t ω +
      ∫ s in Iic t,
        (fderiv ℝ F (fun a ↦ X a s ω) (fun a ↦ b a s ω) +
          (1 / 2 : ℝ) * ∑ i : ι,
            fderiv ℝ (fderiv ℝ F) (fun a ↦ X a s ω)
              (fun a ↦ σ a i s ω) (fun a ↦ σ a i s ω)) ∂nnvolume := by
  filter_upwards [ae_all_iff.mpr fun N : ℕ ↦
    hB.ito_formula_contDiff_pi hc hF (T := (N : ℝ≥0)) hX_ad hX_cont hσ (fun a ↦ hb a (N : ℝ≥0))
      (fun a ↦ (hX a).mono fun _ h t _ ↦ h t)] with ω hN t
  obtain ⟨N, hle⟩ := exists_nat_ge (t : ℝ)
  exact hN N t (NNReal.coe_le_coe.mp hle)

/-- **Open-domain multidimensional `C²` Itô formula on `κ → ℝ`** (`ContDiffOn ℝ 2 F V`, `IsOpen V`),
simultaneous for all `t ≤ T` on a raw filtration `ℱ`. -/
theorem ito_formula_contDiffOn_pi
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {V : Set (κ → ℝ)} (hV : IsOpen V) {F : (κ → ℝ) → ℝ} (hF : ContDiffOn ℝ 2 F V) {T : ℝ≥0}
    {X b : κ → ℝ≥0 → Ω → ℝ} {σ : κ → ι → ℝ≥0 → Ω → ℝ}
    (hX_ad : ∀ a, Adapted ℱ (X a)) (hX_cont : ∀ a, ∀ᵐ ω ∂P, Continuous (fun s ↦ X a s ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, (fun a ↦ X a t ω) ∈ V)
    (hσ : ∀ a i, LocallyBrownianIntegrable ℱ P (σ a i))
    (hb : ∀ a, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b a s ω) (Iic T) nnvolume)
    (hX : ∀ a, ∀ᵐ ω ∂P, ∀ t ≤ T,
      X a t ω = X a 0 ω + multiLocalItoIntegral hB (σ a) t ω + ∫ s in Iic t, b a s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (fun a ↦ X a t ω) - F (fun a ↦ X a 0 ω) =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ (Iic T).indicator (fun _ ↦
          V.indicator (fderiv ℝ F) (fun a ↦ predictableLeftSample (X a) s ω')
            (fun a ↦ σ a i s ω')) s) t ω +
      ∫ s in Iic t,
        (fderiv ℝ F (fun a ↦ X a s ω) (fun a ↦ b a s ω) +
          (1 / 2 : ℝ) * ∑ i : ι,
            fderiv ℝ (fderiv ℝ F) (fun a ↦ X a s ω)
              (fun a ↦ σ a i s ω) (fun a ↦ σ a i s ω)) ∂nnvolume := by
  classical
  have hHf (i : ι) := locallyBrownianIntegrable_fderiv_pi_comp_on hV hF hX_ad hX_cont hX_mem
    fun a ↦ hσ a i
  choose W_n g_n hWn_open hKn_sub hWn_sub hgn_c2 hgn_eq using fun n : ℕ ↦
    exists_contDiff_two_eq_on_open_nhds_of_isCompact hV
      (isCompact_closure_openExhaustion V n) (closure_openExhaustion_subset hV n) hF
  have hloc_eq (n : ℕ) (t : ℝ≥0) (ht : t ≤ T) : ∀ᵐ ω ∂P,
      (∀ s ≤ T, (fun a ↦ X a s ω) ∈ W_n n) →
      multiLocalItoIntegral hB
        (fun i s ω' ↦ (Iic T).indicator (fun _ ↦
          V.indicator (fderiv ℝ F) (fun a ↦ predictableLeftSample (X a) s ω')
            (fun a ↦ σ a i s ω')) s) t ω =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ fderiv ℝ (g_n n) (fun a ↦ predictableLeftSample (X a) s ω')
          (fun a ↦ σ a i s ω')) t ω := by
    have hHg (i : ι) :=
      locallyBrownianIntegrable_fderiv_pi_comp (hgn_c2 n) hX_ad hX_cont fun a ↦ hσ a i
    filter_upwards [ae_all_iff.mpr hX_cont,
      (hB.multiLocalItoIntegral_sub_ae_eq hc hHf hHg).ae_eq_eval t,
      hB.multiLocalItoIntegral_eq_zero_on_event_ae hc (fun i ↦ (hHf i).sub (hHg i)) t]
      with ω hcX hsub hzero hmemW
    have h0 : multiLocalItoIntegral hB
        ((fun i s ω' ↦ (Iic T).indicator (fun _ ↦
          V.indicator (fderiv ℝ F) (fun a ↦ predictableLeftSample (X a) s ω')
            (fun a ↦ σ a i s ω')) s) -
          (fun i s ω' ↦ fderiv ℝ (g_n n) (fun a ↦ predictableLeftSample (X a) s ω')
            (fun a ↦ σ a i s ω'))) t ω = 0 :=
      hzero fun i s hs ↦ by
        have hsT : s ∈ Iic T := hs.2.trans ht
        have hxW : (fun a ↦ X a s ω) ∈ W_n n := hmemW s hsT
        have hdg : fderiv ℝ (g_n n) (fun a ↦ X a s ω) = fderiv ℝ F (fun a ↦ X a s ω) :=
          Filter.EventuallyEq.fderiv_eq
            (Filter.eventually_of_mem ((hWn_open n).mem_nhds hxW) (hgn_eq n))
        have hpred : (fun a ↦ predictableLeftSample (X a) s ω) = fun a ↦ X a s ω :=
          funext fun a ↦ predictableLeftSample_eq_of_continuous (hcX a) s
        simp only [Pi.sub_apply, hpred, indicator_of_mem hsT,
          indicator_of_mem (hWn_sub n hxW), hdg, sub_self]
    rw [Pi.sub_apply] at hsub
    exact sub_eq_zero.mp (hsub.symm.trans h0)
  have hcont_f : ∀ᵐ ω ∂P, ContinuousOn (fun t ↦ F (fun a ↦ X a t ω) - F (fun a ↦ X a 0 ω))
      (Icc 0 T) :=
    ((ae_all_iff.mpr hX_cont).and hX_mem).mono fun _ ⟨hcX, hmem⟩ ↦
      ((hF.continuousOn.comp (continuous_pi hcX).continuousOn
        fun s (hs : s ∈ Icc 0 T) ↦ hmem s hs.2).sub continuousOn_const)
  have hσ_sm (a : κ) (i : ι) (ω : Ω) :
      AEStronglyMeasurable (fun s ↦ σ a i s ω) (nnvolume.restrict (Iic T)) :=
    (((hσ a i).isStronglyPredictable.mono ℱ.predictable_le_prod).measurable.comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hd_int : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦
      fderiv ℝ F (fun a ↦ X a s ω) (fun a ↦ b a s ω) +
      (1 / 2 : ℝ) * ∑ i : ι,
        fderiv ℝ (fderiv ℝ F) (fun a ↦ X a s ω) (fun a ↦ σ a i s ω) (fun a ↦ σ a i s ω))
      (Iic T) nnvolume := by
    filter_upwards [ae_all_iff.mpr hX_cont, hX_mem, ae_all_iff.mpr hb,
      ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun i ↦ (hσ a i).ae_integrableOn_sq]
      with ω hcX hmem hbω hσsq
    exact integrableOn_pi_ito_drift_on hV hF le_rfl hcX hmem hbω
      (fun a i ↦ hσsq a i T) (fun a i ↦ hσ_sm a i ω)
  have hpoint (t : ℝ≥0) (ht : t ≤ T) :
      (fun ω ↦ F (fun a ↦ X a t ω) - F (fun a ↦ X a 0 ω)) =ᵐ[P] fun ω ↦
      multiLocalItoIntegral hB
        (fun i s ω' ↦ (Iic T).indicator (fun _ ↦
          V.indicator (fderiv ℝ F) (fun a ↦ predictableLeftSample (X a) s ω')
            (fun a ↦ σ a i s ω')) s) t ω +
      ∫ s in Iic t,
        (fderiv ℝ F (fun a ↦ X a s ω) (fun a ↦ b a s ω) +
          (1 / 2 : ℝ) * ∑ i : ι,
            fderiv ℝ (fderiv ℝ F) (fun a ↦ X a s ω)
              (fun a ↦ σ a i s ω) (fun a ↦ σ a i s ω)) ∂nnvolume := by
    filter_upwards [ae_all_iff.mpr hX_cont, hX_mem,
      ae_all_iff.mpr fun n ↦ hB.ito_formula_contDiff_pi hc (hgn_c2 n) hX_ad hX_cont hσ hb hX,
      ae_all_iff.mpr fun n ↦ hloc_eq n t ht] with ω hcX hmem hgn_ito hlocω
    have hK_cpct : IsCompact ((fun s (a : κ) ↦ X a s ω) '' Icc 0 T) :=
      isCompact_Icc.image_of_continuousOn (continuous_pi hcX).continuousOn
    obtain ⟨U_fin, hU_fin⟩ := hK_cpct.elim_finite_subcover (openExhaustion V)
      (isOpen_openExhaustion V) fun x ⟨s, hs, hxs⟩ ↦
      Set.mem_iUnion.mpr (hxs ▸ mem_openExhaustion_eventually hV (hmem s hs.2))
    let n := U_fin.sup id
    have hmemW (s : ℝ≥0) (hs : s ≤ T) : (fun a ↦ X a s ω) ∈ W_n n := by
      obtain ⟨k, hkF, hxk⟩ := Set.mem_iUnion₂.mp (hU_fin ⟨s, ⟨zero_le, hs⟩, rfl⟩)
      exact hKn_sub n (subset_closure (monotone_openExhaustion V (Finset.le_sup (f := id) hkF) hxk))
    have h1 := hgn_ito n t ht
    rw [hgn_eq n _ (hmemW t ht), hgn_eq n _ (hmemW 0 zero_le), ← hlocω n hmemW] at h1
    refine h1.trans (congrArg _ (setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_))
    have hf1_ev : fderiv ℝ (g_n n) =ᶠ[𝓝 (fun a ↦ X a s ω)] fderiv ℝ F :=
      Filter.EventuallyEq.fderiv
        (Filter.eventually_of_mem ((hWn_open n).mem_nhds (hmemW s (hs.trans ht))) (hgn_eq n))
    rw [hf1_ev.self_of_nhds, hf1_ev.fderiv_eq]
  exact ae_forall_Iic_of_rat_and_T hcont_f (ae_continuousOn_multidim_rhs hB hc hHf hd_int)
    (hpoint T le_rfl) (hpoint 0 zero_le) fun q hq ↦ hpoint ⟨q, hq.1⟩ (NNReal.coe_le_coe.mp hq.2)

/-- Strongly predictable specialization of `ito_formula_contDiffOn_pi`. -/
theorem ito_formula_contDiffOn_pi_predictable
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {V : Set (κ → ℝ)} (hV : IsOpen V) {F : (κ → ℝ) → ℝ} (hF : ContDiffOn ℝ 2 F V) {T : ℝ≥0}
    {X b : κ → ℝ≥0 → Ω → ℝ} {σ : κ → ι → ℝ≥0 → Ω → ℝ}
    (hX_pred : ∀ a, IsStronglyPredictable ℱ (X a))
    (hX_cont : ∀ a, ∀ᵐ ω ∂P, Continuous (fun s ↦ X a s ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, (fun a ↦ X a t ω) ∈ V)
    (hσ : ∀ a i, LocallyBrownianIntegrable ℱ P (σ a i))
    (hb : ∀ a, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b a s ω) (Iic T) nnvolume)
    (hX : ∀ a, ∀ᵐ ω ∂P, ∀ t ≤ T,
      X a t ω = X a 0 ω + multiLocalItoIntegral hB (σ a) t ω + ∫ s in Iic t, b a s ω ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (fun a ↦ X a t ω) - F (fun a ↦ X a 0 ω) =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ (Iic T).indicator (fun _ ↦
          V.indicator (fderiv ℝ F) (fun a ↦ X a s ω') (fun a ↦ σ a i s ω')) s) t ω +
      ∫ s in Iic t,
        (fderiv ℝ F (fun a ↦ X a s ω) (fun a ↦ b a s ω) +
          (1 / 2 : ℝ) * ∑ i : ι,
            fderiv ℝ (fderiv ℝ F) (fun a ↦ X a s ω)
              (fun a ↦ σ a i s ω) (fun a ↦ σ a i s ω)) ∂nnvolume := by
  have hX_ad (a : κ) : Adapted ℱ (X a) := fun s ↦ ((hX_pred a).stronglyAdapted s).measurable
  have hcongr := hB.multiLocalItoIntegral_congr_ae_eq hc
    (fun i ↦ locallyBrownianIntegrable_fderiv_pi_comp_on hV hF hX_ad hX_cont hX_mem fun a ↦ hσ a i)
    (fun i ↦ (locallyBrownianIntegrable_fderiv_pi_comp_on_predictable hV hF hX_pred hX_cont
      hX_mem fun a ↦ hσ a i).isStronglyPredictable)
    (fun _ _ ↦ (ae_all_iff.mpr hX_cont).mono fun _ hcX ↦ .of_forall fun s ↦ by
      rw [show (fun a ↦ predictableLeftSample (X a) s _) = fun a ↦ X a s _ from
        funext fun a ↦ predictableLeftSample_eq_of_continuous (hcX a) s])
  filter_upwards [hB.ito_formula_contDiffOn_pi hc hV hF hX_ad hX_cont hX_mem hσ hb hX, hcongr]
    with ω hito heq t ht
  rw [← heq t]; exact hito t ht

end PiFormulas

end ProbabilityTheory.IsFilteredIndepPreBrownian

/-! ### Section 2: Coordinate-free `C²` Itô formulas on finite-dimensional normed spaces `E` -/

section FiniteDimItoFormulas

private lemma fderiv_comp_cle {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    (e : E ≃L[ℝ] E') (x v : E) :
    fderiv ℝ (F ∘ e.symm) (e x) (e v) = fderiv ℝ F x v := by
  have hf1 : HasFDerivAt F (fderiv ℝ F x) (e.symm (e x)) := by
    rw [e.symm_apply_apply]
    exact ((hF.differentiable (by norm_num)).differentiableAt).hasFDerivAt
  have he : HasFDerivAt e.symm e.symm.toContinuousLinearMap (e x) := e.symm.hasFDerivAt
  rw [(hf1.comp (e x) he).fderiv]
  simp

private lemma fderiv2_comp_cle {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    (e : E ≃L[ℝ] E') (x v w : E) :
    fderiv ℝ (fderiv ℝ (F ∘ e.symm)) (e x) (e v) (e w) = fderiv ℝ (fderiv ℝ F) x v w := by
  have heq : fderiv ℝ (F ∘ e.symm) =
      fun y ↦ (fderiv ℝ F (e.symm y)).comp e.symm.toContinuousLinearMap := by
    ext y v'
    have hf1 : HasFDerivAt F (fderiv ℝ F (e.symm y)) (e.symm y) :=
      ((hF.differentiable (by norm_num)).differentiableAt).hasFDerivAt
    rw [(hf1.comp y e.symm.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe]
  rw [heq]
  have hf2 : HasFDerivAt (fun z ↦ fderiv ℝ F z) (fderiv ℝ (fderiv ℝ F) x) (e.symm (e x)) := by
    rw [e.symm_apply_apply]
    exact (((hF.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero).differentiableAt
      ).hasFDerivAt
  have hcomp : HasFDerivAt (fun y ↦ fderiv ℝ F (e.symm y))
      ((fderiv ℝ (fderiv ℝ F) x).comp e.symm.toContinuousLinearMap) (e x) :=
    hf2.comp (e x) e.symm.hasFDerivAt
  let L : (E →L[ℝ] ℝ) →L[ℝ] (E' →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ E' E ℝ).flip e.symm.toContinuousLinearMap
  have hL : HasFDerivAt (fun y ↦ L (fderiv ℝ F (e.symm y)))
      (L.comp ((fderiv ℝ (fderiv ℝ F) x).comp e.symm.toContinuousLinearMap)) (e x) :=
    L.hasFDerivAt.comp (e x) hcomp
  have hL_fderiv :
      fderiv ℝ (fun y ↦ (fderiv ℝ F (e.symm y)).comp e.symm.toContinuousLinearMap) (e x) =
        L.comp ((fderiv ℝ (fderiv ℝ F) x).comp e.symm.toContinuousLinearMap) :=
    hL.fderiv
  rw [hL_fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearEquiv.coe_coe, e.symm_apply_apply, L]

private lemma fderiv_comp_cle_on {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {V : Set E} (hV : IsOpen V) {F : E → ℝ} (hF : ContDiffOn ℝ 2 F V)
    (e : E ≃L[ℝ] E') {x : E} (hx : x ∈ V) (v w : E) :
    fderiv ℝ (F ∘ e.symm) (e x) (e v) = fderiv ℝ F x v ∧
    fderiv ℝ (fderiv ℝ (F ∘ e.symm)) (e x) (e v) (e w) = fderiv ℝ (fderiv ℝ F) x v w := by
  obtain ⟨W, g, hW_open, hxW, _, hg_c2, hg_eq⟩ :=
    exists_contDiff_two_eq_on_open_nhds_of_isCompact hV isCompact_singleton
      (Set.singleton_subset_iff.mpr hx) hF
  have hxW' : x ∈ W := hxW rfl
  have hev_F : g =ᶠ[𝓝 x] F := Filter.eventually_of_mem (hW_open.mem_nhds hxW') hg_eq
  have hev_Fe : g ∘ e.symm =ᶠ[𝓝 (e x)] F ∘ e.symm :=
    Filter.eventually_of_mem ((e.symm.continuous.continuousAt.preimage_mem_nhds
      (by simpa [e.symm_apply_apply] using hW_open.mem_nhds hxW'))) fun y hy ↦ hg_eq _ hy
  have hf1_F : fderiv ℝ g =ᶠ[𝓝 x] fderiv ℝ F := hev_F.fderiv
  have hf1_Fe : fderiv ℝ (g ∘ e.symm) =ᶠ[𝓝 (e x)] fderiv ℝ (F ∘ e.symm) := hev_Fe.fderiv
  refine ⟨?_, ?_⟩
  · rw [← hf1_Fe.self_of_nhds, fderiv_comp_cle hg_c2 e x v, hf1_F.self_of_nhds]
  · rw [← hf1_Fe.fderiv_eq, fderiv2_comp_cle hg_c2 e x v w, hf1_F.fderiv_eq]

private lemma pi_coord_integrableOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b : ℝ≥0 → E} {T : ℝ≥0} (hb : IntegrableOn b (Iic T) nnvolume) (ℓ : E →L[ℝ] ℝ) :
    IntegrableOn (fun s ↦ ℓ (b s)) (Iic T) nnvolume :=
  ℓ.integrable_comp hb

private lemma ito_formula_contDiff_finiteDim_aux {ι E Ω : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {F : E → ℝ} (hF : ContDiff ℝ 2 F) {T : ℝ≥0}
    {X b : ℝ≥0 → Ω → E} {σ : ι → ℝ≥0 → Ω → E}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hσ : ∀ i (ℓ : E →L[ℝ] ℝ), LocallyBrownianIntegrable ℱ P (fun s ω ↦ ℓ (σ i s ω)))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ ℓ : E →L[ℝ] ℝ, ∀ᵐ ω ∂P, ∀ t ≤ T,
      ℓ (X t ω) = ℓ (X 0 ω) + multiLocalItoIntegral hB (fun i s ω' ↦ ℓ (σ i s ω')) t ω +
        ∫ s in Iic t, ℓ (b s ω) ∂nnvolume)
    (d : ℕ) (e : E ≃L[ℝ] (Fin d → ℝ)) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (X t ω) - F (X 0 ω) =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (σ i s ω')) t ω +
      ∫ s in Iic t,
        (fderiv ℝ F (X s ω) (b s ω) +
          (1 / 2 : ℝ) * ∑ i : ι, fderiv ℝ (fderiv ℝ F) (X s ω) (σ i s ω) (σ i s ω)) ∂nnvolume := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let ℓ (a : Fin d) : E →L[ℝ] ℝ := (ContinuousLinearMap.proj a).comp e.toContinuousLinearMap
  have hF_pi : ContDiff ℝ 2 (F ∘ e.symm) := hF.comp e.symm.contDiff
  have hX_pi_ad (a : Fin d) : Adapted ℱ (fun s ω ↦ ℓ a (X s ω)) := fun s ↦
    (ℓ a).continuous.measurable.comp (hX_ad s)
  have hX_pi_cont (a : Fin d) : ∀ᵐ ω ∂P, Continuous (fun s ↦ ℓ a (X s ω)) :=
    hX_cont.mono fun _ hcX ↦ (ℓ a).continuous.comp hcX
  have hb_pi (a : Fin d) : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ ℓ a (b s ω)) (Iic T) nnvolume :=
    hb.mono fun _ hbω ↦ pi_coord_integrableOn hbω (ℓ a)
  have hpi := hB.ito_formula_contDiff_pi hc hF_pi (T := T)
    (X := fun a s ω ↦ ℓ a (X s ω)) (b := fun a s ω ↦ ℓ a (b s ω))
    (σ := fun a i s ω ↦ ℓ a (σ i s ω))
    hX_pi_ad hX_pi_cont (fun a i ↦ hσ i (ℓ a)) hb_pi (fun a ↦ hX (ℓ a))
  have hH_pi (i : ι) : LocallyBrownianIntegrable ℱ P
      (fun s ω' ↦ fderiv ℝ (F ∘ e.symm)
        (fun a ↦ predictableLeftSample (fun u ω'' ↦ ℓ a (X u ω'')) s ω')
        (fun a ↦ ℓ a (σ i s ω'))) :=
    locallyBrownianIntegrable_fderiv_pi_comp hF_pi hX_pi_ad hX_pi_cont fun a ↦ hσ i (ℓ a)
  have hH_E (i : ι) : LocallyBrownianIntegrable ℱ P
      (fun s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (σ i s ω')) :=
    locallyBrownianIntegrable_fderiv_finiteDim_comp hF hX_ad hX_cont fun ℓ' ↦ hσ i ℓ'
  have he_coord (x : E) : (fun a : Fin d ↦ ℓ a x) = e x := rfl
  have hcongr := hB.multiLocalItoIntegral_congr_ae_eq hc hH_pi
    (fun i ↦ (hH_E i).isStronglyPredictable)
    (fun i _ ↦ hX_cont.mono fun ω hcX ↦ .of_forall fun s ↦ by
      have hcX' : Continuous (fun s ↦ X s ω) := hcX
      have h_eq1 :
          (fun a ↦ predictableLeftSample (fun u ω'' ↦ ℓ a (X u ω'')) s ω) = e (X s ω) := by
        ext a
        exact predictableLeftSample_eq_of_continuous (X := fun u ω'' ↦ ℓ a (X u ω''))
          ((ℓ a).continuous.comp hcX') s
      rw [h_eq1, predictableLeftSample_eq_of_continuous hcX' s, he_coord]
      exact fderiv_comp_cle hF e (X s ω) (σ i s ω))
  filter_upwards [hpi, hcongr] with ω hω heq t ht
  have h1 := hω t ht
  rw [he_coord, he_coord] at h1
  simp only [Function.comp_apply, e.symm_apply_apply] at h1
  rw [h1, ← heq t]
  congr 1
  refine setIntegral_congr_fun measurableSet_Iic fun s _ ↦ ?_
  rw [he_coord, he_coord, fderiv_comp_cle hF e (X s ω) (b s ω)]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [he_coord, fderiv2_comp_cle hF e (X s ω) (σ i s ω) (σ i s ω)]

private lemma ito_formula_contDiffOn_finiteDim_aux {ι E Ω : Type*} [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {V : Set E} (hV : IsOpen V) {F : E → ℝ} (hF : ContDiffOn ℝ 2 F V) {T : ℝ≥0}
    {X b : ℝ≥0 → Ω → E} {σ : ι → ℝ≥0 → Ω → E}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ V)
    (hσ : ∀ i (ℓ : E →L[ℝ] ℝ), LocallyBrownianIntegrable ℱ P (fun s ω ↦ ℓ (σ i s ω)))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ ℓ : E →L[ℝ] ℝ, ∀ᵐ ω ∂P, ∀ t ≤ T,
      ℓ (X t ω) = ℓ (X 0 ω) + multiLocalItoIntegral hB (fun i s ω' ↦ ℓ (σ i s ω')) t ω +
        ∫ s in Iic t, ℓ (b s ω) ∂nnvolume)
    (d : ℕ) (e : E ≃L[ℝ] (Fin d → ℝ)) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (X t ω) - F (X 0 ω) =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ (Iic T).indicator (fun _ ↦
          V.indicator (fderiv ℝ F) (predictableLeftSample X s ω') (σ i s ω')) s) t ω +
      ∫ s in Iic t,
        (fderiv ℝ F (X s ω) (b s ω) +
          (1 / 2 : ℝ) * ∑ i : ι, fderiv ℝ (fderiv ℝ F) (X s ω) (σ i s ω) (σ i s ω)) ∂nnvolume := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let ℓ (a : Fin d) : E →L[ℝ] ℝ := (ContinuousLinearMap.proj a).comp e.toContinuousLinearMap
  let W : Set (Fin d → ℝ) := e.symm ⁻¹' V
  have hW : IsOpen W := hV.preimage e.symm.continuous
  have hF_pi : ContDiffOn ℝ 2 (F ∘ e.symm) W := hF.comp e.symm.contDiff.contDiffOn (fun _ hx ↦ hx)
  have hX_pi_ad (a : Fin d) : Adapted ℱ (fun s ω ↦ ℓ a (X s ω)) := fun s ↦
    (ℓ a).continuous.measurable.comp (hX_ad s)
  have hX_pi_cont (a : Fin d) : ∀ᵐ ω ∂P, Continuous (fun s ↦ ℓ a (X s ω)) :=
    hX_cont.mono fun _ hcX ↦ (ℓ a).continuous.comp hcX
  have he_coord (x : E) : (fun a : Fin d ↦ ℓ a x) = e x := rfl
  have hX_pi_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, (fun a ↦ ℓ a (X t ω)) ∈ W :=
    hX_mem.mono fun ω hmem t ht ↦ by
      rw [he_coord]; change e.symm (e (X t ω)) ∈ V; rw [e.symm_apply_apply]; exact hmem t ht
  have hb_pi (a : Fin d) : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ ℓ a (b s ω)) (Iic T) nnvolume :=
    hb.mono fun _ hbω ↦ pi_coord_integrableOn hbω (ℓ a)
  have hpi := hB.ito_formula_contDiffOn_pi hc hW hF_pi (T := T)
    (X := fun a s ω ↦ ℓ a (X s ω)) (b := fun a s ω ↦ ℓ a (b s ω))
    (σ := fun a i s ω ↦ ℓ a (σ i s ω))
    hX_pi_ad hX_pi_cont hX_pi_mem (fun a i ↦ hσ i (ℓ a)) hb_pi (fun a ↦ hX (ℓ a))
  have hH_pi (i : ι) : LocallyBrownianIntegrable ℱ P
      (fun s ω' ↦ (Iic T).indicator (fun _ ↦
        W.indicator (fderiv ℝ (F ∘ e.symm))
          (fun a ↦ predictableLeftSample (fun u ω'' ↦ ℓ a (X u ω'')) s ω')
          (fun a ↦ ℓ a (σ i s ω'))) s) :=
    locallyBrownianIntegrable_fderiv_pi_comp_on hW hF_pi hX_pi_ad hX_pi_cont hX_pi_mem
      fun a ↦ hσ i (ℓ a)
  have hH_E (i : ι) : LocallyBrownianIntegrable ℱ P
      (fun s ω' ↦ (Iic T).indicator (fun _ ↦
        V.indicator (fderiv ℝ F) (predictableLeftSample X s ω') (σ i s ω')) s) :=
    locallyBrownianIntegrable_fderiv_finiteDim_comp_on hV hF hX_ad hX_cont hX_mem fun ℓ' ↦ hσ i ℓ'
  have hcongr := hB.multiLocalItoIntegral_congr_ae_eq hc hH_pi
    (fun i ↦ (hH_E i).isStronglyPredictable)
    (fun i _ ↦ (hX_cont.and hX_mem).mono fun ω ⟨hcX, hmem⟩ ↦ .of_forall fun s ↦ by
      have hcX' : Continuous (fun s ↦ X s ω) := hcX
      have h_eq1 :
          (fun a ↦ predictableLeftSample (fun u ω'' ↦ ℓ a (X u ω'')) s ω) = e (X s ω) := by
        ext a
        exact predictableLeftSample_eq_of_continuous (X := fun u ω'' ↦ ℓ a (X u ω''))
          ((ℓ a).continuous.comp hcX') s
      rw [h_eq1, predictableLeftSample_eq_of_continuous hcX' s]
      by_cases hs : s ≤ T
      · have hxV : X s ω ∈ V := hmem s hs
        have hxW : e (X s ω) ∈ W := by change e.symm (e (X s ω)) ∈ V; simpa using hxV
        rw [indicator_of_mem (Set.mem_Iic.mpr hs), indicator_of_mem (Set.mem_Iic.mpr hs),
          indicator_of_mem hxW, indicator_of_mem hxV, he_coord]
        exact (fderiv_comp_cle_on hV hF e hxV (σ i s ω) 0).1
      · rw [indicator_of_notMem (show s ∉ Iic T from hs),
          indicator_of_notMem (show s ∉ Iic T from hs)])
  filter_upwards [hpi, hcongr, hX_mem] with ω hω heq hmem t ht
  have h1 := hω t ht
  rw [he_coord, he_coord] at h1
  simp only [Function.comp_apply, e.symm_apply_apply] at h1
  rw [h1, ← heq t]
  congr 1
  refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
  have hxV : X s ω ∈ V := hmem s (hs.trans ht)
  rw [he_coord, he_coord, (fderiv_comp_cle_on hV hF e hxV (b s ω) 0).1]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [he_coord, (fderiv_comp_cle_on hV hF e hxV (σ i s ω) (σ i s ω)).2]

namespace ProbabilityTheory.IsFilteredIndepPreBrownian

section NormedFormulas

variable {ι E Ω : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ}

/-- **Coordinate-free `C²` Itô formula on finite-dimensional real normed spaces**:
simultaneous `P`-almost-sure identity for all `t ≤ T` on a raw filtration `ℱ`. -/
theorem ito_formula_contDiff_finiteDim
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {F : E → ℝ} (hF : ContDiff ℝ 2 F) {T : ℝ≥0}
    {X b : ℝ≥0 → Ω → E} {σ : ι → ℝ≥0 → Ω → E}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hσ : ∀ i (ℓ : E →L[ℝ] ℝ), LocallyBrownianIntegrable ℱ P (fun s ω ↦ ℓ (σ i s ω)))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ ℓ : E →L[ℝ] ℝ, ∀ᵐ ω ∂P, ∀ t ≤ T,
      ℓ (X t ω) = ℓ (X 0 ω) + multiLocalItoIntegral hB (fun i s ω' ↦ ℓ (σ i s ω')) t ω +
        ∫ s in Iic t, ℓ (b s ω) ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (X t ω) - F (X 0 ω) =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (σ i s ω')) t ω +
      ∫ s in Iic t,
        (fderiv ℝ F (X s ω) (b s ω) +
          (1 / 2 : ℝ) * ∑ i : ι, fderiv ℝ (fderiv ℝ F) (X s ω) (σ i s ω) (σ i s ω)) ∂nnvolume :=
  ito_formula_contDiff_finiteDim_aux hB hc hF hX_ad hX_cont hσ hb hX (Module.finrank ℝ E)
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv

/-- Strongly predictable specialization of `ito_formula_contDiff_finiteDim`. -/
theorem ito_formula_contDiff_finiteDim_predictable
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {F : E → ℝ} (hF : ContDiff ℝ 2 F) {T : ℝ≥0}
    {X b : ℝ≥0 → Ω → E} {σ : ι → ℝ≥0 → Ω → E}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hσ : ∀ i (ℓ : E →L[ℝ] ℝ), LocallyBrownianIntegrable ℱ P (fun s ω ↦ ℓ (σ i s ω)))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ ℓ : E →L[ℝ] ℝ, ∀ᵐ ω ∂P, ∀ t ≤ T,
      ℓ (X t ω) = ℓ (X 0 ω) + multiLocalItoIntegral hB (fun i s ω' ↦ ℓ (σ i s ω')) t ω +
        ∫ s in Iic t, ℓ (b s ω) ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (X t ω) - F (X 0 ω) =
      multiLocalItoIntegral hB (fun i s ω' ↦ fderiv ℝ F (X s ω') (σ i s ω')) t ω +
      ∫ s in Iic t,
        (fderiv ℝ F (X s ω) (b s ω) +
          (1 / 2 : ℝ) * ∑ i : ι, fderiv ℝ (fderiv ℝ F) (X s ω) (σ i s ω) (σ i s ω)) ∂nnvolume := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hX_ad : Adapted ℱ X := fun s ↦ (hX_pred.stronglyAdapted s).measurable
  have hcongr := hB.multiLocalItoIntegral_congr_ae_eq hc
    (fun i ↦ locallyBrownianIntegrable_fderiv_finiteDim_comp hF hX_ad hX_cont fun ℓ' ↦ hσ i ℓ')
    (fun i ↦ (locallyBrownianIntegrable_fderiv_finiteDim_comp_predictable hF hX_pred hX_cont
      fun ℓ' ↦ hσ i ℓ').isStronglyPredictable)
    (fun _ _ ↦ hX_cont.mono fun _ hcX ↦ .of_forall fun s ↦ by
      rw [predictableLeftSample_eq_of_continuous hcX s])
  filter_upwards [hB.ito_formula_contDiff_finiteDim hc hF hX_ad hX_cont hσ hb hX, hcongr]
    with ω hito heq t ht
  rw [← heq t]; exact hito t ht

/-- Global all-time coordinate-free `C²` Itô formula on finite-dimensional real normed spaces. -/
theorem ito_formula_contDiff_finiteDim_all_time
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {F : E → ℝ} (hF : ContDiff ℝ 2 F)
    {X b : ℝ≥0 → Ω → E} {σ : ι → ℝ≥0 → Ω → E}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hσ : ∀ i (ℓ : E →L[ℝ] ℝ), LocallyBrownianIntegrable ℱ P (fun s ω ↦ ℓ (σ i s ω)))
    (hb : ∀ T : ℝ≥0, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ ℓ : E →L[ℝ] ℝ, ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ℓ (X t ω) = ℓ (X 0 ω) + multiLocalItoIntegral hB (fun i s ω' ↦ ℓ (σ i s ω')) t ω +
        ∫ s in Iic t, ℓ (b s ω) ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, F (X t ω) - F (X 0 ω) =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ fderiv ℝ F (predictableLeftSample X s ω') (σ i s ω')) t ω +
      ∫ s in Iic t,
        (fderiv ℝ F (X s ω) (b s ω) +
          (1 / 2 : ℝ) * ∑ i : ι, fderiv ℝ (fderiv ℝ F) (X s ω) (σ i s ω) (σ i s ω)) ∂nnvolume := by
  filter_upwards [ae_all_iff.mpr fun N : ℕ ↦
    hB.ito_formula_contDiff_finiteDim hc hF (T := (N : ℝ≥0)) hX_ad hX_cont hσ (hb (N : ℝ≥0))
      (fun ℓ ↦ (hX ℓ).mono fun _ h t _ ↦ h t)] with ω hN t
  obtain ⟨N, hle⟩ := exists_nat_ge (t : ℝ)
  exact hN N t (NNReal.coe_le_coe.mp hle)

/-- **Open-domain coordinate-free `C²` Itô formula on finite-dimensional real normed spaces**
(`ContDiffOn ℝ 2 F V`, `IsOpen V`), simultaneous for all `t ≤ T`. -/
theorem ito_formula_contDiffOn_finiteDim
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {V : Set E} (hV : IsOpen V) {F : E → ℝ} (hF : ContDiffOn ℝ 2 F V) {T : ℝ≥0}
    {X b : ℝ≥0 → Ω → E} {σ : ι → ℝ≥0 → Ω → E}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ V)
    (hσ : ∀ i (ℓ : E →L[ℝ] ℝ), LocallyBrownianIntegrable ℱ P (fun s ω ↦ ℓ (σ i s ω)))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ ℓ : E →L[ℝ] ℝ, ∀ᵐ ω ∂P, ∀ t ≤ T,
      ℓ (X t ω) = ℓ (X 0 ω) + multiLocalItoIntegral hB (fun i s ω' ↦ ℓ (σ i s ω')) t ω +
        ∫ s in Iic t, ℓ (b s ω) ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (X t ω) - F (X 0 ω) =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ (Iic T).indicator (fun _ ↦
          V.indicator (fderiv ℝ F) (predictableLeftSample X s ω') (σ i s ω')) s) t ω +
      ∫ s in Iic t,
        (fderiv ℝ F (X s ω) (b s ω) +
          (1 / 2 : ℝ) * ∑ i : ι, fderiv ℝ (fderiv ℝ F) (X s ω) (σ i s ω) (σ i s ω)) ∂nnvolume :=
  ito_formula_contDiffOn_finiteDim_aux hB hc hV hF hX_ad hX_cont hX_mem hσ hb hX
    (Module.finrank ℝ E) (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv

/-- Strongly predictable specialization of `ito_formula_contDiffOn_finiteDim`. -/
theorem ito_formula_contDiffOn_finiteDim_predictable
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω))
    {V : Set E} (hV : IsOpen V) {F : E → ℝ} (hF : ContDiffOn ℝ 2 F V) {T : ℝ≥0}
    {X b : ℝ≥0 → Ω → E} {σ : ι → ℝ≥0 → Ω → E}
    (hX_pred : IsStronglyPredictable ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ X s ω))
    (hX_mem : ∀ᵐ ω ∂P, ∀ t ≤ T, X t ω ∈ V)
    (hσ : ∀ i (ℓ : E →L[ℝ] ℝ), LocallyBrownianIntegrable ℱ P (fun s ω ↦ ℓ (σ i s ω)))
    (hb : ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω) (Iic T) nnvolume)
    (hX : ∀ ℓ : E →L[ℝ] ℝ, ∀ᵐ ω ∂P, ∀ t ≤ T,
      ℓ (X t ω) = ℓ (X 0 ω) + multiLocalItoIntegral hB (fun i s ω' ↦ ℓ (σ i s ω')) t ω +
        ∫ s in Iic t, ℓ (b s ω) ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, F (X t ω) - F (X 0 ω) =
      multiLocalItoIntegral hB
        (fun i s ω' ↦ (Iic T).indicator (fun _ ↦
          V.indicator (fderiv ℝ F) (X s ω') (σ i s ω')) s) t ω +
      ∫ s in Iic t,
        (fderiv ℝ F (X s ω) (b s ω) +
          (1 / 2 : ℝ) * ∑ i : ι, fderiv ℝ (fderiv ℝ F) (X s ω) (σ i s ω) (σ i s ω)) ∂nnvolume := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hX_ad : Adapted ℱ X := fun s ↦ (hX_pred.stronglyAdapted s).measurable
  have hcongr := hB.multiLocalItoIntegral_congr_ae_eq hc
    (fun i ↦ locallyBrownianIntegrable_fderiv_finiteDim_comp_on hV hF hX_ad hX_cont hX_mem
      fun ℓ' ↦ hσ i ℓ')
    (fun i ↦ (locallyBrownianIntegrable_fderiv_finiteDim_comp_on_predictable hV hF hX_pred hX_cont
      hX_mem fun ℓ' ↦ hσ i ℓ').isStronglyPredictable)
    (fun _ _ ↦ hX_cont.mono fun _ hcX ↦ .of_forall fun s ↦ by
      rw [predictableLeftSample_eq_of_continuous hcX s])
  filter_upwards [hB.ito_formula_contDiffOn_finiteDim hc hV hF hX_ad hX_cont hX_mem hσ hb hX,
    hcongr] with ω hito heq t ht
  rw [← heq t]; exact hito t ht

end NormedFormulas

end ProbabilityTheory.IsFilteredIndepPreBrownian

end FiniteDimItoFormulas

/-! ### Section 3: Non-vacuity witness on two-dimensional Wiener space -/

namespace ProbabilityTheory

/-- **Domain-authentic witness on `piGluedWienerProcess (Fin 2)`**: on the canonical
two-dimensional Wiener space `Fin 2 → ℕ → C(unitInterval, ℝ)` equipped with its natural filtration,
for `F(x₀, x₁) = x₀² + x₁²`, `B = piGluedWienerProcess (Fin 2)` satisfies the all-time
multidimensional `C²` Itô identity `(B₀(t))² + (B₁(t))² = ∑ i, ∫₀ᵗ 2 (Bᵢ)⁻ₛ dBᵢ(s) + 2t`. -/
theorem exists_multidim_ito_squared_norm_witness :
    let Ω := Fin 2 → ℕ → C(unitInterval, ℝ)
    let P := piGluedWienerMeasure (Fin 2)
    Nontrivial Ω ∧ ∃ (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
      (hB : IsFilteredIndepPreBrownian ℱ (piGluedWienerProcess (Fin 2)) P),
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        (piGluedWienerProcess (Fin 2) 0 t ω) ^ 2 + (piGluedWienerProcess (Fin 2) 1 t ω) ^ 2 =
          multiLocalItoIntegral hB (fun i s ω' ↦
            2 * predictableLeftSample (piGluedWienerProcess (Fin 2) i) s ω') t ω +
            2 * (t : ℝ) := by
  classical
  let Ω := Fin 2 → ℕ → C(unitInterval, ℝ)
  let P := piGluedWienerMeasure (Fin 2)
  let B := piGluedWienerProcess (Fin 2)
  let ℱ := Filtration.natural (fun u ω (i : Fin 2) ↦ B i u ω) fun u ↦
    (Measurable.of_eval fun i ↦
      (measurable_gluedWienerProcess u).comp (measurable_pi_apply i)).stronglyMeasurable
  have hB : IsFilteredIndepPreBrownian ℱ B P :=
    isFilteredIndepPreBrownian_piGluedWienerProcess (Fin 2)
  refine ⟨inferInstance, ℱ, hB, ?_⟩
  have hc (i : Fin 2) : ∀ᵐ ω ∂P, Continuous (fun t ↦ B i t ω) :=
    (isBrownianVector_piGluedWienerProcess (Fin 2)).ae_continuous i
  have hX_ad (a : Fin 2) : Adapted ℱ (B a) := hB.2.2.1 a
  let σ : Fin 2 → Fin 2 → ℝ≥0 → Ω → ℝ := fun a i _ _ ↦ if a = i then 1 else 0
  have hσ_loc (a i : Fin 2) : LocallyBrownianIntegrable ℱ P (σ a i) :=
    (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P)
      (ξ := fun _ ↦ if a = i then (1 : ℝ) else 0)).mpr stronglyMeasurable_const
  have hb_int (a : Fin 2) (T : ℝ≥0) : ∀ᵐ ω ∂P, IntegrableOn (fun _ ↦ (0 : ℝ)) (Iic T) nnvolume :=
    .of_forall fun _ ↦ integrableOn_zero
  have hB0 (a : Fin 2) : ∀ᵐ ω ∂P, B a 0 ω = 0 := by
    have hlaw := (hB.coord_isFilteredPreBrownianReal a).hasLaw_eval 0
    have hmeas : P {ω | B a 0 ω ≠ 0} = 0 := by
      have hmap := hlaw.map_eq
      rw [gaussianReal_zero_var 0] at hmap
      rw [show {ω | B a 0 ω ≠ 0} = (fun ω ↦ B a 0 ω) ⁻¹' ({(0 : ℝ)}ᶜ) from rfl,
        ← Measure.map_apply ((hX_ad a 0).mono (ℱ.le 0) le_rfl)
          (measurableSet_singleton (0 : ℝ)).compl, hmap]
      simp
    exact ae_iff.mpr hmeas
  have h_decomp (a : Fin 2) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      B a t ω = B a 0 ω + multiLocalItoIntegral hB (σ a) t ω + ∫ _ in Iic t, (0 : ℝ) ∂nnvolume := by
    have h1 := (hB.coord_isFilteredPreBrownianReal a).localItoIntegral_one_indist (hc a)
    have h0 (i : Fin 2) :=
      (hB.coord_isFilteredPreBrownianReal i).localItoIntegral_zero_indist (hc i)
    filter_upwards [hB0 a, h1, ae_all_iff.mpr h0] with ω hz h_one h_zero t
    have hM : multiLocalItoIntegral hB (σ a) t ω = B a t ω := by
      rw [multiLocalItoIntegral_apply, Finset.sum_eq_single a]
      · have hs : σ a a = (1 : ℝ≥0 → Ω → ℝ) := by ext _ _; simp [σ]
        rw [hs]; exact h_one t
      · intro i _ hne
        have hs : σ a i = (0 : ℝ≥0 → Ω → ℝ) := by ext _ _; simp [σ, hne.symm]
        rw [hs]; exact h_zero i t
      · intro hc'; exact absurd (Finset.mem_univ a) hc'
    rw [hz, hM, integral_zero, zero_add, add_zero]
  let F : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 ^ 2 + x 1 ^ 2
  have hF : ContDiff ℝ 2 F :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).contDiff.pow 2).add
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).contDiff.pow 2))
  have hF1 (x v : Fin 2 → ℝ) : fderiv ℝ F x v = 2 * x 0 * v 0 + 2 * x 1 * v 1 := by
    let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
    have hd0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 0 ^ 2) ((2 * x 0) • p0) x := by
      simpa [p0] using (p0.hasFDerivAt (x := x)).pow 2
    have hd1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1 ^ 2) ((2 * x 1) • p1) x := by
      simpa [p1] using (p1.hasFDerivAt (x := x)).pow 2
    have hsum : HasFDerivAt F ((2 * x 0) • p0 + (2 * x 1) • p1) x := hd0.add hd1
    rw [hsum.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, p0, p1, ContinuousLinearMap.proj_apply]
  have hF2 (x v : Fin 2 → ℝ) : fderiv ℝ (fderiv ℝ F) x v v = 2 * v 0 ^ 2 + 2 * v 1 ^ 2 := by
    let L0 : (Fin 2 → ℝ) →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.proj (0 : Fin 2)).smulRight (2 • ContinuousLinearMap.proj (0 : Fin 2))
    let L1 : (Fin 2 → ℝ) →L[ℝ] ((Fin 2 → ℝ) →L[ℝ] ℝ) :=
      (ContinuousLinearMap.proj (1 : Fin 2)).smulRight (2 • ContinuousLinearMap.proj (1 : Fin 2))
    have hfd_eq : fderiv ℝ F = fun y ↦ (L0 + L1) y := by
      ext y v'; simp [hF1, L0, L1]; ring
    rw [hfd_eq, (L0 + L1).hasFDerivAt.fderiv]
    simp [L0, L1]; ring
  have hito := hB.ito_formula_contDiff_pi_all_time hc hF hX_ad hc hσ_loc hb_int h_decomp
  have hH1 (i : Fin 2) : LocallyBrownianIntegrable ℱ P
      (fun s ω' ↦ fderiv ℝ F (fun a ↦ predictableLeftSample (B a) s ω') (fun a ↦ σ a i s ω')) :=
    locallyBrownianIntegrable_fderiv_pi_comp hF hX_ad hc fun a ↦ hσ_loc a i
  have hH2 (i : Fin 2) : LocallyBrownianIntegrable ℱ P
      (fun s ω' ↦ 2 * predictableLeftSample (B i) s ω') := by
    have h2 : LocallyBrownianIntegrable ℱ P (fun _ _ ↦ (2 : ℝ)) :=
      (locallyBrownianIntegrable_const_iff (ℱ := ℱ) (P := P) (ξ := fun _ ↦ (2 : ℝ))).mpr
        stronglyMeasurable_const
    have hmul_b := h2.mul_continuous_predictable
      (isStronglyPredictable_predictableLeftSample (E := ℝ)
        fun s ↦ (hX_ad i s).stronglyMeasurable)
      ((hc i).mono fun _ hcω ↦ hcω.congr fun s ↦
        (predictableLeftSample_eq_of_continuous hcω s).symm)
    have hpred2 : IsStronglyPredictable ℱ (fun s ω' ↦ 2 * predictableLeftSample (B i) s ω') := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact measurable_const.stronglyMeasurable.mul
        (isStronglyPredictable_predictableLeftSample (E := ℝ)
          fun s ↦ (hX_ad i s).stronglyMeasurable)
    exact hmul_b.congr hpred2 (.of_forall fun _ _ ↦ .of_forall fun _ ↦ mul_comm _ _)
  have hcongr := hB.multiLocalItoIntegral_congr_ae_eq hc hH1
    (fun i ↦ (hH2 i).isStronglyPredictable)
    (fun i _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by rw [hF1]; fin_cases i <;> simp [σ])
  filter_upwards [hito, hB0 0, hB0 1, hcongr] with ω hω h00 h01 heq t
  have ht' := hω t
  simp only [F] at ht'; rw [h00, h01] at ht'
  simp only [zero_pow two_ne_zero, add_zero, sub_zero] at ht'
  rw [ht', ← heq t]; congr 1
  have hsum_d : (fun s : ℝ≥0 ↦ fderiv ℝ F (fun a ↦ B a s ω) (fun _ ↦ (0 : ℝ)) +
      (1 / 2 : ℝ) * ∑ i : Fin 2, fderiv ℝ (fderiv ℝ F) (fun a ↦ B a s ω)
        (fun a ↦ σ a i s ω) (fun a ↦ σ a i s ω)) = fun _ ↦ (2 : ℝ) := by
    ext s; rw [hF1, Fin.sum_univ_two, hF2, hF2]; simp [σ]; ring
  rw [setIntegral_congr_fun measurableSet_Iic fun s _ ↦ congrFun hsum_d s,
    setIntegral_const, smul_eq_mul, Measure.real_def, nnvolume_Iic]; simp [mul_comm]

end ProbabilityTheory
end
end
