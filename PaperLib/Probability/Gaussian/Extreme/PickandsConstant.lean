module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Probability.StochasticProcess.TwoSidedFbm

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Process.FiniteDimensionalLaws

/-!
# Finite-Horizon Pickands Expectations, Pickands' Constant, and Exact $\alpha = 2$ Evaluation

This module defines the finite-horizon Pickands functional
$\mathcal{H}_\alpha(S) = \mathbb{E}[\sup_{t \in [0, S]} \exp(\sqrt{2} B_\alpha(t) - t^\alpha)]$ and
Pickands' constant $\mathcal{H}_\alpha = \lim_{S \to \infty} \mathcal{H}_\alpha(S) / S$ canonically
via the Gaussian projective-limit measure on $\mathbb{R}^{\mathbb{R}}$, identifies
$\mathcal{H}_\alpha(S)$ with the pathwise supremum expectation of any almost-surely continuous
two-sided fractional Brownian motion `IsTwoSidedFBM (α / 2) B P`, evaluates $\mathcal{H}_2(S) =
1 + S / \sqrt{\pi}$ and $\mathcal{H}_2 = 1 / \sqrt{\pi} > 0$ unconditionally under standard Lean
axioms, and proves sharpness of the unit variance-compensating drift coefficient in
$\exp(\sqrt{2} B_1(t) - c t)$ ($c < 1$).

## Main declarations

* `ProbabilityTheory.pickandsHorizon`, `ProbabilityTheory.pickandsHorizon_def`,
  `ProbabilityTheory.pickandsHorizon_zero_right`: canonical finite-horizon Pickands expectation
  $\mathcal{H}_\alpha(S)$ for $0 < \alpha \le 2$ and $S \ge 0$, with $\mathcal{H}_\alpha(0) = 1$.
* `ProbabilityTheory.pickandsConst`, `ProbabilityTheory.pickandsConst_def`: Pickands' constant
  $\mathcal{H}_\alpha = \lim_{S \to \infty} \mathcal{H}_\alpha(S) / S$.
* `ProbabilityTheory.integral_sSup_exp_eq_pickandsHorizon`: identification of
  $\int \sup_{t \in [0, S]} \exp(\sqrt{2} B(t) - t^\alpha)\,\mathrm{d}P$ with
  `pickandsHorizon α S` for every `IsTwoSidedFBM (α / 2) B P`.
* `ProbabilityTheory.pickandsHorizon_two`, `ProbabilityTheory.tendsto_pickandsHorizon_two_div`,
  `ProbabilityTheory.pickandsConst_two`, `ProbabilityTheory.pickandsConst_two_pos`: exact
  evaluation $\mathcal{H}_2(S) = 1 + S / \sqrt{\pi}$ ($S \ge 0$) and $\mathcal{H}_2 = 1 / \sqrt{\pi}
  > 0$ under standard Lean axioms.
* `ProbabilityTheory.tendsto_subcritical_pickands_div_atTop`: drift-coefficient sharpness showing
  that for $\alpha = 1$ and any $c < 1$,
  $S^{-1} \mathbb{E}[\sup_{t \in [0, S]} \exp(\sqrt{2} B(t) - c t)] \to +\infty$ as $S \to \infty$.

## References

* Krzysztof Bisewski, Grigori Jasnovidov, *On the speed of convergence of Piterbarg constants*,
  arXiv:2209.13972 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

namespace ProbabilityTheory

section PickandsDef

private def pickandsDenseSet (S : ℝ) : Set ℝ :=
  ({0, S} ∪ Rat.cast '' (Set.univ : Set ℚ)) ∩ Set.Icc 0 S

private lemma countable_pickandsDenseSet (S : ℝ) : (pickandsDenseSet S).Countable := by
  refine ((countable_singleton 0 |>.insert S).union (countable_univ.image Rat.cast)).mono ?_
  have hins : insert S ({0} : Set ℝ) = {0, S} := by ext x; simp [or_comm]
  rw [hins]
  exact Set.inter_subset_left

private lemma zero_mem_pickandsDenseSet {S : ℝ} (hS : 0 ≤ S) :
    (0 : ℝ) ∈ pickandsDenseSet S :=
  ⟨Or.inl (Or.inl rfl), le_rfl, hS⟩

private lemma dense_pickandsDenseSet {S : ℝ} (hS : 0 ≤ S) :
    Set.Icc 0 S ⊆ closure (pickandsDenseSet S) := fun x hx ↦ by
  rcases eq_or_lt_of_le hS with rfl | hS_pos
  · have hx0 : x = 0 := le_antisymm hx.2 hx.1
    subst hx0; exact subset_closure (zero_mem_pickandsDenseSet le_rfl)
  · rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · exact subset_closure (zero_mem_pickandsDenseSet hS)
    · rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
      · exact subset_closure ⟨Or.inl (Or.inr rfl), hS, le_rfl⟩
      · refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
        have hlt : max 0 (x - ε) < min S (x + ε) :=
          max_lt (lt_min hS_pos (hx_pos.trans (lt_add_of_pos_right x hε)))
            (lt_min ((sub_lt_self x hε).trans hx_lt) (by linarith))
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
        refine ⟨(q : ℝ), ⟨Or.inr ⟨q, mem_univ q, rfl⟩,
          (le_max_left _ _).trans hq1.le, hq2.le.trans (min_le_left _ _)⟩, ?_⟩
        have h1 : x - ε < (q : ℝ) := (le_max_right 0 (x - ε)).trans_lt hq1
        have h2 : (q : ℝ) < x + ε := hq2.trans_le (min_le_right S (x + ε))
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩

private lemma sSup_eq_sSup_of_subset_closure {g : ℝ → ℝ} {D A : Set ℝ}
    (hDA : D ⊆ A) (hclos : ∀ x ∈ A, g x ∈ closure (g '' D)) :
    sSup (g '' A) = sSup (g '' D) := by
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · rw [subset_empty_iff.mp hDA]
  · obtain ⟨x₀, hx₀⟩ := hA_ne
    have hD_ne : (g '' D).Nonempty := closure_nonempty_iff.mp ⟨g x₀, hclos x₀ hx₀⟩
    have hbdd_iff : BddAbove (g '' A) ↔ BddAbove (g '' D) := by
      refine ⟨fun h ↦ h.mono (image_mono hDA), fun ⟨M, hM⟩ ↦ ⟨M, ?_⟩⟩
      rintro _ ⟨x, hx, rfl⟩
      exact (isClosed_Iic.closure_subset_iff.mpr fun y hy ↦ hM hy) (hclos x hx)
    by_cases hbdd : BddAbove (g '' A)
    · have hbddD : BddAbove (g '' D) := hbdd_iff.mp hbdd
      refine le_antisymm ?_ (csSup_le_csSup hbdd hD_ne (image_mono hDA))
      refine csSup_le (Set.Nonempty.image g ⟨x₀, hx₀⟩) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (isClosed_Iic.closure_subset_iff.mpr fun y hy ↦ le_csSup hbddD hy) (hclos x hx)
    · rw [Real.sSup_of_not_bddAbove hbdd,
        Real.sSup_of_not_bddAbove (fun h ↦ hbdd (hbdd_iff.mpr h))]

/-- **Finite-horizon Pickands expectation**
$\mathcal{H}_\alpha(S) = \mathbb{E}[\sup_{t \in [0, S]} \exp(\sqrt{2} B_\alpha(t) - t^\alpha)]$ for
$0 < \alpha \le 2$ and $S \ge 0$ (and $0$ outside that parameter domain), defined canonically via
the Gaussian projective-limit measure `gaussianProcessLaw 0 (twoSidedFbmCov (α / 2)) _`. -/
noncomputable def pickandsHorizon (α S : ℝ) : ℝ :=
  if h : 0 < α ∧ α ≤ 2 ∧ 0 ≤ S then
    ∫ ω : ℝ → ℝ,
      sSup ((fun t : ℝ ↦ Real.exp (√2 * ω t - t ^ α)) ''
        (({0, S} ∪ Rat.cast '' (Set.univ : Set ℚ)) ∩ Set.Icc 0 S))
      ∂(gaussianProcessLaw 0 (twoSidedFbmCov (α / 2))
        (isCovarianceKernel_twoSidedFbmCov (by linarith [h.1]) (by linarith [h.2.1])))
  else 0

/-- Definitional expansion of `ProbabilityTheory.pickandsHorizon`. -/
theorem pickandsHorizon_def (α S : ℝ) :
    pickandsHorizon α S =
      if h : 0 < α ∧ α ≤ 2 ∧ 0 ≤ S then
        ∫ ω : ℝ → ℝ,
          sSup ((fun t : ℝ ↦ Real.exp (√2 * ω t - t ^ α)) ''
            (({0, S} ∪ Rat.cast '' (Set.univ : Set ℚ)) ∩ Set.Icc 0 S))
          ∂(gaussianProcessLaw 0 (twoSidedFbmCov (α / 2))
            (isCovarianceKernel_twoSidedFbmCov (by linarith [h.1]) (by linarith [h.2.1])))
      else 0 := rfl

/-- **Pickands' constant** $\mathcal{H}_\alpha = \lim_{S \to \infty} \mathcal{H}_\alpha(S) / S$,
defined via `Filter.limUnder atTop`. -/
noncomputable def pickandsConst (α : ℝ) : ℝ :=
  limUnder atTop (fun S : ℝ ↦ pickandsHorizon α S / S)

/-- Definitional expansion of `ProbabilityTheory.pickandsConst`. -/
theorem pickandsConst_def (α : ℝ) :
    pickandsConst α = limUnder atTop (fun S : ℝ ↦ pickandsHorizon α S / S) := rfl

/-- **Process-independent characterization of `pickandsHorizon`**: for any `0 < α ≤ 2`, `0 ≤ S`,
and any two-sided fractional Brownian motion `IsTwoSidedFBM (α / 2) B P` on `(Ω, P)`,
`∫ ω, sSup ((fun t : ℝ ↦ Real.exp (√2 * B t ω - t ^ α)) '' Set.Icc 0 S) ∂P = pickandsHorizon α S`.
-/
theorem integral_sSup_exp_eq_pickandsHorizon {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ → Ω → ℝ} {α S : ℝ} (hB : IsTwoSidedFBM (α / 2) B P)
    (hα0 : 0 < α) (hα2 : α ≤ 2) (hS : 0 ≤ S) :
    ∫ ω, sSup ((fun t : ℝ ↦ Real.exp (√2 * B t ω - t ^ α)) '' Set.Icc 0 S) ∂P =
      pickandsHorizon α S := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hdom : 0 < α ∧ α ≤ 2 ∧ 0 ≤ S := ⟨hα0, hα2, hS⟩
  rw [pickandsHorizon_def, dite_eq_left hdom]
  let P₀ : Measure (ℝ → ℝ) := gaussianProcessLaw 0 (twoSidedFbmCov (α / 2))
    (isCovarianceKernel_twoSidedFbmCov (by linarith [hdom.1]) (by linarith [hdom.2.1]))
  have hgp₀ : IsGaussianProcess (fun t (ω : ℝ → ℝ) ↦ ω t) P₀ :=
    isGaussianProcess_eval_gaussianProcessLaw 0 (twoSidedFbmCov (α / 2)) _
  have : IsProbabilityMeasure P₀ := hgp₀.isProbabilityMeasure
  let D := pickandsDenseSet S
  have hcnt : Countable D := (countable_pickandsDenseSet S).to_subtype
  have h1_ae : AEMeasurable (fun ω (d : D) ↦ B d.val ω) P :=
    aemeasurable_pi_iff.mpr fun d ↦ hB.aemeasurable d.val
  have h2_ae : AEMeasurable (fun (ω : ℝ → ℝ) (d : D) ↦ ω d.val) P₀ :=
    aemeasurable_pi_iff.mpr fun d ↦ (measurable_pi_apply d.val).aemeasurable
  have hid_D : IdentDistrib (fun ω (d : D) ↦ B d.val ω) (fun (ω : ℝ →
      ℝ) (d : D) ↦ ω d.val) P P₀ := by
    have hlim₁ := isProjectiveLimit_map (X := fun (d : D) ω ↦ B d.val ω) h1_ae
    have hlim₂ := isProjectiveLimit_map (X := fun (d : D) (ω : ℝ → ℝ) ↦ ω d.val) h2_ae
    have hfin : ∀ I : Finset D,
        P.map (fun ω ↦ I.restrict (fun d : D ↦ B d.val ω)) =
          P₀.map (fun (ω : ℝ → ℝ) ↦ I.restrict (fun d : D ↦ ω d.val)) := fun I ↦ by
      classical
      let J : Finset ℝ := I.image Subtype.val
      let φ : (J → ℝ) → (I → ℝ) :=
          fun f i ↦ f ⟨i.val.val, Finset.mem_image_of_mem Subtype.val i.property⟩
      have hφ : Measurable φ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
      have hmapB : P.map (fun ω ↦ J.restrict (B · ω)) = P₀.map (Finset.restrict J) := by
        rw [hB.map_restrict_eq_gaussianProjectiveFamily J, map_restrict_gaussianProcessLaw]
      calc P.map (fun ω ↦ I.restrict (fun d : D ↦ B d.val ω))
          = (P.map (fun ω ↦ J.restrict (B · ω))).map φ :=
            (AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable
              (aemeasurable_pi_iff.mpr fun j ↦ hB.aemeasurable j.val)).symm
        _ = (P₀.map (Finset.restrict J)).map φ := by rw [hmapB]
        _ = P₀.map (fun (ω : ℝ → ℝ) ↦ I.restrict (fun d : D ↦ ω d.val)) :=
            AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable
              (Finset.measurable_restrict J).aemeasurable
    simp_rw [hfin] at hlim₁
    exact ⟨h1_ae, h2_ae, hlim₁.unique hlim₂⟩
  let g : (D → ℝ) → ℝ := fun f ↦
    sSup ((fun d : D ↦ Real.exp (√2 * f d - d.val ^ α)) '' Set.univ)
  have hg : Measurable g := Measurable.sSup countable_univ fun d _ ↦ by fun_prop
  have hid_g : IdentDistrib (fun ω ↦ g (fun d : D ↦ B d.val ω))
      (fun (ω : ℝ → ℝ) ↦ g (fun d : D ↦ ω d.val)) P P₀ := hid_D.comp hg
  have himg_eq : ∀ f : ℝ → ℝ,
      g (fun d : D ↦ f d.val) = sSup ((fun t : ℝ ↦ Real.exp (√2 * f t - t ^ α)) '' D) := fun f ↦ by
    dsimp only [g]; congr 1; ext y; constructor
    · rintro ⟨d, _, rfl⟩; exact ⟨d.val, d.property, rfl⟩
    · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, mem_univ _, rfl⟩
  have hae_Icc : (fun ω ↦ sSup ((fun t : ℝ ↦ Real.exp (√2 * B t ω - t ^ α)) '' Set.Icc 0 S)) =ᵐ[P]
      fun ω ↦ g (fun d : D ↦ B d.val ω) := by
    filter_upwards [hB.ae_continuous] with ω hcont
    rw [show g (fun d : D ↦ B d.val ω) = g (fun d : D ↦ (fun x ↦ B x ω) d.val) from rfl,
      himg_eq (fun x ↦ B x ω)]
    have himg1 : ((fun t : ℝ ↦ Real.exp (√2 * B t ω - t ^ α)) '' Set.Icc 0 S) =
        ((fun t : ℝ ↦ Real.exp (√2 * B t ω - |t| ^ α)) '' Set.Icc 0 S) :=
      Set.image_congr fun t ht ↦ by rw [abs_of_nonneg ht.1]
    have himg2 : ((fun t : ℝ ↦ Real.exp (√2 * B t ω - t ^ α)) '' D) =
        ((fun t : ℝ ↦ Real.exp (√2 * B t ω - |t| ^ α)) '' D) :=
      Set.image_congr fun t ht ↦ by rw [abs_of_nonneg ht.2.1]
    rw [himg1, himg2]
    have hcont_all : Continuous (fun t : ℝ ↦ Real.exp (√2 * B t ω - |t| ^ α)) :=
      Real.continuous_exp.comp ((continuous_const.mul hcont).sub
        (continuous_abs.rpow_const fun _ ↦ Or.inr hα0.le))
    refine sSup_eq_sSup_of_subset_closure Set.inter_subset_right fun x hx ↦ ?_
    exact mem_closure_image hcont_all.continuousAt (dense_pickandsDenseSet hS hx)
  rw [integral_congr_ae hae_Icc]
  exact hid_g.integral_eq.trans (by simp_rw [himg_eq]; rfl)

/-- At horizon `S = 0` and `0 < α ≤ 2`, `pickandsHorizon α 0 = 1`. -/
@[simp]
theorem pickandsHorizon_zero_right {α : ℝ} (hα0 : 0 < α) (hα2 : α ≤ 2) :
    pickandsHorizon α 0 = 1 := by
  obtain ⟨B, hB, _⟩ :=
    exists_continuous_isTwoSidedFBM (H := α / 2) (by linarith) (by linarith)
  have : IsProbabilityMeasure
      (gaussianProcessLaw 0 (twoSidedFbmCov (α / 2))
        (isCovarianceKernel_twoSidedFbmCov (by linarith) (by linarith))) :=
    hB.isProbabilityMeasure
  rw [← integral_sSup_exp_eq_pickandsHorizon hB hα0 hα2 le_rfl]
  have hae : (fun ω ↦ sSup ((fun t : ℝ ↦ Real.exp (√2 * B t ω - t ^ α)) '' Set.Icc 0 0)) =ᵐ[
      gaussianProcessLaw 0 (twoSidedFbmCov (α / 2))
        (isCovarianceKernel_twoSidedFbmCov (by linarith) (by linarith))] fun _ ↦ (1 : ℝ) := by
    filter_upwards [hB.eval_zero_ae_eq_zero (by linarith)] with ω h0
    rw [Set.Icc_self, image_singleton, csSup_singleton, h0, mul_zero,
      Real.zero_rpow hα0.ne', sub_zero, Real.exp_zero]
  rw [integral_congr_ae hae, integral_const, probReal_univ, smul_eq_mul, mul_one]

end PickandsDef

/-! ### Exact Evaluation at $\alpha = 2$ and Drift-Coefficient Sharpness -/

section PickandsTwoAndSharpness

private lemma isTwoSidedFBM_one_linear :
    IsTwoSidedFBM 1 (fun (t : ℝ) (z : ℝ) ↦ t * z) (gaussianReal 0 1) where
  isGaussianProcess := ⟨fun I ↦
    IsGaussian.hasGaussianLaw_id.map_fun
      (ContinuousLinearMap.pi fun i : I ↦ (i.val : ℝ) • ContinuousLinearMap.id ℝ ℝ)⟩
  integral_eval t := by
    rw [integral_const_mul, integral_id_gaussianReal]
    ring
  covariance_eval s t := by
    rw [covariance_const_mul_left, covariance_const_mul_right]
    change s * (t * cov[id, id; gaussianReal 0 1]) = _
    rw [covariance_self measurable_id.aemeasurable, variance_id_gaussianReal, NNReal.coe_one,
      mul_one, twoSidedFbmCov_one]
  ae_continuous := .of_forall fun _ ↦ continuous_id.mul continuous_const

private lemma sSup_exp_quad_linear {S : ℝ} (hS : 0 ≤ S) (z : ℝ) :
    sSup ((fun t : ℝ ↦ Real.exp (√2 * (t * z) - t ^ (2 : ℝ))) '' Set.Icc 0 S) =
      if z ≤ 0 then 1
      else if z ≤ √2 * S then Real.exp (z ^ 2 / 2)
      else Real.exp (√2 * S * z - S ^ 2) := by
  have hcomp : IsCompact (Set.Icc (0 : ℝ) S) := isCompact_Icc
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (√2 * (t * z) - t ^ (2 : ℝ))) := by
    have heq : (fun t : ℝ ↦ Real.exp (√2 * (t * z) - t ^ (2 : ℝ))) =
        fun t : ℝ ↦ Real.exp (√2 * (t * z) - t ^ 2) := by
      ext t; rw [Real.rpow_two]
    rw [heq]; fun_prop
  have hbdd : BddAbove ((fun t : ℝ ↦ Real.exp (√2 * (t * z) - t ^ (2 : ℝ))) '' Set.Icc 0 S) :=
    hcomp.bddAbove_image hcont.continuousOn
  have hne : (Set.Icc (0 : ℝ) S).Nonempty := ⟨0, le_rfl, hS⟩
  have hsq_two : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt zero_le_two
  have hsq2 : (√2) ^ 2 = (2 : ℝ) := Real.sq_sqrt zero_le_two
  split_ifs with hz0 hzS
  · refine le_antisymm (csSup_le (Set.Nonempty.image _ hne) ?_) ?_
    · rintro _ ⟨t, ht, rfl⟩
      dsimp only
      rw [Real.rpow_two, Real.exp_le_one_iff]
      have htz : t * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1 hz0
      have h1 : √2 * (t * z) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 2) htz
      linarith [sq_nonneg t]
    · have h0 : Real.exp (√2 * ((0 : ℝ) * z) - (0 : ℝ) ^ (2 : ℝ)) = 1 := by simp
      exact h0 ▸ le_csSup hbdd ⟨0, ⟨le_rfl, hS⟩, rfl⟩
  · push Not at hz0
    let t₀ : ℝ := z / √2
    have ht₀_mem : t₀ ∈ Set.Icc (0 : ℝ) S :=
      ⟨div_nonneg hz0.le (Real.sqrt_nonneg 2),
       (div_le_iff₀' (Real.sqrt_pos.mpr two_pos)).mpr hzS⟩
    refine le_antisymm (csSup_le (Set.Nonempty.image _ hne) ?_) ?_
    · rintro _ ⟨t, _, rfl⟩
      dsimp only
      rw [Real.rpow_two, Real.exp_le_exp]
      have hmid : 2 * t * (z / √2) = √2 * (t * z) := by
        calc 2 * t * (z / √2) = (√2 * √2) * t * (z / √2) := by rw [hsq_two]
          _ = √2 * (t * (√2 * (z / √2))) := by ring
          _ = √2 * (t * z) := by rw [mul_div_cancel₀ z (Real.sqrt_pos.mpr two_pos).ne']
      have hident : z ^ 2 / 2 - (√2 * (t * z) - t ^ 2) = (t - z / √2) ^ 2 := by
        calc z ^ 2 / 2 - (√2 * (t * z) - t ^ 2)
            = t ^ 2 - 2 * t * (z / √2) + (z / √2) ^ 2 := by rw [hmid, div_pow, hsq2]; ring
          _ = (t - z / √2) ^ 2 := by ring
      linarith [sq_nonneg (t - z / √2)]
    · have heval : Real.exp (√2 * (t₀ * z) - t₀ ^ (2 : ℝ)) = Real.exp (z ^ 2 / 2) := by
        rw [Real.rpow_two]; congr 1
        dsimp [t₀]
        rw [div_pow, hsq2, ← mul_assoc, mul_div_cancel₀ z (Real.sqrt_pos.mpr two_pos).ne']
        ring
      exact heval ▸ le_csSup hbdd ⟨t₀, ht₀_mem, rfl⟩
  · push Not at hz0 hzS
    refine le_antisymm (csSup_le (Set.Nonempty.image _ hne) ?_) ?_
    · rintro _ ⟨t, ht, rfl⟩
      dsimp only
      rw [Real.rpow_two, Real.exp_le_exp]
      have hdiff : (√2 * S * z - S ^ 2) - (√2 * (t * z) - t ^ 2) =
          (S - t) * (√2 * z - (S + t)) := by ring
      have h2S : 2 * S < √2 * z := by
        have hmul := mul_lt_mul_of_pos_left hzS (Real.sqrt_pos.mpr two_pos)
        linarith [show √2 * (√2 * S) = 2 * S by rw [← mul_assoc, hsq_two]]
      have hnn : 0 ≤ (S - t) * (√2 * z - (S + t)) :=
        mul_nonneg (sub_nonneg.mpr ht.2) (by linarith [ht.2, h2S])
      linarith
    · have heval : Real.exp (√2 * (S * z) - S ^ (2 : ℝ)) = Real.exp (√2 * S * z - S ^ 2) := by
        rw [Real.rpow_two]; ring_nf
      exact heval ▸ le_csSup hbdd ⟨S, ⟨hS, le_rfl⟩, rfl⟩

/-- **Exact finite-horizon Pickands expectation at $\alpha = 2$**: for every $S \ge 0$,
$\mathcal{H}_2(S) = 1 + S / \sqrt{\pi}$. -/
theorem pickandsHorizon_two {S : ℝ} (hS : 0 ≤ S) :
    pickandsHorizon 2 S = 1 + S / √Real.pi := by
  have hlin : IsTwoSidedFBM (2 / 2) (fun (t : ℝ) (z : ℝ) ↦ t * z) (gaussianReal 0 1) := by
    norm_num; exact isTwoSidedFBM_one_linear
  have h1 := integral_sSup_exp_eq_pickandsHorizon hlin zero_lt_two le_rfl hS
  rw [← h1]
  simp_rw [sSup_exp_quad_linear hS]
  let g : ℝ → ℝ := fun z ↦
    if z ≤ 0 then 1 else if z ≤ √2 * S then Real.exp (z ^ 2 / 2) else Real.exp (√2 * S * z - S ^ 2)
  change ∫ z, g z ∂(gaussianReal 0 1) = 1 + S / √Real.pi
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [smul_eq_mul]
  let f : ℝ → ℝ := fun z ↦ gaussianPDFReal 0 1 z * g z
  have hpdf_eq : ∀ u : ℝ, gaussianPDFReal 0 1 u =
      (√(2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) := fun u ↦ by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]; ring_nf
  have hf_le0 : EqOn f (gaussianPDFReal 0 1) (Iic 0) := fun z hz ↦ by
    dsimp [f, g]; rw [ite_eq_left (Set.mem_Iic.mp hz), mul_one]
  have hf_mid : EqOn f (fun _ ↦ (√(2 * Real.pi))⁻¹) (Ioc 0 (√2 * S)) := fun z hz ↦ by
    dsimp [f, g]
    rw [ite_eq_right (not_le.mpr hz.1), ite_eq_left hz.2, hpdf_eq z, mul_assoc, ← Real.exp_add,
      show -z ^ 2 / 2 + z ^ 2 / 2 = 0 by ring, Real.exp_zero, mul_one]
  have hf_gt : EqOn f (fun z ↦ gaussianPDFReal 0 1 (z - √2 * S)) (Ioi (√2 * S)) := fun z hz ↦ by
    have hz0 : ¬ z ≤ 0 := not_le.mpr ((mul_nonneg (Real.sqrt_nonneg 2) hS).trans_lt hz)
    dsimp [f, g]
    rw [ite_eq_right hz0, ite_eq_right (not_le.mpr hz), hpdf_eq z, hpdf_eq (z - √2 * S), mul_assoc,
      ← Real.exp_add]
    congr 2
    have hsq2 : (√2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
    ring_nf; rw [hsq2]; ring
  have hint_le0 : IntegrableOn f (Iic 0) :=
    ((integrable_gaussianPDFReal 0 1).integrableOn).congr_fun hf_le0.symm measurableSet_Iic
  have hint_mid : IntegrableOn f (Ioc 0 (√2 * S)) :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).congr_fun hf_mid.symm measurableSet_Ioc
  have hint_gt : IntegrableOn f (Ioi (√2 * S)) := by
    have hsh : Integrable (fun z : ℝ ↦ gaussianPDFReal 0 1 (z - √2 * S)) :=
      (integrable_gaussianPDFReal 0 1).comp_sub_right (√2 * S)
    exact hsh.integrableOn.congr_fun hf_gt.symm measurableSet_Ioi
  have hunion1 : (Set.univ : Set ℝ) = Iic 0 ∪ Ioi 0 := (Iic_union_Ioi).symm
  have hunion2 : Ioi (0 : ℝ) = Ioc 0 (√2 * S) ∪ Ioi (√2 * S) :=
    (Ioc_union_Ioi_eq_Ioi (mul_nonneg (Real.sqrt_nonneg 2) hS)).symm
  have hint_pos : IntegrableOn f (Ioi 0) := by
    rw [hunion2]; exact hint_mid.union hint_gt
  have hsplit_all : ∫ z, f z = (∫ z in Iic 0, f z) +
      ((∫ z in Ioc 0 (√2 * S), f z) + ∫ z in Ioi (√2 * S), f z) := by
    rw [← setIntegral_univ, hunion1,
      setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_le0 hint_pos,
      hunion2, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hint_mid hint_gt]
  have hI2 : ∫ z in Ioc 0 (√2 * S), f z = S / √Real.pi := by
    rw [setIntegral_congr_fun measurableSet_Ioc hf_mid, setIntegral_const, smul_eq_mul,
      Real.volume_real_Ioc_of_le (mul_nonneg (Real.sqrt_nonneg 2) hS), sub_zero,
      Real.sqrt_mul zero_le_two]
    field_simp [(Real.sqrt_pos.mpr two_pos).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hI13 : (∫ z in Iic 0, f z) + ∫ z in Ioi (√2 * S), f z = 1 := by
    rw [setIntegral_congr_fun measurableSet_Iic hf_le0,
      setIntegral_congr_fun measurableSet_Ioi hf_gt]
    have hm_ind : Measurable ((Ioi (0 : ℝ)).indicator (gaussianPDFReal 0 1)) :=
      (by fun_prop : Measurable (gaussianPDFReal 0 1)).indicator measurableSet_Ioi
    have hsh : ∫ z in Ioi (√2 * S), gaussianPDFReal 0 1 (z - √2 * S) =
        ∫ u in Ioi (0 : ℝ), gaussianPDFReal 0 1 u := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      have hind_eq : (Ioi (√2 * S)).indicator (fun z ↦ gaussianPDFReal 0 1 (z - √2 * S)) =
          fun z ↦ (Ioi (0 : ℝ)).indicator (gaussianPDFReal 0 1) (z + -(√2 * S)) := by
        ext z; by_cases hz : z ∈ Ioi (√2 * S)
        · have hz' : z + -(√2 * S) ∈ Ioi (0 : ℝ) := by
            change 0 < z + -(√2 * S); linarith [Set.mem_Ioi.mp hz]
          rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz', sub_eq_add_neg]
        · have hz' : z + -(√2 * S) ∉ Ioi (0 : ℝ) := by
            intro h; exact hz (by change √2 * S < z; linarith [Set.mem_Ioi.mp h])
          rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz']
      rw [hind_eq, ← integral_map (by fun_prop : Measurable fun z : ℝ ↦ z + -(√2 * S)).aemeasurable
        hm_ind.aestronglyMeasurable, map_add_right_eq_self volume (-(√2 * S))]
    rw [hsh, ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      (integrable_gaussianPDFReal 0 1).integrableOn
      (integrable_gaussianPDFReal 0 1).integrableOn, ← hunion1, setIntegral_univ]
    have hone : ∫ z : ℝ, (1 : ℝ) ∂(gaussianReal 0 1) = 1 := by
      rw [integral_const, probReal_univ, smul_eq_mul, mul_one]
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at hone
    simpa [smul_eq_mul] using hone
  rw [hsplit_all, ← add_assoc, add_right_comm, hI13, hI2]

/-- As $S \to \infty$, $\mathcal{H}_2(S) / S \to 1 / \sqrt{\pi}$. -/
theorem tendsto_pickandsHorizon_two_div :
    Tendsto (fun S : ℝ ↦ pickandsHorizon 2 S / S) atTop (𝓝 (1 / √Real.pi)) := by
  have ht : Tendsto (fun S : ℝ ↦ S⁻¹ + 1 / √Real.pi) atTop (𝓝 (0 + 1 / √Real.pi)) :=
    tendsto_inv_atTop_zero.add tendsto_const_nhds
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
  rw [pickandsHorizon_two hS.le]
  field_simp [hS.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- **Exact value of Pickands' constant at $\alpha = 2$**: $\mathcal{H}_2 = 1 / \sqrt{\pi}$. -/
@[simp]
theorem pickandsConst_two : pickandsConst 2 = 1 / √Real.pi :=
  tendsto_pickandsHorizon_two_div.limUnder_eq

/-- Strict positivity $\mathcal{H}_2 > 0$ proved unconditionally under standard Lean axioms. -/
theorem pickandsConst_two_pos : 0 < pickandsConst 2 := by
  rw [pickandsConst_two]; positivity

/-- **Sharpness of the unit variance-compensating drift**: for any standard two-sided Brownian
motion `IsTwoSidedFBM (1 / 2) B P` ($\alpha = 1$) and any subcritical drift coefficient $c < 1$,
$S^{-1} \mathbb{E}[\sup_{t \in [0, S]} \exp(\sqrt{2} B(t) - c t)] \to +\infty$ as $S \to \infty$
(in contrast to the finite limit $\mathcal{H}_1$ at $c = 1$). -/
theorem tendsto_subcritical_pickands_div_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ → Ω → ℝ} (hB : IsTwoSidedFBM (1 / 2) B P) {c : ℝ} (hc : c < 1)
    (hint : ∀ S : ℝ, 0 < S →
      Integrable (fun ω ↦ sSup ((fun t : ℝ ↦ Real.exp (√2 * B t ω - c * t)) '' Set.Icc 0 S)) P) :
    Tendsto (fun S : ℝ ↦
        (∫ ω, sSup ((fun t : ℝ ↦ Real.exp (√2 * B t ω - c * t)) '' Set.Icc 0 S) ∂P) / S)
      atTop atTop := by
  have : IsProbabilityMeasure P := hB.isProbabilityMeasure
  have hgap : 0 < 1 - c := sub_pos.mpr hc
  have hgrowth : Tendsto (fun S : ℝ ↦ Real.exp ((1 - c) * S) / S) atTop atTop := by
    have hcomp := (Real.tendsto_exp_div_pow_atTop 1).comp (tendsto_id.const_mul_atTop hgap)
    have hmul := hcomp.atTop_mul_const hgap
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
    dsimp only [Function.comp_apply, id_eq]; rw [pow_one]
    field_simp [hS.ne', hgap.ne']
  refine tendsto_atTop_mono' atTop ?_ hgrowth
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with S hS
  refine div_le_div_of_nonneg_right ?_ hS.le
  have hlawS : HasLaw (B S) (gaussianReal 0 S.toNNReal) P := by
    simpa [abs_of_pos hS] using hB.hasLaw_eval (by norm_num : (1 / 2 : ℝ) ≠ 0) S
  have hint_end : Integrable (fun ω ↦ Real.exp (√2 * B S ω - c * S)) P := by
    have heq : (fun ω ↦ Real.exp (√2 * B S ω - c * S)) =
        fun ω ↦ Real.exp (-c * S) * Real.exp (√2 * B S ω) := by
      ext ω; rw [← Real.exp_add]; congr 1; ring
    rw [heq]
    exact (hlawS.integrable_fun_comp (integrable_exp_mul_gaussianReal √2)).const_mul _
  have hmean_end : ∫ ω, Real.exp (√2 * B S ω - c * S) ∂P = Real.exp ((1 - c) * S) := by
    have heq : (fun ω ↦ Real.exp (√2 * B S ω - c * S)) =
        fun ω ↦ Real.exp (-c * S) * Real.exp (√2 * B S ω) := by
      ext ω; rw [← Real.exp_add]; congr 1; ring
    rw [heq, integral_const_mul]
    have hmgf : ∫ ω, Real.exp (√2 * B S ω) ∂P = Real.exp (0 * √2 + S.toNNReal * √2 ^ 2 / 2) :=
      mgf_gaussianReal hlawS √2
    rw [hmgf, Real.coe_toNNReal S hS.le, Real.sq_sqrt zero_le_two, ← Real.exp_add]
    congr 1; ring
  rw [← hmean_end]
  refine integral_mono_ae hint_end (hint S hS) ?_
  filter_upwards [hB.ae_continuous] with ω hcont
  have hbdd : BddAbove ((fun t : ℝ ↦ Real.exp (√2 * B t ω - c * t)) '' Set.Icc 0 S) :=
    isCompact_Icc.bddAbove_image
      (Real.continuous_exp.comp ((continuous_const.mul hcont).sub
        (continuous_const.mul continuous_id))).continuousOn
  exact le_csSup hbdd ⟨S, ⟨hS.le, le_rfl⟩, rfl⟩

end PickandsTwoAndSharpness

end ProbabilityTheory
