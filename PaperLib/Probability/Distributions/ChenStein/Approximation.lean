module

public import PaperLib.Probability.Distributions.ChenStein.Basic
public import PaperLib.Probability.Distributions.SizeBias
public import PaperLib.Probability.SteinMethod.ChenStein.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic

import PaperLib.Probability.Distributions.ChenStein.MagicFactor
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Chen–Stein Poisson Approximation, Size-Bias Coupling, and Local Dependency

Applying the Chen–Stein difference equation and the Barbour–Eagleson magic-factor bounds yields
quantitative non-asymptotic Poisson approximation inequalities on `ℕ`, proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Size-bias coupling and leave-one-out Poisson–binomial bounds**: an eventwise total-variation
   inequality for count size-bias couplings `(W, W*)`, the exact leave-one-out Chen–Stein
   expectation identity for `TauCeti.Probability.poissonBinomialMeasure`, and the Barbour–Eagleson
   Poisson–binomial approximation inequalities (`barbourEaglesonFactor r` and `min 1 r⁻¹` forms).
2. **Abstract Chen–Stein total-variation bound, Arratia–Goldstein–Gordon local dependency, and
   Barbour–Hall–Le Cam bounds**: the abstract `tvDist` bound from the Poisson Stein operator,
   the Arratia–Goldstein–Gordon local-dependency theorems for sums of locally dependent indicators,
   and the Barbour–Hall magic-factor and unconditional Le Cam inequalities in both `tvDist` and
   eventwise forms.

## Main results

- `PaperLib.ProbabilityTheory.abs_measureReal_sub_poissonMeasure_le_of_natSizeBias`: eventwise
  total-variation bound for count size-bias couplings `(W, W*)`.
- `PaperLib.ProbabilityTheory.integral_chenSteinOp_poissonBinomialMeasure`: exact leave-one-out
  Chen–Stein expectation identity for Poisson–binomial distributions.
- `PaperLib.ProbabilityTheory.abs_poissonBinomialMeasure_real_sub_poissonMeasure_le_barbourEagleson`
  and `PaperLib.ProbabilityTheory.abs_poissonBinomialMeasure_real_sub_poissonMeasure_le_min`:
  Barbour–Eagleson eventwise total-variation bounds for Poisson–binomial approximation.
- `PaperLib.ProbabilityTheory.tvDist_poissonMeasure_le_of_forall_poissonSteinOp_le`: abstract
  Chen–Stein total-variation bound on `ℕ`.
- `PaperLib.ProbabilityTheory.tvDist_map_sum_indicator_poissonMeasure_le_magic`,
  `PaperLib.ProbabilityTheory.tvDist_map_sum_indicator_poissonMeasure_le`: Arratia–Goldstein–Gordon
  local-dependency theorems (magic-factor and unconditional forms).
- `PaperLib.ProbabilityTheory.tvDist_poissonBinomialMeasure_poissonMeasure_le_magic`,
  `PaperLib.ProbabilityTheory.tvDist_poissonBinomialMeasure_poissonMeasure_le`,
  `PaperLib.ProbabilityTheory.abs_poissonBinomialMeasure_real_sub_poissonMeasure_le_magic`,
  `PaperLib.ProbabilityTheory.abs_poissonBinomialMeasure_real_sub_poissonMeasure_le`:
  Barbour–Hall–Le Cam total-variation and eventwise Poisson–binomial approximation inequalities.

## References

- A. D. Barbour, L. Holst, and S. Janson, *Poisson Approximation*, Oxford University Press, 1992.
  DOI: `10.1093/oso/9780198522355.001.0001`.
- L. H. Y. Chen, *Poisson Approximation for Dependent Trials*, Ann. Probab. 3(3):534–545, 1975.
  DOI: `10.1214/aop/1176996359`.
- A. D. Barbour and G. K. Eagleson, *Poisson approximation for some statistics based on
  exchangeable trials*, Adv. Appl. Probab. 15(3):585–600, 1983.
  DOI: `10.1017/s0001867800021418`.
- A. D. Barbour and P. Hall, *On the rate of Poisson convergence*, Math. Proc. Cambridge Philos.
  Soc. 95(3):473–480, 1984. DOI: `10.1017/s0305004100061806`.
- R. Arratia, L. Goldstein, and L. Gordon, *Two Moments Suffice for Poisson Approximations: The
  Chen–Stein Method*, Ann. Probab. 17(1):9–25, 1989. DOI: `10.1214/aop/1176991491`.
- L. Le Cam, *An approximation theorem for the Poisson binomial distribution*, Pacific J. Math.
  10(4):1181–1197, 1960. DOI: `10.2140/pjm.1960.10.1181`.
- C. Stein, *Approximate Computation of Expectations*, IMS Lecture Notes–Monograph Series 7, 1986.
  DOI: `10.1214/lnms/1215466568`.
- S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory of
  Independence*, Oxford University Press, 2013. DOI: `10.1093/acprof:oso/9780199535255.001.0001`.

## Tags

Chen–Stein method, Poisson approximation, Poisson–binomial distribution, Le Cam theorem,
Barbour–Eagleson magic factor, Barbour–Hall theorem, Arratia–Goldstein–Gordon local dependency,
size-bias coupling, total variation distance
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Nat MeasureTheory ProbabilityTheory unitInterval

namespace PaperLib.ProbabilityTheory

/-! ### Size-bias coupling inequality -/

/-- Size-bias coupling total-variation bound: if `W, W* : Ω → ℕ` are measurable random variables on
a probability space `(Ω, P)` with `r = ∫ ω, (W ω : ℝ) ∂P > 0`, `W*` integrable, and `P.map W* =
natSizeBias (P.map W)`, then for every `A ⊆ ℕ`,
`|P.real (W ⁻¹' A) - (poissonMeasure r.toNNReal).real A| ≤
  (1 - Real.exp (-r)) * ∫ ω, |((W ω + 1 : ℕ) : ℝ) - (W* ω : ℝ)| ∂P`. -/
theorem abs_measureReal_sub_poissonMeasure_le_of_natSizeBias {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {W Wstar : Ω → ℕ}
    (hW : Measurable W) (hWstar : Measurable Wstar)
    (hW_int : Integrable (fun ω ↦ (W ω : ℝ)) P)
    (hWstar_int : Integrable (fun ω ↦ (Wstar ω : ℝ)) P)
    (hr : 0 < ∫ ω, (W ω : ℝ) ∂P)
    (hlaw : P.map Wstar = natSizeBias (P.map W)) (A : Set ℕ) :
    |P.real (W ⁻¹' A) - (poissonMeasure (∫ ω, (W ω : ℝ) ∂P).toNNReal).real A| ≤
      (1 - Real.exp (-(∫ ω, (W ω : ℝ) ∂P))) *
        ∫ ω, |((W ω + 1 : ℕ) : ℝ) - (Wstar ω : ℝ)| ∂P := by
  set rReal : ℝ := ∫ ω, (W ω : ℝ) ∂P
  set r : ℝ≥0 := rReal.toNNReal
  have hr_nn : 0 < r := Real.toNNReal_pos.mpr hr
  have hr_coe : (r : ℝ) = rReal := Real.coe_toNNReal rReal hr.le
  let g : ℕ → ℝ := chenSteinSol r A
  have hg_bdd : ∀ k : ℕ, |g k| ≤ 1 := abs_chenSteinSol_le_one hr_nn A
  have hgW1_meas : Measurable (fun ω ↦ g (W ω + 1)) :=
    (Measurable.of_discrete : Measurable g).comp (hW.add measurable_const)
  have hgW1_int : Integrable (fun ω ↦ g (W ω + 1)) P :=
    (integrable_const (1 : ℝ)).mono' hgW1_meas.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
      simpa only [Real.norm_eq_abs, norm_one] using hg_bdd (W ω + 1))
  have hint_gW1 : Integrable (fun ω ↦ (r : ℝ) * g (W ω + 1)) P := hgW1_int.const_mul (r : ℝ)
  have hgW_meas : Measurable (fun ω ↦ g (W ω)) :=
    (Measurable.of_discrete : Measurable g).comp hW
  have hint_WgW : Integrable (fun ω ↦ (W ω : ℝ) * g (W ω)) P :=
    hW_int.mono' (hW_int.aestronglyMeasurable.mul hgW_meas.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) (hg_bdd (W ω)))
  have hgWstar_meas : Measurable (fun ω ↦ g (Wstar ω)) :=
    (Measurable.of_discrete : Measurable g).comp hWstar
  have hint_gWstar : Integrable (fun ω ↦ g (Wstar ω)) P :=
    (integrable_const (1 : ℝ)).mono' hgWstar_meas.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs, norm_one] using hg_bdd (Wstar ω))
  have hmap_int : Integrable (fun k : ℕ ↦ (k : ℝ)) (P.map W) :=
    (integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hW.aemeasurable).mpr hW_int
  have hmap_mean : ∫ k : ℕ, (k : ℝ) ∂P.map W = rReal :=
    integral_map hW.aemeasurable Measurable.of_discrete.aestronglyMeasurable
  have hsb_ident : ∫ ω, (W ω : ℝ) * g (W ω) ∂P = rReal * ∫ ω, g (Wstar ω) ∂P := by
    have h1 : ∫ ω, g (Wstar ω) ∂P = ∫ k, g k ∂P.map Wstar :=
      (integral_map hWstar.aemeasurable Measurable.of_discrete.aestronglyMeasurable).symm
    have h2 : ∫ ω, (W ω : ℝ) * g (W ω) ∂P = ∫ k, (k : ℝ) * g k ∂P.map W :=
      (integral_map (f := fun k : ℕ ↦ (k : ℝ) * g k) hW.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable).symm
    rw [h1, hlaw, integral_natSizeBias_of_integrable hmap_int g, hmap_mean, ← h2, ← mul_assoc,
      mul_inv_cancel₀ hr.ne', one_mul]
  have hstein_omega (ω : Ω) :
      Set.indicator (W ⁻¹' A) (1 : Ω → ℝ) ω - (poissonMeasure r).real A =
        (r : ℝ) * g (W ω + 1) - (W ω : ℝ) * g (W ω) := by
    have h := (chenSteinOp_chenSteinSol hr_nn A (W ω)).symm
    rw [chenSteinOp_apply] at h
    by_cases hmem : W ω ∈ A <;> simpa [hmem] using h
  have hlhs_eq : P.real (W ⁻¹' A) - (poissonMeasure r).real A =
      rReal * ∫ ω, (g (W ω + 1) - g (Wstar ω)) ∂P := by
    have hint_ind : Integrable (Set.indicator (W ⁻¹' A) (1 : Ω → ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator (hW MeasurableSet.of_discrete)
    calc
      P.real (W ⁻¹' A) - (poissonMeasure r).real A
        = ∫ ω, (Set.indicator (W ⁻¹' A) (1 : Ω → ℝ) ω - (poissonMeasure r).real A) ∂P := by
          rw [integral_sub hint_ind (integrable_const _),
            integral_indicator_one (hW MeasurableSet.of_discrete), integral_const]
          simp only [probReal_univ, one_smul]
      _ = ∫ ω, ((r : ℝ) * g (W ω + 1) - (W ω : ℝ) * g (W ω)) ∂P :=
          integral_congr_ae (ae_of_all _ hstein_omega)
      _ = (r : ℝ) * (∫ ω, g (W ω + 1) ∂P) - ∫ ω, (W ω : ℝ) * g (W ω) ∂P := by
          rw [integral_sub hint_gW1 hint_WgW, integral_const_mul]
      _ = rReal * ∫ ω, (g (W ω + 1) - g (Wstar ω)) ∂P := by
          rw [hsb_ident, hr_coe, ← mul_sub, integral_sub hgW1_int hint_gWstar]
  have hdiff_int : Integrable (fun ω ↦ |((W ω + 1 : ℕ) : ℝ) - (Wstar ω : ℝ)|) P := by
    have hsub : Integrable (fun ω ↦ ((W ω + 1 : ℕ) : ℝ) - (Wstar ω : ℝ)) P := by
      have hw1 : Integrable (fun ω ↦ ((W ω + 1 : ℕ) : ℝ)) P := by
        have hfun : (fun ω ↦ ((W ω + 1 : ℕ) : ℝ)) = fun ω ↦ (W ω : ℝ) + 1 := by
          funext ω; push_cast; rfl
        rw [hfun]
        exact hW_int.add (integrable_const (1 : ℝ))
      exact hw1.sub hWstar_int
    exact hsub.norm
  rw [hlhs_eq, abs_mul, abs_of_pos hr]
  calc
    rReal * |∫ ω, (g (W ω + 1) - g (Wstar ω)) ∂P|
      ≤ rReal * ∫ ω, |g (W ω + 1) - g (Wstar ω)| ∂P :=
        mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hr.le
    _ ≤ rReal * ∫ ω, barbourEaglesonFactor (r : ℝ) * |((W ω + 1 : ℕ) : ℝ) - (Wstar ω : ℝ)| ∂P := by
        refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
          (ae_of_all _ fun _ ↦ abs_nonneg _) (hdiff_int.const_mul _)
          (ae_of_all _ fun ω ↦ abs_chenSteinSol_sub_le hr_nn A (W ω + 1) (Wstar ω))) hr.le
    _ = (1 - Real.exp (-rReal)) * ∫ ω, |((W ω + 1 : ℕ) : ℝ) - (Wstar ω : ℝ)| ∂P := by
        rw [integral_const_mul, ← mul_assoc, ← hr_coe, mul_barbourEaglesonFactor]

/-! ### Leave-one-out Stein identity and Barbour–Eagleson Poisson–binomial bound -/

private lemma integral_shift_poissonBinomialMeasure_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → unitInterval) (i : ι) (g : ℕ → ℝ) :
    ∫ k, g (k + 1) ∂TauCeti.Probability.poissonBinomialMeasure p =
      ∫ k, g (k + 1) ∂TauCeti.Probability.poissonBinomialMeasure (Function.update p i 0) +
        (p i : ℝ) * ∫ k, (g (k + 2) - g (k + 1))
          ∂TauCeti.Probability.poissonBinomialMeasure (Function.update p i 0) := by
  have hp_not_mem {t : Finset ι} (hit : i ∉ t) :
      (TauCeti.Probability.poissonBinomialWeight p t : ℝ) =
        (1 - (p i : ℝ)) *
          (TauCeti.Probability.poissonBinomialWeight (Function.update p i 0) t : ℝ) := by
    have hp1 : (∏ j ∈ t, (Function.update p i 0 j : ℝ)) = ∏ j ∈ t, (p j : ℝ) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hit)]
    have hp2 : (∏ j ∈ tᶜ.erase i, (σ (Function.update p i 0 j) : ℝ)) =
        ∏ j ∈ tᶜ.erase i, (σ (p j) : ℝ) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hmc : i ∈ tᶜ := Finset.mem_compl.mpr hit
    rw [TauCeti.Probability.poissonBinomialWeight_def,
      TauCeti.Probability.poissonBinomialWeight_def]
    simp only [NNReal.coe_mul, NNReal.coe_prod, unitInterval.coe_toNNReal]
    rw [← Finset.mul_prod_erase tᶜ _ hmc, ← Finset.mul_prod_erase tᶜ _ hmc, hp1, hp2,
      Function.update_self]
    simp only [unitInterval.symm_zero, Set.Icc.coe_one, one_mul, unitInterval.coe_symm_eq]
    ring
  have hp_ins {t : Finset ι} (hit : i ∉ t) :
      (TauCeti.Probability.poissonBinomialWeight p (insert i t) : ℝ) =
        (p i : ℝ) *
          (TauCeti.Probability.poissonBinomialWeight (Function.update p i 0) t : ℝ) := by
    have hp1 : (∏ j ∈ t, (Function.update p i 0 j : ℝ)) = ∏ j ∈ t, (p j : ℝ) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hit)]
    have hp2 : (∏ j ∈ tᶜ.erase i, (σ (Function.update p i 0 j) : ℝ)) =
        ∏ j ∈ tᶜ.erase i, (σ (p j) : ℝ) :=
      Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hmc : i ∈ tᶜ := Finset.mem_compl.mpr hit
    have her : (insert i t)ᶜ = tᶜ.erase i := by ext; simp
    rw [TauCeti.Probability.poissonBinomialWeight_def,
      TauCeti.Probability.poissonBinomialWeight_def]
    simp only [NNReal.coe_mul, NNReal.coe_prod, unitInterval.coe_toNNReal]
    rw [Finset.prod_insert hit, her, ← Finset.mul_prod_erase tᶜ _ hmc, hp1, hp2,
      Function.update_self]
    simp only [unitInterval.symm_zero, Set.Icc.coe_one, one_mul]
    ring
  have hp_mem {t : Finset ι} (hit : i ∈ t) :
      TauCeti.Probability.poissonBinomialWeight (Function.update p i 0) t = 0 := by
    by_contra hne
    exact (((TauCeti.Probability.poissonBinomialWeight_ne_zero_iff _ _).mp hne).1 i hit)
      (Function.update_self i 0 p)
  rw [TauCeti.Probability.integral_poissonBinomialMeasure,
    TauCeti.Probability.integral_poissonBinomialMeasure,
    TauCeti.Probability.integral_poissonBinomialMeasure]
  simp only [smul_eq_mul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (i ∈ ·)]
  have hmem_bij : ∑ s ∈ Finset.univ.filter (i ∈ ·),
        (TauCeti.Probability.poissonBinomialWeight p s : ℝ) * g (s.card + 1) =
      ∑ t ∈ Finset.univ.filter (fun t : Finset ι ↦ ¬ i ∈ t),
        (p i : ℝ) * (TauCeti.Probability.poissonBinomialWeight (Function.update p i 0) t : ℝ) *
          g (t.card + 2) :=
    Finset.sum_bij (fun s _ ↦ s.erase i) (fun _ _ ↦ by simp [Finset.mem_erase])
      (fun _ hs₁ _ hs₂ heq ↦ by
        rw [← Finset.insert_erase (Finset.mem_filter.mp hs₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hs₂).2, heq])
      (fun t ht ↦ ⟨insert i t, by simp, Finset.erase_insert (Finset.mem_filter.mp ht).2⟩)
      (fun s hs ↦ by
        have hs' := (Finset.mem_filter.mp hs).2
        have hit : i ∉ s.erase i := Finset.notMem_erase i s
        rw [← hp_ins hit, ← Finset.card_erase_add_one hs', Finset.insert_erase hs'])
  have hnot_eq : ∑ t ∈ Finset.univ.filter (fun t : Finset ι ↦ ¬ i ∈ t),
        (TauCeti.Probability.poissonBinomialWeight p t : ℝ) * g (t.card + 1) =
      ∑ t ∈ Finset.univ.filter (fun t : Finset ι ↦ ¬ i ∈ t),
        (1 - (p i : ℝ)) *
          (TauCeti.Probability.poissonBinomialWeight (Function.update p i 0) t : ℝ) *
          g (t.card + 1) :=
    Finset.sum_congr rfl fun t ht ↦ by rw [hp_not_mem (Finset.mem_filter.mp ht).2]
  rw [hmem_bij, hnot_eq, ← Finset.sum_add_distrib]
  have hrhs_zero (f0 : ℕ → ℝ) : ∑ t : Finset ι,
        (TauCeti.Probability.poissonBinomialWeight (Function.update p i 0) t : ℝ) * f0 t.card =
      ∑ t ∈ Finset.univ.filter (fun t : Finset ι ↦ ¬ i ∈ t),
        (TauCeti.Probability.poissonBinomialWeight (Function.update p i 0) t : ℝ) * f0 t.card := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (i ∈ ·)]
    have hz : ∑ t ∈ Finset.univ.filter (i ∈ ·),
        (TauCeti.Probability.poissonBinomialWeight (Function.update p i 0) t : ℝ) * f0 t.card = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by simp [hp_mem (Finset.mem_filter.mp ht).2]
    rw [hz, zero_add]
  rw [hrhs_zero (fun k ↦ g (k + 1)), hrhs_zero (fun k ↦ g (k + 2) - g (k + 1)), Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t _ ↦ by ring

/-- Exact leave-one-out Chen–Stein expectation identity for Poisson–binomial distributions: for
`r = ∑ i, (p i : ℝ)` and every `g : ℕ → ℝ`,
`∫ k, chenSteinOp r g k ∂poissonBinomialMeasure p =
  ∑ i, (p i : ℝ) ^ 2 * ∫ k, (g (k + 2) - g (k + 1))
    ∂poissonBinomialMeasure (Function.update p i 0)`. -/
theorem integral_chenSteinOp_poissonBinomialMeasure {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → unitInterval) (g : ℕ → ℝ) :
    ∫ k, chenSteinOp (∑ i : ι, (p i : ℝ)) g k ∂TauCeti.Probability.poissonBinomialMeasure p =
      ∑ i : ι, (p i : ℝ) ^ 2 *
        ∫ k, (g (k + 2) - g (k + 1))
          ∂TauCeti.Probability.poissonBinomialMeasure (Function.update p i 0) := by
  rw [TauCeti.Probability.integral_poissonBinomialMeasure]
  simp only [chenSteinOp_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  have h1 : ∑ s : Finset ι, (TauCeti.Probability.poissonBinomialWeight p s : ℝ) *
        ((∑ i : ι, (p i : ℝ)) * g (s.card + 1)) =
      ∑ i : ι, (p i : ℝ) * ∫ k, g (k + 1) ∂TauCeti.Probability.poissonBinomialMeasure p := by
    rw [TauCeti.Probability.integral_poissonBinomialMeasure]
    simp only [smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  have h2 : ∑ s : Finset ι, (TauCeti.Probability.poissonBinomialWeight p s : ℝ) *
        ((s.card : ℝ) * g s.card) =
      ∑ i : ι, (p i : ℝ) * ∫ k, g (k + 1)
        ∂TauCeti.Probability.poissonBinomialMeasure (Function.update p i 0) := by
    have hmul := integral_mul_poissonBinomialMeasure p g
    rw [TauCeti.Probability.integral_poissonBinomialMeasure] at hmul
    simpa only [smul_eq_mul] using hmul
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_shift_poissonBinomialMeasure_update p i g]
  ring

/-- Barbour–Eagleson total-variation bound for Poisson–binomial approximation: for any finite family
`p : ι → unitInterval`, `r = ∑ i, (p i : ℝ) ≥ 0`, and any `A ⊆ ℕ` (including the boundary case
`r = 0`),
`|(poissonBinomialMeasure p).real A - (poissonMeasure r.toNNReal).real A| ≤
  barbourEaglesonFactor r * ∑ i, (p i : ℝ) ^ 2`. -/
theorem abs_poissonBinomialMeasure_real_sub_poissonMeasure_le_barbourEagleson {ι : Type*}
    [Fintype ι] (p : ι → unitInterval) (A : Set ℕ) :
    |(TauCeti.Probability.poissonBinomialMeasure p).real A -
        (poissonMeasure (∑ i : ι, (p i : ℝ)).toNNReal).real A| ≤
      barbourEaglesonFactor (∑ i : ι, (p i : ℝ)) * ∑ i : ι, (p i : ℝ) ^ 2 := by
  classical
  set rReal : ℝ := ∑ i : ι, (p i : ℝ)
  have hr_nonneg : 0 ≤ rReal := Finset.sum_nonneg fun i _ ↦ (p i).property.1
  rcases eq_or_lt_of_le hr_nonneg with hr0 | hr_pos
  · have hp0 : ∀ i : ι, p i = 0 := fun i ↦ by
      have h0 : (p i : ℝ) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ (p j).property.1)).mp hr0.symm i
            (Finset.mem_univ i)
      exact Subtype.ext h0
    have hp_eq : p = 0 := funext hp0
    have hpb0 : TauCeti.Probability.poissonBinomialMeasure (0 : ι → unitInterval) =
        Measure.dirac 0 := by
      refine Measure.ext_of_singleton fun k ↦ ?_
      cases k with
      | zero =>
        rw [TauCeti.Probability.poissonBinomialMeasure_singleton, Finset.powersetCard_zero,
          Finset.sum_singleton]
        simp [TauCeti.Probability.poissonBinomialWeight_def]
      | succ m =>
        rw [TauCeti.Probability.poissonBinomialMeasure_singleton,
          Measure.dirac_apply' _ MeasurableSet.of_discrete,
          Set.indicator_of_notMem (by simp)]
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        obtain ⟨i, hi⟩ := Finset.card_pos.mp
          (by rw [(Finset.mem_powersetCard.mp hs).2]; exact Nat.succ_pos m)
        have hne : TauCeti.Probability.poissonBinomialWeight (0 : ι → unitInterval) s = 0 := by
          by_contra hnz
          exact ((TauCeti.Probability.poissonBinomialWeight_ne_zero_iff _ _).mp hnz).1 i hi rfl
        simp [hne]
    rw [hp_eq, hpb0, ← hr0]
    simp [TauCeti.Probability.poissonMeasure_zero]
  · set r : ℝ≥0 := rReal.toNNReal
    have hr_nn : 0 < r := Real.toNNReal_pos.mpr hr_pos
    have hr_coe : (r : ℝ) = rReal := Real.coe_toNNReal rReal hr_pos.le
    have hlhs : (TauCeti.Probability.poissonBinomialMeasure p).real A - (poissonMeasure r).real A =
        ∫ k, chenSteinOp rReal (chenSteinSol r A) k
          ∂TauCeti.Probability.poissonBinomialMeasure p := by
      have hstein : (fun k : ℕ ↦ chenSteinOp rReal (chenSteinSol r A) k) =
          fun k : ℕ ↦ Set.indicator A (1 : ℕ → ℝ) k - (poissonMeasure r).real A := by
        funext k
        rw [← hr_coe]
        exact chenSteinOp_chenSteinSol hr_nn A k
      have hind_int : Integrable (Set.indicator A (1 : ℕ → ℝ))
          (TauCeti.Probability.poissonBinomialMeasure p) :=
        (integrable_const (1 : ℝ)).indicator MeasurableSet.of_discrete
      rw [hstein, integral_sub hind_int (integrable_const _),
        integral_indicator_one MeasurableSet.of_discrete, integral_const]
      simp only [probReal_univ, one_smul]
    rw [hlhs, integral_chenSteinOp_poissonBinomialMeasure p (chenSteinSol r A)]
    calc
      |∑ i : ι, (p i : ℝ) ^ 2 * ∫ k, (chenSteinSol r A (k + 2) - chenSteinSol r A (k + 1))
          ∂TauCeti.Probability.poissonBinomialMeasure (Function.update p i 0)|
        ≤ ∑ i : ι, |(p i : ℝ) ^ 2 * ∫ k, (chenSteinSol r A (k + 2) - chenSteinSol r A (k + 1))
            ∂TauCeti.Probability.poissonBinomialMeasure (Function.update p i 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, (p i : ℝ) ^ 2 * barbourEaglesonFactor rReal := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          refine abs_integral_le_integral_abs.trans ?_
          have hstep : ∫ k, |chenSteinSol r A (k + 2) - chenSteinSol r A (k + 1)|
                ∂TauCeti.Probability.poissonBinomialMeasure (Function.update p i 0) ≤
              ∫ _, barbourEaglesonFactor rReal
                ∂TauCeti.Probability.poissonBinomialMeasure (Function.update p i 0) := by
            rw [TauCeti.Probability.integral_poissonBinomialMeasure,
              TauCeti.Probability.integral_poissonBinomialMeasure]
            exact Finset.sum_le_sum fun s _ ↦ by
              simp only [smul_eq_mul]
              refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
              rw [← hr_coe]
              exact abs_chenSteinSol_succ_sub_le hr_nn A (s.card + 1)
          simpa only [integral_const, probReal_univ, one_smul] using hstep
      _ = barbourEaglesonFactor rReal * ∑ i : ι, (p i : ℝ) ^ 2 := by
          rw [← Finset.sum_mul, mul_comm]

/-- Explicit `min 1 r⁻¹` corollary of the Barbour–Eagleson Poisson–binomial bound when
`0 < ∑ i, (p i : ℝ)`. -/
theorem abs_poissonBinomialMeasure_real_sub_poissonMeasure_le_min {ι : Type*} [Fintype ι]
    {p : ι → unitInterval} (hp : 0 < ∑ i : ι, (p i : ℝ)) (A : Set ℕ) :
    |(TauCeti.Probability.poissonBinomialMeasure p).real A -
        (poissonMeasure (∑ i : ι, (p i : ℝ)).toNNReal).real A| ≤
      min 1 (∑ i : ι, (p i : ℝ))⁻¹ * ∑ i : ι, (p i : ℝ) ^ 2 :=
  (abs_poissonBinomialMeasure_real_sub_poissonMeasure_le_barbourEagleson p A).trans
    (mul_le_mul_of_nonneg_right (barbourEaglesonFactor_le_min hp)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-! ### Abstract Chen–Stein total-variation bound, local dependency, and Barbour–Hall–Le Cam -/

private lemma integrable_of_bounded {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {g : α → ℝ} (hg_meas : Measurable g) (hg : ∃ B, ∀ x, |g x| ≤ B) :
    Integrable g μ := by
  obtain ⟨B, hB⟩ := hg
  exact Integrable.of_bound hg_meas.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x ↦ by simpa using hB x)

private lemma integrable_indicator_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {A : Set α} (hA : MeasurableSet A) :
    Integrable (A.indicator fun _ ↦ (1 : ℝ)) μ :=
  (integrable_const (1 : ℝ)).indicator hA

private lemma integrable_natCast_mul_of_bounded {μ : Measure ℕ}
    (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ) {g : ℕ → ℝ} (hg : ∃ B, ∀ k, |g k| ≤ B) :
    Integrable (fun k : ℕ ↦ (k : ℝ) * g k) μ := by
  obtain ⟨B, hB⟩ := hg
  refine Integrable.mono' (hint.const_mul |B|) Measurable.of_discrete.aestronglyMeasurable
    (Filter.Eventually.of_forall fun k ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg k), mul_comm]
  exact mul_le_mul_of_nonneg_right ((hB k).trans (le_abs_self B)) (Nat.cast_nonneg k)

private lemma magic_factor_nonneg (r : ℝ≥0) : 0 ≤ (1 - exp (-(r : ℝ))) / (r : ℝ) :=
  div_nonneg (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr r.coe_nonneg)]) r.coe_nonneg

/-- Abstract Chen–Stein total-variation bound (`r ≠ 0`) on probability measures with finite first
moment. -/
theorem tvDist_poissonMeasure_le_of_forall_poissonSteinOp_le {r : ℝ≥0} (hr : r ≠ 0)
    {μ : Measure ℕ} [IsProbabilityMeasure μ] (hint : Integrable (fun k : ℕ ↦ (k : ℝ)) μ)
    {c : ℝ} (hc : ∀ g : ℕ → ℝ, (∀ k, |g k| ≤ min 1 (4 / Real.sqrt (r : ℝ))) →
      (∀ k, |g (k + 1) - g k| ≤ (1 - exp (-(r : ℝ))) / (r : ℝ)) →
      |∫ k, poissonSteinOp r g k ∂μ| ≤ c) :
    tvDist μ (poissonMeasure r) ≤ 2 * c := by
  have hc_nn : 0 ≤ c := (abs_nonneg _).trans (hc (fun _ ↦ 0)
    (fun _ ↦ by simp only [abs_zero, le_inf_iff, zero_le_one, true_and]; positivity)
    (fun _ ↦ by simpa using magic_factor_nonneg r))
  have hevent (A : Set ℕ) : |μ.real A - Po(r).real A| ≤ c := by
    let g := poissonSteinSetSol r A
    have hg_sup := abs_poissonSteinSetSol_le_min hr A
    have hstein := hc g hg_sup (abs_poissonSteinSetSol_succ_sub_le hr A)
    have hint_g1 : Integrable (fun k ↦ (r : ℝ) * g (k + 1)) μ :=
      (integrable_of_bounded .of_discrete ⟨_, fun k ↦ hg_sup (k + 1)⟩).const_mul (r : ℝ)
    have hint_kg : Integrable (fun k : ℕ ↦ (k : ℝ) * g k) μ :=
      integrable_natCast_mul_of_bounded hint ⟨_, hg_sup⟩
    have h1 : ∫ k, poissonSteinOp r g k ∂μ =
        (∫ k, (r : ℝ) * g (k + 1) ∂μ) - ∫ k, (k : ℝ) * g k ∂μ := by
      simp_rw [poissonSteinOp_apply]; exact integral_sub hint_g1 hint_kg
    have h2 : (∫ k, (r : ℝ) * g (k + 1) ∂μ) - (∫ k, (k : ℝ) * g k ∂μ) =
        μ.real A - Po(r).real A := by
      rw [← h1, show (fun k ↦ poissonSteinOp r g k) =
          fun k ↦ A.indicator (fun _ ↦ (1 : ℝ)) k - Po(r).real A from
          funext (poissonSteinOp_poissonSteinSetSol r A),
        integral_sub (integrable_indicator_one .of_discrete) (integrable_const _),
        integral_indicator_const _ MeasurableSet.of_discrete]
      simp [smul_eq_mul, probReal_univ]
    rwa [h1, h2] at hstein
  have hetv : etvDist μ Po(r) ≤ 2 * ENNReal.ofReal c := by
    rw [etvDist_le_two_mul_iff (by simp)]; intro A _
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ A),
      ← ENNReal.ofReal_toReal (measure_ne_top Po(r) A), ← measureReal_def, ← measureReal_def,
      ← ENNReal.ofReal_add measureReal_nonneg hc_nn]
    exact ENNReal.ofReal_le_ofReal (by linarith [(abs_le.mp (hevent A)).2])
  exact (ENNReal.toReal_mono (by finiteness) hetv).trans_eq
    (by simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc_nn])

private lemma integral_indicator_mul_comp_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {E : Set Ω} (hE : MeasurableSet E)
    {Y : Ω → ℕ} (hY : Measurable Y)
    (hind : IndepFun (E.indicator (fun _ ↦ (1 : ℕ))) Y P) (f : ℕ → ℝ) :
    ∫ ω, ((E.indicator (fun _ ↦ (1 : ℕ)) ω : ℕ) : ℝ) * f (Y ω) ∂P =
      P.real E * ∫ ω, f (Y ω) ∂P := by
  have hind' : IndepFun (E.indicator (fun _ ↦ (1 : ℝ))) (fun ω ↦ f (Y ω)) P := by
    have hcomp := hind.comp (measurable_from_nat : Measurable (Nat.cast : ℕ → ℝ))
      (Measurable.of_discrete : Measurable f)
    rwa [show ((Nat.cast : ℕ → ℝ) ∘ E.indicator (fun _ ↦ (1 : ℕ))) = E.indicator (fun _ ↦ (1 : ℝ))
      from funext fun ω ↦ by by_cases hω : ω ∈ E <;> simp [hω]] at hcomp
  have hm := hind'.integral_mul_eq_mul_integral
    (measurable_const.indicator hE).aestronglyMeasurable
    (Measurable.of_discrete.comp hY).aestronglyMeasurable
  simp_rw [show ∀ ω, ((E.indicator (fun _ ↦ (1 : ℕ)) ω : ℕ) : ℝ) = E.indicator (fun _ ↦ (1 : ℝ)) ω
    from fun ω ↦ by by_cases hω : ω ∈ E <;> simp [hω]]
  simpa [Pi.mul_apply, integral_indicator_const _ hE, smul_eq_mul] using hm

private lemma abs_integral_poissonSteinOp_sum_indicator_le
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype ι] [DecidableEq ι] {E : ι → Set Ω} (hE : ∀ i, MeasurableSet (E i))
    {B : ι → Finset ι} (hB : ∀ i, i ∈ B i)
    (hind : ∀ i, IndepFun ((E i).indicator (fun _ ↦ (1 : ℕ)))
      (fun ω ↦ ∑ j ∈ (B i)ᶜ, (E j).indicator (fun _ ↦ (1 : ℕ)) ω) P)
    {g : ℕ → ℝ} {M c : ℝ} (hc : 0 ≤ c) (hg_sup : ∀ k, |g k| ≤ M)
    (hg_diff : ∀ k, |g (k + 1) - g k| ≤ c) :
    let r : ℝ≥0 := ∑ i, Real.toNNReal (P.real (E i))
    let b₁ : ℝ := ∑ i, ∑ j ∈ B i, P.real (E i) * P.real (E j)
    let b₂ : ℝ := ∑ i, ∑ j ∈ (B i).erase i, P.real (E i ∩ E j)
    |∫ ω, poissonSteinOp r g (∑ i, (E i).indicator (fun _ ↦ (1 : ℕ)) ω) ∂P| ≤ c * (b₁ + b₂) := by
  intro r b₁ b₂
  let X : ι → Ω → ℕ := fun i ↦ (E i).indicator (fun _ ↦ (1 : ℕ))
  let W : Ω → ℕ := fun ω ↦ ∑ i, X i ω
  let W_out : ι → Ω → ℕ := fun i ω ↦ ∑ j ∈ (B i)ᶜ, X j ω
  let Z_in : ι → Ω → ℕ := fun i ω ↦ ∑ j ∈ B i, X j ω
  have hX_meas (i : ι) : Measurable (X i) := measurable_const.indicator (hE i)
  have hW_meas : Measurable W := Finset.measurable_sum Finset.univ fun i _ ↦ hX_meas i
  have hW_out_meas (i : ι) : Measurable (W_out i) :=
    Finset.measurable_sum (B i)ᶜ fun j _ ↦ hX_meas j
  have hW_split (i : ι) (ω : Ω) : W ω = W_out i ω + Z_in i ω := by
    dsimp only [W, W_out, Z_in]; rw [add_comm, Finset.sum_add_sum_compl]
  have hr_coe : (r : ℝ) = ∑ i, P.real (E i) := by
    dsimp only [r]; push_cast
    exact Finset.sum_congr rfl fun i _ ↦ Real.coe_toNNReal _ measureReal_nonneg
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hg_sup 0)
  have hlip := abs_sub_le_mul_abs_sub_of_fwdDiff_le hg_diff
  have hint_g_comp {f : Ω → ℕ} (hf : Measurable f) : Integrable (fun ω ↦ g (f ω)) P :=
    integrable_of_bounded (Measurable.of_discrete.comp hf) ⟨M, fun ω ↦ hg_sup (f ω)⟩
  have hint_Xg_comp (i : ι) {f : Ω → ℕ} (hf : Measurable f) :
      Integrable (fun ω ↦ ((X i ω : ℕ) : ℝ) * g (f ω)) P :=
    integrable_of_bounded ((measurable_from_nat.comp (hX_meas i)).mul
      (Measurable.of_discrete.comp hf))
      ⟨M, fun ω ↦ by dsimp only [X]; by_cases hω : ω ∈ E i <;> simp [hω, hg_sup (f ω), hM_nn]⟩
  have hexp_eq : ∫ ω, poissonSteinOp r g (W ω) ∂P =
      ∑ i, (∫ ω, P.real (E i) * (g (W ω + 1) - g (W_out i ω + 1)) ∂P -
        ∫ ω, ((X i ω : ℕ) : ℝ) * (g (W ω) - g (W_out i ω + 1)) ∂P) := by
    simp_rw [show ∀ ω, poissonSteinOp r g (W ω) =
      (∑ i, P.real (E i) * g (W ω + 1)) - ∑ i, ((X i ω : ℕ) : ℝ) * g (W ω) from fun ω ↦ by
        rw [poissonSteinOp_apply, hr_coe, Finset.sum_mul]; congr 1
        dsimp only [W]; rw [Nat.cast_sum, Finset.sum_mul]]
    rw [integral_sub
        (integrable_finsetSum Finset.univ fun i _ ↦ (hint_g_comp (hW_meas.add_const 1)).const_mul _)
        (integrable_finsetSum Finset.univ fun i _ ↦ hint_Xg_comp i hW_meas),
      integral_finsetSum Finset.univ (fun i _ ↦ (hint_g_comp (hW_meas.add_const 1)).const_mul _),
      integral_finsetSum Finset.univ (fun i _ ↦ hint_Xg_comp i hW_meas), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hind_i := integral_indicator_mul_comp_of_indepFun (hE i) (hW_out_meas i) (hind i)
      (fun k ↦ g (k + 1))
    have h1 : ∫ ω, P.real (E i) * (g (W ω + 1) - g (W_out i ω + 1)) ∂P =
        ∫ ω, P.real (E i) * g (W ω + 1) ∂P - P.real (E i) * ∫ ω, g (W_out i ω + 1) ∂P := by
      simp_rw [mul_sub]
      rw [integral_sub ((hint_g_comp (hW_meas.add_const 1)).const_mul _)
          ((hint_g_comp ((hW_out_meas i).add_const 1)).const_mul _),
        integral_const_mul (P.real (E i)) (fun ω ↦ g (W_out i ω + 1))]
    have h2 : ∫ ω, ((X i ω : ℕ) : ℝ) * (g (W ω) - g (W_out i ω + 1)) ∂P =
        ∫ ω, ((X i ω : ℕ) : ℝ) * g (W ω) ∂P - P.real (E i) * ∫ ω, g (W_out i ω + 1) ∂P := by
      simp_rw [mul_sub]
      rw [integral_sub (hint_Xg_comp i hW_meas) (hint_Xg_comp i ((hW_out_meas i).add_const 1)),
        hind_i]
    linarith
  change |∫ ω, poissonSteinOp r g (W ω) ∂P| ≤ c * (b₁ + b₂)
  rw [hexp_eq]
  have hterm_bound (i : ι) :
      |∫ ω, P.real (E i) * (g (W ω + 1) - g (W_out i ω + 1)) ∂P -
          ∫ ω, ((X i ω : ℕ) : ℝ) * (g (W ω) - g (W_out i ω + 1)) ∂P| ≤
        c * (∑ j ∈ B i, P.real (E i) * P.real (E j) +
          ∑ j ∈ (B i).erase i, P.real (E i ∩ E j)) := by
    have hb1_i : |∫ ω, P.real (E i) * (g (W ω + 1) - g (W_out i ω + 1)) ∂P| ≤
        c * ∑ j ∈ B i, P.real (E i) * P.real (E j) := by
      rw [integral_const_mul, abs_mul, abs_of_nonneg measureReal_nonneg]
      have hint_Z : ∀ j ∈ B i, Integrable (fun ω ↦ ((X j ω : ℕ) : ℝ)) P := fun j _ ↦
        integrable_of_bounded (measurable_from_nat.comp (hX_meas j)) ⟨1, fun ω ↦ by
          dsimp only [X]; by_cases hω : ω ∈ E j <;> simp [hω]⟩
      have hZ_bound (ω : Ω) : |g (W ω + 1) - g (W_out i ω + 1)| ≤
          c * ∑ j ∈ B i, ((X j ω : ℕ) : ℝ) := by
        refine (hlip (W ω + 1) (W_out i ω + 1)).trans_eq ?_
        rw [hW_split i ω]; push_cast
        rw [show (W_out i ω : ℝ) + (Z_in i ω : ℝ) + 1 - ((W_out i ω : ℝ) + 1) = (Z_in i ω : ℝ)
          by ring, abs_of_nonneg (Nat.cast_nonneg _)]; dsimp only [Z_in]; rw [Nat.cast_sum]
      have hexp_le : |∫ ω, (g (W ω + 1) - g (W_out i ω + 1)) ∂P| ≤ c * ∑ j ∈ B i, P.real (E j) := by
        refine abs_integral_le_integral_abs.trans <|
          (integral_mono ((hint_g_comp (hW_meas.add_const 1)).sub
            (hint_g_comp ((hW_out_meas i).add_const 1))).abs
            ((integrable_finsetSum (B i) hint_Z).const_mul c) hZ_bound).trans_eq ?_
        rw [integral_const_mul, integral_finsetSum (B i) hint_Z]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show (fun ω ↦ ((X j ω : ℕ) : ℝ)) = (E j).indicator (fun _ ↦ (1 : ℝ)) from funext
          fun ω ↦ by dsimp only [X]; by_cases hω : ω ∈ E j <;> simp [hω],
          integral_indicator_const _ (hE j), smul_eq_mul, mul_one]
      exact (mul_le_mul_of_nonneg_left hexp_le measureReal_nonneg).trans_eq
        (by rw [← mul_assoc, mul_comm (P.real (E i)), mul_assoc, Finset.mul_sum])
    have hb2_i : |∫ ω, ((X i ω : ℕ) : ℝ) * (g (W ω) - g (W_out i ω + 1)) ∂P| ≤
        c * ∑ j ∈ (B i).erase i, P.real (E i ∩ E j) := by
      have hint_lhs :
          Integrable (fun ω ↦ |((X i ω : ℕ) : ℝ) * (g (W ω) - g (W_out i ω + 1))|) P := by
        convert ((hint_Xg_comp i hW_meas).sub (hint_Xg_comp i ((hW_out_meas i).add_const 1))).abs
          using 1; ext ω; simp [mul_sub]
      have hint_inter : ∀ j ∈ (B i).erase i,
          Integrable (fun ω ↦ (E i ∩ E j).indicator (fun _ ↦ (1 : ℝ)) ω) P := fun j _ ↦
        integrable_indicator_one ((hE i).inter (hE j))
      have hpt_b2 (ω : Ω) : |((X i ω : ℕ) : ℝ) * (g (W ω) - g (W_out i ω + 1))| ≤
          c * ∑ j ∈ (B i).erase i, (E i ∩ E j).indicator (fun _ ↦ (1 : ℝ)) ω := by
        by_cases hω : ω ∈ E i
        · have hXi : X i ω = 1 := Set.indicator_of_mem hω _
          have hW_eq : W ω = (W_out i ω + 1) + ∑ j ∈ (B i).erase i, X j ω := by
            rw [hW_split i ω]; dsimp only [Z_in]
            rw [← Finset.add_sum_erase (B i) (fun j ↦ X j ω) (hB i), hXi]; omega
          rw [hXi, Nat.cast_one, one_mul]
          refine (hlip (W ω) (W_out i ω + 1)).trans_eq ?_
          rw [hW_eq]; push_cast
          rw [add_sub_cancel_left, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp only [X]; by_cases hj : ω ∈ E j <;> simp [hω, hj]
        · rw [show X i ω = 0 from Set.indicator_of_notMem hω _, Nat.cast_zero, zero_mul, abs_zero]
          exact mul_nonneg hc (Finset.sum_nonneg fun j _ ↦ by
            by_cases hj : ω ∈ E i ∩ E j <;> simp [hj])
      refine abs_integral_le_integral_abs.trans <|
        (integral_mono hint_lhs
          ((integrable_finsetSum ((B i).erase i) hint_inter).const_mul c) hpt_b2).trans_eq ?_
      rw [integral_const_mul, integral_finsetSum ((B i).erase i) hint_inter]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_indicator_const _ ((hE i).inter (hE j)), smul_eq_mul, mul_one]
    linarith [abs_sub (∫ ω, P.real (E i) * (g (W ω + 1) - g (W_out i ω + 1)) ∂P)
      (∫ ω, ((X i ω : ℕ) : ℝ) * (g (W ω) - g (W_out i ω + 1)) ∂P)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ hterm_bound i).trans_eq
      (by rw [← Finset.mul_sum, Finset.sum_add_distrib]))

/-- **Arratia–Goldstein–Gordon local dependency theorem** (magic-factor form for positive total
rate `r ≠ 0`). -/
theorem tvDist_map_sum_indicator_poissonMeasure_le_magic
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype ι] [DecidableEq ι]
    {E : ι → Set Ω} (hE : ∀ i, MeasurableSet (E i))
    {B : ι → Finset ι} (hB : ∀ i, i ∈ B i)
    (hind : ∀ i, IndepFun ((E i).indicator (fun _ ↦ (1 : ℕ)))
      (fun ω ↦ ∑ j ∈ (B i)ᶜ, (E j).indicator (fun _ ↦ (1 : ℕ)) ω) P)
    (hr : (∑ i, (⟨P.real (E i), measureReal_nonneg⟩ : ℝ≥0)) ≠ 0) :
    let r : ℝ≥0 := ∑ i, ⟨P.real (E i), measureReal_nonneg⟩
    let b₁ : ℝ := ∑ i, ∑ j ∈ B i, P.real (E i) * P.real (E j)
    let b₂ : ℝ := ∑ i, ∑ j ∈ (B i).erase i, P.real (E i ∩ E j)
    tvDist (P.map (fun ω ↦ ∑ i, (E i).indicator (fun _ ↦ (1 : ℕ)) ω)) (poissonMeasure r) ≤
      (2 * (1 - exp (-(r : ℝ))) / (r : ℝ)) * (b₁ + b₂) := by
  intro r b₁ b₂
  let W : Ω → ℕ := fun ω ↦ ∑ i, (E i).indicator (fun _ ↦ (1 : ℕ)) ω
  have hW_meas : Measurable W :=
    Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.indicator (hE i)
  let μ : Measure ℕ := P.map W
  have _ : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hW_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hint_μ : Integrable (fun k : ℕ ↦ (k : ℝ)) μ := by
    rw [integrable_map_measure (by fun_prop) hW_meas.aemeasurable]
    refine integrable_of_bounded (measurable_from_nat.comp hW_meas) ⟨Fintype.card ι, fun ω ↦ ?_⟩
    simp only [Function.comp_apply, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (W ω))]
    exact_mod_cast (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      by by_cases hω : ω ∈ E i <;> simp [hω] : W ω ≤ ∑ _i : ι, 1).trans_eq (by simp)
  suffices hmain : tvDist μ Po(r) ≤ 2 * (((1 - exp (-(r : ℝ))) / (r : ℝ)) * (b₁ + b₂)) from
    hmain.trans_eq (by ring)
  refine tvDist_poissonMeasure_le_of_forall_poissonSteinOp_le hr hint_μ fun g hg_sup hg_diff ↦ ?_
  change |∫ k, poissonSteinOp r g k ∂μ| ≤ ((1 - exp (-(r : ℝ))) / (r : ℝ)) * (b₁ + b₂)
  rw [integral_map hW_meas.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  have hr_nn : (∑ i, Real.toNNReal (P.real (E i))) = r :=
    Finset.sum_congr rfl fun i _ ↦ by ext; exact Real.coe_toNNReal _ measureReal_nonneg
  simpa only [hr_nn] using abs_integral_poissonSteinOp_sum_indicator_le hE hB hind
    (magic_factor_nonneg r) hg_sup hg_diff

/-- **Arratia–Goldstein–Gordon local dependency theorem** (unconditional form for all `r ≥ 0`). -/
theorem tvDist_map_sum_indicator_poissonMeasure_le
    {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [Fintype ι] [DecidableEq ι]
    {E : ι → Set Ω} (hE : ∀ i, MeasurableSet (E i))
    {B : ι → Finset ι} (hB : ∀ i, i ∈ B i)
    (hind : ∀ i, IndepFun ((E i).indicator (fun _ ↦ (1 : ℕ)))
      (fun ω ↦ ∑ j ∈ (B i)ᶜ, (E j).indicator (fun _ ↦ (1 : ℕ)) ω) P) :
    let r : ℝ≥0 := ∑ i, ⟨P.real (E i), measureReal_nonneg⟩
    let b₁ : ℝ := ∑ i, ∑ j ∈ B i, P.real (E i) * P.real (E j)
    let b₂ : ℝ := ∑ i, ∑ j ∈ (B i).erase i, P.real (E i ∩ E j)
    tvDist (P.map (fun ω ↦ ∑ i, (E i).indicator (fun _ ↦ (1 : ℕ)) ω)) (poissonMeasure r) ≤
      2 * (b₁ + b₂) := by
  intro r b₁ b₂
  have hb_nn : 0 ≤ b₁ + b₂ := add_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg measureReal_nonneg measureReal_nonneg)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
  by_cases hr : r = 0
  · have hae_i (i : ι) : ∀ᵐ ω ∂P, (E i).indicator (fun _ ↦ (1 : ℕ)) ω = 0 := by
      have hi_nn : (⟨P.real (E i), measureReal_nonneg⟩ : ℝ≥0) = 0 :=
        (Finset.sum_eq_zero_iff.mp hr) i (Finset.mem_univ i)
      have hp0 : P (E i) = 0 := (measureReal_eq_zero_iff (h := measure_ne_top P (E i))).mp
        (congrArg (↑· : ℝ≥0 → ℝ) hi_nn)
      have hnull : ∀ᵐ ω ∂P, ω ∉ E i := by rw [ae_iff]; simpa [Classical.not_not] using hp0
      filter_upwards [hnull] with ω hω using Set.indicator_of_notMem hω _
    have hae_sum : (fun ω ↦ ∑ i, (E i).indicator (fun _ ↦ (1 : ℕ)) ω) =ᵐ[P] fun _ ↦ 0 := by
      filter_upwards [ae_all_iff.mpr hae_i] with ω hω using Finset.sum_eq_zero fun i _ ↦ hω i
    rw [Measure.map_congr hae_sum, Measure.map_const, measure_univ, one_smul, hr,
      TauCeti.Probability.poissonMeasure_zero, tvDist_dirac_left]
    simp only [mem_singleton_iff, Measure.dirac_real_apply_of_mem, sub_self, mul_zero,
      Nat.ofNat_pos, mul_nonneg_iff_of_pos_left, ge_iff_le]
    positivity
  · refine (tvDist_map_sum_indicator_poissonMeasure_le_magic hE hB hind hr).trans
      (mul_le_mul_of_nonneg_right ?_ hb_nn)
    have h1 := (one_sub_exp_neg_div_le_min hr).trans (min_le_left _ _)
    calc 2 * (1 - exp (-(r : ℝ))) / (r : ℝ)
      _ = 2 * ((1 - exp (-(r : ℝ))) / (r : ℝ)) := by ring
      _ ≤ 2 * 1 := mul_le_mul_of_nonneg_left h1 zero_le_two
      _ = 2 := mul_one 2

universe u in
private lemma poissonBinomial_bernoulli_realization {ι : Type u} [Fintype ι] [DecidableEq ι]
    (p : ι → unitInterval) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (E : ι → Set Ω),
      (∀ i, MeasurableSet (E i)) ∧
      (∑ i, (⟨P.real (E i), measureReal_nonneg⟩ : ℝ≥0)) = (∑ i, unitInterval.toNNReal (p i)) ∧
      ((∑ i, ∑ j ∈ ({i} : Finset ι), P.real (E i) * P.real (E j)) +
        ∑ i, ∑ j ∈ ({i} : Finset ι).erase i, P.real (E i ∩ E j)) = (∑ i, (p i : ℝ) ^ 2) ∧
      (∀ i, IndepFun ((E i).indicator (fun _ ↦ (1 : ℕ)))
        (fun ω ↦ ∑ j ∈ ({i} : Finset ι)ᶜ, (E j).indicator (fun _ ↦ (1 : ℕ)) ω) P) ∧
      P.map (fun ω ↦ ∑ i, (E i).indicator (fun _ ↦ (1 : ℕ)) ω) =
        TauCeti.Probability.poissonBinomialMeasure p := by
  let P : Measure (ι → ℕ) := Measure.pi fun i : ι ↦ Ber((1 : ℕ), 0, p i)
  let E : ι → Set (ι → ℕ) := fun i ↦ {x | x i = 1}
  let X : ι → (ι → ℕ) → ℕ := fun i ↦ (E i).indicator (fun _ ↦ (1 : ℕ))
  have hE_meas (i : ι) : MeasurableSet (E i) := measurable_pi_apply i (measurableSet_singleton 1)
  have hprob_E (i : ι) : P.real (E i) = (p i : ℝ) := by
    have hm : MeasurableSet ({1} : Set ℕ) := measurableSet_singleton 1
    change P.real (Function.eval i ⁻¹' ({1} : Set ℕ)) = (p i : ℝ)
    rw [measureReal_def, ← Measure.map_apply (measurable_pi_apply i) hm,
      (measurePreserving_eval (fun j : ι ↦ Ber((1 : ℕ), 0, p j)) i).map_eq,
      bernoulliMeasure_apply_of_mem_of_notMem (p i) hm rfl (by simp)]
    simp
  have hind_X : iIndepFun X P := by
    rw [show X = fun i x ↦ ({1} : Set ℕ).indicator (fun _ ↦ (1 : ℕ)) (x i) from
      funext₂ fun i x ↦ by by_cases hx : x i = 1 <;> simp [X, E, hx]]
    exact (iIndepFun_pi (X := fun _ ↦ (id : ℕ → ℕ)) fun _ ↦ aemeasurable_id).comp
      (fun _ ↦ ({1} : Set ℕ).indicator (fun _ ↦ (1 : ℕ))) fun _ ↦ .of_discrete
  refine ⟨ι → ℕ, inferInstance, P, inferInstance, E, hE_meas,
    Finset.sum_congr rfl fun i _ ↦ by ext; simp [hprob_E i], ?_, fun i ↦ ?_, ?_⟩
  · simp [hprob_E, sq]
  · have hsum := (hind_X.indepFun_finsetSum_of_notMem
      (fun j ↦ measurable_const.indicator (hE_meas j)) (s := ({i} : Finset ι)ᶜ) (i := i)
      (by simp)).symm
    rwa [show (∑ j ∈ ({i} : Finset ι)ᶜ, X j) = fun ω ↦ ∑ j ∈ ({i} : Finset ι)ᶜ, X j ω from
      funext fun ω ↦ by simp] at hsum
  · refine (hind_X.hasLaw_sum_poissonBinomialMeasure fun i ↦ ?_).map_eq
    rw [show X i = (({1} : Set ℕ).indicator (fun _ ↦ (1 : ℕ))) ∘ (fun x : ι → ℕ ↦ x i) from
      funext fun x ↦ by by_cases hx : x i = 1 <;> simp [X, E, hx]]
    simpa [map_bernoulliMeasure] using (hasLaw_map (Measurable.of_discrete :
      Measurable (({1} : Set ℕ).indicator (fun _ ↦ (1 : ℕ)))).aemeasurable).comp
        (measurePreserving_eval (fun j : ι ↦ Ber((1 : ℕ), 0, p j)) i).hasLaw

/-- **Barbour–Hall refinement of Le Cam's theorem** (total variation, positive rate `r ≠ 0`). -/
theorem tvDist_poissonBinomialMeasure_poissonMeasure_le_magic {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) (hr : (∑ i, unitInterval.toNNReal (p i)) ≠ 0) :
    let r : ℝ≥0 := ∑ i, unitInterval.toNNReal (p i)
    tvDist (TauCeti.Probability.poissonBinomialMeasure p) (poissonMeasure r) ≤
      (2 * (1 - exp (-(r : ℝ))) / (r : ℝ)) * ∑ i, (p i : ℝ) ^ 2 := by
  classical
  intro r
  obtain ⟨Ω, _, P, _, E, hE_meas, hr_eq, hb_eq, hind_local, hmap_pb⟩ :=
    poissonBinomial_bernoulli_realization p
  have hagg := tvDist_map_sum_indicator_poissonMeasure_le_magic hE_meas
    (B := fun i ↦ {i}) (fun i ↦ Finset.mem_singleton_self i) hind_local (hr_eq.symm ▸ hr)
  exact (hmap_pb ▸ hr_eq ▸ hagg).trans_eq (congrArg _ hb_eq)

/-- **Barbour–Hall–Le Cam inequality** (unconditional total-variation form). -/
theorem tvDist_poissonBinomialMeasure_poissonMeasure_le {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) :
    let r : ℝ≥0 := ∑ i, unitInterval.toNNReal (p i)
    tvDist (TauCeti.Probability.poissonBinomialMeasure p) (poissonMeasure r) ≤
      2 * ∑ i, (p i : ℝ) ^ 2 := by
  classical
  intro r
  obtain ⟨Ω, _, P, _, E, hE_meas, hr_eq, hb_eq, hind_local, hmap_pb⟩ :=
    poissonBinomial_bernoulli_realization p
  have hagg := tvDist_map_sum_indicator_poissonMeasure_le hE_meas
    (B := fun i ↦ {i}) (fun i ↦ Finset.mem_singleton_self i) hind_local
  exact (hmap_pb ▸ hr_eq ▸ hagg).trans_eq (congrArg _ hb_eq)

private lemma two_mul_abs_measureReal_sub_le_tvDist {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set α} (hA : MeasurableSet A) :
    2 * |μ.real A - ν.real A| ≤ tvDist μ ν := by
  have htv : etvDist μ ν ≤ 2 * ENNReal.ofReal (tvDist μ ν / 2) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two, mul_div_cancel₀ _ two_ne_zero,
      tvDist, ENNReal.ofReal_toReal (etvDist_ne_top μ ν)]
  have hle := (etvDist_le_two_mul_iff (μ := μ) (ν := ν) (by simp)).mp htv
  have hbound {S : Set α} (hS : MeasurableSet S) : μ.real S ≤ ν.real S + tvDist μ ν / 2 := by
    have htr := ENNReal.toReal_mono (by finiteness) (hle S hS)
    rwa [ENNReal.toReal_add (measure_ne_top ν S) (by finiteness),
      ENNReal.toReal_ofReal (div_nonneg tvDist_nonneg zero_le_two)] at htr
  have hu (ρ : Measure α) [IsProbabilityMeasure ρ] : ρ.real A + ρ.real Aᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hA.compl, union_compl_self, probReal_univ]
  linarith [abs_le.mpr (⟨by linarith [hbound hA.compl, hu μ, hu ν], by linarith [hbound hA]⟩ :
    -(tvDist μ ν / 2) ≤ μ.real A - ν.real A ∧ μ.real A - ν.real A ≤ tvDist μ ν / 2)]

/-- Eventwise Barbour–Hall bound (`r ≠ 0`) for `poissonBinomialMeasure p`. -/
theorem abs_poissonBinomialMeasure_real_sub_poissonMeasure_le_magic {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) (hr : (∑ i, unitInterval.toNNReal (p i)) ≠ 0) (A : Set ℕ) :
    let r : ℝ≥0 := ∑ i, unitInterval.toNNReal (p i)
    |(TauCeti.Probability.poissonBinomialMeasure p).real A - (poissonMeasure r).real A| ≤
      ((1 - exp (-(r : ℝ))) / (r : ℝ)) * ∑ i, (p i : ℝ) ^ 2 := by
  intro r
  have h2 := two_mul_abs_measureReal_sub_le_tvDist
    (μ := TauCeti.Probability.poissonBinomialMeasure p) (ν := Po(r)) (A := A)
    MeasurableSet.of_discrete
  have htv : tvDist (TauCeti.Probability.poissonBinomialMeasure p) Po(r) ≤
      (2 * (1 - exp (-(r : ℝ))) / (r : ℝ)) * ∑ i, (p i : ℝ) ^ 2 :=
    tvDist_poissonBinomialMeasure_poissonMeasure_le_magic p hr
  linarith [show (2 * (1 - exp (-(r : ℝ))) / (r : ℝ)) * ∑ i, (p i : ℝ) ^ 2 =
    2 * (((1 - exp (-(r : ℝ))) / (r : ℝ)) * ∑ i, (p i : ℝ) ^ 2) by ring]

/-- Eventwise Le Cam inequality (unconditional) for `poissonBinomialMeasure p`. -/
theorem abs_poissonBinomialMeasure_real_sub_poissonMeasure_le {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) (A : Set ℕ) :
    let r : ℝ≥0 := ∑ i, unitInterval.toNNReal (p i)
    |(TauCeti.Probability.poissonBinomialMeasure p).real A - (poissonMeasure r).real A| ≤
      ∑ i, (p i : ℝ) ^ 2 := by
  intro r
  have h2 := two_mul_abs_measureReal_sub_le_tvDist
    (μ := TauCeti.Probability.poissonBinomialMeasure p) (ν := Po(r)) (A := A)
    MeasurableSet.of_discrete
  have htv : tvDist (TauCeti.Probability.poissonBinomialMeasure p) Po(r) ≤ 2 * ∑ i, (p i : ℝ) ^ 2 :=
    tvDist_poissonBinomialMeasure_poissonMeasure_le p
  linarith

end PaperLib.ProbabilityTheory
