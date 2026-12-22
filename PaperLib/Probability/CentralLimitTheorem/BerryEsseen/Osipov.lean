module

public import PaperLib.Statistics.Nonparametric.EmpiricalCdf
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Osipov's Truncated Berry–Esseen Inequality

This module establishes Osipov's truncated Berry–Esseen inequality for standardized sums of i.i.d.
real random variables possessing finite variance (without requiring finite third or fractional
`(2 + δ)` moments globally), derived from the quantitative Berry–Esseen theorem via level-`σ √n`
truncation and an affine Gaussian CDF perturbation bound, together with a Pareto (`α = 5 / 2`)
witness with infinite third moment.

## Main declarations

* `ProbabilityTheory.abs_cdf_gaussianReal_affine_sub_le`: uniform affine perturbation bound
  `|Φ (a * x + b) - Φ x| ≤ 4 * |a - 1| + |b|` for `1 / 2 ≤ a`.
* `ProbabilityTheory.abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_truncation`: pointwise
  Osipov truncated Berry–Esseen inequality for i.i.d. sequences.
* `ProbabilityTheory.sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_truncation`: supremum
  form of Osipov's truncated Berry–Esseen inequality for i.i.d. sequences.
* `ProbabilityTheory.kolmogorovSmirnovDist_iid_sum_gaussianReal_le_truncation`: Kolmogorov–Smirnov
  distance formulation of Osipov's truncated Berry–Esseen inequality.
* `ProbabilityTheory.exists_osipov_pareto_witness`: active witness for `paretoMeasure 1 (5 / 2)`
  having finite variance and infinite third moment.

## References

* Armen Petrosyan, *The Weighted Kolmogorov Metric Does Not Restore the Berry--Esseen Rate:
  Exact Rates for Heavy-Tailed Sums and an Impossibility Theorem*, arXiv:2601.04490 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal

namespace ProbabilityTheory

/-! ### 1. Gaussian CDF Affine Perturbation Bound -/

private lemma abs_mul_gaussianPDFReal_zero_one_le (u : ℝ) :
    |u| * gaussianPDFReal 0 1 u ≤ 1 := by
  have hu_le : |u| ≤ Real.exp (u ^ 2 / 2) := by
    have hsq : u ^ 2 ≤ (Real.exp (u ^ 2 / 2)) ^ 2 := by
      have hexp : 1 + u ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) := by
        linarith [Real.add_one_le_exp (u ^ 2 / 2)]
      have hexp2 : Real.exp (u ^ 2) = (Real.exp (u ^ 2 / 2)) ^ 2 := by
        rw [← exp_natCast_mul, Nat.cast_ofNat]; congr 1; ring
      nlinarith [sq_nonneg (Real.exp (u ^ 2 / 2) - 1)]
    calc |u| = √(u ^ 2) := (Real.sqrt_sq_eq_abs u).symm
      _ ≤ √((Real.exp (u ^ 2 / 2)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.exp (u ^ 2 / 2) := Real.sqrt_sq (Real.exp_pos _).le
  have hpdf_eq : gaussianPDFReal 0 1 u = (√(2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)) := by
    rw [gaussianPDFReal_def]; simp [sub_zero, div_eq_mul_inv, mul_comm]
  have hinv : (√(2 * Real.pi))⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right
    exact Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
  calc |u| * gaussianPDFReal 0 1 u
      = |u| * (√(2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)) := by rw [hpdf_eq]; ring
    _ ≤ Real.exp (u ^ 2 / 2) * 1 * Real.exp (-(u ^ 2 / 2)) := by
        gcongr
    _ = 1 := by rw [mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]

private lemma gaussianPDFReal_zero_one_le_one (u : ℝ) :
    gaussianPDFReal 0 1 u ≤ 1 := by
  have hpdf_eq : gaussianPDFReal 0 1 u = (√(2 * Real.pi))⁻¹ * Real.exp (-(u ^ 2 / 2)) := by
    rw [gaussianPDFReal_def]; simp [sub_zero, div_eq_mul_inv, mul_comm]
  have hinv : (√(2 * Real.pi))⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right
    exact Real.one_le_sqrt.mpr (by linarith [Real.pi_gt_three])
  have hexp : Real.exp (-(u ^ 2 / 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  rw [hpdf_eq]
  exact (mul_le_mul hinv hexp (Real.exp_pos _).le zero_le_one).trans_eq (mul_one 1)

/-- Uniform perturbation bound for the standard normal cumulative distribution function under
positive dilation (`1 / 2 ≤ a`) and translation:
`|Φ (a * x + b) - Φ x| ≤ 4 * |a - 1| + |b|`. -/
theorem abs_cdf_gaussianReal_affine_sub_le {a : ℝ} (ha : 1 / 2 ≤ a) (b x : ℝ) :
    |cdf (gaussianReal 0 1) (a * x + b) - cdf (gaussianReal 0 1) x| ≤ 4 * |a - 1| + |b| := by
  have hd (u : ℝ) : HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 u) u :=
    TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero u
  have hshift : |cdf (gaussianReal 0 1) (a * x + b) - cdf (gaussianReal 0 1) (a * x)| ≤ |b| := by
    have hbd : ∀ u : ℝ, ‖gaussianPDFReal 0 1 u‖ ≤ 1 := fun u ↦ by
      rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 u)]
      exact gaussianPDFReal_zero_one_le_one u
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ ↦ (hd u).hasDerivWithinAt) (fun u _ ↦ hbd u)
      convex_univ (Set.mem_univ (a * x)) (Set.mem_univ (a * x + b))
    simpa [Real.norm_eq_abs, add_sub_cancel_left] using hmvt
  have hscale : |cdf (gaussianReal 0 1) (a * x) - cdf (gaussianReal 0 1) x| ≤ 4 * |a - 1| := by
    let g : ℝ → ℝ := fun s ↦ cdf (gaussianReal 0 1) (s * x)
    have hgd (s : ℝ) : HasDerivAt g (x * gaussianPDFReal 0 1 (s * x)) s := by
      have hlin : HasDerivAt (fun s : ℝ ↦ s * x) x s := by
        simpa using (hasDerivAt_id' s).mul_const x
      exact ((hd (s * x)).comp s hlin).congr_deriv (by ring)
    have hbd : ∀ s ∈ Set.Ici (1 / 2 : ℝ), ‖x * gaussianPDFReal 0 1 (s * x)‖ ≤ 4 := fun s hs ↦ by
      have hs_pos : 0 < s := lt_of_lt_of_le (by norm_num) hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
      have hmul : s * (|x| * gaussianPDFReal 0 1 (s * x)) ≤ 1 := by
        calc s * (|x| * gaussianPDFReal 0 1 (s * x))
            = |s * x| * gaussianPDFReal 0 1 (s * x) := by
              rw [abs_mul, abs_of_pos hs_pos]; ring
          _ ≤ 1 := abs_mul_gaussianPDFReal_zero_one_le (s * x)
      have hdiv : |x| * gaussianPDFReal 0 1 (s * x) ≤ s⁻¹ := by
        rwa [← le_div_iff₀' hs_pos, one_div] at hmul
      have hsinv : s⁻¹ ≤ 2 :=
        (inv_le_comm₀ hs_pos zero_lt_two).mpr (by linarith [Set.mem_Ici.mp hs])
      linarith
    have hmvt := (convex_Ici (1 / 2 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s _ ↦ (hgd s).hasDerivWithinAt) hbd (by norm_num : (1 : ℝ) ∈ Set.Ici (1 / 2 : ℝ)) ha
    simpa [g, one_mul, Real.norm_eq_abs] using hmvt
  calc |cdf (gaussianReal 0 1) (a * x + b) - cdf (gaussianReal 0 1) x|
      ≤ |cdf (gaussianReal 0 1) (a * x + b) - cdf (gaussianReal 0 1) (a * x)| +
          |cdf (gaussianReal 0 1) (a * x) - cdf (gaussianReal 0 1) x| := abs_sub_le _ _ _
    _ ≤ |b| + 4 * |a - 1| := add_le_add hshift hscale
    _ = 4 * |a - 1| + |b| := add_comm _ _

/-! ### 2. Osipov's Truncated Berry–Esseen Inequality -/

private lemma abs_sub_pow_three_le_four (x y : ℝ) :
    |x - y| ^ 3 ≤ 4 * (|x| ^ 3 + |y| ^ 3) := by
  linarith [pow_le_pow_left₀ (abs_nonneg _) (abs_sub x y) 3,
    mul_nonneg (by positivity : 0 ≤ 3 * (|x| + |y|)) (sq_nonneg (|x| - |y|))]

private lemma integrable_of_integrable_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_aem : AEStronglyMeasurable f P)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) : Integrable f P := by
  refine ((integrable_const (1 : ℝ)).add hf2).mono' hf_aem (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|f ω| - 1), sq_abs (f ω)]

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_aem : AEStronglyMeasurable f P)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  have hf1 := integrable_of_integrable_sq hf_aem hf2
  let c : ℝ := ∫ ω, f ω ∂P
  have hnn : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have hid : (fun ω ↦ (f ω - c) ^ 2) = fun ω ↦ (f ω ^ 2 - 2 * c * f ω) + c ^ 2 := by
    ext ω; ring
  have hsub_int : Integrable (fun ω ↦ f ω ^ 2 - 2 * c * f ω) P :=
    hf2.sub (hf1.const_mul (2 * c))
  rw [hid, integral_add hsub_int (integrable_const _),
    integral_sub hf2 (hf1.const_mul (2 * c)), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hnn
  change 0 ≤ (∫ ω, f ω ^ 2 ∂P) - 2 * c * c + c ^ 2 at hnn
  change c ^ 2 ≤ _
  linarith

private lemma abs_integral_pow_three_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_aem : AEStronglyMeasurable f P)
    (hf3 : Integrable (fun ω ↦ |f ω| ^ 3) P) :
    |∫ ω, f ω ∂P| ^ 3 ≤ ∫ ω, |f ω| ^ 3 ∂P := by
  have hf1 : Integrable f P := by
    refine ((integrable_const (1 : ℝ)).add hf3).mono' hf_aem (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rcases le_or_gt |f ω| 1 with hle | hgt
    · linarith [pow_nonneg (abs_nonneg (f ω)) 3]
    · linarith [pow_le_pow_right₀ hgt.le (by omega : 1 ≤ 3)]
  let a : ℝ := |∫ ω, f ω ∂P|
  have hint_pt : ∀ ω : Ω, 3 * a ^ 2 * |f ω| - 2 * a ^ 3 ≤ |f ω| ^ 3 := fun ω ↦ by
    have hge : 0 ≤ (|f ω| - a) ^ 2 * (|f ω| + 2 * a) :=
      mul_nonneg (sq_nonneg _) (by positivity)
    linarith
  have hmono : ∫ ω, (3 * a ^ 2 * |f ω| - 2 * a ^ 3) ∂P ≤ ∫ ω, |f ω| ^ 3 ∂P :=
    integral_mono ((hf1.abs.const_mul _).sub (integrable_const _)) hf3 hint_pt
  rw [integral_sub (hf1.abs.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hmono
  have ha_le : a ≤ ∫ ω, |f ω| ∂P := by
    simpa only [Real.norm_eq_abs, a] using norm_integral_le_integral_norm f
  have h3a : 3 * a ^ 2 * a ≤ 3 * a ^ 2 * ∫ ω, |f ω| ∂P :=
    mul_le_mul_of_nonneg_left ha_le (by positivity)
  change a ^ 3 ≤ _
  linarith

private lemma abs_measureReal_sub_le_of_eq_on {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A B E : Set Ω}
    (hAB : A ∩ E = B ∩ E) :
    |P.real A - P.real B| ≤ P.real Eᶜ := by
  have h1 : P.real A ≤ P.real B + P.real Eᶜ := by
    calc P.real A ≤ P.real (A ∩ E ∪ Eᶜ) := measureReal_mono fun ω hω ↦ by
            by_cases hωE : ω ∈ E <;> [exact Or.inl ⟨hω, hωE⟩; exact Or.inr hωE]
      _ ≤ P.real (A ∩ E) + P.real Eᶜ := measureReal_union_le _ _
      _ = P.real (B ∩ E) + P.real Eᶜ := by rw [hAB]
      _ ≤ P.real B + P.real Eᶜ :=
          add_le_add (measureReal_mono inter_subset_left (measure_ne_top P B)) le_rfl
  have h2 : P.real B ≤ P.real A + P.real Eᶜ := by
    calc P.real B ≤ P.real (B ∩ E ∪ Eᶜ) := measureReal_mono fun ω hω ↦ by
            by_cases hωE : ω ∈ E <;> [exact Or.inl ⟨hω, hωE⟩; exact Or.inr hωE]
      _ ≤ P.real (B ∩ E) + P.real Eᶜ := measureReal_union_le _ _
      _ = P.real (A ∩ E) + P.real Eᶜ := by rw [hAB]
      _ ≤ P.real A + P.real Eᶜ :=
          add_le_add (measureReal_mono inter_subset_left (measure_ne_top P A)) le_rfl
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Osipov's truncated Berry–Esseen inequality (pointwise form)**: for mutually independent,
identically distributed real random variables `X : ℕ → Ω → ℝ` on `(Ω, P)` with finite second
moment `Integrable (fun ω ↦ X 0 ω ^ 2) P`, positive variance `0 < Var[X 0; P]`, and sample size
`1 ≤ n`, letting `Y₀ ω := X 0 ω - P[X 0]`, `σ := √Var[X 0; P]`, and `L := σ * √n`, every `x : ℝ`
satisfies
`|P.real {(σ * √n)⁻¹ * ∑ j < n, (X j ω - P[X 0]) ≤ x} - Φ x| ≤
  648 * (∫ ω, (if |Y₀ ω| ≤ L then |Y₀ ω| ^ 3 else 0) ∂P) / (σ ^ 3 * √n) +
    19 * (∫ ω, (if L < |Y₀ ω| then Y₀ ω ^ 2 else 0) ∂P) / σ ^ 2`. -/
theorem abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_truncation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {n : ℕ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hsq : Integrable (fun ω ↦ X 0 ω ^ 2) P) (hvar : 0 < Var[X 0; P]) (hn : 1 ≤ n) (x : ℝ) :
    let Y₀ : Ω → ℝ := fun ω ↦ X 0 ω - P[X 0]
    let σ : ℝ := √Var[X 0; P]
    let L : ℝ := σ * √(n : ℝ)
    |P.real {ω | (σ * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} -
        cdf (gaussianReal 0 1) x| ≤
      648 * (∫ ω, (if |Y₀ ω| ≤ L then |Y₀ ω| ^ 3 else 0) ∂P) / (σ ^ 3 * √(n : ℝ)) +
        19 * (∫ ω, (if L < |Y₀ ω| then Y₀ ω ^ 2 else 0) ∂P) / σ ^ 2 := by
  intro Y₀ σ L
  have hX0_aem : AEMeasurable (X 0) P := (hident 0).aemeasurable_fst
  have hX0_int1 : Integrable (X 0) P :=
    integrable_of_integrable_sq hX0_aem.aestronglyMeasurable hsq
  let μ0 : ℝ := P[X 0]
  let Y : ℕ → Ω → ℝ := fun j ω ↦ X j ω - μ0
  have hY_aem (j : ℕ) : AEMeasurable (Y j) P := (hident j).aemeasurable_fst.sub_const μ0
  have hind_Y : iIndepFun Y P :=
    hind.comp (fun _ u ↦ u - μ0) (fun _ ↦ measurable_sub_const μ0)
  have hident_Y (j : ℕ) : IdentDistrib (Y j) Y₀ P P := (hident j).comp (measurable_sub_const μ0)
  have hY0_sq_int : Integrable (fun ω ↦ Y₀ ω ^ 2) P := by
    have hsub : (fun ω ↦ Y₀ ω ^ 2) = fun ω ↦ X 0 ω ^ 2 - 2 * μ0 * X 0 ω + μ0 ^ 2 := by
      ext ω; dsimp [Y₀]; ring
    rw [hsub]
    exact (hsq.sub (hX0_int1.const_mul (2 * μ0))).add (integrable_const _)
  have hY0_int1 : Integrable Y₀ P := hX0_int1.sub (integrable_const _)
  have hY0_mean : ∫ ω, Y₀ ω ∂P = 0 := by
    simp only [Y₀, integral_sub hX0_int1 (integrable_const _), integral_const, probReal_univ,
      one_smul, sub_self]
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  have hσ_sq : σ ^ 2 = Var[X 0; P] := Real.sq_sqrt hvar.le
  have hY0_sq_eq : ∫ ω, Y₀ ω ^ 2 ∂P = σ ^ 2 :=
    (variance_eq_integral hX0_aem).symm.trans hσ_sq.symm
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hL_pos : 0 < L := mul_pos hσ_pos (Real.sqrt_pos.mpr hn_pos)
  let W : ℕ → Ω → ℝ := fun j ω ↦ (Set.Icc (-L) L).indicator id (Y j ω)
  let U : ℕ → Ω → ℝ := fun j ω ↦ (Set.Icc (-L) L)ᶜ.indicator id (Y j ω)
  have hW_eq (j : ℕ) (ω : Ω) : W j ω = if |Y j ω| ≤ L then Y j ω else 0 := by
    simp only [W, Set.indicator_apply, Set.mem_Icc, id_eq, ← abs_le]
  have hU_eq (j : ℕ) (ω : Ω) : U j ω = if L < |Y j ω| then Y j ω else 0 := by
    simp only [U, Set.indicator_apply, Set.mem_compl_iff, Set.mem_Icc, id_eq, ← abs_le, not_le]
  have hW_meas : Measurable ((Set.Icc (-L) L).indicator (id : ℝ → ℝ)) :=
    measurable_id.indicator measurableSet_Icc
  have hU_meas : Measurable ((Set.Icc (-L) L)ᶜ.indicator (id : ℝ → ℝ)) :=
    measurable_id.indicator measurableSet_Icc.compl
  have hW0_bdd : ∀ ω : Ω, |W 0 ω| ≤ L := fun ω ↦ by
    rw [hW_eq]; split_ifs with h
    · exact h
    · rw [abs_zero]; exact hL_pos.le
  have hU0_sq_eq (ω : Ω) : U 0 ω ^ 2 = if L < |Y₀ ω| then Y₀ ω ^ 2 else 0 := by
    rw [hU_eq]
    change (if L < |Y₀ ω| then Y₀ ω else 0) ^ 2 = _
    split_ifs <;> simp
  have hW0_cube_eq (ω : Ω) : |W 0 ω| ^ 3 = if |Y₀ ω| ≤ L then |Y₀ ω| ^ 3 else 0 := by
    rw [hW_eq]
    change |(if |Y₀ ω| ≤ L then Y₀ ω else 0)| ^ 3 = _
    split_ifs <;> simp
  let core3 : ℝ := ∫ ω, |W 0 ω| ^ 3 ∂P
  let tail2 : ℝ := ∫ ω, U 0 ω ^ 2 ∂P
  have hcore3_nn : 0 ≤ core3 := integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
  have htail2_nn : 0 ≤ tail2 := integral_nonneg fun _ ↦ sq_nonneg _
  have htail2_int : Integrable (fun ω ↦ U 0 ω ^ 2) P := by
    refine hY0_sq_int.mono'
      ((hU_meas.comp_aemeasurable (hY_aem 0)).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg (U 0 ω)), hU0_sq_eq]
    split_ifs <;> [exact le_rfl; exact sq_nonneg _]
  have hW0_int3 : Integrable (fun ω ↦ |W 0 ω| ^ 3) P := by
    refine Integrable.of_bound
      ((continuous_abs.pow 3).measurable.comp_aemeasurable
        (hW_meas.comp_aemeasurable (hY_aem 0))).aestronglyMeasurable
      (L ^ 3) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hW0_bdd ω) 3
  have hrhs_eq :
      648 * (∫ ω, (if |Y₀ ω| ≤ L then |Y₀ ω| ^ 3 else 0) ∂P) / (σ ^ 3 * √(n : ℝ)) +
        19 * (∫ ω, (if L < |Y₀ ω| then Y₀ ω ^ 2 else 0) ∂P) / σ ^ 2 =
      648 * core3 / (σ ^ 3 * √(n : ℝ)) + 19 * tail2 / σ ^ 2 := by
    simp only [core3, tail2, ← funext hW0_cube_eq, ← funext hU0_sq_eq]
  rw [hrhs_eq]
  rcases le_or_gt (σ ^ 2 / 4) tail2 with htail_big | htail_small
  · let A₀ : Set Ω :=
      {ω | (σ * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x}
    have hA₀_nn : 0 ≤ P.real A₀ := measureReal_nonneg
    have hA₀_le : P.real A₀ ≤ 1 := measureReal_le_one
    have hleft_le_one : |P.real A₀ - cdf (gaussianReal 0 1) x| ≤ 1 :=
      abs_sub_le_iff.mpr
        ⟨by linarith [cdf_nonneg (gaussianReal 0 1) x],
         by linarith [cdf_le_one (gaussianReal 0 1) x]⟩
    have h19 : 1 ≤ 19 * tail2 / σ ^ 2 := by
      rw [one_le_div (hvar.trans_eq hσ_sq.symm)]
      linarith
    have hcore_nn : 0 ≤ 648 * core3 / (σ ^ 3 * √(n : ℝ)) := by positivity
    change |P.real A₀ - cdf (gaussianReal 0 1) x| ≤ _
    linarith
  · have hW0_aem : AEMeasurable (W 0) P := hW_meas.comp_aemeasurable (hY_aem 0)
    have hU0_aem : AEMeasurable (U 0) P := hU_meas.comp_aemeasurable (hY_aem 0)
    have hW0_sq_int : Integrable (fun ω ↦ W 0 ω ^ 2) P := by
      refine ((integrable_const (1 : ℝ)).add hW0_int3).mono'
        (hW0_aem.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      simp only [Pi.add_apply, Real.norm_eq_abs, abs_pow]
      rcases le_or_gt |W 0 ω| 1 with hle | hgt
      · linarith [pow_le_one₀ (abs_nonneg (W 0 ω)) hle (n := 2), pow_nonneg (abs_nonneg (W 0 ω)) 3]
      · linarith [pow_le_pow_right₀ hgt.le (by omega : 2 ≤ 3)]
    have hW0_int1 : Integrable (W 0) P :=
      integrable_of_integrable_sq hW0_aem.aestronglyMeasurable hW0_sq_int
    have hU0_int1 : Integrable (U 0) P :=
      integrable_of_integrable_sq hU0_aem.aestronglyMeasurable htail2_int
    have hWU_add (ω : Ω) : W 0 ω + U 0 ω = Y₀ ω := by
      rw [hW_eq, hU_eq]
      change (if |Y₀ ω| ≤ L then Y₀ ω else 0) + (if L < |Y₀ ω| then Y₀ ω else 0) = Y₀ ω
      by_cases h : |Y₀ ω| ≤ L
      · simp [h]
      · simp [h, lt_of_not_ge h]
    have hWU_sq (ω : Ω) : W 0 ω ^ 2 + U 0 ω ^ 2 = Y₀ ω ^ 2 := by
      rw [hW_eq, hU_eq]
      change (if |Y₀ ω| ≤ L then Y₀ ω else 0) ^ 2 + (if L < |Y₀ ω| then Y₀ ω else 0) ^ 2 = Y₀ ω ^ 2
      by_cases h : |Y₀ ω| ≤ L
      · simp [h]
      · simp [h, lt_of_not_ge h]
    have hmean_sum : (∫ ω, W 0 ω ∂P) + ∫ ω, U 0 ω ∂P = 0 := by
      rw [← integral_add hW0_int1 hU0_int1, show (fun ω ↦ W 0 ω + U 0 ω) = Y₀ from funext hWU_add]
      exact hY0_mean
    have hW0_mean_eq : ∫ ω, W 0 ω ∂P = -∫ ω, U 0 ω ∂P := eq_neg_of_add_eq_zero_left hmean_sum
    have hsq_sum : (∫ ω, W 0 ω ^ 2 ∂P) + tail2 = σ ^ 2 := by
      dsimp only [tail2]
      rw [← integral_add hW0_sq_int htail2_int,
        show (fun ω ↦ W 0 ω ^ 2 + U 0 ω ^ 2) = fun ω ↦ Y₀ ω ^ 2 from funext hWU_sq]
      exact hY0_sq_eq
    have hvar_W0 : Var[W 0; P] = (∫ ω, W 0 ω ^ 2 ∂P) - (∫ ω, W 0 ω ∂P) ^ 2 := by
      rw [variance_eq_integral hW0_aem]
      let mW : ℝ := ∫ ω, W 0 ω ∂P
      have hexp : (fun ω ↦ (W 0 ω - mW) ^ 2) = fun ω ↦ (W 0 ω ^ 2 - 2 * mW * W 0 ω) + mW ^ 2 := by
        ext ω; ring
      have hsub_int : Integrable (fun ω ↦ W 0 ω ^ 2 - 2 * mW * W 0 ω) P :=
        hW0_sq_int.sub (hW0_int1.const_mul (2 * mW))
      rw [hexp, integral_add hsub_int (integrable_const _),
        integral_sub hW0_sq_int (hW0_int1.const_mul (2 * mW)), integral_const_mul,
        integral_const, probReal_univ, one_smul]
      change (∫ ω, W 0 ω ^ 2 ∂P) - 2 * mW * mW + mW ^ 2 = (∫ ω, W 0 ω ^ 2 ∂P) - mW ^ 2
      ring
    have hU_sq_bd : (∫ ω, U 0 ω ∂P) ^ 2 ≤ tail2 :=
      sq_integral_le_integral_sq hU0_aem.aestronglyMeasurable htail2_int
    have hvar_diff : σ ^ 2 - Var[W 0; P] ≤ 2 * tail2 := by
      rw [hvar_W0, hW0_mean_eq, neg_sq]
      linarith
    have hvar_W0_ge : σ ^ 2 / 2 < Var[W 0; P] := by linarith
    have hvar_W0_pos : 0 < Var[W 0; P] := by linarith [hvar.trans_eq hσ_sq.symm]
    let τ : ℝ := √Var[W 0; P]
    have hτ_pos : 0 < τ := Real.sqrt_pos.mpr hvar_W0_pos
    have hτ_sq : τ ^ 2 = Var[W 0; P] := Real.sq_sqrt hvar_W0_pos.le
    have hvar_W0_le : Var[W 0; P] ≤ σ ^ 2 := by
      rw [hvar_W0]
      linarith [sq_nonneg (∫ ω, W 0 ω ∂P), hsq_sum, htail2_nn]
    have hτ_le_σ : τ ≤ σ := Real.sqrt_le_sqrt (hvar_W0_le.trans_eq hσ_sq)
    have hσ_div_τ_ge : 1 ≤ σ / τ := (one_le_div hτ_pos).mpr hτ_le_σ
    have hσ_div_τ_le : σ / τ ≤ 2 := by
      rw [div_le_iff₀ hτ_pos]
      have hsq2 : σ ^ 2 ≤ (2 * τ) ^ 2 := by linarith
      exact le_of_sq_le_sq hsq2 (by positivity)
    have hτ_ge_half_σ : σ / 2 ≤ τ := by
      have hdiv := hσ_div_τ_le
      rw [div_le_iff₀ hτ_pos] at hdiv
      linarith
    have hτ3_ge : σ ^ 3 / 3 ≤ τ ^ 3 := by
      have hsq6 : (σ ^ 3 / 3) ^ 2 ≤ (τ ^ 3) ^ 2 := by
        have hτ6 : (τ ^ 3) ^ 2 = (τ ^ 2) ^ 3 := by ring
        have hσ6 : (σ ^ 3 / 3) ^ 2 = (σ ^ 2) ^ 3 / 9 := by ring
        rw [hτ6, hσ6, hτ_sq]
        have h3 : (σ ^ 2 / 2) ^ 3 ≤ Var[W 0; P] ^ 3 :=
          pow_le_pow_left₀ (by positivity) hvar_W0_ge.le 3
        have h89 : (σ ^ 2) ^ 3 / 9 ≤ (σ ^ 2 / 2) ^ 3 := by
          rw [div_pow, show (2 : ℝ) ^ 3 = 8 by norm_num]
          exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
        linarith
      exact le_of_sq_le_sq hsq6 (by positivity)
    have hmean_W0_le : |∫ ω, W 0 ω ∂P| ≤ tail2 / L := by
      rw [hW0_mean_eq, abs_neg]
      have hpt : ∀ ω : Ω, L * ‖U 0 ω‖ ≤ U 0 ω ^ 2 := fun ω ↦ by
        rw [Real.norm_eq_abs, hU_eq]; split_ifs with h
        · rw [← sq_abs (Y₀ ω), sq]; exact mul_le_mul_of_nonneg_right h.le (abs_nonneg _)
        · simp
      have hmono : ∫ ω, L * ‖U 0 ω‖ ∂P ≤ ∫ ω, U 0 ω ^ 2 ∂P :=
        integral_mono (hU0_int1.norm.const_mul L) htail2_int hpt
      rw [integral_const_mul] at hmono
      calc |∫ ω, U 0 ω ∂P| ≤ ∫ ω, ‖U 0 ω‖ ∂P := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (U 0)
        _ ≤ tail2 / L := (le_div_iff₀' hL_pos).mpr hmono
    have hscale_diff : |σ / τ - 1| ≤ 4 * tail2 / σ ^ 2 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hσ_div_τ_ge)]
      calc σ / τ - 1 = (σ ^ 2 - τ ^ 2) / (τ * (σ + τ)) := by
            field_simp [hτ_pos.ne', (by positivity : σ + τ ≠ 0)]
            ring
        _ ≤ (2 * tail2) / ((σ / 2) * σ) := by
            gcongr
            · linarith [hτ_sq, hvar_diff]
            · linarith
        _ = 4 * tail2 / σ ^ 2 := by field_simp [hσ_pos.ne']; ring
    have hshift_le : |(n : ℝ) * (∫ ω, W 0 ω ∂P) / (τ * √(n : ℝ))| ≤ 2 * tail2 / σ ^ 2 := by
      have hmul_eq : |(n : ℝ) * (∫ ω, W 0 ω ∂P) / (τ * √(n : ℝ))| =
          (σ / τ) * (|∫ ω, W 0 ω ∂P| * (n : ℝ) / (σ * √(n : ℝ))) := by
        rw [abs_div, abs_mul, abs_mul, abs_of_pos hn_pos, abs_of_pos hτ_pos,
          abs_of_pos (Real.sqrt_pos.mpr hn_pos)]
        field_simp [hτ_pos.ne', hσ_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
      rw [hmul_eq]
      have hfac1 : |∫ ω, W 0 ω ∂P| * (n : ℝ) / (σ * √(n : ℝ)) ≤ tail2 / σ ^ 2 := by
        calc |∫ ω, W 0 ω ∂P| * (n : ℝ) / (σ * √(n : ℝ))
            ≤ (tail2 / L) * (n : ℝ) / (σ * √(n : ℝ)) := by gcongr
          _ = tail2 / σ ^ 2 := by
              have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
              have hσ_ne : σ ≠ 0 := hσ_pos.ne'
              have hsqn_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
              dsimp only [L]
              field_simp
              rw [Real.sq_sqrt hn_pos.le]
      calc (σ / τ) * (|∫ ω, W 0 ω ∂P| * (n : ℝ) / (σ * √(n : ℝ)))
          ≤ 2 * (tail2 / σ ^ 2) := mul_le_mul hσ_div_τ_le hfac1 (by positivity) zero_le_two
        _ = 2 * tail2 / σ ^ 2 := by ring
    let z : ℝ := (σ / τ) * x - (n : ℝ) * (∫ ω, W 0 ω ∂P) / (τ * √(n : ℝ))
    have hΦ_err : |cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) x| ≤ 18 * tail2 / σ ^ 2 := by
      have ha12 : 1 / 2 ≤ σ / τ := by linarith
      have haff := abs_cdf_gaussianReal_affine_sub_le ha12
        (-((n : ℝ) * (∫ ω, W 0 ω ∂P) / (τ * √(n : ℝ)))) x
      rw [← sub_eq_add_neg, abs_neg] at haff
      calc |cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) x|
          ≤ 4 * |σ / τ - 1| + |(n : ℝ) * (∫ ω, W 0 ω ∂P) / (τ * √(n : ℝ))| := haff
        _ ≤ 4 * (4 * tail2 / σ ^ 2) + 2 * tail2 / σ ^ 2 := by gcongr
        _ = 18 * tail2 / σ ^ 2 := by ring
    have hind_W : iIndepFun W P :=
      hind_Y.comp (fun _ u ↦ (Set.Icc (-L) L).indicator id u) (fun _ ↦ hW_meas)
    have hident_W (j : ℕ) : IdentDistrib (W j) (W 0) P P :=
      (hident_Y j).comp hW_meas
    have hbe := sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le hind_W hident_W hW0_int3
      hvar_W0_pos hn
    let B₀ : ℝ → Set Ω := fun u ↦
      {ω | (τ * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (W j ω - P[W 0]) ≤ u}
    have hbe_bdd : BddAbove (Set.range fun u : ℝ ↦
        |P.real (B₀ u) - cdf (gaussianReal 0 1) u|) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨u, rfl⟩
      have hp0 : 0 ≤ P.real (B₀ u) := measureReal_nonneg
      have hp1 : P.real (B₀ u) ≤ 1 := measureReal_le_one
      exact abs_sub_le_iff.mpr
        ⟨by linarith [cdf_nonneg (gaussianReal 0 1) u],
         by linarith [cdf_le_one (gaussianReal 0 1) u]⟩
    have hbe_z :
        |P.real (B₀ z) - cdf (gaussianReal 0 1) z| ≤
          27 * (∫ ω, |W 0 ω - P[W 0]| ^ 3 ∂P) / (τ ^ 3 * √(n : ℝ)) :=
      (le_csSup hbe_bdd ⟨z, rfl⟩).trans hbe
    have hW_cube_bd : ∫ ω, |W 0 ω - P[W 0]| ^ 3 ∂P ≤ 8 * core3 := by
      have hpt : ∀ ω : Ω, |W 0 ω - P[W 0]| ^ 3 ≤ 4 * (|W 0 ω| ^ 3 + |P[W 0]| ^ 3) :=
        fun ω ↦ abs_sub_pow_three_le_four (W 0 ω) P[W 0]
      have hmean_cube : |P[W 0]| ^ 3 ≤ core3 :=
        abs_integral_pow_three_le hW0_aem.aestronglyMeasurable hW0_int3
      have hRHS_int : Integrable (fun ω ↦ 4 * (|W 0 ω| ^ 3 + |P[W 0]| ^ 3)) P :=
        (hW0_int3.add (integrable_const _)).const_mul 4
      have hLHS_int : Integrable (fun ω ↦ |W 0 ω - P[W 0]| ^ 3) P := by
        refine hRHS_int.mono'
          ((continuous_abs.pow 3).measurable.comp_aemeasurable
            (hW0_aem.sub_const _)).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) 3)]
        exact hpt ω
      have hm := integral_mono hLHS_int hRHS_int hpt
      rw [integral_const_mul, integral_add hW0_int3 (integrable_const _), integral_const,
        probReal_univ, one_smul] at hm
      linarith
    have hbe_bound : 27 * (∫ ω, |W 0 ω - P[W 0]| ^ 3 ∂P) / (τ ^ 3 * √(n : ℝ)) ≤
        648 * core3 / (σ ^ 3 * √(n : ℝ)) := by
      calc 27 * (∫ ω, |W 0 ω - P[W 0]| ^ 3 ∂P) / (τ ^ 3 * √(n : ℝ))
          ≤ 27 * (8 * core3) / ((σ ^ 3 / 3) * √(n : ℝ)) := by
            gcongr
        _ = 648 * core3 / (σ ^ 3 * √(n : ℝ)) := by ring
    let A : Set Ω := {ω | (σ * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x}
    let B : Set Ω := {ω | (τ * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (W j ω - P[W 0]) ≤ z}
    let E : Set Ω := {ω | ∀ j ∈ Finset.range n, |Y j ω| ≤ L}
    have hAB_eq : A ∩ E = B ∩ E := by
      ext ω; refine ⟨fun ⟨hA, hE⟩ ↦ ⟨?_, hE⟩, fun ⟨hB, hE⟩ ↦ ⟨?_, hE⟩⟩
      · have hsum_eq : ∑ j ∈ Finset.range n, (X j ω - P[X 0]) =
            ∑ j ∈ Finset.range n, W j ω :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [hW_eq]; split_ifs with h
            · rfl
            · exact absurd (hE j hj) h
        have hsum_c : ∑ j ∈ Finset.range n, (W j ω - P[W 0]) =
            (∑ j ∈ Finset.range n, W j ω) - (n : ℝ) * P[W 0] := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        simp only [B, Set.mem_ofPred_eq, hsum_c]
        simp only [A, Set.mem_ofPred_eq, hsum_eq] at hA
        have hstep : (τ * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, W j ω ≤ (σ / τ) * x := by
          have := mul_le_mul_of_nonneg_left hA (div_nonneg hσ_pos.le hτ_pos.le)
          refine (le_of_eq ?_).trans this
          field_simp [hτ_pos.ne', hσ_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
        dsimp only [z]
        linarith [show (τ * √(n : ℝ))⁻¹ * ((∑ j ∈ Finset.range n, W j ω) - (n : ℝ) * P[W 0]) =
          (τ * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, W j ω -
            (n : ℝ) * P[W 0] / (τ * √(n : ℝ)) by ring]
      · have hsum_eq : ∑ j ∈ Finset.range n, (X j ω - P[X 0]) =
            ∑ j ∈ Finset.range n, W j ω :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [hW_eq]; split_ifs with h
            · rfl
            · exact absurd (hE j hj) h
        have hsum_c : ∑ j ∈ Finset.range n, (W j ω - P[W 0]) =
            (∑ j ∈ Finset.range n, W j ω) - (n : ℝ) * P[W 0] := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        simp only [A, Set.mem_ofPred_eq, hsum_eq]
        simp only [B, Set.mem_ofPred_eq, hsum_c] at hB
        have hstep : (τ * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, W j ω ≤ (σ / τ) * x := by
          dsimp only [z] at hB
          linarith [show (τ * √(n : ℝ))⁻¹ * ((∑ j ∈ Finset.range n, W j ω) - (n : ℝ) * P[W 0]) =
            (τ * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, W j ω -
              (n : ℝ) * P[W 0] / (τ * √(n : ℝ)) by ring]
        have := mul_le_mul_of_nonneg_left hstep (div_nonneg hτ_pos.le hσ_pos.le)
        refine (le_of_eq ?_).trans (this.trans_eq ?_)
        · field_simp [hτ_pos.ne', hσ_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
        · field_simp [hτ_pos.ne', hσ_pos.ne']
    have hEc_le : P.real Eᶜ ≤ tail2 / σ ^ 2 := by
      have hEc_eq : Eᶜ = ⋃ j ∈ Finset.range n, {ω | L < |Y j ω|} := by
        ext ω; simp [E]
      have htail_prob (j : ℕ) : P.real {ω | L < |Y j ω|} ≤ tail2 / L ^ 2 := by
        have hident_j : P.real {ω | L < |Y j ω|} = P.real {ω | L < |Y₀ ω|} := by
          have hs_meas : MeasurableSet {y : ℝ | L < |y|} :=
            measurableSet_lt measurable_const continuous_abs.measurable
          change (P (Y j ⁻¹' {y : ℝ | L < |y|})).toReal =
            (P (Y₀ ⁻¹' {y : ℝ | L < |y|})).toReal
          rw [← Measure.map_apply_of_aemeasurable (hY_aem j) hs_meas, (hident_Y j).map_eq,
            Measure.map_apply_of_aemeasurable (hY_aem 0) hs_meas]
        rw [hident_j]
        let g : Ω → ℝ := (hY_aem 0).mk (Y 0)
        have hg_meas : Measurable g := (hY_aem 0).measurable_mk
        have hg_ae : Y₀ =ᵐ[P] g := (hY_aem 0).ae_eq_mk
        let S : Set Ω := {ω | L < |g ω|}
        have hS_meas : MeasurableSet S :=
          measurableSet_lt measurable_const (continuous_abs.measurable.comp hg_meas)
        have hP_eq : P.real {ω | L < |Y₀ ω|} = P.real S := by
          simp only [Measure.real]
          congr 1
          exact measure_congr (hg_ae.mono fun ω hω ↦ by simp [S, hω])
        rw [hP_eq]
        have hpt_ae : ∀ᵐ ω ∂P, L ^ 2 * (S.indicator (1 : Ω → ℝ) ω) ≤ U 0 ω ^ 2 :=
          hg_ae.mono fun ω hω ↦ by
            by_cases hS : ω ∈ S
            · have hω' : L < |Y₀ ω| := by simpa [S, hω] using hS
              rw [Set.indicator_of_mem hS, Pi.one_apply, mul_one, hU0_sq_eq]
              split_ifs
              rw [← sq_abs (Y₀ ω)]
              exact pow_le_pow_left₀ hL_pos.le hω'.le 2
            · rw [Set.indicator_of_notMem hS, mul_zero]
              exact sq_nonneg _
        have hind_int : Integrable (fun ω ↦ L ^ 2 * (S.indicator (1 : Ω → ℝ) ω)) P :=
          ((integrable_const (1 : ℝ)).indicator hS_meas).const_mul _
        have hm := integral_mono_ae hind_int htail2_int hpt_ae
        rw [integral_const_mul, integral_indicator_one hS_meas] at hm
        exact (le_div_iff₀' (pow_pos hL_pos 2)).mpr hm
      calc P.real Eᶜ = P.real (⋃ j ∈ Finset.range n, {ω | L < |Y j ω|}) := by rw [hEc_eq]
        _ ≤ ∑ j ∈ Finset.range n, P.real {ω | L < |Y j ω|} := measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _j ∈ Finset.range n, (tail2 / L ^ 2) := Finset.sum_le_sum fun j _ ↦ htail_prob j
        _ = (n : ℝ) * (tail2 / L ^ 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = tail2 / σ ^ 2 := by
            dsimp only [L]; rw [mul_pow, Real.sq_sqrt hn_pos.le]
            field_simp [hn_pos.ne', hσ_pos.ne']
    have hAB_err : |P.real A - P.real B| ≤ tail2 / σ ^ 2 :=
      (abs_measureReal_sub_le_of_eq_on hAB_eq).trans hEc_le
    calc |P.real A - cdf (gaussianReal 0 1) x|
        ≤ |P.real A - P.real B| + |P.real B - cdf (gaussianReal 0 1) z| +
            |cdf (gaussianReal 0 1) z - cdf (gaussianReal 0 1) x| :=
          (abs_sub_le (P.real A) (cdf (gaussianReal 0 1) z) (cdf (gaussianReal 0 1) x)).trans
            (add_le_add (abs_sub_le (P.real A) (P.real B) (cdf (gaussianReal 0 1) z)) le_rfl)
      _ ≤ tail2 / σ ^ 2 + 648 * core3 / (σ ^ 3 * √(n : ℝ)) + 18 * tail2 / σ ^ 2 := by
            gcongr; exact hbe_z.trans hbe_bound
      _ = 648 * core3 / (σ ^ 3 * √(n : ℝ)) + 19 * tail2 / σ ^ 2 := by ring

/-- **Osipov's truncated Berry–Esseen inequality (`sSup` form)**: supremum counterpart of
`ProbabilityTheory.abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_truncation` over `x : ℝ`. -/
theorem sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_truncation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {n : ℕ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hsq : Integrable (fun ω ↦ X 0 ω ^ 2) P) (hvar : 0 < Var[X 0; P]) (hn : 1 ≤ n) :
    let Y₀ : Ω → ℝ := fun ω ↦ X 0 ω - P[X 0]
    let σ : ℝ := √Var[X 0; P]
    let L : ℝ := σ * √(n : ℝ)
    sSup (Set.range fun x : ℝ ↦
        |P.real {ω | (σ * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} -
          cdf (gaussianReal 0 1) x|) ≤
      648 * (∫ ω, (if |Y₀ ω| ≤ L then |Y₀ ω| ^ 3 else 0) ∂P) / (σ ^ 3 * √(n : ℝ)) +
        19 * (∫ ω, (if L < |Y₀ ω| then Y₀ ω ^ 2 else 0) ∂P) / σ ^ 2 :=
  csSup_le (Set.range_nonempty _) <| by
    rintro _ ⟨x, rfl⟩
    exact abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_truncation hind hident hsq hvar hn x

/-- **Osipov's truncated Berry–Esseen inequality (`kolmogorovSmirnovDist` form)**:
Kolmogorov–Smirnov distance between the law of `(σ * √n)⁻¹ * ∑ j < n, (X j - P[X 0])` and
`gaussianReal 0 1`. -/
theorem kolmogorovSmirnovDist_iid_sum_gaussianReal_le_truncation
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {n : ℕ} (hind : iIndepFun X P)
    (hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P)
    (hsq : Integrable (fun ω ↦ X 0 ω ^ 2) P) (hvar : 0 < Var[X 0; P]) (hn : 1 ≤ n) :
    let Y₀ : Ω → ℝ := fun ω ↦ X 0 ω - P[X 0]
    let σ : ℝ := √Var[X 0; P]
    let L : ℝ := σ * √(n : ℝ)
    kolmogorovSmirnovDist
        (P.map (fun ω ↦ (σ * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - P[X 0])))
        (gaussianReal 0 1) ≤
      648 * (∫ ω, (if |Y₀ ω| ≤ L then |Y₀ ω| ^ 3 else 0) ∂P) / (σ ^ 3 * √(n : ℝ)) +
        19 * (∫ ω, (if L < |Y₀ ω| then Y₀ ω ^ 2 else 0) ∂P) / σ ^ 2 := by
  intro Y₀ σ L
  have hsum_aem :
      AEMeasurable (fun ω ↦ (σ * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - P[X 0])) P :=
    (Finset.aemeasurable_fun_sum (Finset.range n) fun j _ ↦
      (hident j).aemeasurable_fst.sub_const _).const_mul _
  rw [kolmogorovSmirnovDist_le_iff]
  intro x
  have hcdf :
      cdf (P.map (fun ω ↦ (σ * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - P[X 0]))) x =
        P.real {ω | (σ * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} :=
    Measure.cdf_map P _ hsum_aem x
  rw [hcdf]
  exact abs_measureReal_iid_sum_sub_cdf_gaussianReal_le_truncation hind hident hsq hvar hn x

/-! ### 3. Active Heavy-Tailed Pareto Witness Outside `L³` -/

/-- Active `[Nontrivial]` witness for Osipov's truncated Berry–Esseen inequality outside the
finite-third-moment regime: coordinate projections under
`Measure.infinitePi (fun _ ↦ paretoMeasure 1 (5 / 2))` have finite second moment
(`Var[X 0; P] = 20 / 9 > 0`) and infinite third moment (`¬ Integrable (fun ω ↦ |X 0 ω| ^ 3) P`),
yet satisfy `kolmogorovSmirnovDist_iid_sum_gaussianReal_le_truncation` for every `n ≥ 1`. -/
theorem exists_osipov_pareto_witness :
    Nontrivial ℝ ∧
      ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
        IsProbabilityMeasure P ∧ iIndepFun X P ∧
        (∀ j : ℕ, IdentDistrib (X j) (X 0) P P) ∧
        Integrable (fun ω ↦ X 0 ω ^ 2) P ∧
        ¬ Integrable (fun ω ↦ |X 0 ω| ^ 3) P ∧
        0 < Var[X 0; P] ∧
        ∀ n : ℕ, 1 ≤ n →
          let Y₀ : (ℕ → ℝ) → ℝ := fun ω ↦ X 0 ω - P[X 0]
          let σ : ℝ := √Var[X 0; P]
          let L : ℝ := σ * √(n : ℝ)
          kolmogorovSmirnovDist
              (P.map (fun ω ↦ (σ * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - P[X 0])))
              (gaussianReal 0 1) ≤
            648 * (∫ ω, (if |Y₀ ω| ≤ L then |Y₀ ω| ^ 3 else 0) ∂P) / (σ ^ 3 * √(n : ℝ)) +
              19 * (∫ ω, (if L < |Y₀ ω| then Y₀ ω ^ 2 else 0) ∂P) / σ ^ 2 := by
  let ρ : Measure ℝ := paretoMeasure 1 (5 / 2)
  have _hρ_prob : IsProbabilityMeasure ρ :=
    isProbabilityMeasure_paretoMeasure zero_lt_one (by norm_num)
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hmp (j : ℕ) : MeasurePreserving (X j) P ρ := measurePreserving_eval_infinitePi (fun _ ↦ ρ) j
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hident (j : ℕ) : IdentDistrib (X j) (X 0) P P :=
    ⟨(measurable_pi_apply j).aemeasurable, (measurable_pi_apply 0).aemeasurable,
      (hmp j).map_eq.trans (hmp 0).map_eq.symm⟩
  have hsq : Integrable (fun ω ↦ X 0 ω ^ 2) P :=
    (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).mp
        ((hmp 0).map_eq ▸ (TauCeti.Probability.integrable_sq_paretoMeasure_iff zero_lt_one
          (by norm_num)).mpr (by norm_num))
  have hae_pos : ∀ᵐ u : ℝ ∂ρ, 0 ≤ u :=
    (TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 (5 / 2)).mono fun _ hu ↦ zero_le_one.trans hu
  have hnot3 : ¬ Integrable (fun ω ↦ |X 0 ω| ^ 3) P := fun h3 ↦ by
    have h3_ρ : Integrable (fun u : ℝ ↦ |u| ^ 3) ρ :=
      (hmp 0).map_eq ▸ (integrable_map_measure
        (continuous_abs.pow 3).measurable.aestronglyMeasurable
        (measurable_pi_apply 0).aemeasurable).mpr h3
    have h3_rpow : Integrable (fun u : ℝ ↦ u ^ (3 : ℝ)) ρ :=
      h3_ρ.congr (hae_pos.mono fun u hu ↦ by
        dsimp only; rw [abs_of_nonneg hu, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast])
    have hlt := (TauCeti.Probability.integrable_rpow_paretoMeasure_iff zero_lt_one (by norm_num)
      3).mp h3_rpow
    norm_num at hlt
  have hvar : 0 < Var[X 0; P] := by
    have hvar_eq : Var[X 0; P] = 20 / 9 := by
      rw [IdentDistrib.variance_eq ⟨(measurable_pi_apply 0).aemeasurable, aemeasurable_id,
        (hmp 0).map_eq.trans Measure.map_id.symm⟩,
        TauCeti.Probability.variance_id_paretoMeasure zero_lt_one (by norm_num)]
      norm_num
    linarith
  exact ⟨inferInstance, P, X, inferInstance, hind, hident, hsq, hnot3, hvar, fun n hn ↦
    kolmogorovSmirnovDist_iid_sum_gaussianReal_le_truncation hind hident hsq hvar hn⟩

end ProbabilityTheory
