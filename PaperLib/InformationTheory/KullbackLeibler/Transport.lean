module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Projection
import TauCeti.InformationTheory.KullbackLeibler.Variational
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.Probability.Distributions.Gaussian.Concentration

/-!
# Transportation–Entropy Inequalities and Bobkov–Götze Duality

This module develops Marton's `L¹` transportation–entropy inequality `T₁(c)` comparing the squared
`1`-Wasserstein distance `TauCeti.wassersteinEDist 1 μ ν ^ 2` to relative entropy
`InformationTheory.klDiv μ ν`, proves its monotonicity, Dirac boundary behavior, and functoriality
under Lipschitz pushforwards via `MeasureTheory.Measure.fitLaw`, establishes the Bobkov–Götze
equivalence between `T₁(c)` and `c`-sub-Gaussian Laplace-transform bounds for centered Lipschitz
observables, and derives Marton's bounded-diameter inequality, the standard and univariate Gaussian
`T₁` inequalities, and the sharp calibration on the symmetric Rademacher distribution.

## Main declarations

* `InformationTheory.HasTransportEntropy`, `InformationTheory.hasTransportEntropy_def`,
  `InformationTheory.hasTransportEntropy_iff`: Marton's `L¹` transportation–entropy inequality
  `T₁(c)` on a pseudometric measurable space.
* `InformationTheory.HasTransportEntropy.wassersteinEDist_sq_le`,
  `InformationTheory.HasTransportEntropy.mono`,
  `InformationTheory.HasTransportEntropy.wassersteinEDist_sq_le_of_pos`: monotonicity in `c` and
  unconditional `W₁² ≤ 2 c D(μ ‖ ν)` bound for `0 < c`.
* `InformationTheory.hasTransportEntropy_dirac_zero`,
  `InformationTheory.hasTransportEntropy_dirac`,
  `InformationTheory.HasTransportEntropy.map`: `T₁(0)` (and `T₁(c)`) for Dirac point masses and
  `T₁(L² c)` under measurable `L`-Lipschitz pushforwards.
* `InformationTheory.hasTransportEntropy_iff_forall_lipschitzWith_hasSubgaussianMGF`,
  `InformationTheory.hasTransportEntropy_iff_forall_lipschitzWith_integral_exp_le`,
  `InformationTheory.HasTransportEntropy.hasSubgaussianMGF_of_lipschitzWith`: Bobkov–Götze
  equivalence between `T₁(c)` and sub-Gaussian moment-generating function bounds for centered
  Lipschitz functions.
* `InformationTheory.hasFiniteMoment_of_measure_diff_eq_zero_of_dist_le`,
  `InformationTheory.hasSubgaussianMGF_of_measure_diff_eq_zero_of_dist_le`,
  `InformationTheory.hasTransportEntropy_of_measure_diff_eq_zero_of_dist_le`,
  `InformationTheory.wassersteinEDist_sq_le_of_measure_diff_eq_zero_of_dist_le`,
  `InformationTheory.hasTransportEntropy_of_measure_diff_eq_zero_of_dist_le_real`,
  `InformationTheory.wassersteinEDist_sq_le_of_measure_diff_eq_zero_of_dist_le_real`:
  bounded-diameter Marton transportation–entropy inequality `T₁(D² / 4)`.
* `InformationTheory.hasFiniteMoment_stdGaussian`,
  `InformationTheory.hasTransportEntropy_stdGaussian`,
  `InformationTheory.hasTransportEntropy_gaussianReal`: finite moments and the `T₁(π² / 4)` and
  `T₁(π² v / 4)` bounds for standard and univariate Gaussian measures.
* `InformationTheory.hasTransportEntropy_rademacherMeasure`,
  `InformationTheory.not_hasTransportEntropy_rademacherMeasure_half`,
  `InformationTheory.exists_hasTransportEntropy`,
  `InformationTheory.exists_not_hasTransportEntropy`: sharp `T₁(1)` vs `¬ T₁(1 / 2)` calibration
  on `TauCeti.Probability.rademacherMeasure` and nontriviality witnesses.
-/

public section

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal NNReal Topology

namespace InformationTheory

/-! ### Definition, basic properties, and Lipschitz pushforward of `T₁(c)` -/

section Basic

variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [PseudoMetricSpace Y] [MeasurableSpace Y]

/-- A measure `ν` on a pseudometric measurable space `X` satisfies Marton's `L¹`
transportation–entropy inequality `T₁(c)` (`c : ℝ≥0`) if for every probability measure `μ` on `X`
with `klDiv μ ν ≠ ∞`, `TauCeti.wassersteinEDist 1 μ ν ^ 2 ≤ 2 * c * klDiv μ ν`. Restricting to
`klDiv μ ν ≠ ∞` avoids the `0 * ∞ = 0` degeneracy in `ℝ≥0∞` at `c = 0`. -/
def HasTransportEntropy (ν : Measure X) (c : ℝ≥0) : Prop :=
  ∀ μ : Measure X, IsProbabilityMeasure μ → klDiv μ ν ≠ ∞ →
    TauCeti.wassersteinEDist 1 μ ν ^ 2 ≤ 2 * (c : ℝ≥0∞) * klDiv μ ν

/-- Definitional unfolding of `InformationTheory.HasTransportEntropy`. -/
theorem hasTransportEntropy_def (ν : Measure X) (c : ℝ≥0) :
    HasTransportEntropy ν c = (∀ μ : Measure X, IsProbabilityMeasure μ → klDiv μ ν ≠ ∞ →
      TauCeti.wassersteinEDist 1 μ ν ^ 2 ≤ 2 * (c : ℝ≥0∞) * klDiv μ ν) := by rfl

/-- Logical characterization of `InformationTheory.HasTransportEntropy`. -/
@[simp, grind =]
theorem hasTransportEntropy_iff {ν : Measure X} {c : ℝ≥0} :
    HasTransportEntropy ν c ↔ ∀ μ : Measure X, IsProbabilityMeasure μ → klDiv μ ν ≠ ∞ →
      TauCeti.wassersteinEDist 1 μ ν ^ 2 ≤ 2 * (c : ℝ≥0∞) * klDiv μ ν := by rfl

/-- Applying `HasTransportEntropy ν c` to a probability measure `μ` with `klDiv μ ν ≠ ∞` bounds
`TauCeti.wassersteinEDist 1 μ ν ^ 2` by `2 * c * klDiv μ ν`. -/
theorem HasTransportEntropy.wassersteinEDist_sq_le {ν : Measure X} {c : ℝ≥0}
    (h : HasTransportEntropy ν c) (μ : Measure X) [IsProbabilityMeasure μ]
    (hkl : klDiv μ ν ≠ ∞) :
    TauCeti.wassersteinEDist 1 μ ν ^ 2 ≤ 2 * (c : ℝ≥0∞) * klDiv μ ν :=
  h μ inferInstance hkl

/-- Monotonicity of `HasTransportEntropy` in `c`: if `ν` satisfies `T₁(c₁)` and `c₁ ≤ c₂`, then `ν`
satisfies `T₁(c₂)`. -/
theorem HasTransportEntropy.mono {ν : Measure X} {c₁ c₂ : ℝ≥0}
    (h : HasTransportEntropy ν c₁) (hc : c₁ ≤ c₂) :
    HasTransportEntropy ν c₂ := by
  intro μ hμ hkl
  refine (h μ hμ hkl).trans ?_
  gcongr

/-- When `0 < c`, `HasTransportEntropy ν c` yields
`TauCeti.wassersteinEDist 1 μ ν ^ 2 ≤ 2 * c * klDiv μ ν` unconditionally for every probability
measure `μ` on `X`, including when `klDiv μ ν = ∞`. -/
theorem HasTransportEntropy.wassersteinEDist_sq_le_of_pos {ν : Measure X} {c : ℝ≥0}
    (h : HasTransportEntropy ν c) (hc : 0 < c) (μ : Measure X) [IsProbabilityMeasure μ] :
    TauCeti.wassersteinEDist 1 μ ν ^ 2 ≤ 2 * (c : ℝ≥0∞) * klDiv μ ν := by
  by_cases hkl : klDiv μ ν = ∞
  · have hc0 : (2 : ℝ≥0∞) * (c : ℝ≥0∞) ≠ 0 :=
      mul_ne_zero two_ne_zero (ENNReal.coe_ne_zero.mpr hc.ne')
    rw [hkl, ENNReal.mul_top hc0]
    exact le_top
  · exact h μ inferInstance hkl

/-- When the extended ground distance on `X × X` is measurable, every Dirac probability measure
`Measure.dirac x₀` satisfies `T₁(0)`. -/
theorem hasTransportEntropy_dirac_zero (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (x₀ : X) : HasTransportEntropy (Measure.dirac x₀) 0 := by
  intro μ hμ hkl
  have hac : μ ≪ Measure.dirac x₀ := (klDiv_ne_top_iff.mp hkl).1
  have hμ_eq : μ = Measure.dirac x₀ := by
    ext s hs
    by_cases hx : x₀ ∈ s
    · have hcompl : Measure.dirac x₀ sᶜ = 0 := by
        rw [Measure.dirac_apply' x₀ hs.compl]
        simp [hx]
      have hμc : μ sᶜ = 0 := hac hcompl
      have huniv : μ s + μ sᶜ = 1 := by rw [measure_add_measure_compl hs, measure_univ]
      rw [hμc, add_zero] at huniv
      rw [huniv, Measure.dirac_apply' x₀ hs]
      simp [hx]
    · have hs0 : Measure.dirac x₀ s = 0 := by
        rw [Measure.dirac_apply' x₀ hs]
        simp [hx]
      rw [hac hs0, hs0]
  rw [hμ_eq, TauCeti.wassersteinEDist_self_of_measurable_edist hd 1 (Measure.dirac x₀)]
  simp

/-- When the extended ground distance on `X × X` is measurable, every Dirac probability measure
`Measure.dirac x₀` satisfies `T₁(c)` for all `c : ℝ≥0`. -/
theorem hasTransportEntropy_dirac (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (x₀ : X) (c : ℝ≥0) : HasTransportEntropy (Measure.dirac x₀) c :=
  (hasTransportEntropy_dirac_zero hd x₀).mono zero_le

/-- Functoriality of `T₁(c)` under Lipschitz pushforwards: if `ν` is a probability measure on `X`
satisfying `HasTransportEntropy ν c`, `g : X → Y` is measurable and `L`-Lipschitz, and the extended
distance on `Y × Y` is measurable, then `ν.map g` satisfies `HasTransportEntropy (ν.map g) (L² c)`.
-/
theorem HasTransportEntropy.map {ν : Measure X} [IsProbabilityMeasure ν]
    {c L : ℝ≥0} {g : X → Y} (hν : HasTransportEntropy ν c)
    (hdY : Measurable fun z : Y × Y ↦ edist z.1 z.2) (hg : Measurable g)
    (hLip : LipschitzWith L g) :
    HasTransportEntropy (ν.map g) (L ^ 2 * c) := by
  intro μ' hμ'prob hkl'
  have hνg_prob : IsProbabilityMeasure (ν.map g) :=
    ⟨by rw [Measure.map_apply hg MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hac : μ' ≪ ν.map g := (klDiv_ne_top_iff.mp hkl').1
  let μ : Measure X := ν.fitLaw g μ'
  have hmap : μ.map g = μ' := Measure.map_fitLaw_of_absolutelyContinuous hg hac
  have hμprob : IsProbabilityMeasure μ := ⟨by
    rw [← preimage_univ (f := g), ← Measure.map_apply hg MeasurableSet.univ, hmap, measure_univ]⟩
  have hkl_eq : klDiv μ ν = klDiv μ' (ν.map g) := TauCeti.klDiv_fitLaw hg hac
  have hkl : klDiv μ ν ≠ ∞ := hkl_eq.symm ▸ hkl'
  have hw : TauCeti.wassersteinEDist 1 μ' (ν.map g) ≤
      (L : ℝ≥0∞) * TauCeti.wassersteinEDist 1 μ ν := by
    rw [← hmap]
    exact TauCeti.wassersteinEDist_map_le_mul hdY hg hLip μ ν
  calc TauCeti.wassersteinEDist 1 μ' (ν.map g) ^ 2
      ≤ ((L : ℝ≥0∞) * TauCeti.wassersteinEDist 1 μ ν) ^ 2 := pow_le_pow_left hw 2
    _ = (L : ℝ≥0∞) ^ 2 * TauCeti.wassersteinEDist 1 μ ν ^ 2 := mul_pow _ _ 2
    _ ≤ (L : ℝ≥0∞) ^ 2 * (2 * (c : ℝ≥0∞) * klDiv μ ν) :=
        mul_le_mul_right (hν μ hμprob hkl) _
    _ = 2 * ((L ^ 2 * c : ℝ≥0) : ℝ≥0∞) * klDiv μ' (ν.map g) := by
        rw [hkl_eq]; push_cast; ring

end Basic

/-! ### Bobkov–Götze duality between `T₁(c)` and sub-Gaussian Lipschitz concentration -/

section Helpers

private lemma hasSubgaussianMGF_of_tendsto {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    {gseq : ℕ → Ω → ℝ} {g : Ω → ℝ} {c : ℝ≥0} (hg : Measurable g)
    (hgseq_meas : ∀ n, Measurable (gseq n))
    (hsub : ∀ n, HasSubgaussianMGF (gseq n) c ν)
    (htend : ∀ x, Tendsto (fun n ↦ gseq n x) atTop (𝓝 (g x))) :
    HasSubgaussianMGF g c ν := by
  have hbound (t : ℝ) : ∫⁻ x, ENNReal.ofReal (exp (t * g x)) ∂ν ≤
      ENNReal.ofReal (exp (c * t ^ 2 / 2)) := by
    have hlim (x : Ω) : Tendsto (fun n ↦ ENNReal.ofReal (exp (t * gseq n x))) atTop
        (𝓝 (ENNReal.ofReal (exp (t * g x)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((continuous_exp.tendsto _).comp (tendsto_const_nhds.mul (htend x)))
    calc ∫⁻ x, ENNReal.ofReal (exp (t * g x)) ∂ν
        = ∫⁻ x, liminf (fun n ↦ ENNReal.ofReal (exp (t * gseq n x))) atTop ∂ν :=
          lintegral_congr fun x ↦ (hlim x).liminf_eq.symm
      _ ≤ liminf (fun n ↦ ∫⁻ x, ENNReal.ofReal (exp (t * gseq n x)) ∂ν) atTop :=
          lintegral_liminf_le (f := fun n x ↦ ENNReal.ofReal (exp (t * gseq n x)))
            fun n ↦ ENNReal.measurable_ofReal.comp ((hgseq_meas n).const_mul t).exp
      _ ≤ ⨆ n, ∫⁻ x, ENNReal.ofReal (exp (t * gseq n x)) ∂ν :=
          le_trans liminf_le_limsup limsup_le_iSup
      _ ≤ ENNReal.ofReal (exp (c * t ^ 2 / 2)) := iSup_le fun n ↦ by
          rw [← ofReal_integral_eq_lintegral_ofReal ((hsub n).integrable_exp_mul t)
            (.of_forall fun _ ↦ (exp_pos _).le)]
          exact ENNReal.ofReal_le_ofReal ((hsub n).mgf_le t)
  have hint (t : ℝ) : Integrable (fun x ↦ exp (t * g x)) ν := by
    have hlt : ∫⁻ x, ENNReal.ofReal (exp (t * g x)) ∂ν ≠ ∞ :=
      ((hbound t).trans_lt ENNReal.ofReal_lt_top).ne
    have hmeas : AEStronglyMeasurable (fun x ↦ ENNReal.ofReal (exp (t * g x))) ν :=
      (ENNReal.measurable_ofReal.comp (hg.const_mul t).exp).aestronglyMeasurable
    exact (integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hlt).congr
      (.of_forall fun x ↦ ENNReal.toReal_ofReal (exp_pos _).le)
  refine ⟨hint, fun t ↦ (ENNReal.ofReal_le_ofReal_iff (exp_pos _).le).mp ?_⟩
  rw [mgf, ofReal_integral_eq_lintegral_ofReal (hint t) (.of_forall fun _ ↦ (exp_pos _).le)]
  exact hbound t

private lemma clamp_lipschitz {X : Type*} [PseudoMetricSpace X] {f : X → ℝ}
    (hf : LipschitzWith 1 f) (n : ℕ) :
    LipschitzWith 1 (fun x ↦ max (-(n : ℝ)) (min (n : ℝ) (f x))) := by
  simpa using (LipschitzWith.const (-(n : ℝ))).max ((LipschitzWith.const (n : ℝ)).min hf)

private lemma abs_clamp_le_nat {u : ℝ} (n : ℕ) :
    |max (-(n : ℝ)) (min (n : ℝ) u)| ≤ n :=
  abs_le.mpr ⟨le_max_left _ _,
    max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩

private lemma abs_clamp_le_abs (u : ℝ) (n : ℕ) :
    |max (-(n : ℝ)) (min (n : ℝ) u)| ≤ |u| := by
  rw [abs_le]
  refine ⟨?_, max_le ((neg_nonpos.mpr (Nat.cast_nonneg n)).trans (abs_nonneg u))
      ((min_le_right _ _).trans (le_abs_self u))⟩
  rcases le_total |u| n with h | h
  · have h1 : -(n : ℝ) ≤ u := by linarith [neg_abs_le u]
    have h2 : u ≤ n := (le_abs_self u).trans h
    rw [min_eq_right h2, max_eq_right h1]
    exact neg_abs_le u
  · exact (neg_le_neg h).trans (le_max_left _ _)

end Helpers

section BobkovGotzeForward

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

private lemma hasSubgaussianMGF_of_hasTransportEntropy {ν : Measure X} [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 1 ν) {c : ℝ≥0} (hT : HasTransportEntropy ν c)
    {f : X → ℝ} (hf : LipschitzWith 1 f) :
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂ν) c ν := by
  have hf_int : Integrable f ν := hν.integrable_of_lipschitzWith hf
  let fn : ℕ → X → ℝ := fun n x ↦ max (-(n : ℝ)) (min (n : ℝ) (f x))
  let gn : ℕ → X → ℝ := fun n x ↦ fn n x - ∫ y, fn n y ∂ν
  have hfn_lip (n : ℕ) : LipschitzWith 1 (fn n) := clamp_lipschitz hf n
  have hgn_lip (n : ℕ) : LipschitzWith 1 (gn n) := by
    simpa using (hfn_lip n).sub (LipschitzWith.const _)
  have hfn_bdd (n : ℕ) (x : X) : |fn n x| ≤ n := abs_clamp_le_nat n
  have hfn_int (n : ℕ) (ρ : Measure X) [IsFiniteMeasure ρ] : Integrable (fn n) ρ :=
    .of_bound (hfn_lip n).continuous.aestronglyMeasurable n
      (.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hfn_bdd n x)
  have hgn_int (n : ℕ) (ρ : Measure X) [IsFiniteMeasure ρ] : Integrable (gn n) ρ :=
    (hfn_int n ρ).sub (integrable_const _)
  have hgn_mean (n : ℕ) : ∫ x, gn n x ∂ν = 0 := by
    rw [integral_sub (hfn_int n ν) (integrable_const _)]; simp
  have hgn_sub (n : ℕ) : HasSubgaussianMGF (gn n) c ν := by
    have hgn_abs (x : X) : |gn n x| ≤ 2 * (n : ℝ) := by
      have hm : |∫ y, fn n y ∂ν| ≤ n := by
        calc |∫ y, fn n y ∂ν| ≤ ∫ y, |fn n y| ∂ν := abs_integral_le_integral_abs
          _ ≤ ∫ _, (n : ℝ) ∂ν := integral_mono (hfn_int n ν).abs (integrable_const _) (hfn_bdd n)
          _ = n := by simp
      calc |gn n x| = |fn n x - ∫ y, fn n y ∂ν| := rfl
        _ ≤ |fn n x| + |∫ y, fn n y ∂ν| := abs_sub _ _
        _ ≤ n + n := add_le_add (hfn_bdd n x) hm
        _ = 2 * n := by ring
    have hexp_int (t : ℝ) : Integrable (fun x ↦ exp (t * gn n x)) ν :=
      .of_bound (((hgn_lip n).continuous.measurable.const_mul t).exp.aestronglyMeasurable)
        (exp (|t| * (2 * n))) (.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
          refine exp_le_exp.mpr ((le_abs_self _).trans ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hgn_abs x) (abs_nonneg t))
    refine ⟨hexp_int, fun t ↦ ?_⟩
    set φ : X → ℝ := fun x ↦ t * gn n x
    set μn : Measure X := ν.tilted φ
    set Zn : ℝ := ∫ x, exp (φ x) ∂ν
    have hZn_pos : 0 < Zn := integral_exp_pos (hexp_int t)
    have hμn_prob : IsProbabilityMeasure μn := isProbabilityMeasure_tilted (hexp_int t)
    have hμn_ac : μn ≪ ν := tilted_absolutelyContinuous ν φ
    have hφ_int_μn : Integrable φ μn := (hgn_int n μn).const_mul t
    have hllr_ae : llr μn ν =ᵐ[μn] fun x ↦ φ x - log Zn :=
      hμn_ac.ae_le (log_rnDeriv_tilted_left_self (hexp_int t))
    have hllr_int : Integrable (llr μn ν) μn :=
      (hφ_int_μn.sub (integrable_const _)).congr hllr_ae.symm
    have hkl_fin : klDiv μn ν ≠ ∞ := klDiv_ne_top hμn_ac hllr_int
    set u : ℝ := ∫ x, gn n x ∂μn
    have hkl_eq : (klDiv μn ν).toReal = t * u - log Zn := by
      rw [toReal_klDiv_of_measure_eq hμn_ac (by simp), integral_congr_ae hllr_ae,
        integral_sub hφ_int_μn (integrable_const _), integral_const_mul]
      simp [u]
    have hw1 : ENNReal.ofReal |u| ≤ TauCeti.wassersteinEDist 1 μn ν := by
      have hp := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one (hgn_lip n)
        (hgn_int n μn) (hgn_int n ν)
      have hn := TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one (hgn_lip n).neg
        (hgn_int n μn).neg (hgn_int n ν).neg
      simp only [hgn_mean n, sub_zero, Pi.neg_apply, integral_neg, neg_zero] at hp hn
      rcases le_total 0 u with hu | hu
      · rwa [abs_of_nonneg hu]
      · rwa [abs_of_nonpos hu]
    have hw_sq : u ^ 2 ≤ 2 * (c : ℝ) * (klDiv μn ν).toReal := by
      have hsq : ENNReal.ofReal (|u| ^ 2) ≤ 2 * (c : ℝ≥0∞) * klDiv μn ν := by
        rw [ENNReal.ofReal_pow (abs_nonneg u) 2]
        exact (pow_le_pow_left hw1 2).trans (hT μn hμn_prob hkl_fin)
      have htop : 2 * (c : ℝ≥0∞) * klDiv μn ν ≠ ∞ :=
        ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top) hkl_fin
      have hreal := (ENNReal.ofReal_le_iff_le_toReal htop).mp hsq
      simpa [sq_abs, ENNReal.toReal_mul] using hreal
    have hlog : log Zn ≤ (c : ℝ) * t ^ 2 / 2 := by
      rcases eq_or_ne c 0 with rfl | hc0
      · simp only [NNReal.coe_zero, mul_zero, zero_mul, zero_div] at hw_sq ⊢
        have hu0 : u = 0 := sq_eq_zero_iff.mp (le_antisymm hw_sq (sq_nonneg u))
        have hkl0 : 0 ≤ (klDiv μn ν).toReal := ENNReal.toReal_nonneg
        linarith [hkl_eq, mul_eq_zero_of_right t hu0]
      · have hcR : (0 : ℝ) < c := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc0)
        have hyoung : t * u ≤ (c : ℝ) * t ^ 2 / 2 + u ^ 2 / (2 * (c : ℝ)) := by
          have hmul : t * u ≤ |t| * |u| := by rw [← abs_mul]; exact le_abs_self _
          have hdiff : (c : ℝ) * t ^ 2 / 2 + u ^ 2 / (2 * (c : ℝ)) - |t| * |u| =
              (|t| * (c : ℝ) - |u|) ^ 2 / (2 * (c : ℝ)) := by
            rw [← sq_abs t, ← sq_abs u]; field_simp; ring
          linarith [div_nonneg (sq_nonneg (|t| * (c : ℝ) - |u|)) (by positivity : (0 : ℝ) ≤ 2 * c)]
        have hdiv_kl : u ^ 2 / (2 * (c : ℝ)) ≤ (klDiv μn ν).toReal := by
          rw [div_le_iff₀ (by positivity)]; linarith [hw_sq]
        linarith [hkl_eq]
    change Zn ≤ _
    rw [← exp_log hZn_pos]
    exact exp_le_exp.mpr hlog
  have hfn_tend (x : X) : Tendsto (fun n ↦ fn n x) atTop (𝓝 (f x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈|f x|⌉₊] with n hn
    have hle : |f x| ≤ n := (Nat.le_ceil |f x|).trans (Nat.cast_le.mpr hn)
    have h1 : -(n : ℝ) ≤ f x := by linarith [neg_abs_le (f x)]
    have h2 : f x ≤ n := (le_abs_self (f x)).trans hle
    simp [fn, min_eq_right h2, max_eq_right h1]
  have hint_tend : Tendsto (fun n ↦ ∫ y, fn n y ∂ν) atTop (𝓝 (∫ y, f y ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
      (fun n ↦ (hfn_lip n).continuous.aestronglyMeasurable) hf_int.norm
      (fun n ↦ .of_forall fun x ↦ by simpa [Real.norm_eq_abs] using abs_clamp_le_abs (f x) n)
      (.of_forall hfn_tend)
  exact hasSubgaussianMGF_of_tendsto (hf.continuous.measurable.sub measurable_const)
    (fun n ↦ (hgn_lip n).continuous.measurable) hgn_sub
    (fun x ↦ (hfn_tend x).sub hint_tend)

/-- If a probability measure `ν` with finite first moment on a pseudometric space with measurable
open sets satisfies `HasTransportEntropy ν c`, then every `K`-Lipschitz function `f : X → ℝ` has
`(K ^ 2 * c)`-sub-Gaussian centered moment-generating function under `ν`. -/
theorem HasTransportEntropy.hasSubgaussianMGF_of_lipschitzWith
    {ν : Measure X} [IsProbabilityMeasure ν] (hν : TauCeti.HasFiniteMoment 1 ν) {c K : ℝ≥0}
    (hT : HasTransportEntropy ν c) {f : X → ℝ} (hf : LipschitzWith K f) :
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂ν) (K ^ 2 * c) ν := by
  rcases eq_or_ne K 0 with rfl | hK0
  · obtain ⟨x₀⟩ := ν.nonempty_of_neZero
    have hconst (x : X) : f x = f x₀ := by
      have hd := hf.dist_le_mul x x₀
      simpa [Real.dist_eq, sub_eq_zero] using hd
    have hzero : (fun x ↦ f x - ∫ y, f y ∂ν) = fun _ ↦ 0 := by ext x; simp [hconst]
    rw [hzero]; simp
  · have hK_real : (K : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hK0
    have hscaled : LipschitzWith 1 (fun x ↦ (K : ℝ)⁻¹ * f x) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [Real.dist_eq, ← mul_sub, abs_mul, abs_inv, abs_of_nonneg K.coe_nonneg, ← Real.dist_eq,
          NNReal.coe_one, one_mul, inv_mul_le_iff₀ (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hK0))]
        exact hf.dist_le_mul x y
    have hsub1 := hasSubgaussianMGF_of_hasTransportEntropy hν hT hscaled
    have hmul : HasSubgaussianMGF
        (fun ω ↦ (K : ℝ) * ((K : ℝ)⁻¹ * f ω - ∫ y, (K : ℝ)⁻¹ * f y ∂ν)) (K ^ 2 * c) ν := by
      convert hsub1.const_mul (K : ℝ) using 2
      ext; rfl
    refine hmul.congr (.of_forall fun x ↦ ?_)
    simp only [integral_const_mul]
    field_simp

end BobkovGotzeForward

section BobkovGotze

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [StandardBorelSpace X]

private lemma hasTransportEntropy_of_forall_lipschitzWith_hasSubgaussianMGF {ν : Measure X}
    [IsProbabilityMeasure ν] (hν : TauCeti.HasFiniteMoment 1 ν) {c : ℝ≥0}
    (hsub : ∀ f : X → ℝ, LipschitzWith 1 f →
      HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂ν) c ν) :
    HasTransportEntropy ν c := by
  intro μ hμprob hkl
  obtain ⟨hμν, _⟩ := klDiv_ne_top_iff.mp hkl
  obtain ⟨x₀⟩ := ν.nonempty_of_neZero
  rcases eq_or_ne c 0 with rfl | hc0
  · have hae_const {f : X → ℝ} (hf : LipschitzWith 1 f) :
        ∀ᵐ x ∂μ, f x = ∫ y, f y ∂ν := by
      have h0 := (hsub f hf).ae_eq_zero_of_hasSubgaussianMGF_zero
      filter_upwards [hμν.ae_le h0] with x hx
      simp only [Pi.zero_apply, sub_eq_zero] at hx
      exact hx
    have hμ_mom : TauCeti.HasFiniteMoment 1 μ := by
      let R := ∫ y, dist x₀ y ∂ν
      refine TauCeti.hasFiniteMoment_def.mpr ⟨x₀, MeasureTheory.MemLp.of_eNorm_bound (C :=
        ENNReal.ofReal R)
        measurable_edist_right.aestronglyMeasurable ENNReal.ofReal_ne_top ?_⟩
      filter_upwards [hae_const (LipschitzWith.dist_right x₀)] with x hx
      simp only [eNorm_eq_self, edist_dist, hx]
      exact le_rfl
    rw [TauCeti.wassersteinEDist_one_eq_iSup hμ_mom hν]
    have hw0 : (⨆ (f : X → ℝ) (_ : LipschitzWith 1 f),
        ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν)) = 0 := by
      refine le_antisymm (iSup₂_le fun f hf ↦ ?_) zero_le
      have hfeq : ∫ x, f x ∂μ = ∫ y, f y ∂ν := by
        calc ∫ x, f x ∂μ = ∫ _, (∫ y, f y ∂ν) ∂μ := integral_congr_ae (hae_const hf)
          _ = ∫ y, f y ∂ν := by simp
      simp [hfeq]
    simp [hw0]
  · have hcR : (0 : ℝ) < c := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc0)
    have hμ_mom : TauCeti.HasFiniteMoment 1 μ := by
      let hn : ℕ → X → ℝ := fun n x ↦ min (dist x₀ x) n
      have hhn_lip (n : ℕ) : LipschitzWith 1 (hn n) := by
        simpa using (LipschitzWith.dist_right x₀).min (LipschitzWith.const (n : ℝ))
      have hdist_ν : Integrable (dist x₀) ν :=
        hν.integrable_of_lipschitzWith (LipschitzWith.dist_right x₀)
      let B : ℝ := (klDiv μ ν).toReal + (c : ℝ) / 2 + ∫ y, dist x₀ y ∂ν
      have hhn_bound (n : ℕ) : ∫⁻ x, ENNReal.ofReal (hn n x) ∂μ ≤ ENNReal.ofReal B := by
        have hhn_int (ρ : Measure X) [IsFiniteMeasure ρ] : Integrable (hn n) ρ :=
          .of_bound (hhn_lip n).continuous.aestronglyMeasurable n (.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (le_min dist_nonneg (Nat.cast_nonneg n))]
            exact min_le_right _ _)
        let gn : X → ℝ := fun x ↦ hn n x - ∫ y, hn n y ∂ν
        have hgn_μ : Integrable gn μ := (hhn_int μ).sub (integrable_const _)
        have hexp_ν : Integrable (fun x ↦ exp (gn x)) ν := by
          simpa using (hsub (hn n) (hhn_lip n)).integrable_exp_mul 1
        have hdv_real : ∫ x, gn x ∂μ - log (∫ x, exp (gn x) ∂ν) ≤ (klDiv μ ν).toReal :=
          (ENNReal.ofReal_le_iff_le_toReal hkl).mp
            (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := μ) (ν := ν) hgn_μ hexp_ν)
        have hcgf : log (∫ x, exp (gn x) ∂ν) ≤ (c : ℝ) / 2 := by
          simpa [cgf, mgf] using (hsub (hn n) (hhn_lip n)).cgf_le 1
        have hgn_int_eq : ∫ x, gn x ∂μ = ∫ x, hn n x ∂μ - ∫ y, hn n y ∂ν := by
          rw [integral_sub (hhn_int μ) (integrable_const _)]; simp
        have hν_le : ∫ y, hn n y ∂ν ≤ ∫ y, dist x₀ y ∂ν :=
          integral_mono (hhn_int ν) hdist_ν fun y ↦ min_le_left _ _
        rw [← ofReal_integral_eq_lintegral_ofReal (hhn_int μ)
          (.of_forall fun _ ↦ le_min dist_nonneg (Nat.cast_nonneg n))]
        exact ENNReal.ofReal_le_ofReal (by dsimp only [B]; linarith)
      rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
        one_ne_zero ENNReal.one_ne_top x₀ μ]
      have hsup_eq (x : X) :
          (⨆ n : ℕ, ENNReal.ofReal (hn n x)) = edist x₀ x ^ (1 : ℝ≥0∞).toReal := by
        rw [ENNReal.toReal_one, ENNReal.rpow_one, edist_dist]
        refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)) ?_
        refine le_iSup_of_le ⌈dist x₀ x⌉₊ (le_of_eq ?_)
        simp [hn, min_eq_left (Nat.le_ceil _)]
      have hlin : ∫⁻ x, edist x₀ x ^ (1 : ℝ≥0∞).toReal ∂μ ≤ ENNReal.ofReal B := by
        simp_rw [← hsup_eq]
        rw [lintegral_iSup' (fun n ↦ (hhn_lip n).continuous.measurable.ennreal_ofReal.aemeasurable)
          (ae_of_all _ fun x m n hmn ↦
            ENNReal.ofReal_le_ofReal (min_le_min_left _ (Nat.cast_le.mpr hmn)))]
        exact iSup_le hhn_bound
      exact (hlin.trans_lt ENNReal.ofReal_lt_top).ne
    set K : ℝ := 2 * (c : ℝ) * (klDiv μ ν).toReal
    have hK0 : 0 ≤ K := by positivity
    have hw_le : TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal √K := by
      rw [TauCeti.wassersteinEDist_one_eq_iSup hμ_mom hν]
      refine iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal ?_
      set Δ : ℝ := ∫ x, f x ∂μ - ∫ x, f x ∂ν
      let g : X → ℝ := fun x ↦ f x - ∫ y, f y ∂ν
      set t : ℝ := Δ / (c : ℝ)
      have htg_μ : Integrable (fun x ↦ t * g x) μ :=
        ((hμ_mom.integrable_of_lipschitzWith hf).sub (integrable_const _)).const_mul t
      have hexp_ν : Integrable (fun x ↦ exp (t * g x)) ν :=
        (hsub f hf).integrable_exp_mul t
      have hdv := (ENNReal.ofReal_le_iff_le_toReal hkl).mp
        (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv (μ := μ) (ν := ν) htg_μ hexp_ν)
      have hcgf : log (∫ x, exp (t * g x) ∂ν) ≤ (c : ℝ) * t ^ 2 / 2 :=
        (hsub f hf).cgf_le t
      have hint_tg : ∫ x, t * g x ∂μ = t * Δ := by
        rw [integral_const_mul, integral_sub (hμ_mom.integrable_of_lipschitzWith hf)
          (integrable_const _)]
        simp [Δ]
      have hquad : t * Δ - (c : ℝ) * t ^ 2 / 2 ≤ (klDiv μ ν).toReal := by linarith
      have hsq : Δ ^ 2 ≤ K := by
        have hcalc : t * Δ - (c : ℝ) * t ^ 2 / 2 = Δ ^ 2 / (2 * (c : ℝ)) := by
          simp only [t]; field_simp; ring
        rw [hcalc, div_le_iff₀ (by positivity)] at hquad
        linarith [show 2 * (c : ℝ) * (klDiv μ ν).toReal = K from rfl]
      exact Real.le_sqrt_of_sq_le hsq
    calc TauCeti.wassersteinEDist 1 μ ν ^ 2
        ≤ ENNReal.ofReal √K ^ 2 := pow_le_pow_left hw_le 2
      _ = ENNReal.ofReal (√K ^ 2) := (ENNReal.ofReal_pow (sqrt_nonneg K) 2).symm
      _ = ENNReal.ofReal K := by rw [sq_sqrt hK0]
      _ = 2 * (c : ℝ≥0∞) * klDiv μ ν := by
          simp only [K]
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two,
            ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hkl]

/-- **Bobkov–Götze equivalence**: for a probability measure `ν` with finite first moment on a
second-countable pseudometric space equipped with a standard Borel `σ`-algebra containing the open
sets, `ν` satisfies `HasTransportEntropy ν c` if and only if every `1`-Lipschitz function
`f : X → ℝ` has `c`-sub-Gaussian centered moment-generating function under `ν`. -/
theorem hasTransportEntropy_iff_forall_lipschitzWith_hasSubgaussianMGF
    {ν : Measure X} [IsProbabilityMeasure ν] (hν : TauCeti.HasFiniteMoment 1 ν) {c : ℝ≥0} :
    HasTransportEntropy ν c ↔
      ∀ f : X → ℝ, LipschitzWith 1 f →
        HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂ν) c ν :=
  ⟨fun hT _ hf ↦ hasSubgaussianMGF_of_hasTransportEntropy hν hT hf,
    hasTransportEntropy_of_forall_lipschitzWith_hasSubgaussianMGF hν⟩

/-- **Bobkov–Götze equivalence (explicit Laplace-transform form)**: under the hypotheses of
`hasTransportEntropy_iff_forall_lipschitzWith_hasSubgaussianMGF`, `HasTransportEntropy ν c` holds if
and only if for every `1`-Lipschitz function `f : X → ℝ` and every `t : ℝ`,
`x ↦ exp (t * (f x - ∫ y, f y ∂ν))` is `ν`-integrable and its integral is at most
`exp (c * t ^ 2 / 2)`. -/
theorem hasTransportEntropy_iff_forall_lipschitzWith_integral_exp_le
    {ν : Measure X} [IsProbabilityMeasure ν] (hν : TauCeti.HasFiniteMoment 1 ν) {c : ℝ≥0} :
    HasTransportEntropy ν c ↔
      ∀ f : X → ℝ, LipschitzWith 1 f → ∀ t : ℝ,
        Integrable (fun x ↦ exp (t * (f x - ∫ y, f y ∂ν))) ν ∧
          ∫ x, exp (t * (f x - ∫ y, f y ∂ν)) ∂ν ≤ exp (c * t ^ 2 / 2) := by
  rw [hasTransportEntropy_iff_forall_lipschitzWith_hasSubgaussianMGF hν]
  exact ⟨fun h f hf t ↦ ⟨(h f hf).integrable_exp_mul t, (h f hf).mgf_le t⟩,
    fun h f hf ↦ ⟨fun t ↦ (h f hf t).1, fun t ↦ (h f hf t).2⟩⟩

end BobkovGotze

/-! ### Bounded-diameter Marton inequality -/

section Marton

private lemma nonempty_and_ae_mem_of_measure_diff_eq_zero {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsProbabilityMeasure ν] {S : Set X} (hS : ν (univ \ S) = 0) :
    S.Nonempty ∧ ∀ᵐ x ∂ν, x ∈ S := by
  refine ⟨?_, ?_⟩
  · by_contra h_empty
    rw [not_nonempty_iff_eq_empty.mp h_empty, sdiff_empty, measure_univ] at hS
    exact one_ne_zero hS
  · rw [ae_iff]
    have hset : {x : X | x ∉ S} = univ \ S := by ext; simp
    rwa [hset]

/-- If a probability measure `ν` on a pseudometric space with measurable open sets gives zero mass
to `univ \ S` where `S` has diameter at most `D`, then `ν` has finite `p`-moment for every
`p : ℝ≥0∞`. -/
theorem hasFiniteMoment_of_measure_diff_eq_zero_of_dist_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {S : Set X} {D : ℝ≥0} (hS : ν (univ \ S) = 0) (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D)
    (p : ℝ≥0∞) : TauCeti.HasFiniteMoment p ν := by
  obtain ⟨⟨s₀, _⟩, hS_ae⟩ := nonempty_and_ae_mem_of_measure_diff_eq_zero hS
  exact TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded s₀
    (Metric.isBounded_iff.mpr ⟨D, fun x hx y hy ↦ hD x hx y hy⟩) hS_ae

/-- By Hoeffding's lemma, if a probability measure `ν` on a pseudometric space with measurable open
sets gives zero mass to `univ \ S` where `S` has diameter at most `D`, then every `1`-Lipschitz
function `f : X → ℝ` has `(D ^ 2 / 4)`-sub-Gaussian centered moment-generating function under `ν`.
-/
theorem hasSubgaussianMGF_of_measure_diff_eq_zero_of_dist_le {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {S : Set X} {D : ℝ≥0} (hS : ν (univ \ S) = 0) (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D)
    {f : X → ℝ} (hf : LipschitzWith 1 f) :
    HasSubgaussianMGF (fun x ↦ f x - ∫ y, f y ∂ν) (D ^ 2 / 4) ν := by
  obtain ⟨⟨s₀, hs₀⟩, hS_ae⟩ := nonempty_and_ae_mem_of_measure_diff_eq_zero hS
  have hlip_dist {x y : X} (hx : x ∈ S) (hy : y ∈ S) : |f x - f y| ≤ D := by
    have h1 := hf.dist_le_mul x y
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at h1
    exact h1.trans (hD x hx y hy)
  have h_nonempty : (f '' S).Nonempty := ⟨f s₀, s₀, hs₀, rfl⟩
  have h_bdd : BddBelow (f '' S) := ⟨f s₀ - D, by
    rintro _ ⟨y, hy, rfl⟩
    linarith [(abs_le.mp (hlip_dist hs₀ hy)).2]⟩
  set a : ℝ := sInf (f '' S)
  have hIcc : ∀ᵐ x ∂ν, f x ∈ Icc a (a + D) := by
    filter_upwards [hS_ae] with x hx
    refine ⟨csInf_le h_bdd ⟨x, hx, rfl⟩, ?_⟩
    have hle : f x - D ≤ a := le_csInf h_nonempty <| by
      rintro _ ⟨y, hy, rfl⟩
      linarith [(abs_le.mp (hlip_dist hx hy)).2]
    linarith
  have hhoeff := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc hf.continuous.aemeasurable hIcc
  have hc_eq : (‖(a + (D : ℝ)) - a‖₊ / 2) ^ 2 = D ^ 2 / 4 := by
    rw [add_sub_cancel_left, NNReal.nnNorm_eq]; ring
  rwa [hc_eq] at hhoeff

variable {X : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [StandardBorelSpace X]

/-- **Bounded-diameter Marton transportation–entropy inequality**: if `ν` is a probability measure
concentrated on `S` (`ν (univ \ S) = 0`) of diameter at most `D : ℝ≥0`, then `ν` satisfies
`HasTransportEntropy ν (D ^ 2 / 4)`. -/
theorem hasTransportEntropy_of_measure_diff_eq_zero_of_dist_le
    {ν : Measure X} [IsProbabilityMeasure ν] {S : Set X} {D : ℝ≥0}
    (hS : ν (univ \ S) = 0) (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    HasTransportEntropy ν (D ^ 2 / 4) :=
  (hasTransportEntropy_iff_forall_lipschitzWith_hasSubgaussianMGF
    (hasFiniteMoment_of_measure_diff_eq_zero_of_dist_le hS hD 1)).mpr
    fun _ hf ↦ hasSubgaussianMGF_of_measure_diff_eq_zero_of_dist_le hS hD hf

/-- Explicit `W₁²` form of Marton's bounded-diameter inequality: when `ν (univ \ S) = 0` with
diameter at most `D : ℝ≥0`, every probability measure `μ` with `klDiv μ ν ≠ ∞` satisfies
`TauCeti.wassersteinEDist 1 μ ν ^ 2 ≤ (D ^ 2 / 2 : ℝ≥0) * klDiv μ ν`. -/
theorem wassersteinEDist_sq_le_of_measure_diff_eq_zero_of_dist_le
    {ν : Measure X} [IsProbabilityMeasure ν] {S : Set X} {D : ℝ≥0}
    (hS : ν (univ \ S) = 0) (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D)
    (μ : Measure X) [IsProbabilityMeasure μ] (hkl : klDiv μ ν ≠ ∞) :
    TauCeti.wassersteinEDist 1 μ ν ^ 2 ≤ ((D ^ 2 / 2 : ℝ≥0) : ℝ≥0∞) * klDiv μ ν := by
  refine ((hasTransportEntropy_of_measure_diff_eq_zero_of_dist_le hS hD).wassersteinEDist_sq_le
    μ hkl).trans_eq ?_
  have hcoef : (2 : ℝ≥0∞) * ((D ^ 2 / 4 : ℝ≥0) : ℝ≥0∞) = ((D ^ 2 / 2 : ℝ≥0) : ℝ≥0∞) := by
    change ((2 * (D ^ 2 / 4) : ℝ≥0) : ℝ≥0∞) = _; congr 1; ext; push_cast; ring
  rw [hcoef]

/-- Real-parameter convenience form of `hasTransportEntropy_of_measure_diff_eq_zero_of_dist_le` for
`D : ℝ` with `0 ≤ D`. -/
theorem hasTransportEntropy_of_measure_diff_eq_zero_of_dist_le_real
    {ν : Measure X} [IsProbabilityMeasure ν] {S : Set X} {D : ℝ} (hD₀ : 0 ≤ D)
    (hS : ν (univ \ S) = 0) (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    HasTransportEntropy ν (Real.toNNReal D ^ 2 / 4) :=
  hasTransportEntropy_of_measure_diff_eq_zero_of_dist_le hS fun x hx y hy ↦ by
    rw [Real.coe_toNNReal D hD₀]
    exact hD x hx y hy

/-- Real-parameter convenience form of
`wassersteinEDist_sq_le_of_measure_diff_eq_zero_of_dist_le` for `D : ℝ` with `0 ≤ D`. -/
theorem wassersteinEDist_sq_le_of_measure_diff_eq_zero_of_dist_le_real
    {ν : Measure X} [IsProbabilityMeasure ν] {S : Set X} {D : ℝ} (hD₀ : 0 ≤ D)
    (hS : ν (univ \ S) = 0) (hD : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D)
    (μ : Measure X) [IsProbabilityMeasure μ] (hkl : klDiv μ ν ≠ ∞) :
    TauCeti.wassersteinEDist 1 μ ν ^ 2 ≤ ENNReal.ofReal (D ^ 2 / 2) * klDiv μ ν := by
  have h := wassersteinEDist_sq_le_of_measure_diff_eq_zero_of_dist_le
    (D := Real.toNNReal D) hS (fun x hx y hy ↦ by rw [Real.coe_toNNReal D hD₀]; exact hD x hx y hy)
    μ hkl
  refine h.trans_eq ?_
  congr 1; rw [← ENNReal.ofReal_coe_nnreal]; congr 1; push_cast; rw [Real.coe_toNNReal D hD₀]

end Marton

/-! ### Standard and univariate Gaussian transportation–entropy inequalities -/

section Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- On a finite-dimensional real inner product space `E`, `ProbabilityTheory.stdGaussian E` has
finite `p`-moment for every finite exponent `p ≠ ∞`. -/
theorem hasFiniteMoment_stdGaussian (p : ℝ≥0∞) (hp : p ≠ ∞) :
    TauCeti.HasFiniteMoment p (stdGaussian E) := by
  refine TauCeti.hasFiniteMoment_def.mpr ⟨0, ?_⟩
  have hid : MemLp id p (stdGaussian E) := IsGaussian.memLp_id (stdGaussian E) p hp
  exact (memLp_congr_eNorm hid.aestronglyMeasurable measurable_edist_right.aestronglyMeasurable
    (.of_forall fun y ↦ by simp [eDist_eq_eNorm_sub])).mp hid

/-- **Standard Gaussian `L¹` transportation–entropy inequality**: on a finite-dimensional real inner
product space `E`, `ProbabilityTheory.stdGaussian E` satisfies
`HasTransportEntropy (stdGaussian E) (NNReal.pi ^ 2 / 4)`. -/
theorem hasTransportEntropy_stdGaussian :
    HasTransportEntropy (stdGaussian E) (NNReal.pi ^ 2 / 4) :=
  (hasTransportEntropy_iff_forall_lipschitzWith_hasSubgaussianMGF
    (hasFiniteMoment_stdGaussian 1 ENNReal.one_ne_top)).mpr fun _ hf ↦ by
    simpa using hf.hasSubgaussianMGF_stdGaussian_sub_integral

private lemma stdGaussian_real_eq_gaussianReal : stdGaussian ℝ = gaussianReal 0 1 := by
  apply Measure.ext_of_charFun
  ext t
  simp only [charFun_stdGaussian, Real.norm_eq_abs, charFun_gaussianReal, Complex.ofReal_zero,
    mul_zero, zero_mul, NNReal.coe_one, Complex.ofReal_one, one_mul, zero_sub]
  congr 1; norm_cast; rw [sq_abs, neg_div]

/-- Every univariate Gaussian probability measure `gaussianReal m v` (`m : ℝ`, `v : ℝ≥0`) satisfies
`HasTransportEntropy (gaussianReal m v) (NNReal.pi ^ 2 / 4 * v)`. -/
theorem hasTransportEntropy_gaussianReal (m : ℝ) (v : ℝ≥0) :
    HasTransportEntropy (gaussianReal m v) (NNReal.pi ^ 2 / 4 * v) := by
  have h01 : HasTransportEntropy (gaussianReal 0 1) (NNReal.pi ^ 2 / 4) :=
    stdGaussian_real_eq_gaussianReal ▸ hasTransportEntropy_stdGaussian (E := ℝ)
  let g : ℝ → ℝ := (m + ·) ∘ ((v.sqrt : ℝ) * ·)
  have hg_meas : Measurable g := (measurable_const_add m).comp (measurable_const_mul (v.sqrt : ℝ))
  have hg_lip : LipschitzWith v.sqrt g :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [g, Function.comp_apply, Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
        abs_of_nonneg v.sqrt.coe_nonneg, le_rfl]
  have hmap_eq : (gaussianReal 0 1).map g = gaussianReal m v := by
    rw [← Measure.map_map (measurable_const_add m) (measurable_const_mul (v.sqrt : ℝ)),
      gaussianReal_map_const_mul, gaussianReal_map_const_add, mul_zero, zero_add, mul_one]
    congr 1; ext; simp
  have hpush := h01.map measurable_edist hg_meas hg_lip
  rw [hmap_eq, NNReal.sq_sqrt, mul_comm] at hpush
  exact hpush

end Gaussian

/-! ### Sharp Rademacher calibration and nontriviality witnesses -/

section Rademacher

private lemma isProbabilityMeasure_twoPoint {X : Type*} [MeasurableSpace X] (x y : X) :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0) • Measure.dirac x + (2⁻¹ : ℝ≥0) • Measure.dirac y) where
  measure_univ := by
    rw [add_apply, smul_apply, smul_apply, measure_univ, measure_univ, ENNReal.smul_def,
      smul_eq_mul, mul_one, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat, ← one_div]
    exact ENNReal.add_halves 1

private lemma hasTransportEntropy_twoPoint {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X] (x y : X) :
    HasTransportEntropy ((2⁻¹ : ℝ≥0) • Measure.dirac x + (2⁻¹ : ℝ≥0) • Measure.dirac y)
      (nnDist x y ^ 2 / 4) := by
  let ν : Measure X := (2⁻¹ : ℝ≥0) • Measure.dirac x + (2⁻¹ : ℝ≥0) • Measure.dirac y
  have : IsProbabilityMeasure ν := isProbabilityMeasure_twoPoint x y
  have hS : ν (univ \ ({x, y} : Set X)) = 0 := by
    have hmeas : MeasurableSet (univ \ ({x, y} : Set X)) :=
      MeasurableSet.univ.diff ((measurableSet_singleton x).union (measurableSet_singleton y))
    simp [ν, Measure.dirac_apply' _ hmeas]
  refine hasTransportEntropy_of_measure_diff_eq_zero_of_dist_le hS fun u hu v hv ↦ ?_
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [dist_comm]

private lemma klDiv_dirac_twoPoint {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    {x y : X} (hxy : x ≠ y) :
    klDiv (Measure.dirac x) ((2⁻¹ : ℝ≥0) • Measure.dirac x + (2⁻¹ : ℝ≥0) • Measure.dirac y) =
      ENNReal.ofReal (log 2) := by
  let ν : Measure X := (2⁻¹ : ℝ≥0) • Measure.dirac x + (2⁻¹ : ℝ≥0) • Measure.dirac y
  have : IsProbabilityMeasure ν := isProbabilityMeasure_twoPoint x y
  have hν_x : ν {x} = (2⁻¹ : ℝ≥0∞) := by
    rw [add_apply, smul_apply, smul_apply, Measure.dirac_apply_of_mem (mem_singleton x),
      Measure.dirac_apply' y (measurableSet_singleton x),
      indicator_of_notMem (by simpa using hxy.symm)]
    simp [ENNReal.smul_def]
  have hac : Measure.dirac x ≪ ν := by
    intro s hs
    rw [add_apply, smul_apply, add_eq_zero] at hs
    have h0 := hs.1
    rw [ENNReal.smul_def, smul_eq_mul, mul_eq_zero] at h0
    exact h0.resolve_left (by simp)
  have hllr_int : Integrable (llr (Measure.dirac x) ν) (Measure.dirac x) :=
    integrable_dirac (by simp)
  rw [klDiv_of_ac_of_integrable hac hllr_int, integral_dirac,
    Measure.llr_eq_log_real_div_real_singleton (Measure.dirac x) ν x
      (by rw [hν_x]; simp) (by rw [hν_x]; simp)]
  have hνrx : ν.real {x} = 2⁻¹ := by rw [Measure.real, hν_x]; norm_num
  have hdrx : (Measure.dirac x).real {x} = 1 := by simp [Measure.real]
  simp only [probReal_univ, add_sub_cancel_right, hdrx, hνrx]
  congr 2
  norm_num

private lemma wassersteinEDist_one_dirac_twoPoint {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (x y : X) :
    TauCeti.wassersteinEDist 1 (Measure.dirac x)
        ((2⁻¹ : ℝ≥0) • Measure.dirac x + (2⁻¹ : ℝ≥0) • Measure.dirac y) =
      (2⁻¹ : ℝ≥0∞) * edist x y := by
  let ν : Measure X := (2⁻¹ : ℝ≥0) • Measure.dirac x + (2⁻¹ : ℝ≥0) • Measure.dirac y
  have : IsProbabilityMeasure ν := isProbabilityMeasure_twoPoint x y
  have hmeas : Measurable (fun z : X ↦ edist x z) := measurable_edist_right
  rw [TauCeti.wassersteinEDist_dirac_left measurable_edist 1 x ν,
    eLpNorm_one_eq_lintegral_eNorm]
  swap; · exact hmeas.aestronglyMeasurable
  simp only [eNorm_eq_self, ν, lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac' _ hmeas, edist_self, ENNReal.smul_def, smul_eq_mul,
    mul_zero, zero_add, ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat]

private lemma not_hasTransportEntropy_twoPoint {X : Type*} [MetricSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] {x y : X} (hxy : x ≠ y) :
    ¬ HasTransportEntropy ((2⁻¹ : ℝ≥0) • Measure.dirac x + (2⁻¹ : ℝ≥0) • Measure.dirac y)
        (nnDist x y ^ 2 / 8) := by
  have hkl_eq := klDiv_dirac_twoPoint hxy
  have hw_eq := wassersteinEDist_one_dirac_twoPoint x y
  intro hT
  have hle := hT (Measure.dirac x) inferInstance (by rw [hkl_eq]; exact ENNReal.ofReal_ne_top)
  rw [hw_eq, hkl_eq, eDist_nnDist] at hle
  have hd_pos : 0 < dist x y := dist_pos.mpr hxy
  have hlhs : ((2⁻¹ : ℝ≥0∞) * (nnDist x y : ℝ≥0∞)) ^ 2 =
      ENNReal.ofReal (dist x y ^ 2 / 4) := by
    have hcoe : (2⁻¹ : ℝ≥0∞) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by simp
    rw [hcoe, ← ENNReal.coe_mul, ← ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal]
    congr 1
    push_cast [coe_nnDist]
    ring
  have hrhs : 2 * ((nnDist x y ^ 2 / 8 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (log 2) =
      ENNReal.ofReal (dist x y ^ 2 / 4 * log 2) := by
    have h2 : (2 : ℝ≥0∞) * ((nnDist x y ^ 2 / 8 : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal (dist x y ^ 2 / 4) := by
      change ((2 * (nnDist x y ^ 2 / 8) : ℝ≥0) : ℝ≥0∞) = _
      rw [← ENNReal.ofReal_coe_nnreal]; congr 1; push_cast [coe_nnDist]; ring
    rw [h2, ← ENNReal.ofReal_mul (by positivity)]
  rw [hlhs, hrhs] at hle
  have hreal : dist x y ^ 2 / 4 ≤ dist x y ^ 2 / 4 * log 2 :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (log_nonneg (by norm_num)))).mp hle
  have hlog2_lt : log 2 < 1 := by
    rw [log_lt_iff_lt_exp zero_lt_two]
    linarith [add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  nlinarith [sq_pos_of_pos hd_pos]

private lemma rademacherMeasure_eq_twoPoint :
    TauCeti.Probability.rademacherMeasure =
      (2⁻¹ : ℝ≥0) • Measure.dirac (1 : ℝ) + (2⁻¹ : ℝ≥0) • Measure.dirac (-1 : ℝ) := by
  rw [TauCeti.Probability.rademacherMeasure_eq, add_comm]
  simp [ENNReal.smul_def, one_div]

/-- The `1`-Wasserstein distance between `δ₁` and `TauCeti.Probability.rademacherMeasure` equals
`1`. -/
theorem wassersteinEDist_one_dirac_one_rademacherMeasure :
    TauCeti.wassersteinEDist 1 (Measure.dirac 1) TauCeti.Probability.rademacherMeasure = 1 := by
  rw [rademacherMeasure_eq_twoPoint, wassersteinEDist_one_dirac_twoPoint, edist_dist, Real.dist_eq,
    show |(1 : ℝ) - -1| = 2 by norm_num, ENNReal.ofReal_ofNat]
  exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top

/-- The relative entropy of `δ₁` with respect to `TauCeti.Probability.rademacherMeasure` equals
`log 2`. -/
theorem klDiv_dirac_one_rademacherMeasure :
    klDiv (Measure.dirac 1) TauCeti.Probability.rademacherMeasure = ENNReal.ofReal (log 2) := by
  rw [rademacherMeasure_eq_twoPoint]
  exact klDiv_dirac_twoPoint (by norm_num)

/-- The symmetric Rademacher probability measure on `ℝ` satisfies `T₁(1)`. -/
theorem hasTransportEntropy_rademacherMeasure :
    HasTransportEntropy TauCeti.Probability.rademacherMeasure 1 := by
  have h := hasTransportEntropy_twoPoint (1 : ℝ) (-1)
  have hd : nnDist (1 : ℝ) (-1) ^ 2 / 4 = 1 := by
    ext; simp only [NNReal.coe_div, NNReal.coe_pow, coe_nnDist, Real.dist_eq]; norm_num
  rwa [← rademacherMeasure_eq_twoPoint, hd] at h

/-- Sharpness of the Rademacher constant: `TauCeti.Probability.rademacherMeasure` does not satisfy
`T₁(1 / 2)`. -/
theorem not_hasTransportEntropy_rademacherMeasure_half :
    ¬ HasTransportEntropy TauCeti.Probability.rademacherMeasure (2⁻¹ : ℝ≥0) := by
  have h := not_hasTransportEntropy_twoPoint (show (1 : ℝ) ≠ -1 by norm_num)
  have hd : nnDist (1 : ℝ) (-1) ^ 2 / 8 = (2⁻¹ : ℝ≥0) := by
    ext; simp only [NNReal.coe_div, NNReal.coe_pow, coe_nnDist, Real.dist_eq]; norm_num
  rwa [← rademacherMeasure_eq_twoPoint, hd] at h

/-- On every nontrivial second-countable metric space equipped with a standard Borel `σ`-algebra,
there exists a non-Dirac probability measure satisfying `HasTransportEntropy` with a positive
constant. -/
theorem exists_hasTransportEntropy {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [StandardBorelSpace X] [Nontrivial X] :
    ∃ (ν : Measure X) (c : ℝ≥0),
      IsProbabilityMeasure ν ∧ (∀ z : X, ν ≠ Measure.dirac z) ∧ HasTransportEntropy ν c := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  let ν : Measure X := (2⁻¹ : ℝ≥0) • Measure.dirac x + (2⁻¹ : ℝ≥0) • Measure.dirac y
  refine ⟨ν, nnDist x y ^ 2 / 4, isProbabilityMeasure_twoPoint x y, fun z hz ↦ ?_,
    hasTransportEntropy_twoPoint x y⟩
  have heq_of_pos {u : X} (hu : ν {u} ≠ 0) : u = z := by
    by_contra huz
    exact hu (by rw [hz, Measure.dirac_apply' z (measurableSet_singleton u)]; simp [Ne.symm huz])
  have hzx : x = z := heq_of_pos (by
    rw [add_apply, smul_apply, Measure.dirac_apply_of_mem (mem_singleton x)]; simp)
  have hzy : y = z := heq_of_pos (by
    rw [add_apply, add_comm, smul_apply, Measure.dirac_apply_of_mem (mem_singleton y)]; simp)
  exact hxy (hzx.trans hzy.symm)

/-- On every nontrivial second-countable metric space equipped with its Borel `σ`-algebra, there
exists a probability measure and a strictly positive constant `0 < c` failing
`HasTransportEntropy ν c`. -/
theorem exists_not_hasTransportEntropy {X : Type*} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [Nontrivial X] :
    ∃ (ν : Measure X) (c : ℝ≥0),
      IsProbabilityMeasure ν ∧ 0 < c ∧ ¬ HasTransportEntropy ν c := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hd : 0 < nnDist x y := by
    rw [← NNReal.coe_pos, coe_nnDist]
    exact dist_pos.mpr hxy
  exact ⟨(2⁻¹ : ℝ≥0) • Measure.dirac x + (2⁻¹ : ℝ≥0) • Measure.dirac y, nnDist x y ^ 2 / 8,
    isProbabilityMeasure_twoPoint x y, by positivity, not_hasTransportEntropy_twoPoint hxy⟩

end Rademacher

end InformationTheory
