module

public import PaperLib.InformationTheory.FDivergence.Basic
public import PaperLib.InformationTheory.Renyi.DataProcessing
public import Mathlib.Probability.Distributions.Bernoulli

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.MeanInequalities

/-!
# Amari Delta Information Separations

Measure-theoretic and density-level Amari $\delta$-information separations
$D^{(\delta)}(P \Vert Q)$ and $D^{(\delta)}(f \Vert f_0; \mu)$ on general measurable spaces,
with pointwise Young inequalities, nonnegativity, almost-everywhere and measure-level positive
definiteness, $\delta \leftrightarrow 1 - \delta$ skew-symmetry, normalized density overlap
identities, exact bridges to Hellinger integrals, squared Hellinger distances, and Csiszár
$f$-divergences, Markov-morphism data processing, Blackwell mutual-kernel sufficiency invariance,
and an explicit Bernoulli non-vacuity witness on `Bool`.

## Main definitions

* `PaperLib.InformationTheory.deltaDivDensity`, `PaperLib.InformationTheory.deltaDivDensity_def`,
  `PaperLib.InformationTheory.deltaDivDensity_self`: density-level Amari $\delta$-information
  separation and self-vanishing.
* `PaperLib.InformationTheory.deltaDiv`, `PaperLib.InformationTheory.deltaDiv_def`,
  `PaperLib.InformationTheory.deltaDiv_self`: measure-level Amari $\delta$-information separation
  and self-vanishing.
* `PaperLib.InformationTheory.deltaGen`, `PaperLib.InformationTheory.deltaGen_def`,
  `PaperLib.InformationTheory.deltaGen_one`: scalar Csiszár $f$-divergence generator
  $f_\delta(t) = (\delta t + (1 - \delta) - t^\delta) / (\delta(1 - \delta))$.

## Main results

* `PaperLib.InformationTheory.rpow_mul_rpow_le_linear_comb`,
  `PaperLib.InformationTheory.rpow_mul_rpow_eq_linear_comb_iff`: pointwise Young inequality and
  equality characterization for $\delta \in (0, 1)$.
* `PaperLib.InformationTheory.deltaDivDensity_nonneg`,
  `PaperLib.InformationTheory.deltaDivDensity_eq_zero_iff`,
  `PaperLib.InformationTheory.deltaDiv_nonneg`,
  `PaperLib.InformationTheory.deltaDiv_le_inv_mul_one_sub`,
  `PaperLib.InformationTheory.deltaDiv_eq_zero_iff`: nonnegativity, upper bound, and definiteness
  for densities and probability measures.
* `PaperLib.InformationTheory.deltaDivDensity_one_sub`,
  `PaperLib.InformationTheory.deltaDiv_one_sub`,
  `PaperLib.InformationTheory.deltaDivDensity_eq_one_sub_integral_div`: skew-symmetry under
  $\delta \mapsto 1 - \delta$ and normalized density overlap representation.
* `PaperLib.InformationTheory.deltaDiv_eq_one_sub_hellingerIntegral_div`,
  `PaperLib.InformationTheory.deltaDiv_half_eq_four_mul_toReal_ehellingerSq`,
  `PaperLib.InformationTheory.ofReal_deltaDiv_half_eq_four_mul_ehellingerSq`,
  `PaperLib.InformationTheory.deltaDiv_half_eq_two_mul_hellingerSq`,
  `PaperLib.InformationTheory.fDiv_deltaGen_eq_deltaDiv`,
  `PaperLib.InformationTheory.fDiv_deltaGen`,
  `PaperLib.InformationTheory.deltaDiv_eq_deltaDivDensity`: exact bridges to `hellingerIntegral`,
  `ehellingerSq`, `hellingerSq`, `fDiv`, and `deltaDivDensity`.
* `PaperLib.InformationTheory.deltaDiv_map_le`,
  `PaperLib.InformationTheory.deltaDiv_map_measurableEquiv`,
  `PaperLib.InformationTheory.deltaDiv_trim_le`,
  `PaperLib.InformationTheory.deltaDiv_compProd_left`,
  `PaperLib.InformationTheory.deltaDiv_comp_right_le`,
  `PaperLib.InformationTheory.deltaDiv_eq_of_mutual_kernel`: data-processing inequalities under
  measurable maps, sub-$\sigma$-algebras, and Markov kernels, isometric dilation, and Blackwell
  mutual-kernel sufficiency invariance.
* `PaperLib.InformationTheory.deltaDiv_bernoulli_quarter_half`: explicit non-vacuity witness on
  `Bool`.

## References

* S.-i. Amari, *$\alpha$-Divergence Is Unique, Belonging to Both $f$-Divergence and Bregman
  Divergence Classes*, IEEE Transactions on Information Theory **55** (2009), no. 11, 4925–4931
  (DOI `10.1109/tit.2009.2030485`).
* S.-i. Amari and H. Nagaoka, *Methods of Information Geometry*, Translations of Mathematical
  Monographs **191**, American Mathematical Society, 2007 (DOI `10.1090/mmono/191`).
* F. Liese and I. Vajda, *On Divergences and Informations in Statistics and Information Theory*,
  IEEE Transactions on Information Theory **52** (2006), no. 10, 4394–4412
  (DOI `10.1109/tit.2006.881731`).
* Carlos C. Rodriguez, *Robust Sequential Tracking via Bounded Information Geometry and
  Non-Parametric Field Actions*, arXiv:2603.13613 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace PaperLib.InformationTheory

/-! ### Definitions and self-vanishing API -/

section Definitions

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Amari's **$\delta$-information separation (density form)** between functions
$f, f_0 : \Omega \to \mathbb{R}$ with respect to a reference measure $\mu$, defined for
$\delta \in \mathbb{R}$ by
$\frac{1}{\delta(1-\delta)} \int (\delta f + (1-\delta) f_0 - f^\delta f_0^{1-\delta}) \, d\mu$. -/
noncomputable def deltaDivDensity (δ : ℝ) (f f₀ : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  (δ * (1 - δ))⁻¹ * ∫ x, (δ * f x + (1 - δ) * f₀ x - f x ^ δ * f₀ x ^ (1 - δ)) ∂μ

/-- Definitional unfolding of `deltaDivDensity`. -/
theorem deltaDivDensity_def (δ : ℝ) (f f₀ : Ω → ℝ) (μ : Measure Ω) :
    deltaDivDensity δ f f₀ μ =
      (δ * (1 - δ))⁻¹ * ∫ x, (δ * f x + (1 - δ) * f₀ x - f x ^ δ * f₀ x ^ (1 - δ)) ∂μ := by
  rfl

private lemma rpow_mul_one_sub_rpow_self {a : ℝ} (ha : 0 ≤ a) (δ : ℝ) :
    a ^ δ * a ^ (1 - δ) = a := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · by_cases hδ : δ = 0
    · simp [hδ]
    · simp [Real.zero_rpow hδ]
  · rw [← Real.rpow_add ha_pos, add_sub_cancel, Real.rpow_one]

/-- Self-vanishing of `deltaDivDensity` for any $\mu$-a.e. nonnegative function $f$. -/
@[simp, grind =]
theorem deltaDivDensity_self (δ : ℝ) {f : Ω → ℝ} {μ : Measure Ω} (hf : ∀ᵐ x ∂μ, 0 ≤ f x) :
    deltaDivDensity δ f f μ = 0 := by
  rw [deltaDivDensity_def]
  have hae : (fun x ↦ δ * f x + (1 - δ) * f x - f x ^ δ * f x ^ (1 - δ)) =ᵐ[μ]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [hf] with x hx
    rw [rpow_mul_one_sub_rpow_self hx δ]
    ring
  rw [integral_congr_ae hae, integral_zero, mul_zero]

/-- Amari's **$\delta$-information separation** between measures $P$ and $Q$ on $\Omega$, defined
for $\delta \in \mathbb{R}$ by
$\frac{1}{\delta(1-\delta)} (\delta P(\Omega) + (1-\delta) Q(\Omega) - H_\delta(P \Vert Q))$. -/
noncomputable def deltaDiv (δ : ℝ) (P Q : Measure Ω) : ℝ :=
  (δ * (1 - δ))⁻¹ *
    (δ * P.real Set.univ + (1 - δ) * Q.real Set.univ - (hellingerIntegral δ P Q).toReal)

/-- Definitional unfolding of `deltaDiv`. -/
theorem deltaDiv_def (δ : ℝ) (P Q : Measure Ω) :
    deltaDiv δ P Q = (δ * (1 - δ))⁻¹ *
      (δ * P.real Set.univ + (1 - δ) * Q.real Set.univ - (hellingerIntegral δ P Q).toReal) := by
  rfl

/-- Self-vanishing of `deltaDiv` for any $\sigma$-finite measure $P$ and $\delta \ge 0$. -/
@[simp, grind =]
theorem deltaDiv_self {δ : ℝ} (hδ : 0 ≤ δ) (P : Measure Ω) [SigmaFinite P] :
    deltaDiv δ P P = 0 := by
  rw [deltaDiv_def, hellingerIntegral_self P hδ]
  change (δ * (1 - δ))⁻¹ *
    (δ * P.real Set.univ + (1 - δ) * P.real Set.univ - P.real Set.univ) = 0
  rw [show δ * P.real Set.univ + (1 - δ) * P.real Set.univ - P.real Set.univ = 0 by ring,
    mul_zero]

/-- The scalar Csiszár generator
$f_\delta(t) = \frac{\delta t + (1 - \delta) - t^\delta}{\delta(1 - \delta)}$ associated with
Amari's $\delta$-information separation. -/
noncomputable def deltaGen (δ t : ℝ) : ℝ :=
  (δ * t + (1 - δ) - t ^ δ) / (δ * (1 - δ))

/-- Definitional unfolding of `deltaGen`. -/
theorem deltaGen_def (δ t : ℝ) :
    deltaGen δ t = (δ * t + (1 - δ) - t ^ δ) / (δ * (1 - δ)) := by rfl

/-- Normalization of `deltaGen δ` at $t = 1$. -/
@[simp, grind =]
theorem deltaGen_one (δ : ℝ) : deltaGen δ 1 = 0 := by
  rw [deltaGen_def, Real.one_rpow, mul_one, show δ + (1 - δ) - 1 = 0 by ring, zero_div]

end Definitions

/-! ### Pointwise Young inequality, nonnegativity, and positive definiteness -/

section NonnegAndDefiniteness

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Pointwise Young inequality**: for $\delta \in (0, 1)$ and $a, b \ge 0$,
$a^\delta b^{1-\delta} \le \delta a + (1-\delta) b$. -/
theorem rpow_mul_rpow_le_linear_comb {δ a b : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ δ * b ^ (1 - δ) ≤ δ * a + (1 - δ) * b :=
  Real.geom_mean_le_arith_mean2_weighted hδ.1.le (sub_pos.2 hδ.2).le ha hb
    (add_sub_cancel δ 1)

/-- **Pointwise Young equality characterization**: for $\delta \in (0, 1)$ and $a, b \ge 0$,
$a^\delta b^{1-\delta} = \delta a + (1-\delta) b$ if and only if $a = b$. -/
theorem rpow_mul_rpow_eq_linear_comb_iff {δ a b : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ δ * b ^ (1 - δ) = δ * a + (1 - δ) * b ↔ a = b :=
  Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos hδ.1 (sub_pos.2 hδ.2) ha hb
    (add_sub_cancel δ 1)

private lemma integrable_rpow_mul_rpow {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {f f₀ : Ω → ℝ} {μ : Measure Ω} (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f₀ x)
    (hf_int : Integrable f μ) (hf₀_int : Integrable f₀ μ) :
    Integrable (fun x ↦ f x ^ δ * f₀ x ^ (1 - δ)) μ := by
  have hmeas : AEStronglyMeasurable (fun x ↦ f x ^ δ * f₀ x ^ (1 - δ)) μ :=
    ((hf_int.aemeasurable.pow_const δ).mul
      (hf₀_int.aemeasurable.pow_const (1 - δ))).aestronglyMeasurable
  refine ((hf_int.const_mul δ).add (hf₀_int.const_mul (1 - δ))).mono' hmeas ?_
  filter_upwards [hf, hf₀] with x hx hx₀
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hx _) (Real.rpow_nonneg hx₀ _))]
  exact rpow_mul_rpow_le_linear_comb hδ hx hx₀

/-- **Nonnegativity of density $\delta$-separation**: for $\delta \in (0, 1)$ and $\mu$-a.e.
nonnegative functions $f, f_0 : \Omega \to \mathbb{R}$,
$0 \le D^{(\delta)}(f \Vert f_0; \mu)$. -/
theorem deltaDivDensity_nonneg {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {f f₀ : Ω → ℝ} {μ : Measure Ω} (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f₀ x) :
    0 ≤ deltaDivDensity δ f f₀ μ := by
  rw [deltaDivDensity_def]
  have hcoef : 0 ≤ (δ * (1 - δ))⁻¹ :=
    inv_nonneg.2 (mul_nonneg hδ.1.le (sub_pos.2 hδ.2).le)
  refine mul_nonneg hcoef (integral_nonneg_of_ae ?_)
  filter_upwards [hf, hf₀] with x hx hx₀
  exact sub_nonneg.2 (rpow_mul_rpow_le_linear_comb hδ hx hx₀)

/-- **Almost-everywhere positive definiteness of density $\delta$-separation**: for
$\delta \in (0, 1)$ and $\mu$-integrable, $\mu$-a.e. nonnegative functions
$f, f_0 : \Omega \to \mathbb{R}$, $D^{(\delta)}(f \Vert f_0; \mu) = 0$ if and only if
$f =_{\mu\text{-a.e.}} f_0$. -/
theorem deltaDivDensity_eq_zero_iff {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {f f₀ : Ω → ℝ} {μ : Measure Ω}
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f₀ x)
    (hf_int : Integrable f μ) (hf₀_int : Integrable f₀ μ) :
    deltaDivDensity δ f f₀ μ = 0 ↔ f =ᵐ[μ] f₀ := by
  refine ⟨fun h0 ↦ ?_, fun hae ↦ ?_⟩
  · rw [deltaDivDensity_def, mul_eq_zero] at h0
    have hprod_pos : 0 < δ * (1 - δ) := mul_pos hδ.1 (sub_pos.2 hδ.2)
    have hint0 : ∫ x, (δ * f x + (1 - δ) * f₀ x - f x ^ δ * f₀ x ^ (1 - δ)) ∂μ = 0 :=
      h0.resolve_left (inv_ne_zero hprod_pos.ne')
    have hnn : ∀ᵐ x ∂μ, 0 ≤ δ * f x + (1 - δ) * f₀ x - f x ^ δ * f₀ x ^ (1 - δ) := by
      filter_upwards [hf, hf₀] with x hx hx₀
      exact sub_nonneg.2 (rpow_mul_rpow_le_linear_comb hδ hx hx₀)
    have hint_all : Integrable
        (fun x ↦ δ * f x + (1 - δ) * f₀ x - f x ^ δ * f₀ x ^ (1 - δ)) μ :=
      ((hf_int.const_mul δ).add (hf₀_int.const_mul (1 - δ))).sub
        (integrable_rpow_mul_rpow hδ hf hf₀ hf_int hf₀_int)
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn hint_all).1 hint0, hf, hf₀]
      with x hx hx_nn hx₀_nn
    exact (rpow_mul_rpow_eq_linear_comb_iff hδ hx_nn hx₀_nn).1 (sub_eq_zero.1 hx).symm
  · have hcongr : deltaDivDensity δ f f₀ μ = deltaDivDensity δ f f μ := by
      rw [deltaDivDensity_def, deltaDivDensity_def]
      congr 1
      refine integral_congr_ae (hae.mono fun x hx ↦ ?_)
      dsimp only
      rw [hx]
    rw [hcongr, deltaDivDensity_self δ hf]

/-- **Nonnegativity of measure $\delta$-separation**: for $\delta \in (0, 1)$ and finite
measures $P, Q$ on $\Omega$, $0 \le D^{(\delta)}(P \Vert Q)$. -/
theorem deltaDiv_nonneg {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (P Q : Measure Ω) [IsFiniteMeasure P] [IsFiniteMeasure Q] :
    0 ≤ deltaDiv δ P Q := by
  rw [deltaDiv_def]
  have hδ₀ : 0 < δ := hδ.1
  have h1δ : 0 < 1 - δ := sub_pos.2 hδ.2
  refine mul_nonneg (inv_nonneg.2 (mul_nonneg hδ₀.le h1δ.le)) (sub_nonneg.2 ?_)
  have hH : hellingerIntegral δ P Q ≤ P Set.univ ^ δ * Q Set.univ ^ (1 - δ) :=
    hellingerIntegral_le_rpow_mul_rpow hδ₀ hδ.2
  have htop : P Set.univ ^ δ * Q Set.univ ^ (1 - δ) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hδ₀.le (measure_ne_top P Set.univ))
      (ENNReal.rpow_ne_top_of_nonneg h1δ.le (measure_ne_top Q Set.univ))
  have htoReal :
      (hellingerIntegral δ P Q).toReal ≤ P.real Set.univ ^ δ * Q.real Set.univ ^ (1 - δ) := by
    refine (ENNReal.toReal_mono htop hH).trans_eq ?_
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow]
    rfl
  exact htoReal.trans (rpow_mul_rpow_le_linear_comb hδ measureReal_nonneg measureReal_nonneg)

/-- For probability measures $P, Q$ and $\delta \in (0, 1)$,
$D^{(\delta)}(P \Vert Q) = \frac{1 - H_\delta(P \Vert Q)}{\delta(1 - \delta)}$. -/
theorem deltaDiv_eq_one_sub_hellingerIntegral_div {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    deltaDiv δ P Q = (1 - (hellingerIntegral δ P Q).toReal) / (δ * (1 - δ)) := by
  have hne : δ * (1 - δ) ≠ 0 := mul_ne_zero hδ.1.ne' (sub_pos.2 hδ.2).ne'
  rw [deltaDiv_def, probReal_univ, probReal_univ]
  field_simp [hne]
  ring

/-- Global upper bound on measure $\delta$-separation: for probability measures $P, Q$ and
$\delta \in (0, 1)$, $D^{(\delta)}(P \Vert Q) \le (\delta(1 - \delta))^{-1}$. -/
theorem deltaDiv_le_inv_mul_one_sub {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    deltaDiv δ P Q ≤ (δ * (1 - δ))⁻¹ := by
  rw [deltaDiv_eq_one_sub_hellingerIntegral_div hδ, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.2 (mul_pos hδ.1 (sub_pos.2 hδ.2)).le)
    (sub_le_self 1 ENNReal.toReal_nonneg)

/-- **Positive definiteness of measure $\delta$-separation**: for probability measures $P, Q$ and
$\delta \in (0, 1)$, $D^{(\delta)}(P \Vert Q) = 0$ if and only if $P = Q$. -/
theorem deltaDiv_eq_zero_iff {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    deltaDiv δ P Q = 0 ↔ P = Q := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ deltaDiv_self hδ.1.le P⟩
  have hne : δ * (1 - δ) ≠ 0 := mul_ne_zero hδ.1.ne' (sub_pos.2 hδ.2).ne'
  rw [deltaDiv_eq_one_sub_hellingerIntegral_div hδ, div_eq_zero_iff] at h0
  have htoReal : (hellingerIntegral δ P Q).toReal = 1 :=
    (sub_eq_zero.1 (h0.resolve_right hne)).symm
  have hH : hellingerIntegral δ P Q = 1 :=
    (ENNReal.toReal_eq_one_iff (hellingerIntegral δ P Q)).1 htoReal
  exact (hellingerIntegral_eq_one_iff hδ.1 hδ.2.ne).1 hH

end NonnegAndDefiniteness

/-! ### Skew-symmetry and normalized density overlap identity -/

section SymmetryAndOverlap

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Skew-symmetry of density $\delta$-separation**: for all $\delta \in \mathbb{R}$,
$D^{(1 - \delta)}(f \Vert f_0; \mu) = D^{(\delta)}(f_0 \Vert f; \mu)$. -/
theorem deltaDivDensity_one_sub (δ : ℝ) (f f₀ : Ω → ℝ) (μ : Measure Ω) :
    deltaDivDensity (1 - δ) f f₀ μ = deltaDivDensity δ f₀ f μ := by
  rw [deltaDivDensity_def, deltaDivDensity_def]
  have hcoef : ((1 - δ) * (1 - (1 - δ)))⁻¹ = (δ * (1 - δ))⁻¹ := by
    congr 1; ring
  rw [hcoef]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [sub_sub_cancel]
  ring

/-- **Skew-symmetry of measure $\delta$-separation**: for $\sigma$-finite measures $P, Q$ and
$\delta \in (0, 1)$, $D^{(1 - \delta)}(P \Vert Q) = D^{(\delta)}(Q \Vert P)$. -/
theorem deltaDiv_one_sub {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (P Q : Measure Ω) [SigmaFinite P] [SigmaFinite Q] :
    deltaDiv (1 - δ) P Q = deltaDiv δ Q P := by
  rw [deltaDiv_def, deltaDiv_def, hellingerIntegral_one_sub hδ.1 hδ.2]
  have hcoef : ((1 - δ) * (1 - (1 - δ)))⁻¹ = (δ * (1 - δ))⁻¹ := by
    congr 1; ring
  rw [hcoef, sub_sub_cancel]
  ring

/-- **Normalized density overlap identity**: when $f, f_0 : \Omega \to \mathbb{R}$ are
$\mu$-integrable, $\mu$-a.e. nonnegative densities with $\int f \, d\mu = 1$ and
$\int f_0 \, d\mu = 1$, and $\delta \in (0, 1)$,
$D^{(\delta)}(f \Vert f_0; \mu) =
\frac{1 - \int f^\delta f_0^{1-\delta} \, d\mu}{\delta(1-\delta)}$. -/
theorem deltaDivDensity_eq_one_sub_integral_div {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {f f₀ : Ω → ℝ} {μ : Measure Ω}
    (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (hf₀ : ∀ᵐ x ∂μ, 0 ≤ f₀ x)
    (hf_int : Integrable f μ) (hf₀_int : Integrable f₀ μ)
    (hf_one : ∫ x, f x ∂μ = 1) (hf₀_one : ∫ x, f₀ x ∂μ = 1) :
    deltaDivDensity δ f f₀ μ =
      (1 - ∫ x, f x ^ δ * f₀ x ^ (1 - δ) ∂μ) / (δ * (1 - δ)) := by
  have hlin : Integrable (fun x ↦ δ * f x + (1 - δ) * f₀ x) μ :=
    (hf_int.const_mul δ).add (hf₀_int.const_mul (1 - δ))
  have hpow : Integrable (fun x ↦ f x ^ δ * f₀ x ^ (1 - δ)) μ :=
    integrable_rpow_mul_rpow hδ hf hf₀ hf_int hf₀_int
  have hint_lin : ∫ x, (δ * f x + (1 - δ) * f₀ x) ∂μ = 1 := by
    rw [integral_add (hf_int.const_mul δ) (hf₀_int.const_mul (1 - δ)),
      integral_const_mul, integral_const_mul, hf_one, hf₀_one]
    ring
  rw [deltaDivDensity_def, integral_sub hlin hpow, hint_lin, inv_mul_eq_div]

end SymmetryAndOverlap

/-! ### Bridges to Hellinger distances, Csiszár $f$-divergences, and Radon–Nikodym densities -/

section Bridges

variable {Ω : Type*} [MeasurableSpace Ω]

/-- At order $\delta = 1/2$, `deltaDiv (1 / 2) P Q` equals `4 * (ehellingerSq P Q).toReal` for
probability measures $P, Q$. -/
theorem deltaDiv_half_eq_four_mul_toReal_ehellingerSq (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    deltaDiv (1 / 2) P Q = 4 * (ehellingerSq P Q).toReal := by
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [deltaDiv_eq_one_sub_hellingerIntegral_div h12, ← ehellingerAffinity_def]
  have hsum := ehellingerSq_add_ehellingerAffinity (μ := P) (ν := Q)
  have hsq_ne_top : ehellingerSq P Q ≠ ∞ :=
    ((le_self_add.trans_eq hsum).trans_lt ENNReal.one_lt_top).ne
  have haff_ne_top : ehellingerAffinity P Q ≠ ∞ :=
    ((le_add_self.trans_eq hsum).trans_lt ENNReal.one_lt_top).ne
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add hsq_ne_top haff_ne_top, ENNReal.toReal_one] at hreal
  have hsub : 1 - (ehellingerAffinity P Q).toReal = (ehellingerSq P Q).toReal := by linarith
  rw [hsub]
  ring

/-- Extended-nonnegative order-$1/2$ bridge: `ENNReal.ofReal (deltaDiv (1 / 2) P Q)` equals
`4 * ehellingerSq P Q` for probability measures $P, Q$. -/
theorem ofReal_deltaDiv_half_eq_four_mul_ehellingerSq (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ENNReal.ofReal (deltaDiv (1 / 2) P Q) = 4 * ehellingerSq P Q := by
  have hsum := ehellingerSq_add_ehellingerAffinity (μ := P) (ν := Q)
  have hsq_ne_top : ehellingerSq P Q ≠ ∞ :=
    ((le_self_add.trans_eq hsum).trans_lt ENNReal.one_lt_top).ne
  rw [deltaDiv_half_eq_four_mul_toReal_ehellingerSq, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hsq_ne_top]

/-- At order $\delta = 1/2$, `deltaDiv (1 / 2) P Q` equals `2 * hellingerSq P Q` for probability
measures $P, Q$. -/
theorem deltaDiv_half_eq_two_mul_hellingerSq (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    deltaDiv (1 / 2) P Q = 2 * hellingerSq P Q := by
  rw [deltaDiv_half_eq_four_mul_toReal_ehellingerSq]
  have h2 := congrArg ENNReal.toReal
    (two_mul_ehellingerSq_eq_ofReal_hellingerSq (μ := P) (ν := Q))
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (hellingerSq_nonneg P Q)] at h2
  linarith

/-- **Csiszár $f$-divergence bridge**: for probability measures $P \ll Q$ and $\delta \in (0, 1)$,
the $f$-divergence generated by
$t \mapsto \frac{\delta t + (1 - \delta) - t^\delta}{\delta(1-\delta)}$ coincides with
`ENNReal.ofReal (deltaDiv δ P Q)`. -/
theorem fDiv_deltaGen_eq_deltaDiv {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    fDiv (fun t : ℝ ↦ (δ * t + (1 - δ) - t ^ δ) / (δ * (1 - δ))) P Q =
      ENNReal.ofReal (deltaDiv δ P Q) := by
  set f : ℝ → ℝ := fun t : ℝ ↦ (δ * t + (1 - δ) - t ^ δ) / (δ * (1 - δ))
  have hprod_pos : 0 < δ * (1 - δ) := mul_pos hδ.1 (sub_pos.2 hδ.2)
  have hcvx : ConvexOn ℝ (Set.Ioi (0 : ℝ)) f := by
    have hconc := (Real.concaveOn_rpow hδ.1.le hδ.2.le).subset
      (Ioi_subset_Ici le_rfl) (convex_Ioi (0 : ℝ))
    refine ⟨convex_Ioi (0 : ℝ), fun x hx y hy u v hu hv huv ↦ ?_⟩
    have hrpow := hconc.2 hx hy hu hv huv
    simp only [smul_eq_mul] at hrpow ⊢
    dsimp [f]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    have hlin : δ * (u * x + v * y) + (1 - δ) =
        u * (δ * x + (1 - δ)) + v * (δ * y + (1 - δ)) := by
      linear_combination -(1 - δ) * huv
    have hle : δ * (u * x + v * y) + (1 - δ) - (u * x + v * y) ^ δ ≤
        u * (δ * x + (1 - δ) - x ^ δ) + v * (δ * y + (1 - δ) - y ^ δ) := by
      linarith
    exact (mul_le_mul_of_nonneg_right hle (inv_nonneg.2 hprod_pos.le)).trans_eq (by ring)
  have hf1 : f 1 = 0 := by
    dsimp [f]
    rw [Real.one_rpow, mul_one, show δ + (1 - δ) - 1 = 0 by ring, zero_div]
  have hnonneg : ∀ t > 0, 0 ≤ f t := fun t ht ↦ by
    dsimp [f]
    have hle := rpow_mul_rpow_le_linear_comb hδ ht.le zero_le_one
    simp only [Real.one_rpow, mul_one] at hle
    exact div_nonneg (sub_nonneg.2 hle) hprod_pos.le
  have hcont : Continuous f := by
    dsimp [f]
    exact (((continuous_const.mul continuous_id).add continuous_const).sub
      (Real.continuous_rpow_const hδ.1.le)).div_const _
  rw [fDiv_eq_lintegral_of_nonneg hcvx hf1 hnonneg
    ((hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds) hPQ]
  set r : Ω → ℝ := fun x ↦ (P.rnDeriv Q x).toReal
  have hr_nn : ∀ x, 0 ≤ r x := fun _ ↦ ENNReal.toReal_nonneg
  have hr_int : Integrable r Q := Measure.integrable_toReal_rnDeriv
  have hrpow_int : Integrable (fun x ↦ r x ^ δ) Q := by
    have hmeas : AEStronglyMeasurable (fun x ↦ r x ^ δ) Q :=
      (hr_int.aemeasurable.pow_const δ).aestronglyMeasurable
    refine ((hr_int.const_mul δ).add (integrable_const (1 - δ))).mono' hmeas ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hr_nn x) _)]
    have hle := rpow_mul_rpow_le_linear_comb hδ (hr_nn x) zero_le_one
    simp only [Real.one_rpow, mul_one] at hle
    exact hle
  have hf_int : Integrable (fun x ↦ f (r x)) Q :=
    (((hr_int.const_mul δ).add (integrable_const (1 - δ))).sub hrpow_int).div_const _
  have hf_nn : ∀ᵐ x ∂Q, 0 ≤ f (r x) := Filter.Eventually.of_forall fun x ↦ by
    rcases (hr_nn x).eq_or_lt with hx0 | hx_pos
    · dsimp [f]
      rw [← hx0, Real.zero_rpow hδ.1.ne']
      exact div_nonneg (by linarith [hδ.2]) hprod_pos.le
    · exact hnonneg (r x) hx_pos
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int hf_nn]
  congr 1
  have hr_one : ∫ x, r x ∂Q = 1 := by
    simpa [r] using Measure.integral_toReal_rnDeriv hPQ
  have hrpow_eq : ∫ x, r x ^ δ ∂Q = (hellingerIntegral δ P Q).toReal := by
    have hH : hellingerIntegral δ P Q = ENNReal.ofReal (∫ x, r x ^ δ ∂Q) := by
      rw [hellingerIntegral_of_pos_of_le_one hδ.1 hδ.2.le,
        ofReal_integral_eq_lintegral_ofReal hrpow_int
          (Filter.Eventually.of_forall fun x ↦ Real.rpow_nonneg (hr_nn x) _)]
      refine lintegral_congr_ae ?_
      filter_upwards [P.rnDeriv_ne_top Q] with x hx
      nth_rw 1 [← ENNReal.ofReal_toReal hx]
      rw [ENNReal.ofReal_rpow_of_nonneg (hr_nn x) hδ.1.le]
    rw [hH, ENNReal.toReal_ofReal (integral_nonneg fun x ↦ Real.rpow_nonneg (hr_nn x) _)]
  have hlin_int : Integrable (fun x ↦ δ * r x + (1 - δ)) Q :=
    (hr_int.const_mul δ).add (integrable_const (1 - δ))
  calc
    ∫ x, f (r x) ∂Q
      = (∫ x, (δ * r x + (1 - δ) - r x ^ δ) ∂Q) / (δ * (1 - δ)) := integral_div _ _
    _ = ((∫ x, (δ * r x + (1 - δ)) ∂Q) - ∫ x, r x ^ δ ∂Q) / (δ * (1 - δ)) := by
        rw [integral_sub hlin_int hrpow_int]
    _ = (δ * (∫ x, r x ∂Q) + (∫ _, (1 - δ) ∂Q) - (hellingerIntegral δ P Q).toReal) /
          (δ * (1 - δ)) := by
        rw [integral_add (hr_int.const_mul δ) (integrable_const (1 - δ)),
          integral_const_mul, hrpow_eq]
    _ = (1 - (hellingerIntegral δ P Q).toReal) / (δ * (1 - δ)) := by
        simp [hr_one]
    _ = deltaDiv δ P Q := (deltaDiv_eq_one_sub_hellingerIntegral_div hδ P Q).symm

/-- **Csiszár $f$-divergence bridge (named generator form)**: for probability measures $P \ll Q$
and $\delta \in (0, 1)$, `fDiv (deltaGen δ) P Q = ENNReal.ofReal (deltaDiv δ P Q)`. -/
theorem fDiv_deltaGen {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hPQ : P ≪ Q) :
    fDiv (deltaGen δ) P Q = ENNReal.ofReal (deltaDiv δ P Q) :=
  fDiv_deltaGen_eq_deltaDiv hδ P Q hPQ

/-- **Dominating-measure density bridge**: for finite measures $P, Q \ll \mu$ with $\sigma$-finite
$\mu$ and $\delta \in (0, 1)$, `deltaDiv δ P Q` equals `deltaDivDensity δ` evaluated on their
Radon–Nikodym densities with respect to $\mu$. -/
theorem deltaDiv_eq_deltaDivDensity {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {P Q μ : Measure Ω} [IsFiniteMeasure P] [IsFiniteMeasure Q] [SigmaFinite μ]
    (hP : P ≪ μ) (hQ : Q ≪ μ) :
    deltaDiv δ P Q =
      deltaDivDensity δ (fun x ↦ (P.rnDeriv μ x).toReal) (fun x ↦ (Q.rnDeriv μ x).toReal) μ := by
  set f : Ω → ℝ := fun x ↦ (P.rnDeriv μ x).toReal
  set f₀ : Ω → ℝ := fun x ↦ (Q.rnDeriv μ x).toReal
  have hf_nn : ∀ x, 0 ≤ f x := fun _ ↦ ENNReal.toReal_nonneg
  have hf₀_nn : ∀ x, 0 ≤ f₀ x := fun _ ↦ ENNReal.toReal_nonneg
  have hf_int : Integrable f μ := Measure.integrable_toReal_rnDeriv
  have hf₀_int : Integrable f₀ μ := Measure.integrable_toReal_rnDeriv
  have hpow_int : Integrable (fun x ↦ f x ^ δ * f₀ x ^ (1 - δ)) μ :=
    integrable_rpow_mul_rpow hδ (Filter.Eventually.of_forall hf_nn)
      (Filter.Eventually.of_forall hf₀_nn) hf_int hf₀_int
  have hH_eq : (hellingerIntegral δ P Q).toReal = ∫ x, f x ^ δ * f₀ x ^ (1 - δ) ∂μ := by
    have hH : hellingerIntegral δ P Q = ENNReal.ofReal (∫ x, f x ^ δ * f₀ x ^ (1 - δ) ∂μ) := by
      rw [hellingerIntegral_eq_lintegral_rnDeriv_mul hQ hδ.1 hδ.2,
        ofReal_integral_eq_lintegral_ofReal hpow_int (Filter.Eventually.of_forall fun x ↦
          mul_nonneg (Real.rpow_nonneg (hf_nn x) _) (Real.rpow_nonneg (hf₀_nn x) _))]
      refine lintegral_congr_ae ?_
      filter_upwards [P.rnDeriv_ne_top μ, Q.rnDeriv_ne_top μ] with x hxP hxQ
      nth_rw 1 [← ENNReal.ofReal_toReal hxP]
      nth_rw 1 [← ENNReal.ofReal_toReal hxQ]
      rw [ENNReal.ofReal_rpow_of_nonneg (hf_nn x) hδ.1.le,
        ENNReal.ofReal_rpow_of_nonneg (hf₀_nn x) (sub_pos.2 hδ.2).le,
        ENNReal.ofReal_mul (Real.rpow_nonneg (hf_nn x) _)]
    rw [hH, ENNReal.toReal_ofReal (integral_nonneg fun x ↦
      mul_nonneg (Real.rpow_nonneg (hf_nn x) _) (Real.rpow_nonneg (hf₀_nn x) _))]
  have hlin : Integrable (fun x ↦ δ * f x + (1 - δ) * f₀ x) μ :=
    (hf_int.const_mul δ).add (hf₀_int.const_mul (1 - δ))
  rw [deltaDiv_def, deltaDivDensity_def, hH_eq, integral_sub hlin hpow_int,
    integral_add (hf_int.const_mul δ) (hf₀_int.const_mul (1 - δ)),
    integral_const_mul, integral_const_mul,
    Measure.integral_toReal_rnDeriv hP, Measure.integral_toReal_rnDeriv hQ]

end Bridges

/-! ### Markov-morphism data processing and Blackwell sufficiency invariance -/

section MarkovMorphisms

private lemma deltaDiv_le_of_hellingerIntegral_le {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {P₁ Q₁ : Measure Ω₁} [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    {P₂ Q₂ : Measure Ω₂} [IsProbabilityMeasure P₂] [IsProbabilityMeasure Q₂]
    (hH : hellingerIntegral δ P₁ Q₁ ≤ hellingerIntegral δ P₂ Q₂) :
    deltaDiv δ P₂ Q₂ ≤ deltaDiv δ P₁ Q₁ := by
  have htop : hellingerIntegral δ P₂ Q₂ ≠ ∞ :=
    ((hellingerIntegral_le_one hδ.2.le).trans_lt ENNReal.one_lt_top).ne
  have htoReal : (hellingerIntegral δ P₁ Q₁).toReal ≤ (hellingerIntegral δ P₂ Q₂).toReal :=
    ENNReal.toReal_mono htop hH
  have hprod_pos : 0 < δ * (1 - δ) := mul_pos hδ.1 (sub_pos.2 hδ.2)
  rw [deltaDiv_eq_one_sub_hellingerIntegral_div hδ, deltaDiv_eq_one_sub_hellingerIntegral_div hδ]
  exact div_le_div_of_nonneg_right (sub_le_sub_left htoReal 1) hprod_pos.le

/-- **Data-processing inequality under measurable maps**: for probability measures $P, Q$,
$\delta \in (0, 1)$, and measurable $g : \Omega \to \Omega'$,
$D^{(\delta)}(g_* P \Vert g_* Q) \le D^{(\delta)}(P \Vert Q)$. -/
theorem deltaDiv_map_le {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {g : Ω → Ω'} (hg : Measurable g) :
    deltaDiv δ (P.map g) (Q.map g) ≤ deltaDiv δ P Q := by
  let : IsProbabilityMeasure (P.map g) := ⟨by simp [Measure.map_apply hg .univ]⟩
  let : IsProbabilityMeasure (Q.map g) := ⟨by simp [Measure.map_apply hg .univ]⟩
  exact deltaDiv_le_of_hellingerIntegral_le hδ (hellingerIntegral_le_map hδ.1.le hδ.2.le hg)

/-- **Invariance under measurable equivalences**: for probability measures $P, Q$,
$\delta \in (0, 1)$, and $e : \Omega \simeq_m \Omega'$,
$D^{(\delta)}(e_* P \Vert e_* Q) = D^{(\delta)}(P \Vert Q)$. -/
theorem deltaDiv_map_measurableEquiv {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (e : Ω ≃ᵐ Ω') :
    deltaDiv δ (P.map e) (Q.map e) = deltaDiv δ P Q := by
  apply le_antisymm (deltaDiv_map_le hδ P Q e.measurable)
  let : IsProbabilityMeasure (P.map e) := ⟨by simp [Measure.map_apply e.measurable .univ]⟩
  let : IsProbabilityMeasure (Q.map e) := ⟨by simp [Measure.map_apply e.measurable .univ]⟩
  simpa [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self] using
    deltaDiv_map_le hδ (P.map e) (Q.map e) e.symm.measurable

/-- **Data-processing inequality for sub-$\sigma$-algebras**: for probability measures $P, Q$ on
$(\Omega, m_0)$, sub-$\sigma$-algebra $m \le m_0$, and $\delta \in (0, 1)$,
$D^{(\delta)}(P|_m \Vert Q|_m) \le D^{(\delta)}(P \Vert Q)$. -/
theorem deltaDiv_trim_le {Ω : Type*} {m m₀ : MeasurableSpace Ω}
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (P Q : @Measure Ω m₀) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hm : m ≤ m₀) :
    @deltaDiv Ω m δ (P.trim hm) (Q.trim hm) ≤ deltaDiv δ P Q := by
  rw [@trim_eq_map Ω m m₀ P hm, @trim_eq_map Ω m m₀ Q hm]
  exact @deltaDiv_map_le Ω Ω m₀ m δ hδ P Q _ _ id (measurable_id'' hm)

/-- **Markov-kernel isometric dilation**: for probability measures $P, Q$, $\delta \in (0, 1)$,
and a Markov kernel $\kappa : \mathrm{Kernel}\,\Omega\,\Omega'$,
$D^{(\delta)}(P \otimes \kappa \Vert Q \otimes \kappa) = D^{(\delta)}(P \Vert Q)$. -/
theorem deltaDiv_compProd_left {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ : Kernel Ω Ω') [IsMarkovKernel κ] :
    deltaDiv δ (P ⊗ₘ κ) (Q ⊗ₘ κ) = deltaDiv δ P Q := by
  set α : ℝ≥0∞ := ENNReal.ofReal δ
  have hα₀ : α ≠ 0 := (ENNReal.ofReal_pos.2 hδ.1).ne'
  have hα₁ : α ≠ 1 := fun h ↦
    hδ.2.ne (by simpa [α, hδ.1.le] using congrArg ENNReal.toReal h)
  have hαtop : α ≠ ∞ := ENNReal.ofReal_ne_top
  have hα_toReal : α.toReal = δ := ENNReal.toReal_ofReal hδ.1.le
  have hexp₁ := exp_mul_renyiDiv (μ := P) (ν := Q) hα₀ hα₁ hαtop
  have hexp₂ := exp_mul_renyiDiv (μ := P ⊗ₘ κ) (ν := Q ⊗ₘ κ) hα₀ hα₁ hαtop
  rw [hα_toReal, renyiDiv_compProd_left α κ] at hexp₂
  rw [hα_toReal] at hexp₁
  have hH : hellingerIntegral δ (P ⊗ₘ κ) (Q ⊗ₘ κ) = hellingerIntegral δ P Q :=
    hexp₂.symm.trans hexp₁
  rw [deltaDiv_eq_one_sub_hellingerIntegral_div hδ,
    deltaDiv_eq_one_sub_hellingerIntegral_div hδ, hH]

/-- **Data-processing inequality under Markov kernels**: for probability measures $P, Q$,
$\delta \in (0, 1)$, and a Markov kernel $\kappa : \mathrm{Kernel}\,\Omega\,\Omega'$,
$D^{(\delta)}(\kappa \circ P \Vert \kappa \circ Q) \le D^{(\delta)}(P \Vert Q)$. -/
theorem deltaDiv_comp_right_le {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    (P Q : Measure Ω) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (κ : Kernel Ω Ω') [IsMarkovKernel κ] :
    deltaDiv δ (κ ∘ₘ P) (κ ∘ₘ Q) ≤ deltaDiv δ P Q := by
  set α : ℝ≥0∞ := ENNReal.ofReal δ
  have hα₀ : α ≠ 0 := (ENNReal.ofReal_pos.2 hδ.1).ne'
  have hα₁ : α ≠ 1 := fun h ↦
    hδ.2.ne (by simpa [α, hδ.1.le] using congrArg ENNReal.toReal h)
  have hαtop : α ≠ ∞ := ENNReal.ofReal_ne_top
  have hα_toReal : α.toReal = δ := ENNReal.toReal_ofReal hδ.1.le
  have hexp₁ := exp_mul_renyiDiv (μ := P) (ν := Q) hα₀ hα₁ hαtop
  have hexp₂ := exp_mul_renyiDiv (μ := κ ∘ₘ P) (ν := κ ∘ₘ Q) hα₀ hα₁ hαtop
  rw [hα_toReal] at hexp₁ hexp₂
  have hrenyi : (renyiDiv α (κ ∘ₘ P) (κ ∘ₘ Q) : EReal) ≤ (renyiDiv α P Q : EReal) :=
    EReal.coe_ennreal_le_coe_ennreal_iff.2 (renyiDiv_comp_right_le α κ)
  have hneg : ((δ - 1 : ℝ) : EReal) ≤ 0 := EReal.coe_nonpos.2 (sub_nonpos.2 hδ.2.le)
  have hmul : ((δ - 1 : ℝ) : EReal) * (renyiDiv α P Q : EReal) ≤
      ((δ - 1 : ℝ) : EReal) * (renyiDiv α (κ ∘ₘ P) (κ ∘ₘ Q) : EReal) := by
    rw [mul_comm ((δ - 1 : ℝ) : EReal), mul_comm ((δ - 1 : ℝ) : EReal)]
    exact EReal.mul_le_mul_of_nonpos_right hrenyi hneg
  have hH : hellingerIntegral δ P Q ≤ hellingerIntegral δ (κ ∘ₘ P) (κ ∘ₘ Q) := by
    rw [← hexp₁, ← hexp₂]
    exact EReal.exp_monotone hmul
  exact deltaDiv_le_of_hellingerIntegral_le hδ hH

/-- **Blackwell mutual-kernel invariance (sufficiency invariance)**: if Markov kernels $\kappa_1$
and $\kappa_2$ satisfy $\kappa_1 \circ P = P'$, $\kappa_1 \circ Q = Q'$, $\kappa_2 \circ P' = P$,
and $\kappa_2 \circ Q' = Q$, then $D^{(\delta)}(P' \Vert Q') = D^{(\delta)}(P \Vert Q)$ for all
$\delta \in (0, 1)$. -/
theorem deltaDiv_eq_of_mutual_kernel {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) 1)
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {P' Q' : Measure Ω'} [IsProbabilityMeasure P'] [IsProbabilityMeasure Q']
    {κ₁ : Kernel Ω Ω'} [IsMarkovKernel κ₁] {κ₂ : Kernel Ω' Ω} [IsMarkovKernel κ₂]
    (hP₁ : κ₁ ∘ₘ P = P') (hQ₁ : κ₁ ∘ₘ Q = Q')
    (hP₂ : κ₂ ∘ₘ P' = P) (hQ₂ : κ₂ ∘ₘ Q' = Q) :
    deltaDiv δ P' Q' = deltaDiv δ P Q :=
  le_antisymm (hP₁ ▸ hQ₁ ▸ deltaDiv_comp_right_le hδ P Q κ₁)
    (hP₂ ▸ hQ₂ ▸ deltaDiv_comp_right_le hδ P' Q' κ₂)

end MarkovMorphisms

/-! ### Concrete Bernoulli non-vacuity witness -/

section Witnesses

/-- **Concrete Bernoulli non-vacuity witness on `Bool`**: for $P = \mathrm{Ber}(1/4)$ and
$Q = \mathrm{Ber}(1/2)$ on `Bool` at order $\delta = 1/2$, $D^{(1/2)}(P \Vert P) = 0$ and
$0 < D^{(1/2)}(P \Vert Q) = 4 - (\sqrt{2} + \sqrt{6})$. -/
theorem deltaDiv_bernoulli_quarter_half :
    let P : Measure Bool := bernoulliMeasure true false ⟨1 / 4, by norm_num, by norm_num⟩
    let Q : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    deltaDiv (1 / 2) P P = 0 ∧
      deltaDiv (1 / 2) P Q = 4 - (√2 + √6) ∧
      0 < deltaDiv (1 / 2) P Q := by
  let p : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let q : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let P : Measure Bool := bernoulliMeasure true false p
  let Q : Measure Bool := bernoulliMeasure true false q
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hPt : P {true} = ENNReal.ofReal (1 / 4) := by
    rw [← ofReal_measureReal,
      bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by simp)]
  have hPf : P {false} = ENNReal.ofReal (3 / 4) := by
    rw [← ofReal_measureReal,
      bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false) (by simp) rfl]
    norm_num [p]
  have hQt : Q {true} = ENNReal.ofReal (1 / 2) := by
    rw [← ofReal_measureReal,
      bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton true) rfl (by simp)]
  have hQf : Q {false} = ENNReal.ofReal (1 / 2) := by
    rw [← ofReal_measureReal,
      bernoulliMeasure_real_apply_of_notMem_of_mem q (measurableSet_singleton false) (by simp) rfl]
    norm_num [q]
  have hsqrt16 : √(16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsum_real : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 - 1 / 2 : ℝ) +
      (3 / 4 : ℝ) ^ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 - 1 / 2 : ℝ) = (√2 + √6) / 4 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num),
      show (1 / 4 : ℝ) * (1 / 2) = 2 / 16 by norm_num,
      show (3 / 4 : ℝ) * (1 / 2) = 6 / 16 by norm_num,
      Real.sqrt_div (by norm_num) 16, Real.sqrt_div (by norm_num) 16, hsqrt16]
    ring
  have hH : hellingerIntegral (1 / 2) P Q = ENNReal.ofReal ((√2 + √6) / 4) := by
    rw [hellingerIntegral_fintype P h12.1 h12.2, Fintype.sum_bool, hPt, hPf, hQt, hQf,
      ENNReal.ofReal_rpow_of_nonneg (by norm_num) h12.1.le,
      ENNReal.ofReal_rpow_of_nonneg (by norm_num) (sub_pos.2 h12.2).le,
      ENNReal.ofReal_rpow_of_nonneg (by norm_num) h12.1.le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), hsum_real]
  have hval : deltaDiv (1 / 2) P Q = 4 - (√2 + √6) := by
    rw [deltaDiv_eq_one_sub_hellingerIntegral_div h12, hH, ENNReal.toReal_ofReal (by positivity)]
    ring
  have hpos : 0 < deltaDiv (1 / 2) P Q := by
    have hlt2 : √2 < 3 / 2 := by
      refine (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) < (3 / 2) ^ 2)).trans_eq ?_
      exact Real.sqrt_sq (by norm_num)
    have hlt6 : √6 < 5 / 2 := by
      refine (Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (6 : ℝ) < (5 / 2) ^ 2)).trans_eq ?_
      exact Real.sqrt_sq (by norm_num)
    linarith
  exact ⟨deltaDiv_self h12.1.le P, hval, hpos⟩

end Witnesses

end PaperLib.InformationTheory
