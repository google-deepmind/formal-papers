/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Upper Lebesgue Integral, $G_\delta$ Dimension Envelopes, and Eilenberg–Harrold Coarea

This module establishes three foundational measure-theoretic and geometric measure theory tools:

1. **Upper Lebesgue integral** (`MeasureTheory.upperLIntegral`): defines the outer/upper
   Lebesgue integral $\int^* g\, d\mu$ as the infimum of $\int^- h\, d\mu$ over measurable
   functions $h$ dominating $g$ almost everywhere, together with monotonicity, positive
   homogeneity for all constants in $[0, \infty]$, comparison and coincidence with the lower
   Lebesgue integral `MeasureTheory.lintegral`, and evaluation on $\mu$-a.e. infinite or
   zero functions.
2. **$G_\delta$ Hausdorff-dimension envelope** (`MeasureTheory.exists_isGδ_superset_dimH_eq`):
   shows that every subset `E` of an extended metric Borel space admits a $G_\delta$ superset
   `G` with `dimH G = dimH E`, without requiring second countability.
3. **Exact-constant-$1$ Eilenberg–Harrold coarea inequality**: adapts the coarea covering
   argument to real-valued Lipschitz maps `f : X → ℝ` using the sharp one-dimensional bound
   `volume (closure (f '' F₀)) ≤ K * ediam F₀`, yielding both a measurable majorant
   (`MeasureTheory.eilenberg_harrold_exists_measurable_le`) and upper/lower integral bounds with
   constant `1` for `1`-Lipschitz maps (`MeasureTheory.eilenberg_harrold_upperLIntegral_le`,
   `MeasureTheory.eilenberg_harrold_setUpperLIntegral_le`,
   `MeasureTheory.eilenberg_harrold_lintegral_le`), as well as the Hausdorff-dimension slice
   lower bound `MeasureTheory.add_one_le_dimH_of_ae_slice_le`.

The constant $1$ uses Mathlib's diameter-power normalization of Hausdorff measure, not the
normalization in which Euclidean $n$-dimensional Hausdorff measure equals Lebesgue measure.
For nonnegative degrees $a$, the latter convention multiplies the diameter-power measure by
$\omega_a/2^a$, where $\omega_a = \pi^{a/2}/\Gamma(1+a/2)$. Consequently the normalized
real-target inequality has coefficient $\omega_a\omega_1/\omega_{a+1}$ (see
Esmayli–Hajłasz, Theorem 1.1 with target dimension one). For example, for $a=1$ this is
$4/\pi$ rather than $1$.

The global $1$-Lipschitz specialization at nonnegative degrees corresponds to Liu,
Theorem 2.4, equation (2.9), which recalls Eilenberg–Harrold's inequality. The formal
Lipschitz-on-set and everywhere measurable-majorant versions also allow all real exponents
under Mathlib's Hausdorff-measure conventions. The same-dimension $G_\delta$ envelope is a
separate fact used at the beginning of Section 3 of Liu's paper.

## Main definitions

- `MeasureTheory.upperLIntegral`: outer/upper Lebesgue integral of `g : α → ℝ≥0∞` with respect
  to `μ`.

## Main results

- Upper Lebesgue integral API: `MeasureTheory.upperLIntegral_def`,
  `MeasureTheory.upperLIntegral_mono_ae`, `MeasureTheory.upperLIntegral_mono`,
  `MeasureTheory.upperLIntegral_congr_ae`, `MeasureTheory.upperLIntegral_mono_measure`,
  `MeasureTheory.upperLIntegral_le_lintegral`, `MeasureTheory.lintegral_le_upperLIntegral`,
  `MeasureTheory.upperLIntegral_eq_lintegral_of_measurable`, `MeasureTheory.upperLIntegral_zero`,
  `MeasureTheory.upperLIntegral_zero_measure`, `MeasureTheory.upperLIntegral_const`,
  `MeasureTheory.upperLIntegral_eq_zero_iff`, `MeasureTheory.upperLIntegral_const_mul`,
  `MeasureTheory.upperLIntegral_eq_top_of_ae_eq_top`.
- $G_\delta$ dimension envelope: `MeasureTheory.exists_isGδ_superset_dimH_eq`.
- Eilenberg–Harrold coarea & slicing: `MeasureTheory.eilenberg_harrold_exists_measurable_le`,
  `MeasureTheory.eilenberg_harrold_upperLIntegral_le_of_lipschitzOnWith`,
  `MeasureTheory.eilenberg_harrold_upperLIntegral_le`,
  `MeasureTheory.eilenberg_harrold_upperLIntegral_le_of_lipschitzWith`,
  `MeasureTheory.eilenberg_harrold_setUpperLIntegral_le`,
  `MeasureTheory.eilenberg_harrold_lintegral_le`,
  `MeasureTheory.add_one_le_dimH_of_ae_slice_le`.

## References

- S. Eilenberg and O. G. Harrold, *Continua of Finite Linear Measure I*, Amer. J. Math. **65**
  (1943), 137–146, `doi:10.2307/2371777`.
- H. Federer, *Geometric Measure Theory*, Springer, 1969, §2.10.25,
  `doi:10.1007/978-3-642-62010-2`.
- L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, CRC Press,
  revised edition, 2025, §3.4.1, `doi:10.1201/9781003583004`, `ISBN 978-1-032-94644-3`.
- P. R. Halmos, *Measure Theory*, Springer, 1950, `doi:10.1007/978-1-4684-9440-2`,
  `ISBN 978-1-4684-9440-2`.
* Behnam Esmayli and Piotr Hajłasz, *The coarea inequality*, Ann. Fenn. Math. **46** (2021),
  965–991, Theorem 1.1 and Section 1.1, `doi:10.5186/aasfm.2021.4654`.
* Jiayin Liu, *On the dimension of Kakeya sets in the first Heisenberg group*, Proc. Amer. Math.
  Soc. **150** (2022), no. 8, 3445–3455, Theorem 2.4 and Section 3, `doi:10.1090/proc/15914`;
  arXiv:2106.11937 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Upper Lebesgue Integral -/

section UpperLIntegral

/-- The **upper Lebesgue integral** of `g : α → ℝ≥0∞` with respect to `μ`, defined as the
infimum of `∫⁻ y, h y ∂μ` over measurable functions `h` satisfying `g ≤ᵐ[μ] h`. -/
@[expose] noncomputable def upperLIntegral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (h : α → ℝ≥0∞) (_ : Measurable h) (_ : g ≤ᵐ[μ] h), ∫⁻ y, h y ∂μ

/-- Unfolding lemma for `MeasureTheory.upperLIntegral`. -/
theorem upperLIntegral_def {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ≥0∞) :
    upperLIntegral μ g =
      ⨅ (h : α → ℝ≥0∞) (_ : Measurable h) (_ : g ≤ᵐ[μ] h), ∫⁻ y, h y ∂μ :=
  rfl

/-- Monotonicity of `MeasureTheory.upperLIntegral` with respect to almost-everywhere
inequality. -/
theorem upperLIntegral_mono_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g₁ g₂ : α → ℝ≥0∞} (hle : g₁ ≤ᵐ[μ] g₂) :
    upperLIntegral μ g₁ ≤ upperLIntegral μ g₂ := by
  rw [upperLIntegral_def, upperLIntegral_def]
  exact le_iInf₂ fun h hm ↦ le_iInf fun h2 ↦
    iInf₂_le_of_le h hm (iInf_le_of_le (hle.trans h2) le_rfl)

/-- Monotonicity of `MeasureTheory.upperLIntegral`. -/
@[gcongr, mono]
theorem upperLIntegral_mono {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g₁ g₂ : α → ℝ≥0∞} (hle : g₁ ≤ g₂) :
    upperLIntegral μ g₁ ≤ upperLIntegral μ g₂ :=
  upperLIntegral_mono_ae (Eventually.of_forall hle)

/-- Congruence of `MeasureTheory.upperLIntegral` under almost-everywhere equality. -/
theorem upperLIntegral_congr_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g₁ g₂ : α → ℝ≥0∞} (heq : g₁ =ᵐ[μ] g₂) :
    upperLIntegral μ g₁ = upperLIntegral μ g₂ :=
  le_antisymm (upperLIntegral_mono_ae heq.le) (upperLIntegral_mono_ae heq.symm.le)

/-- Monotonicity of `MeasureTheory.upperLIntegral` with respect to the measure. -/
@[gcongr, mono]
theorem upperLIntegral_mono_measure {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (hμν : μ ≤ ν) (g : α → ℝ≥0∞) :
    upperLIntegral μ g ≤ upperLIntegral ν g := by
  rw [upperLIntegral_def, upperLIntegral_def]
  refine le_iInf₂ fun h hm ↦ le_iInf fun hle ↦ ?_
  refine iInf₂_le_of_le h hm (iInf_le_of_le (ae_mono hμν hle) ?_)
  exact lintegral_mono' hμν le_rfl

/-- For a measurable function, the upper Lebesgue integral is at most the lower Lebesgue
integral. -/
theorem upperLIntegral_le_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ≥0∞} (hg : Measurable g) :
    upperLIntegral μ g ≤ ∫⁻ y, g y ∂μ := by
  rw [upperLIntegral_def]
  exact iInf₂_le_of_le g hg (iInf_le_of_le EventuallyLE.rfl le_rfl)

/-- For an arbitrary function `g : α → ℝ≥0∞`, the lower Lebesgue integral is at most the
upper Lebesgue integral. -/
theorem lintegral_le_upperLIntegral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ≥0∞) :
    ∫⁻ y, g y ∂μ ≤ upperLIntegral μ g := by
  rw [upperLIntegral_def]
  exact le_iInf₂ fun h _ ↦ le_iInf fun hgh ↦ lintegral_mono_ae hgh

/-- For a measurable function, the upper Lebesgue integral coincides with the lower Lebesgue
integral. -/
theorem upperLIntegral_eq_lintegral_of_measurable {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ≥0∞} (hg : Measurable g) :
    upperLIntegral μ g = ∫⁻ y, g y ∂μ :=
  le_antisymm (upperLIntegral_le_lintegral hg) (lintegral_le_upperLIntegral μ g)

/-- The upper Lebesgue integral of the zero function is `0`. -/
@[simp]
theorem upperLIntegral_zero {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    upperLIntegral μ (0 : α → ℝ≥0∞) = 0 := by
  simp [upperLIntegral_eq_lintegral_of_measurable measurable_zero]

/-- The upper Lebesgue integral with respect to the zero measure is `0`. -/
@[simp]
theorem upperLIntegral_zero_measure {α : Type*} [MeasurableSpace α] (g : α → ℝ≥0∞) :
    upperLIntegral (0 : Measure α) g = 0 := by
  rw [← nonpos_iff_eq_zero, upperLIntegral_def]
  exact iInf₂_le_of_le 0 measurable_zero
    (iInf_le_of_le (by simp only [Filter.EventuallyLE, ae_zero, eventually_bot]) (by simp))

/-- The upper Lebesgue integral of a constant function `c` equals `c * μ Set.univ`. -/
@[simp]
theorem upperLIntegral_const {α : Type*} [MeasurableSpace α] (μ : Measure α) (c : ℝ≥0∞) :
    upperLIntegral μ (fun _ ↦ c) = c * μ Set.univ := by
  rw [upperLIntegral_eq_lintegral_of_measurable measurable_const, lintegral_const]

/-- An arbitrary function has upper Lebesgue integral `0` if and only if it vanishes
almost everywhere. -/
@[simp]
theorem upperLIntegral_eq_zero_iff {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ≥0∞} :
    upperLIntegral μ g = 0 ↔ g =ᵐ[μ] 0 := by
  constructor
  · intro hg
    have hstep (n : ℕ) : ∃ h : α → ℝ≥0∞, Measurable h ∧ g ≤ᵐ[μ] h ∧
        ∫⁻ y, h y ∂μ < ((n : ℝ≥0∞) + 1)⁻¹ := by
      have hlt : upperLIntegral μ g < ((n : ℝ≥0∞) + 1)⁻¹ := by simp [hg]
      rw [upperLIntegral_def] at hlt
      simpa only [iInf_lt_iff, exists_prop] using hlt
    choose h hm hgh hint using hstep
    let h₀ : α → ℝ≥0∞ := fun y ↦ ⨅ n, h n y
    have hm₀ : Measurable h₀ := Measurable.iInf hm
    have hgh₀ : g ≤ᵐ[μ] h₀ := (ae_all_iff.2 hgh).mono fun y hy ↦ le_iInf hy
    have hint₀ : ∫⁻ y, h₀ y ∂μ = 0 := by
      rw [← nonpos_iff_eq_zero]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ENNReal.coe_ne_zero.2 hε.ne')
      have hn' : ((n : ℝ≥0∞) + 1)⁻¹ ≤ (n : ℝ≥0∞)⁻¹ := by gcongr; exact le_self_add
      calc
        ∫⁻ y, h₀ y ∂μ ≤ ∫⁻ y, h n y ∂μ := lintegral_mono fun y ↦ iInf_le (fun k ↦ h k y) n
        _ ≤ ((n : ℝ≥0∞) + 1)⁻¹ := (hint n).le
        _ ≤ (n : ℝ≥0∞)⁻¹ := hn'
        _ ≤ 0 + ε := hn.le.trans (zero_add _).symm.le
    have h0ae : h₀ =ᵐ[μ] 0 := (lintegral_eq_zero_iff hm₀).1 hint₀
    exact EventuallyLE.antisymm (hgh₀.trans h0ae.le) (Eventually.of_forall fun _ ↦ zero_le)
  · intro hg; rw [upperLIntegral_congr_ae hg, upperLIntegral_zero]

private lemma upperLIntegral_const_mul_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {c : ℝ≥0∞} (hc : c ≠ ⊤) (g : α → ℝ≥0∞) :
    upperLIntegral μ (fun y ↦ c * g y) ≤ c * upperLIntegral μ g := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  rw [← ENNReal.inv_mul_le_iff hc0 hc]
  nth_rw 2 [upperLIntegral_def]
  refine le_iInf₂ fun h hm ↦ le_iInf fun hgh ↦ ?_
  rw [ENNReal.inv_mul_le_iff hc0 hc, upperLIntegral_def]
  refine iInf₂_le_of_le (fun y ↦ c * h y) (hm.const_mul c)
    (iInf_le_of_le (hgh.mono fun y hy ↦ mul_le_mul_right hy c) ?_)
  rw [lintegral_const_mul _ hm]

/-- Positive homogeneity of `MeasureTheory.upperLIntegral` for every constant `c : ℝ≥0∞`. -/
theorem upperLIntegral_const_mul {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (c : ℝ≥0∞) (g : α → ℝ≥0∞) :
    upperLIntegral μ (fun y ↦ c * g y) = c * upperLIntegral μ g := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp
  rcases eq_or_ne c ⊤ with rfl | hctop
  · by_cases hg : g =ᵐ[μ] 0
    · have htop : (fun y ↦ (⊤ : ℝ≥0∞) * g y) =ᵐ[μ] 0 := hg.mono fun y hy ↦ by simp [hy]
      rw [upperLIntegral_congr_ae hg, upperLIntegral_congr_ae htop, upperLIntegral_zero, mul_zero]
    · have hgne : upperLIntegral μ g ≠ 0 := mt upperLIntegral_eq_zero_iff.1 hg
      rw [ENNReal.top_mul hgne, eq_top_iff]
      by_contra! hlt
      rw [upperLIntegral_def] at hlt
      obtain ⟨h, hm, hle, hint⟩ := by simpa only [iInf_lt_iff, exists_prop] using hlt
      have hae : ∀ᵐ y ∂μ, h y < ⊤ := ae_lt_top hm hint.ne
      refine hg (hle.and hae |>.mono fun y ⟨hy1, hy2⟩ ↦ ?_)
      by_contra hy0
      exact hy2.not_ge (by simpa [ENNReal.top_mul hy0] using hy1)
  · refine le_antisymm (upperLIntegral_const_mul_le μ hctop g) ?_
    have hinv : upperLIntegral μ g ≤ c⁻¹ * upperLIntegral μ (fun y ↦ c * g y) := by
      have h := upperLIntegral_const_mul_le μ (ENNReal.inv_ne_top.2 hc0) (fun y ↦ c * g y)
      simpa only [← mul_assoc, ENNReal.inv_mul_cancel hc0 hctop, one_mul] using h
    calc
      c * upperLIntegral μ g ≤ c * (c⁻¹ * upperLIntegral μ (fun y ↦ c * g y)) :=
        mul_le_mul_right hinv c
      _ = upperLIntegral μ (fun y ↦ c * g y) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hctop, one_mul]

/-- If `μ ≠ 0` and `g = ⊤` almost everywhere with respect to `μ`, then
`upperLIntegral μ g = ⊤`. -/
theorem upperLIntegral_eq_top_of_ae_eq_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (hμ : μ ≠ 0) {g : α → ℝ≥0∞} (hg : ∀ᵐ y ∂μ, g y = ⊤) :
    upperLIntegral μ g = ⊤ := by
  refine top_unique ?_
  calc
    (⊤ : ℝ≥0∞) = ⊤ * μ Set.univ := (ENNReal.top_mul (mt Measure.measure_univ_eq_zero.1 hμ)).symm
    _ = upperLIntegral μ (fun _ ↦ ⊤) := (upperLIntegral_const μ ⊤).symm
    _ ≤ upperLIntegral μ g := upperLIntegral_mono_ae (hg.mono fun y hy ↦ by simp [hy])

end UpperLIntegral

/-! ### Hausdorff Cover Helpers & Gδ Dimension Envelope -/

private lemma exists_cover_hausdorffMeasure_lt {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (E : Set X) {s : ℝ} {r δ : ℝ≥0∞}
    (hr : 0 < r) (hδ : 0 < δ) (hE : μH[s] E ≠ ⊤) :
    ∃ c : ℕ → Set X, E ⊆ ⋃ k, c k ∧ (∀ k, ediam (c k) ≤ r) ∧
      ∑' k, ⨆ _ : (c k).Nonempty, ediam (c k) ^ s < μH[s] E + δ := by
  have h := (le_iSup₂ (f := fun r' (_ : 0 < r') ↦
    ⨅ (c : ℕ → Set X) (_ : E ⊆ ⋃ k, c k) (_ : ∀ k, ediam (c k) ≤ r'),
      ∑' k, ⨆ _ : (c k).Nonempty, ediam (c k) ^ s) r hr).trans_eq
    (hausdorffMeasure_apply s E).symm
  simpa only [iInf_lt_iff, exists_prop] using h.trans_lt (ENNReal.lt_add_right hE hδ.ne')

private lemma exists_thickening_radius {s : ℝ} (hs : 0 < s) {d₀ : ℝ≥0∞}
    {δn : ℝ≥0} (hδn_pos : 0 < δn) (hd_le : d₀ ≤ (δn : ℝ≥0∞)) (k : ℕ) :
    ∃ ε : ℝ≥0, 0 < ε ∧ 2 * (ε : ℝ≥0∞) ≤ (δn : ℝ≥0∞) ∧
      (d₀ + 2 * (ε : ℝ≥0∞)) ^ s ≤ d₀ ^ s + (2⁻¹ : ℝ≥0∞) ^ k * (δn : ℝ≥0∞) := by
  have hdiam_ne_top : d₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top hd_le
  let d : ℝ≥0 := d₀.toNNReal
  have hd : (d : ℝ≥0∞) = d₀ := ENNReal.coe_toNNReal hdiam_ne_top
  let err : ℝ≥0 := (2⁻¹ : ℝ≥0) ^ k * δn
  have h2inv : (0 : ℝ≥0) < 2⁻¹ := by norm_num
  have herr_pos : 0 < err := mul_pos (pow_pos h2inv k) hδn_pos
  have hcont : ContinuousAt (fun r : ℝ ↦ ((d : ℝ) + 2 * r) ^ s) 0 :=
    ((continuous_const.add (continuous_const.mul continuous_id)).rpow_const
      (fun _ ↦ Or.inr hs.le)).continuousAt
  have hmem : {r : ℝ | ((d : ℝ) + 2 * r) ^ s < (d : ℝ) ^ s + err} ∈ 𝓝 (0 : ℝ) :=
    hcont.eventually (gt_mem_nhds (by
      simpa using lt_add_of_pos_right ((d : ℝ) ^ s) (NNReal.coe_pos.2 herr_pos)))
  obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhds_iff.1 hmem
  let ε : ℝ≥0 := min ⟨η / 2, by positivity⟩ (δn / 2)
  have hε_pos : 0 < ε :=
    lt_min (NNReal.coe_pos.1 (by change 0 < η / 2; positivity)) (half_pos hδn_pos)
  have hε_ball : (ε : ℝ) ∈ Metric.ball (0 : ℝ) η := by
    have hε_lt : (ε : ℝ) < η :=
      (NNReal.coe_le_coe.2 (min_le_left _ _)).trans_lt (by change η / 2 < η; linarith)
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg ε.coe_nonneg] using hε_lt
  have hpow_nn : (d + 2 * ε) ^ s ≤ d ^ s + err := by
    rw [← NNReal.coe_le_coe]; simpa [NNReal.coe_rpow] using (hη hε_ball).le
  refine ⟨ε, hε_pos, ?_, ?_⟩
  · rw [← ENNReal.coe_two, ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    exact (mul_le_mul_right (min_le_right _ _) 2).trans_eq (by ring)
  · rw [← hd]
    calc
      ((d : ℝ≥0∞) + 2 * (ε : ℝ≥0∞)) ^ s
          = (((d + 2 * ε) ^ s : ℝ≥0) : ℝ≥0∞) := by
            rw [← ENNReal.coe_two, ← ENNReal.coe_mul, ← ENNReal.coe_add,
              ENNReal.coe_rpow_of_nonneg _ hs.le]
      _ ≤ (((d ^ s + err : ℝ≥0) : ℝ≥0∞)) := ENNReal.coe_le_coe.2 hpow_nn
      _ = (d : ℝ≥0∞) ^ s + (2⁻¹ : ℝ≥0∞) ^ k * (δn : ℝ≥0∞) := by
          simp [err, ENNReal.coe_rpow_of_nonneg _ hs.le, ENNReal.inv_pow]

section GDeltaEnvelope

/-- Every subset `E` of an extended metric Borel space is contained in a `Gδ` superset `G`
having the same Hausdorff dimension `dimH G = dimH E`. -/
theorem exists_isGδ_superset_dimH_eq {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (E : Set X) :
    ∃ G : Set X, E ⊆ G ∧ IsGδ G ∧ dimH G = dimH E := by
  by_cases hEtop : dimH E = ⊤
  · refine ⟨Set.univ, subset_univ E, IsGδ.univ, ?_⟩
    exact le_antisymm (by rw [hEtop]; exact le_top) (hEtop ▸ dimH_mono (subset_univ E))
  -- Step 1: Approximate `dimH E` from above by `s m = dimH E + (m + 1)⁻¹` where `μH[s m] E = 0`.
  let s₀ : ℝ≥0 := (dimH E).toNNReal
  have hs₀ : (s₀ : ℝ≥0∞) = dimH E := ENNReal.coe_toNNReal hEtop
  let s : ℕ → ℝ≥0 := fun m ↦ s₀ + ⟨1 / ((m : ℝ) + 1), by positivity⟩
  have hs_pos : ∀ m, 0 < (s m : ℝ) := fun m ↦
    add_pos_of_nonneg_of_pos s₀.coe_nonneg (by positivity)
  have hs_lt : ∀ m, dimH E < (s m : ℝ≥0∞) := fun m ↦ by
    rw [← hs₀, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    exact lt_add_of_pos_right (s₀ : ℝ) (by positivity)
  have hμH : ∀ m, μH[(s m : ℝ)] E = 0 := fun m ↦ hausdorffMeasure_of_dimH_lt (hs_lt m)
  let δnn : ℕ → ℝ≥0 := fun n ↦ ⟨1 / ((n : ℝ) + 1), by positivity⟩
  have hδnn_pos : ∀ n, 0 < δnn n := fun n ↦
    NNReal.coe_pos.1 (by change (0 : ℝ) < 1 / ((n : ℝ) + 1); positivity)
  let δ : ℕ → ℝ≥0∞ := fun n ↦ (δnn n : ℝ≥0∞)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ ENNReal.coe_pos.2 (hδnn_pos n)
  -- Step 2: Select small-sum covers `t m n` and continuous thickening radii `ε m n k`.
  have hcov (m n : ℕ) : ∃ t : ℕ → Set X, E ⊆ ⋃ k, t k ∧ (∀ k, ediam (t k) ≤ δ n) ∧
      ∑' k, ⨆ _ : (t k).Nonempty, ediam (t k) ^ (s m : ℝ) < δ n := by
    simpa [hμH m] using
      exists_cover_hausdorffMeasure_lt E (s := (s m : ℝ)) (hδ_pos n) (hδ_pos n)
        (by rw [hμH m]; exact ENNReal.zero_ne_top)
  choose t htE htd htsum using hcov
  have hthick (m n k : ℕ) : ∃ ε : ℝ≥0, 0 < ε ∧ 2 * (ε : ℝ≥0∞) ≤ δ n ∧
      (ediam (t m n k) + 2 * (ε : ℝ≥0∞)) ^ (s m : ℝ) ≤
        ediam (t m n k) ^ (s m : ℝ) + (2⁻¹ : ℝ≥0∞) ^ k * δ n :=
    exists_thickening_radius (hs_pos m) (hδnn_pos n) (htd m n k) k
  choose ε hε_pos hε_diam hε_pow using hthick
  -- Step 3: Intersect the open thickened unions `⋃ k, u m n k` to form the `Gδ` envelope `G`.
  let u : ℕ → ℕ → ℕ → Set X := fun m n k ↦ Metric.thickening (ε m n k : ℝ) (t m n k)
  let G : Set X := ⋂ m, ⋂ n, ⋃ k, u m n k
  have hEG : E ⊆ G :=
    subset_iInter fun m ↦ subset_iInter fun n ↦ (htE m n).trans <|
      iUnion_mono fun k ↦ Metric.self_subset_thickening (NNReal.coe_pos.2 (hε_pos m n k)) _
  have hGδ : IsGδ G :=
    IsGδ.iInter fun m ↦ IsGδ.iInter_of_isOpen fun n ↦ isOpen_iUnion fun _ ↦ Metric.isOpen_thickening
  -- Step 4: Bound `μH[s m] G = 0` for every `m`, then let `m → ∞` to obtain `dimH G ≤ dimH E`.
  have hG_null (m : ℕ) : μH[(s m : ℝ)] G = 0 := by
    rw [← nonpos_iff_eq_zero, hausdorffMeasure_apply]
    refine iSup₂_le fun r hr ↦ ENNReal.le_of_forall_pos_le_add fun c hc _ ↦ ?_
    let η : ℝ≥0∞ := min (min r (c : ℝ≥0∞)) 1
    have hη_pos : 0 < η := lt_min (lt_min hr (ENNReal.coe_pos.2 hc)) zero_lt_one
    have hη_ne_top : η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
    have hη_real_pos : 0 < η.toReal := ENNReal.toReal_pos hη_pos.ne' hη_ne_top
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by positivity : 0 < η.toReal / 3)
    have h3δ : 3 * δ n ≤ η := by
      have hle : 3 * (1 / ((n : ℝ) + 1)) ≤ η.toReal := by linarith
      calc
        3 * δ n = ENNReal.ofReal (3 * (1 / ((n : ℝ) + 1))) := by
            change 3 * (δnn n : ℝ≥0∞) = ENNReal.ofReal (3 * (δnn n : ℝ))
            rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
        _ ≤ η := (ENNReal.ofReal_le_ofReal hle).trans_eq (ENNReal.ofReal_toReal hη_ne_top)
    have h2δ : 2 * δ n ≤ r := (by gcongr; norm_num : 2 * δ n ≤ 3 * δ n).trans
      (h3δ.trans ((min_le_left _ _).trans (min_le_left _ _)))
    have h3δ_c : 3 * δ n ≤ (c : ℝ≥0∞) :=
      h3δ.trans ((min_le_left _ _).trans (min_le_right _ _))
    refine iInf₂_le_of_le (u m n) ((iInter_subset _ m).trans (iInter_subset _ n)) ?_
    refine iInf_le_of_le (fun k ↦ ?_) ?_
    · exact (Metric.ediam_thickening_le (ε m n k)).trans
        ((add_le_add (htd m n k) (hε_diam m n k)).trans ((two_mul _).symm.le.trans h2δ))
    · have hterm (k : ℕ) : (⨆ _ : (u m n k).Nonempty, ediam (u m n k) ^ (s m : ℝ)) ≤
          (⨆ _ : (t m n k).Nonempty, ediam (t m n k) ^ (s m : ℝ)) +
            (2⁻¹ : ℝ≥0∞) ^ k * δ n := by
        rcases (t m n k).eq_empty_or_nonempty with htk | htk
        · simp [u, htk]
        · refine iSup_le fun _ ↦ ?_
          rw [ciSup_pos htk]
          exact (ENNReal.rpow_le_rpow (Metric.ediam_thickening_le (ε m n k))
            (hs_pos m).le).trans (hε_pow m n k)
      have hgeom : (∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k * δ n) = 2 * δ n := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]; norm_num
      calc
        ∑' k, ⨆ _ : (u m n k).Nonempty, ediam (u m n k) ^ (s m : ℝ)
            ≤ (∑' k, ⨆ _ : (t m n k).Nonempty, ediam (t m n k) ^ (s m : ℝ)) +
                ∑' k, (2⁻¹ : ℝ≥0∞) ^ k * δ n := (tsum_le_tsum hterm).trans_eq tsum_add
        _ ≤ δ n + 2 * δ n := add_le_add (htsum m n).le hgeom.le
        _ = 3 * δ n := by ring
        _ ≤ 0 + c := h3δ_c.trans (zero_add _).symm.le
  refine ⟨G, hEG, hGδ, le_antisymm ?_ (dimH_mono hEG)⟩
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (NNReal.coe_pos.2 hε)
  have hG_le : dimH G ≤ (s m : ℝ≥0∞) :=
    dimH_le_of_hausdorffMeasure_ne_top (by rw [hG_null m]; exact ENNReal.zero_ne_top)
  have hsm_le : s m ≤ s₀ + ε := by
    rw [← NNReal.coe_le_coe]
    change (s₀ : ℝ) + 1 / ((m : ℝ) + 1) ≤ (s₀ : ℝ) + (ε : ℝ)
    linarith
  exact hG_le.trans (by rw [← hs₀, ← ENNReal.coe_add, ENNReal.coe_le_coe]; exact hsm_le)

end GDeltaEnvelope

/-! ### Exact-Constant-1 Eilenberg–Harrold Coarea Inequality -/

section EilenbergHarrold

private lemma volume_closure_image_le_mul_ediam {X : Type*} [EMetricSpace X]
    {K : ℝ≥0} {f : X → ℝ} {F₀ : Set X} (hf : LipschitzOnWith K f F₀) :
    volume (closure (f '' F₀)) ≤ (K : ℝ≥0∞) * ediam F₀ := by
  have hediam_le : ediam (f '' F₀) ≤ (K : ℝ≥0∞) * ediam F₀ :=
    Metric.ediam_image_le_iff.2 fun _ hx _ hy ↦
      (hf hx hy).trans (mul_le_mul_right (edist_le_ediam_of_mem hx hy) _)
  rcases F₀.eq_empty_or_nonempty with rfl | hne
  · simp
  rcases eq_or_ne (ediam F₀) ⊤ with htop | hne_top
  · rcases eq_or_ne K 0 with rfl | hK
    · have hsub : (f '' F₀).Subsingleton := by
        rw [← ediam_eq_zero_iff, ← nonpos_iff_eq_zero]
        exact hediam_le.trans (by simp)
      obtain ⟨y, hy⟩ := hne.image f
      rw [hsub.eq_singleton_of_mem hy, closure_singleton]; simp
    · rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hK)]; exact le_top
  · have hSne : (f '' F₀).Nonempty := hne.image f
    have hediam_ne_top : ediam (f '' F₀) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hne_top) hediam_le
    have hbdd : Bornology.IsBounded (f '' F₀) :=
      Metric.isBounded_iff_ediam_ne_top.2 hediam_ne_top
    have hcl : closure (f '' F₀) ⊆ Set.Icc (sInf (f '' F₀)) (sSup (f '' F₀)) :=
      closure_minimal (fun y hy ↦ ⟨csInf_le hbdd.bddBelow hy, le_csSup hbdd.bddAbove hy⟩)
        isClosed_Icc
    have hdiff : sSup (f '' F₀) - sInf (f '' F₀) ≤ (ediam (f '' F₀)).toReal := by
      have h1 (b : ℝ) (hb : b ∈ f '' F₀) : b - (ediam (f '' F₀)).toReal ≤ sInf (f '' F₀) :=
        le_csInf hSne fun a ha ↦ by
          have hle : dist b a ≤ (ediam (f '' F₀)).toReal := Metric.dist_le_diam_of_mem hbdd hb ha
          linarith [(le_abs_self (b - a)).trans ((Real.dist_eq b a).symm ▸ hle)]
      have h2 : sSup (f '' F₀) ≤ sInf (f '' F₀) + (ediam (f '' F₀)).toReal :=
        csSup_le hSne fun b hb ↦ by linarith [h1 b hb]
      linarith
    calc
      volume (closure (f '' F₀)) ≤ volume (Set.Icc (sInf (f '' F₀)) (sSup (f '' F₀))) :=
        measure_mono hcl
      _ = ENNReal.ofReal (sSup (f '' F₀) - sInf (f '' F₀)) := Real.volume_Icc
      _ ≤ ENNReal.ofReal (ediam (f '' F₀)).toReal := ENNReal.ofReal_le_ofReal hdiff
      _ = ediam (f '' F₀) := ENNReal.ofReal_toReal hediam_ne_top
      _ ≤ (K : ℝ≥0∞) * ediam F₀ := hediam_le

private lemma exists_measurable_of_cover_real {X : Type*} [EMetricSpace X]
    {K : ℝ≥0} {f : X → ℝ} {F : Set X} {α : ℝ} (hf : LipschitzOnWith K f F) (hα : 0 ≤ α)
    (c : ℕ → Set X) (hc : F ⊆ ⋃ n, c n) :
    ∃ G : ℝ → ℝ≥0∞, Measurable G ∧
      (∀ y r, (∀ n, ediam (c n) ≤ r) →
        ⨅ (u : ℕ → Set X) (_ : F ∩ f ⁻¹' {y} ⊆ ⋃ n, u n) (_ : ∀ n, ediam (u n) ≤ r),
          ∑' n, ⨆ _ : (u n).Nonempty, ediam (u n) ^ α ≤ G y) ∧
      ∫⁻ y, G y ∂volume ≤
        (K : ℝ≥0∞) * ∑' n, ⨆ _ : (c n).Nonempty, ediam (c n) ^ (α + 1) := by
  have hmeas (n : ℕ) : Measurable ((closure (f '' (c n ∩ F))).indicator
      fun _ ↦ ediam (c n ∩ F) ^ α) :=
    measurable_const.indicator isClosed_closure.measurableSet
  refine ⟨fun y ↦ ∑' n, (closure (f '' (c n ∩ F))).indicator (fun _ ↦ ediam (c n ∩ F) ^ α) y,
    Measurable.tsum hmeas, fun y r hr ↦ ?_, ?_⟩
  · refine iInf₂_le_of_le (fun n ↦ c n ∩ F ∩ f ⁻¹' {y}) (fun x hx ↦ ?_) <|
      iInf_le_of_le (fun n ↦ (ediam_mono (inter_subset_left.trans inter_subset_left)).trans (hr n))
        ?_
    · obtain ⟨n, hn⟩ := mem_iUnion.1 (hc hx.1)
      exact mem_iUnion.2 ⟨n, ⟨hn, hx.1⟩, hx.2⟩
    · refine tsum_le_tsum fun n ↦ iSup_le fun hne ↦ ?_
      obtain ⟨x, hx, hfx⟩ := hne
      rw [indicator_of_mem (subset_closure (show y ∈ f '' (c n ∩ F) from ⟨x, hx, hfx⟩))]
      exact ENNReal.rpow_le_rpow (ediam_mono inter_subset_left) hα
  · rw [lintegral_tsum fun n ↦ (hmeas n).aemeasurable, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun n ↦ ?_
    rw [lintegral_indicator_const isClosed_closure.measurableSet]
    rcases (c n ∩ F).eq_empty_or_nonempty with h | h
    · simp [h]
    calc
      ediam (c n ∩ F) ^ α * volume (closure (f '' (c n ∩ F)))
          ≤ ediam (c n ∩ F) ^ α * ((K : ℝ≥0∞) * ediam (c n ∩ F)) := by
            gcongr; exact volume_closure_image_le_mul_ediam (hf.mono inter_subset_right)
      _ = (K : ℝ≥0∞) * (ediam (c n ∩ F) ^ α * ediam (c n ∩ F) ^ (1 : ℝ)) := by
            rw [ENNReal.rpow_one]; ring
      _ = (K : ℝ≥0∞) * ediam (c n ∩ F) ^ (α + 1) := by
            rw [ENNReal.rpow_add_of_nonneg _ _ hα zero_le_one]
      _ ≤ (K : ℝ≥0∞) * ⨆ _ : (c n).Nonempty, ediam (c n) ^ (α + 1) := by
            rw [ciSup_pos (h.mono inter_subset_left)]; gcongr; exact inter_subset_left

private lemma exists_measurable_of_ne_top_real {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {K : ℝ≥0} {f : X → ℝ} {F : Set X} {α : ℝ} (hf : LipschitzOnWith K f F)
    (hα : 0 ≤ α) (hF : μH[α + 1] F ≠ ∞) :
    ∃ G : ℝ → ℝ≥0∞, Measurable G ∧ (∀ y, μH[α] (F ∩ f ⁻¹' {y}) ≤ G y) ∧
      ∫⁻ y, G y ∂volume ≤ (K : ℝ≥0∞) * μH[α + 1] F := by
  have hpos (k : ℕ) : (0 : ℝ≥0∞) < (k : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_pos.2 (ENNReal.natCast_ne_top k)
  have hcov (k : ℕ) : ∃ c : ℕ → Set X, F ⊆ ⋃ n, c n ∧ (∀ n, ediam (c n) ≤ (k : ℝ≥0∞)⁻¹) ∧
      ∑' n, ⨆ _ : (c n).Nonempty, ediam (c n) ^ (α + 1) < μH[α + 1] F + (k : ℝ≥0∞)⁻¹ :=
    exists_cover_hausdorffMeasure_lt F (hpos k) (hpos k) hF
  choose c hcF hcr hcsum using hcov
  choose G hGm hGle hGint using fun k ↦ exists_measurable_of_cover_real hf hα (c k) (hcF k)
  refine ⟨fun y ↦ liminf (fun k ↦ G k y) atTop, Measurable.liminf hGm, fun y ↦ ?_, ?_⟩
  · rw [hausdorffMeasure_apply]
    refine iSup₂_le fun r hr ↦ le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [(tendsto_order.1 ENNReal.tendsto_inv_nat_nhds_zero).2 r hr] with k hk
    exact hGle k y r fun n ↦ (hcr k n).trans hk.le
  · calc
      ∫⁻ y, liminf (fun k ↦ G k y) atTop ∂volume
          ≤ liminf (fun k ↦ ∫⁻ y, G k y ∂volume) atTop := lintegral_liminf_le hGm
      _ ≤ liminf (fun k : ℕ ↦ (K : ℝ≥0∞) * (μH[α + 1] F + (k : ℝ≥0∞)⁻¹)) atTop :=
          liminf_le_liminf (Eventually.of_forall fun k ↦
            (hGint k).trans (by gcongr; exact (hcsum k).le))
      _ = (K : ℝ≥0∞) * μH[α + 1] F := by
          refine Tendsto.liminf_eq ?_
          simpa using ENNReal.Tendsto.const_mul
            (tendsto_const_nhds.add ENNReal.tendsto_inv_nat_nhds_zero)
            (Or.inr ENNReal.coe_ne_top)

private lemma exists_measurable_of_neg_real {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {K : ℝ≥0} {f : X → ℝ} {F : Set X} {α : ℝ} (hf : LipschitzOnWith K f F)
    (hα : α < 0) (hF : μH[α + 1] F ≠ ∞) :
    ∃ G : ℝ → ℝ≥0∞, Measurable G ∧ (∀ y, μH[α] (F ∩ f ⁻¹' {y}) ≤ G y) ∧
      ∫⁻ y, G y ∂volume ≤ (K : ℝ≥0∞) * μH[α + 1] F := by
  have h0 : μH[(0 : ℝ) + 1] F = 0 := by
    rw [zero_add]; exact (hausdorffMeasure_zero_or_top (by linarith) F).resolve_right hF
  obtain ⟨G, hGm, hle, hint⟩ :=
    exists_measurable_of_ne_top_real (α := 0) hf le_rfl (by rw [h0]; exact ENNReal.zero_ne_top)
  rw [h0, mul_zero, nonpos_iff_eq_zero] at hint
  refine ⟨fun y ↦ ⊤ * G y, hGm.const_mul _, fun y ↦ ?_, by simp [lintegral_const_mul _ hGm, hint]⟩
  rcases (F ∩ f ⁻¹' {y}).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  have hG : G y ≠ 0 := (zero_lt_one.trans_le <| (hausdorffMeasure_zero_singleton x).symm.le.trans <|
    (measure_mono (singleton_subset_iff.2 hx)).trans (hle y)).ne'
  simp [ENNReal.top_mul hG]

/-- **Eilenberg–Harrold coarea inequality** (measurable-majorant form): if `f : X → ℝ` is
`K`-Lipschitz on `F : Set X`, then for every `α : ℝ` there exists a measurable function
`G : ℝ → ℝ≥0∞` dominating `y ↦ μH[α] (F ∩ f ⁻¹' {y})` everywhere such that
`∫⁻ y, G y ∂volume ≤ (K : ℝ≥0∞) * μH[α + 1] F`. -/
theorem eilenberg_harrold_exists_measurable_le {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {K : ℝ≥0} {f : X → ℝ} {F : Set X} (hf : LipschitzOnWith K f F) {α : ℝ} :
    ∃ G : ℝ → ℝ≥0∞, Measurable G ∧ (∀ y, μH[α] (F ∩ f ⁻¹' {y}) ≤ G y) ∧
      ∫⁻ y, G y ∂volume ≤ (K : ℝ≥0∞) * μH[α + 1] F := by
  by_cases hF : μH[α + 1] F ≠ ∞
  · rcases le_or_gt 0 α with hα | hα
    · exact exists_measurable_of_ne_top_real hf hα hF
    · exact exists_measurable_of_neg_real hf hα hF
  rw [not_ne_iff] at hF
  refine ⟨(closure (f '' F)).indicator fun _ ↦ ⊤,
    measurable_const.indicator isClosed_closure.measurableSet, fun y ↦ ?_, ?_⟩
  · by_cases hy : y ∈ closure (f '' F)
    · simp [indicator_of_mem hy]
    · have hempty : F ∩ f ⁻¹' {y} = ∅ :=
        eq_empty_of_forall_notMem fun x hx ↦ hy (subset_closure ⟨x, hx.1, hx.2⟩)
      simp [hempty]
  · rw [lintegral_indicator_const isClosed_closure.measurableSet, hF]
    rcases eq_or_ne K 0 with rfl | hK
    · simp [(by simpa using volume_closure_image_le_mul_ediam hf : volume (closure (f '' F)) = 0)]
    · rw [ENNReal.mul_top (ENNReal.coe_ne_zero.2 hK)]; exact le_top

/-- **Eilenberg–Harrold coarea inequality** (upper-integral form for `K`-Lipschitz maps on `F`):
for `f : X → ℝ` `K`-Lipschitz on `F` and `α : ℝ`,
`upperLIntegral volume (fun y ↦ μH[α] (F ∩ f ⁻¹' {y})) ≤ (K : ℝ≥0∞) * μH[α + 1] F`. -/
theorem eilenberg_harrold_upperLIntegral_le_of_lipschitzOnWith {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {K : ℝ≥0} {f : X → ℝ} {F : Set X}
    (hf : LipschitzOnWith K f F) {α : ℝ} :
    upperLIntegral volume (fun y ↦ μH[α] (F ∩ f ⁻¹' {y})) ≤ (K : ℝ≥0∞) * μH[α + 1] F := by
  obtain ⟨G, hGm, hGle, hGint⟩ := eilenberg_harrold_exists_measurable_le (α := α) hf
  exact (upperLIntegral_mono hGle).trans ((upperLIntegral_le_lintegral hGm).trans hGint)

/-- **Eilenberg–Harrold coarea inequality** (exact constant `1`, upper-integral form): if
`f : X → ℝ` is `1`-Lipschitz on `F`, then
`upperLIntegral volume (fun y ↦ μH[α] (F ∩ f ⁻¹' {y})) ≤ μH[α + 1] F`. -/
theorem eilenberg_harrold_upperLIntegral_le {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {f : X → ℝ} {F : Set X} (hf : LipschitzOnWith 1 f F) {α : ℝ} :
    upperLIntegral volume (fun y ↦ μH[α] (F ∩ f ⁻¹' {y})) ≤ μH[α + 1] F := by
  simpa using eilenberg_harrold_upperLIntegral_le_of_lipschitzOnWith (α := α) hf

/-- **Eilenberg–Harrold coarea inequality** (exact constant `1`, global `1`-Lipschitz
version). -/
theorem eilenberg_harrold_upperLIntegral_le_of_lipschitzWith {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {f : X → ℝ} (hf : LipschitzWith 1 f) (F : Set X)
    {α : ℝ} :
    upperLIntegral volume (fun y ↦ μH[α] (F ∩ f ⁻¹' {y})) ≤ μH[α + 1] F :=
  eilenberg_harrold_upperLIntegral_le hf.lipschitzOnWith

/-- **Eilenberg–Harrold coarea inequality** (exact constant `1`, restricted to a set
`s : Set ℝ`). -/
theorem eilenberg_harrold_setUpperLIntegral_le {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (s : Set ℝ) {f : X → ℝ} {F : Set X} (hf : LipschitzOnWith 1 f F) {α : ℝ} :
    upperLIntegral (volume.restrict s) (fun y ↦ μH[α] (F ∩ f ⁻¹' {y})) ≤ μH[α + 1] F :=
  (upperLIntegral_mono_measure Measure.restrict_le_self _).trans
    (eilenberg_harrold_upperLIntegral_le hf)

/-- **Eilenberg–Harrold coarea inequality** (exact constant `1`, lower Lebesgue integral
form). -/
theorem eilenberg_harrold_lintegral_le {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {f : X → ℝ} {F : Set X} (hf : LipschitzOnWith 1 f F) {α : ℝ} :
    ∫⁻ y, μH[α] (F ∩ f ⁻¹' {y}) ∂volume ≤ μH[α + 1] F :=
  (lintegral_le_upperLIntegral _ _).trans (eilenberg_harrold_upperLIntegral_le hf)

/-- Fiber-dimension lower bound from Eilenberg–Harrold coarea: if `f : X → ℝ` is
`K`-Lipschitz on `F` and `r ≤ dimH (F ∩ f ⁻¹' {y})` for `volume`-almost every `y` in a
positive-volume set `s : Set ℝ` with `0 < r`, then `r + 1 ≤ dimH F`. -/
theorem add_one_le_dimH_of_ae_slice_le {X : Type*} [EMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {F : Set X} {f : X → ℝ} {K : ℝ≥0} (hf : LipschitzOnWith K f F)
    {s : Set ℝ} (hs : 0 < volume s) {r : ℝ≥0} (hr : 0 < r)
    (hslice : ∀ᵐ y ∂(volume.restrict s), (r : ℝ≥0∞) ≤ dimH (F ∩ f ⁻¹' {y})) :
    (r : ℝ≥0∞) + 1 ≤ dimH F := by
  by_contra! hlt
  have hFtop : dimH F ≠ ⊤ :=
    ne_top_of_lt (hlt.trans (ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, ENNReal.one_lt_top⟩))
  let d₀ : ℝ≥0 := (dimH F).toNNReal
  have hd₀ : (d₀ : ℝ≥0∞) = dimH F := ENNReal.coe_toNNReal hFtop
  have hd₀_lt : (d₀ : ℝ) < (r : ℝ) + 1 := by
    rw [← hd₀, ← ENNReal.coe_one, ← ENNReal.coe_add, ENNReal.coe_lt_coe] at hlt
    simpa [← NNReal.coe_lt_coe] using hlt
  let a : ℝ := max 0 ((d₀ : ℝ) - 1)
  have ha_lt : a < (r : ℝ) := max_lt (NNReal.coe_pos.2 hr) (by linarith)
  let t : ℝ≥0 := ⟨(a + (r : ℝ)) / 2, by have := le_max_left (0 : ℝ) ((d₀ : ℝ) - 1); positivity⟩
  have ht_lt : t < r := by rw [← NNReal.coe_lt_coe]; change (a + (r : ℝ)) / 2 < (r : ℝ); linarith
  have hd_lt_t1 : dimH F < ((t + 1 : ℝ≥0) : ℝ≥0∞) := by
    rw [← hd₀, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe]
    have := le_max_right (0 : ℝ) ((d₀ : ℝ) - 1); change (d₀ : ℝ) < (a + (r : ℝ)) / 2 + 1; linarith
  have hF_null : μH[(t : ℝ) + 1] F = 0 := by simpa using hausdorffMeasure_of_dimH_lt hd_lt_t1
  have hupper_zero :
      upperLIntegral (volume.restrict s) (fun y ↦ μH[(t : ℝ)] (F ∩ f ⁻¹' {y})) = 0 :=
    nonpos_iff_eq_zero.1 <| (upperLIntegral_mono_measure Measure.restrict_le_self _).trans <|
      (eilenberg_harrold_upperLIntegral_le_of_lipschitzOnWith hf).trans (by simp [hF_null])
  have hae_top : ∀ᵐ y ∂(volume.restrict s), μH[(t : ℝ)] (F ∩ f ⁻¹' {y}) = ⊤ :=
    hslice.mono fun y hy ↦ hausdorffMeasure_of_lt_dimH ((ENNReal.coe_lt_coe.2 ht_lt).trans_le hy)
  exact ENNReal.top_ne_zero
    ((upperLIntegral_eq_top_of_ae_eq_top (by simp [Measure.restrict_eq_zero, hs.ne'])
      hae_top).symm.trans hupper_zero)

end EilenbergHarrold

end MeasureTheory
