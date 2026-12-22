module

public import PaperLib.Topology.MetricSpace.AssouadSpectrum.ScaleCutoff
public import PaperLib.Topology.MetricSpace.LowerSpectrum
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import PaperLib.Topology.MetricSpace.SeparatedSet
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Order.Filter.ENNReal

/-!
# Scale-Function Representation of Assouad and Lower Spectra

This module develops the scale-function representation of the Assouad spectrum
(`Metric.assouadSpectrum`) and the lower spectrum (`Metric.lowerSpectrum`) for measures on
pseudometric spaces satisfying ball-mass homogeneity (`MeasureTheory.IsBallMassHomogeneousOn`),
geometric ball-doubling ratios (`MeasureTheory.IsBallDoublingRatioOn`), and a bounded
logarithmic scale function (`MeasureTheory.IsScaleFunctionOn`).

Under these hypotheses on a totally bounded nonempty set $E \subseteq X$ with
$\mu((\overline{E})^c) = 0$, the external $R^{\theta^{-1}}$-covering numbers of $E \cap B(x, R)$
and $E \cap \overline{B}(x, R)$ are uniformly comparable to the ball-mass ratio
$\mu(B(x, R)) / \mu(B(x, R^{\theta^{-1}}))$ without requiring the ambient space $X$ to be
doubling, yielding exact `Filter.limsup` and `Filter.liminf` formulas for
$\dim_{\mathrm{A}}^{\theta}(E)$ and $\dim_{\mathrm{L}}^{\theta}(E)$ in terms of $h$.

## Main declarations

- `MeasureTheory.IsBallMassHomogeneousOn`, `MeasureTheory.IsBallDoublingRatioOn`,
  `MeasureTheory.IsScaleFunctionOn` (with `_def`, `_iff`, `_iff_div`, `_iff_sInf_sSup`, and
  monotonicity API): spatial ball-mass homogeneity, geometric doubling ratios, and bounded
  logarithmic scale functions on $E \subseteq X$.
- `MeasureTheory.IsBallMassHomogeneousOn.totallyBounded_of_isFiniteMeasure`,
  `MeasureTheory.IsBallDoublingRatioOn.exists_pow_le_ratio`,
  `MeasureTheory.IsBallDoublingRatioOn.exists_ratio_le_pow`,
  `Metric.externalCoveringNumber_inter_ball_le_of_ballMassHomogeneousOn`,
  `Metric.le_externalCoveringNumber_inter_ball_of_ballMassHomogeneousOn`: total boundedness for
  finite ball-homogeneous measures, iterated power-law ratio bounds, and covering-number
  comparisons without ambient doubling.
- `Metric.assouadDim_le_of_ballMassHomogeneousOn`,
  `Metric.assouadSpectrum_eq_limsup_scaleFunction`, `Metric.lowerSpectrum_eq_liminf_scaleFunction`,
  `Metric.assouadSpectrum_lt_top_of_scaleFunction`, `Metric.lowerSpectrum_lt_top_of_scaleFunction`,
  `Metric.toReal_assouadSpectrum_eq_limsup_scaleFunction`,
  `Metric.toReal_lowerSpectrum_eq_liminf_scaleFunction` (with `_of_isFiniteMeasure` versions):
  finite Assouad dimension, exact `Filter.limsup`/`Filter.liminf` formulas, and finiteness.
- `MeasureTheory.isBallMassHomogeneousOn_volume_restrict_Icc_zero_one`,
  `Metric.assouadSpectrum_Icc_zero_one_of_scaleFunction`,
  `Metric.lowerSpectrum_Icc_zero_one_of_scaleFunction`,
  `MeasureTheory.not_isBallDoublingRatioOn_dirac_singleton`,
  `MeasureTheory.not_isScaleFunctionOn_dirac_singleton`,
  `Metric.assouadSpectrum_univ_real`: positive and negative witnesses.

## References

* Yanzhe Li, Jun Li, Shuang Liang, Manli Lou, *Assouad type dimensions of homogeneous Moran sets
  and Cantor-like sets*, arXiv:2407.14837 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Predicates and Foundational API -/

section Predicates

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A measure $\mu$ is *ball-mass $\lambda$-homogeneous on $E$ up to scale $R_0$* if
$\lambda \ge 1$, $R_0 > 0$, all balls $B(x, r)$ with $x \in E$ and $0 < r < R_0$ have positive
finite $\mu$-measure, and $\mu(B(x_1, r)) \le \lambda \mu(B(x_2, r))$ for all $x_1, x_2 \in E$
and $0 < r < R_0$. -/
def IsBallMassHomogeneousOn (μ : Measure X) (lam R₀ : ℝ) (E : Set X) : Prop :=
  1 ≤ lam ∧ 0 < R₀ ∧
    (∀ x ∈ E, ∀ r : ℝ, 0 < r → r < R₀ → 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ⊤) ∧
    ∀ x₁ ∈ E, ∀ x₂ ∈ E, ∀ r : ℝ, 0 < r → r < R₀ →
      μ (Metric.ball x₁ r) ≤ ENNReal.ofReal lam * μ (Metric.ball x₂ r)

/-- A measure $\mu$ satisfies the *$(a, \alpha, \beta)$-ball-doubling ratio condition on $E$ up to
scale $R_0$* if $0 < a < 1 < \alpha \le \beta$, $R_0 > 0$, all balls $B(x, r)$ with $x \in E$
and $0 < r < R_0$ have positive finite $\mu$-measure, and
$\alpha \mu(B(x, a r)) \le \mu(B(x, r)) \le \beta \mu(B(x, a r))$ for all $x \in E$ and
$0 < r < R_0$. -/
def IsBallDoublingRatioOn (μ : Measure X) (a α β R₀ : ℝ) (E : Set X) : Prop :=
  0 < a ∧ a < 1 ∧ 1 < α ∧ α ≤ β ∧ 0 < R₀ ∧
    (∀ x ∈ E, ∀ r : ℝ, 0 < r → r < R₀ → 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ⊤) ∧
    ∀ x ∈ E, ∀ r : ℝ, 0 < r → r < R₀ →
      ENNReal.ofReal α * μ (Metric.ball x (a * r)) ≤ μ (Metric.ball x r) ∧
        μ (Metric.ball x r) ≤ ENNReal.ofReal β * μ (Metric.ball x (a * r))

/-- A function $h : \mathbb{R} \to \mathbb{R}$ is an *$(\varepsilon, c)$-scale function for $\mu$
on $E$* if $\varepsilon > 0$, $c \ge 0$, $h$ is bounded between positive constants $0 < m \le M$ on
$(0, \varepsilon)$, all balls $B(x, r)$ with $x \in E$ and $0 < r < \varepsilon$ have positive
finite $\mu$-measure, and $|h(r) \log r - \log \mu(B(x, r))| \le c$ on $E \times (0, \varepsilon)$.
-/
def IsScaleFunctionOn (μ : Measure X) (E : Set X) (h : ℝ → ℝ) (ε c : ℝ) : Prop :=
  0 < ε ∧ 0 ≤ c ∧
    (∃ m M : ℝ, 0 < m ∧ ∀ r : ℝ, 0 < r → r < ε → m ≤ h r ∧ h r ≤ M) ∧
    (∀ x ∈ E, ∀ r : ℝ, 0 < r → r < ε → 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ⊤) ∧
    ∀ x ∈ E, ∀ r : ℝ, 0 < r → r < ε →
      |h r * Real.log r - Real.log (μ.real (Metric.ball x r))| ≤ c

section BasicAPI

variable {μ : Measure X} {lam lam' R₀ R₀' a α β α' β' ε ε' c c' : ℝ} {E E' : Set X}
  {h : ℝ → ℝ}

/-- Definitional unfolding of `MeasureTheory.IsBallMassHomogeneousOn`. -/
theorem isBallMassHomogeneousOn_def (μ : Measure X) (lam R₀ : ℝ) (E : Set X) :
    IsBallMassHomogeneousOn μ lam R₀ E =
      (1 ≤ lam ∧ 0 < R₀ ∧ (∀ x ∈ E, ∀ r : ℝ, 0 < r → r < R₀ → 0 < μ (Metric.ball x r) ∧
        μ (Metric.ball x r) < ⊤) ∧ ∀ x₁ ∈ E, ∀ x₂ ∈ E, ∀ r : ℝ, 0 < r → r < R₀ →
          μ (Metric.ball x₁ r) ≤ ENNReal.ofReal lam * μ (Metric.ball x₂ r)) := rfl

/-- Logical characterization of `MeasureTheory.IsBallMassHomogeneousOn`. -/
@[simp, grind =]
theorem isBallMassHomogeneousOn_iff :
    IsBallMassHomogeneousOn μ lam R₀ E ↔ 1 ≤ lam ∧ 0 < R₀ ∧
      (∀ x ∈ E, ∀ r : ℝ, 0 < r → r < R₀ → 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ⊤) ∧
      ∀ x₁ ∈ E, ∀ x₂ ∈ E, ∀ r : ℝ, 0 < r → r < R₀ →
        μ (Metric.ball x₁ r) ≤ ENNReal.ofReal lam * μ (Metric.ball x₂ r) := Iff.rfl

/-- Division-ratio characterization of `MeasureTheory.IsBallMassHomogeneousOn`. -/
theorem isBallMassHomogeneousOn_iff_div :
    IsBallMassHomogeneousOn μ lam R₀ E ↔ 1 ≤ lam ∧ 0 < R₀ ∧
      (∀ x ∈ E, ∀ r : ℝ, 0 < r → r < R₀ → 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ⊤) ∧
      ∀ x₁ ∈ E, ∀ x₂ ∈ E, ∀ r : ℝ, 0 < r → r < R₀ →
        lam⁻¹ ≤ μ.real (Metric.ball x₁ r) / μ.real (Metric.ball x₂ r) ∧
          μ.real (Metric.ball x₁ r) / μ.real (Metric.ball x₂ r) ≤ lam := by
  refine and_congr_right fun hlam ↦ and_congr_right fun _ ↦ and_congr_right fun hfin ↦ ?_
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  refine ⟨fun h x₁ hx₁ x₂ hx₂ r hr0 hrR ↦ ?_, fun h x₁ hx₁ x₂ hx₂ r hr0 hrR ↦ ?_⟩
  · have hm₂ : 0 < μ.real (Metric.ball x₂ r) :=
      ENNReal.toReal_pos (hfin x₂ hx₂ r hr0 hrR).1.ne' (hfin x₂ hx₂ r hr0 hrR).2.ne
    have hle_r : ∀ {u v : X}, u ∈ E → v ∈ E →
        μ.real (Metric.ball u r) ≤ lam * μ.real (Metric.ball v r) := fun {u v} hu hv ↦ by
      have hle := h u hu v hv r hr0 hrR
      rw [← ENNReal.ofReal_toReal (hfin u hu r hr0 hrR).2.ne, ← ENNReal.ofReal_toReal
        (hfin v hv r hr0 hrR).2.ne, ← ENNReal.ofReal_mul hlam0.le] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hlam0.le ENNReal.toReal_nonneg)).mp hle
    refine ⟨?_, (div_le_iff₀ hm₂).mpr (hle_r hx₁ hx₂)⟩
    rw [inv_eq_one_div, div_le_div_iff₀ hlam0 hm₂, one_mul, mul_comm]; exact hle_r hx₂ hx₁
  · have h1 := hfin x₁ hx₁ r hr0 hrR; have h2 := hfin x₂ hx₂ r hr0 hrR
    rw [← ENNReal.ofReal_toReal h1.2.ne, ← ENNReal.ofReal_toReal h2.2.ne,
      ← ENNReal.ofReal_mul hlam0.le]
    exact ENNReal.ofReal_le_ofReal
      ((div_le_iff₀ (ENNReal.toReal_pos h2.1.ne' h2.2.ne)).mp (h x₁ hx₁ x₂ hx₂ r hr0 hrR).2)

/-- The homogeneity factor satisfies $1 \le \lambda$. -/
theorem IsBallMassHomogeneousOn.one_le_lam (H : IsBallMassHomogeneousOn μ lam R₀ E) : 1 ≤ lam := H.1
/-- The homogeneity scale horizon satisfies $0 < R_0$. -/
theorem IsBallMassHomogeneousOn.R₀_pos (H : IsBallMassHomogeneousOn μ lam R₀ E) : 0 < R₀ := H.2.1
/-- Every small ball centered in $E$ has strictly positive measure. -/
theorem IsBallMassHomogeneousOn.measure_ball_pos (H : IsBallMassHomogeneousOn μ lam R₀ E)
    {x : X} (hx : x ∈ E) {r : ℝ} (hr0 : 0 < r) (hrR : r < R₀) : 0 < μ (Metric.ball x r) :=
  (H.2.2.1 x hx r hr0 hrR).1
/-- Every small ball centered in $E$ has finite measure. -/
theorem IsBallMassHomogeneousOn.measure_ball_lt_top (H : IsBallMassHomogeneousOn μ lam R₀ E)
    {x : X} (hx : x ∈ E) {r : ℝ} (hr0 : 0 < r) (hrR : r < R₀) : μ (Metric.ball x r) < ⊤ :=
  (H.2.2.1 x hx r hr0 hrR).2
/-- Every small ball centered in $E$ has strictly positive real measure. -/
theorem IsBallMassHomogeneousOn.measureReal_ball_pos (H : IsBallMassHomogeneousOn μ lam R₀ E)
    {x : X} (hx : x ∈ E) {r : ℝ} (hr0 : 0 < r) (hrR : r < R₀) : 0 < μ.real (Metric.ball x r) :=
  ENNReal.toReal_pos (H.measure_ball_pos hx hr0 hrR).ne' (H.measure_ball_lt_top hx hr0 hrR).ne
/-- Spatial comparison $\mu(B(x_1, r)) \le \lambda \mu(B(x_2, r))$ for $x_1, x_2 \in E$. -/
theorem IsBallMassHomogeneousOn.measure_ball_le_mul (H : IsBallMassHomogeneousOn μ lam R₀ E)
    {x₁ x₂ : X} (hx₁ : x₁ ∈ E) (hx₂ : x₂ ∈ E) {r : ℝ} (hr0 : 0 < r) (hrR : r < R₀) :
    μ (Metric.ball x₁ r) ≤ ENNReal.ofReal lam * μ (Metric.ball x₂ r) :=
  H.2.2.2 x₁ hx₁ x₂ hx₂ r hr0 hrR
/-- Increasing the homogeneity constant $\lambda$ preserves
`MeasureTheory.IsBallMassHomogeneousOn`. -/
theorem IsBallMassHomogeneousOn.mono_lam (H : IsBallMassHomogeneousOn μ lam R₀ E)
    (hlam : lam ≤ lam') : IsBallMassHomogeneousOn μ lam' R₀ E :=
  ⟨H.1.trans hlam, H.2.1, H.2.2.1, fun x₁ hx₁ x₂ hx₂ r hr0 hrR ↦
    (H.2.2.2 x₁ hx₁ x₂ hx₂ r hr0 hrR).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hlam) zero_le)⟩
/-- Shrinking the positive scale horizon preserves `MeasureTheory.IsBallMassHomogeneousOn`. -/
theorem IsBallMassHomogeneousOn.mono_scale (H : IsBallMassHomogeneousOn μ lam R₀ E)
    (hR₀' : 0 < R₀') (hRle : R₀' ≤ R₀) : IsBallMassHomogeneousOn μ lam R₀' E :=
  ⟨H.1, hR₀', fun x hx r hr0 hrR ↦ H.2.2.1 x hx r hr0 (hrR.trans_le hRle),
    fun x₁ hx₁ x₂ hx₂ r hr0 hrR ↦ H.2.2.2 x₁ hx₁ x₂ hx₂ r hr0 (hrR.trans_le hRle)⟩
/-- Restricting to a subset preserves `MeasureTheory.IsBallMassHomogeneousOn`. -/
theorem IsBallMassHomogeneousOn.mono_set (H : IsBallMassHomogeneousOn μ lam R₀ E) (hE : E' ⊆ E) :
    IsBallMassHomogeneousOn μ lam R₀ E' :=
  ⟨H.1, H.2.1, fun x hx r hr0 hrR ↦ H.2.2.1 x (hE hx) r hr0 hrR,
    fun x₁ hx₁ x₂ hx₂ r hr0 hrR ↦ H.2.2.2 x₁ (hE hx₁) x₂ (hE hx₂) r hr0 hrR⟩

/-- Definitional unfolding of `MeasureTheory.IsBallDoublingRatioOn`. -/
theorem isBallDoublingRatioOn_def (μ : Measure X) (a α β R₀ : ℝ) (E : Set X) :
    IsBallDoublingRatioOn μ a α β R₀ E =
      (0 < a ∧ a < 1 ∧ 1 < α ∧ α ≤ β ∧ 0 < R₀ ∧ (∀ x ∈ E, ∀ r : ℝ, 0 < r → r < R₀ →
        0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ⊤) ∧ ∀ x ∈ E, ∀ r : ℝ, 0 < r → r < R₀ →
          ENNReal.ofReal α * μ (Metric.ball x (a * r)) ≤ μ (Metric.ball x r) ∧
            μ (Metric.ball x r) ≤ ENNReal.ofReal β * μ (Metric.ball x (a * r))) := rfl
/-- Logical characterization of `MeasureTheory.IsBallDoublingRatioOn`. -/
@[simp, grind =] theorem isBallDoublingRatioOn_iff :
    IsBallDoublingRatioOn μ a α β R₀ E ↔ 0 < a ∧ a < 1 ∧ 1 < α ∧ α ≤ β ∧ 0 < R₀ ∧
      (∀ x ∈ E, ∀ r : ℝ, 0 < r → r < R₀ → 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ⊤) ∧
      ∀ x ∈ E, ∀ r : ℝ, 0 < r → r < R₀ →
        ENNReal.ofReal α * μ (Metric.ball x (a * r)) ≤ μ (Metric.ball x r) ∧
          μ (Metric.ball x r) ≤ ENNReal.ofReal β * μ (Metric.ball x (a * r)) := Iff.rfl
/-- Division-ratio characterization of `MeasureTheory.IsBallDoublingRatioOn`. -/
theorem isBallDoublingRatioOn_iff_div :
    IsBallDoublingRatioOn μ a α β R₀ E ↔ 0 < a ∧ a < 1 ∧ 1 < α ∧ α ≤ β ∧ 0 < R₀ ∧
      (∀ x ∈ E, ∀ r : ℝ, 0 < r → r < R₀ → 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ⊤) ∧
      ∀ x ∈ E, ∀ r : ℝ, 0 < r → r < R₀ →
        α ≤ μ.real (Metric.ball x r) / μ.real (Metric.ball x (a * r)) ∧
          μ.real (Metric.ball x r) / μ.real (Metric.ball x (a * r)) ≤ β := by
  refine and_congr_right fun ha0 ↦ and_congr_right fun ha1 ↦ and_congr_right fun hα1 ↦
    and_congr_right fun hαβ ↦ and_congr_right fun _ ↦ and_congr_right fun hfin ↦ ?_
  have hα_nn : 0 ≤ α := (zero_lt_one.trans hα1).le; have hβ_nn : 0 ≤ β := hα_nn.trans hαβ
  refine forall₂_congr fun x hx ↦ forall₂_congr fun r hr0 ↦ forall_congr' fun hrR ↦ ?_
  have h1 := hfin x hx r hr0 hrR
  have h2 := hfin x hx (a * r) (mul_pos ha0 hr0) ((mul_lt_of_lt_one_left hr0 ha1).trans hrR)
  have hm2 : 0 < μ.real (Metric.ball x (a * r)) := ENNReal.toReal_pos h2.1.ne' h2.2.ne
  rw [← ENNReal.ofReal_toReal h1.2.ne, ← ENNReal.ofReal_toReal h2.2.ne, ← ENNReal.ofReal_mul hα_nn,
    ← ENNReal.ofReal_mul hβ_nn, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hβ_nn ENNReal.toReal_nonneg)]
  simp only [Measure.real] at hm2 ⊢; rw [le_div_iff₀ hm2, div_le_iff₀ hm2]
/-- Positivity $0 < a$ of the radius contraction ratio. -/
theorem IsBallDoublingRatioOn.a_pos (H : IsBallDoublingRatioOn μ a α β R₀ E) : 0 < a := H.1
/-- Strict sub-unit bound $a < 1$ of the radius contraction ratio. -/
theorem IsBallDoublingRatioOn.a_lt_one (H : IsBallDoublingRatioOn μ a α β R₀ E) : a < 1 := H.2.1
/-- Lower doubling ratio satisfies $1 < \alpha$. -/
theorem IsBallDoublingRatioOn.one_lt_alpha (H : IsBallDoublingRatioOn μ a α β R₀ E) :
    1 < α := H.2.2.1
/-- Ordering $\alpha \le \beta$ of the doubling ratio bounds. -/
theorem IsBallDoublingRatioOn.alpha_le_beta (H : IsBallDoublingRatioOn μ a α β R₀ E) :
    α ≤ β := H.2.2.2.1
/-- Scale horizon satisfies $0 < R_0$. -/
theorem IsBallDoublingRatioOn.R₀_pos (H : IsBallDoublingRatioOn μ a α β R₀ E) :
    0 < R₀ := H.2.2.2.2.1
/-- Every small ball centered in $E$ has strictly positive measure. -/
theorem IsBallDoublingRatioOn.measure_ball_pos (H : IsBallDoublingRatioOn μ a α β R₀ E)
    {x : X} (hx : x ∈ E) {r : ℝ} (hr0 : 0 < r) (hrR : r < R₀) : 0 < μ (Metric.ball x r) :=
  (H.2.2.2.2.2.1 x hx r hr0 hrR).1
/-- Every small ball centered in $E$ has finite measure. -/
theorem IsBallDoublingRatioOn.measure_ball_lt_top (H : IsBallDoublingRatioOn μ a α β R₀ E)
    {x : X} (hx : x ∈ E) {r : ℝ} (hr0 : 0 < r) (hrR : r < R₀) : μ (Metric.ball x r) < ⊤ :=
  (H.2.2.2.2.2.1 x hx r hr0 hrR).2
/-- Every small ball centered in $E$ has strictly positive real measure. -/
theorem IsBallDoublingRatioOn.measureReal_ball_pos (H : IsBallDoublingRatioOn μ a α β R₀ E)
    {x : X} (hx : x ∈ E) {r : ℝ} (hr0 : 0 < r) (hrR : r < R₀) : 0 < μ.real (Metric.ball x r) :=
  ENNReal.toReal_pos (H.measure_ball_pos hx hr0 hrR).ne' (H.measure_ball_lt_top hx hr0 hrR).ne
/-- Widening the ratio interval $[\alpha, \beta] \subseteq [\alpha', \beta']$ preserves
`MeasureTheory.IsBallDoublingRatioOn`. -/
theorem IsBallDoublingRatioOn.mono_const (H : IsBallDoublingRatioOn μ a α β R₀ E)
    (hα' : 1 < α') (hα : α' ≤ α) (hβ : β ≤ β') : IsBallDoublingRatioOn μ a α' β' R₀ E :=
  ⟨H.1, H.2.1, hα', hα.trans (H.alpha_le_beta.trans hβ), H.R₀_pos, H.2.2.2.2.2.1,
    fun x hx r hr0 hrR ↦ ⟨(mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hα) zero_le).trans
      (H.2.2.2.2.2.2 x hx r hr0 hrR).1, (H.2.2.2.2.2.2 x hx r hr0 hrR).2.trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hβ) zero_le)⟩⟩
/-- Shrinking the positive scale horizon preserves `MeasureTheory.IsBallDoublingRatioOn`. -/
theorem IsBallDoublingRatioOn.mono_scale (H : IsBallDoublingRatioOn μ a α β R₀ E)
    (hR₀' : 0 < R₀') (hRle : R₀' ≤ R₀) : IsBallDoublingRatioOn μ a α β R₀' E :=
  ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, hR₀', fun x hx r hr0 hrR ↦ H.2.2.2.2.2.1 x hx r hr0
    (hrR.trans_le hRle), fun x hx r hr0 hrR ↦ H.2.2.2.2.2.2 x hx r hr0 (hrR.trans_le hRle)⟩
/-- Restricting to a subset preserves `MeasureTheory.IsBallDoublingRatioOn`. -/
theorem IsBallDoublingRatioOn.mono_set (H : IsBallDoublingRatioOn μ a α β R₀ E) (hE : E' ⊆ E) :
    IsBallDoublingRatioOn μ a α β R₀ E' :=
  ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.R₀_pos, fun x hx r hr0 hrR ↦ H.2.2.2.2.2.1 x (hE hx)
    r hr0 hrR, fun x hx r hr0 hrR ↦ H.2.2.2.2.2.2 x (hE hx) r hr0 hrR⟩

/-- Definitional unfolding of `MeasureTheory.IsScaleFunctionOn`. -/
theorem isScaleFunctionOn_def (μ : Measure X) (E : Set X) (h : ℝ → ℝ) (ε c : ℝ) :
    IsScaleFunctionOn μ E h ε c = (0 < ε ∧ 0 ≤ c ∧ (∃ m M : ℝ, 0 < m ∧ ∀ r : ℝ, 0 < r → r < ε →
      m ≤ h r ∧ h r ≤ M) ∧ (∀ x ∈ E, ∀ r : ℝ, 0 < r → r < ε → 0 < μ (Metric.ball x r) ∧
        μ (Metric.ball x r) < ⊤) ∧ ∀ x ∈ E, ∀ r : ℝ, 0 < r → r < ε →
        |h r * Real.log r - Real.log (μ.real (Metric.ball x r))| ≤ c) := rfl
/-- Logical characterization of `MeasureTheory.IsScaleFunctionOn`. -/
@[simp, grind =] theorem isScaleFunctionOn_iff :
    IsScaleFunctionOn μ E h ε c ↔ 0 < ε ∧ 0 ≤ c ∧
      (∃ m M : ℝ, 0 < m ∧ ∀ r : ℝ, 0 < r → r < ε → m ≤ h r ∧ h r ≤ M) ∧
      (∀ x ∈ E, ∀ r : ℝ, 0 < r → r < ε → 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ⊤) ∧
      ∀ x ∈ E, ∀ r : ℝ, 0 < r → r < ε →
        |h r * Real.log r - Real.log (μ.real (Metric.ball x r))| ≤ c := Iff.rfl
/-- Infimum/supremum characterization of the positive boundedness condition in
`MeasureTheory.IsScaleFunctionOn`. -/
theorem isScaleFunctionOn_iff_sInf_sSup :
    IsScaleFunctionOn μ E h ε c ↔ 0 < ε ∧ 0 ≤ c ∧
      (0 < sInf (h '' Set.Ioo 0 ε) ∧ BddBelow (h '' Set.Ioo 0 ε) ∧ BddAbove (h '' Set.Ioo 0 ε)) ∧
      (∀ x ∈ E, ∀ r : ℝ, 0 < r → r < ε → 0 < μ (Metric.ball x r) ∧ μ (Metric.ball x r) < ⊤) ∧
      ∀ x ∈ E, ∀ r : ℝ, 0 < r → r < ε →
        |h r * Real.log r - Real.log (μ.real (Metric.ball x r))| ≤ c := by
  refine and_congr_right fun hε ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  have hne : (h '' Set.Ioo 0 ε).Nonempty := ⟨h (ε / 2), ε / 2, ⟨half_pos hε, half_lt_self hε⟩, rfl⟩
  exact ⟨fun ⟨m, M, hm, hbd⟩ ↦
      ⟨hm.trans_le (le_csInf hne (by rintro _ ⟨r, hr, rfl⟩; exact (hbd r hr.1 hr.2).1)),
      ⟨m, by rintro _ ⟨r, hr, rfl⟩; exact (hbd r hr.1 hr.2).1⟩,
      ⟨M, by rintro _ ⟨r, hr, rfl⟩; exact (hbd r hr.1 hr.2).2⟩⟩,
    fun ⟨hsInf, hbb, hba⟩ ↦ ⟨sInf (h '' Set.Ioo 0 ε), sSup (h '' Set.Ioo 0 ε), hsInf,
      fun r hr0 hrε ↦ ⟨csInf_le hbb ⟨r, ⟨hr0, hrε⟩, rfl⟩, le_csSup hba ⟨r, ⟨hr0, hrε⟩, rfl⟩⟩⟩⟩
/-- Scale horizon satisfies $0 < \varepsilon$. -/
theorem IsScaleFunctionOn.eps_pos (H : IsScaleFunctionOn μ E h ε c) : 0 < ε := H.1
/-- Approximation error bound satisfies $0 \le c$. -/
theorem IsScaleFunctionOn.c_nonneg (H : IsScaleFunctionOn μ E h ε c) : 0 ≤ c := H.2.1
/-- Positive lower and upper bounds on $h$ on $(0, \varepsilon)$. -/
theorem IsScaleFunctionOn.exists_bounds (H : IsScaleFunctionOn μ E h ε c) :
    ∃ m M : ℝ, 0 < m ∧ ∀ r : ℝ, 0 < r → r < ε → m ≤ h r ∧ h r ≤ M := H.2.2.1
/-- Every small ball centered in $E$ has strictly positive measure. -/
theorem IsScaleFunctionOn.measure_ball_pos (H : IsScaleFunctionOn μ E h ε c)
    {x : X} (hx : x ∈ E) {r : ℝ} (hr0 : 0 < r) (hrε : r < ε) : 0 < μ (Metric.ball x r) :=
  (H.2.2.2.1 x hx r hr0 hrε).1
/-- Every small ball centered in $E$ has finite measure. -/
theorem IsScaleFunctionOn.measure_ball_lt_top (H : IsScaleFunctionOn μ E h ε c)
    {x : X} (hx : x ∈ E) {r : ℝ} (hr0 : 0 < r) (hrε : r < ε) : μ (Metric.ball x r) < ⊤ :=
  (H.2.2.2.1 x hx r hr0 hrε).2
/-- Every small ball centered in $E$ has strictly positive real measure. -/
theorem IsScaleFunctionOn.measureReal_ball_pos (H : IsScaleFunctionOn μ E h ε c)
    {x : X} (hx : x ∈ E) {r : ℝ} (hr0 : 0 < r) (hrε : r < ε) : 0 < μ.real (Metric.ball x r) :=
  ENNReal.toReal_pos (H.measure_ball_pos hx hr0 hrε).ne' (H.measure_ball_lt_top hx hr0 hrε).ne
/-- Logarithmic approximation bound $|h(r) \log r - \log \mu(B(x, r))| \le c$. -/
theorem IsScaleFunctionOn.abs_sub_log_le (H : IsScaleFunctionOn μ E h ε c) {x : X} (hx : x ∈ E)
    {r : ℝ} (hr0 : 0 < r) (hrε : r < ε) :
    |h r * Real.log r - Real.log (μ.real (Metric.ball x r))| ≤ c := H.2.2.2.2 x hx r hr0 hrε
/-- Increasing the error tolerance $c$ preserves `MeasureTheory.IsScaleFunctionOn`. -/
theorem IsScaleFunctionOn.mono_const (H : IsScaleFunctionOn μ E h ε c) (hc : c ≤ c') :
    IsScaleFunctionOn μ E h ε c' :=
  ⟨H.1, H.2.1.trans hc, H.2.2.1, H.2.2.2.1,
    fun x hx r hr0 hrε ↦ (H.2.2.2.2 x hx r hr0 hrε).trans hc⟩
/-- Shrinking the scale horizon preserves `MeasureTheory.IsScaleFunctionOn`. -/
theorem IsScaleFunctionOn.mono_scale (H : IsScaleFunctionOn μ E h ε c)
    (hε' : 0 < ε') (hεle : ε' ≤ ε) : IsScaleFunctionOn μ E h ε' c :=
  ⟨hε', H.2.1, let ⟨m, M, hm, hbd⟩ := H.2.2.1
    ⟨m, M, hm, fun r hr0 hrε ↦ hbd r hr0 (hrε.trans_le hεle)⟩,
    fun x hx r hr0 hrε ↦ H.2.2.2.1 x hx r hr0 (hrε.trans_le hεle),
    fun x hx r hr0 hrε ↦ H.2.2.2.2 x hx r hr0 (hrε.trans_le hεle)⟩
/-- Restricting to a subset preserves `MeasureTheory.IsScaleFunctionOn`. -/
theorem IsScaleFunctionOn.mono_set (H : IsScaleFunctionOn μ E h ε c) (hE : E' ⊆ E) :
    IsScaleFunctionOn μ E' h ε c :=
  ⟨H.1, H.2.1, H.2.2.1, fun x hx r hr0 hrε ↦ H.2.2.2.1 x (hE hx) r hr0 hrε,
    fun x hx r hr0 hrε ↦ H.2.2.2.2 x (hE hx) r hr0 hrε⟩

end BasicAPI

end Predicates

/-! ### Total Boundedness and Iterated Doubling Ratio Bounds -/

section StructuralBounds

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- A finite measure that is ball-mass homogeneous on $E$ forces $E$ to be totally bounded. -/
theorem IsBallMassHomogeneousOn.totallyBounded_of_isFiniteMeasure
    [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {lam R₀ : ℝ} {E : Set X}
    (H : IsBallMassHomogeneousOn μ lam R₀ E) : TotallyBounded E := by
  rcases E.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩; · exact totallyBounded_empty
  refine Metric.totallyBounded_iff.mpr fun ε hε ↦ ?_
  let δ : ℝ := min ε R₀; have hδ_pos : 0 < δ := lt_min hε H.R₀_pos
  have hδ2_pos : 0 < δ / 2 := half_pos hδ_pos
  have hδ2_lt : δ / 2 < R₀ := (half_lt_self hδ_pos).trans_le (min_le_right ε R₀)
  obtain ⟨B, hBE, hBsep, hBcov, -⟩ := Metric.exists_maximal_isSeparatedBy (C := E) hδ_pos
  have hBfin : B.Finite := by
    by_contra hBinf
    have hlam0 : 0 < lam := zero_lt_one.trans_le H.one_le_lam
    have hm₀ : 0 < μ.real (Metric.ball x₀ (δ / 2)) / lam :=
      div_pos (H.measureReal_ball_pos hx₀ hδ2_pos hδ2_lt) hlam0
    obtain ⟨N, hN⟩ := exists_nat_gt (μ.real Set.univ / (μ.real (Metric.ball x₀ (δ / 2)) / lam))
    obtain ⟨F, hFB, hFcard⟩ := Set.Infinite.exists_subset_card_eq hBinf N
    have hsum_enn : ∑ _y ∈ F, μ (Metric.ball x₀ (δ / 2)) / ENNReal.ofReal lam ≤ μ Set.univ := calc
      ∑ _y ∈ F, μ (Metric.ball x₀ (δ / 2)) / ENNReal.ofReal lam
        ≤ ∑ y ∈ F, μ (Metric.ball y (δ / 2)) := Finset.sum_le_sum fun y hy ↦
          ENNReal.div_le_of_le_mul' (H.measure_ball_le_mul hx₀ (hBE (hFB hy)) hδ2_pos hδ2_lt)
      _ = μ (⋃ y ∈ F, Metric.ball y (δ / 2)) := (measure_biUnion_finset (fun y hy z hz hyz ↦
          hBsep.disjoint_ball (hFB hy) (hFB hz) hyz (by linarith))
          fun _ _ ↦ measurableSet_ball).symm
      _ ≤ μ Set.univ := measure_mono (subset_univ _)
    have hle := ENNReal.toReal_mono (measure_ne_top μ Set.univ) hsum_enn
    have hterm : (μ (Metric.ball x₀ (δ / 2)) / ENNReal.ofReal lam).toReal =
        μ.real (Metric.ball x₀ (δ / 2)) / lam := by
      rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hlam0.le]; rfl
    rw [Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      hterm, hFcard, ← Measure.real_def] at hle
    linarith [(div_lt_iff₀ hm₀).mp hN]
  exact ⟨B, hBfin, hBcov.trans (iUnion₂_mono fun _ _ ↦ Metric.ball_subset_ball (min_le_left ε R₀))⟩

section DoublingRatioIterated

variable {μ : Measure X} {a α β R₀ : ℝ} {E : Set X}

private lemma doublingRatio_iter_step (H : IsBallDoublingRatioOn μ a α β R₀ E) {x : X}
    (hx : x ∈ E) {R : ℝ} (hR0 : 0 < R) (hRR₀ : R < R₀) (k : ℕ) :
    α * μ.real (Metric.ball x (a * (a ^ k * R))) ≤ μ.real (Metric.ball x (a ^ k * R)) ∧
      μ.real (Metric.ball x (a ^ k * R)) ≤ β * μ.real (Metric.ball x (a * (a ^ k * R))) := by
  have hak0 : 0 < a ^ k * R := mul_pos (pow_pos H.a_pos k) hR0
  have hakR₀ : a ^ k * R < R₀ :=
    (mul_le_of_le_one_left hR0.le (pow_le_one₀ H.a_pos.le H.a_lt_one.le)).trans_lt hRR₀
  have hm := H.measureReal_ball_pos hx (mul_pos H.a_pos hak0)
    ((mul_lt_of_lt_one_left hak0 H.a_lt_one).trans hakR₀)
  have hd := (isBallDoublingRatioOn_iff_div.mp H).2.2.2.2.2.2 x hx (a ^ k * R) hak0 hakR₀
  exact ⟨(le_div_iff₀ hm).mp hd.1, (div_le_iff₀ hm).mp hd.2⟩

/-- Lower iterated geometric doubling ratio bound:
$\alpha^k \mu(B(x, a^k R)) \le \mu(B(x, R))$ for $x \in E$ and $0 < R < R_0$. -/
theorem IsBallDoublingRatioOn.pow_mul_measureReal_ball_le
    (H : IsBallDoublingRatioOn μ a α β R₀ E) {x : X} (hx : x ∈ E) {R : ℝ}
    (hR0 : 0 < R) (hRR₀ : R < R₀) (k : ℕ) :
    α ^ k * μ.real (Metric.ball x (a ^ k * R)) ≤ μ.real (Metric.ball x R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    exact ((mul_le_mul_of_nonneg_left (doublingRatio_iter_step H hx hR0 hRR₀ k).1
      (pow_nonneg (zero_lt_one.trans H.one_lt_alpha).le k)).trans ih).trans_eq'
      (by rw [pow_succ, pow_succ', mul_assoc, mul_assoc])

/-- Upper iterated geometric doubling ratio bound:
$\mu(B(x, R)) \le \beta^k \mu(B(x, a^k R))$ for $x \in E$ and $0 < R < R_0$. -/
theorem IsBallDoublingRatioOn.measureReal_ball_le_pow_mul
    (H : IsBallDoublingRatioOn μ a α β R₀ E) {x : X} (hx : x ∈ E) {R : ℝ}
    (hR0 : 0 < R) (hRR₀ : R < R₀) (k : ℕ) :
    μ.real (Metric.ball x R) ≤ β ^ k * μ.real (Metric.ball x (a ^ k * R)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    exact (ih.trans (mul_le_mul_of_nonneg_left (doublingRatio_iter_step H hx hR0 hRR₀ k).2
      (pow_nonneg (zero_lt_one.trans (H.one_lt_alpha.trans_le H.alpha_le_beta)).le k))).trans_eq
      (by rw [pow_succ, pow_succ', mul_assoc, mul_assoc])

private lemma exists_nat_pow_bracket {a r R : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr0 : 0 < r) (hrR : r ≤ R) : ∃ k : ℕ, a ^ (k + 1) * R < r ∧ r ≤ a ^ k * R := by
  have hex : ∃ m : ℕ, a ^ m * R < r := by
    have ht : Tendsto (fun m : ℕ ↦ a ^ m * R) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha0.le ha1).mul_const R
    obtain ⟨m, hm⟩ := eventually_atTop.mp (ht.eventually (eventually_lt_nhds hr0))
    exact ⟨m, hm m le_rfl⟩
  classical
  let m : ℕ := Nat.find hex; have hsp : a ^ m * R < r := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra hm0; rw [Nat.eq_zero_of_le_zero (not_lt.mp hm0), pow_zero, one_mul] at hsp
    exact hrR.not_gt hsp
  exact ⟨m - 1, by rwa [Nat.sub_add_cancel hm_pos],
    not_lt.mp (Nat.find_min hex (Nat.sub_lt hm_pos Nat.zero_lt_one))⟩

private lemma inv_pow_rpow_log_div {a c : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hc : 0 < c) (n : ℕ) :
    ((a⁻¹) ^ n) ^ (Real.log c / (-Real.log a)) = c ^ n := by
  have hbase : (a⁻¹) ^ (Real.log c / (-Real.log a)) = c := by
    rw [Real.rpow_def_of_pos (inv_pos.mpr ha0), Real.log_inv, ← mul_div_assoc, neg_mul,
      neg_div_neg_eq, mul_div_cancel_left₀ _ (Real.log_neg ha0 ha1).ne, Real.exp_log hc]
  rw [← Real.rpow_natCast (a⁻¹) n, ← Real.rpow_mul (inv_nonneg.mpr ha0.le), mul_comm (n : ℝ),
    Real.rpow_mul (inv_nonneg.mpr ha0.le), hbase, Real.rpow_natCast]

/-- Explicit upper iterated power-law bound for `MeasureTheory.IsBallDoublingRatioOn`:
for $x \in E$ and $0 < r \le R < R_0$,
$\mu(B(x, R)) \le \beta (R / r)^{\log \beta / (-\log a)} \mu(B(x, r))$. -/
theorem IsBallDoublingRatioOn.measureReal_ball_le_rpow_mul
    (H : IsBallDoublingRatioOn μ a α β R₀ E) {x : X} (hx : x ∈ E) {r R : ℝ}
    (hr0 : 0 < r) (hrR : r ≤ R) (hRR₀ : R < R₀) :
    μ.real (Metric.ball x R) ≤
      β * (R / r) ^ (Real.log β / (-Real.log a)) * μ.real (Metric.ball x r) := by
  have hR0 : 0 < R := hr0.trans_le hrR; have hβ1 : 1 < β := H.one_lt_alpha.trans_le H.alpha_le_beta
  have hβ0 : 0 < β := zero_lt_one.trans hβ1
  have hs0 : 0 < Real.log β / (-Real.log a) :=
    div_pos (Real.log_pos hβ1) (neg_pos.mpr (Real.log_neg H.a_pos H.a_lt_one))
  obtain ⟨k, hlo, hhi⟩ := exists_nat_pow_bracket H.a_pos H.a_lt_one hr0 hrR
  have hball_le := ENNReal.toReal_mono (H.measure_ball_lt_top hx hr0 (hrR.trans_lt hRR₀)).ne
    (measure_mono (Metric.ball_subset_ball hlo.le))
  have hbase : (a⁻¹) ^ k ≤ R / r := by
    rw [inv_pow, inv_eq_one_div, div_le_div_iff₀ (pow_pos H.a_pos k) hr0, one_mul, mul_comm]
    exact hhi
  have hpow_le : β ^ k ≤ (R / r) ^ (Real.log β / (-Real.log a)) :=
    (inv_pow_rpow_log_div H.a_pos H.a_lt_one hβ0 k) ▸
      Real.rpow_le_rpow (pow_nonneg (inv_nonneg.mpr H.a_pos.le) k) hbase hs0.le
  have hstep := H.measureReal_ball_le_pow_mul hx hR0 hRR₀ (k + 1); rw [pow_succ' β k] at hstep
  exact hstep.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow_le hβ0.le) hball_le
    ENNReal.toReal_nonneg (mul_nonneg hβ0.le (Real.rpow_nonneg (div_nonneg hR0.le hr0.le) _)))

/-- Extended-real upper iterated power-law bound for `MeasureTheory.IsBallDoublingRatioOn`. -/
theorem IsBallDoublingRatioOn.measure_ball_le_rpow_mul
    (H : IsBallDoublingRatioOn μ a α β R₀ E) {x : X} (hx : x ∈ E) {r R : ℝ}
    (hr0 : 0 < r) (hrR : r ≤ R) (hRR₀ : R < R₀) :
    μ (Metric.ball x R) ≤
      ENNReal.ofReal (β * (R / r) ^ (Real.log β / (-Real.log a))) * μ (Metric.ball x r) := by
  rw [← ENNReal.ofReal_toReal (H.measure_ball_lt_top hx (hr0.trans_le hrR) hRR₀).ne,
    ← ENNReal.ofReal_toReal (H.measure_ball_lt_top hx hr0 (hrR.trans_lt hRR₀)).ne,
    ← ENNReal.ofReal_mul (mul_nonneg (zero_lt_one.trans (H.one_lt_alpha.trans_le
      H.alpha_le_beta)).le (Real.rpow_nonneg (div_nonneg (hr0.trans_le hrR).le hr0.le) _))]
  exact ENNReal.ofReal_le_ofReal (H.measureReal_ball_le_rpow_mul hx hr0 hrR hRR₀)

/-- Explicit lower iterated power-law bound for `MeasureTheory.IsBallDoublingRatioOn`:
for $x \in E$ and $0 < r \le R < R_0$,
$\alpha^{-1} (R / r)^{\log \alpha / (-\log a)} \mu(B(x, r)) \le \mu(B(x, R))$. -/
theorem IsBallDoublingRatioOn.rpow_mul_measureReal_ball_le
    (H : IsBallDoublingRatioOn μ a α β R₀ E) {x : X} (hx : x ∈ E) {r R : ℝ}
    (hr0 : 0 < r) (hrR : r ≤ R) (hRR₀ : R < R₀) :
    α⁻¹ * (R / r) ^ (Real.log α / (-Real.log a)) * μ.real (Metric.ball x r) ≤
      μ.real (Metric.ball x R) := by
  have hR0 : 0 < R := hr0.trans_le hrR; have hα0 : 0 < α := zero_lt_one.trans H.one_lt_alpha
  have ht0 : 0 < Real.log α / (-Real.log a) :=
    div_pos (Real.log_pos H.one_lt_alpha) (neg_pos.mpr (Real.log_neg H.a_pos H.a_lt_one))
  obtain ⟨k, _, hhi⟩ := exists_nat_pow_bracket H.a_pos H.a_lt_one hr0 hrR
  have hball_le := ENNReal.toReal_mono (H.measure_ball_lt_top hx (mul_pos (pow_pos H.a_pos k) hR0)
    ((mul_le_of_le_one_left hR0.le (pow_le_one₀ H.a_pos.le H.a_lt_one.le)).trans_lt hRR₀)).ne
    (measure_mono (Metric.ball_subset_ball hhi))
  have hbase : R / r ≤ (a⁻¹) ^ (k + 1) := by
    rw [inv_pow, inv_eq_one_div, div_le_div_iff₀ hr0 (pow_pos H.a_pos (k + 1)), one_mul]; linarith
  have hpow := Real.rpow_le_rpow (div_nonneg hR0.le hr0.le) hbase ht0.le
  rw [inv_pow_rpow_log_div H.a_pos H.a_lt_one hα0 (k + 1), pow_succ'] at hpow
  have hpow_le : α⁻¹ * (R / r) ^ (Real.log α / (-Real.log a)) ≤ α ^ k := by
    have hmul := mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hα0.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hα0.ne', one_mul] at hmul
  exact (mul_le_mul hpow_le hball_le ENNReal.toReal_nonneg (pow_nonneg hα0.le k)).trans
    (H.pow_mul_measureReal_ball_le hx hR0 hRR₀ k)

/-- Extended-real lower iterated power-law bound for `MeasureTheory.IsBallDoublingRatioOn`. -/
theorem IsBallDoublingRatioOn.rpow_mul_measure_ball_le
    (H : IsBallDoublingRatioOn μ a α β R₀ E) {x : X} (hx : x ∈ E) {r R : ℝ}
    (hr0 : 0 < r) (hrR : r ≤ R) (hRR₀ : R < R₀) :
    ENNReal.ofReal (α⁻¹ * (R / r) ^ (Real.log α / (-Real.log a))) * μ (Metric.ball x r) ≤
      μ (Metric.ball x R) := by
  rw [← ENNReal.ofReal_toReal (H.measure_ball_lt_top hx (hr0.trans_le hrR) hRR₀).ne,
    ← ENNReal.ofReal_toReal (H.measure_ball_lt_top hx hr0 (hrR.trans_lt hRR₀)).ne,
    ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (zero_lt_one.trans H.one_lt_alpha).le)
      (Real.rpow_nonneg (div_nonneg (hr0.trans_le hrR).le hr0.le) _))]
  exact ENNReal.ofReal_le_ofReal (H.rpow_mul_measureReal_ball_le hx hr0 hrR hRR₀)

/-- Existence of a positive power-law lower bound on $\mu(B(x, R)) / \mu(B(x, r))$ for
$0 < r \le R < R_0$. -/
theorem IsBallDoublingRatioOn.exists_pow_le_ratio (H : IsBallDoublingRatioOn μ a α β R₀ E) :
    ∃ C s : ℝ, 0 < C ∧ 0 < s ∧ ∀ x ∈ E, ∀ r R : ℝ, 0 < r → r ≤ R → R < R₀ →
      C * (R / r) ^ s ≤ μ.real (Metric.ball x R) / μ.real (Metric.ball x r) :=
  ⟨α⁻¹, Real.log α / (-Real.log a), inv_pos.mpr (zero_lt_one.trans H.one_lt_alpha),
    div_pos (Real.log_pos H.one_lt_alpha) (neg_pos.mpr (Real.log_neg H.a_pos H.a_lt_one)),
    fun _ hx _ _ hr0 hrR hRR₀ ↦ (le_div_iff₀ (H.measureReal_ball_pos hx hr0
      (hrR.trans_lt hRR₀))).mpr (H.rpow_mul_measureReal_ball_le hx hr0 hrR hRR₀)⟩

/-- Existence of a positive power-law upper bound on $\mu(B(x, R)) / \mu(B(x, r))$ for
$0 < r \le R < R_0$. -/
theorem IsBallDoublingRatioOn.exists_ratio_le_pow (H : IsBallDoublingRatioOn μ a α β R₀ E) :
    ∃ C s : ℝ, 0 < C ∧ 0 < s ∧ ∀ x ∈ E, ∀ r R : ℝ, 0 < r → r ≤ R → R < R₀ →
      μ (Metric.ball x R) ≤ ENNReal.ofReal (C * (R / r) ^ s) * μ (Metric.ball x r) :=
  have hβ1 : 1 < β := H.one_lt_alpha.trans_le H.alpha_le_beta
  ⟨β, Real.log β / (-Real.log a), zero_lt_one.trans hβ1,
    div_pos (Real.log_pos hβ1) (neg_pos.mpr (Real.log_neg H.a_pos H.a_lt_one)),
    fun _ hx _ _ hr0 hrR hRR₀ ↦ H.measure_ball_le_rpow_mul hx hr0 hrR hRR₀⟩

/-- Constant-factor ball-mass doubling bound: for $k \ge 1$ and $0 < r$ with $k r < R_0$,
$\mu(B(x, k r)) \le \beta k^{\log \beta / (-\log a)} \mu(B(x, r))$. -/
theorem IsBallDoublingRatioOn.measureReal_ball_mul_le
    (H : IsBallDoublingRatioOn μ a α β R₀ E) {x : X} (hx : x ∈ E) {k r : ℝ}
    (hk : 1 ≤ k) (hr0 : 0 < r) (hkr : k * r < R₀) :
    μ.real (Metric.ball x (k * r)) ≤
      β * k ^ (Real.log β / (-Real.log a)) * μ.real (Metric.ball x r) := by
  have h := H.measureReal_ball_le_rpow_mul hx hr0 (le_mul_of_one_le_left hr0.le hk) hkr
  rwa [mul_div_cancel_right₀ k hr0.ne'] at h

end DoublingRatioIterated

end StructuralBounds

end MeasureTheory

/-! ### Covering Number Comparisons Without Ambient Doubling -/

namespace Metric

section CoveringComparisons

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Upper external covering-number bound from ball-mass homogeneity on an arbitrary totally
bounded subset of a pseudometric space (no ambient `[IsDoubling X]` assumption). -/
theorem externalCoveringNumber_inter_closedBall_le_of_ballMassHomogeneousOn
    [OpensMeasurableSpace X] {μ : Measure X} {lam R₀ : ℝ} {E : Set X}
    (H : IsBallMassHomogeneousOn μ lam R₀ E) (hE_tb : TotallyBounded E)
    {x : X} (hx : x ∈ E) {r : ℝ≥0} (hr : 0 < r) {R : ℝ} (hR : 0 ≤ R)
    (hRr : R + (r : ℝ) < R₀) :
    (externalCoveringNumber r (E ∩ closedBall x R) : ℝ≥0∞) ≤
      ENNReal.ofReal (lam * μ.real (ball x (R + r)) / μ.real (ball x (r / 2))) := by
  have hr_pos : (0 : ℝ) < r := hr; have hr2_pos : (0 : ℝ) < (r : ℝ) / 2 := half_pos hr_pos
  have hr2_lt : (r : ℝ) / 2 < R₀ := by linarith
  obtain ⟨P, hPE, hPsep, hPcov, -⟩ := exists_maximal_isSeparatedBy (C := E ∩ closedBall x R) hr_pos
  have hPfin : P.Finite := by
    obtain ⟨t, ht_fin, ht_cov⟩ :=
      totallyBounded_iff.mp (hE_tb.subset (hPE.trans inter_subset_left)) ((r : ℝ) / 2) hr2_pos
    choose f hf using fun p : P ↦
        show ∃ z : ht_fin.toFinset, (p : X) ∈ ball (z : X) ((r : ℝ) / 2) from by
      rcases mem_iUnion₂.mp (ht_cov p.property) with ⟨z, hzt, hpz⟩
      exact ⟨⟨z, ht_fin.mem_toFinset.mpr hzt⟩, hpz⟩
    have : Finite P := Finite.of_injective f fun p₁ p₂ hfeq ↦ Subtype.ext <| hPsep.eq_of_mem_ball
      p₁.property p₂.property (mem_ball_comm.mp (hf p₁)) (hfeq ▸ mem_ball_comm.mp (hf p₂))
          (by linarith)
    exact Set.toFinite P
  let FP : Finset X := hPfin.toFinset
  have hFP_cov : IsCover r (E ∩ closedBall x R) (FP : Set X) := by
    rw [isCover_iff_subset_iUnion_closedBall]
    exact hPcov.trans <| by
      simpa only [FP, hPfin.coe_toFinset] using iUnion₂_mono fun _ _ ↦ ball_subset_closedBall
  have hcov_le_FP : (externalCoveringNumber r (E ∩ closedBall x R) : ℝ≥0∞) ≤ (FP.card : ℝ≥0∞) := by
    simpa only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.coe_natCast] using
      ENat.toENNReal_mono hFP_cov.externalCoveringNumber_le_encard
  have hdisj : (FP : Set X).PairwiseDisjoint (fun p ↦ ball p ((r : ℝ) / 2)) :=
    fun p hp q hq hpq ↦ hPsep.disjoint_ball (hPfin.mem_toFinset.mp hp)
      (hPfin.mem_toFinset.mp hq) hpq (by linarith)
  have hsub_ball : (⋃ p ∈ FP, ball p ((r : ℝ) / 2)) ⊆ ball x (R + (r : ℝ)) :=
    iUnion₂_subset fun p hp z hz ↦ by
      have hp_ball : p ∈ closedBall x R := (hPE (hPfin.mem_toFinset.mp hp)).2
      rw [mem_ball] at hz ⊢; rw [mem_closedBall] at hp_ball; linarith [dist_triangle z p x]
  have hsum_enn : (FP.card : ℝ≥0∞) * μ (ball x ((r : ℝ) / 2)) ≤
      ENNReal.ofReal lam * μ (ball x (R + (r : ℝ))) := calc
    (FP.card : ℝ≥0∞) * μ (ball x ((r : ℝ) / 2))
      = ∑ _p ∈ FP, μ (ball x ((r : ℝ) / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ FP, ENNReal.ofReal lam * μ (ball p ((r : ℝ) / 2)) := Finset.sum_le_sum fun p hp ↦
        H.measure_ball_le_mul hx (hPE (hPfin.mem_toFinset.mp hp)).1 hr2_pos hr2_lt
    _ = ENNReal.ofReal lam * μ (⋃ p ∈ FP, ball p ((r : ℝ) / 2)) := by
        rw [← Finset.mul_sum, measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball]
    _ ≤ ENNReal.ofReal lam * μ (ball x (R + (r : ℝ))) :=
        mul_le_mul_of_nonneg_left (measure_mono hsub_ball) zero_le
  have hm2_pos := H.measure_ball_pos hx hr2_pos hr2_lt
  have hm2_top := H.measure_ball_lt_top hx hr2_pos hr2_lt
  have hmRr_top := H.measure_ball_lt_top hx (by linarith) hRr
  have hlam0 : 0 < lam := zero_lt_one.trans_le H.one_le_lam
  have hdiv_eq : ENNReal.ofReal lam * μ (ball x (R + (r : ℝ))) / μ (ball x ((r : ℝ) / 2)) =
      ENNReal.ofReal (lam * μ.real (ball x (R + (r : ℝ))) / μ.real (ball x ((r : ℝ) / 2))) := by
    simp only [Measure.real]; symm
    rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hm2_pos.ne' hm2_top.ne),
      ENNReal.ofReal_mul hlam0.le, ENNReal.ofReal_toReal hmRr_top.ne,
      ENNReal.ofReal_toReal hm2_top.ne]
  exact hcov_le_FP.trans (hdiv_eq ▸
    (ENNReal.le_div_iff_mul_le (Or.inl hm2_pos.ne') (Or.inl hm2_top.ne)).mpr hsum_enn)

/-- Open-ball upper external covering-number bound from ball-mass homogeneity on an arbitrary
totally bounded subset of a pseudometric space. -/
theorem externalCoveringNumber_inter_ball_le_of_ballMassHomogeneousOn
    [OpensMeasurableSpace X] {μ : Measure X} {lam R₀ : ℝ} {E : Set X}
    (H : IsBallMassHomogeneousOn μ lam R₀ E) (hE_tb : TotallyBounded E)
    {x : X} (hx : x ∈ E) {r : ℝ≥0} (hr : 0 < r) {R : ℝ} (hR : 0 < R)
    (hRr : R + (r : ℝ) < R₀) :
    (externalCoveringNumber r (E ∩ ball x R) : ℝ≥0∞) ≤
      ENNReal.ofReal (lam * μ.real (ball x (R + r)) / μ.real (ball x (r / 2))) :=
  (ENat.toENNReal_mono (externalCoveringNumber_mono_set
    (inter_subset_inter_right E ball_subset_closedBall))).trans
    (externalCoveringNumber_inter_closedBall_le_of_ballMassHomogeneousOn H hE_tb hx hr hR.le hRr)

/-- Lower external covering-number bound from ball-mass homogeneity and $\mu((\overline{E})^c) = 0$
on an arbitrary pseudometric space. -/
theorem le_externalCoveringNumber_inter_ball_of_ballMassHomogeneousOn
    {μ : Measure X} {lam R₀ : ℝ} {E : Set X}
    (H : IsBallMassHomogeneousOn μ lam R₀ E) (hnull : μ (closure E)ᶜ = 0)
    {x : X} (hx : x ∈ E) {r : ℝ≥0} (hr : 0 < r) {R : ℝ} (hR : 0 < R)
    (hR_lt : R / 2 < R₀) (hr_lt : 3 * (r : ℝ) < R₀) :
    ENNReal.ofReal (μ.real (ball x (R / 2)) / (lam * μ.real (ball x (3 * r)))) ≤
      (externalCoveringNumber r (E ∩ ball x R) : ℝ≥0∞) := by
  have hR2_pos : 0 < R / 2 := half_pos hR; have h3r_pos : 0 < 3 * (r : ℝ) := by positivity
  by_cases htop : externalCoveringNumber r (E ∩ ball x R) = ⊤
  · rw [htop, ENat.toENNReal_top]; exact le_top
  have hex : ∃ D : Set X, D.Finite ∧ IsCover r (E ∩ ball x R) D ∧
      D.encard = externalCoveringNumber r (E ∩ ball x R) := by
    have hlt := htop; simp only [externalCoveringNumber, iInf_eq_top, encard_eq_top_iff, not_forall,
      not_infinite] at hlt
    obtain ⟨C', hC'_cov, hC'_fin⟩ := hlt
    have : Nonempty { s : Set X // IsCover r (E ∩ ball x R) s } := ⟨⟨C', hC'_cov⟩⟩
    obtain ⟨C, hC⟩ := ENat.exists_eq_iInf
      (fun C : { s : Set X // IsCover r (E ∩ ball x R) s } ↦ (C : Set X).encard)
    refine ⟨C, Set.encard_lt_top_iff.mp ?_, C.property, by rw [hC]; simp_rw [iInf_subtype]; rfl⟩
    simpa only [hC, iInf_lt_top, encard_lt_top_iff, Subtype.exists, exists_prop] using
      ⟨C', hC'_cov, hC'_fin⟩
  obtain ⟨D, hD_fin, hD_cov, hD_card⟩ := hex; classical
  let FD : Finset X := hD_fin.toFinset
  let FC : Finset X := FD.filter (fun y ↦ (E ∩ ball x (R / 2) ∩ closedBall y r).Nonempty)
  have hcov_half : E ∩ ball x (R / 2) ⊆ ⋃ y ∈ FC, closedBall y (r : ℝ) := fun z ⟨hzE, hzx⟩ ↦ by
    rw [isCover_iff_subset_iUnion_closedBall] at hD_cov
    rcases mem_iUnion₂.mp (hD_cov ⟨hzE, ball_subset_ball (by linarith) hzx⟩) with ⟨y, hyD, hzy⟩
    exact mem_iUnion₂.mpr ⟨y, Finset.mem_filter.mpr ⟨hD_fin.mem_toFinset.mpr hyD,
      ⟨z, ⟨hzE, hzx⟩, hzy⟩⟩, hzy⟩
  have hcl_cov : closure E ∩ ball x (R / 2) ⊆ ⋃ y ∈ FC, closedBall y (r : ℝ) :=
    (by rw [inter_comm, inter_comm E]; exact isOpen_ball.inter_closure :
      closure E ∩ ball x (R / 2) ⊆ closure (E ∩ ball x (R / 2))).trans
      (closure_minimal hcov_half (FC.finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_closedBall))
  choose z hz_prop using fun y : FC ↦ (Finset.mem_filter.mp y.property).2
  have hcl_balls : closure E ∩ ball x (R / 2) ⊆ ⋃ y : FC, ball (z y) (3 * (r : ℝ)) := fun w hw ↦ by
    rcases mem_iUnion₂.mp (hcl_cov hw) with ⟨y, hyFC, hwy⟩
    refine mem_iUnion.mpr ⟨⟨y, hyFC⟩, mem_ball.mpr ?_⟩
    have hzy : dist (z ⟨y, hyFC⟩) y ≤ (r : ℝ) := mem_closedBall.mp (hz_prop ⟨y, hyFC⟩).2
    rw [mem_closedBall] at hwy
    have htri := dist_triangle w y (z ⟨y, hyFC⟩); rw [dist_comm y (z ⟨y, hyFC⟩)] at htri; linarith
  have hmeas_sum : μ (ball x (R / 2)) ≤
      (FC.card : ℝ≥0∞) * (ENNReal.ofReal lam * μ (ball x (3 * (r : ℝ)))) := calc
    μ (ball x (R / 2))
      ≤ μ ((closure E ∩ ball x (R / 2)) ∪ (closure E)ᶜ) := measure_mono fun w hw ↦
        if hwc : w ∈ closure E then Or.inl ⟨hwc, hw⟩ else Or.inr hwc
    _ ≤ μ (closure E ∩ ball x (R / 2)) + μ (closure E)ᶜ := measure_union_le _ _
    _ = μ (closure E ∩ ball x (R / 2)) := by rw [hnull, add_zero]
    _ ≤ μ (⋃ y : FC, ball (z y) (3 * (r : ℝ))) := measure_mono hcl_balls
    _ ≤ ∑ y : FC, μ (ball (z y) (3 * (r : ℝ))) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _y : FC, ENNReal.ofReal lam * μ (ball x (3 * (r : ℝ))) :=
        Finset.sum_le_sum fun y _ ↦ H.measure_ball_le_mul (hz_prop y).1.1 hx h3r_pos hr_lt
    _ = (FC.card : ℝ≥0∞) * (ENNReal.ofReal lam * μ (ball x (3 * (r : ℝ)))) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hFC_le_N : (FC.card : ℝ≥0∞) ≤ (externalCoveringNumber r (E ∩ ball x R) : ℝ≥0∞) :=
    ENat.toENNReal_mono ((Nat.cast_le.mpr (Finset.card_filter_le _ _) : (FC.card : ℕ∞) ≤
      (FD.card : ℕ∞)).trans_eq (by rw [← hD_card]; exact hD_fin.encard_eq_coe_toFinset_card.symm))
  have hlam0 : 0 < lam := zero_lt_one.trans_le H.one_le_lam
  have hmR2_top := H.measure_ball_lt_top hx hR2_pos hR_lt
  have hm3r_pos := H.measure_ball_pos hx h3r_pos hr_lt
  have hm3r_top := H.measure_ball_lt_top hx h3r_pos hr_lt
  have hdiv_le := (ENNReal.div_le_iff_le_mul
    (Or.inl (mul_ne_zero (ENNReal.ofReal_pos.mpr hlam0).ne' hm3r_pos.ne'))
    (Or.inl (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm3r_top.ne))).mpr hmeas_sum
  have hdiv_eq : μ (ball x (R / 2)) / (ENNReal.ofReal lam * μ (ball x (3 * (r : ℝ)))) =
      ENNReal.ofReal (μ.real (ball x (R / 2)) / (lam * μ.real (ball x (3 * (r : ℝ))))) := by
    simp only [Measure.real]; symm
    rw [ENNReal.ofReal_div_of_pos (mul_pos hlam0 (ENNReal.toReal_pos hm3r_pos.ne' hm3r_top.ne)),
      ENNReal.ofReal_mul hlam0.le, ENNReal.ofReal_toReal hmR2_top.ne,
      ENNReal.ofReal_toReal hm3r_top.ne]
  exact hdiv_eq ▸ hdiv_le.trans hFC_le_N

/-- Closed-ball lower external covering-number bound from ball-mass homogeneity and
$\mu((\overline{E})^c) = 0$. -/
theorem le_externalCoveringNumber_inter_closedBall_of_ballMassHomogeneousOn
    {μ : Measure X} {lam R₀ : ℝ} {E : Set X}
    (H : IsBallMassHomogeneousOn μ lam R₀ E) (hnull : μ (closure E)ᶜ = 0)
    {x : X} (hx : x ∈ E) {r : ℝ≥0} (hr : 0 < r) {R : ℝ} (hR : 0 < R)
    (hR_lt : R / 2 < R₀) (hr_lt : 3 * (r : ℝ) < R₀) :
    ENNReal.ofReal (μ.real (ball x (R / 2)) / (lam * μ.real (ball x (3 * r)))) ≤
      (externalCoveringNumber r (E ∩ closedBall x R) : ℝ≥0∞) :=
  (le_externalCoveringNumber_inter_ball_of_ballMassHomogeneousOn
    H hnull hx hr hR hR_lt hr_lt).trans
    (ENat.toENNReal_mono (externalCoveringNumber_mono_set
      (inter_subset_inter_right E ball_subset_closedBall)))

end CoveringComparisons

/-! ### Scale-Function Formulas for Assouad and Lower Spectra -/

section ScaleFunctionFormulas

private lemma ofReal_liminf {α : Type*} {f : Filter α} [f.NeBot] {u : α → ℝ}
    (h0 : ∀ x, 0 ≤ u x) (hB : ∃ B : ℝ, ∀ᶠ x in f, u x ≤ B) :
    ENNReal.ofReal (Filter.liminf u f) = Filter.liminf (fun a ↦ ENNReal.ofReal (u a)) f ∧
      0 ≤ Filter.liminf u f := by
  have hbd : f.IsBoundedUnder (· ≥ ·) u := ⟨0, eventually_map.mpr (Eventually.of_forall h0)⟩
  have hcob : f.IsCoboundedUnder (· ≥ ·) u := let ⟨B, hB⟩ := hB; ⟨B, fun a ha ↦
    let ⟨_, hax, hxB⟩ := ((eventually_map.mp ha).and hB).exists; hax.trans hxB⟩
  refine ⟨le_antisymm ?_ ?_, le_liminf_of_le hcob (Eventually.of_forall h0)⟩
  · refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_lt_of_lt_liminf (not_le.mp fun hle ↦
      hb.not_ge (ENNReal.ofReal_le_of_le_toReal hle)) hbd] with x hx
    exact ENNReal.ofReal_toReal hb.ne_top ▸ ENNReal.ofReal_le_ofReal hx.le
  · refine le_of_forall_gt fun b hb ↦ ?_
    obtain ⟨c, hbc, hc_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
    exact (liminf_le_of_frequently_le' ((frequently_lt_of_liminf_lt hcob (not_le.mp fun hge ↦
      hbc.not_ge ((ENNReal.ofReal_le_ofReal hge).trans_eq' ENNReal.ofReal_coe_nnreal))).mono
      fun x hx ↦ ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_le_ofReal hx.le)).trans_lt hc_lt

private lemma scaleFunction_error_tendsto_zero {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (K : ℝ) :
    Tendsto (fun R : ℝ ↦ K / ((1 - θ⁻¹) * Real.log R)) (𝓝[>] 0) (𝓝 0) :=
  tendsto_const_nhds.div_atTop (((tendsto_neg_atTop_iff.mpr
    Real.tendsto_log_nhdsGT_zero).const_mul_atTop
    (sub_pos.mpr ((one_lt_inv₀ hθ.1).mpr hθ.2))).congr fun R ↦ by ring)

private lemma log_div_rpow_inv_eq {θ R : ℝ} (hR0 : 0 < R) :
    Real.log (R / R ^ θ⁻¹) = (1 - θ⁻¹) * Real.log R := by
  rw [Real.log_div hR0.ne' (Real.rpow_pos_of_pos hR0 _).ne', Real.log_rpow hR0]; ring

private lemma log_div_rpow_inv_pos {θ R : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (hR0 : 0 < R)
    (hR1 : R < 1) : 0 < (1 - θ⁻¹) * Real.log R :=
  mul_pos_of_neg_of_neg (sub_neg.mpr ((one_lt_inv₀ hθ.1).mpr hθ.2)) (Real.log_neg hR0 hR1)

private lemma rpow_inv_lt_self_real {θ R : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (hR0 : 0 < R)
    (hR1 : R < 1) : R ^ θ⁻¹ < R :=
  (Real.rpow_lt_rpow_of_exponent_gt hR0 hR1 ((one_lt_inv₀ hθ.1).mpr hθ.2)).trans_eq
    (Real.rpow_one R)

private lemma scaleFunction_ratio_bdd {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {E : Set X} {h : ℝ → ℝ} {ε c θ : ℝ}
    (hscale : IsScaleFunctionOn μ E h ε c) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ∃ S₀ : ℝ, 0 ≤ S₀ ∧ ∀ R ∈ Ioo 0 (min 1 ε),
      |(h R * Real.log R - h (R ^ θ⁻¹) * Real.log (R ^ θ⁻¹)) / ((1 - θ⁻¹) * Real.log R)| ≤ S₀ := by
  obtain ⟨m, M, hm, hbd⟩ := hscale.exists_bounds
  have hM0 : 0 ≤ M := let h := hbd (ε / 2) (half_pos hscale.eps_pos) (half_lt_self hscale.eps_pos)
    hm.le.trans (h.1.trans h.2)
  have hθinv_pos : 0 < θ⁻¹ := inv_pos.mpr hθ.1
  have h1θ_pos : 0 < θ⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hθ.1).mpr hθ.2)
  refine ⟨(M + θ⁻¹ * M) / (θ⁻¹ - 1), by positivity, fun R hR ↦ ?_⟩
  have hR0 : 0 < R := hR.1; have hR1 : R < 1 := hR.2.trans_le (min_le_left 1 ε)
  have hRε : R < ε := hR.2.trans_le (min_le_right 1 ε)
  have hRpow_ε : R ^ θ⁻¹ < ε := (rpow_inv_lt_self_real hθ hR0 hR1).trans hRε
  rw [show (h R * Real.log R - h (R ^ θ⁻¹) * Real.log (R ^ θ⁻¹)) / ((1 - θ⁻¹) * Real.log R) =
      (h R - θ⁻¹ * h (R ^ θ⁻¹)) / (1 - θ⁻¹) by
      rw [Real.log_rpow hR0]; field_simp [(Real.log_neg hR0 hR1).ne,
        (sub_neg.mpr ((one_lt_inv₀ hθ.1).mpr hθ.2)).ne],
    abs_div, show |1 - θ⁻¹| = θ⁻¹ - 1 by rw [abs_of_neg (by linarith)]; ring]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) h1θ_pos.le
  rw [abs_mul, abs_of_pos hθinv_pos]
  exact add_le_add (abs_le.mpr ⟨by linarith [(hbd R hR0 hRε).1], (hbd R hR0 hRε).2⟩)
    (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [(hbd (R ^ θ⁻¹)
      (Real.rpow_pos_of_pos hR0 _) hRpow_ε).1], (hbd (R ^ θ⁻¹) (Real.rpow_pos_of_pos hR0 _)
      hRpow_ε).2⟩) hθinv_pos.le)

private lemma scaleFunction_abs_diff_le {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    {μ : Measure X} {E : Set X} {h : ℝ → ℝ} {ε c θ : ℝ}
    (hscale : IsScaleFunctionOn μ E h ε c) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    {x : X} (hx : x ∈ E) {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (hRε : R < ε) :
    |(|(h R * Real.log R - h (R ^ θ⁻¹) * Real.log (R ^ θ⁻¹)) / ((1 - θ⁻¹) * Real.log R)|) -
        Real.log (μ.real (Metric.ball x R) / μ.real (Metric.ball x (R ^ θ⁻¹))) /
          ((1 - θ⁻¹) * Real.log R)| ≤ 2 * c / ((1 - θ⁻¹) * Real.log R) := by
  let r : ℝ := R ^ θ⁻¹; have hr0 : 0 < r := Real.rpow_pos_of_pos hR0 _
  have hrR : r < R := rpow_inv_lt_self_real hθ hR0 hR1; have hrε : r < ε := hrR.trans hRε
  have hmR_pos := hscale.measureReal_ball_pos hx hR0 hRε
  have hmr_pos := hscale.measureReal_ball_pos hx hr0 hrε
  have hm_le : μ.real (Metric.ball x r) ≤ μ.real (Metric.ball x R) := ENNReal.toReal_mono
    (hscale.measure_ball_lt_top hx hR0 hRε).ne (measure_mono (Metric.ball_subset_ball hrR.le))
  have hD_pos := log_div_rpow_inv_pos hθ hR0 hR1
  have hG_nn : 0 ≤ Real.log (μ.real (Metric.ball x R) / μ.real (Metric.ball x r)) /
      ((1 - θ⁻¹) * Real.log R) :=
    div_nonneg (Real.log_nonneg ((one_le_div hmr_pos).mpr hm_le)) hD_pos.le
  have hnum_diff : |(h R * Real.log R - h r * Real.log r) -
      Real.log (μ.real (Metric.ball x R) / μ.real (Metric.ball x r))| ≤ 2 * c := by
    rw [Real.log_div hmR_pos.ne' hmr_pos.ne', show (h R * Real.log R - h r * Real.log r) -
        (Real.log (μ.real (Metric.ball x R)) - Real.log (μ.real (Metric.ball x r))) =
        (h R * Real.log R - Real.log (μ.real (Metric.ball x R))) -
          (h r * Real.log r - Real.log (μ.real (Metric.ball x r))) by ring]
    exact (abs_sub _ _).trans ((add_le_add (hscale.abs_sub_log_le hx hR0 hRε)
      (hscale.abs_sub_log_le hx hr0 hrε)).trans_eq (two_mul c).symm)
  refine (abs_of_nonneg hG_nn ▸ abs_abs_sub_abs_le_abs_sub
    ((h R * Real.log R - h r * Real.log r) / ((1 - θ⁻¹) * Real.log R)) (Real.log
      (μ.real (Metric.ball x R) / μ.real (Metric.ball x r)) / ((1 - θ⁻¹) * Real.log R))).trans ?_
  rw [← sub_div, abs_div, abs_of_pos hD_pos]; exact div_le_div_of_nonneg_right hnum_diff hD_pos.le

private lemma exists_covering_sandwich_of_scaleFunction {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {E : Set X}
    {lam a α β R₀ R₀' ε θ : ℝ} (hE_tb : TotallyBounded E) (hnull : μ (closure E)ᶜ = 0)
    (hhom : IsBallMassHomogeneousOn μ lam R₀ E)
    (hdoub : IsBallDoublingRatioOn μ a α β R₀' E) (hε : 0 < ε) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ∃ C₁ C₂ b₀ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ 0 < b₀ ∧ b₀ ≤ 1 ∧ b₀ ≤ ε ∧ 3 * b₀ ≤ min R₀ R₀' ∧
      ∀ ⦃x : X⦄, x ∈ E → ∀ ⦃R : ℝ≥0⦄, 0 < R → (R : ℝ) < b₀ →
        ENNReal.ofReal (C₁ * (μ.real (Metric.ball x R) / μ.real (Metric.ball x (R ^ θ⁻¹)))) ≤
          (externalCoveringNumber (R ^ θ⁻¹) (E ∩ Metric.ball x R) : ℝ≥0∞) ∧
        (externalCoveringNumber (R ^ θ⁻¹) (E ∩ Metric.closedBall x R) : ℝ≥0∞) ≤
          ENNReal.ofReal (C₂ * (μ.real (Metric.ball x R) / μ.real (Metric.ball x (R ^ θ⁻¹)))) := by
  have hRmin : 0 < min R₀ R₀' := lt_min hhom.R₀_pos hdoub.R₀_pos
  have hhom' := hhom.mono_scale hRmin (min_le_left _ _)
  have hdoub' := hdoub.mono_scale hRmin (min_le_right _ _)
  have hβ0 : 0 < β := zero_lt_one.trans (hdoub.one_lt_alpha.trans_le hdoub.alpha_le_beta)
  have hlam0 : 0 < lam := zero_lt_one.trans_le hhom.one_le_lam
  let s : ℝ := Real.log β / (-Real.log a)
  let K₂ : ℝ := β * (2 : ℝ) ^ s; let K₃ : ℝ := β * (3 : ℝ) ^ s
  let C₁ : ℝ := (lam * K₂ * K₃)⁻¹; let C₂ : ℝ := lam * K₂ * K₂
  let b₀ : ℝ := min (min 1 ε) (min R₀ R₀' / 3)
  have hK₂ : 0 < K₂ := mul_pos hβ0 (Real.rpow_pos_of_pos zero_lt_two s)
  have hK₃ : 0 < K₃ := mul_pos hβ0 (Real.rpow_pos_of_pos (by norm_num) s)
  have hb₀ : 0 < b₀ := lt_min (lt_min zero_lt_one hε) (div_pos hRmin (by norm_num))
  refine ⟨C₁, C₂, b₀, inv_pos.mpr (mul_pos (mul_pos hlam0 hK₂) hK₃),
    mul_pos (mul_pos hlam0 hK₂) hK₂, hb₀, (min_le_left _ _).trans (min_le_left _ _),
    (min_le_left _ _).trans (min_le_right _ _),
    by linarith [min_le_right (min 1 ε) (min R₀ R₀' / 3)], fun x hx R hR0 hRb ↦ ?_⟩
  have hR_real : (0 : ℝ) < R := hR0
  have hR1 : (R : ℝ) < 1 := hRb.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have h3R_lt : 3 * (R : ℝ) < min R₀ R₀' :=
    by linarith [hRb.trans_le (min_le_right (min 1 ε) (min R₀ R₀' / 3))]
  have h2R_lt : 2 * (R : ℝ) < min R₀ R₀' := by linarith
  have hR2_pos : 0 < (R : ℝ) / 2 := half_pos hR_real
  let r : ℝ≥0 := R ^ θ⁻¹; have hr_coe : (r : ℝ) = (R : ℝ) ^ θ⁻¹ := NNReal.coe_rpow R θ⁻¹
  have hr_pos : 0 < r := by rw [← NNReal.coe_pos, hr_coe]; exact Real.rpow_pos_of_pos hR_real _
  have hr_real : (0 : ℝ) < r := hr_pos
  have hr_lt_R : (r : ℝ) < R := hr_coe ▸ rpow_inv_lt_self_real hθ hR_real hR1
  have h3r_lt : 3 * (r : ℝ) < min R₀ R₀' := by linarith
  have hmr_pos := hhom'.measureReal_ball_pos hx hr_real (by linarith)
  constructor
  · have hlow := le_externalCoveringNumber_inter_ball_of_ballMassHomogeneousOn
      hhom' hnull hx hr_pos hR_real (by linarith) h3r_lt
    have hd_R : μ.real (Metric.ball x R) ≤ K₂ * μ.real (Metric.ball x ((R : ℝ) / 2)) := by
      have h := hdoub'.measureReal_ball_mul_le hx (k := 2) one_le_two hR2_pos (by linarith)
      rwa [show (2 : ℝ) * ((R : ℝ) / 2) = (R : ℝ) by ring] at h
    have hd_r := hdoub'.measureReal_ball_mul_le hx (k := 3) (by norm_num) hr_real h3r_lt
    have hmR2_pos := hhom'.measureReal_ball_pos hx hR2_pos (by linarith)
    have hm3r_pos := hhom'.measureReal_ball_pos hx (by positivity) h3r_lt
    have hcomp : C₁ * (μ.real (Metric.ball x R) / μ.real (Metric.ball x (R ^ θ⁻¹ : ℝ))) ≤
        μ.real (Metric.ball x ((R : ℝ) / 2)) / (lam * μ.real (Metric.ball x (3 * (r : ℝ)))) := by
      rw [← hr_coe]
      have h1 : μ.real (Metric.ball x R) / K₂ ≤ μ.real (Metric.ball x ((R : ℝ) / 2)) :=
        (div_le_iff₀ hK₂).mpr (by linarith)
      have h3 := div_le_div_of_nonneg_right h1
        (by positivity : 0 ≤ lam * K₃ * μ.real (Metric.ball x r))
      have h4 := div_le_div_of_nonneg_left hmR2_pos.le (mul_pos hlam0 hm3r_pos)
        ((mul_le_mul_of_nonneg_left hd_r hlam0.le).trans_eq (mul_assoc lam K₃ _).symm)
      exact (by dsimp [C₁]; field_simp [hlam0.ne', hK₂.ne', hK₃.ne', hmr_pos.ne'] :
        C₁ * (μ.real (Metric.ball x R) / μ.real (Metric.ball x r)) =
          (μ.real (Metric.ball x R) / K₂) / (lam * K₃ * μ.real (Metric.ball x r))).trans_le
        (h3.trans h4)
    exact (ENNReal.ofReal_le_ofReal (hr_coe ▸ hcomp)).trans (hr_coe ▸ hlow)
  · have hup := externalCoveringNumber_inter_closedBall_le_of_ballMassHomogeneousOn
      hhom' hE_tb hx hr_pos hR_real.le (by linarith)
    have hmRr_le_2R := ENNReal.toReal_mono (hhom'.measure_ball_lt_top hx (by positivity) h2R_lt).ne
      (measure_mono (Metric.ball_subset_ball (by linarith : (R : ℝ) + (r : ℝ) ≤ 2 * (R : ℝ))))
    have hd_2R := hdoub'.measureReal_ball_mul_le hx (k := 2) one_le_two hR_real h2R_lt
    have hd_r2 : μ.real (Metric.ball x r) ≤ K₂ * μ.real (Metric.ball x ((r : ℝ) / 2)) := by
      have h :=
        hdoub'.measureReal_ball_mul_le hx (k := 2) one_le_two (half_pos hr_real) (by linarith)
      rwa [show (2 : ℝ) * ((r : ℝ) / 2) = (r : ℝ) by ring] at h
    have hmr2_pos := hhom'.measureReal_ball_pos hx (half_pos hr_real) (by linarith)
    have hcomp :
        lam * μ.real (Metric.ball x ((R : ℝ) + (r : ℝ))) / μ.real (Metric.ball x ((r : ℝ) / 2)) ≤
          C₂ * (μ.real (Metric.ball x R) / μ.real (Metric.ball x (R ^ θ⁻¹ : ℝ))) := by
      rw [← hr_coe]
      change μ.real (Metric.ball x (2 * (R : ℝ))) ≤ K₂ * μ.real (Metric.ball x R) at hd_2R
      have hnum : lam * μ.real (Metric.ball x ((R : ℝ) + (r : ℝ))) ≤
          lam * K₂ * μ.real (Metric.ball x R) := (mul_le_mul_of_nonneg_left ((hmRr_le_2R :
        μ.real (Metric.ball x ((R : ℝ) + (r : ℝ))) ≤ _).trans hd_2R) hlam0.le).trans_eq
        (mul_assoc _ _ _).symm
      have hden : μ.real (Metric.ball x r) / K₂ ≤ μ.real (Metric.ball x ((r : ℝ) / 2)) :=
        (div_le_iff₀ hK₂).mpr (by linarith)
      have hmr_R_nn : 0 ≤ μ.real (Metric.ball x R) := ENNReal.toReal_nonneg
      have h3 := div_le_div_of_nonneg_right hnum hmr2_pos.le
      have h4 := div_le_div_of_nonneg_left
        (mul_nonneg (mul_nonneg hlam0.le hK₂.le) hmr_R_nn) (div_pos hmr_pos hK₂) hden
      exact (h3.trans h4).trans_eq (by dsimp [C₂]; field_simp [hK₂.ne', hmr_pos.ne'])
    exact (hr_coe ▸ hup).trans (ENNReal.ofReal_le_ofReal (hr_coe ▸ hcomp))

private lemma ratio_rpow_bounds_of_div_log {θ A B R s : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hR0 : 0 < R) (hR1 : R < 1) (hA : 0 < A) (hB : 0 < B) :
    (Real.log (A / B) / ((1 - θ⁻¹) * Real.log R) ≤ s → A / B ≤ (R / R ^ θ⁻¹) ^ s) ∧
      (s ≤ Real.log (A / B) / ((1 - θ⁻¹) * Real.log R) → (R / R ^ θ⁻¹) ^ s ≤ A / B) := by
  have hD_pos := log_div_rpow_inv_pos hθ hR0 hR1
  have hr0 : 0 < R ^ θ⁻¹ := Real.rpow_pos_of_pos hR0 _
  constructor <;> intro hle <;>
    rw [← Real.exp_log (div_pos hA hB), Real.rpow_def_of_pos (div_pos hR0 hr0), mul_comm _ s] <;>
    refine Real.exp_le_exp.mpr ?_ <;> rw [log_div_rpow_inv_eq hR0]
  · exact (div_le_iff₀ hD_pos).mp hle
  · exact (le_div_iff₀ hD_pos).mp hle

private lemma div_log_ratio_bounds_of_mul {θ A B R K s : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hR0 : 0 < R) (hR1 : R < 1) (hA : 0 < A) (hB : 0 < B) (hK : 0 < K) :
    (A / B ≤ K * (R / R ^ θ⁻¹) ^ s →
        Real.log (A / B) / ((1 - θ⁻¹) * Real.log R) ≤ s + Real.log K / ((1 - θ⁻¹) * Real.log R)) ∧
      (K * (R / R ^ θ⁻¹) ^ s ≤ A / B → s + Real.log K / ((1 - θ⁻¹) * Real.log R) ≤
        Real.log (A / B) / ((1 - θ⁻¹) * Real.log R)) := by
  have hD_pos := log_div_rpow_inv_pos hθ hR0 hR1
  have hr0 : 0 < R ^ θ⁻¹ := Real.rpow_pos_of_pos hR0 _
  have hlog_rhs : Real.log (K * (R / R ^ θ⁻¹) ^ s) = s * ((1 - θ⁻¹) * Real.log R) + Real.log K := by
    rw [Real.log_mul hK.ne' (Real.rpow_pos_of_pos (div_pos hR0 hr0) _).ne',
      Real.log_rpow (div_pos hR0 hr0), log_div_rpow_inv_eq hR0]; ring
  constructor <;> intro hle
  · have h := div_le_div_of_nonneg_right ((Real.log_le_log (div_pos hA hB) hle).trans_eq hlog_rhs)
      hD_pos.le; rwa [add_div, mul_div_cancel_right₀ s hD_pos.ne'] at h
  · have h := div_le_div_of_nonneg_right (hlog_rhs.symm.trans_le (Real.log_le_log
      (mul_pos hK (Real.rpow_pos_of_pos (div_pos hR0 hr0) _)) hle)) hD_pos.le
    rwa [add_div, mul_div_cancel_right₀ s hD_pos.ne'] at h

private lemma lt_R₀_of_lt_b₀ {b₀ R₀ R : ℝ} (hb₀ : 0 < b₀) (hb₀_R₀ : 3 * b₀ ≤ R₀)
    (hRb₀ : R < b₀) : R < R₀ := hRb₀.trans_le (le_trans (by linarith) hb₀_R₀)

section MainTheorems

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} {E : Set X} {h : ℝ → ℝ} {lam a α β R₀ R₀' ε c θ : ℝ}

/-- Assouad dimension upper bound $\dim_{\mathrm{A}}(E) \le \log \beta / (-\log a)$ for any
totally bounded subset $E$ carrying a ball-mass homogeneous measure with two-sided geometric ball
doubling, without assuming ambient doubling of $X$. -/
theorem assouadDim_le_of_ballMassHomogeneousOn
    (hE_tb : TotallyBounded E) (hhom : IsBallMassHomogeneousOn μ lam R₀ E)
    (hdoub : IsBallDoublingRatioOn μ a α β R₀' E) :
    assouadDim E ≤ ENNReal.ofReal (Real.log β / (-Real.log a)) := by
  have hRmin : 0 < min R₀ R₀' := lt_min hhom.R₀_pos hdoub.R₀_pos
  have hhom' := hhom.mono_scale hRmin (min_le_left _ _)
  have hdoub' := hdoub.mono_scale hRmin (min_le_right _ _)
  have hβ0 : 0 < β := zero_lt_one.trans (hdoub.one_lt_alpha.trans_le hdoub.alpha_le_beta)
  have hs₀ : 0 < Real.log β / (-Real.log a) := div_pos
    (Real.log_pos (hdoub.one_lt_alpha.trans_le hdoub.alpha_le_beta))
    (neg_pos.mpr (Real.log_neg hdoub.a_pos hdoub.a_lt_one))
  let s : ℝ≥0 := Real.toNNReal (Real.log β / (-Real.log a))
  have hs_coe : (s : ℝ) = Real.log β / (-Real.log a) := Real.coe_toNNReal _ hs₀.le
  let b : ℝ := min 1 (min R₀ R₀' / 3)
  have hb : 0 < b := lt_min zero_lt_one (div_pos hRmin (by norm_num))
  let K₂ : ℝ := β * (2 : ℝ) ^ (s : ℝ); let K₄ : ℝ := β * (4 : ℝ) ^ (s : ℝ)
  have hK₂ : 0 < K₂ := mul_pos hβ0 (Real.rpow_pos_of_pos zero_lt_two _)
  have hK₄ : 0 < K₄ := mul_pos hβ0 (Real.rpow_pos_of_pos (by norm_num) _)
  have hlam0 : 0 < lam := zero_lt_one.trans_le hhom.one_le_lam
  let C : ℝ := lam * K₂ * K₄ * β
  have hC : 0 < C := mul_pos (mul_pos (mul_pos hlam0 hK₂) hK₄) hβ0
  rw [hE_tb.assouadDim_eq_iInf_scaleCutoff (Real.toNNReal_pos.mpr hb)]
  refine iInf₂_le_of_le s ⟨Real.toNNReal C, fun x hx r R hr0 hrR hRb ↦ ?_⟩
    (by rw [← ENNReal.ofReal_coe_nnreal, hs_coe])
  have hRb' : (R : ℝ) < b := (Real.coe_toNNReal b hb.le) ▸ NNReal.coe_lt_coe.mpr hRb
  have hR_real : (0 : ℝ) < R := hr0.trans hrR; have hr_real : (0 : ℝ) < r := hr0
  have hr_R : (r : ℝ) < R := hrR
  have h3R : 3 * (R : ℝ) < min R₀ R₀' := by linarith [hRb'.trans_le (min_le_right 1 _)]
  have hdiv2 : ((r / 2 : ℝ≥0) : ℝ) = (r : ℝ) / 2 := NNReal.coe_div r 2
  have hr4_pos : 0 < (r : ℝ) / 4 := by positivity
  have hcov : (coveringNumber r (E ∩ ball x R) : ℝ≥0∞) ≤
      (externalCoveringNumber (r / 2) (E ∩ ball x R) : ℝ≥0∞) :=
    ENat.toENNReal_mono ((coveringNumber_two_mul_le_externalCoveringNumber (r / 2) _).trans_eq'
      (by rw [mul_div_cancel₀ _ two_ne_zero]))
  have hup := externalCoveringNumber_inter_ball_le_of_ballMassHomogeneousOn
    hhom' hE_tb hx (half_pos hr0) hR_real (by rw [hdiv2]; linarith)
  rw [hdiv2, show (r : ℝ) / 2 / 2 = (r : ℝ) / 4 by ring] at hup
  have hR2_le : μ.real (ball x ((R : ℝ) + (r : ℝ) / 2)) ≤ K₂ * μ.real (ball x R) := by
    have h1 := ENNReal.toReal_mono (hhom'.measure_ball_lt_top hx (by positivity) (by linarith)).ne
      (measure_mono (ball_subset_ball (by linarith : (R : ℝ) + (r : ℝ) / 2 ≤ 2 * (R : ℝ))))
    have h2 := hdoub'.measureReal_ball_mul_le hx (k := 2) one_le_two hR_real (by linarith)
    dsimp [K₂]; rw [hs_coe]; exact h1.trans h2
  have hr4_le : μ.real (ball x r) ≤ K₄ * μ.real (ball x ((r : ℝ) / 4)) := by
    have h := hdoub'.measureReal_ball_mul_le hx (k := 4) (by norm_num) hr4_pos (by linarith)
    rw [show (4 : ℝ) * ((r : ℝ) / 4) = (r : ℝ) by ring] at h; dsimp [K₄]; rw [hs_coe]; exact h
  have hpow := hdoub'.measureReal_ball_le_rpow_mul hx hr_real hr_R.le (by linarith)
  have hmr_pos := hhom'.measureReal_ball_pos hx hr_real (by linarith)
  have hmr4_pos := hhom'.measureReal_ball_pos hx hr4_pos (by linarith)
  have hnum : lam * μ.real (ball x ((R : ℝ) + (r : ℝ) / 2)) ≤
      lam * K₂ * β * ((R : ℝ) / (r : ℝ)) ^ (s : ℝ) * μ.real (ball x r) :=
    (mul_le_mul_of_nonneg_left (hR2_le.trans (mul_le_mul_of_nonneg_left
      (hs_coe ▸ hpow) hK₂.le)) hlam0.le).trans_eq (by ring)
  have hden : μ.real (ball x r) / K₄ ≤ μ.real (ball x ((r : ℝ) / 4)) :=
    (div_le_iff₀ hK₄).mpr (by linarith)
  have h3 := div_le_div_of_nonneg_right hnum hmr4_pos.le
  have h4 := div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hlam0.le
    hK₂.le) hβ0.le) (Real.rpow_nonneg (div_nonneg hR_real.le hr_real.le) (s : ℝ))) hmr_pos.le)
    (div_pos hmr_pos hK₄) hden
  have hcomp := (h3.trans h4).trans_eq (by dsimp [C]; field_simp [hK₄.ne', hmr_pos.ne'] :
    (lam * K₂ * β * ((R : ℝ) / (r : ℝ)) ^ (s : ℝ) * μ.real (ball x r)) /
      (μ.real (ball x r) / K₄) = C * ((R : ℝ) / (r : ℝ)) ^ (s : ℝ))
  refine (hcov.trans hup).trans (ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_le_ofReal ?_)
  push_cast; rw [Real.coe_toNNReal C hC.le]; exact hcomp

/-- Finite Assouad dimension $\dim_{\mathrm{A}}(E) < \infty$ from ball-mass homogeneity and
two-sided geometric ball doubling on a totally bounded set. -/
theorem assouadDim_lt_top_of_ballMassHomogeneousOn
    (hE_tb : TotallyBounded E) (hhom : IsBallMassHomogeneousOn μ lam R₀ E)
    (hdoub : IsBallDoublingRatioOn μ a α β R₀' E) : assouadDim E < ⊤ :=
  (assouadDim_le_of_ballMassHomogeneousOn hE_tb hhom hdoub).trans_lt ENNReal.ofReal_lt_top

/-- Finite-measure Assouad dimension upper bound
$\dim_{\mathrm{A}}(E) \le \log \beta / (-\log a)$. -/
theorem assouadDim_le_of_isFiniteMeasure_ballMassHomogeneousOn [IsFiniteMeasure μ]
    (hhom : IsBallMassHomogeneousOn μ lam R₀ E)
    (hdoub : IsBallDoublingRatioOn μ a α β R₀' E) :
    assouadDim E ≤ ENNReal.ofReal (Real.log β / (-Real.log a)) :=
  assouadDim_le_of_ballMassHomogeneousOn hhom.totallyBounded_of_isFiniteMeasure hhom hdoub

/-- Finite-measure finiteness $\dim_{\mathrm{A}}(E) < \infty$. -/
theorem assouadDim_lt_top_of_isFiniteMeasure_ballMassHomogeneousOn [IsFiniteMeasure μ]
    (hhom : IsBallMassHomogeneousOn μ lam R₀ E)
    (hdoub : IsBallDoublingRatioOn μ a α β R₀' E) : assouadDim E < ⊤ :=
  assouadDim_lt_top_of_ballMassHomogeneousOn hhom.totallyBounded_of_isFiniteMeasure hhom hdoub

/-- Scale-function `Filter.limsup` representation of the Assouad spectrum
$\dim_{\mathrm{A}}^{\theta}(E)$ on an arbitrary pseudometric space without assuming ambient
doubling. -/
theorem assouadSpectrum_eq_limsup_scaleFunction
    (hE_ne : E.Nonempty) (hE_tb : TotallyBounded E) (hnull : μ (closure E)ᶜ = 0)
    (hhom : IsBallMassHomogeneousOn μ lam R₀ E)
    (hdoub : IsBallDoublingRatioOn μ a α β R₀' E)
    (hscale : IsScaleFunctionOn μ E h ε c) (hθ : θ ∈ Set.Ioo 0 1) :
    assouadSpectrum θ E =
      Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal
        |(h r * Real.log r - h (r ^ θ⁻¹) * Real.log (r ^ θ⁻¹)) /
          ((1 - θ⁻¹) * Real.log r)|) (𝓝[>] 0) := by
  let Φ : ℝ → ℝ := fun r ↦
    |(h r * Real.log r - h (r ^ θ⁻¹) * Real.log (r ^ θ⁻¹)) / ((1 - θ⁻¹) * Real.log r)|
  obtain ⟨C₁, C₂, b₀, hC₁, hC₂, hb₀, hb₀_1, hb₀_ε, hb₀_R₀, hsand⟩ :=
    exists_covering_sandwich_of_scaleFunction hE_tb hnull hhom hdoub hscale.eps_pos hθ
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt fun b hb ↦ ?_
    obtain ⟨s, hs_gt, hs_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
    obtain ⟨s₁, hs₁_gt, hs₁_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hs_gt
    have hev_lt : ∀ᶠ R in 𝓝[>] 0, Φ R < (s₁ : ℝ) := by
      filter_upwards [eventually_lt_of_limsup_lt hs₁_gt (by isBoundedDefault)] with R hR
      exact not_le.mp fun hge ↦
        hR.not_ge (ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_le_ofReal hge)
    have hev_err : ∀ᶠ R in 𝓝[>] 0, 2 * c / ((1 - θ⁻¹) * Real.log R) < (s : ℝ) - (s₁ : ℝ) :=
      (scaleFunction_error_tendsto_zero hθ (2 * c)).eventually
        (eventually_lt_nhds (sub_pos.mpr (by exact_mod_cast hs₁_lt)))
    obtain ⟨δ, hδ_pos, hδ⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp (hev_lt.and hev_err)
    let b₁ : ℝ := min δ b₀; have hb₁_pos : 0 < b₁ := lt_min hδ_pos hb₀
    refine (?_ : assouadSpectrum θ E ≤ (s : ℝ≥0∞)).trans_lt hs_lt
    rw [hE_tb.assouadSpectrum_eq_iInf_scaleCutoff hθ (Real.toNNReal_pos.mpr hb₁_pos)]
    refine iInf₂_le s ⟨Real.toNNReal C₂, fun x hx R hR0 hRb ↦ ?_⟩
    have hRb₁ : (R : ℝ) < b₁ := (Real.coe_toNNReal b₁ hb₁_pos.le) ▸ NNReal.coe_lt_coe.mpr hRb
    have hRb₀ : (R : ℝ) < b₀ := hRb₁.trans_le (min_le_right δ b₀)
    have hR1 : (R : ℝ) < 1 := hRb₀.trans_le hb₀_1
    have hR_R₀ := (lt_R₀_of_lt_b₀ hb₀ hb₀_R₀ hRb₀).trans_le (min_le_left _ _)
    obtain ⟨hΦ, herr⟩ := hδ ⟨hR0, hRb₁.trans_le (min_le_left δ b₀)⟩; dsimp [Φ] at hΦ
    have h1 := (abs_le.mp (scaleFunction_abs_diff_le hscale hθ hx hR0 hR1 (hRb₀.trans_le hb₀_ε))).1
    have hlog_le : Real.log (μ.real (ball x R) / μ.real (ball x ((R : ℝ) ^ θ⁻¹))) /
        ((1 - θ⁻¹) * Real.log (R : ℝ)) ≤ (s : ℝ) := (neg_le_sub_iff_le_add'.mp h1).trans
      ((add_le_add herr.le hΦ.le).trans_eq (sub_add_cancel _ _))
    have hrat := (ratio_rpow_bounds_of_div_log hθ hR0 hR1 (hhom.measureReal_ball_pos hx hR0 hR_R₀)
      (hhom.measureReal_ball_pos hx (Real.rpow_pos_of_pos hR0 _)
        ((rpow_inv_lt_self_real hθ hR0 hR1).trans hR_R₀))).1 hlog_le
    refine (hsand hx hR0 hRb₀).2.trans (ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_le_ofReal ?_)
    push_cast; rw [Real.coe_toNNReal C₂ hC₂.le]; exact mul_le_mul_of_nonneg_left hrat hC₂.le
  · rw [assouadSpectrum_def]; refine le_iInf₂ fun s ⟨C, hC⟩ ↦ le_of_forall_gt fun b hb ↦ ?_
    obtain ⟨t, hst, htb⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
    obtain ⟨x₀, hx₀⟩ := hE_ne; let C' : ℝ := max (C : ℝ) 1
    have hC'_pos : 0 < C' := zero_lt_one.trans_le (le_max_right _ _)
    have hev_err : ∀ᶠ R in 𝓝[>] 0,
        (Real.log (C' / C₁) + 2 * c) / ((1 - θ⁻¹) * Real.log R) ≤ (t : ℝ) - (s : ℝ) :=
      (scaleFunction_error_tendsto_zero hθ (Real.log (C' / C₁) + 2 * c)).eventually
        (eventually_le_nhds (sub_pos.mpr (by exact_mod_cast hst)))
    refine (limsup_le_of_le (by isBoundedDefault) ?_).trans_lt htb
    filter_upwards [Ioo_mem_nhdsGT hb₀, hev_err] with R hR herr
    have hR0 : 0 < R := hR.1; have hRb₀ : R < b₀ := hR.2; have hR1 : R < 1 := hRb₀.trans_le hb₀_1
    have hR_R₀ := (lt_R₀_of_lt_b₀ hb₀ hb₀_R₀ hRb₀).trans_le (min_le_left _ _)
    let R_nn : ℝ≥0 := Real.toNNReal R; have hR_nn_coe : (R_nn : ℝ) = R := Real.coe_toNNReal R hR0.le
    have hl := (hsand hx₀ (Real.toNNReal_pos.mpr hR0) (hR_nn_coe.symm ▸ hRb₀)).1.trans
      ((ENat.toENNReal_mono (externalCoveringNumber_mono_set (inter_subset_inter_right E
        ball_subset_closedBall))).trans (hC.2 hx₀ (Real.toNNReal_pos.mpr hR0)
        (by rw [← NNReal.coe_le_coe, hR_nn_coe]; exact hR1.le)))
    rw [← ENNReal.ofReal_coe_nnreal] at hl; push_cast at hl; rw [hR_nn_coe] at hl
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hl.trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left (C : ℝ) 1)
        (by positivity))))
    have hrat : μ.real (ball x₀ R) / μ.real (ball x₀ (R ^ θ⁻¹)) ≤
        (C' / C₁) * (R / R ^ θ⁻¹) ^ (s : ℝ) := by
      simp only [Measure.real] at hreal ⊢; rw [div_mul_eq_mul_div, le_div_iff₀' hC₁]; linarith
    have hlog_le := (div_log_ratio_bounds_of_mul hθ hR0 hR1 (hhom.measureReal_ball_pos hx₀ hR0
      hR_R₀) (hhom.measureReal_ball_pos hx₀ (Real.rpow_pos_of_pos hR0 _)
      ((rpow_inv_lt_self_real hθ hR0 hR1).trans hR_R₀)) (div_pos hC'_pos hC₁)).1 hrat
    have h1 := (abs_le.mp (scaleFunction_abs_diff_le hscale hθ hx₀ hR0 hR1 (hRb₀.trans_le hb₀_ε))).2
    rw [add_div] at herr; rw [← ENNReal.ofReal_coe_nnreal]; refine ENNReal.ofReal_le_ofReal ?_
    calc |(h R * Real.log R - h (R ^ θ⁻¹) * Real.log (R ^ θ⁻¹)) / ((1 - θ⁻¹) * Real.log R)|
        ≤ 2 * c / ((1 - θ⁻¹) * Real.log R) + Real.log (μ.real (ball x₀ R) /
            μ.real (ball x₀ (R ^ θ⁻¹))) / ((1 - θ⁻¹) * Real.log R) := sub_le_iff_le_add.mp h1
      _ ≤ 2 * c / ((1 - θ⁻¹) * Real.log R) + ((s : ℝ) + Real.log (C' / C₁) /
            ((1 - θ⁻¹) * Real.log R)) := add_le_add_right hlog_le _
      _ = (s : ℝ) + (Real.log (C' / C₁) / ((1 - θ⁻¹) * Real.log R) +
            2 * c / ((1 - θ⁻¹) * Real.log R)) := by ring
      _ ≤ (s : ℝ) + ((t : ℝ) - (s : ℝ)) := add_le_add_right herr _
      _ = (t : ℝ) := add_sub_cancel _ _

/-- Finite-measure `Filter.limsup` scale-function formula for $\dim_{\mathrm{A}}^{\theta}(E)$. -/
theorem assouadSpectrum_eq_limsup_scaleFunction_of_isFiniteMeasure [IsFiniteMeasure μ]
    (hE_ne : E.Nonempty) (hnull : μ (closure E)ᶜ = 0)
    (hhom : IsBallMassHomogeneousOn μ lam R₀ E)
    (hdoub : IsBallDoublingRatioOn μ a α β R₀' E)
    (hscale : IsScaleFunctionOn μ E h ε c) (hθ : θ ∈ Set.Ioo 0 1) :
    assouadSpectrum θ E =
      Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal
        |(h r * Real.log r - h (r ^ θ⁻¹) * Real.log (r ^ θ⁻¹)) /
          ((1 - θ⁻¹) * Real.log r)|) (𝓝[>] 0) :=
  assouadSpectrum_eq_limsup_scaleFunction hE_ne hhom.totallyBounded_of_isFiniteMeasure
    hnull hhom hdoub hscale hθ

/-- Scale-function `Filter.liminf` representation of the lower spectrum
$\dim_{\mathrm{L}}^{\theta}(E)$ on an arbitrary pseudometric space without assuming ambient
doubling. -/
theorem lowerSpectrum_eq_liminf_scaleFunction
    (hE_ne : E.Nonempty) (hE_tb : TotallyBounded E) (hnull : μ (closure E)ᶜ = 0)
    (hhom : IsBallMassHomogeneousOn μ lam R₀ E)
    (hdoub : IsBallDoublingRatioOn μ a α β R₀' E)
    (hscale : IsScaleFunctionOn μ E h ε c) (hθ : θ ∈ Set.Ioo 0 1) :
    lowerSpectrum θ E =
      Filter.liminf (fun r : ℝ ↦ ENNReal.ofReal
        |(h r * Real.log r - h (r ^ θ⁻¹) * Real.log (r ^ θ⁻¹)) /
          ((1 - θ⁻¹) * Real.log r)|) (𝓝[>] 0) := by
  let Φ : ℝ → ℝ := fun r ↦
    |(h r * Real.log r - h (r ^ θ⁻¹) * Real.log (r ^ θ⁻¹)) / ((1 - θ⁻¹) * Real.log r)|
  obtain ⟨C₁, C₂, b₀, hC₁, hC₂, hb₀, hb₀_1, hb₀_ε, hb₀_R₀, hsand⟩ :=
    exists_covering_sandwich_of_scaleFunction hE_tb hnull hhom hdoub hscale.eps_pos hθ
  refine le_antisymm ?_ ?_
  · rw [lowerSpectrum_def]; refine iSup₂_le fun s ⟨c₀, hc₀⟩ ↦ ?_
    rcases eq_or_ne s 0 with rfl | _; · exact zero_le
    refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    obtain ⟨t, hbt, hts⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
    have hev_err : ∀ᶠ R in 𝓝[>] 0,
        (Real.log ((c₀ : ℝ) / C₂) - 2 * c) / ((1 - θ⁻¹) * Real.log R) ≥ (t : ℝ) - (s : ℝ) :=
      (scaleFunction_error_tendsto_zero hθ (Real.log ((c₀ : ℝ) / C₂) - 2 * c)).eventually
        (eventually_ge_nhds (sub_neg.mpr (by exact_mod_cast hts)))
    refine hbt.le.trans (le_liminf_of_le (by isBoundedDefault) ?_)
    filter_upwards [Ioo_mem_nhdsGT hb₀, hev_err] with R hR herr
    have hR0 : 0 < R := hR.1; have hRb₀ : R < b₀ := hR.2; have hR1 : R < 1 := hRb₀.trans_le hb₀_1
    have hR_R₀ := (lt_R₀_of_lt_b₀ hb₀ hb₀_R₀ hRb₀).trans_le (min_le_left _ _)
    let R_nn : ℝ≥0 := Real.toNNReal R; have hR_nn_coe : (R_nn : ℝ) = R := Real.coe_toNNReal R hR0.le
    obtain ⟨x₀, hx₀⟩ := hE_ne
    have hR_nn_lt : R_nn < 1 := by rw [← NNReal.coe_lt_coe, hR_nn_coe]; exact hR1
    have hl := (hc₀.2.2 hx₀ (Real.toNNReal_pos.mpr hR0) hR_nn_lt).trans
      ((ENat.toENNReal_mono (externalCoveringNumber_mono_set (inter_subset_inter_right E
        ball_subset_closedBall))).trans (hsand hx₀ (Real.toNNReal_pos.mpr hR0)
        (hR_nn_coe.symm ▸ hRb₀)).2)
    rw [← ENNReal.ofReal_coe_nnreal] at hl; push_cast at hl; rw [hR_nn_coe] at hl
    have hreal := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hC₂.le (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))).mp hl
    have hrat : ((c₀ : ℝ) / C₂) * (R / R ^ θ⁻¹) ^ (s : ℝ) ≤
        μ.real (ball x₀ R) / μ.real (ball x₀ (R ^ θ⁻¹)) := by
      simp only [Measure.real] at hreal ⊢; rw [div_mul_eq_mul_div, div_le_iff₀' hC₂]; linarith
    have hlog_ge := (div_log_ratio_bounds_of_mul hθ hR0 hR1 (hhom.measureReal_ball_pos hx₀ hR0
      hR_R₀) (hhom.measureReal_ball_pos hx₀ (Real.rpow_pos_of_pos hR0 _)
      ((rpow_inv_lt_self_real hθ hR0 hR1).trans hR_R₀)) (div_pos hc₀.2.1 hC₂)).2 hrat
    have h1 := (abs_le.mp (scaleFunction_abs_diff_le hscale hθ hx₀ hR0 hR1 (hRb₀.trans_le hb₀_ε))).1
    rw [sub_div] at herr; rw [← ENNReal.ofReal_coe_nnreal]; refine ENNReal.ofReal_le_ofReal ?_
    calc (t : ℝ) = (s : ℝ) + ((t : ℝ) - (s : ℝ)) := (add_sub_cancel _ _).symm
      _ ≤ (s : ℝ) + (Real.log ((c₀ : ℝ) / C₂) / ((1 - θ⁻¹) * Real.log R) -
          2 * c / ((1 - θ⁻¹) * Real.log R)) := add_le_add_right herr _
      _ = (s : ℝ) + Real.log ((c₀ : ℝ) / C₂) / ((1 - θ⁻¹) * Real.log R) -
          2 * c / ((1 - θ⁻¹) * Real.log R) := (add_sub_assoc _ _ _).symm
      _ ≤ _ := (sub_le_sub_right hlog_ge _).trans
          (sub_le_iff_le_add.mpr ((neg_le_sub_iff_le_add'.mp h1).trans_eq (add_comm _ _)))
  · refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    obtain ⟨s, hbs, hs_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
    obtain ⟨s₁, hs₁_gt, hs₁_lt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hs_lt
    have hev_gt : ∀ᶠ R in 𝓝[>] 0, (s₁ : ℝ) < Φ R := by
      filter_upwards [eventually_lt_of_lt_liminf hs₁_lt (by isBoundedDefault)] with R hR
      exact not_le.mp fun hle ↦
        hR.not_ge (ENNReal.ofReal_coe_nnreal ▸ ENNReal.ofReal_le_ofReal hle)
    have hev_err : ∀ᶠ R in 𝓝[>] 0, 2 * c / ((1 - θ⁻¹) * Real.log R) < (s₁ : ℝ) - (s : ℝ) :=
      (scaleFunction_error_tendsto_zero hθ (2 * c)).eventually
        (eventually_lt_nhds (sub_pos.mpr (by exact_mod_cast hs₁_gt)))
    obtain ⟨δ, hδ_pos, hδ⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp (hev_gt.and hev_err)
    let b₁ : ℝ := min δ b₀; have hb₁_pos : 0 < b₁ := lt_min hδ_pos hb₀
    refine hbs.le.trans ?_
    rw [lowerSpectrum_eq_iSup_scaleCutoff hθ.1 hθ.2 (Real.toNNReal_pos.mpr hb₁_pos) E]
    refine le_iSup₂_of_le s ⟨Real.toNNReal C₁, hE_ne, Real.toNNReal_pos.mpr hC₁,
      fun x hx R hR0 hRb ↦ ?_⟩ le_rfl
    have hRb₁ : (R : ℝ) < b₁ := (Real.coe_toNNReal b₁ hb₁_pos.le) ▸ NNReal.coe_lt_coe.mpr hRb
    have hRb₀ : (R : ℝ) < b₀ := hRb₁.trans_le (min_le_right δ b₀)
    have hR1 : (R : ℝ) < 1 := hRb₀.trans_le hb₀_1
    have hR_R₀ := (lt_R₀_of_lt_b₀ hb₀ hb₀_R₀ hRb₀).trans_le (min_le_left _ _)
    obtain ⟨hΦ, herr⟩ := hδ ⟨hR0, hRb₁.trans_le (min_le_left δ b₀)⟩; dsimp [Φ] at hΦ
    have h1 := (abs_le.mp (scaleFunction_abs_diff_le hscale hθ hx hR0 hR1 (hRb₀.trans_le hb₀_ε))).2
    have hlog_ge : (s : ℝ) ≤ Real.log (μ.real (ball x R) / μ.real (ball x ((R : ℝ) ^ θ⁻¹))) /
        ((1 - θ⁻¹) * Real.log (R : ℝ)) := ((sub_le_sub hΦ.le herr.le).trans_eq'
      (sub_sub_cancel _ _)).trans (sub_le_iff_le_add.mpr
      ((sub_le_iff_le_add.mp h1).trans_eq (add_comm _ _)))
    have hrat := (ratio_rpow_bounds_of_div_log hθ hR0 hR1 (hhom.measureReal_ball_pos hx hR0 hR_R₀)
      (hhom.measureReal_ball_pos hx (Real.rpow_pos_of_pos hR0 _)
        ((rpow_inv_lt_self_real hθ hR0 hR1).trans hR_R₀))).2 hlog_ge
    refine le_trans ?_ (by simpa only [NNReal.coe_rpow] using (hsand hx hR0 hRb₀).1)
    rw [← ENNReal.ofReal_coe_nnreal]; refine ENNReal.ofReal_le_ofReal ?_; push_cast
    rw [Real.coe_toNNReal C₁ hC₁.le]; exact mul_le_mul_of_nonneg_left hrat hC₁.le

/-- Finite-measure `Filter.liminf` scale-function formula for $\dim_{\mathrm{L}}^{\theta}(E)$. -/
theorem lowerSpectrum_eq_liminf_scaleFunction_of_isFiniteMeasure [IsFiniteMeasure μ]
    (hE_ne : E.Nonempty) (hnull : μ (closure E)ᶜ = 0)
    (hhom : IsBallMassHomogeneousOn μ lam R₀ E)
    (hdoub : IsBallDoublingRatioOn μ a α β R₀' E)
    (hscale : IsScaleFunctionOn μ E h ε c) (hθ : θ ∈ Set.Ioo 0 1) :
    lowerSpectrum θ E =
      Filter.liminf (fun r : ℝ ↦ ENNReal.ofReal
        |(h r * Real.log r - h (r ^ θ⁻¹) * Real.log (r ^ θ⁻¹)) /
          ((1 - θ⁻¹) * Real.log r)|) (𝓝[>] 0) :=
  lowerSpectrum_eq_liminf_scaleFunction hE_ne hhom.totallyBounded_of_isFiniteMeasure
    hnull hhom hdoub hscale hθ

/-- Finiteness $\dim_{\mathrm{A}}^{\theta}(E) < \infty$ under the scale-function hypotheses. -/
theorem assouadSpectrum_lt_top_of_scaleFunction
    (hE_ne : E.Nonempty) (hE_tb : TotallyBounded E) (hnull : μ (closure E)ᶜ = 0)
    (hhom : IsBallMassHomogeneousOn μ lam R₀ E) (hdoub : IsBallDoublingRatioOn μ a α β R₀' E)
    (hscale : IsScaleFunctionOn μ E h ε c) (hθ : θ ∈ Set.Ioo 0 1) : assouadSpectrum θ E < ⊤ := by
  rw [assouadSpectrum_eq_limsup_scaleFunction hE_ne hE_tb hnull hhom hdoub hscale hθ]
  obtain ⟨S₀, _, hbdd⟩ := scaleFunction_ratio_bdd hscale hθ
  refine (limsup_le_of_le (by isBoundedDefault) ?_).trans_lt (ENNReal.ofReal_lt_top (r := S₀))
  filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one hscale.eps_pos)] with r hr
  exact ENNReal.ofReal_le_ofReal (hbdd r hr)
/-- Finiteness $\dim_{\mathrm{L}}^{\theta}(E) < \infty$ under the scale-function hypotheses. -/
theorem lowerSpectrum_lt_top_of_scaleFunction
    (hE_ne : E.Nonempty) (hE_tb : TotallyBounded E) (hnull : μ (closure E)ᶜ = 0)
    (hhom : IsBallMassHomogeneousOn μ lam R₀ E) (hdoub : IsBallDoublingRatioOn μ a α β R₀' E)
    (hscale : IsScaleFunctionOn μ E h ε c) (hθ : θ ∈ Set.Ioo 0 1) : lowerSpectrum θ E < ⊤ :=
  ((lowerSpectrum_le_upperBoxDim hθ.1 hθ.2 E).trans
    (hE_tb.upperBoxDim_le_assouadSpectrum hθ)).trans_lt
    (assouadSpectrum_lt_top_of_scaleFunction hE_ne hE_tb hnull hhom hdoub hscale hθ)
/-- Real-valued scale-function `Filter.limsup` representation of
$(\dim_{\mathrm{A}}^{\theta}(E)).\mathrm{toReal}$. -/
theorem toReal_assouadSpectrum_eq_limsup_scaleFunction
    (hE_ne : E.Nonempty) (hE_tb : TotallyBounded E) (hnull : μ (closure E)ᶜ = 0)
    (hhom : IsBallMassHomogeneousOn μ lam R₀ E) (hdoub : IsBallDoublingRatioOn μ a α β R₀' E)
    (hscale : IsScaleFunctionOn μ E h ε c) (hθ : θ ∈ Set.Ioo 0 1) :
    (assouadSpectrum θ E).toReal = Filter.limsup (fun r : ℝ ↦
      |(h r * Real.log r - h (r ^ θ⁻¹) * Real.log (r ^ θ⁻¹)) /
        ((1 - θ⁻¹) * Real.log r)|) (𝓝[>] 0) := by
  let Φ : ℝ → ℝ := fun r ↦
    |(h r * Real.log r - h (r ^ θ⁻¹) * Real.log (r ^ θ⁻¹)) / ((1 - θ⁻¹) * Real.log r)|
  obtain ⟨S₀, _, hbdd⟩ := scaleFunction_ratio_bdd hscale hθ
  have hbd : (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≤ ·) Φ := ⟨S₀, eventually_map.mpr <| by
    filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one hscale.eps_pos)] with r hr; exact hbdd r hr⟩
  rw [assouadSpectrum_eq_limsup_scaleFunction hE_ne hE_tb hnull hhom hdoub hscale hθ,
    ← ENNReal.ofReal_limsup (IsCoboundedUnder.of_frequently_ge
      (Eventually.of_forall fun _ ↦ abs_nonneg _).frequently) hbd,
    ENNReal.toReal_ofReal (le_limsup_of_frequently_le
      (Eventually.of_forall fun _ ↦ abs_nonneg _).frequently hbd)]
/-- Real-valued scale-function `Filter.liminf` representation of
$(\dim_{\mathrm{L}}^{\theta}(E)).\mathrm{toReal}$. -/
theorem toReal_lowerSpectrum_eq_liminf_scaleFunction
    (hE_ne : E.Nonempty) (hE_tb : TotallyBounded E) (hnull : μ (closure E)ᶜ = 0)
    (hhom : IsBallMassHomogeneousOn μ lam R₀ E) (hdoub : IsBallDoublingRatioOn μ a α β R₀' E)
    (hscale : IsScaleFunctionOn μ E h ε c) (hθ : θ ∈ Set.Ioo 0 1) :
    (lowerSpectrum θ E).toReal = Filter.liminf (fun r : ℝ ↦
      |(h r * Real.log r - h (r ^ θ⁻¹) * Real.log (r ^ θ⁻¹)) /
        ((1 - θ⁻¹) * Real.log r)|) (𝓝[>] 0) := by
  obtain ⟨S₀, _, hbdd⟩ := scaleFunction_ratio_bdd hscale hθ
  obtain ⟨heq, hnonneg⟩ := ofReal_liminf (fun _ ↦ abs_nonneg _) ⟨S₀, by
    filter_upwards [Ioo_mem_nhdsGT (lt_min zero_lt_one hscale.eps_pos)] with r hr; exact hbdd r hr⟩
  rw [lowerSpectrum_eq_liminf_scaleFunction hE_ne hE_tb hnull hhom hdoub hscale hθ,
    ← heq, ENNReal.toReal_ofReal hnonneg]
end MainTheorems
end ScaleFunctionFormulas
end Metric

/-! ### Concrete Positive and Negative Witnesses -/

section Witnesses
private lemma volume_restrict_Icc_ball_bounds {x r : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hr0 : 0 < r) (hr1 : r < 1) :
    ENNReal.ofReal r ≤ (volume.restrict (Set.Icc (0 : ℝ) 1)) (Metric.ball x r) ∧
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (Metric.ball x r) ≤ ENNReal.ofReal (2 * r) := by
  rw [Measure.restrict_apply measurableSet_ball, Real.ball_eq_Ioo]
  refine ⟨?_, (measure_mono inter_subset_left).trans_eq
    (by rw [← Real.ball_eq_Ioo, Real.volume_ball])⟩
  by_cases h1 : x + r ≤ 1
  · exact (measure_mono <| show Set.Ioo x (x + r) ⊆ Set.Ioo (x - r) (x + r) ∩ Set.Icc 0 1 from
      fun y hy ↦ ⟨⟨by linarith [hy.1], hy.2⟩, ⟨hx.1.trans hy.1.le, hy.2.le.trans h1⟩⟩).trans_eq'
      (by rw [Real.volume_Ioo, add_sub_cancel_left])
  · by_cases h2 : 0 ≤ x - r
    · exact (measure_mono <| show Set.Ioo (x - r) x ⊆ Set.Ioo (x - r) (x + r) ∩ Set.Icc 0 1 from
        fun y hy ↦ ⟨⟨hy.1, by linarith [hy.2]⟩, ⟨h2.trans hy.1.le, hy.2.le.trans hx.2⟩⟩).trans_eq'
        (by rw [Real.volume_Ioo]; ring_nf)
    · exact (ENNReal.ofReal_le_ofReal hr1.le).trans ((measure_mono <| show Set.Ioo (0 : ℝ) 1 ⊆
        Set.Ioo (x - r) (x + r) ∩ Set.Icc 0 1 from fun y hy ↦ ⟨⟨by linarith [hy.1],
        by linarith [hy.2]⟩, ⟨hy.1.le, hy.2.le⟩⟩).trans_eq' (by rw [Real.volume_Ioo, sub_zero]))
private lemma volume_restrict_Icc_ball_pos_lt_top {x r : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hr0 : 0 < r) (hr1 : r < 1) :
    0 < (volume.restrict (Set.Icc (0 : ℝ) 1)) (Metric.ball x r) ∧
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (Metric.ball x r) < ⊤ :=
  let hb := volume_restrict_Icc_ball_bounds hx hr0 hr1
  ⟨(ENNReal.ofReal_pos.mpr hr0).trans_le hb.1, hb.2.trans_lt ENNReal.ofReal_lt_top⟩
private lemma volume_ball_pos_lt_top (x : ℝ) {r : ℝ} (hr0 : 0 < r) :
    0 < volume (Metric.ball x r) ∧ volume (Metric.ball x r) < ⊤ := by
  rw [Real.volume_ball]; exact ⟨ENNReal.ofReal_pos.mpr (by linarith), ENNReal.ofReal_lt_top⟩
/-- Positive witness: Lebesgue `volume` on $\mathbb{R}$ is ball-mass $1$-homogeneous on
$[0, 1]$ up to scale $1$. -/
theorem MeasureTheory.isBallMassHomogeneousOn_volume_Icc_zero_one :
    MeasureTheory.IsBallMassHomogeneousOn volume 1 1 (Set.Icc (0 : ℝ) 1) :=
  ⟨le_rfl, zero_lt_one, fun x _ _ hr0 _ ↦ volume_ball_pos_lt_top x hr0, fun _ _ _ _ r _ _ ↦ by
    rw [Real.volume_ball, Real.volume_ball, ENNReal.ofReal_one, one_mul]⟩
/-- Positive witness: Lebesgue `volume` on $\mathbb{R}$ satisfies the $(1/2, 2, 2)$-ball-doubling
ratio condition on $[0, 1]$ up to scale $1$. -/
theorem MeasureTheory.isBallDoublingRatioOn_volume_Icc_zero_one :
    MeasureTheory.IsBallDoublingRatioOn volume (1 / 2) 2 2 1 (Set.Icc (0 : ℝ) 1) := by
  refine ⟨by norm_num, by norm_num, one_lt_two, le_rfl, zero_lt_one,
    fun x _ _ hr0 _ ↦ volume_ball_pos_lt_top x hr0, fun _ _ r _ _ ↦ ?_⟩
  rw [Real.volume_ball, Real.volume_ball, ← ENNReal.ofReal_mul zero_le_two,
    show (2 : ℝ) * (2 * ((1 / 2 : ℝ) * r)) = 2 * r by ring]; exact ⟨le_rfl, le_rfl⟩
/-- Positive witness: $h \equiv 1$ is a $(1, \log 2)$-scale function for `volume` on $[0, 1]$. -/
theorem MeasureTheory.isScaleFunctionOn_volume_Icc_zero_one :
    MeasureTheory.IsScaleFunctionOn volume (Set.Icc (0 : ℝ) 1) (fun _ ↦ 1) 1 (Real.log 2) := by
  refine ⟨zero_lt_one, (Real.log_pos one_lt_two).le, ⟨1, 1, zero_lt_one, fun _ _ _ ↦
    ⟨le_rfl, le_rfl⟩⟩, fun x _ _ hr0 _ ↦ volume_ball_pos_lt_top x hr0, fun _ _ r hr0 _ ↦ ?_⟩
  rw [Measure.real, Real.volume_ball, ENNReal.toReal_ofReal (by linarith), one_mul,
    Real.log_mul two_ne_zero hr0.ne', show Real.log r - (Real.log 2 + Real.log r) = -Real.log 2
      by ring, abs_neg, abs_of_pos (Real.log_pos one_lt_two)]
/-- Positive witness: restricted Lebesgue measure `volume.restrict (Set.Icc 0 1)` is ball-mass
$2$-homogeneous on $[0, 1]$ up to scale $1$. -/
theorem MeasureTheory.isBallMassHomogeneousOn_volume_restrict_Icc_zero_one :
    MeasureTheory.IsBallMassHomogeneousOn (volume.restrict (Set.Icc (0 : ℝ) 1)) 2 1
      (Set.Icc (0 : ℝ) 1) :=
  ⟨one_le_two, zero_lt_one, fun _ hx _ hr0 hr1 ↦ volume_restrict_Icc_ball_pos_lt_top hx hr0 hr1,
    fun _ hx₁ _ hx₂ _ hr0 hr1 ↦ (volume_restrict_Icc_ball_bounds hx₁ hr0 hr1).2.trans
      ((ENNReal.ofReal_mul zero_le_two).trans_le
        (mul_le_mul_of_nonneg_left (volume_restrict_Icc_ball_bounds hx₂ hr0 hr1).1 zero_le))⟩
/-- Positive witness: `volume.restrict (Set.Icc 0 1)` satisfies the $(1/4, 2, 8)$-ball-doubling
ratio condition on $[0, 1]$ up to scale $1$. -/
theorem MeasureTheory.isBallDoublingRatioOn_volume_restrict_Icc_zero_one :
    MeasureTheory.IsBallDoublingRatioOn (volume.restrict (Set.Icc (0 : ℝ) 1)) (1 / 4) 2 8 1
      (Set.Icc (0 : ℝ) 1) := by
  refine ⟨by norm_num, by norm_num, one_lt_two, by norm_num, zero_lt_one,
    fun _ hx _ hr0 hr1 ↦ volume_restrict_Icc_ball_pos_lt_top hx hr0 hr1, fun x hx r hr0 hr1 ↦ ?_⟩
  have hbr := volume_restrict_Icc_ball_bounds hx hr0 hr1
  have hb4 := volume_restrict_Icc_ball_bounds hx (by linarith : 0 < (1 / 4 : ℝ) * r)
    (by linarith : (1 / 4 : ℝ) * r < 1)
  have hlo : ENNReal.ofReal 2 * ENNReal.ofReal (2 * (1 / 4 * r)) = ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_mul zero_le_two]; congr 1; ring
  have hhi : ENNReal.ofReal (2 * r) = ENNReal.ofReal 8 * ENNReal.ofReal (1 / 4 * r) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  exact ⟨(mul_le_mul_of_nonneg_left hb4.2 zero_le).trans (hlo.trans_le hbr.1),
    hbr.2.trans (hhi.trans_le (mul_le_mul_of_nonneg_left hb4.1 zero_le))⟩
/-- Positive witness: $h \equiv 1$ is a $(1, \log 2)$-scale function for
`volume.restrict (Set.Icc 0 1)` on $[0, 1]$. -/
theorem MeasureTheory.isScaleFunctionOn_volume_restrict_Icc_zero_one :
    MeasureTheory.IsScaleFunctionOn (volume.restrict (Set.Icc (0 : ℝ) 1))
      (Set.Icc (0 : ℝ) 1) (fun _ ↦ 1) 1 (Real.log 2) := by
  refine ⟨zero_lt_one, (Real.log_pos one_lt_two).le, ⟨1, 1, zero_lt_one, fun _ _ _ ↦
    ⟨le_rfl, le_rfl⟩⟩, fun _ hx _ hr0 hr1 ↦ volume_restrict_Icc_ball_pos_lt_top hx hr0 hr1,
    fun x hx r hr0 hr1 ↦ ?_⟩
  have hb := volume_restrict_Icc_ball_bounds hx hr0 hr1
  have hm_lo : r ≤ (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Metric.ball x r) := by
    have h1 := ENNReal.toReal_mono (hb.2.trans_lt ENNReal.ofReal_lt_top).ne hb.1
    rwa [ENNReal.toReal_ofReal hr0.le] at h1
  have hm_hi : (volume.restrict (Set.Icc (0 : ℝ) 1)).real (Metric.ball x r) ≤ 2 * r := by
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb.2
    rwa [ENNReal.toReal_ofReal (by linarith)] at h2
  have hlog_hi := Real.log_le_log (hr0.trans_le hm_lo) hm_hi
  rw [Real.log_mul two_ne_zero hr0.ne'] at hlog_hi; rw [one_mul, abs_le]
  exact ⟨by linarith, by linarith [Real.log_le_log hr0 hm_lo, Real.log_pos one_lt_two]⟩
private lemma volume_restrict_Icc_compl_closure_zero :
    (volume.restrict (Set.Icc (0 : ℝ) 1)) (closure (Set.Icc (0 : ℝ) 1))ᶜ = 0 := by
  rw [isClosed_Icc.closure_eq, Measure.restrict_apply' measurableSet_Icc,
    compl_inter_self, measure_empty]
private lemma scaleFunction_const_one_eventually {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal |((1 : ℝ) * Real.log r - (1 : ℝ) * Real.log (r ^ θ⁻¹)) /
        ((1 - θ⁻¹) * Real.log r)| = 1 := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  rw [one_mul, one_mul, Real.log_rpow hr.1,
    show (Real.log r - θ⁻¹ * Real.log r) / ((1 - θ⁻¹) * Real.log r) = 1 by
      field_simp [(Real.log_neg hr.1 hr.2).ne, (sub_neg.mpr ((one_lt_inv₀ hθ.1).mpr hθ.2)).ne],
    abs_one, ENNReal.ofReal_one]
/-- Recovery of $\dim_{\mathrm{A}}^{\theta}([0, 1]) = 1$ via
`Metric.assouadSpectrum_eq_limsup_scaleFunction`. -/
theorem Metric.assouadSpectrum_Icc_zero_one_of_scaleFunction {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) : Metric.assouadSpectrum θ (Set.Icc (0 : ℝ) 1) = 1 :=
  (Metric.assouadSpectrum_eq_limsup_scaleFunction ⟨0, left_mem_Icc.mpr zero_le_one⟩
    isCompact_Icc.totallyBounded volume_restrict_Icc_compl_closure_zero
    MeasureTheory.isBallMassHomogeneousOn_volume_restrict_Icc_zero_one
    MeasureTheory.isBallDoublingRatioOn_volume_restrict_Icc_zero_one
    MeasureTheory.isScaleFunctionOn_volume_restrict_Icc_zero_one hθ).trans
    ((limsup_congr (scaleFunction_const_one_eventually hθ)).trans (limsup_const (1 : ℝ≥0∞)))
/-- Recovery of $\dim_{\mathrm{L}}^{\theta}([0, 1]) = 1$ via
`Metric.lowerSpectrum_eq_liminf_scaleFunction`. -/
theorem Metric.lowerSpectrum_Icc_zero_one_of_scaleFunction {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) : Metric.lowerSpectrum θ (Set.Icc (0 : ℝ) 1) = 1 :=
  (Metric.lowerSpectrum_eq_liminf_scaleFunction ⟨0, left_mem_Icc.mpr zero_le_one⟩
    isCompact_Icc.totallyBounded volume_restrict_Icc_compl_closure_zero
    MeasureTheory.isBallMassHomogeneousOn_volume_restrict_Icc_zero_one
    MeasureTheory.isBallDoublingRatioOn_volume_restrict_Icc_zero_one
    MeasureTheory.isScaleFunctionOn_volume_restrict_Icc_zero_one hθ).trans
    ((liminf_congr (scaleFunction_const_one_eventually hθ)).trans (liminf_const (1 : ℝ≥0∞)))
/-- Negative witness: the Dirac measure $\delta_0$ on $\mathbb{R}$ never satisfies
`MeasureTheory.IsBallDoublingRatioOn` on $\{0\}$ for any parameters $(a, \alpha, \beta, R_0)$. -/
theorem MeasureTheory.not_isBallDoublingRatioOn_dirac_singleton (a α β R₀ : ℝ) :
    ¬ MeasureTheory.IsBallDoublingRatioOn (Measure.dirac (0 : ℝ)) a α β R₀ {(0 : ℝ)} := by
  intro H; let r : ℝ := min (R₀ / 2) 1; have hr0 : 0 < r := lt_min (half_pos H.R₀_pos) zero_lt_one
  have hineq := (H.2.2.2.2.2.2 0 (mem_singleton 0) r hr0
    ((min_le_left _ _).trans_lt (half_lt_self H.R₀_pos))).1
  simp only [Measure.dirac_apply_of_mem (Metric.mem_ball_self hr0),
    Measure.dirac_apply_of_mem (Metric.mem_ball_self (mul_pos H.a_pos hr0)), mul_one] at hineq
  exact H.one_lt_alpha.not_ge ((ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
    (ENNReal.ofReal_one.symm ▸ hineq))
/-- Negative witness: the Dirac measure $\delta_0$ on $\mathbb{R}$ admits no positive bounded-below
scale function on $\{0\}$. -/
theorem MeasureTheory.not_isScaleFunctionOn_dirac_singleton (h : ℝ → ℝ) (ε c : ℝ) :
    ¬ MeasureTheory.IsScaleFunctionOn (Measure.dirac (0 : ℝ)) {(0 : ℝ)} h ε c := by
  intro H; obtain ⟨m, _, hm, hbd⟩ := H.exists_bounds
  let r : ℝ := min (min (ε / 2) (1 / 2)) (Real.exp (-((c + 1) / m)))
  have hr0 : 0 < r := lt_min (lt_min (half_pos H.eps_pos) (by norm_num)) (Real.exp_pos _)
  have hrε : r < ε :=
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self H.eps_pos))
  have hlog_neg : Real.log r < 0 :=
    Real.log_neg hr0 ((min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num)))
  have h2 : m * Real.log r ≤ -(c + 1) := by
    have h' := mul_le_mul_of_nonneg_left
      ((Real.log_le_log hr0 (min_le_right _ _)).trans_eq (Real.log_exp _)) hm.le
    rwa [mul_neg, mul_div_cancel₀ _ hm.ne'] at h'
  have hmul : h r * Real.log r ≤ -(c + 1) :=
    (mul_le_mul_of_nonpos_right (hbd r hr0 hrε).1 hlog_neg.le).trans h2
  have hineq := H.abs_sub_log_le (mem_singleton 0) hr0 hrε
  rw [show (Measure.dirac (0 : ℝ)).real (Metric.ball 0 r) = 1 by
    simp [Measure.real, Metric.mem_ball_self hr0], Real.log_one, sub_zero,
    abs_of_nonpos (by linarith [H.c_nonneg])] at hineq; linarith
private lemma not_isBounded_univ_real : ¬ Bornology.IsBounded (Set.univ : Set ℝ) := fun hbd ↦ by
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.mp hbd
  have hle := hD (mem_univ (0 : ℝ)) (mem_univ (max D 0 + 1))
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos (by linarith [le_max_right D 0])] at hle
  linarith [le_max_left D 0]
/-- Negative witness: $\mathbb{R}$ (`Set.univ : Set ℝ`) is not totally bounded. -/
theorem Metric.not_totallyBounded_univ_real : ¬ TotallyBounded (Set.univ : Set ℝ) :=
  fun htb ↦ not_isBounded_univ_real htb.isBounded
/-- Negative witness: $\dim_{\mathrm{A}}^{\theta}(\mathbb{R}) = \infty$ (contrasting with the
scale-function value $1$ from `MeasureTheory.isScaleFunctionOn_volume_Icc_zero_one`). -/
theorem Metric.assouadSpectrum_univ_real (θ : ℝ) :
    Metric.assouadSpectrum θ (Set.univ : Set ℝ) = ⊤ := by
  rw [Metric.assouadSpectrum_def, iInf_eq_top]; intro s
  rw [iInf_eq_top]; intro ⟨_, hC⟩; exact (not_isBounded_univ_real hC.1).elim
/-- Negative witness: no finite measure on $\mathbb{R}$ can be ball-mass homogeneous on all of
$\mathbb{R}$. -/
theorem MeasureTheory.not_isBallMassHomogeneousOn_isFiniteMeasure_univ_real
    (μ : Measure ℝ) [IsFiniteMeasure μ] (lam R₀ : ℝ) :
    ¬ MeasureTheory.IsBallMassHomogeneousOn μ lam R₀ (Set.univ : Set ℝ) :=
  fun H ↦ Metric.not_totallyBounded_univ_real H.totallyBounded_of_isFiniteMeasure
end Witnesses

end

