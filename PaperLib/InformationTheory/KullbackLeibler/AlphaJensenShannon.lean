module

public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Skewed α-Jensen–Shannon Divergence and Conditional Chain Rules

This module develops the skewed $\alpha$-Jensen–Shannon divergence
$D_{\mathrm{JS}}^{\alpha}(\mu, \nu) = \alpha D(\mu \Vert \alpha\mu + (1 - \alpha)\nu) +
(1 - \alpha) D(\nu \Vert \alpha\mu + (1 - \alpha)\nu)$ for $\alpha \in [0, 1]$ on arbitrary
measurable spaces, together with its Bregman compensation identity, small-skewness
Kullback–Leibler limit, conditional kernel counterpart, and composition-product chain rule:

1. **Skewed $\alpha$-Jensen–Shannon divergence**: reflection symmetry, boundary values at
   $\alpha \in \{0, 1/2, 1\}$, scaling homogeneity, data processing along measurable maps and
   Markov kernels, joint convexity, universal finiteness, Gibbs' identity characterization,
   Bregman compensation $D_{\mathrm{JS}}^{\alpha}(\mu, \nu) + D(m_\alpha \Vert \nu) =
   \alpha D(\mu \Vert \nu)$, and $\lim_{\alpha \to 0^+} \alpha^{-1} D_{\mathrm{JS}}^{\alpha}(\mu,
   \nu) = D(\mu \Vert \nu)$.
2. **Conditional $\alpha$-Jensen–Shannon divergence and chain rule**: kernel measurability,
   almost-everywhere equality criterion, finiteness, Bochner integrability, and the chain rule
   $D_{\mathrm{JS}}^{\alpha}(\mu \otimes_m \kappa, \mu \otimes_m \eta) =
   \int_{\mathcal{X}}^- D_{\mathrm{JS}}^{\alpha}(\kappa(x), \eta(x))\,d\mu(x)$.
3. **Non-vacuity witnesses**: exact binary-entropy evaluation on distinct Dirac point masses and
   inhabitation of strictly positive finite divergence pairs on nontrivial spaces.

## Main declarations

* `InformationTheory.alphaJensenShannonDiv`, `InformationTheory.alphaJensenShannonDiv_def`,
  `InformationTheory.alphaJensenShannonDiv_self`, `InformationTheory.alphaJensenShannonDiv_symm`,
  `InformationTheory.alphaJensenShannonDiv_zero`, `InformationTheory.alphaJensenShannonDiv_one`,
  `InformationTheory.alphaJensenShannonDiv_half`,
  `InformationTheory.alphaJensenShannonDiv_smul_same`,
  `InformationTheory.alphaJensenShannonDiv_map_le`,
  `InformationTheory.alphaJensenShannonDiv_comp_right_le`,
  `InformationTheory.alphaJensenShannonDiv_smul_add_smul_le_add`,
  `InformationTheory.alphaJensenShannonDiv_finset_sum_le`,
  `InformationTheory.alphaJensenShannonDiv_ne_top`,
  `InformationTheory.alphaJensenShannonDiv_lt_top`,
  `InformationTheory.alphaJensenShannonDiv_eq_zero_iff`,
  `InformationTheory.alphaJensenShannonDiv_add_klDiv_mix_right`,
  `InformationTheory.alphaJensenShannonDiv_le_mul_klDiv`,
  `InformationTheory.tendsto_toReal_alphaJensenShannonDiv_div_nhdsGT_zero`.
* `InformationTheory.condAlphaJensenShannonDiv`,
  `InformationTheory.condAlphaJensenShannonDiv_def`,
  `InformationTheory.condAlphaJensenShannonDiv_self`,
  `InformationTheory.condAlphaJensenShannonDiv_symm`,
  `InformationTheory.measurable_alphaJensenShannonDiv`,
  `InformationTheory.condAlphaJensenShannonDiv_eq_zero_iff`,
  `InformationTheory.condAlphaJensenShannonDiv_ne_top`,
  `InformationTheory.condAlphaJensenShannonDiv_lt_top`,
  `InformationTheory.integrable_toReal_alphaJensenShannonDiv`,
  `InformationTheory.toReal_condAlphaJensenShannonDiv_eq_integral`,
  `InformationTheory.alphaJensenShannonDiv_compProd_eq_cond`,
  `InformationTheory.toReal_alphaJensenShannonDiv_compProd_eq`,
  `InformationTheory.alphaJensenShannonDiv_dirac_of_ne`,
  `InformationTheory.exists_alphaJensenShannonDiv_pos_lt_top`.

## References

* Ananya Omanwar, Fady Alajaji, Tamás Linder, *Bounds on the Excess Minimum Risk via Generalized
  Information Divergence Measures*, arXiv:2505.24117 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace InformationTheory

/-! ### Skewed α-Jensen–Shannon divergence -/

section AlphaJensenShannonDiv

variable {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The **skewed $\alpha$-Jensen–Shannon divergence** between two measures $\mu$ and $\nu$ with
weight $\alpha \in [0, 1]$, defined against $m_\alpha = \alpha \mu + (1 - \alpha)\nu$ by
$D_{\mathrm{JS}}^{\alpha}(\mu, \nu) = \alpha D(\mu \Vert m_\alpha) +
(1 - \alpha) D(\nu \Vert m_\alpha) \in [0, \infty]$. -/
noncomputable def alphaJensenShannonDiv (α : ℝ) (μ ν : Measure X) : ℝ≥0∞ :=
  ENNReal.ofReal α * klDiv μ (ENNReal.ofReal α • μ + ENNReal.ofReal (1 - α) • ν) +
    ENNReal.ofReal (1 - α) * klDiv ν (ENNReal.ofReal α • μ + ENNReal.ofReal (1 - α) • ν)

/-- Definitional unfolding of `alphaJensenShannonDiv`. -/
theorem alphaJensenShannonDiv_def (α : ℝ) (μ ν : Measure X) :
    alphaJensenShannonDiv α μ ν =
      ENNReal.ofReal α * klDiv μ (ENNReal.ofReal α • μ + ENNReal.ofReal (1 - α) • ν) +
        ENNReal.ofReal (1 - α) * klDiv ν (ENNReal.ofReal α • μ + ENNReal.ofReal (1 - α) • ν) := by
  rfl

private lemma ofReal_eq_coe_nnreal (a : ℝ≥0) (x : ℝ) (h : (a : ℝ) = x) :
    ENNReal.ofReal x = (a : ℝ≥0∞) := by rw [← h, ENNReal.ofReal_coe_nnreal]

private lemma nnreal_weights_add_eq_one {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    (⟨α, hα₀⟩ : ℝ≥0) + ⟨1 - α, sub_nonneg.2 hα₁⟩ = 1 := Nonneg.val_injective (add_sub_cancel α 1)

private lemma smul_add_smul_self_of_unit {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (μ : Measure X) :
    ENNReal.ofReal α • μ + ENNReal.ofReal (1 - α) • μ = μ := by
  rw [← add_smul, ← ENNReal.ofReal_add hα₀ (sub_nonneg.2 hα₁), add_sub_cancel,
    ENNReal.ofReal_one, one_smul]

/-- The skewed $\alpha$-Jensen–Shannon divergence from any `σ`-finite measure to itself is zero
for $\alpha \in [0, 1]$. -/
@[simp, grind =]
theorem alphaJensenShannonDiv_self (μ : Measure X) [SigmaFinite μ] {α : ℝ} (hα₀ : 0 ≤ α)
    (hα₁ : α ≤ 1) : alphaJensenShannonDiv α μ μ = 0 := by
  rw [alphaJensenShannonDiv_def, smul_add_smul_self_of_unit hα₀ hα₁ μ, klDiv_self,
    mul_zero, mul_zero, add_zero]

/-- Reflection symmetry: $D_{\mathrm{JS}}^{1 - \alpha}(\nu, \mu) =
D_{\mathrm{JS}}^{\alpha}(\mu, \nu)$. -/
theorem alphaJensenShannonDiv_symm (α : ℝ) (μ ν : Measure X) :
    alphaJensenShannonDiv (1 - α) ν μ = alphaJensenShannonDiv α μ ν := by
  rw [alphaJensenShannonDiv_def, alphaJensenShannonDiv_def, sub_sub_cancel,
    add_comm (ENNReal.ofReal (1 - α) • ν), add_comm]

/-- At $\alpha = 0$, skewed $\alpha$-Jensen–Shannon divergence vanishes whenever $\nu$ is
`σ`-finite. -/
@[simp, grind =]
theorem alphaJensenShannonDiv_zero (μ ν : Measure X) [SigmaFinite ν] :
    alphaJensenShannonDiv 0 μ ν = 0 := by simp [alphaJensenShannonDiv_def]

/-- At $\alpha = 1$, skewed $\alpha$-Jensen–Shannon divergence vanishes whenever $\mu$ is
`σ`-finite. -/
@[simp, grind =]
theorem alphaJensenShannonDiv_one (μ ν : Measure X) [SigmaFinite μ] :
    alphaJensenShannonDiv 1 μ ν = 0 := by
  simpa only [sub_zero, alphaJensenShannonDiv_zero] using alphaJensenShannonDiv_symm 0 ν μ

/-- At $\alpha = 1/2$, skewed $\alpha$-Jensen–Shannon divergence reduces to
`InformationTheory.jensenShannonDiv`. -/
theorem alphaJensenShannonDiv_half (μ ν : Measure X) :
    alphaJensenShannonDiv (1 / 2) μ ν = jensenShannonDiv μ ν := by
  have hhalf : ENNReal.ofReal (1 / 2) = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [show (1 / 2 : ℝ) = ((2⁻¹ : ℝ≥0) : ℝ) by norm_num, ENNReal.ofReal_coe_nnreal]
  rw [alphaJensenShannonDiv_def, jensenShannonDiv_def, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    hhalf]
  simp_rw [Measure.coe_nnreal_smul]

/-- Scaling homogeneity for finite measures: $D_{\mathrm{JS}}^{\alpha}(c \mu, c \nu) =
c \, D_{\mathrm{JS}}^{\alpha}(\mu, \nu)$ for $c \in \mathbb{R}_{\ge 0}$. -/
theorem alphaJensenShannonDiv_smul_same {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (α : ℝ) (c : ℝ≥0) :
    alphaJensenShannonDiv α (c • μ) (c • ν) = c * alphaJensenShannonDiv α μ ν := by
  let w₁ : ℝ≥0 := α.toNNReal; let w₂ : ℝ≥0 := (1 - α).toNNReal
  have hmix : (w₁ : ℝ≥0∞) • (c • μ) + (w₂ : ℝ≥0∞) • (c • ν) = c • (w₁ • μ + w₂ • ν) := by
    rw [Measure.coe_nnreal_smul, Measure.coe_nnreal_smul, smul_add,
      smul_comm w₁ c, smul_comm w₂ c]
  change (w₁ : ℝ≥0∞) * klDiv (c • μ) ((w₁ : ℝ≥0∞) • (c • μ) + (w₂ : ℝ≥0∞) • (c • ν)) +
      (w₂ : ℝ≥0∞) * klDiv (c • ν) ((w₁ : ℝ≥0∞) • (c • μ) + (w₂ : ℝ≥0∞) • (c • ν)) =
    c * ((w₁ : ℝ≥0∞) * klDiv μ ((w₁ : ℝ≥0∞) • μ + (w₂ : ℝ≥0∞) • ν) +
      (w₂ : ℝ≥0∞) * klDiv ν ((w₁ : ℝ≥0∞) • μ + (w₂ : ℝ≥0∞) • ν))
  rw [hmix, Measure.coe_nnreal_smul, Measure.coe_nnreal_smul, klDiv_smul_same, klDiv_smul_same]
  ring

/-- **Data-processing inequality for skewed $\alpha$-Jensen–Shannon divergence** along measurable
maps: $D_{\mathrm{JS}}^{\alpha}(g_\# \mu, g_\# \nu) \le D_{\mathrm{JS}}^{\alpha}(\mu, \nu)$ for
$\alpha \in [0, 1]$. -/
theorem alphaJensenShannonDiv_map_le {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {g : X → Y} (hg : Measurable g) :
    alphaJensenShannonDiv α (μ.map g) (ν.map g) ≤ alphaJensenShannonDiv α μ ν := by
  set a : ℝ≥0 := ⟨α, hα₀⟩; set b : ℝ≥0 := ⟨1 - α, sub_nonneg.2 hα₁⟩
  have hmix : a • μ.map g + b • ν.map g = (a • μ + b • ν).map g := by
    rw [Measure.map_add _ _ hg, Measure.map_smul _ hg.aemeasurable,
      Measure.map_smul _ hg.aemeasurable]
  rw [alphaJensenShannonDiv_def, alphaJensenShannonDiv_def, ofReal_eq_coe_nnreal a α rfl,
    ofReal_eq_coe_nnreal b (1 - α) rfl]
  simp_rw [Measure.coe_nnreal_smul]; rw [hmix]
  gcongr <;> exact klDiv_map_le _ _ hg

/-- **Data-processing inequality for skewed $\alpha$-Jensen–Shannon divergence** along a Markov
kernel: $D_{\mathrm{JS}}^{\alpha}(\kappa \circ_m \mu, \kappa \circ_m \nu) \le
D_{\mathrm{JS}}^{\alpha}(\mu, \nu)$ for $\alpha \in [0, 1]$. -/
theorem alphaJensenShannonDiv_comp_right_le {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {κ : Kernel X Y} [IsMarkovKernel κ] :
    alphaJensenShannonDiv α (κ ∘ₘ μ) (κ ∘ₘ ν) ≤ alphaJensenShannonDiv α μ ν := by
  set a : ℝ≥0 := ⟨α, hα₀⟩; set b : ℝ≥0 := ⟨1 - α, sub_nonneg.2 hα₁⟩
  have hmix : a • (κ ∘ₘ μ) + b • (κ ∘ₘ ν) = κ ∘ₘ (a • μ + b • ν) := by
    rw [Measure.comp_add, ← Measure.coe_nnreal_smul a μ, ← Measure.coe_nnreal_smul b ν,
      Measure.comp_smul, Measure.comp_smul, Measure.coe_nnreal_smul, Measure.coe_nnreal_smul]
  rw [alphaJensenShannonDiv_def, alphaJensenShannonDiv_def, ofReal_eq_coe_nnreal a α rfl,
    ofReal_eq_coe_nnreal b (1 - α) rfl]
  simp_rw [Measure.coe_nnreal_smul]; rw [hmix]
  gcongr <;> exact klDiv_comp_right_le _ _ κ

/-- **Joint convexity of skewed $\alpha$-Jensen–Shannon divergence**: for finite measures
$\mu_1, \mu_2, \nu_1, \nu_2$, parameter $\alpha \in [0, 1]$, and $a, b \in \mathbb{R}_{\ge 0}$
with $a + b = 1$, $D_{\mathrm{JS}}^{\alpha}(a \mu_1 + b \mu_2, a \nu_1 + b \nu_2) \le
a \, D_{\mathrm{JS}}^{\alpha}(\mu_1, \nu_1) + b \, D_{\mathrm{JS}}^{\alpha}(\mu_2, \nu_2)$. -/
theorem alphaJensenShannonDiv_smul_add_smul_le_add {μ₁ μ₂ ν₁ ν₂ : Measure X}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {a b : ℝ≥0} (hab : a + b = 1) :
    alphaJensenShannonDiv α (a • μ₁ + b • μ₂) (a • ν₁ + b • ν₂) ≤
      a * alphaJensenShannonDiv α μ₁ ν₁ + b * alphaJensenShannonDiv α μ₂ ν₂ := by
  set w₁ : ℝ≥0 := ⟨α, hα₀⟩; set w₂ : ℝ≥0 := ⟨1 - α, sub_nonneg.2 hα₁⟩
  set m₁ : Measure X := w₁ • μ₁ + w₂ • ν₁; set m₂ : Measure X := w₁ • μ₂ + w₂ • ν₂
  have hmix : w₁ • (a • μ₁ + b • μ₂) + w₂ • (a • ν₁ + b • ν₂) = a • m₁ + b • m₂ := by
    simp only [m₁, m₂, smul_add, smul_comm w₁ a, smul_comm w₁ b, smul_comm w₂ a, smul_comm w₂ b]
    ac_rfl
  rw [alphaJensenShannonDiv_def, alphaJensenShannonDiv_def, alphaJensenShannonDiv_def,
    ofReal_eq_coe_nnreal w₁ α rfl, ofReal_eq_coe_nnreal w₂ (1 - α) rfl]
  simp only [Measure.coe_nnreal_smul]; rw [hmix]
  refine (add_le_add (mul_le_mul_right (klDiv_smul_add_smul_le_add hab) _)
    (mul_le_mul_right (klDiv_smul_add_smul_le_add hab) _)).trans_eq (by ring)

/-- **Finite-mixture joint convexity of skewed $\alpha$-Jensen–Shannon divergence**. -/
theorem alphaJensenShannonDiv_finset_sum_le {s : Finset ι} {w : ι → ℝ≥0} (hw : ∑ i ∈ s, w i = 1)
    {μ ν : ι → Measure X} [∀ i, IsFiniteMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)]
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    alphaJensenShannonDiv α (∑ i ∈ s, w i • μ i) (∑ i ∈ s, w i • ν i) ≤
      ∑ i ∈ s, w i * alphaJensenShannonDiv α (μ i) (ν i) := by
  set w₁ : ℝ≥0 := ⟨α, hα₀⟩
  set w₂ : ℝ≥0 := ⟨1 - α, sub_nonneg.2 hα₁⟩
  let m : ι → Measure X := fun i ↦ w₁ • μ i + w₂ • ν i
  have hmix : w₁ • (∑ i ∈ s, w i • μ i) + w₂ • (∑ i ∈ s, w i • ν i) = ∑ i ∈ s, w i • m i := by
    simp only [m, Finset.smul_sum, ← Finset.sum_add_distrib, smul_add]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_comm w₁ (w i), smul_comm w₂ (w i)]
  rw [alphaJensenShannonDiv_def, ofReal_eq_coe_nnreal w₁ α rfl,
    ofReal_eq_coe_nnreal w₂ (1 - α) rfl]
  simp only [Measure.coe_nnreal_smul]
  rw [hmix]
  refine (add_le_add (mul_le_mul_right (klDiv_finset_sum_le hw) _)
    (mul_le_mul_right (klDiv_finset_sum_le hw) _)).trans_eq ?_
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, alphaJensenShannonDiv_def,
    ofReal_eq_coe_nnreal w₁ α rfl, ofReal_eq_coe_nnreal w₂ (1 - α) rfl,
    Measure.coe_nnreal_smul, m]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma klFun_le_max_one_of_le_inv {a u : ℝ} (ha : 0 < a) (hu₀ : 0 ≤ u) (hua : u ≤ a⁻¹) :
    klFun u ≤ max 1 (klFun a⁻¹) := by
  set t : ℝ := a * u
  have ht₀ : 0 ≤ t := mul_nonneg ha.le hu₀
  have ht₁ : t ≤ 1 := (mul_le_mul_of_nonneg_left hua ha.le).trans_eq (mul_inv_cancel₀ ha.ne')
  have hcvx := convexOn_klFun.2 (le_refl (0 : ℝ)) (inv_nonneg.2 ha.le)
    (sub_nonneg.2 ht₁) ht₀ (by ring)
  have hcomb : (1 - t) * 0 + t * a⁻¹ = u := by
    dsimp [t]; rw [mul_zero, zero_add, mul_right_comm, mul_inv_cancel₀ ha.ne', one_mul]
  simp only [smul_eq_mul] at hcvx; rw [hcomb, klFun_zero] at hcvx
  set M : ℝ := max 1 (klFun a⁻¹)
  exact hcvx.trans ((add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.2 ht₁))
    (mul_le_mul_of_nonneg_left (le_max_right _ _) ht₀)).trans_eq (by ring))

private lemma ac_smul_add_left {μ ν : Measure X} {a : ℝ≥0} (ha : a ≠ 0) (b : ℝ≥0) :
    μ ≪ a • μ + b • ν :=
  (Measure.absolutelyContinuous_smul (ENNReal.coe_ne_zero.2 ha)).trans
    (Measure.absolutelyContinuous_of_le fun s ↦ by
      rw [add_apply, Measure.coe_nnreal_smul]; exact le_self_add)

private lemma klDiv_smul_add_le_mul_univ {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a b : ℝ≥0} (ha : a ≠ 0) : klDiv μ (a • μ + b • ν) ≤
      ENNReal.ofReal (max 1 (klFun (a : ℝ)⁻¹)) * (a • μ + b • ν) Set.univ := by
  set m : Measure X := a • μ + b • ν
  have hle_m : a • μ ≤ m := fun s ↦ by rw [add_apply]; exact le_self_add
  have ha_pos : 0 < (a : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ha)
  have h_ae : ∀ᵐ x ∂m, ENNReal.ofReal (klFun (μ.rnDeriv m x).toReal) ≤
      ENNReal.ofReal (max 1 (klFun (a : ℝ)⁻¹)) := by
    filter_upwards [Measure.rnDeriv_le_one_of_le hle_m, Measure.rnDeriv_smul_left μ m a]
      with x hx hsmul
    have hmul_le : (a : ℝ≥0∞) * μ.rnDeriv m x ≤ 1 := by
      rw [← smul_eq_mul, ← ENNReal.smul_def, ← Pi.smul_apply, ← hsmul]; exact hx
    have hrn_le : μ.rnDeriv m x ≤ ((a⁻¹ : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.coe_inv ha]
      exact ((ENNReal.mul_le_iff_le_inv (ENNReal.coe_ne_zero.2 ha) ENNReal.coe_ne_top).1
        hmul_le).trans_eq (mul_one _)
    exact ENNReal.ofReal_le_ofReal (klFun_le_max_one_of_le_inv ha_pos ENNReal.toReal_nonneg
      (by simpa [NNReal.coe_inv] using ENNReal.toReal_mono ENNReal.coe_ne_top hrn_le))
  rw [klDiv_eq_lintegral_klFun_of_ac (ac_smul_add_left ha b)]
  exact (lintegral_mono_ae h_ae).trans_eq (lintegral_const _)

private lemma nnreal_smul_add_univ_eq {μ ν : Measure X} (hmass : μ Set.univ = ν Set.univ)
    {a b : ℝ≥0} (hab : a + b = 1) : (a • μ + b • ν) Set.univ = μ Set.univ := by
  rw [add_apply, ← Measure.coe_nnreal_smul a μ, ← Measure.coe_nnreal_smul b ν,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← hmass, ← add_mul,
    ← ENNReal.coe_add, hab, ENNReal.coe_one, one_mul]

/-- **Finiteness of skewed $\alpha$-Jensen–Shannon divergence** for equal-mass finite measures and
interior parameter $\alpha \in (0, 1)$: $D_{\mathrm{JS}}^{\alpha}(\mu, \nu) \ne \infty$. -/
theorem alphaJensenShannonDiv_ne_top {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ Set.univ = ν Set.univ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    alphaJensenShannonDiv α μ ν ≠ ∞ := by
  set a : ℝ≥0 := ⟨α, hα₀.le⟩; set b : ℝ≥0 := ⟨1 - α, sub_nonneg.2 hα₁.le⟩
  have ha : a ≠ 0 := NNReal.coe_ne_zero.1 hα₀.ne'
  have hb : b ≠ 0 := NNReal.coe_ne_zero.1 (sub_pos.2 hα₁).ne'
  have hm_univ : (a • μ + b • ν) Set.univ = μ Set.univ :=
    nnreal_smul_add_univ_eq hmass (nnreal_weights_add_eq_one hα₀.le hα₁.le)
  have hkl₁ : klDiv μ (a • μ + b • ν) ≠ ∞ := by
    have hle := klDiv_smul_add_le_mul_univ (μ := μ) (ν := ν) (b := b) ha; rw [hm_univ] at hle
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)) hle
  have hkl₂ : klDiv ν (a • μ + b • ν) ≠ ∞ := by
    have hle := klDiv_smul_add_le_mul_univ (μ := ν) (ν := μ) (b := a) hb
    rw [add_comm (b • ν) (a • μ), hm_univ] at hle
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top μ _)) hle
  rw [alphaJensenShannonDiv_def, ofReal_eq_coe_nnreal a α rfl,
    ofReal_eq_coe_nnreal b (1 - α) rfl, Measure.coe_nnreal_smul, Measure.coe_nnreal_smul]
  exact ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top hkl₁, ENNReal.mul_ne_top ENNReal.coe_ne_top hkl₂⟩

/-- Strict finiteness $D_{\mathrm{JS}}^{\alpha}(\mu, \nu) < \infty$ for equal-mass finite measures
and $\alpha \in (0, 1)$. -/
theorem alphaJensenShannonDiv_lt_top {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmass : μ Set.univ = ν Set.univ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    alphaJensenShannonDiv α μ ν < ∞ := (alphaJensenShannonDiv_ne_top hmass hα₀ hα₁).lt_top

/-- **Gibbs' identity characterization for skewed $\alpha$-Jensen–Shannon divergence**: for finite
measures $\mu$ and $\nu$ and $\alpha \in (0, 1)$,
$D_{\mathrm{JS}}^{\alpha}(\mu, \nu) = 0 \iff \mu = \nu$. -/
@[simp, grind =]
theorem alphaJensenShannonDiv_eq_zero_iff {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    alphaJensenShannonDiv α μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ alphaJensenShannonDiv_self μ hα₀.le hα₁.le⟩
  set a : ℝ≥0 := ⟨α, hα₀.le⟩; set b : ℝ≥0 := ⟨1 - α, sub_nonneg.2 hα₁.le⟩
  have ha : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (NNReal.coe_ne_zero.1 hα₀.ne')
  have hb : (b : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 (NNReal.coe_ne_zero.1 (sub_pos.2 hα₁).ne')
  rw [alphaJensenShannonDiv_def, ofReal_eq_coe_nnreal a α rfl,
    ofReal_eq_coe_nnreal b (1 - α) rfl, Measure.coe_nnreal_smul, Measure.coe_nnreal_smul,
    add_eq_zero, mul_eq_zero, mul_eq_zero, or_iff_right ha, or_iff_right hb,
    klDiv_eq_zero_iff, klDiv_eq_zero_iff] at h
  exact h.1.trans h.2.symm

private lemma klFun_skew_mix_add_klFun {α r : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hr : 0 ≤ r) :
    α * ((α * r + (1 - α)) * klFun (r / (α * r + (1 - α)))) +
      (1 - α) * ((α * r + (1 - α)) * klFun (1 / (α * r + (1 - α)))) +
      klFun (α * r + (1 - α)) = α * klFun r := by
  set g : ℝ := α * r + (1 - α)
  have hg : 0 < g := add_pos_of_nonneg_of_pos (mul_nonneg hα₀.le hr) (sub_pos.2 hα₁)
  rcases hr.eq_or_lt with rfl | hr_pos
  · have hg0 : g = 1 - α := by simp [g]
    rw [zero_div, klFun_zero, mul_one, hg0, klFun_apply, klFun_apply, one_div, Real.log_inv]
    have h1 : 1 - α ≠ 0 := (sub_pos.2 hα₁).ne'; field_simp [h1]; ring
  · rw [klFun_apply, klFun_apply, klFun_apply, klFun_apply, Real.log_div hr_pos.ne' hg.ne',
      one_div, Real.log_inv]
    field_simp [hg.ne']; ring

private lemma smul_add_eq_withDensity {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμν : μ ≪ ν) (a b : ℝ≥0) :
    a • μ + b • ν = ν.withDensity ((a : ℝ≥0∞) • μ.rnDeriv ν + fun _ ↦ (b : ℝ≥0∞)) := by
  symm
  rw [withDensity_add_right _ measurable_const, withDensity_smul _ (μ.measurable_rnDeriv ν),
    Measure.withDensity_rnDeriv_eq μ ν hμν, withDensity_const,
    Measure.coe_nnreal_smul, Measure.coe_nnreal_smul]

/-- **Bregman compensation identity for skewed $\alpha$-Jensen–Shannon divergence**: for finite
measures $\mu, \nu$ and $\alpha \in [0, 1]$,
$D_{\mathrm{JS}}^{\alpha}(\mu, \nu) + D(\alpha\mu + (1 - \alpha)\nu \Vert \nu) =
\alpha D(\mu \Vert \nu)$. -/
theorem alphaJensenShannonDiv_add_klDiv_mix_right {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    alphaJensenShannonDiv α μ ν + klDiv (ENNReal.ofReal α • μ + ENNReal.ofReal (1 - α) • ν) ν =
      ENNReal.ofReal α * klDiv μ ν := by
  rcases hα₀.eq_or_lt with rfl | hα₀; · simp
  rcases hα₁.eq_or_lt with rfl | hα₁; · simp
  set a : ℝ≥0 := ⟨α, hα₀.le⟩; set b : ℝ≥0 := ⟨1 - α, sub_nonneg.2 hα₁.le⟩
  have ha : a ≠ 0 := NNReal.coe_ne_zero.1 hα₀.ne'
  have hb : b ≠ 0 := NNReal.coe_ne_zero.1 (sub_pos.2 hα₁).ne'
  set m : Measure X := a • μ + b • ν
  have hm_def : ENNReal.ofReal α • μ + ENNReal.ofReal (1 - α) • ν = m := by
    rw [ofReal_eq_coe_nnreal a α rfl, ofReal_eq_coe_nnreal b (1 - α) rfl,
      Measure.coe_nnreal_smul, Measure.coe_nnreal_smul]
  have hμm : μ ≪ m := ac_smul_add_left ha b
  by_cases hμν : μ ≪ ν
  · set f : X → ℝ≥0∞ := (a : ℝ≥0∞) • μ.rnDeriv ν + fun _ ↦ (b : ℝ≥0∞)
    have hf_meas : Measurable f := ((μ.measurable_rnDeriv ν).const_smul _).add measurable_const
    have hm_eq : m = ν.withDensity f := smul_add_eq_withDensity hμν a b
    have hf_ne0 : ∀ᵐ x ∂ν, f x ≠ 0 := ae_of_all _ fun _ ↦
      ne_of_gt (lt_of_lt_of_le (ENNReal.coe_pos.2 (pos_iff_ne_zero.2 hb)) le_add_self)
    have hf_lt : ∀ᵐ x ∂ν, f x < ∞ := (μ.rnDeriv_lt_top ν).mono fun _ hx ↦
      ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.coe_lt_top hx, ENNReal.coe_lt_top⟩
    have hνm : ν ≪ m :=
      show ν ≪ a • μ + b • ν from add_comm (b • ν) (a • μ) ▸ ac_smul_add_left hb a
    have hmν : m ≪ ν := hm_eq ▸ withDensity_absolutelyContinuous ν f
    rw [alphaJensenShannonDiv_def, hm_def, klDiv_eq_lintegral_klFun_of_ac hμm,
      klDiv_eq_lintegral_klFun_of_ac hνm, klDiv_eq_lintegral_klFun_of_ac hmν,
      klDiv_eq_lintegral_klFun_of_ac hμν]
    conv_lhs => arg 1; rw [hm_eq, lintegral_withDensity_eq_lintegral_mul_non_measurable ν hf_meas
      hf_lt, lintegral_withDensity_eq_lintegral_mul_non_measurable ν hf_meas hf_lt, ← hm_eq]
    rw [← lintegral_const_mul _ (by fun_prop), ← lintegral_const_mul _ (by fun_prop),
      ← lintegral_add_left (by fun_prop), ← lintegral_add_left (by fun_prop),
      ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr_ae ?_
    filter_upwards [μ.rnDeriv_lt_top ν, hm_eq ▸ Measure.rnDeriv_withDensity_right μ ν
        hf_meas.aemeasurable hf_ne0 (hf_lt.mono fun _ h ↦ h.ne),
      hm_eq ▸ Measure.rnDeriv_withDensity_right ν ν hf_meas.aemeasurable hf_ne0
        (hf_lt.mono fun _ h ↦ h.ne),
      ν.rnDeriv_self, hm_eq ▸ Measure.rnDeriv_withDensity ν hf_meas] with x hμx h1 h2 hνx h3
    set r : ℝ := (μ.rnDeriv ν x).toReal; have hr : 0 ≤ r := ENNReal.toReal_nonneg
    set g : ℝ := α * r + (1 - α)
    have hg : 0 < g := add_pos_of_nonneg_of_pos (mul_nonneg hα₀.le hr) (sub_pos.2 hα₁)
    have hfx : f x = ENNReal.ofReal g := by
      simp only [f, g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [← ofReal_eq_coe_nnreal a α rfl, ← ofReal_eq_coe_nnreal b (1 - α) rfl,
        ← ENNReal.ofReal_toReal hμx.ne, ← ENNReal.ofReal_mul hα₀.le,
        ← ENNReal.ofReal_add (mul_nonneg hα₀.le hr) (sub_nonneg.2 hα₁.le)]
    have h1' : (μ.rnDeriv m x).toReal = r / g := by
      rw [h1, hfx, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal hg.le,
        inv_mul_eq_div]
    have h2' : (ν.rnDeriv m x).toReal = 1 / g := by
      rw [h2, hνx, mul_one, hfx, ENNReal.toReal_inv, ENNReal.toReal_ofReal hg.le, one_div]
    have h3' : (m.rnDeriv ν x).toReal = g := by rw [h3, hfx, ENNReal.toReal_ofReal hg.le]
    simp only [Pi.mul_apply, h1', h2', h3', hfx]
    have hk1 : 0 ≤ klFun (r / g) := klFun_nonneg (div_nonneg hr hg.le)
    have hk2 : 0 ≤ klFun (1 / g) := klFun_nonneg (div_nonneg zero_le_one hg.le)
    rw [← ENNReal.ofReal_mul hg.le, ← ENNReal.ofReal_mul hα₀.le,
      ← ENNReal.ofReal_mul hg.le, ← ENNReal.ofReal_mul (sub_nonneg.2 hα₁.le),
      ← ENNReal.ofReal_add (mul_nonneg hα₀.le (mul_nonneg hg.le hk1))
        (mul_nonneg (sub_nonneg.2 hα₁.le) (mul_nonneg hg.le hk2)),
      ← ENNReal.ofReal_add (add_nonneg (mul_nonneg hα₀.le (mul_nonneg hg.le hk1))
        (mul_nonneg (sub_nonneg.2 hα₁.le) (mul_nonneg hg.le hk2))) (klFun_nonneg hg.le),
      ← ENNReal.ofReal_mul hα₀.le]
    exact congrArg ENNReal.ofReal (klFun_skew_mix_add_klFun hα₀ hα₁ hr)
  · have hmν : ¬ m ≪ ν := fun hm ↦ hμν (hμm.trans hm)
    rw [hm_def, klDiv_of_not_ac hmν, klDiv_of_not_ac hμν, add_top,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hα₀).ne']

/-- **Kullback–Leibler upper bound for skewed $\alpha$-Jensen–Shannon divergence**: for finite
measures $\mu, \nu$ and $\alpha \in [0, 1]$,
$D_{\mathrm{JS}}^{\alpha}(\mu, \nu) \le \alpha D(\mu \Vert \nu)$. -/
theorem alphaJensenShannonDiv_le_mul_klDiv {μ ν : Measure X} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    alphaJensenShannonDiv α μ ν ≤ ENNReal.ofReal α * klDiv μ ν := by
  rw [← alphaJensenShannonDiv_add_klDiv_mix_right hα₀ hα₁]; exact le_self_add

/-- **Small-skewness endpoint limit of skewed $\alpha$-Jensen–Shannon divergence**: for finite
measures $\mu, \nu$ with $D(\mu \Vert \nu) < \infty$,
$\lim_{\alpha \to 0^+} \alpha^{-1} D_{\mathrm{JS}}^{\alpha}(\mu, \nu) = D(\mu \Vert \nu)$. -/
theorem tendsto_toReal_alphaJensenShannonDiv_div_nhdsGT_zero {μ ν : Measure X}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hkl : klDiv μ ν ≠ ∞) :
    Filter.Tendsto (fun α : ℝ ↦ (alphaJensenShannonDiv α μ ν).toReal / α)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (klDiv μ ν).toReal) := by
  obtain ⟨hμν, hllr⟩ := klDiv_ne_top_iff.1 hkl
  have hint : Integrable (fun x ↦ klFun (μ.rnDeriv ν x).toReal) ν :=
    (integrable_klFun_rnDeriv_iff hμν).2 hllr
  let r : X → ℝ := fun x ↦ (μ.rnDeriv ν x).toReal
  have hr_meas : Measurable r := (μ.measurable_rnDeriv ν).ennreal_toReal
  have hIoo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    mem_nhdsWithin.2 ⟨Set.Iio 1, isOpen_Iio, zero_lt_one, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
  have hrem : Filter.Tendsto (fun α : ℝ ↦ ∫ x, klFun (α * r x + (1 - α)) / α ∂ν)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine (tendsto_integral_filter_of_dominated_convergence
      (F := fun α x ↦ klFun (α * r x + (1 - α)) / α) (f := fun _ ↦ 0) (fun x ↦ klFun (r x))
      (Filter.Eventually.mono hIoo fun α _ ↦
        ((measurable_klFun.comp ((hr_meas.const_mul α).add_const (1 - α))).div_const
          α).aestronglyMeasurable)
      (Filter.Eventually.mono hIoo fun α hα ↦ ae_of_all _ fun x ↦ ?_) hint
      (ae_of_all _ fun x ↦ ?_)).trans_eq (congrArg nhds (MeasureTheory.integral_zero X ℝ))
    · have hg₀ : 0 ≤ α * r x + (1 - α) :=
        add_nonneg (mul_nonneg hα.1.le ENNReal.toReal_nonneg) (sub_nonneg.2 hα.2.le)
      rw [Real.norm_of_nonneg (div_nonneg (klFun_nonneg hg₀) hα.1.le), div_le_iff₀ hα.1]
      have hcvx := convexOn_klFun.2 (ENNReal.toReal_nonneg : 0 ≤ r x) zero_le_one hα.1.le
        (sub_nonneg.2 hα.2.le) (add_sub_cancel α 1)
      simpa only [smul_eq_mul, mul_one, klFun_one, mul_zero, add_zero, mul_comm (klFun (r x)) α]
        using hcvx
    · have h1 : HasDerivAt (fun α : ℝ ↦ 1 + α * (r x - 1)) (r x - 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (r x - 1)).const_add 1
      have h2 : HasDerivAt klFun 0 (1 + 0 * (r x - 1)) := by
        simpa [Real.log_one] using hasDerivAt_klFun (x := 1) one_ne_zero
      have hhd := (h2.comp (0 : ℝ) h1).tendsto_slope_zero_right; rw [zero_mul] at hhd
      exact hhd.congr fun α ↦ by simp [Function.comp_apply, klFun_one, div_eq_inv_mul,
        show α * r x + (1 - α) = 1 + α * (r x - 1) by ring]
  refine (show Filter.Tendsto (fun α : ℝ ↦ (klDiv μ ν).toReal -
      ∫ x, klFun (α * r x + (1 - α)) / α ∂ν) (nhdsWithin 0 (Set.Ioi 0)) (nhds (klDiv μ ν).toReal)
    by simpa only [sub_zero] using tendsto_const_nhds.sub hrem).congr'
      (Filter.Eventually.mono hIoo fun α hα ↦ ?_)
  set a : ℝ≥0 := ⟨α, hα.1.le⟩; set b : ℝ≥0 := ⟨1 - α, sub_nonneg.2 hα.2.le⟩
  set m : Measure X := a • μ + b • ν
  set f : X → ℝ≥0∞ := (a : ℝ≥0∞) • μ.rnDeriv ν + fun _ ↦ (b : ℝ≥0∞)
  have hf_meas : Measurable f := ((μ.measurable_rnDeriv ν).const_smul _).add measurable_const
  have hm_def : ENNReal.ofReal α • μ + ENNReal.ofReal (1 - α) • ν = m := by
    rw [ofReal_eq_coe_nnreal a α rfl, ofReal_eq_coe_nnreal b (1 - α) rfl,
      Measure.coe_nnreal_smul, Measure.coe_nnreal_smul]
  have hm_eq : m = ν.withDensity f := smul_add_eq_withDensity hμν a b
  have hmν : m ≪ ν := hm_eq ▸ withDensity_absolutelyContinuous ν f
  have hsum := alphaJensenShannonDiv_add_klDiv_mix_right (μ := μ) (ν := ν) hα.1.le hα.2.le
  obtain ⟨hjs_ne, hmix_ne⟩ := ENNReal.add_ne_top.1
    (hsum.symm ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top hkl)
  have htoReal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add hjs_ne hmix_ne, ENNReal.toReal_mul, ENNReal.toReal_ofReal hα.1.le,
    hm_def, toReal_klDiv_eq_integral_klFun hmν] at htoReal
  have hint_eq : ∫ x, klFun (m.rnDeriv ν x).toReal ∂ν = ∫ x, klFun (α * r x + (1 - α)) ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [hm_eq ▸ Measure.rnDeriv_withDensity ν hf_meas, μ.rnDeriv_lt_top ν]
      with x hx hμ
    have hfx : (f x).toReal = α * r x + (1 - α) := by
      simp only [f, r, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hμ.ne) ENNReal.coe_ne_top,
        ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
      rfl
    rw [hx, hfx]
  rw [hint_eq] at htoReal; symm
  rw [integral_div, div_eq_iff hα.1.ne', sub_mul, div_mul_cancel₀ _ hα.1.ne']; linarith

end AlphaJensenShannonDiv

/-! ### Conditional skewed α-Jensen–Shannon divergence and chain rule -/

section CondAlphaJensenShannonDiv

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The **conditional skewed $\alpha$-Jensen–Shannon divergence** between two kernels
$\kappa, \eta : \mathcal{X} \leadsto \mathcal{Y}$ given $\mu$ on $\mathcal{X}$:
$D_{\mathrm{JS}}^{\alpha}(\kappa \Vert \eta \mid \mu) =
\int_{\mathcal{X}}^- D_{\mathrm{JS}}^{\alpha}(\kappa(x), \eta(x))\,d\mu(x) \in [0, \infty]$. -/
noncomputable def condAlphaJensenShannonDiv (α : ℝ) (κ η : Kernel X Y) (μ : Measure X) : ℝ≥0∞ :=
  ∫⁻ x, alphaJensenShannonDiv α (κ x) (η x) ∂μ

/-- Definitional unfolding of `condAlphaJensenShannonDiv`. -/
theorem condAlphaJensenShannonDiv_def (α : ℝ) (κ η : Kernel X Y) (μ : Measure X) :
    condAlphaJensenShannonDiv α κ η μ = ∫⁻ x, alphaJensenShannonDiv α (κ x) (η x) ∂μ := by rfl

/-- Conditional skewed $\alpha$-Jensen–Shannon divergence of a Markov kernel with itself vanishes
for $\alpha \in [0, 1]$. -/
@[simp, grind =]
theorem condAlphaJensenShannonDiv_self (α : ℝ) (κ : Kernel X Y) (μ : Measure X)
    [IsMarkovKernel κ] (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    condAlphaJensenShannonDiv α κ κ μ = 0 := by
  simp [condAlphaJensenShannonDiv_def, alphaJensenShannonDiv_self _ hα₀ hα₁]

/-- Reflection symmetry: $D_{\mathrm{JS}}^{1 - \alpha}(\eta \Vert \kappa \mid \mu) =
D_{\mathrm{JS}}^{\alpha}(\kappa \Vert \eta \mid \mu)$. -/
theorem condAlphaJensenShannonDiv_symm (α : ℝ) (κ η : Kernel X Y) (μ : Measure X) :
    condAlphaJensenShannonDiv (1 - α) η κ μ = condAlphaJensenShannonDiv α κ η μ := by
  simp only [condAlphaJensenShannonDiv_def, alphaJensenShannonDiv_symm]

private lemma measurable_smul_kernel (c : ℝ≥0∞) (κ : Kernel X Y) :
    Measurable fun x ↦ c • κ x :=
  Measure.measurable_of_measurable_coe _ fun _ hs ↦ by
    simp only [smul_apply, smul_eq_mul]; exact (κ.measurable_coe hs).const_mul c

private noncomputable def mixKernel (α : ℝ) (κ η : Kernel X Y) : Kernel X Y where
  toFun x := ENNReal.ofReal α • κ x + ENNReal.ofReal (1 - α) • η x
  measurable' := (measurable_smul_kernel _ κ).add (measurable_smul_kernel _ η)

private lemma mixKernel_apply (α : ℝ) (κ η : Kernel X Y) (x : X) :
    mixKernel α κ η x = ENNReal.ofReal α • κ x + ENNReal.ofReal (1 - α) • η x := rfl

private instance isFiniteKernel_mixKernel (α : ℝ) (κ η : Kernel X Y)
    [IsFiniteKernel κ] [IsFiniteKernel η] : IsFiniteKernel (mixKernel α κ η) := by
  refine ⟨⟨ENNReal.ofReal α * κ.bound + ENNReal.ofReal (1 - α) * η.bound,
    ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top κ.bound_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top η.bound_lt_top⟩, fun x ↦ ?_⟩⟩
  rw [mixKernel_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  exact add_le_add (mul_le_mul_right (κ.measure_le_bound x Set.univ) _)
    (mul_le_mul_right (η.measure_le_bound x Set.univ) _)

/-- Measurability of $x \mapsto D_{\mathrm{JS}}^{\alpha}(\kappa(x), \eta(x))$ for finite kernels
when $\mathcal{X}$ is countable or $\Sigma_{\mathcal{Y}}$ is countably generated. -/
@[fun_prop]
theorem measurable_alphaJensenShannonDiv (κ η : Kernel X Y) [IsFiniteKernel κ] [IsFiniteKernel η]
    [MeasurableSpace.CountableOrCountablyGenerated X Y] (α : ℝ) :
    Measurable fun x ↦ alphaJensenShannonDiv α (κ x) (η x) := by
  let ξ := mixKernel α κ η
  simp_rw [alphaJensenShannonDiv_def, ← mixKernel_apply α κ η]
  exact ((Kernel.measurable_klDiv κ ξ).const_mul _).add
    ((Kernel.measurable_klDiv η ξ).const_mul _)

/-- For Markov kernels into a countably generated space, conditional skewed
$\alpha$-Jensen–Shannon divergence vanishes for $\alpha \in (0, 1)$ iff $\kappa = \eta$
$\mu$-almost everywhere. -/
theorem condAlphaJensenShannonDiv_eq_zero_iff {μ : Measure X}
    {κ η : Kernel X Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    [MeasurableSpace.CountableOrCountablyGenerated X Y] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    condAlphaJensenShannonDiv α κ η μ = 0 ↔ ∀ᵐ x ∂μ, κ x = η x := by
  rw [condAlphaJensenShannonDiv_def,
    lintegral_eq_zero_iff (measurable_alphaJensenShannonDiv κ η α)]
  simp only [Filter.EventuallyEq, Pi.zero_apply, alphaJensenShannonDiv_eq_zero_iff hα₀ hα₁]

private noncomputable def probJSBound (α : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal α * ENNReal.ofReal (max 1 (klFun α⁻¹)) +
    ENNReal.ofReal (1 - α) * ENNReal.ofReal (max 1 (klFun (1 - α)⁻¹))

private lemma probJSBound_ne_top (α : ℝ) : probJSBound α ≠ ∞ :=
  ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩

private lemma alphaJensenShannonDiv_le_of_prob {P Q : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    alphaJensenShannonDiv α P Q ≤ probJSBound α := by
  set a : ℝ≥0 := ⟨α, hα₀.le⟩; set b : ℝ≥0 := ⟨1 - α, sub_nonneg.2 hα₁.le⟩
  have ha : a ≠ 0 := NNReal.coe_ne_zero.1 hα₀.ne'
  have hb : b ≠ 0 := NNReal.coe_ne_zero.1 (sub_pos.2 hα₁).ne'
  have hab := nnreal_weights_add_eq_one hα₀.le hα₁.le
  have hm_univ : (a • P + b • Q) Set.univ = 1 :=
    (nnreal_smul_add_univ_eq (by simp) hab).trans measure_univ
  have hkl₁ : klDiv P (a • P + b • Q) ≤ ENNReal.ofReal (max 1 (klFun α⁻¹)) := by
    have h := klDiv_smul_add_le_mul_univ (μ := P) (ν := Q) (b := b) ha
    rwa [hm_univ, mul_one] at h
  have hkl₂ : klDiv Q (a • P + b • Q) ≤ ENNReal.ofReal (max 1 (klFun (1 - α)⁻¹)) := by
    have h := klDiv_smul_add_le_mul_univ (μ := Q) (ν := P) (b := a) hb
    rwa [add_comm (b • Q) (a • P), hm_univ, mul_one] at h
  rw [alphaJensenShannonDiv_def, probJSBound, ofReal_eq_coe_nnreal a α rfl,
    ofReal_eq_coe_nnreal b (1 - α) rfl, Measure.coe_nnreal_smul, Measure.coe_nnreal_smul,
    ← ofReal_eq_coe_nnreal a α rfl, ← ofReal_eq_coe_nnreal b (1 - α) rfl]
  gcongr

/-- **Finiteness of conditional skewed $\alpha$-Jensen–Shannon divergence** for a finite input
measure, Markov kernels, and $\alpha \in (0, 1)$. -/
theorem condAlphaJensenShannonDiv_ne_top {μ : Measure X} [IsFiniteMeasure μ]
    {κ η : Kernel X Y} [IsMarkovKernel κ] [IsMarkovKernel η] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    condAlphaJensenShannonDiv α κ η μ ≠ ∞ := by
  refine ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (probJSBound_ne_top α) (measure_ne_top μ Set.univ)) ?_
  rw [condAlphaJensenShannonDiv_def, ← lintegral_const]
  exact lintegral_mono fun _ ↦ alphaJensenShannonDiv_le_of_prob hα₀ hα₁

/-- Strict finiteness of conditional skewed $\alpha$-Jensen–Shannon divergence. -/
theorem condAlphaJensenShannonDiv_lt_top {μ : Measure X} [IsFiniteMeasure μ]
    {κ η : Kernel X Y} [IsMarkovKernel κ] [IsMarkovKernel η] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    condAlphaJensenShannonDiv α κ η μ < ∞ :=
  (condAlphaJensenShannonDiv_ne_top hα₀ hα₁).lt_top

/-- Bochner integrability of
$x \mapsto (D_{\mathrm{JS}}^{\alpha}(\kappa(x), \eta(x))).\mathrm{toReal}$ for a finite input
measure, Markov kernels, and $\alpha \in (0, 1)$. -/
theorem integrable_toReal_alphaJensenShannonDiv {μ : Measure X} [IsFiniteMeasure μ]
    {κ η : Kernel X Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    [MeasurableSpace.CountableOrCountablyGenerated X Y] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Integrable (fun x ↦ (alphaJensenShannonDiv α (κ x) (η x)).toReal) μ := by
  refine Integrable.of_bound
    (measurable_alphaJensenShannonDiv κ η α).ennreal_toReal.aestronglyMeasurable
    (probJSBound α).toReal (ae_of_all _ fun _ ↦ ?_)
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono (probJSBound_ne_top α) (alphaJensenShannonDiv_le_of_prob hα₀ hα₁)

/-- Real-valued Bochner integral representation of conditional skewed $\alpha$-Jensen–Shannon
divergence for Markov kernels and $\alpha \in (0, 1)$. -/
theorem toReal_condAlphaJensenShannonDiv_eq_integral {μ : Measure X}
    {κ η : Kernel X Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    [MeasurableSpace.CountableOrCountablyGenerated X Y] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (condAlphaJensenShannonDiv α κ η μ).toReal =
      ∫ x, (alphaJensenShannonDiv α (κ x) (η x)).toReal ∂μ := by
  rw [condAlphaJensenShannonDiv_def]
  exact (integral_toReal (measurable_alphaJensenShannonDiv κ η α).aemeasurable
    (ae_of_all _ fun _ ↦ alphaJensenShannonDiv_lt_top (by simp) hα₀ hα₁)).symm

/-- **Conditional chain rule for skewed $\alpha$-Jensen–Shannon divergence**: for a finite input
measure $\mu$ and Markov kernels $\kappa, \eta : \mathcal{X} \leadsto \mathcal{Y}$ with
$\mathcal{X}$ countable or $\Sigma_{\mathcal{Y}}$ countably generated,
$D_{\mathrm{JS}}^{\alpha}(\mu \otimes_m \kappa, \mu \otimes_m \eta) =
D_{\mathrm{JS}}^{\alpha}(\kappa \Vert \eta \mid \mu)$. -/
theorem alphaJensenShannonDiv_compProd_eq_cond {μ : Measure X} [IsFiniteMeasure μ]
    {κ η : Kernel X Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    [MeasurableSpace.CountableOrCountablyGenerated X Y] (α : ℝ) :
    alphaJensenShannonDiv α (μ ⊗ₘ κ) (μ ⊗ₘ η) = condAlphaJensenShannonDiv α κ η μ := by
  let ξ := mixKernel α κ η
  have hmix : ENNReal.ofReal α • (μ ⊗ₘ κ) + ENNReal.ofReal (1 - α) • (μ ⊗ₘ η) = μ ⊗ₘ ξ := by
    ext s hs
    rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.compProd_apply hs, Measure.compProd_apply hs, Measure.compProd_apply hs,
      ← lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hs),
      ← lintegral_const_mul _ (Kernel.measurable_kernel_prodMk_left hs),
      ← lintegral_add_left ((Kernel.measurable_kernel_prodMk_left hs).const_mul _)]
    exact lintegral_congr fun _ ↦ by simp only [ξ, mixKernel_apply, add_apply, smul_apply,
      smul_eq_mul]
  rw [alphaJensenShannonDiv_def, hmix, TauCeti.klDiv_compProd_right, TauCeti.klDiv_compProd_right,
    ← lintegral_const_mul _ (Kernel.measurable_klDiv κ ξ),
    ← lintegral_const_mul _ (Kernel.measurable_klDiv η ξ),
    ← lintegral_add_left ((Kernel.measurable_klDiv κ ξ).const_mul _),
    condAlphaJensenShannonDiv_def]
  exact lintegral_congr fun x ↦ by rw [alphaJensenShannonDiv_def, ← mixKernel_apply α κ η]

/-- **Real-valued conditional chain rule for skewed $\alpha$-Jensen–Shannon divergence**: for a
probability measure $\mu$, Markov kernels $\kappa, \eta : \mathcal{X} \leadsto \mathcal{Y}$ with
$\mathcal{X}$ countable or $\Sigma_{\mathcal{Y}}$ countably generated, and $\alpha \in (0, 1)$,
$(D_{\mathrm{JS}}^{\alpha}(\mu \otimes_m \kappa, \mu \otimes_m \eta)).\mathrm{toReal} =
\int_{\mathcal{X}} (D_{\mathrm{JS}}^{\alpha}(\kappa(x), \eta(x))).\mathrm{toReal}\,d\mu(x)$. -/
theorem toReal_alphaJensenShannonDiv_compProd_eq {μ : Measure X} [IsProbabilityMeasure μ]
    {κ η : Kernel X Y} [IsMarkovKernel κ] [IsMarkovKernel η]
    [MeasurableSpace.CountableOrCountablyGenerated X Y] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    (alphaJensenShannonDiv α (μ ⊗ₘ κ) (μ ⊗ₘ η)).toReal =
      ∫ x, (alphaJensenShannonDiv α (κ x) (η x)).toReal ∂μ := by
  rw [alphaJensenShannonDiv_compProd_eq_cond,
    toReal_condAlphaJensenShannonDiv_eq_integral hα₀ hα₁]

end CondAlphaJensenShannonDiv

/-! ### Non-vacuity and Dirac binary-entropy witnesses -/

section Witnesses

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]

private lemma klDiv_dirac_skew_of_ne {x y : X} (hxy : x ≠ y) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    klDiv (Measure.dirac x) (ENNReal.ofReal α • Measure.dirac x +
      ENNReal.ofReal (1 - α) • Measure.dirac y) = ENNReal.ofReal (-Real.log α) := by
  set a : ℝ≥0 := ⟨α, hα₀.le⟩
  set b : ℝ≥0 := ⟨1 - α, sub_nonneg.2 hα₁.le⟩
  have hab : a + b = 1 := nnreal_weights_add_eq_one hα₀.le hα₁.le
  set m : Measure X := a • Measure.dirac x + b • Measure.dirac y
  have ha : a ≠ 0 := NNReal.coe_ne_zero.1 hα₀.ne'
  have hm_prob : IsProbabilityMeasure m :=
    ⟨(nnreal_smul_add_univ_eq (by simp) hab).trans measure_univ⟩
  have hmx : m {x} = (a : ℝ≥0∞) := by
    simp [m, Measure.dirac_apply' _ (measurableSet_singleton x), hxy.symm]
  have hllr : llr (Measure.dirac x) m x = -Real.log α := by
    rw [Measure.llr_eq_log_real_div_real_singleton _ _ x (hmx ▸ ENNReal.coe_ne_zero.2 ha)
        (measure_ne_top m _), measureReal_def, measureReal_def, hmx,
      Measure.dirac_apply' _ (measurableSet_singleton x), Set.indicator_of_mem rfl, Pi.one_apply,
      ENNReal.toReal_one, ENNReal.coe_toReal, one_div, Real.log_inv]
    rfl
  rw [ofReal_eq_coe_nnreal a α rfl, ofReal_eq_coe_nnreal b (1 - α) rfl,
    Measure.coe_nnreal_smul, Measure.coe_nnreal_smul]
  change klDiv (Measure.dirac x) m = ENNReal.ofReal (-Real.log α)
  rw [klDiv_of_ac_of_integrable (ac_smul_add_left ha b) (integrable_dirac (by simp)),
    integral_dirac, probReal_univ, probReal_univ, add_sub_cancel_right, hllr]

/-- **Exact binary-entropy evaluation on distinct Dirac point masses**: for distinct $x \ne y$ in
a measurable space with measurable singletons and $\alpha \in (0, 1)$,
$D_{\mathrm{JS}}^{\alpha}(\delta_x, \delta_y) =
-\alpha \log \alpha - (1 - \alpha)\log(1 - \alpha)$. -/
theorem alphaJensenShannonDiv_dirac_of_ne {x y : X} (hxy : x ≠ y)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    alphaJensenShannonDiv α (Measure.dirac x) (Measure.dirac y) =
      ENNReal.ofReal (-α * Real.log α - (1 - α) * Real.log (1 - α)) := by
  have h1 := klDiv_dirac_skew_of_ne hxy hα₀ hα₁
  have h2 : klDiv (Measure.dirac y) (ENNReal.ofReal α • Measure.dirac x +
      ENNReal.ofReal (1 - α) • Measure.dirac y) = ENNReal.ofReal (-Real.log (1 - α)) := by
    rw [add_comm]
    simpa only [sub_sub_cancel] using
      klDiv_dirac_skew_of_ne hxy.symm (sub_pos.2 hα₁) (sub_lt_self 1 hα₀)
  have hlog₁ : 0 ≤ -Real.log α := neg_nonneg.2 (Real.log_nonpos hα₀.le hα₁.le)
  have hlog₂ : 0 ≤ -Real.log (1 - α) :=
    neg_nonneg.2 (Real.log_nonpos (sub_nonneg.2 hα₁.le) (sub_le_self 1 hα₀.le))
  rw [alphaJensenShannonDiv_def, h1, h2, ← ENNReal.ofReal_mul hα₀.le,
    ← ENNReal.ofReal_mul (sub_nonneg.2 hα₁.le),
    ← ENNReal.ofReal_add (mul_nonneg hα₀.le hlog₁) (mul_nonneg (sub_nonneg.2 hα₁.le) hlog₂)]
  congr 1; ring

/-- On every nontrivial measurable space with measurable singletons and any $\alpha \in (0, 1)$,
there exist probability measures with strictly positive finite skewed $\alpha$-Jensen–Shannon
divergence. -/
theorem exists_alphaJensenShannonDiv_pos_lt_top [Nontrivial X]
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ μ ν : Measure X, IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
      0 < alphaJensenShannonDiv α μ ν ∧ alphaJensenShannonDiv α μ ν < ∞ := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  refine ⟨Measure.dirac x, Measure.dirac y, inferInstance, inferInstance, ?_,
    alphaJensenShannonDiv_lt_top (by simp) hα₀ hα₁⟩
  rw [alphaJensenShannonDiv_dirac_of_ne hxy hα₀ hα₁, ENNReal.ofReal_pos]
  have hlog₁ : 0 < -Real.log α := neg_pos.2 (Real.log_neg hα₀ hα₁)
  have hlog₂ : 0 < -Real.log (1 - α) :=
    neg_pos.2 (Real.log_neg (sub_pos.2 hα₁) (sub_lt_self 1 hα₀))
  linarith [mul_pos hα₀ hlog₁, mul_pos (sub_pos.2 hα₁) hlog₂]

end Witnesses

end InformationTheory
