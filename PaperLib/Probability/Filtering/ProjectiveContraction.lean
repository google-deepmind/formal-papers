module

public import PaperLib.Probability.Filtering.BoltzmannGibbs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Log.BirkhoffCrossRatio

/-!
# Hilbert Projective Metric, Mixing Kernels, and Birkhoff Contraction

Comparability of nonnegative measures, Hilbert's projective pseudometric on nonnegative measures
(`ProbabilityTheory.hilbertProjEDist` and `ProbabilityTheory.hilbertProjDist`), Le Gland–Oudjane's
total-variation comparison inequalities and one-step mixing-kernel bounds
(`ProbabilityTheory.IsProjectiveMixingKernel`), Birkhoff's projective contraction theorem for
Markov kernels via cone decomposition (`TauCeti.log_birkhoff_cross_ratio_le`), projective invariance
under the Boltzmann–Gibbs transformation (`ProbabilityTheory.boltzmannGibbs`), and Bayes filter
update contraction.

## Main declarations

- **Comparability and Hilbert projective pseudometric**:
  `ProbabilityTheory.ComparableMeasures`, `ProbabilityTheory.comparableMeasures_def`,
  `ProbabilityTheory.comparableMeasures_iff`, `ProbabilityTheory.comparableMeasures_refl`,
  `ProbabilityTheory.ComparableMeasures.symm`, `ProbabilityTheory.ComparableMeasures.trans`,
  `ProbabilityTheory.comparableMeasures_smul_left`,
  `ProbabilityTheory.comparableMeasures_smul_right`, `ProbabilityTheory.hilbertProjEDist`,
  `ProbabilityTheory.hilbertProjDist`, `ProbabilityTheory.hilbertProjEDist_def`,
  `ProbabilityTheory.hilbertProjDist_def`, `ProbabilityTheory.hilbertProjDist_nonneg`,
  `ProbabilityTheory.hilbertProjDist_le_of_bounds`, `ProbabilityTheory.hilbertProjDist_self`,
  `ProbabilityTheory.hilbertProjDist_comm`, `ProbabilityTheory.hilbertProjDist_smul_left`,
  `ProbabilityTheory.hilbertProjDist_smul_right`, `ProbabilityTheory.hilbertProjDist_triangle`.
- **Total-variation comparison and projective mixing kernels**:
  `ProbabilityTheory.probTvDist_le_tanh_quarter_hilbertProjDist`,
  `ProbabilityTheory.tvDist_le_two_mul_tanh_quarter_hilbertProjDist`,
  `ProbabilityTheory.tvDist_le_two_div_log_three_mul_hilbertProjDist`,
  `ProbabilityTheory.probTvDist_le_one_div_log_three_mul_hilbertProjDist`,
  `ProbabilityTheory.IsProjectiveMixingKernel`,
  `ProbabilityTheory.isProjectiveMixingKernel_def`,
  `ProbabilityTheory.isProjectiveMixingKernel_iff`,
  `ProbabilityTheory.IsProjectiveMixingKernel.comparableMeasures_bind`,
  `ProbabilityTheory.IsProjectiveMixingKernel.hilbertProjDist_bind_le_four_mul_log_inv`,
  `ProbabilityTheory.IsProjectiveMixingKernel.hilbertProjDist_bind_le_inv_sq_mul_tvDist`,
  and the non-probability finite-measure sharpness counterexamples
  `ProbabilityTheory.not_tvDist_le_hilbertProjDist_two_smul` and
  `ProbabilityTheory.exists_mixing_not_hilbertProjDist_bind_le_inv_sq_mul_tvDist`.
- **Birkhoff contraction and Boltzmann–Gibbs update stability**:
  `ProbabilityTheory.IsProjectiveMixingKernel.hilbertProjDist_bind_le`,
  `ProbabilityTheory.hilbertProjDist_boltzmannGibbs_eq`,
  `ProbabilityTheory.hilbertProjDist_boltzmannGibbs_le`,
  `ProbabilityTheory.IsProjectiveMixingKernel.hilbertProjDist_boltzmannGibbs_bind_le_sharp`,
  `ProbabilityTheory.IsProjectiveMixingKernel.hilbertProjDist_boltzmannGibbs_bind_le`,
  `ProbabilityTheory.IsProjectiveMixingKernel.comparableMeasures_boltzmannGibbs_bind`,
  `ProbabilityTheory.IsProjectiveMixingKernel.hilbertProjDist_boltzmannGibbs_bind_le_of_prob`.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

namespace ProbabilityTheory

/-! ### Comparability and Hilbert Projective Pseudometric -/

section ComparabilityAndMetric

variable {E : Type*} [MeasurableSpace E]

/-- Two nonnegative measures $\mu, \nu$ on $E$ are comparable if there exist constants
$0 < a \le b$ such that $a\,\nu(A) \le \mu(A) \le b\,\nu(A)$ for every measurable set
$A \subseteq E$. -/
@[expose] def ComparableMeasures (μ ν : Measure E) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
    ∀ A : Set E, MeasurableSet A →
      ENNReal.ofReal a * ν A ≤ μ A ∧ μ A ≤ ENNReal.ofReal b * ν A

/-- Definitional unfolding of `ProbabilityTheory.ComparableMeasures`. -/
lemma comparableMeasures_def (μ ν : Measure E) :
    ComparableMeasures μ ν =
      (∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
        ∀ A : Set E, MeasurableSet A →
          ENNReal.ofReal a * ν A ≤ μ A ∧ μ A ≤ ENNReal.ofReal b * ν A) := rfl

/-- Characterization of `ProbabilityTheory.ComparableMeasures`. -/
@[simp] lemma comparableMeasures_iff (μ ν : Measure E) :
    ComparableMeasures μ ν ↔
      ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
        ∀ A : Set E, MeasurableSet A →
          ENNReal.ofReal a * ν A ≤ μ A ∧ μ A ≤ ENNReal.ofReal b * ν A := Iff.rfl

private lemma ofReal_inv_mul_ofReal {x : ℝ} (hx : 0 < x) :
    ENNReal.ofReal x⁻¹ * ENNReal.ofReal x = 1 := by
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hx.le), inv_mul_cancel₀ hx.ne', ENNReal.ofReal_one]

private lemma bounds_symm {μ ν : Measure E} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hbounds : ∀ A : Set E, MeasurableSet A →
      ENNReal.ofReal a * ν A ≤ μ A ∧ μ A ≤ ENNReal.ofReal b * ν A) :
    ∀ A : Set E, MeasurableSet A →
      ENNReal.ofReal b⁻¹ * μ A ≤ ν A ∧ ν A ≤ ENNReal.ofReal a⁻¹ * μ A := fun A hA ↦
  ⟨(mul_le_mul_right (hbounds A hA).right _).trans_eq
      (by rw [← mul_assoc, ofReal_inv_mul_ofReal (ha.trans_le hab), one_mul]),
    (by rw [← mul_assoc, ofReal_inv_mul_ofReal ha, one_mul] :
      ENNReal.ofReal a⁻¹ * (ENNReal.ofReal a * ν A) = ν A).symm.trans_le
      (mul_le_mul_right (hbounds A hA).left _)⟩

private lemma bounds_trans {μ ν ρ : Measure E} {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 0 < a₁) (hab₁ : a₁ ≤ b₁)
    (hb₁ : ∀ A : Set E, MeasurableSet A →
      ENNReal.ofReal a₁ * ν A ≤ μ A ∧ μ A ≤ ENNReal.ofReal b₁ * ν A)
    (hb₂ : ∀ A : Set E, MeasurableSet A →
      ENNReal.ofReal a₂ * ρ A ≤ ν A ∧ ν A ≤ ENNReal.ofReal b₂ * ρ A) :
    ∀ A : Set E, MeasurableSet A →
      ENNReal.ofReal (a₁ * a₂) * ρ A ≤ μ A ∧ μ A ≤ ENNReal.ofReal (b₁ * b₂) * ρ A := fun A hA ↦
  ⟨by rw [ENNReal.ofReal_mul ha₁.le, mul_assoc]; exact (mul_le_mul_right (hb₂ A hA).left _).trans
        (hb₁ A hA).left,
   by rw [ENNReal.ofReal_mul (ha₁.trans_le hab₁).le, mul_assoc]
      exact (hb₁ A hA).right.trans (mul_le_mul_right (hb₂ A hA).right _)⟩

private lemma bounds_smul_left {c : ℝ≥0∞} (hct : c ≠ ⊤)
    {μ ν : Measure E} {a b : ℝ}
    (hbounds : ∀ A : Set E, MeasurableSet A →
      ENNReal.ofReal a * ν A ≤ μ A ∧ μ A ≤ ENNReal.ofReal b * ν A) :
    ∀ A : Set E, MeasurableSet A →
      ENNReal.ofReal (c.toReal * a) * ν A ≤ (c • μ) A ∧
        (c • μ) A ≤ ENNReal.ofReal (c.toReal * b) * ν A := fun A hA ↦ by
  have hc_nn : 0 ≤ c.toReal := ENNReal.toReal_nonneg
  rw [smul_apply, smul_eq_mul, ENNReal.ofReal_mul hc_nn, ENNReal.ofReal_mul hc_nn,
    ENNReal.ofReal_toReal hct, mul_assoc, mul_assoc]
  exact ⟨mul_le_mul_right (hbounds A hA).left c, mul_le_mul_right (hbounds A hA).right c⟩

private lemma bounds_unsmul_left {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    {μ ν : Measure E} {a b : ℝ}
    (hbounds : ∀ A : Set E, MeasurableSet A →
      ENNReal.ofReal a * ν A ≤ (c • μ) A ∧ (c • μ) A ≤ ENNReal.ofReal b * ν A) :
    ∀ A : Set E, MeasurableSet A →
      ENNReal.ofReal (a / c.toReal) * ν A ≤ μ A ∧ μ A ≤ ENNReal.ofReal (b / c.toReal) * ν A := by
  have h := bounds_smul_left (ENNReal.inv_ne_top.mpr hc0) hbounds
  have hinv_smul : c⁻¹ • (c • μ) = μ := by
    rw [smul_smul, ENNReal.inv_mul_cancel hc0 hct, one_smul]
  rw [hinv_smul] at h
  simpa only [ENNReal.toReal_inv, inv_mul_eq_div] using h

/-- Reflexivity of measure comparability. -/
lemma comparableMeasures_refl (μ : Measure E) : ComparableMeasures μ μ :=
  ⟨1, 1, one_pos, le_rfl, fun _ _ ↦ by simp⟩

/-- Symmetry of measure comparability. -/
lemma ComparableMeasures.symm {μ ν : Measure E} (h : ComparableMeasures μ ν) :
    ComparableMeasures ν μ := by
  rcases h with ⟨a, b, ha, hab, hbounds⟩
  have hb : 0 < b := ha.trans_le hab
  exact ⟨b⁻¹, a⁻¹, inv_pos.mpr hb, (inv_le_inv₀ hb ha).mpr hab, bounds_symm ha hab hbounds⟩

/-- Transitivity of measure comparability. -/
lemma ComparableMeasures.trans {μ ν ρ : Measure E} (h₁ : ComparableMeasures μ ν)
    (h₂ : ComparableMeasures ν ρ) : ComparableMeasures μ ρ := by
  rcases h₁ with ⟨a₁, b₁, ha₁, hab₁, hb₁⟩
  rcases h₂ with ⟨a₂, b₂, ha₂, hab₂, hb₂⟩
  exact ⟨a₁ * a₂, b₁ * b₂, mul_pos ha₁ ha₂,
    mul_le_mul hab₁ hab₂ ha₂.le (ha₁.trans_le hab₁).le, bounds_trans ha₁ hab₁ hb₁ hb₂⟩

/-- Positive finite left scalar multiplication preserves measure comparability. -/
lemma comparableMeasures_smul_left {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (μ ν : Measure E) : ComparableMeasures (c • μ) ν ↔ ComparableMeasures μ ν := by
  have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc0 hct
  refine ⟨?_, ?_⟩
  · rintro ⟨a, b, ha, hab, hbounds⟩
    exact ⟨a / c.toReal, b / c.toReal, div_pos ha hc_pos,
      div_le_div_of_nonneg_right hab hc_pos.le, bounds_unsmul_left hc0 hct hbounds⟩
  · rintro ⟨a, b, ha, hab, hbounds⟩
    exact ⟨c.toReal * a, c.toReal * b, mul_pos hc_pos ha,
      mul_le_mul_of_nonneg_left hab hc_pos.le, bounds_smul_left hct hbounds⟩

/-- Positive finite right scalar multiplication preserves measure comparability. -/
lemma comparableMeasures_smul_right {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (μ ν : Measure E) : ComparableMeasures μ (c • ν) ↔ ComparableMeasures μ ν :=
  ⟨fun h ↦ (comparableMeasures_smul_left hc0 hct ν μ).mp h.symm |>.symm,
    fun h ↦ ((comparableMeasures_smul_left hc0 hct ν μ).mpr h.symm).symm⟩

private lemma ComparableMeasures.measure_eq_zero_iff {μ ν : Measure E}
    (h : ComparableMeasures μ ν) {A : Set E} (hA : MeasurableSet A) :
    μ A = 0 ↔ ν A = 0 := by
  rcases h with ⟨a, b, ha, _, hbounds⟩
  obtain ⟨hlo, hhi⟩ := hbounds A hA
  refine ⟨fun hμ ↦ ?_, fun hν ↦ ?_⟩
  · rw [hμ, nonpos_iff_eq_zero, mul_eq_zero, ENNReal.ofReal_eq_zero] at hlo
    exact hlo.resolve_left ha.not_ge
  · rw [hν, mul_zero, nonpos_iff_eq_zero] at hhi
    exact hhi

private lemma ComparableMeasures.eq_zero_iff {μ ν : Measure E} (h : ComparableMeasures μ ν) :
    μ = 0 ↔ ν = 0 := by
  rw [← Measure.measure_univ_eq_zero, ← Measure.measure_univ_eq_zero]
  exact h.measure_eq_zero_iff MeasurableSet.univ

private lemma mul_measureReal_bounds {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbounds : ∀ A : Set E, MeasurableSet A →
      ENNReal.ofReal a * ν A ≤ μ A ∧ μ A ≤ ENNReal.ofReal b * ν A)
    {A : Set E} (hA : MeasurableSet A) :
    a * ν.real A ≤ μ.real A ∧ μ.real A ≤ b * ν.real A := by
  obtain ⟨hlo, hhi⟩ := hbounds A hA
  have hlo' := ENNReal.toReal_mono (measure_ne_top μ A) hlo
  have hhi' := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top ν A)) hhi
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha] at hlo'
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb] at hhi'
  exact ⟨hlo', hhi'⟩

/-- Extended Hilbert projective pseudometric $h(\mu, \nu) \in [0, \infty]$ between nonnegative
measures $\mu, \nu$ on $E$, defined as the infimum of $\log(b / a)$ over all comparability pairs
$0 < a \le b$ with $a\,\nu(A) \le \mu(A) \le b\,\nu(A)$ for all measurable $A \subseteq E$. -/
@[expose] noncomputable def hilbertProjEDist (μ ν : Measure E) : ℝ≥0∞ :=
  sInf {d : ℝ≥0∞ | ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
    (∀ A : Set E, MeasurableSet A →
      ENNReal.ofReal a * ν A ≤ μ A ∧ μ A ≤ ENNReal.ofReal b * ν A) ∧
    d = ENNReal.ofReal (Real.log (b / a))}

/-- Real-valued Hilbert projective pseudometric $h(\mu, \nu) \in [0, \infty)$ between nonnegative
measures $\mu, \nu$ on $E$, defined as `(hilbertProjEDist μ ν).toReal` (totalized to $0$ when
$\mu$ and $\nu$ are not comparable). -/
@[expose] noncomputable def hilbertProjDist (μ ν : Measure E) : ℝ :=
  (hilbertProjEDist μ ν).toReal

/-- Definitional unfolding of `ProbabilityTheory.hilbertProjEDist`. -/
lemma hilbertProjEDist_def (μ ν : Measure E) :
    hilbertProjEDist μ ν =
      sInf {d : ℝ≥0∞ | ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
        (∀ A : Set E, MeasurableSet A →
          ENNReal.ofReal a * ν A ≤ μ A ∧ μ A ≤ ENNReal.ofReal b * ν A) ∧
        d = ENNReal.ofReal (Real.log (b / a))} := rfl

/-- Definitional unfolding of `ProbabilityTheory.hilbertProjDist`. -/
lemma hilbertProjDist_def (μ ν : Measure E) :
    hilbertProjDist μ ν = (hilbertProjEDist μ ν).toReal := rfl

private lemma hilbertProjEDist_le_of_bounds {μ ν : Measure E} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ A : Set E, MeasurableSet A →
      ENNReal.ofReal a * ν A ≤ μ A ∧ μ A ≤ ENNReal.ofReal b * ν A) :
    hilbertProjEDist μ ν ≤ ENNReal.ofReal (Real.log (b / a)) :=
  sInf_le ⟨a, b, ha, hab, h, rfl⟩

private lemma hilbertProjEDist_ne_top_of_comparable {μ ν : Measure E}
    (h : ComparableMeasures μ ν) : hilbertProjEDist μ ν ≠ ⊤ := by
  rcases h with ⟨a, b, ha, hab, hbounds⟩
  exact ((hilbertProjEDist_le_of_bounds ha hab hbounds).trans_lt ENNReal.ofReal_lt_top).ne

private lemma hilbertProjEDist_eq_top_of_not_comparable {μ ν : Measure E}
    (h : ¬ ComparableMeasures μ ν) : hilbertProjEDist μ ν = ⊤ := by
  have hempty : {d : ℝ≥0∞ | ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      (∀ A : Set E, MeasurableSet A →
        ENNReal.ofReal a * ν A ≤ μ A ∧ μ A ≤ ENNReal.ofReal b * ν A) ∧
      d = ENNReal.ofReal (Real.log (b / a))} = ∅ := by
    ext d; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro a b ha hab hbounds _
    exact h ⟨a, b, ha, hab, hbounds⟩
  rw [hilbertProjEDist_def, hempty, sInf_empty]

/-- Nonnegativity of `ProbabilityTheory.hilbertProjDist`. -/
lemma hilbertProjDist_nonneg (μ ν : Measure E) : 0 ≤ hilbertProjDist μ ν :=
  ENNReal.toReal_nonneg

/-- Upper bound `hilbertProjDist μ ν ≤ Real.log (b / a)` from explicit comparability constants
$0 < a \le b$. -/
lemma hilbertProjDist_le_of_bounds {μ ν : Measure E} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ A : Set E, MeasurableSet A →
      ENNReal.ofReal a * ν A ≤ μ A ∧ μ A ≤ ENNReal.ofReal b * ν A) :
    hilbertProjDist μ ν ≤ Real.log (b / a) := by
  have hlog : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).mpr hab)
  rw [hilbertProjDist_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (hilbertProjEDist_le_of_bounds ha hab h)).trans_eq (ENNReal.toReal_ofReal hlog)

/-- Reflexivity of `ProbabilityTheory.hilbertProjDist`. -/
@[simp] lemma hilbertProjDist_self (μ : Measure E) : hilbertProjDist μ μ = 0 := by
  refine le_antisymm ?_ (hilbertProjDist_nonneg μ μ)
  have h := hilbertProjDist_le_of_bounds (μ := μ) (ν := μ) zero_lt_one le_rfl
    (fun _ _ ↦ by simp)
  simpa using h

private lemma hilbertProjEDist_comm (μ ν : Measure E) :
    hilbertProjEDist μ ν = hilbertProjEDist ν μ := by
  suffices h : ∀ ρ₁ ρ₂ : Measure E, hilbertProjEDist ρ₁ ρ₂ ≤ hilbertProjEDist ρ₂ ρ₁ from
    le_antisymm (h μ ν) (h ν μ)
  intro ρ₁ ρ₂
  refine le_sInf ?_
  rintro d ⟨a, b, ha, hab, hbounds, rfl⟩
  have hb : 0 < b := ha.trans_le hab
  have hratio : a⁻¹ / b⁻¹ = b / a := by field_simp [ha.ne', hb.ne']
  rw [← hratio]
  exact hilbertProjEDist_le_of_bounds (inv_pos.mpr hb) ((inv_le_inv₀ hb ha).mpr hab)
    (bounds_symm ha hab hbounds)

/-- Symmetry of `ProbabilityTheory.hilbertProjDist`. -/
lemma hilbertProjDist_comm (μ ν : Measure E) : hilbertProjDist μ ν = hilbertProjDist ν μ := by
  rw [hilbertProjDist_def, hilbertProjEDist_comm, hilbertProjDist_def]

private lemma hilbertProjEDist_smul_left {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (μ ν : Measure E) : hilbertProjEDist (c • μ) ν = hilbertProjEDist μ ν := by
  have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc0 hct
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro d ⟨a, b, ha, hab, hbounds, rfl⟩
    have hratio : (c.toReal * b) / (c.toReal * a) = b / a := by field_simp [hc_pos.ne', ha.ne']
    rw [← hratio]
    exact hilbertProjEDist_le_of_bounds (mul_pos hc_pos ha)
      (mul_le_mul_of_nonneg_left hab hc_pos.le) (bounds_smul_left hct hbounds)
  · rintro d ⟨a, b, ha, hab, hbounds, rfl⟩
    have hratio : (b / c.toReal) / (a / c.toReal) = b / a := by field_simp [hc_pos.ne', ha.ne']
    rw [← hratio]
    exact hilbertProjEDist_le_of_bounds (div_pos ha hc_pos)
      (div_le_div_of_nonneg_right hab hc_pos.le) (bounds_unsmul_left hc0 hct hbounds)

/-- Positive finite left scalar invariance of `ProbabilityTheory.hilbertProjDist`. -/
lemma hilbertProjDist_smul_left {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (μ ν : Measure E) : hilbertProjDist (c • μ) ν = hilbertProjDist μ ν := by
  rw [hilbertProjDist_def, hilbertProjEDist_smul_left hc0 hct, hilbertProjDist_def]

/-- Positive finite right scalar invariance of `ProbabilityTheory.hilbertProjDist`. -/
lemma hilbertProjDist_smul_right {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (μ ν : Measure E) : hilbertProjDist μ (c • ν) = hilbertProjDist μ ν := by
  rw [hilbertProjDist_comm, hilbertProjDist_smul_left hc0 hct, hilbertProjDist_comm]

private lemma hilbertProjEDist_triangle (μ ν ρ : Measure E) :
    hilbertProjEDist μ ρ ≤ hilbertProjEDist μ ν + hilbertProjEDist ν ρ := by
  by_cases h₁ : ComparableMeasures μ ν
  · by_cases h₂ : ComparableMeasures ν ρ
    · have hstep : ∀ d₂ ∈ {d : ℝ≥0∞ | ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
          (∀ A : Set E, MeasurableSet A →
            ENNReal.ofReal a * ρ A ≤ ν A ∧ ν A ≤ ENNReal.ofReal b * ρ A) ∧
          d = ENNReal.ofReal (Real.log (b / a))},
          hilbertProjEDist μ ρ ≤ hilbertProjEDist μ ν + d₂ := by
        rintro d₂ ⟨a₂, b₂, ha₂, hab₂, hb₂, rfl⟩
        have hd₂_top : ENNReal.ofReal (Real.log (b₂ / a₂)) ≠ ⊤ := ENNReal.ofReal_ne_top
        rw [← tsub_le_iff_right]
        refine le_sInf ?_
        rintro d₁ ⟨a₁, b₁, ha₁, hab₁, hb₁, rfl⟩
        rw [tsub_le_iff_right]
        have hlog₁ : 0 ≤ Real.log (b₁ / a₁) := Real.log_nonneg ((one_le_div ha₁).mpr hab₁)
        have hlog₂ : 0 ≤ Real.log (b₂ / a₂) := Real.log_nonneg ((one_le_div ha₂).mpr hab₂)
        have hmul_div : (b₁ * b₂) / (a₁ * a₂) = (b₁ / a₁) * (b₂ / a₂) := by ring
        have hlog_eq : ENNReal.ofReal (Real.log ((b₁ * b₂) / (a₁ * a₂))) =
            ENNReal.ofReal (Real.log (b₁ / a₁)) + ENNReal.ofReal (Real.log (b₂ / a₂)) := by
          rw [hmul_div, Real.log_mul (div_pos (ha₁.trans_le hab₁) ha₁).ne'
            (div_pos (ha₂.trans_le hab₂) ha₂).ne', ENNReal.ofReal_add hlog₁ hlog₂]
        rw [← hlog_eq]
        exact hilbertProjEDist_le_of_bounds (mul_pos ha₁ ha₂)
          (mul_le_mul hab₁ hab₂ ha₂.le (ha₁.trans_le hab₁).le)
          (bounds_trans ha₁ hab₁ hb₁ hb₂)
      rw [add_comm, ← tsub_le_iff_right]
      refine le_sInf fun d₂ hd₂ ↦ tsub_le_iff_right.mpr ?_
      rw [add_comm]
      exact hstep d₂ hd₂
    · rw [hilbertProjEDist_eq_top_of_not_comparable h₂, add_top]; exact le_top
  · rw [hilbertProjEDist_eq_top_of_not_comparable h₁, top_add]; exact le_top

/-- Triangle inequality for `ProbabilityTheory.hilbertProjDist` on comparable measures. -/
theorem hilbertProjDist_triangle {μ ν ρ : Measure E} (h₁ : ComparableMeasures μ ν)
    (h₂ : ComparableMeasures ν ρ) :
    hilbertProjDist μ ρ ≤ hilbertProjDist μ ν + hilbertProjDist ν ρ := by
  have hne₁ := hilbertProjEDist_ne_top_of_comparable h₁
  have hne₂ := hilbertProjEDist_ne_top_of_comparable h₂
  rw [hilbertProjDist_def, hilbertProjDist_def, hilbertProjDist_def]
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne₁, hne₂⟩)
    (hilbertProjEDist_triangle μ ν ρ)).trans_eq (ENNReal.toReal_add hne₁ hne₂)

end ComparabilityAndMetric

/-! ### Total-Variation Comparison and Projective Mixing Kernels -/

section TvComparisonAndMixing

variable {E : Type*} [MeasurableSpace E]

private lemma tanh_monotone {x y : ℝ} (hxy : x ≤ y) : Real.tanh x ≤ Real.tanh y := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.sinh_eq,
    Real.cosh_eq, Real.cosh_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  have hexp_pos : Real.exp x ≤ Real.exp y := Real.exp_le_exp.mpr hxy
  have hexp_neg : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (neg_le_neg hxy)
  have hprod1 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hprod2 : Real.exp y * Real.exp (-y) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hcross : Real.exp x * Real.exp (-y) ≤ Real.exp y * Real.exp (-x) :=
    mul_le_mul hexp_pos hexp_neg (Real.exp_pos _).le (Real.exp_pos _).le
  linarith

private lemma exp_half_log_eq_sqrt {r : ℝ} (hr : 0 < r) :
    Real.exp (Real.log r / 2) = Real.sqrt r := by
  have hmul : Real.exp (Real.log r / 2) * Real.exp (Real.log r / 2) = r := by
    rw [← Real.exp_add, add_halves, Real.exp_log hr]
  exact (Real.sqrt_mul_self (Real.exp_pos _).le).symm.trans (congrArg Real.sqrt hmul)

private lemma sub_le_tanh_quarter_log_of_bounds {a b p q : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (ha1 : a ≤ 1) (hb1 : 1 ≤ b)
    (hq_lo : a * p ≤ q) (hq_hi : q ≤ b * p)
    (hqc_lo : a * (1 - p) ≤ 1 - q) (hqc_hi : 1 - q ≤ b * (1 - p)) :
    |q - p| ≤ Real.tanh (Real.log (b / a) / 4) := by
  have hb : 0 < b := ha.trans_le hab
  rcases hab.eq_or_lt with rfl | hlt
  · have ha_eq : a = 1 := by linarith
    have hqp : q = p := by rw [ha_eq, one_mul] at hq_lo hq_hi; linarith
    rw [hqp, sub_self, abs_zero, div_self ha.ne', Real.log_one, zero_div, Real.tanh_zero]
  · set r : ℝ := Real.sqrt (b / a)
    have hr1 : 1 ≤ r := Real.one_le_sqrt.mpr ((one_le_div ha).mpr hlt.le)
    have hr_pos : 0 < r := zero_lt_one.trans_le hr1
    have hr_sq : r ^ 2 = b / a := Real.sq_sqrt (div_pos hb ha).le
    have hb_eq : b = a * r ^ 2 := by rw [hr_sq, mul_div_cancel₀ _ ha.ne']
    have hfrac_le : (b - 1) * (1 - a) / (b - a) ≤ (r - 1) / (r + 1) := by
      rw [div_le_iff₀ (sub_pos.mpr hlt)]
      have hdiff : (b - a) * ((r - 1) / (r + 1)) - (b - 1) * (1 - a) = (a * r - 1) ^ 2 := by
        rw [hb_eq]; field_simp [(by linarith : r + 1 ≠ 0)]; ring
      nlinarith only [hdiff, sq_nonneg (a * r - 1)]
    have h1 : (b - a) * (q - p) ≤ (b - 1) * (1 - a) := by
      nlinarith only [ha1, hb1, hq_lo, hq_hi, hqc_lo, hqc_hi]
    have h2 : (b - a) * (p - q) ≤ (b - 1) * (1 - a) := by
      nlinarith only [ha1, hb1, hq_lo, hq_hi, hqc_lo, hqc_hi]
    have habs_le : |q - p| ≤ (r - 1) / (r + 1) := abs_sub_le_iff.mpr
      ⟨((le_div_iff₀' (sub_pos.mpr hlt)).mpr h1).trans hfrac_le,
        ((le_div_iff₀' (sub_pos.mpr hlt)).mpr h2).trans hfrac_le⟩
    have hexp : Real.exp (Real.log (b / a) / 4) = Real.sqrt r := by
      rw [← hr_sq, Real.log_pow, Nat.cast_ofNat, show 2 * Real.log r / 4 = Real.log r / 2 by ring,
        exp_half_log_eq_sqrt hr_pos]
    have htanh : Real.tanh (Real.log (b / a) / 4) = (r - 1) / (r + 1) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg, hexp]
      have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
      have hsqrt_sq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr_pos.le
      field_simp [(by positivity : Real.sqrt r + (Real.sqrt r)⁻¹ ≠ 0), (by linarith : r + 1 ≠ 0),
        hsqrt_pos.ne']
      linarith
    rwa [htanh]

private lemma probTvDist_le_tanh_quarter_log_of_bounds (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hbounds : ∀ A : Set E, MeasurableSet A →
      ENNReal.ofReal a * ν A ≤ μ A ∧ μ A ≤ ENNReal.ofReal b * ν A) :
    probTvDist μ ν ≤ Real.tanh (Real.log (b / a) / 4) := by
  have hb : 0 < b := ha.trans_le hab
  have huniv := mul_measureReal_bounds ha.le hb.le hbounds MeasurableSet.univ
  simp only [probReal_univ, mul_one] at huniv
  have hlog : 0 ≤ Real.log (b / a) / 4 :=
    div_nonneg (Real.log_nonneg ((one_le_div ha).mpr hab)) (by norm_num)
  have htanh0 : 0 ≤ Real.tanh (Real.log (b / a) / 4) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr hlog) (Real.cosh_pos _).le
  rw [probTvDist_le_iff μ ν htanh0]
  intro A hA
  have hA_b := mul_measureReal_bounds ha.le hb.le hbounds hA
  have hAc_b := mul_measureReal_bounds ha.le hb.le hbounds hA.compl
  rw [probReal_compl_eq_one_sub hA, probReal_compl_eq_one_sub hA] at hAc_b
  exact sub_le_tanh_quarter_log_of_bounds ha hab huniv.1 huniv.2 hA_b.1 hA_b.2 hAc_b.1 hAc_b.2

private lemma four_mul_artanh_eq_two_mul_log {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    4 * Real.artanh t = 2 * Real.log ((1 + t) / (1 - t)) := by
  have hpos : 0 ≤ (1 + t) / (1 - t) := div_nonneg (by linarith) (sub_nonneg.mpr ht1.le)
  rw [Real.artanh, Real.log_sqrt hpos]
  ring

private lemma le_tanh_quarter_of_exp_bound {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (h : t ≤ Real.tanh (x / 4)) : 4 * Real.artanh t ≤ x := by
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  have htanh_eq : Real.tanh (x / 4) = (Real.exp (x / 2) - 1) / (Real.exp (x / 2) + 1) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
    have hquarter : Real.exp (x / 4) ^ 2 = Real.exp (x / 2) := by rw [sq, ← Real.exp_add]; ring_nf
    field_simp [(by positivity : Real.exp (x / 4) + (Real.exp (x / 4))⁻¹ ≠ 0),
      (by positivity : Real.exp (x / 2) + 1 ≠ 0), (Real.exp_pos (x / 4)).ne']
    linarith
  rw [htanh_eq, le_div_iff₀ (by positivity)] at h
  have hlog : Real.log ((1 + t) / (1 - t)) ≤ x / 2 := by
    rw [← Real.log_exp (x / 2)]
    exact Real.log_le_log (div_pos (by linarith) h1t_pos) ((div_le_iff₀ h1t_pos).mpr (by nlinarith))
  rw [four_mul_artanh_eq_two_mul_log ht0 ht1]
  linarith

/-- Hyperbolic-tangent comparison between `[0, 1]`-normalized total variation distance and
Hilbert's projective distance for comparable probability measures:
$d_{\mathrm{TV}}(\mu, \nu) \le \tanh(h(\mu, \nu) / 4)$. -/
theorem probTvDist_le_tanh_quarter_hilbertProjDist (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ComparableMeasures μ ν) :
    probTvDist μ ν ≤ Real.tanh (hilbertProjDist μ ν / 4) := by
  have htv0 : 0 ≤ probTvDist μ ν := probTvDist_nonneg μ ν
  have htv1 : probTvDist μ ν < 1 := by
    rcases h with ⟨a, b, ha, hab, hbounds⟩
    exact (probTvDist_le_tanh_quarter_log_of_bounds μ ν ha hab hbounds).trans_lt
      (Real.tanh_lt_one _)
  have hle : ∀ d ∈ {d : ℝ≥0∞ | ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      (∀ A : Set E, MeasurableSet A →
        ENNReal.ofReal a * ν A ≤ μ A ∧ μ A ≤ ENNReal.ofReal b * ν A) ∧
      d = ENNReal.ofReal (Real.log (b / a))},
      ENNReal.ofReal (4 * Real.artanh (probTvDist μ ν)) ≤ d := by
    rintro d ⟨a, b, ha, hab, hbounds, rfl⟩
    exact ENNReal.ofReal_le_ofReal
      (le_tanh_quarter_of_exp_bound htv0 htv1
        (probTvDist_le_tanh_quarter_log_of_bounds μ ν ha hab hbounds))
  have hinf : ENNReal.ofReal (4 * Real.artanh (probTvDist μ ν)) ≤ hilbertProjEDist μ ν :=
    le_sInf hle
  have hne := hilbertProjEDist_ne_top_of_comparable h
  have hinf := (ENNReal.ofReal_le_iff_le_toReal hne).mp hinf
  calc
    probTvDist μ ν = Real.tanh (Real.artanh (probTvDist μ ν)) :=
      (Real.tanh_artanh ⟨by linarith, htv1⟩).symm
    _ ≤ Real.tanh (hilbertProjDist μ ν / 4) :=
      tanh_monotone (by rw [hilbertProjDist_def]; linarith)

/-- Le Gland–Oudjane hyperbolic-tangent comparison between Mathlib's `MeasureTheory.tvDist` and
Hilbert's projective distance for comparable probability measures:
$\mathrm{tvDist}(\mu, \nu) \le 2\,\tanh(h(\mu, \nu) / 4)$. -/
theorem tvDist_le_two_mul_tanh_quarter_hilbertProjDist (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ComparableMeasures μ ν) :
    tvDist μ ν ≤ 2 * Real.tanh (hilbertProjDist μ ν / 4) := by
  rw [tvDist_eq_two_mul_probTvDist]
  exact mul_le_mul_of_nonneg_left (probTvDist_le_tanh_quarter_hilbertProjDist μ ν h) zero_le_two

private lemma log_three_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)

private lemma log_three_le_four : Real.log 3 ≤ 4 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  linarith [Real.add_one_le_exp (4 : ℝ)]

/-- Le Gland–Oudjane linear comparison between `[0, 1]`-normalized total variation distance and
Hilbert's projective distance for comparable probability measures:
$d_{\mathrm{TV}}(\mu, \nu) \le \frac{1}{\log 3}\,h(\mu, \nu)$. -/
theorem probTvDist_le_one_div_log_three_mul_hilbertProjDist (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ComparableMeasures μ ν) :
    probTvDist μ ν ≤ (1 / Real.log 3) * hilbertProjDist μ ν := by
  have hh0 : 0 ≤ hilbertProjDist μ ν := hilbertProjDist_nonneg μ ν
  calc
    probTvDist μ ν ≤ Real.tanh (hilbertProjDist μ ν / 4) :=
      probTvDist_le_tanh_quarter_hilbertProjDist μ ν h
    _ ≤ hilbertProjDist μ ν / 4 :=
      Real.tanh_le_self (div_nonneg hh0 (by norm_num))
    _ = (1 / 4 : ℝ) * hilbertProjDist μ ν := by ring
    _ ≤ (1 / Real.log 3) * hilbertProjDist μ ν :=
      mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le log_three_pos log_three_le_four) hh0

/-- Le Gland–Oudjane linear comparison between Mathlib's `MeasureTheory.tvDist` and Hilbert's
projective distance for comparable probability measures:
$\mathrm{tvDist}(\mu, \nu) \le \frac{2}{\log 3}\,h(\mu, \nu)$. -/
theorem tvDist_le_two_div_log_three_mul_hilbertProjDist (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (h : ComparableMeasures μ ν) :
    tvDist μ ν ≤ (2 / Real.log 3) * hilbertProjDist μ ν := by
  rw [tvDist_eq_two_mul_probTvDist]
  calc
    2 * probTvDist μ ν ≤ 2 * ((1 / Real.log 3) * hilbertProjDist μ ν) :=
      mul_le_mul_of_nonneg_left (probTvDist_le_one_div_log_three_mul_hilbertProjDist μ ν h)
        zero_le_two
    _ = (2 / Real.log 3) * hilbertProjDist μ ν := by ring

/-- Sharpness witness for equal total mass: scaling a Dirac measure on `Bool` by `2` yields
$h(\delta_{\mathrm{true}}, 2\,\delta_{\mathrm{true}}) = 0$ while
$\mathrm{tvDist}(\delta_{\mathrm{true}}, 2\,\delta_{\mathrm{true}}) \ge 1 > 0$. -/
theorem not_tvDist_le_hilbertProjDist_two_smul :
    ¬ (tvDist (Measure.dirac true) ((2 : ℝ≥0∞) • Measure.dirac true) ≤
      (2 / Real.log 3) *
        hilbertProjDist (Measure.dirac true) ((2 : ℝ≥0∞) • Measure.dirac true)) := by
  let μ : Measure Bool := Measure.dirac true
  let ν : Measure Bool := (2 : ℝ≥0∞) • Measure.dirac true
  have : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  have hh : hilbertProjDist μ ν = 0 := by
    rw [hilbertProjDist_smul_right (by norm_num) (by norm_num), hilbertProjDist_self]
  have hdual :=
    abs_measureEval_sub_le_tvDist_mul_supNorm μ ν (isBoundedMeasurable_const (1 : ℝ))
  rw [measureEval_const μ 1, show measureEval ν (fun _ : Bool ↦ (1 : ℝ)) = 2 by
    dsimp only [ν]; rw [measureEval_smul, measureEval_const]; norm_num, supNorm_const] at hdual
  change ¬ (tvDist μ ν ≤ (2 / Real.log 3) * hilbertProjDist μ ν)
  rw [hh]; norm_num at hdual ⊢; linarith

/-- A Markov kernel $K$ on $E$ is $(\varepsilon, \lambda)$-projectively mixing if
$0 < \varepsilon \le 1$, $\lambda$ is a nonzero finite measure on $E$, and
$\varepsilon\,\lambda(A) \le K(x, A) \le \varepsilon^{-1}\,\lambda(A)$ for all $x \in E$ and every
measurable set $A \subseteq E$. -/
@[expose] def IsProjectiveMixingKernel (K : Kernel E E) (ε : ℝ) (lam : Measure E) : Prop :=
  0 < ε ∧ ε ≤ 1 ∧ IsFiniteMeasure lam ∧ lam ≠ 0 ∧
    ∀ (x : E) ⦃A : Set E⦄, MeasurableSet A →
      ENNReal.ofReal ε * lam A ≤ K x A ∧ K x A ≤ ENNReal.ofReal ε⁻¹ * lam A

/-- Definitional unfolding of `ProbabilityTheory.IsProjectiveMixingKernel`. -/
lemma isProjectiveMixingKernel_def (K : Kernel E E) (ε : ℝ) (lam : Measure E) :
    IsProjectiveMixingKernel K ε lam =
      (0 < ε ∧ ε ≤ 1 ∧ IsFiniteMeasure lam ∧ lam ≠ 0 ∧
        ∀ (x : E) ⦃A : Set E⦄, MeasurableSet A →
          ENNReal.ofReal ε * lam A ≤ K x A ∧ K x A ≤ ENNReal.ofReal ε⁻¹ * lam A) := rfl

/-- Characterization of `ProbabilityTheory.IsProjectiveMixingKernel`. -/
@[simp] lemma isProjectiveMixingKernel_iff (K : Kernel E E) (ε : ℝ) (lam : Measure E) :
    IsProjectiveMixingKernel K ε lam ↔
      0 < ε ∧ ε ≤ 1 ∧ IsFiniteMeasure lam ∧ lam ≠ 0 ∧
        ∀ (x : E) ⦃A : Set E⦄, MeasurableSet A →
          ENNReal.ofReal ε * lam A ≤ K x A ∧ K x A ≤ ENNReal.ofReal ε⁻¹ * lam A := Iff.rfl

private lemma IsProjectiveMixingKernel.bind_between_lam {K : Kernel E E}
    {ε : ℝ} {lam : Measure E} (hK : IsProjectiveMixingKernel K ε lam)
    (μ : Measure E) [IsProbabilityMeasure μ] {A : Set E} (hA : MeasurableSet A) :
    ENNReal.ofReal ε * lam A ≤ (K ∘ₘ μ) A ∧ (K ∘ₘ μ) A ≤ ENNReal.ofReal ε⁻¹ * lam A := by
  rcases hK with ⟨_, _, _, _, hbounds⟩
  rw [Measure.bind_apply hA K.aemeasurable]
  refine ⟨?_, ?_⟩
  · calc
      ENNReal.ofReal ε * lam A = ∫⁻ _ : E, ENNReal.ofReal ε * lam A ∂μ := by
        simp [measure_univ]
      _ ≤ ∫⁻ x, K x A ∂μ := lintegral_mono fun x ↦ (hbounds x hA).1
  · calc
      ∫⁻ x, K x A ∂μ ≤ ∫⁻ _ : E, ENNReal.ofReal ε⁻¹ * lam A ∂μ :=
        lintegral_mono fun x ↦ (hbounds x hA).2
      _ = ENNReal.ofReal ε⁻¹ * lam A := by simp [measure_univ]

private lemma IsProjectiveMixingKernel.bind_bounds {K : Kernel E E}
    {ε : ℝ} {lam : Measure E} (hK : IsProjectiveMixingKernel K ε lam)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set E} (hA : MeasurableSet A) :
    ENNReal.ofReal (ε ^ 2) * (K ∘ₘ ν) A ≤ (K ∘ₘ μ) A ∧
      (K ∘ₘ μ) A ≤ ENNReal.ofReal (ε⁻¹ ^ 2) * (K ∘ₘ ν) A := by
  have hε0 : 0 < ε := hK.left
  obtain ⟨hμ_lo, hμ_hi⟩ := hK.bind_between_lam μ hA
  obtain ⟨hν_lo, hν_hi⟩ := hK.bind_between_lam ν hA
  refine ⟨?_, ?_⟩
  · calc ENNReal.ofReal (ε ^ 2) * (K ∘ₘ ν) A
        ≤ ENNReal.ofReal (ε ^ 2) * (ENNReal.ofReal ε⁻¹ * lam A) := mul_le_mul_right hν_hi _
      _ = ENNReal.ofReal ε * lam A := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg ε), sq, mul_assoc,
            mul_inv_cancel₀ hε0.ne', mul_one]
      _ ≤ (K ∘ₘ μ) A := hμ_lo
  · calc (K ∘ₘ μ) A ≤ ENNReal.ofReal ε⁻¹ * lam A := hμ_hi
      _ = ENNReal.ofReal (ε⁻¹ ^ 2) * (ENNReal.ofReal ε * lam A) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), sq, mul_assoc,
            inv_mul_cancel₀ hε0.ne', mul_one]
      _ ≤ ENNReal.ofReal (ε⁻¹ ^ 2) * (K ∘ₘ ν) A := mul_le_mul_right hν_lo _

private lemma IsProjectiveMixingKernel.sq_le_inv_sq {K : Kernel E E} {ε : ℝ} {lam : Measure E}
    (hK : IsProjectiveMixingKernel K ε lam) : ε ^ 2 ≤ ε⁻¹ ^ 2 := by
  have hle : ε ≤ ε⁻¹ := hK.2.1.trans ((one_le_inv₀ hK.1).mpr hK.2.1)
  exact sq_le_sq.mpr (by rwa [abs_of_pos hK.1, abs_of_pos (inv_pos.mpr hK.1)])

/-- Pushforward probability measures under a projective mixing kernel are always comparable. -/
theorem IsProjectiveMixingKernel.comparableMeasures_bind {K : Kernel E E}
    {ε : ℝ} {lam : Measure E} (hK : IsProjectiveMixingKernel K ε lam)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ComparableMeasures (K ∘ₘ μ) (K ∘ₘ ν) :=
  ⟨ε ^ 2, ε⁻¹ ^ 2, sq_pos_of_pos hK.1, hK.sq_le_inv_sq, fun _ hA ↦ hK.bind_bounds μ ν hA⟩

/-- Uniform projective diameter bound for a projective mixing kernel on probability measures:
$h(K \circ_m \mu, K \circ_m \nu) \le 4\,\log(\varepsilon^{-1})$. -/
theorem IsProjectiveMixingKernel.hilbertProjDist_bind_le_four_mul_log_inv
    {K : Kernel E E} {ε : ℝ} {lam : Measure E}
    (hK : IsProjectiveMixingKernel K ε lam)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hilbertProjDist (K ∘ₘ μ) (K ∘ₘ ν) ≤ 4 * Real.log ε⁻¹ := by
  have hle := hilbertProjDist_le_of_bounds (sq_pos_of_pos hK.1) hK.sq_le_inv_sq
    (fun A hA ↦ hK.bind_bounds μ ν hA)
  have hratio : ε⁻¹ ^ 2 / ε ^ 2 = ε⁻¹ ^ 4 := by field_simp [hK.1.ne']
  rw [hratio, Real.log_pow, Nat.cast_ofNat] at hle
  exact hle

private lemma bind_measureReal_eq_measureEval (K : Kernel E E) [IsMarkovKernel K]
    (ρ : Measure E) [IsFiniteMeasure ρ] {A : Set E} (hA : MeasurableSet A) :
    (K ∘ₘ ρ).real A = measureEval ρ (fun x ↦ (K x).real A) := by
  let h : E → ℝ := A.indicator fun _ ↦ (1 : ℝ)
  have hh_bm : IsBoundedMeasurable h :=
    isBoundedMeasurable_indicator hA (isBoundedMeasurable_const 1)
  have heval1 : measureEval (K ∘ₘ ρ) h = (K ∘ₘ ρ).real A := by
    rw [measureEval_apply, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  have heval2 : kernelMarkovOp K h = fun x ↦ (K x).real A := by
    ext x
    rw [kernelMarkovOp_apply, integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one]
  rw [← heval1, measureEval_bind hh_bm.integrable_finite, heval2]

/-- Le Gland–Oudjane one-step mixing-kernel bound controlling Hilbert's projective distance by
total variation distance for probability measures:
$h(K \circ_m \mu, K \circ_m \nu) \le \varepsilon^{-2}\,\mathrm{tvDist}(\mu, \nu)$. -/
theorem IsProjectiveMixingKernel.hilbertProjDist_bind_le_inv_sq_mul_tvDist
    {K : Kernel E E} [IsMarkovKernel K] {ε : ℝ} {lam : Measure E}
    (hK : IsProjectiveMixingKernel K ε lam)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hilbertProjDist (K ∘ₘ μ) (K ∘ₘ ν) ≤ ε⁻¹ ^ 2 * tvDist μ ν := by
  rcases hK with ⟨hε0, hε1, hlam_fin, hlam0, hbounds⟩
  have hK' : IsProjectiveMixingKernel K ε lam := ⟨hε0, hε1, hlam_fin, hlam0, hbounds⟩
  have htv0 : 0 ≤ tvDist μ ν := tvDist_nonneg
  set δ : ℝ := ((ε⁻¹ ^ 2 - 1) / 2) * tvDist μ ν
  have hε_inv1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
  have hδ0 : 0 ≤ δ := by
    have : 0 ≤ ε⁻¹ ^ 2 - 1 := by nlinarith
    exact mul_nonneg (div_nonneg this zero_le_two) htv0
  have h1δ_pos : 0 < 1 + δ := by linarith
  have ha_le_b : (1 + δ)⁻¹ ≤ 1 + δ :=
    (inv_le_one_of_one_le₀ (by linarith)).trans (by linarith)
  have hstep : ∀ (ρ₁ ρ₂ : Measure E) [IsProbabilityMeasure ρ₁] [IsProbabilityMeasure ρ₂],
      tvDist ρ₁ ρ₂ = tvDist μ ν →
      ∀ {A : Set E}, MeasurableSet A →
      (K ∘ₘ ρ₁).real A ≤ (1 + δ) * (K ∘ₘ ρ₂).real A := by
    intro ρ₁ ρ₂ _ _ htv_eq A hA
    let c : ℝ := ((ε⁻¹ + ε) / 2) * lam.real A
    let φ : E → ℝ := fun x ↦ (K x).real A - c
    have hK_meas : Measurable (fun x ↦ (K x).real A) := (K.measurable_coe hA).ennreal_toReal
    have hφ_bound : ∀ x : E, |φ x| ≤ ((ε⁻¹ - ε) / 2) * lam.real A := by
      intro x
      have hx := mul_measureReal_bounds hε0.le (inv_nonneg.mpr hε0.le)
        (fun B hB ↦ hbounds x hB) hA
      rw [abs_sub_le_iff]
      refine ⟨?_, ?_⟩ <;> dsimp only [φ, c] <;> linarith
    have hφ_bm : IsBoundedMeasurable φ :=
      ⟨hK_meas.sub measurable_const, ((ε⁻¹ - ε) / 2) * lam.real A, hφ_bound⟩
    have hsup : supNorm φ ≤ ((ε⁻¹ - ε) / 2) * lam.real A :=
      supNorm_le_of_nonneg (mul_nonneg (div_nonneg (by linarith) zero_le_two) measureReal_nonneg)
        hφ_bound
    have hK_bm : IsBoundedMeasurable (fun x ↦ (K x).real A) :=
      ⟨hK_meas, ε⁻¹ * lam.real A, fun x ↦ by
        rw [abs_of_nonneg measureReal_nonneg]
        exact (mul_measureReal_bounds hε0.le (inv_nonneg.mpr hε0.le)
          (fun B hB ↦ hbounds x hB) hA).2⟩
    have hdiff : (K ∘ₘ ρ₁).real A - (K ∘ₘ ρ₂).real A ≤
        tvDist μ ν * (((ε⁻¹ - ε) / 2) * lam.real A) := by
      rw [bind_measureReal_eq_measureEval K ρ₁ hA, bind_measureReal_eq_measureEval K ρ₂ hA,
        show measureEval ρ₁ (fun x ↦ (K x).real A) - measureEval ρ₂ (fun x ↦ (K x).real A) =
          measureEval ρ₁ φ - measureEval ρ₂ φ by
          dsimp only [φ]
          rw [measureEval_sub_const ρ₁ hK_bm.integrable_finite c,
            measureEval_sub_const ρ₂ hK_bm.integrable_finite c]; ring,
        ← htv_eq]
      exact ((le_abs_self _).trans (abs_measureEval_sub_le_tvDist_mul_supNorm ρ₁ ρ₂ hφ_bm)).trans
        (mul_le_mul_of_nonneg_left hsup tvDist_nonneg)
    have hρ₂_lo : ε * lam.real A ≤ (K ∘ₘ ρ₂).real A :=
      (mul_measureReal_bounds hε0.le (inv_nonneg.mpr hε0.le)
        (fun B hB ↦ hK'.bind_between_lam ρ₂ hB) hA).1
    have hδ_mul : tvDist μ ν * (((ε⁻¹ - ε) / 2) * lam.real A) = δ * (ε * lam.real A) := by
      dsimp only [δ]; field_simp [hε0.ne']
    have hδ_le : δ * (ε * lam.real A) ≤ δ * (K ∘ₘ ρ₂).real A :=
      mul_le_mul_of_nonneg_left hρ₂_lo hδ0
    linarith
  have hcomp_bounds : ∀ A : Set E, MeasurableSet A →
      ENNReal.ofReal (1 + δ)⁻¹ * (K ∘ₘ ν) A ≤ (K ∘ₘ μ) A ∧
        (K ∘ₘ μ) A ≤ ENNReal.ofReal (1 + δ) * (K ∘ₘ ν) A := fun A hA ↦ by
    have h1 := hstep μ ν rfl hA
    have h2 := hstep ν μ (tvDist_comm ν μ) hA
    have h1δ_nn : 0 ≤ 1 + δ := h1δ_pos.le
    have h1δi_nn : 0 ≤ (1 + δ)⁻¹ := inv_nonneg.mpr h1δ_nn
    refine ⟨?_, ?_⟩
    · rw [← ENNReal.toReal_le_toReal
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (measure_ne_top _ _),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal h1δi_nn]
      exact (inv_mul_le_iff₀ h1δ_pos).mpr h2
    · rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal h1δ_nn]
      exact h1
  have hlog_le : hilbertProjDist (K ∘ₘ μ) (K ∘ₘ ν) ≤ Real.log ((1 + δ) / (1 + δ)⁻¹) :=
    hilbertProjDist_le_of_bounds (inv_pos.mpr h1δ_pos) ha_le_b hcomp_bounds
  have hratio : (1 + δ) / (1 + δ)⁻¹ = (1 + δ) ^ 2 := by field_simp [h1δ_pos.ne']
  rw [hratio, Real.log_pow, Nat.cast_ofNat] at hlog_le
  have hlog1p : Real.log (1 + δ) ≤ δ := by linarith [Real.log_le_sub_one_of_pos h1δ_pos]
  calc
    hilbertProjDist (K ∘ₘ μ) (K ∘ₘ ν) ≤ 2 * Real.log (1 + δ) := hlog_le
    _ ≤ 2 * δ := by linarith
    _ = (ε⁻¹ ^ 2 - 1) * tvDist μ ν := by dsimp only [δ]; ring
    _ ≤ ε⁻¹ ^ 2 * tvDist μ ν := mul_le_mul_of_nonneg_right (by linarith) htv0

private noncomputable def twoStateMixingKernel : Kernel Bool Bool :=
  Kernel.piecewise (measurableSet_singleton true)
    (Kernel.const Bool ((1 / 4 : ℝ≥0∞) • Measure.dirac true + (3 / 4 : ℝ≥0∞) • Measure.dirac false))
    (Kernel.const Bool ((3 / 4 : ℝ≥0∞) • Measure.dirac true + (1 / 4 : ℝ≥0∞) • Measure.dirac false))

private lemma twoStateMixingKernel_apply (b : Bool) :
    twoStateMixingKernel b =
      if b then (1 / 4 : ℝ≥0∞) • Measure.dirac true + (3 / 4 : ℝ≥0∞) • Measure.dirac false
      else (3 / 4 : ℝ≥0∞) • Measure.dirac true + (1 / 4 : ℝ≥0∞) • Measure.dirac false := by
  simp [twoStateMixingKernel, Kernel.piecewise_apply]

private lemma isMarkovKernel_twoStateMixingKernel : IsMarkovKernel twoStateMixingKernel := by
  refine ⟨fun b ↦ ⟨?_⟩⟩
  rw [twoStateMixingKernel_apply]
  split_ifs <;> simp only [add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one] <;>
    (rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) ENNReal.one_ne_top,
      ENNReal.toReal_add (by finiteness) (by finiteness)]; simp; norm_num)

private lemma isProjectiveMixing_twoStateMixingKernel :
    IsProjectiveMixingKernel twoStateMixingKernel (1 / 2)
      ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false) := by
  have hlam_fin : IsFiniteMeasure
      ((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    ⟨by simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _),
        mul_one]; exact ENNReal.add_lt_top.mpr ⟨by norm_num, by norm_num⟩⟩
  refine ⟨by norm_num, by norm_num, hlam_fin, ?_, fun x A _ ↦ ?_⟩
  · intro h0
    have h := congrArg (fun m : Measure Bool ↦ m Set.univ) h0
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _),
      mul_one, FunLike.coe_zero, Pi.zero_apply] at h
    norm_num at h
  · rw [twoStateMixingKernel_apply]
    have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ)⁻¹ := by norm_num
    have hd1 : 0 ≤ (Measure.dirac true A).toReal := ENNReal.toReal_nonneg
    have hd2 : 0 ≤ (Measure.dirac false A).toReal := ENNReal.toReal_nonneg
    split_ifs <;> simp only [add_apply, smul_apply, smul_eq_mul] <;>
      refine ⟨?_, ?_⟩ <;>
      (rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)];
        simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal h12, ENNReal.toReal_ofReal h2];
        rw [ENNReal.toReal_add (by finiteness) (by finiteness),
          ENNReal.toReal_add (by finiteness) (by finiteness)];
        simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one,
          ENNReal.toReal_ofNat];
        linarith)

/-- Sharpness witness for probability-measure normalization in the mixing-kernel TV bound: there
exist a projective mixing Markov kernel on `Bool` and non-probability finite measures $\mu, \nu$
with $h(K \circ_m \mu, K \circ_m \nu) > \varepsilon^{-2}\,\mathrm{tvDist}(\mu, \nu)$. -/
theorem exists_mixing_not_hilbertProjDist_bind_le_inv_sq_mul_tvDist :
    ∃ (K : Kernel Bool Bool) (_ : IsMarkovKernel K) (ε : ℝ) (lam : Measure Bool)
      (μ ν : Measure Bool),
      IsProjectiveMixingKernel K ε lam ∧ IsFiniteMeasure μ ∧ IsFiniteMeasure ν ∧
        ¬ (hilbertProjDist (K ∘ₘ μ) (K ∘ₘ ν) ≤ ε⁻¹ ^ 2 * tvDist μ ν) := by
  let K := twoStateMixingKernel
  have hMK : IsMarkovKernel K := isMarkovKernel_twoStateMixingKernel
  let lam : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  let μ : Measure Bool := (1 / 100 : ℝ≥0∞) • Measure.dirac true
  let ν : Measure Bool := (1 / 100 : ℝ≥0∞) • Measure.dirac false
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hν_fin : IsFiniteMeasure ν := ⟨by simp [ν]⟩
  refine ⟨K, hMK, 1 / 2, lam, μ, ν, isProjectiveMixing_twoStateMixingKernel, hμ_fin, hν_fin, ?_⟩
  have hbind : ∀ b : Bool,
      K ∘ₘ ((1 / 100 : ℝ≥0∞) • Measure.dirac b) = (1 / 100 : ℝ≥0∞) • K b := fun b ↦ by
    ext A hA
    rw [Measure.bind_apply hA K.aemeasurable, smul_apply, lintegral_smul_measure,
      lintegral_dirac' _ (K.measurable_coe hA)]
  have hh_eq : hilbertProjDist (K ∘ₘ μ) (K ∘ₘ ν) = hilbertProjDist (K true) (K false) := by
    rw [show K ∘ₘ μ = _ from hbind true, show K ∘ₘ ν = _ from hbind false,
      hilbertProjDist_smul_left (by norm_num) (by norm_num),
      hilbertProjDist_smul_right (by norm_num) (by norm_num)]
  have hh_ge : Real.log 9 ≤ hilbertProjDist (K true) (K false) := by
    have hcomp : ComparableMeasures (K true) (K false) := by
      have hcb := isProjectiveMixing_twoStateMixingKernel.comparableMeasures_bind
        (Measure.dirac true) (Measure.dirac false)
      rwa [Measure.dirac_bind K.measurable, Measure.dirac_bind K.measurable] at hcb
    have hne := hilbertProjEDist_ne_top_of_comparable hcomp
    have hinf : ENNReal.ofReal (Real.log 9) ≤ hilbertProjEDist (K true) (K false) := by
      refine le_sInf ?_
      rintro d ⟨a, b, ha, hab, hbounds, rfl⟩
      have htrue := (hbounds {true} (measurableSet_singleton true)).left
      have hfalse := (hbounds {false} (measurableSet_singleton false)).right
      simp only [K, twoStateMixingKernel_apply, ↓reduceIte, Bool.false_eq_true, add_apply,
        smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton _),
        Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_of_notMem,
        Set.mem_singleton_iff, Bool.true_eq_false, not_false_eq_true, mul_one, mul_zero,
        add_zero, zero_add] at htrue hfalse
      have ha_nn := ha.le; have hb_nn := (ha.trans_le hab).le
      have htrue := ENNReal.toReal_mono (by finiteness) htrue
      have hfalse := ENNReal.toReal_mono (by finiteness) hfalse
      simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha_nn, ENNReal.toReal_ofReal hb_nn,
        ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_one] at htrue hfalse
      have hratio : 9 ≤ b / a := (le_div_iff₀ ha).mpr (by nlinarith)
      exact ENNReal.ofReal_le_ofReal (Real.log_le_log (by norm_num) hratio)
    exact (ENNReal.ofReal_le_iff_le_toReal hne).mp hinf
  have hlog9 : (2 : ℝ) < Real.log 9 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hneg : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
    have hexp16 : Real.exp (1 / 6 : ℝ) ≤ 6 / 5 := by
      rw [show Real.exp (1 / 6 : ℝ) = (Real.exp (-(1 / 6 : ℝ)))⁻¹ by rw [Real.exp_neg, inv_inv]]
      exact ((inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr hneg).trans_eq (by norm_num)
    rw [show Real.exp 2 = Real.exp (1 / 6 : ℝ) ^ 12 by rw [← Real.exp_natCast_mul]; norm_num]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (Real.exp_pos _).le hexp16 12) (by norm_num)
  have htv_le : tvDist μ ν ≤ 1 / 50 := by
    have hetv : etvDist μ ν ≤ μ Set.univ + ν Set.univ := etvDist_le_add
    simp only [μ, ν, smul_apply, smul_eq_mul, measure_univ, mul_one] at hetv
    have hetv : (etvDist μ ν).toReal ≤ (1 / 100 + 1 / 100 : ℝ≥0∞).toReal :=
      ENNReal.toReal_mono (by finiteness) hetv
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)] at hetv
    rw [tvDist]
    exact hetv.trans (by norm_num)
  rw [hh_eq]
  intro hcontra
  have hbound : (1 / 2 : ℝ)⁻¹ ^ 2 * tvDist μ ν ≤ 2 / 25 := by norm_num at *; linarith
  linarith

end TvComparisonAndMixing

/-! ### Birkhoff Contraction and Boltzmann–Gibbs Update Stability -/

section BirkhoffAndBoltzmannGibbs

variable {E : Type*} [MeasurableSpace E]

private lemma hilbertProjDist_le_of_cross_ratio_le {μ ν : Measure E}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hcomp : ComparableMeasures μ ν)
    {C : ℝ} (hC0 : 0 ≤ C)
    (hcr : ∀ A B : Set E, MeasurableSet A → MeasurableSet B →
      0 < ν.real A → 0 < ν.real B →
      Real.log ((μ.real A * ν.real B) / (ν.real A * μ.real B)) ≤ C) :
    hilbertProjDist μ ν ≤ C := by
  by_cases hν0 : ν.real Set.univ = 0
  · have hν_zero : ν = 0 := Measure.measure_univ_eq_zero.mp
      (((ENNReal.toReal_eq_zero_iff _).mp hν0).resolve_right (measure_ne_top ν Set.univ))
    have hμ_zero : μ = 0 := hcomp.eq_zero_iff.mpr hν_zero
    rw [hμ_zero, hν_zero, hilbertProjDist_self]
    exact hC0
  · have hν_pos : 0 < ν.real Set.univ := lt_of_le_of_ne measureReal_nonneg (Ne.symm hν0)
    rcases hcomp with ⟨a₀, b₀, ha₀, hab₀, hbounds₀⟩
    have hb₀ : 0 < b₀ := ha₀.trans_le hab₀
    let S : Set ℝ := {r : ℝ | ∃ A : Set E, MeasurableSet A ∧ 0 < ν.real A ∧
      r = μ.real A / ν.real A}
    have hS_ne : S.Nonempty :=
      ⟨μ.real Set.univ / ν.real Set.univ, Set.univ, MeasurableSet.univ, hν_pos, rfl⟩
    have hS_bddAbove : BddAbove S := by
      refine ⟨b₀, ?_⟩
      rintro r ⟨A, hA, hνA, rfl⟩
      rw [div_le_iff₀ hνA]
      exact (mul_measureReal_bounds ha₀.le hb₀.le hbounds₀ hA).2
    have hS_bddBelow : BddBelow S := by
      refine ⟨a₀, ?_⟩
      rintro r ⟨A, hA, hνA, rfl⟩
      rw [le_div_iff₀ hνA]
      exact (mul_measureReal_bounds ha₀.le hb₀.le hbounds₀ hA).1
    set m : ℝ := sInf S
    set M : ℝ := sSup S
    have hm_ge : a₀ ≤ m := le_csInf hS_ne fun r ⟨A, hA, hνA, hr⟩ ↦ by
      rw [hr, le_div_iff₀ hνA]
      exact (mul_measureReal_bounds ha₀.le hb₀.le hbounds₀ hA).1
    have hm_pos : 0 < m := ha₀.trans_le hm_ge
    have hm_le_M : m ≤ M := csInf_le_csSup hS_ne hS_bddBelow hS_bddAbove
    have hM_pos : 0 < M := hm_pos.trans_le hm_le_M
    have hM_le_exp : M ≤ Real.exp C * m := by
      refine csSup_le hS_ne ?_
      rintro _ ⟨A, hA, hνA, rfl⟩
      rw [div_le_iff₀ hνA]
      have hdiv : μ.real A / (Real.exp C * ν.real A) ≤ m := by
        refine le_csInf hS_ne ?_
        rintro _ ⟨B, hB, hνB, rfl⟩
        have hμA_pos : 0 < μ.real A :=
          lt_of_lt_of_le (mul_pos ha₀ hνA) (mul_measureReal_bounds ha₀.le hb₀.le hbounds₀ hA).1
        have hμB_pos : 0 < μ.real B :=
          lt_of_lt_of_le (mul_pos ha₀ hνB) (mul_measureReal_bounds ha₀.le hb₀.le hbounds₀ hB).1
        have hexp := Real.exp_le_exp.mpr (hcr A B hA hB hνA hνB)
        rw [Real.exp_log (div_pos (mul_pos hμA_pos hνB) (mul_pos hνA hμB_pos)),
          div_le_iff₀ (mul_pos hνA hμB_pos)] at hexp
        rw [div_le_div_iff₀ (mul_pos (Real.exp_pos C) hνA) hνB]
        nlinarith
      rw [div_le_iff₀ (mul_pos (Real.exp_pos C) hνA)] at hdiv
      linarith
    have hbounds_mM : ∀ A : Set E, MeasurableSet A →
        ENNReal.ofReal m * ν A ≤ μ A ∧ μ A ≤ ENNReal.ofReal M * ν A := by
      intro A hA
      by_cases hνA0 : ν.real A = 0
      · have hνA : ν A = 0 :=
          ((ENNReal.toReal_eq_zero_iff _).mp hνA0).resolve_right (measure_ne_top ν A)
        have hμA : μ A = 0 :=
          (ComparableMeasures.measure_eq_zero_iff ⟨a₀, b₀, ha₀, hab₀, hbounds₀⟩ hA).mpr hνA
        simp [hνA, hμA]
      · have hνA : 0 < ν.real A := lt_of_le_of_ne measureReal_nonneg (Ne.symm hνA0)
        have hmem : μ.real A / ν.real A ∈ S := ⟨A, hA, hνA, rfl⟩
        have hlo_r : m * ν.real A ≤ μ.real A := (le_div_iff₀ hνA).mp (csInf_le hS_bddBelow hmem)
        have hhi_r : μ.real A ≤ M * ν.real A := (div_le_iff₀ hνA).mp (le_csSup hS_bddAbove hmem)
        have hm_nn := hm_pos.le; have hM_nn := hM_pos.le
        refine ⟨?_, ?_⟩
        · rw [← ENNReal.toReal_le_toReal
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) (measure_ne_top _ _),
            ENNReal.toReal_mul, ENNReal.toReal_ofReal hm_nn]
          exact hlo_r
        · rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _)
              (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
            ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_nn]
          exact hhi_r
    have hlog_Mm : Real.log (M / m) ≤ C := by
      rw [← Real.log_exp C]
      refine Real.log_le_log (div_pos hM_pos hm_pos) ?_
      rw [div_le_iff₀ hm_pos]
      exact hM_le_exp
    exact (hilbertProjDist_le_of_bounds hm_pos hm_le_M hbounds_mM).trans hlog_Mm

/-- Birkhoff projective contraction theorem for projective mixing Markov kernels (Le Gland–Oudjane
form): for comparable finite measures $\mu, \nu$,
$h(K \circ_m \mu, K \circ_m \nu) \le \frac{1 - \varepsilon^2}{1 + \varepsilon^2}\,h(\mu, \nu)$. -/
theorem IsProjectiveMixingKernel.hilbertProjDist_bind_le {K : Kernel E E} [IsMarkovKernel K]
    {ε : ℝ} {lam : Measure E} (hK : IsProjectiveMixingKernel K ε lam)
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hcomp : ComparableMeasures μ ν) :
    hilbertProjDist (K ∘ₘ μ) (K ∘ₘ ν) ≤ ((1 - ε ^ 2) / (1 + ε ^ 2)) * hilbertProjDist μ ν := by
  rcases hK with ⟨hε0, hε1, hlam_fin, hlam0, hbounds⟩
  have hε2_1 : ε ^ 2 ≤ 1 := by nlinarith
  have hcontr0 : 0 ≤ (1 - ε ^ 2) / (1 + ε ^ 2) := div_nonneg (sub_nonneg.mpr hε2_1) (by positivity)
  have hle : ∀ d ∈ {d : ℝ≥0∞ | ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      (∀ A : Set E, MeasurableSet A →
        ENNReal.ofReal a * ν A ≤ μ A ∧ μ A ≤ ENNReal.ofReal b * ν A) ∧
      d = ENNReal.ofReal (Real.log (b / a))},
      ENNReal.ofReal (hilbertProjDist (K ∘ₘ μ) (K ∘ₘ ν)) ≤
        ENNReal.ofReal ((1 - ε ^ 2) / (1 + ε ^ 2)) * d := by
    rintro d ⟨a, b, ha, hab, hbounds_ab, rfl⟩
    have hb : 0 < b := ha.trans_le hab
    have hlog0 : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).mpr hab)
    rw [← ENNReal.ofReal_mul hcontr0]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases hab.eq_or_lt with rfl | hlt
    · have hμ_smul : μ = ENNReal.ofReal a • ν := by
        ext A hA
        rw [smul_apply, smul_eq_mul]
        exact le_antisymm (hbounds_ab A hA).2 (hbounds_ab A hA).1
      have hbind_smul : K ∘ₘ μ = ENNReal.ofReal a • (K ∘ₘ ν) := by
        ext A hA
        rw [hμ_smul, Measure.bind_apply hA K.aemeasurable, smul_apply,
          Measure.bind_apply hA K.aemeasurable, lintegral_smul_measure]
      rw [hbind_smul,
        hilbertProjDist_smul_left (ENNReal.ofReal_pos.mpr ha).ne' ENNReal.ofReal_ne_top,
        hilbertProjDist_self]
      exact mul_nonneg hcontr0 hlog0
    · set R : ℝ := b / a
      have hR1 : 1 ≤ R := (one_le_div ha).mpr hlt.le
      set l : ℝ := ε⁻¹ ^ 2
      have hε_inv1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
      have hl1 : 1 ≤ l := by dsimp only [l]; nlinarith
      have hl_contr : (l - 1) / (l + 1) = (1 - ε ^ 2) / (1 + ε ^ 2) := by
        dsimp only [l]; field_simp [hε0.ne']
      let σ₁ : Measure E := μ - ENNReal.ofReal a • ν
      let σ₂ : Measure E := ENNReal.ofReal b • ν - μ
      have hle₁ : ENNReal.ofReal a • ν ≤ μ :=
        Measure.le_iff.mpr fun A hA ↦ by simpa [smul_apply] using (hbounds_ab A hA).1
      have hle₂ : μ ≤ ENNReal.ofReal b • ν :=
        Measure.le_iff.mpr fun A hA ↦ by simpa [smul_apply] using (hbounds_ab A hA).2
      have : IsFiniteMeasure (ENNReal.ofReal a • ν) :=
        ⟨by
          rw [smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν Set.univ)⟩
      have : IsFiniteMeasure (ENNReal.ofReal b • ν) :=
        ⟨by
          rw [smul_apply, smul_eq_mul]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ν Set.univ)⟩
      have : IsFiniteMeasure σ₁ := isFiniteMeasure_of_le μ Measure.sub_le
      have : IsFiniteMeasure σ₂ := isFiniteMeasure_of_le (ENNReal.ofReal b • ν) Measure.sub_le
      have hcomp_bind : ComparableMeasures (K ∘ₘ μ) (K ∘ₘ ν) := by
        refine ⟨a, b, ha, hlt.le, fun A hA ↦ ?_⟩
        rw [Measure.bind_apply hA K.aemeasurable, Measure.bind_apply hA K.aemeasurable]
        refine ⟨?_, ?_⟩
        · rw [← smul_eq_mul, ← lintegral_smul_measure]; exact lintegral_mono' hle₁ le_rfl
        · exact (lintegral_mono' hle₂ le_rfl).trans_eq (lintegral_smul_measure _ _)
      refine hilbertProjDist_le_of_cross_ratio_le hcomp_bind (mul_nonneg hcontr0 hlog0) ?_
      intro A B hA hB _ _
      set α : ℝ := (K ∘ₘ σ₁).real A
      set β : ℝ := (K ∘ₘ σ₂).real A
      set α' : ℝ := (K ∘ₘ σ₁).real B
      set β' : ℝ := (K ∘ₘ σ₂).real B
      have hK_bind_between : ∀ (ρ : Measure E) [IsFiniteMeasure ρ] {C : Set E}, MeasurableSet C →
          ε * lam.real C * ρ.real Set.univ ≤ (K ∘ₘ ρ).real C ∧
            (K ∘ₘ ρ).real C ≤ ε⁻¹ * lam.real C * ρ.real Set.univ := by
        intro ρ _ C hC
        have h1 : ENNReal.ofReal ε * lam C * ρ Set.univ ≤ (K ∘ₘ ρ) C := by
          rw [Measure.bind_apply hC K.aemeasurable, ← lintegral_const]
          exact lintegral_mono fun x ↦ (hbounds x hC).left
        have h2 : (K ∘ₘ ρ) C ≤ ENNReal.ofReal ε⁻¹ * lam C * ρ Set.univ := by
          rw [Measure.bind_apply hC K.aemeasurable, ← lintegral_const]
          exact lintegral_mono fun x ↦ (hbounds x hC).right
        have hεnn := hε0.le; have hεi : 0 ≤ ε⁻¹ := inv_nonneg.mpr hεnn
        have h1' := ENNReal.toReal_mono (measure_ne_top _ _) h1
        have h2' := ENNReal.toReal_mono (by finiteness) h2
        simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hεnn, ENNReal.toReal_ofReal hεi]
          at h1' h2'
        exact ⟨h1', h2'⟩
      have hcr_cond : α * β' ≤ l ^ 2 * (β * α') := by
        have hmul1 : α * β' ≤
            (ε⁻¹ * lam.real A * σ₁.real Set.univ) * (ε⁻¹ * lam.real B * σ₂.real Set.univ) :=
          mul_le_mul (hK_bind_between σ₁ hA).right (hK_bind_between σ₂ hB).right
            measureReal_nonneg (by positivity)
        have hmul2 : (ε * lam.real A * σ₂.real Set.univ) * (ε * lam.real B * σ₁.real Set.univ) ≤
            β * α' :=
          mul_le_mul (hK_bind_between σ₂ hA).left (hK_bind_between σ₁ hB).left
            (by positivity) measureReal_nonneg
        have hinv_sq : (ε⁻¹ * lam.real A * σ₁.real Set.univ) *
            (ε⁻¹ * lam.real B * σ₂.real Set.univ) =
            l ^ 2 *
              ((ε * lam.real A * σ₂.real Set.univ) * (ε * lam.real B * σ₁.real Set.univ)) := by
          dsimp only [l]; field_simp [hε0.ne']
        nlinarith only [hmul1, hmul2, hinv_sq, sq_nonneg l]
      have hdecomp : ∀ {C : Set E}, MeasurableSet C →
          (b - a) * (K ∘ₘ ν).real C = (K ∘ₘ σ₁).real C + (K ∘ₘ σ₂).real C ∧
            (b - a) * (K ∘ₘ μ).real C = a * (R * (K ∘ₘ σ₁).real C + (K ∘ₘ σ₂).real C) := by
        intro C hC
        have hK_meas : IsBoundedMeasurable (fun x ↦ (K x).real C) :=
          ⟨(K.measurable_coe hC).ennreal_toReal, ε⁻¹ * lam.real C, fun x ↦ by
            rw [abs_of_nonneg measureReal_nonneg]
            exact (mul_measureReal_bounds hε0.le (inv_nonneg.mpr hε0.le)
              (fun D hD ↦ hbounds x hD) hC).right⟩
        have hlin : ∀ (ρ : Measure E) [IsFiniteMeasure ρ],
            (K ∘ₘ ρ).real C = measureEval ρ (fun x ↦ (K x).real C) :=
          fun ρ _ ↦ bind_measureReal_eq_measureEval K ρ hC
        have hσ₁_add : σ₁ + ENNReal.ofReal a • ν = μ := by
          ext D hD; rw [add_apply, Measure.sub_apply hD hle₁, tsub_add_cancel_of_le (hle₁ D)]
        have hσ₂_add : σ₂ + μ = ENNReal.ofReal b • ν := by
          ext D hD; rw [add_apply, Measure.sub_apply hD hle₂, tsub_add_cancel_of_le (hle₂ D)]
        have hev₁ : measureEval σ₁ (fun x ↦ (K x).real C) +
            a * measureEval ν (fun x ↦ (K x).real C) = measureEval μ (fun x ↦ (K x).real C) := by
          simpa only [measureEval_apply,
            integral_add_measure hK_meas.integrable_finite hK_meas.integrable_finite,
            integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal ha.le] using
            congrArg (fun m : Measure E ↦ measureEval m (fun x ↦ (K x).real C)) hσ₁_add
        have hev₂ : measureEval σ₂ (fun x ↦ (K x).real C) +
            measureEval μ (fun x ↦ (K x).real C) = b * measureEval ν (fun x ↦ (K x).real C) := by
          simpa only [measureEval_apply,
            integral_add_measure hK_meas.integrable_finite hK_meas.integrable_finite,
            integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hb.le] using
            congrArg (fun m : Measure E ↦ measureEval m (fun x ↦ (K x).real C)) hσ₂_add
        rw [hlin ν, hlin μ, hlin σ₁, hlin σ₂]
        refine ⟨by linarith, ?_⟩
        have hR_a : a * R = b := by dsimp only [R]; field_simp [ha.ne']
        linear_combination -b * hev₁ - a * hev₂ -
          (measureEval σ₁ (fun x ↦ (K x).real C)) * hR_a
      obtain ⟨hνA_eq, hμA_eq⟩ := hdecomp hA
      obtain ⟨hνB_eq, hμB_eq⟩ := hdecomp hB
      have hba_pos : 0 < b - a := sub_pos.mpr hlt
      have hratio_eq : ((K ∘ₘ μ).real A * (K ∘ₘ ν).real B) /
          ((K ∘ₘ ν).real A * (K ∘ₘ μ).real B) =
          (R * α + β) * (α' + β') / ((α + β) * (R * α' + β')) := by
        rw [(eq_div_iff hba_pos.ne').mpr (by linarith : (K ∘ₘ ν).real A * (b - a) = α + β),
          (eq_div_iff hba_pos.ne').mpr
            (by linarith : (K ∘ₘ μ).real A * (b - a) = a * (R * α + β)),
          (eq_div_iff hba_pos.ne').mpr (by linarith : (K ∘ₘ ν).real B * (b - a) = α' + β'),
          (eq_div_iff hba_pos.ne').mpr
            (by linarith : (K ∘ₘ μ).real B * (b - a) = a * (R * α' + β'))]
        field_simp [hba_pos.ne', ha.ne']
      rw [hratio_eq, ← hl_contr]
      exact TauCeti.log_birkhoff_cross_ratio_le measureReal_nonneg measureReal_nonneg
        measureReal_nonneg hR1 hl1 hcr_cond
  have hinf : ENNReal.ofReal (hilbertProjDist (K ∘ₘ μ) (K ∘ₘ ν)) ≤
      ENNReal.ofReal ((1 - ε ^ 2) / (1 + ε ^ 2)) * hilbertProjEDist μ ν := by
    rcases hε1.eq_or_lt with rfl | hε_lt
    · rw [show (1 - (1 : ℝ) ^ 2) / (1 + 1 ^ 2) = 0 by norm_num, ENNReal.ofReal_zero, zero_mul]
      have hK_const : ∀ x : E, ∀ ⦃A : Set E⦄, MeasurableSet A → K x A = lam A := fun x A hA ↦ by
        have hb := hbounds x hA; simp only [ENNReal.ofReal_one, inv_one, one_mul] at hb
        exact le_antisymm hb.2 hb.1
      have hbind_eq : ∀ ρ : Measure E, K ∘ₘ ρ = ρ Set.univ • lam := by
        intro ρ; ext A hA
        rw [Measure.bind_apply hA K.aemeasurable, smul_apply, smul_eq_mul,
          lintegral_congr fun x ↦ hK_const x hA, lintegral_const, mul_comm]
      have hdist0 : hilbertProjDist (K ∘ₘ μ) (K ∘ₘ ν) = 0 := by
        by_cases hμ0 : μ = 0
        · have hν0 : ν = 0 := hcomp.eq_zero_iff.mp hμ0
          subst hμ0; subst hν0; simp
        · have hν0 : ν ≠ 0 := fun hν0 ↦ hμ0 (hcomp.eq_zero_iff.mpr hν0)
          rw [hbind_eq μ, hbind_eq ν,
            hilbertProjDist_smul_left (Measure.measure_univ_ne_zero.mpr hμ0)
              (measure_ne_top μ Set.univ),
            hilbertProjDist_smul_right (Measure.measure_univ_ne_zero.mpr hν0)
              (measure_ne_top ν Set.univ),
            hilbertProjDist_self]
      rw [hdist0, ENNReal.ofReal_zero]
    · have hc_pos : 0 < (1 - ε ^ 2) / (1 + ε ^ 2) := div_pos (by nlinarith) (by positivity)
      have hc_ne0 : ENNReal.ofReal ((1 - ε ^ 2) / (1 + ε ^ 2)) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr hc_pos).ne'
      have hc_net : ENNReal.ofReal ((1 - ε ^ 2) / (1 + ε ^ 2)) ≠ ⊤ := ENNReal.ofReal_ne_top
      rw [mul_comm, ← ENNReal.div_le_iff hc_ne0 hc_net]
      refine le_sInf ?_
      intro d hd
      rw [ENNReal.div_le_iff hc_ne0 hc_net, mul_comm]
      exact hle d hd
  have hne := hilbertProjEDist_ne_top_of_comparable hcomp
  have hinf' :=
    (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne)).mp hinf
  rw [ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (div_nonneg (by nlinarith) (by positivity))] at hinf'
  exact hinf'

private lemma withDensity_between_of_between {μ ν : Measure E} {a b : ℝ}
    (hbounds : ∀ A : Set E, MeasurableSet A →
      ENNReal.ofReal a * ν A ≤ μ A ∧ μ A ≤ ENNReal.ofReal b * ν A)
    {f : E → ℝ≥0∞} {A : Set E} (hA : MeasurableSet A) :
    ENNReal.ofReal a * (ν.withDensity f) A ≤ (μ.withDensity f) A ∧
      (μ.withDensity f) A ≤ ENNReal.ofReal b * (ν.withDensity f) A := by
  have hle₁ : ENNReal.ofReal a • ν ≤ μ :=
    Measure.le_iff.mpr fun B hB ↦ by simpa [smul_apply] using (hbounds B hB).1
  have hle₂ : μ ≤ ENNReal.ofReal b • ν :=
    Measure.le_iff.mpr fun B hB ↦ by simpa [smul_apply] using (hbounds B hB).2
  rw [withDensity_apply f hA, withDensity_apply f hA]
  refine ⟨?_, ?_⟩
  · rw [← smul_eq_mul, ← lintegral_smul_measure, ← Measure.restrict_smul]
    exact lintegral_mono' (Measure.restrict_mono Subset.rfl hle₁) le_rfl
  · refine (lintegral_mono' (Measure.restrict_mono Subset.rfl hle₂) le_rfl).trans_eq ?_
    rw [Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

private lemma hilbertProjEDist_withDensity_eq {μ ν : Measure E} {g : E → ℝ}
    (hg : Measurable g) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hgb : ∀ x : E, c₁ ≤ g x ∧ g x ≤ c₂) :
    hilbertProjEDist (μ.withDensity fun x ↦ ENNReal.ofReal (g x))
      (ν.withDensity fun x ↦ ENNReal.ofReal (g x)) = hilbertProjEDist μ ν := by
  let f : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (g x)
  let finv : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (g x)⁻¹
  have hfinv : Measurable (fun x ↦ ENNReal.ofReal (g x)⁻¹) := hg.inv.ennreal_ofReal
  have hcancel : ∀ ρ : Measure E, (ρ.withDensity f).withDensity finv = ρ := by
    intro ρ
    dsimp only [f, finv]
    rw [← withDensity_mul ρ hg.ennreal_ofReal hfinv]
    have h1 : (fun x ↦ ENNReal.ofReal (g x)) * (fun x ↦ ENNReal.ofReal (g x)⁻¹) = 1 := by
      ext x
      have hgx : 0 < g x := hc₁.trans_le (hgb x).1
      simp only [Pi.mul_apply, Pi.one_apply, ← ENNReal.ofReal_mul hgx.le,
        mul_inv_cancel₀ hgx.ne', ENNReal.ofReal_one]
    rw [h1, withDensity_one]
  refine le_antisymm (le_sInf ?_) (le_sInf ?_)
  · rintro d ⟨a, b, ha, hab, hbounds, rfl⟩
    exact hilbertProjEDist_le_of_bounds ha hab fun A hA ↦
      withDensity_between_of_between hbounds hA
  · rintro d ⟨a, b, ha, hab, hbounds, rfl⟩
    rw [← hcancel μ, ← hcancel ν]
    exact hilbertProjEDist_le_of_bounds ha hab fun A hA ↦
      withDensity_between_of_between hbounds hA

/-- Projective isometry of the Boltzmann–Gibbs operator for strictly positive bounded measurable
potentials: for finite measures $\mu, \nu$,
$h(\Psi_g(\mu), \Psi_g(\nu)) = h(\mu, \nu)$. -/
theorem hilbertProjDist_boltzmannGibbs_eq {g : E → ℝ} (hg : Measurable g)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hgb : ∀ x : E, c₁ ≤ g x ∧ g x ≤ c₂)
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    hilbertProjDist (boltzmannGibbs g μ) (boltzmannGibbs g ν) = hilbertProjDist μ ν := by
  have hg_bm : IsBoundedMeasurable g :=
    ⟨hg, max |c₁| |c₂|, fun x ↦ by
      rw [abs_of_pos (hc₁.trans_le (hgb x).1)]
      exact (hgb x).2.trans ((le_abs_self c₂).trans (le_max_right _ _))⟩
  have hpos_iff : ∀ (ρ : Measure E) [IsFiniteMeasure ρ], (0 < measureEval ρ g ↔ ρ ≠ 0) := by
    intro ρ _
    refine ⟨fun h0 hρ0 ↦ by simp [hρ0] at h0, fun hρ0 ↦ ?_⟩
    have huniv : 0 < ρ.real Set.univ := lt_of_le_of_ne measureReal_nonneg fun heq ↦
      hρ0 (Measure.measure_univ_eq_zero.mp
        (((ENNReal.toReal_eq_zero_iff _).mp heq.symm).resolve_right (measure_ne_top ρ Set.univ)))
    have hge := measureEval_mono (μ := ρ) (integrable_const c₁) hg_bm.integrable_finite
      (fun x ↦ (hgb x).1)
    rw [measureEval_apply, integral_const, smul_eq_mul] at hge
    exact lt_of_lt_of_le (mul_pos huniv hc₁) hge
  have hzero_case : ∀ ρ : Measure E, [IsFiniteMeasure ρ] →
      hilbertProjDist (boltzmannGibbs g 0) (boltzmannGibbs g ρ) = hilbertProjDist 0 ρ := by
    intro ρ _
    by_cases hρ0 : ρ = 0
    · subst hρ0; simp
    · have : IsProbabilityMeasure (boltzmannGibbs g ρ) :=
        isProbabilityMeasure_boltzmannGibbs (fun x ↦ (hc₁.trans_le (hgb x).1).le)
          hg_bm.integrable_finite ((hpos_iff ρ).mpr hρ0)
      have hnot1 : ¬ ComparableMeasures (0 : Measure E) (boltzmannGibbs g ρ) := fun hc ↦
        IsProbabilityMeasure.ne_zero (boltzmannGibbs g ρ) (hc.eq_zero_iff.mp rfl)
      have hnot2 : ¬ ComparableMeasures (0 : Measure E) ρ := fun hc ↦ hρ0 (hc.eq_zero_iff.mp rfl)
      rw [boltzmannGibbs_zero_measure, hilbertProjDist_def, hilbertProjDist_def,
        hilbertProjEDist_eq_top_of_not_comparable hnot1,
        hilbertProjEDist_eq_top_of_not_comparable hnot2]
  by_cases hμ0 : μ = 0
  · subst hμ0; exact hzero_case ν
  · by_cases hν0 : ν = 0
    · subst hν0
      rw [hilbertProjDist_comm (boltzmannGibbs g μ), hilbertProjDist_comm μ]; exact hzero_case μ
    · rw [boltzmannGibbs_of_pos ((hpos_iff μ).mpr hμ0),
        boltzmannGibbs_of_pos ((hpos_iff ν).mpr hν0),
        hilbertProjDist_smul_left (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
          (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ((hpos_iff μ).mpr hμ0)).ne'),
        hilbertProjDist_smul_right (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
          (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ((hpos_iff ν).mpr hν0)).ne'),
        hilbertProjDist_def, hilbertProjDist_def, hilbertProjEDist_withDensity_eq hg hc₁ hgb]

/-- Non-expansiveness of the Boltzmann–Gibbs operator under Hilbert's projective pseudometric:
$h(\Psi_g(\mu), \Psi_g(\nu)) \le h(\mu, \nu)$. -/
theorem hilbertProjDist_boltzmannGibbs_le {g : E → ℝ} (hg : Measurable g)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hgb : ∀ x : E, c₁ ≤ g x ∧ g x ≤ c₂)
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    hilbertProjDist (boltzmannGibbs g μ) (boltzmannGibbs g ν) ≤ hilbertProjDist μ ν :=
  (hilbertProjDist_boltzmannGibbs_eq hg hc₁ hgb μ ν).le

/-- Sharp Bayes update contraction under a projective mixing Markov kernel and strictly positive
likelihood potential $g$: for comparable finite measures $\mu, \nu$,
$h(\Psi_g(K \circ_m \mu), \Psi_g(K \circ_m \nu)) \le \frac{1 - \varepsilon^2}{1 + \varepsilon^2}\,
h(\mu, \nu)$. -/
theorem IsProjectiveMixingKernel.hilbertProjDist_boltzmannGibbs_bind_le_sharp
    {K : Kernel E E} [IsMarkovKernel K] {ε : ℝ} {lam : Measure E}
    (hK : IsProjectiveMixingKernel K ε lam) {g : E → ℝ} (hg : Measurable g)
    {εQ : ℝ} (hεQ0 : 0 < εQ) (hgb : ∀ x : E, εQ ≤ g x ∧ g x ≤ 1)
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hcomp : ComparableMeasures μ ν) :
    hilbertProjDist (boltzmannGibbs g (K ∘ₘ μ)) (boltzmannGibbs g (K ∘ₘ ν)) ≤
      ((1 - ε ^ 2) / (1 + ε ^ 2)) * hilbertProjDist μ ν :=
  (hilbertProjDist_boltzmannGibbs_le hg hεQ0 hgb (K ∘ₘ μ) (K ∘ₘ ν)).trans
    (hK.hilbertProjDist_bind_le hcomp)

/-- Bayes update contraction in Le Gland–Oudjane form: for a projective mixing Markov kernel
with constant $\varepsilon \in (0, 1]$ and measurable likelihood $g(x) \in [\varepsilon_Q, 1]$,
$h(\Psi_g(K \circ_m \mu), \Psi_g(K \circ_m \nu)) \le
\frac{1 - \varepsilon^2 \varepsilon_Q}{1 + \varepsilon^2 \varepsilon_Q}\,h(\mu, \nu)$. -/
theorem IsProjectiveMixingKernel.hilbertProjDist_boltzmannGibbs_bind_le
    {K : Kernel E E} [IsMarkovKernel K] {ε : ℝ} {lam : Measure E}
    (hK : IsProjectiveMixingKernel K ε lam) {g : E → ℝ} (hg : Measurable g)
    {εQ : ℝ} (hεQ0 : 0 < εQ) (hεQ1 : εQ ≤ 1) (hgb : ∀ x : E, εQ ≤ g x ∧ g x ≤ 1)
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hcomp : ComparableMeasures μ ν) :
    hilbertProjDist (boltzmannGibbs g (K ∘ₘ μ)) (boltzmannGibbs g (K ∘ₘ ν)) ≤
      ((1 - ε ^ 2 * εQ) / (1 + ε ^ 2 * εQ)) * hilbertProjDist μ ν := by
  have hle_param : ε ^ 2 * εQ ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
  have hle_rate : (1 - ε ^ 2) / (1 + ε ^ 2) ≤ (1 - ε ^ 2 * εQ) / (1 + ε ^ 2 * εQ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  exact (hK.hilbertProjDist_boltzmannGibbs_bind_le_sharp hg hεQ0 hgb hcomp).trans
    (mul_le_mul_of_nonneg_right hle_rate (hilbertProjDist_nonneg μ ν))

/-- Comparability of Bayes-updated measures $\Psi_g(K \circ_m \mu)$ and $\Psi_g(K \circ_m \nu)$
for arbitrary probability measures $\mu, \nu$ under a projective mixing Markov kernel and strictly
positive bounded potential $g$. -/
theorem IsProjectiveMixingKernel.comparableMeasures_boltzmannGibbs_bind
    {K : Kernel E E} [IsMarkovKernel K] {ε : ℝ} {lam : Measure E}
    (hK : IsProjectiveMixingKernel K ε lam) {g : E → ℝ} (hg : Measurable g)
    {εQ : ℝ} (hεQ0 : 0 < εQ) (hgb : ∀ x : E, εQ ≤ g x ∧ g x ≤ 1)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ComparableMeasures (boltzmannGibbs g (K ∘ₘ μ)) (boltzmannGibbs g (K ∘ₘ ν)) := by
  have hg_bm : IsBoundedMeasurable g :=
    ⟨hg, 1, fun x ↦ by rw [abs_of_pos (hεQ0.trans_le (hgb x).1)]; exact (hgb x).2⟩
  have hpos_eval : ∀ (ρ : Measure E) [IsProbabilityMeasure ρ], 0 < measureEval (K ∘ₘ ρ) g := by
    intro ρ _
    have hge := measureEval_mono (μ := K ∘ₘ ρ) (integrable_const εQ) hg_bm.integrable_finite
      (fun x ↦ (hgb x).1)
    rw [measureEval_const] at hge; exact hεQ0.trans_le hge
  rw [boltzmannGibbs_of_pos (hpos_eval μ), boltzmannGibbs_of_pos (hpos_eval ν),
    comparableMeasures_smul_left (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (hpos_eval μ)).ne'),
    comparableMeasures_smul_right (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (hpos_eval ν)).ne')]
  rcases hK.comparableMeasures_bind μ ν with ⟨a, b, ha, hab, hbounds⟩
  exact ⟨a, b, ha, hab, fun A hA ↦ withDensity_between_of_between hbounds hA⟩

/-- One-step projective diameter reset bound for Bayes-updated probability measures without prior
comparability:
$h(\Psi_g(K \circ_m \mu), \Psi_g(K \circ_m \nu)) \le \log(1 / (\varepsilon^2 \varepsilon_Q)^2)$. -/
theorem IsProjectiveMixingKernel.hilbertProjDist_boltzmannGibbs_bind_le_of_prob
    {K : Kernel E E} [IsMarkovKernel K] {ε : ℝ} {lam : Measure E}
    (hK : IsProjectiveMixingKernel K ε lam) {g : E → ℝ} (hg : Measurable g)
    {εQ : ℝ} (hεQ0 : 0 < εQ) (hεQ1 : εQ ≤ 1) (hgb : ∀ x : E, εQ ≤ g x ∧ g x ≤ 1)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hilbertProjDist (boltzmannGibbs g (K ∘ₘ μ)) (boltzmannGibbs g (K ∘ₘ ν)) ≤
      Real.log (1 / (ε ^ 2 * εQ) ^ 2) := by
  have hε0 : 0 < ε := hK.1
  refine (hilbertProjDist_boltzmannGibbs_le hg hεQ0 hgb (K ∘ₘ μ) (K ∘ₘ ν)).trans
    ((hK.hilbertProjDist_bind_le_four_mul_log_inv μ ν).trans ?_)
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, ← Real.log_pow]
  refine Real.log_le_log (by positivity) ?_
  rw [le_div_iff₀ (by positivity)]
  have hεQ_sq : εQ ^ 2 ≤ 1 := by nlinarith
  have hcancel : ε⁻¹ ^ 4 * (ε ^ 2 * εQ) ^ 2 = εQ ^ 2 := by field_simp [hε0.ne']
  linarith

end BirkhoffAndBoltzmannGibbs

end ProbabilityTheory
