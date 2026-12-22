module

public import PaperLib.Topology.MetricSpace.BoundedLipschitz
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Bounded-Lipschitz Metric, Pushforward Comparison, Weak Convergence, and $L^p$ Interpolation

This module develops the bounded-Lipschitz ($F$-metric) distance `MeasureTheory.boundedLipDist`
on finite Borel measures over pseudometric spaces, quantitative pushforward and almost-bijective
area/Jacobian comparison estimates, equivalence with weak convergence on compact spaces, and
uniform $L^\infty$ plus mass $L^1 \leftrightarrow L^p$ interpolation.

## Main declarations

- `MeasureTheory.boundedLipDist`, `MeasureTheory.integrable_of_mem_lipschitzUnitSet`,
  `MeasureTheory.bddAbove_boundedLipDist_set`, `MeasureTheory.boundedLipDist_triangle`,
  `MeasureTheory.abs_integral_sub_le_boundedLipDist`,
  `MeasureTheory.abs_integral_sub_le_of_mem_lipschitzBoundedBySet`,
  `MeasureTheory.boundedLipDist_le_of_forall`,
  `MeasureTheory.boundedLipDist_le_add_measureReal_univ`,
  `MeasureTheory.eq_of_boundedLipDist_eq_zero`, `MeasureTheory.boundedLipDist_eq_zero_iff`,
  `MeasureTheory.integral_eq_of_boundedLipDist_eq_zero`.
- `MeasureTheory.boundedLipDist_map_le`, `MeasureTheory.boundedLipDist_map_le_integral_dist`,
  `MeasureTheory.boundedLipDist_map_le_of_almost_bijective`.
- `MeasureTheory.tendsto_integral_of_tendsto_boundedLipDist`,
  `MeasureTheory.tendsto_boundedLipDist_of_tendsto_integral`,
  `MeasureTheory.tendsto_boundedLipDist_iff_tendsto_integral`.
- `MeasureTheory.tendsto_integral_rpow_iff_tendsto_integral_of_bounded`,
  `MeasureTheory.boundedLipDist_dirac_dirac`.

## References

* Yang Li, *Quantitative Thomas-Yau uniqueness*, arXiv:2207.08047 (2022) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open Filter Function Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace MeasureTheory

private lemma abs_add_three_le (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| :=
  (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

private lemma abs_integral_le_mul_measureReal_univ {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ} {r : ℝ} (hr : 0 ≤ r) (hf : ∀ x, |f x| ≤ r) :
    |∫ x, f x ∂μ| ≤ r * μ.real Set.univ := by
  by_cases hint : Integrable f μ
  · calc |∫ x, f x ∂μ|
        ≤ ∫ x, |f x| ∂μ := by simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm f
      _ ≤ ∫ _, r ∂μ := integral_mono hint.abs (integrable_const r) hf
      _ = r * μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
  · rw [integral_undef hint, abs_zero]; exact mul_nonneg hr measureReal_nonneg

private lemma abs_integral_sub_le_of_approx {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f g : X → ℝ}
    (hfμ : Integrable f μ) (hfν : Integrable f ν) (hgμ : Integrable g μ) (hgν : Integrable g ν)
    {δ : ℝ} (hδ : 0 ≤ δ) (hfg : ∀ x, |f x - g x| ≤ δ) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤
      δ * (μ.real Set.univ + ν.real Set.univ) + |∫ x, g x ∂μ - ∫ x, g x ∂ν| := by
  have hsplit : ∫ x, f x ∂μ - ∫ x, f x ∂ν =
      (∫ x, (f x - g x) ∂μ) + (∫ x, g x ∂μ - ∫ x, g x ∂ν) + (∫ x, (g x - f x) ∂ν) := by
    rw [integral_sub hfμ hgμ, integral_sub hgν hfν]; ring
  have herr_μ : |∫ x, (f x - g x) ∂μ| ≤ δ * μ.real Set.univ :=
    abs_integral_le_mul_measureReal_univ hδ hfg
  have herr_ν : |∫ x, (g x - f x) ∂ν| ≤ δ * ν.real Set.univ :=
    abs_integral_le_mul_measureReal_univ hδ fun x ↦ by rw [abs_sub_comm]; exact hfg x
  rw [hsplit]
  exact (abs_add_three_le _ _ _).trans (by linarith)

/-! ### Bounded-Lipschitz $F$-Metric on Pseudometric Spaces -/

section BoundedLipDistBasic

variable {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]

/-- The bounded-Lipschitz ($F$-metric) distance between two measures `μ` and `ν` on a pseudometric
measurable space `Z`, defined as
$\sup_{f \in \mathrm{Lip}_1^1(Z)} |\int f\,d\mu - \int f\,d\nu|$. -/
noncomputable def boundedLipDist (μ ν : Measure Z) : ℝ :=
  sSup { r : ℝ | ∃ f ∈ Metric.lipschitzUnitSet Z, r = |∫ z, f z ∂μ - ∫ z, f z ∂ν| }

/-- Definitional unfolding of `MeasureTheory.boundedLipDist`. -/
lemma boundedLipDist_def (μ ν : Measure Z) :
    boundedLipDist μ ν =
      sSup { r : ℝ | ∃ f ∈ Metric.lipschitzUnitSet Z, r = |∫ z, f z ∂μ - ∫ z, f z ∂ν| } := rfl

private lemma zero_mem_boundedLipDist_set (μ ν : Measure Z) :
    (0 : ℝ) ∈ { r : ℝ | ∃ f ∈ Metric.lipschitzUnitSet Z, r = |∫ z, f z ∂μ - ∫ z, f z ∂ν| } :=
  ⟨0, Metric.zero_mem_lipschitzUnitSet, by simp⟩

/-- Every function in `Metric.lipschitzBoundedBySet Z ℓ r` is Bochner integrable with respect to any
finite measure on a pseudometric space with measurable open sets. -/
theorem integrable_of_mem_lipschitzBoundedBySet [OpensMeasurableSpace Z] {μ : Measure Z}
    [IsFiniteMeasure μ] {ℓ r : ℝ} {f : Z → ℝ} (hf : f ∈ Metric.lipschitzBoundedBySet Z ℓ r) :
    Integrable f μ :=
  .of_bound (Metric.continuous_of_mem_lipschitzSet hf.2).aestronglyMeasurable r
    (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using hf.1 z)

/-- Every function in `Metric.lipschitzUnitSet Z` is Bochner integrable with respect to any finite
measure on a pseudometric space with measurable open sets. -/
theorem integrable_of_mem_lipschitzUnitSet [OpensMeasurableSpace Z] {μ : Measure Z}
    [IsFiniteMeasure μ] {f : Z → ℝ} (hf : f ∈ Metric.lipschitzUnitSet Z) :
    Integrable f μ :=
  integrable_of_mem_lipschitzBoundedBySet (Metric.lipschitzUnitSet_def Z ▸ hf)

/-- Every element of the defining set of `MeasureTheory.boundedLipDist μ ν` for finite measures `μ`
and `ν` is bounded above by `μ.real Set.univ + ν.real Set.univ`. -/
theorem le_add_measureReal_univ_of_mem_boundedLipDist_set (μ ν : Measure Z)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {r : ℝ}
    (hr : r ∈ { r : ℝ | ∃ f ∈ Metric.lipschitzUnitSet Z, r = |∫ z, f z ∂μ - ∫ z, f z ∂ν| }) :
    r ≤ μ.real Set.univ + ν.real Set.univ := by
  rcases hr with ⟨f, hf, rfl⟩
  have hfb := (Metric.mem_lipschitzUnitSet_iff.mp hf).1
  calc |∫ z, f z ∂μ - ∫ z, f z ∂ν|
      ≤ |∫ z, f z ∂μ| + |∫ z, f z ∂ν| := abs_sub _ _
    _ ≤ 1 * μ.real Set.univ + 1 * ν.real Set.univ :=
        add_le_add (abs_integral_le_mul_measureReal_univ zero_le_one hfb)
          (abs_integral_le_mul_measureReal_univ zero_le_one hfb)
    _ = μ.real Set.univ + ν.real Set.univ := by ring

/-- The defining supremum set of `MeasureTheory.boundedLipDist μ ν` is bounded above (by
`μ.real Set.univ + ν.real Set.univ`) whenever `μ` and `ν` are finite measures. -/
theorem bddAbove_boundedLipDist_set (μ ν : Measure Z) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    BddAbove { r : ℝ | ∃ f ∈ Metric.lipschitzUnitSet Z, r = |∫ z, f z ∂μ - ∫ z, f z ∂ν| } :=
  ⟨μ.real Set.univ + ν.real Set.univ,
    fun _ hr ↦ le_add_measureReal_univ_of_mem_boundedLipDist_set μ ν hr⟩

/-- Nonnegativity of `MeasureTheory.boundedLipDist`: $0 \le d_{\mathrm{BL}}(\mu, \nu)$. -/
theorem boundedLipDist_nonneg (μ ν : Measure Z) : 0 ≤ boundedLipDist μ ν :=
  boundedLipDist_def μ ν ▸ Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ abs_nonneg _

/-- Self-distance vanishes: $d_{\mathrm{BL}}(\mu, \mu) = 0$. -/
@[simp, grind =]
theorem boundedLipDist_self (μ : Measure Z) : boundedLipDist μ μ = 0 :=
  le_antisymm (boundedLipDist_def μ μ ▸ csSup_le ⟨0, zero_mem_boundedLipDist_set μ μ⟩
    fun _ ⟨_, _, hr⟩ ↦ by simp [hr]) (boundedLipDist_nonneg μ μ)

/-- Symmetry of `MeasureTheory.boundedLipDist`: $d_{\mathrm{BL}}(\mu, \nu) =
d_{\mathrm{BL}}(\nu, \mu)$. -/
theorem boundedLipDist_comm (μ ν : Measure Z) : boundedLipDist μ ν = boundedLipDist ν μ := by
  simp_rw [boundedLipDist_def, abs_sub_comm]

/-- On an empty ambient space, `MeasureTheory.boundedLipDist` vanishes identically. -/
@[simp]
theorem boundedLipDist_of_isEmpty [IsEmpty Z] (μ ν : Measure Z) : boundedLipDist μ ν = 0 :=
  le_antisymm (boundedLipDist_def μ ν ▸ csSup_le ⟨0, zero_mem_boundedLipDist_set μ ν⟩
    fun _ ⟨_, _, hr⟩ ↦ by simp [hr, integral_of_isEmpty]) (boundedLipDist_nonneg μ ν)

/-- Universal upper bound criterion for `MeasureTheory.boundedLipDist`: if every
`f ∈ Metric.lipschitzUnitSet Z` satisfies `|∫ f dμ - ∫ f dν| ≤ C`, then `boundedLipDist μ ν ≤ C`. -/
theorem boundedLipDist_le_of_forall {μ ν : Measure Z} {C : ℝ}
    (h : ∀ f ∈ Metric.lipschitzUnitSet Z, |∫ z, f z ∂μ - ∫ z, f z ∂ν| ≤ C) :
    boundedLipDist μ ν ≤ C :=
  boundedLipDist_def μ ν ▸
    csSup_le ⟨0, zero_mem_boundedLipDist_set μ ν⟩ fun _ ⟨f, hf, hr⟩ ↦ hr ▸ h f hf

/-- Total-mass upper bound $d_{\mathrm{BL}}(\mu, \nu) \le \mu(Z) + \nu(Z)$ for finite measures. -/
theorem boundedLipDist_le_add_measureReal_univ (μ ν : Measure Z)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    boundedLipDist μ ν ≤ μ.real Set.univ + ν.real Set.univ :=
  boundedLipDist_le_of_forall fun f hf ↦
    le_add_measureReal_univ_of_mem_boundedLipDist_set μ ν ⟨f, hf, rfl⟩

/-- Pairing bound against `f ∈ Metric.lipschitzUnitSet Z` for finite measures `μ` and `ν`. -/
theorem abs_integral_sub_le_boundedLipDist {μ ν : Measure Z}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : Z → ℝ} (hf : f ∈ Metric.lipschitzUnitSet Z) :
    |∫ z, f z ∂μ - ∫ z, f z ∂ν| ≤ boundedLipDist μ ν :=
  le_csSup (bddAbove_boundedLipDist_set μ ν) ⟨f, hf, rfl⟩

/-- Difference of total masses is bounded by `MeasureTheory.boundedLipDist`:
$|\mu(Z) - \nu(Z)| \le d_{\mathrm{BL}}(\mu, \nu)$. -/
theorem abs_measureReal_univ_sub_le_boundedLipDist (μ ν : Measure Z)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    |μ.real Set.univ - ν.real Set.univ| ≤ boundedLipDist μ ν := by
  have h1 : (fun _ : Z ↦ (1 : ℝ)) ∈ Metric.lipschitzUnitSet Z :=
    Metric.lipschitzUnitSet_def Z ▸ Metric.const_mem_lipschitzBoundedBySet zero_le_one (by norm_num)
  simpa using abs_integral_sub_le_boundedLipDist (μ := μ) (ν := ν) h1

/-- Rescaled pairing bound: for any `f ∈ Metric.lipschitzBoundedBySet Z ℓ r` and finite measures
`μ, ν`, one has $|\int f\,d\mu - \int f\,d\nu| \le \max(\ell, r)\,d_{\mathrm{BL}}(\mu, \nu)$. -/
theorem abs_integral_sub_le_of_mem_lipschitzBoundedBySet {μ ν : Measure Z}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ℓ r : ℝ} {f : Z → ℝ}
    (hf : f ∈ Metric.lipschitzBoundedBySet Z ℓ r) :
    |∫ z, f z ∂μ - ∫ z, f z ∂ν| ≤ max ℓ r * boundedLipDist μ ν := by
  let c : ℝ := max ℓ r
  rcases lt_or_ge 0 c with hc | hc
  · have hmem : c⁻¹ • f ∈ Metric.lipschitzUnitSet Z := by
      refine Metric.lipschitzUnitSet_def Z ▸ Metric.lipschitzBoundedBySet_mono ?_ ?_
        (Metric.smul_mem_lipschitzBoundedBySet c⁻¹ hf) <;> rw [abs_of_pos (inv_pos.mpr hc)]
      · exact (inv_mul_le_iff₀ hc).mpr ((le_max_left ℓ r).trans_eq (mul_one c).symm)
      · exact (inv_mul_le_iff₀ hc).mpr ((le_max_right ℓ r).trans_eq (mul_one c).symm)
    have hpair := abs_integral_sub_le_boundedLipDist (μ := μ) (ν := ν) hmem
    simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul, ← mul_sub, abs_mul,
      abs_of_pos (inv_pos.mpr hc)] at hpair
    exact (inv_mul_le_iff₀ hc).mp hpair
  · by_cases hZ : Nonempty Z
    · obtain ⟨z₀⟩ := hZ
      have hr0 : r = 0 := le_antisymm ((le_max_right ℓ r).trans hc) ((abs_nonneg _).trans (hf.1 z₀))
      have hc0 : c = 0 := le_antisymm hc (hr0 ▸ le_max_right ℓ r)
      have hf0 : f = 0 := funext fun z ↦ abs_nonpos_iff.mp (hr0 ▸ hf.1 z)
      simp [hf0, c, hc0]
    · have : IsEmpty Z := not_nonempty_iff.mp hZ; simp [integral_of_isEmpty]

/-- Triangle inequality for `MeasureTheory.boundedLipDist` on finite measures:
$d_{\mathrm{BL}}(\mu, \eta) \le d_{\mathrm{BL}}(\mu, \nu) + d_{\mathrm{BL}}(\nu, \eta)$. -/
theorem boundedLipDist_triangle (μ ν η : Measure Z)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure η] :
    boundedLipDist μ η ≤ boundedLipDist μ ν + boundedLipDist ν η :=
  boundedLipDist_le_of_forall fun f hf ↦ by
    calc |∫ z, f z ∂μ - ∫ z, f z ∂η|
        = |(∫ z, f z ∂μ - ∫ z, f z ∂ν) + (∫ z, f z ∂ν - ∫ z, f z ∂η)| := by ring_nf
      _ ≤ |∫ z, f z ∂μ - ∫ z, f z ∂ν| + |∫ z, f z ∂ν - ∫ z, f z ∂η| := abs_add_le _ _
      _ ≤ boundedLipDist μ ν + boundedLipDist ν η :=
          add_le_add (abs_integral_sub_le_boundedLipDist hf) (abs_integral_sub_le_boundedLipDist hf)

private lemma boundedLipDist_smul_le (c : ℝ≥0) (μ ν : Measure Z)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    boundedLipDist (c • μ) (c • ν) ≤ (c : ℝ) * boundedLipDist μ ν :=
  boundedLipDist_le_of_forall fun f hf ↦ by
    simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, ← mul_sub, abs_mul,
      abs_of_nonneg (NNReal.coe_nonneg c)]
    exact mul_le_mul_of_nonneg_left (abs_integral_sub_le_boundedLipDist hf) (NNReal.coe_nonneg c)

/-- Positive scalar homogeneity: $d_{\mathrm{BL}}(c\mu, c\nu) = c\,d_{\mathrm{BL}}(\mu, \nu)$ for
`c : ℝ≥0` and finite measures `μ, ν`. -/
@[simp]
theorem boundedLipDist_smul (c : ℝ≥0) (μ ν : Measure Z) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    boundedLipDist (c • μ) (c • ν) = (c : ℝ) * boundedLipDist μ ν := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · refine le_antisymm (boundedLipDist_smul_le c μ ν) ?_
    have hinv := boundedLipDist_smul_le c⁻¹ (c • μ) (c • ν)
    rw [inv_smul_smul₀ hc, inv_smul_smul₀ hc] at hinv
    have hc_pos : 0 < (c : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
    exact (mul_le_mul_of_nonneg_left hinv hc_pos.le).trans_eq
      (by rw [NNReal.coe_inv, mul_inv_cancel_left₀ hc_pos.ne'])

end BoundedLipDistBasic

/-! ### Measure Extensionality and Pushforward Comparison Estimates -/

section ExtAndPushforward

variable {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]

/-- **Definiteness of `MeasureTheory.boundedLipDist` on pseudometric Borel spaces.** If two finite
Borel measures `μ` and `ν` on `Z` satisfy `boundedLipDist μ ν = 0`, then `μ = ν`. -/
theorem eq_of_boundedLipDist_eq_zero [BorelSpace Z] {μ ν : Measure Z}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : boundedLipDist μ ν = 0) : μ = ν := by
  have hclosed : ∀ F : Set Z, IsClosed F → μ F = ν F := fun F hF ↦ by
    have h_eq : ∀ n : ℕ,
        ∫ z, (thickenedIndicator (Nat.one_div_pos_of_nat (n := n)) F z : ℝ) ∂μ =
          ∫ z, (thickenedIndicator (Nat.one_div_pos_of_nat (n := n)) F z : ℝ) ∂ν := fun n ↦ by
      let δ : ℝ := 1 / ((n : ℝ) + 1)
      have hδ : 0 < δ := Nat.one_div_pos_of_nat
      let g : Z → ℝ := fun z ↦ (thickenedIndicator hδ F z : ℝ)
      have hg : g ∈ Metric.lipschitzBoundedBySet Z δ⁻¹ 1 :=
        Metric.mem_lipschitzBoundedBySet_iff.mpr
          ⟨fun z ↦ by rw [abs_of_nonneg (NNReal.coe_nonneg _)]; exact_mod_cast
              thickenedIndicator_le_one hδ F z,
            fun x y ↦ by simpa [g, Real.dist_eq, NNReal.dist_eq, Real.coe_toNNReal δ hδ.le] using
              (lipschitzWith_thickenedIndicator hδ F).dist_le_mul x y⟩
      have hsub := abs_integral_sub_le_of_mem_lipschitzBoundedBySet (μ := μ) (ν := ν) hg
      rw [h, mul_zero] at hsub
      exact sub_eq_zero.mp (abs_nonpos_iff.mp hsub)
    have hlim_μ := tendsto_integral_thickenedIndicator_of_isClosed μ hF
      (fun n ↦ Nat.one_div_pos_of_nat (n := n)) tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim_ν := tendsto_integral_thickenedIndicator_of_isClosed ν hF
      (fun n ↦ Nat.one_div_pos_of_nat (n := n)) tendsto_one_div_add_atTop_nhds_zero_nat
    simp_rw [h_eq] at hlim_μ
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ F) (measure_ne_top ν F)).mp
      (tendsto_nhds_unique hlim_μ hlim_ν)
  refine ext_of_generate_finite _ ?_ isPiSystem_isClosed (fun F hF ↦ hclosed F hF)
    (hclosed Set.univ isClosed_univ)
  rw [BorelSpace.measurable_eq (α := Z), borel_eq_generateFrom_isClosed]

/-- On any pseudometric Borel space, `boundedLipDist μ ν = 0` for finite measures `μ, ν` if and only
if `μ = ν`. -/
@[simp, grind =]
theorem boundedLipDist_eq_zero_iff [BorelSpace Z] {μ ν : Measure Z}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    boundedLipDist μ ν = 0 ↔ μ = ν :=
  ⟨eq_of_boundedLipDist_eq_zero, fun h ↦ h ▸ boundedLipDist_self μ⟩

/-- Strict positivity characterization of `MeasureTheory.boundedLipDist` for finite Borel
measures. -/
theorem boundedLipDist_pos_iff [BorelSpace Z] {μ ν : Measure Z}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : 0 < boundedLipDist μ ν ↔ μ ≠ ν := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, boundedLipDist_eq_zero_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨boundedLipDist_nonneg μ ν, h⟩⟩

/-- If `boundedLipDist μ ν = 0` for finite Borel measures on `Z`, then `μ` and `ν` assign the same
Bochner integral to every continuous function `f : C(Z, ℝ)`. -/
theorem integral_eq_of_boundedLipDist_eq_zero [BorelSpace Z] {μ ν : Measure Z}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : boundedLipDist μ ν = 0) (f : C(Z, ℝ)) :
    ∫ z, f z ∂μ = ∫ z, f z ∂ν := by rw [eq_of_boundedLipDist_eq_zero h]

omit [MeasurableSpace Z] in
private lemma integrable_min_two_dist {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {Φ Ψ : X → Z} (hd : AEStronglyMeasurable (fun x ↦ dist (Φ x) (Ψ x)) μ) :
    Integrable (fun x ↦ min 2 (dist (Φ x) (Ψ x))) μ :=
  .of_bound ((continuous_const.min continuous_id).comp_aestronglyMeasurable hd) 2
    (ae_of_all _ fun _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by norm_num) dist_nonneg)]
      exact min_le_left 2 _)

private lemma integrable_comp_of_mem_lipschitzUnitSet [OpensMeasurableSpace Z]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : Z → ℝ}
    (hf : f ∈ Metric.lipschitzUnitSet Z) {φ : X → Z} (hφ : Measurable φ) :
    Integrable (fun x ↦ f (φ x)) μ :=
  .of_bound (((Metric.continuous_of_mem_lipschitzSet hf.2).measurable).comp hφ).aestronglyMeasurable
    1 (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hf.1 (φ x))

/-- Truncated pushforward bound for `MeasureTheory.boundedLipDist` on an arbitrary pseudometric
space with measurable open sets, assuming `x ↦ dist (Φ x) (Ψ x)` is a.e. strongly measurable:
$d_{\mathrm{BL}}(\Phi_\#\mu, \Psi_\#\mu) \le \int \min(2, d(\Phi(x), \Psi(x)))\,d\mu$. -/
theorem boundedLipDist_map_le_of_aestronglyMeasurable [OpensMeasurableSpace Z]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {Φ Ψ : X → Z}
    (hΦ : Measurable Φ) (hΨ : Measurable Ψ)
    (hd : AEStronglyMeasurable (fun x ↦ dist (Φ x) (Ψ x)) μ) :
    boundedLipDist (μ.map Φ) (μ.map Ψ) ≤ ∫ x, min 2 (dist (Φ x) (Ψ x)) ∂μ := by
  refine boundedLipDist_le_of_forall fun f hf ↦ ?_
  have hf_meas : Measurable f := (Metric.continuous_of_mem_lipschitzSet hf.2).measurable
  have hfΦ_int := integrable_comp_of_mem_lipschitzUnitSet (μ := μ) hf hΦ
  have hfΨ_int := integrable_comp_of_mem_lipschitzUnitSet (μ := μ) hf hΨ
  rw [integral_map hΦ.aemeasurable hf_meas.aestronglyMeasurable,
    integral_map hΨ.aemeasurable hf_meas.aestronglyMeasurable, ← integral_sub hfΦ_int hfΨ_int]
  calc |∫ x, (f (Φ x) - f (Ψ x)) ∂μ|
      ≤ ∫ x, |f (Φ x) - f (Ψ x)| ∂μ := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun x ↦ f (Φ x) - f (Ψ x))
    _ ≤ ∫ x, min 2 (dist (Φ x) (Ψ x)) ∂μ :=
        integral_mono (hfΦ_int.sub hfΨ_int).abs (integrable_min_two_dist hd) fun x ↦ le_min
          ((abs_sub _ _).trans (by linarith [hf.1 (Φ x), hf.1 (Ψ x)]))
          ((Metric.mem_lipschitzUnitSet_iff.mp hf).2 (Φ x) (Ψ x))

/-- Truncated pushforward bound for `MeasureTheory.boundedLipDist` when `Z` is second-countable:
for measurable `Φ, Ψ : X → Z` on a finite measure space `(X, μ)`,
$d_{\mathrm{BL}}(\Phi_\#\mu, \Psi_\#\mu) \le \int \min(2, d(\Phi(x), \Psi(x)))\,d\mu$. -/
theorem boundedLipDist_map_le [OpensMeasurableSpace Z] [SecondCountableTopology Z]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {Φ Ψ : X → Z}
    (hΦ : Measurable Φ) (hΨ : Measurable Ψ) :
    boundedLipDist (μ.map Φ) (μ.map Ψ) ≤ ∫ x, min 2 (dist (Φ x) (Ψ x)) ∂μ :=
  boundedLipDist_map_le_of_aestronglyMeasurable hΦ hΨ (hΦ.dist hΨ).aestronglyMeasurable

/-- Untruncated $L^1$-pushforward bound for `MeasureTheory.boundedLipDist` on an arbitrary
pseudometric space with measurable open sets: when `x ↦ dist (Φ x) (Ψ x)` is integrable,
$d_{\mathrm{BL}}(\Phi_\#\mu, \Psi_\#\mu) \le \int d(\Phi(x), \Psi(x))\,d\mu$. -/
theorem boundedLipDist_map_le_integral_dist [OpensMeasurableSpace Z]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {Φ Ψ : X → Z}
    (hΦ : Measurable Φ) (hΨ : Measurable Ψ) (hd : Integrable (fun x ↦ dist (Φ x) (Ψ x)) μ) :
    boundedLipDist (μ.map Φ) (μ.map Ψ) ≤ ∫ x, dist (Φ x) (Ψ x) ∂μ :=
  (boundedLipDist_map_le_of_aestronglyMeasurable hΦ hΨ hd.aestronglyMeasurable).trans
    (integral_mono (integrable_min_two_dist hd.aestronglyMeasurable) hd fun _ ↦ min_le_right 2 _)

/-- **Almost-bijective pushforward $F$-metric bound.** Let `(L, μL)` and `(L', μL')` be finite
measure spaces, `ΦL : L → Z` and `ΦL' : L' → Z` measurable maps into `Z`, `E ⊆ L` and `E₁' ⊆ L'`
measurable exceptional sets, `π : L' → L` a measurable projection, and `J : L' → ℝ` a Jacobian
integrable on `(π ⁻¹' E)ᶜ` satisfying the change-of-variables identity
`∫ p in Eᶜ, g p ∂μL = ∫ q in (π ⁻¹' E)ᶜ, g (π q) * J q ∂μL'` for every bounded measurable
`g : L → ℝ`. Whenever `q ↦ dist (ΦL' q) (ΦL (π q))` is integrable on `(π ⁻¹' E ∪ E₁')ᶜ`, one has
$$d_{\mathrm{BL}}(\Phi_{L\#}\mu_L, \Phi_{L'\#}\mu_{L'})
  \le \mu_L(E) + \mu_{L'}(\pi^{-1}(E)) + 2\mu_{L'}(E_1')
    + \int_{(\pi^{-1}(E) \cup E_1')^c} d(\Phi_{L'}(q), \Phi_L(\pi(q)))\,d\mu_{L'}
    + \int_{\pi^{-1}(E)^c} |1 - J(q)|\,d\mu_{L'}.$$ -/
theorem boundedLipDist_map_le_of_almost_bijective [OpensMeasurableSpace Z]
    {L L' : Type*} [MeasurableSpace L] [MeasurableSpace L']
    {μL : Measure L} {μL' : Measure L'} [IsFiniteMeasure μL] [IsFiniteMeasure μL']
    {ΦL : L → Z} {ΦL' : L' → Z} (hΦL : Measurable ΦL) (hΦL' : Measurable ΦL')
    {E : Set L} {E₁' : Set L'} (hE : MeasurableSet E) (hE₁' : MeasurableSet E₁')
    {π : L' → L} (hπ : Measurable π) {J : L' → ℝ} (hJ : IntegrableOn J (π ⁻¹' E)ᶜ μL')
    (hd : IntegrableOn (fun q ↦ dist (ΦL' q) (ΦL (π q))) (π ⁻¹' E ∪ E₁')ᶜ μL')
    (harea : ∀ g : L → ℝ, Measurable g → (∃ M, ∀ p, |g p| ≤ M) →
      ∫ p in Eᶜ, g p ∂μL = ∫ q in (π ⁻¹' E)ᶜ, g (π q) * J q ∂μL') :
    boundedLipDist (μL.map ΦL) (μL'.map ΦL') ≤
      μL.real E + μL'.real (π ⁻¹' E) + 2 * μL'.real E₁' +
        (∫ q in (π ⁻¹' E ∪ E₁')ᶜ, dist (ΦL' q) (ΦL (π q)) ∂μL') +
        ∫ q in (π ⁻¹' E)ᶜ, |1 - J q| ∂μL' := by
  refine boundedLipDist_le_of_forall fun f hf ↦ ?_
  have hf_meas : Measurable f := (Metric.continuous_of_mem_lipschitzSet hf.2).measurable
  have hfb : ∀ z, |f z| ≤ 1 := (Metric.mem_lipschitzUnitSet_iff.mp hf).1
  have hfL : ∀ x y, |f x - f y| ≤ dist x y := (Metric.mem_lipschitzUnitSet_iff.mp hf).2
  have hfΦL_int := integrable_comp_of_mem_lipschitzUnitSet (μ := μL) hf hΦL
  have hfΦL'_int := integrable_comp_of_mem_lipschitzUnitSet (μ := μL') hf hΦL'
  rw [integral_map hΦL.aemeasurable hf_meas.aestronglyMeasurable,
    integral_map hΦL'.aemeasurable hf_meas.aestronglyMeasurable,
    ← integral_add_compl hE hfΦL_int, ← integral_add_compl (hE.preimage hπ) hfΦL'_int,
    harea (fun p ↦ f (ΦL p)) (hf_meas.comp hΦL) ⟨1, fun p ↦ hfb (ΦL p)⟩]
  have hE_bound : |∫ p in E, f (ΦL p) ∂μL| ≤ μL.real E := by
    simpa [one_mul] using abs_integral_le_mul_measureReal_univ (μ := μL.restrict E) zero_le_one
      fun p ↦ hfb (ΦL p)
  have hpreE_bound : |∫ q in π ⁻¹' E, f (ΦL' q) ∂μL'| ≤ μL'.real (π ⁻¹' E) := by
    simpa [one_mul] using abs_integral_le_mul_measureReal_univ (μ := μL'.restrict (π ⁻¹' E))
      zero_le_one fun q ↦ hfb (ΦL' q)
  let μ' : Measure L' := μL'.restrict (π ⁻¹' E)ᶜ
  have hfπ_meas : Measurable (fun q ↦ f (ΦL (π q))) := hf_meas.comp (hΦL.comp hπ)
  have hfπ_all := integrable_comp_of_mem_lipschitzUnitSet (μ := μL') hf (hΦL.comp hπ)
  have hJ1_int : Integrable (fun q ↦ J q - 1) μ' := hJ.sub (integrable_const 1)
  have hfJ_int : Integrable (fun q ↦ f (ΦL (π q)) * J q) μ' :=
    hJ.bdd_mul hfπ_meas.aestronglyMeasurable
      (ae_of_all _ fun q ↦ by simpa [Real.norm_eq_abs] using hfb (ΦL (π q)))
  have hfJ1_int : Integrable (fun q ↦ f (ΦL (π q)) * (J q - 1)) μ' :=
    hJ1_int.bdd_mul hfπ_meas.aestronglyMeasurable
      (ae_of_all _ fun q ↦ by simpa [Real.norm_eq_abs] using hfb (ΦL (π q)))
  have hf'_int : Integrable (fun q ↦ f (ΦL' q)) μ' := hfΦL'_int.integrableOn
  have hdiff_int' : Integrable (fun q ↦ f (ΦL (π q)) - f (ΦL' q)) μ' :=
    hfπ_all.integrableOn.sub hf'_int
  have hdecomp : (∫ q, f (ΦL (π q)) * J q ∂μ') - (∫ q, f (ΦL' q) ∂μ') =
      (∫ q, f (ΦL (π q)) * (J q - 1) ∂μ') + ∫ q, (f (ΦL (π q)) - f (ΦL' q)) ∂μ' := by
    rw [← integral_sub hfJ_int hf'_int, ← integral_add hfJ1_int hdiff_int']
    congr 1 with q; ring
  have h1J_int : Integrable (fun q ↦ |1 - J q|) μ' := ((integrable_const 1).sub hJ).abs
  have hjac_bound : |∫ q, f (ΦL (π q)) * (J q - 1) ∂μ'| ≤ ∫ q in (π ⁻¹' E)ᶜ, |1 - J q| ∂μL' := by
    calc |∫ q, f (ΦL (π q)) * (J q - 1) ∂μ'|
        ≤ ∫ q, |f (ΦL (π q)) * (J q - 1)| ∂μ' := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun q ↦ f (ΦL (π q)) * (J q - 1))
      _ ≤ ∫ q, |1 - J q| ∂μ' := by
          refine integral_mono hfJ1_int.abs h1J_int fun q ↦ ?_
          rw [abs_mul, abs_sub_comm]
          exact mul_le_of_le_one_left (abs_nonneg _) (hfb (ΦL (π q)))
  have hsplit_diff : ∫ q, (f (ΦL (π q)) - f (ΦL' q)) ∂μ' =
      (∫ q in E₁', (f (ΦL (π q)) - f (ΦL' q)) ∂μ') +
        ∫ q in (π ⁻¹' E ∪ E₁')ᶜ, (f (ΦL (π q)) - f (ΦL' q)) ∂μL' := by
    rw [← integral_add_compl hE₁' hdiff_int']
    congr 1; rw [Measure.restrict_restrict hE₁'.compl, compl_union, inter_comm]
  have hE₁'_bound : |∫ q in E₁', (f (ΦL (π q)) - f (ΦL' q)) ∂μ'| ≤ 2 * μL'.real E₁' := by
    refine (abs_integral_le_mul_measureReal_univ (μ := μ'.restrict E₁') (by norm_num : (0 : ℝ) ≤ 2)
      fun q ↦ (abs_sub (f (ΦL (π q))) (f (ΦL' q))).trans
        (by linarith [hfb (ΦL (π q)), hfb (ΦL' q)])).trans (mul_le_mul_of_nonneg_left ?_
          (by norm_num))
    simp only [Measure.real_def, Measure.restrict_apply_univ, μ', Measure.restrict_apply hE₁']
    exact ENNReal.toReal_mono (measure_ne_top μL' E₁') (measure_mono inter_subset_left)
  have hgood_bound :
      |∫ q in (π ⁻¹' E ∪ E₁')ᶜ, (f (ΦL (π q)) - f (ΦL' q)) ∂μL'| ≤
        ∫ q in (π ⁻¹' E ∪ E₁')ᶜ, dist (ΦL' q) (ΦL (π q)) ∂μL' := by
    calc |∫ q in (π ⁻¹' E ∪ E₁')ᶜ, (f (ΦL (π q)) - f (ΦL' q)) ∂μL'|
        ≤ ∫ q in (π ⁻¹' E ∪ E₁')ᶜ, |f (ΦL (π q)) - f (ΦL' q)| ∂μL' := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun q ↦ f (ΦL (π q)) - f (ΦL' q))
      _ ≤ ∫ q in (π ⁻¹' E ∪ E₁')ᶜ, dist (ΦL' q) (ΦL (π q)) ∂μL' :=
          integral_mono (hfπ_all.integrableOn.sub hfΦL'_int.integrableOn).abs hd
            fun q ↦ (hfL (ΦL (π q)) (ΦL' q)).trans_eq (dist_comm _ _)
  have hrew : ((∫ p in E, f (ΦL p) ∂μL) + ∫ q, f (ΦL (π q)) * J q ∂μ') -
      ((∫ q in π ⁻¹' E, f (ΦL' q) ∂μL') + ∫ q, f (ΦL' q) ∂μ') =
      ((∫ p in E, f (ΦL p) ∂μL) - (∫ q in π ⁻¹' E, f (ΦL' q) ∂μL')) +
        (∫ q in E₁', (f (ΦL (π q)) - f (ΦL' q)) ∂μ') +
        ((∫ q in (π ⁻¹' E ∪ E₁')ᶜ, (f (ΦL (π q)) - f (ΦL' q)) ∂μL') +
          ∫ q, f (ΦL (π q)) * (J q - 1) ∂μ') := by linarith [hdecomp, hsplit_diff]
  rw [hrew]
  refine (abs_add_three_le _ _ _).trans ((add_le_add (add_le_add (abs_sub _ _) le_rfl)
    (abs_add_le _ _)).trans ?_)
  linarith

end ExtAndPushforward

/-! ### Equivalence with Weak Convergence on Compact Metric Spaces -/

section WeakConvergenceCompact

/-- Convergence in `MeasureTheory.boundedLipDist` along any filter implies convergence of total
masses `(μs i).real Set.univ → μ.real Set.univ`. -/
theorem tendsto_measureReal_univ_of_tendsto_boundedLipDist
    {Z ι : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z] {l : Filter ι}
    {μs : ι → Measure Z} {μ : Measure Z} [∀ i, IsFiniteMeasure (μs i)] [IsFiniteMeasure μ]
    (h : Tendsto (fun i ↦ boundedLipDist (μs i) μ) l (𝓝 0)) :
    Tendsto (fun i ↦ (μs i).real Set.univ) l (𝓝 (μ.real Set.univ)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  exact squeeze_zero_norm (fun i ↦ by
    simpa [Real.norm_eq_abs] using abs_measureReal_univ_sub_le_boundedLipDist (μs i) μ) h

private lemma exists_finset_lipschitzUnitSet_uniform_approx
    {Z : Type*} [PseudoMetricSpace Z] [CompactSpace Z] {δ : ℝ} (hδ : 0 < δ) :
    ∃ G : Finset (Z → ℝ), (∀ g ∈ G, g ∈ Metric.lipschitzUnitSet Z) ∧
      ∀ f ∈ Metric.lipschitzUnitSet Z, ∃ g ∈ G, ∀ z, |f z - g z| ≤ δ := by
  classical
  by_cases hZ : Nonempty Z
  · have hδ4 : 0 < δ / 4 := by positivity
    obtain ⟨s, -, hs⟩ := isCompact_univ.elim_nhds_subcover (fun x : Z ↦ Metric.ball x (δ / 4))
      fun x _ ↦ Metric.ball_mem_nhds x hδ4
    obtain ⟨t, -, ht⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).elim_nhds_subcover
      (fun y : ℝ ↦ Metric.ball y (δ / 4)) fun y _ ↦ Metric.ball_mem_nhds y hδ4
    let P : (s → t) → Set (Z → ℝ) := fun p ↦
      { f ∈ Metric.lipschitzUnitSet Z | ∀ x : s, |f x.val - (p x).val| < δ / 4 }
    let S : Finset (s → t) := Finset.univ.filter fun p ↦ (P p).Nonempty
    let pick : (s → t) → (Z → ℝ) := fun p ↦ if hp : (P p).Nonempty then hp.choose else 0
    refine ⟨S.image pick, fun g hg ↦ ?_, fun f hf ↦ ?_⟩
    · rcases Finset.mem_image.mp hg with ⟨p, hpS, rfl⟩
      have hp : (P p).Nonempty := (Finset.mem_filter.mp hpS).2
      simpa [pick, hp] using hp.choose_spec.1
    · have hf_cell : ∀ x : s, ∃ y : t, |f x.val - y.val| < δ / 4 := fun x ↦ by
        rcases Set.mem_iUnion₂.mp (ht (abs_le.mp ((Metric.mem_lipschitzUnitSet_iff.mp hf).1 x.val)))
          with ⟨y, hy, hball⟩
        exact ⟨⟨y, hy⟩, Real.dist_eq (f x.val) y ▸ Metric.mem_ball.mp hball⟩
      choose p hp_dist using hf_cell
      have hp_ne : (P p).Nonempty := ⟨f, hf, hp_dist⟩
      refine ⟨pick p, Finset.mem_image_of_mem pick (Finset.mem_filter.mpr
        ⟨Finset.mem_univ p, hp_ne⟩), fun z ↦ ?_⟩
      have hgp : pick p ∈ P p := by simpa [pick, hp_ne] using hp_ne.choose_spec
      rcases Set.mem_iUnion₂.mp (hs (Set.mem_univ z)) with ⟨x, hx, hz_ball⟩
      have hzx : dist z x < δ / 4 := Metric.mem_ball.mp hz_ball
      have h1 : |f z - f x| ≤ δ / 4 :=
        ((Metric.mem_lipschitzUnitSet_iff.mp hf).2 z x).trans hzx.le
      have h2 : |f x - (p ⟨x, hx⟩).val| ≤ δ / 4 := (hp_dist ⟨x, hx⟩).le
      have h3 : |(p ⟨x, hx⟩).val - pick p x| ≤ δ / 4 := by
        rw [abs_sub_comm]; exact (hgp.2 ⟨x, hx⟩).le
      have h4 : |pick p x - pick p z| ≤ δ / 4 :=
        ((Metric.mem_lipschitzUnitSet_iff.mp hgp.1).2 x z).trans (by rw [dist_comm]; exact hzx.le)
      have hrew : f z - pick p z = (f z - f x) + (f x - (p ⟨x, hx⟩).val) +
          (((p ⟨x, hx⟩).val - pick p x) + (pick p x - pick p z)) := by ring
      rw [hrew]
      refine (abs_add_three_le _ _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans ?_)
      linarith
  · have : IsEmpty Z := not_nonempty_iff.mp hZ
    exact ⟨{0}, fun _ hg ↦ Finset.mem_singleton.mp hg ▸ Metric.zero_mem_lipschitzUnitSet,
      fun _ _ ↦ ⟨0, Finset.mem_singleton_self 0, fun z ↦ isEmptyElim z⟩⟩

variable {Z : Type*} [PseudoMetricSpace Z] [CompactSpace Z] [MeasurableSpace Z]

/-- On a compact pseudometric space, convergence in `MeasureTheory.boundedLipDist` of finite
measures implies weak convergence of integrals against every continuous function `f : Z → ℝ`. -/
theorem tendsto_integral_of_tendsto_boundedLipDist [OpensMeasurableSpace Z]
    {ι : Type*} {l : Filter ι} {μs : ι → Measure Z} {μ : Measure Z}
    [∀ i, IsFiniteMeasure (μs i)] [IsFiniteMeasure μ]
    (h : Tendsto (fun i ↦ boundedLipDist (μs i) μ) l (𝓝 0))
    {f : Z → ℝ} (hf : Continuous f) :
    Tendsto (fun i ↦ ∫ z, f z ∂(μs i)) l (𝓝 (∫ z, f z ∂μ)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let M : ℝ := μ.real Set.univ + 1
  have hM_pos : 0 < M + μ.real Set.univ := by linarith [measureReal_nonneg (μ := μ) (s := Set.univ)]
  have hmass : ∀ᶠ i in l, (μs i).real Set.univ ≤ M := by
    filter_upwards [(Metric.tendsto_nhds.mp
      (tendsto_measureReal_univ_of_tendsto_boundedLipDist h)) 1 zero_lt_one] with i hi
    linarith [(abs_le.mp (Real.dist_eq _ _ ▸ hi).le).2]
  let δ : ℝ := ε / (4 * (M + μ.real Set.univ))
  have hδ : 0 < δ := div_pos hε (by positivity)
  let fbcf : Z →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩
  have hf_uc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf
  have hequi : UniformEquicontinuous ((↑) : ({f} : Set (Z → ℝ)) → Z → ℝ) :=
    Metric.uniformEquicontinuous_iff.mpr fun η hη ↦
      let ⟨θ, hθ, hmod⟩ := Metric.uniformContinuous_iff.mp hf_uc η hη
      ⟨θ, hθ, fun _ _ hxy ⟨_, hg⟩ ↦ hg ▸ hmod hxy⟩
  obtain ⟨r, hr_pos, happrox⟩ :=
    Metric.exists_pos_smul_lipschitzUnitSet_uniform_approx_of_equicontinuous
      (M := ‖fbcf‖) (by rintro g rfl z; exact fbcf.norm_coe_le_norm z) hequi hδ
  obtain ⟨g, hg, hg_err⟩ := happrox f rfl
  filter_upwards [hmass, (Metric.tendsto_nhds.mp h) (ε / (2 * r)) (div_pos hε (by positivity))]
    with i hi_mass hi_bl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (boundedLipDist_nonneg _ _)] at hi_bl
  rw [Real.dist_eq]
  have happ := abs_integral_sub_le_of_approx (f := f) (fbcf.integrable (μs i))
    (fbcf.integrable μ) ((integrable_of_mem_lipschitzUnitSet hg).const_mul r)
    ((integrable_of_mem_lipschitzUnitSet hg).const_mul r) hδ.le hg_err
  have hmid : |∫ z, r * g z ∂(μs i) - ∫ z, r * g z ∂μ| ≤ r * boundedLipDist (μs i) μ := by
    rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul, abs_of_pos hr_pos]
    exact mul_le_mul_of_nonneg_left (abs_integral_sub_le_boundedLipDist hg) hr_pos.le
  have hδ_prod : δ * (M + μ.real Set.univ) = ε / 4 := by dsimp only [δ]; field_simp [hM_pos.ne']
  have hr_bl : r * boundedLipDist (μs i) μ < ε / 2 :=
    (mul_lt_mul_of_pos_left hi_bl hr_pos).trans_eq (by field_simp [hr_pos.ne'])
  have hδ_mass : δ * ((μs i).real Set.univ + μ.real Set.univ) ≤ δ * (M + μ.real Set.univ) :=
    mul_le_mul_of_nonneg_left (add_le_add hi_mass le_rfl) hδ.le
  linarith

/-- On a compact pseudometric space, weak convergence of integrals against every `f : C(Z, ℝ)`
along any filter implies convergence in `MeasureTheory.boundedLipDist`. -/
theorem tendsto_boundedLipDist_of_tendsto_integral [OpensMeasurableSpace Z]
    {ι : Type*} {l : Filter ι} {μs : ι → Measure Z} {μ : Measure Z}
    [∀ i, IsFiniteMeasure (μs i)] [IsFiniteMeasure μ]
    (h : ∀ f : C(Z, ℝ), Tendsto (fun i ↦ ∫ z, f z ∂(μs i)) l (𝓝 (∫ z, f z ∂μ))) :
    Tendsto (fun i ↦ boundedLipDist (μs i) μ) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let M : ℝ := μ.real Set.univ + 1
  have hM_pos : 0 < M + μ.real Set.univ := by linarith [measureReal_nonneg (μ := μ) (s := Set.univ)]
  have hmass : ∀ᶠ i in l, (μs i).real Set.univ ≤ M := by
    have h1 := h (ContinuousMap.const Z (1 : ℝ))
    simp only [ContinuousMap.const_apply, integral_const, smul_eq_mul, mul_one] at h1
    filter_upwards [(Metric.tendsto_nhds.mp h1) 1 zero_lt_one] with i hi
    linarith [(abs_le.mp (Real.dist_eq _ _ ▸ hi).le).2]
  let δ : ℝ := ε / (3 * (M + μ.real Set.univ))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨G, hG_unit, hG_approx⟩ := exists_finset_lipschitzUnitSet_uniform_approx (Z := Z) hδ
  have hG_ev : ∀ᶠ i in l, ∀ g ∈ G, |∫ z, g z ∂(μs i) - ∫ z, g z ∂μ| ≤ ε / 3 := by
    rw [Finset.eventually_all]; intro g hgG
    filter_upwards [(Metric.tendsto_nhds.mp
      (h ⟨g, Metric.continuous_of_mem_lipschitzSet (hG_unit g hgG).2⟩))
      (ε / 3) (by positivity)] with i hi
    exact (Real.dist_eq _ _ ▸ hi).le
  filter_upwards [hmass, hG_ev] with i hi_mass hi_G
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (boundedLipDist_nonneg _ _)]
  have hδ_prod : δ * (M + μ.real Set.univ) = ε / 3 := by dsimp only [δ]; field_simp [hM_pos.ne']
  have hδ_mass : δ * ((μs i).real Set.univ + μ.real Set.univ) ≤ δ * (M + μ.real Set.univ) :=
    mul_le_mul_of_nonneg_left (add_le_add hi_mass le_rfl) hδ.le
  refine lt_of_le_of_lt (boundedLipDist_le_of_forall fun f hf ↦ ?_) (by linarith : 2 * ε / 3 < ε)
  obtain ⟨g, hgG, hfg⟩ := hG_approx f hf
  have happ := abs_integral_sub_le_of_approx (μ := μs i) (ν := μ)
    (integrable_of_mem_lipschitzUnitSet hf) (integrable_of_mem_lipschitzUnitSet hf)
    (integrable_of_mem_lipschitzUnitSet (hG_unit g hgG))
    (integrable_of_mem_lipschitzUnitSet (hG_unit g hgG)) hδ.le hfg
  linarith [hi_G g hgG]

/-- **Equivalence between bounded-Lipschitz convergence and weak convergence on compact spaces.**
For any family `μs` and target `μ` of finite measures on a compact pseudometric space `Z` with
measurable open sets, `boundedLipDist (μs i) μ → 0` along `l` if and only if
`∫ z, f z ∂(μs i) → ∫ z, f z ∂μ` for every continuous function `f : C(Z, ℝ)`. -/
theorem tendsto_boundedLipDist_iff_tendsto_integral [OpensMeasurableSpace Z]
    {ι : Type*} {l : Filter ι} {μs : ι → Measure Z} {μ : Measure Z}
    [∀ i, IsFiniteMeasure (μs i)] [IsFiniteMeasure μ] :
    Tendsto (fun i ↦ boundedLipDist (μs i) μ) l (𝓝 0) ↔
      ∀ f : C(Z, ℝ), Tendsto (fun i ↦ ∫ z, f z ∂(μs i)) l (𝓝 (∫ z, f z ∂μ)) :=
  ⟨fun h f ↦ tendsto_integral_of_tendsto_boundedLipDist h f.continuous,
    tendsto_boundedLipDist_of_tendsto_integral⟩

end WeakConvergenceCompact

/-! ### Uniform $L^\infty$ and Mass $L^1 \leftrightarrow L^p$ Interpolation -/

section LpInterpolation

variable {X ι : Type*} [MeasurableSpace X] {l : Filter ι}

/-- Under uniform total-mass bounds `(μs i).real Set.univ ≤ V` and uniform $L^\infty$ bounds
`|g i x| ≤ M` on a.e. strongly measurable functions, $L^1$ convergence `∫ |g i| d(μs i) → 0`
implies $L^p$ convergence `∫ |g i| ^ p d(μs i) → 0` for every `0 < p`. -/
theorem tendsto_integral_rpow_of_tendsto_integral_of_aestronglyMeasurable_of_bounded
    {μs : ι → Measure X} [∀ i, IsFiniteMeasure (μs i)]
    (hV : ∃ V, ∀ i, (μs i).real Set.univ ≤ V)
    {g : ι → X → ℝ} (hg : ∀ i, AEStronglyMeasurable (g i) (μs i))
    (hM : ∃ M, ∀ i x, |g i x| ≤ M) {p : ℝ} (hp : 0 < p)
    (hl1 : Tendsto (fun i ↦ ∫ x, |g i x| ∂(μs i)) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x, |g i x| ^ p ∂(μs i)) l (𝓝 0) := by
  obtain ⟨V, hV⟩ := hV; obtain ⟨M, hM⟩ := hM
  let V' : ℝ := max V 1; let M' : ℝ := max M 1
  have hV'_pos : 0 < V' := zero_lt_one.trans_le (le_max_right V 1)
  have hM'_pos : 0 < M' := zero_lt_one.trans_le (le_max_right M 1)
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := (ε / (2 * V')) ^ p⁻¹
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hε (by positivity)) p⁻¹
  have hδp : δ ^ p * V' = ε / 2 := by
    dsimp only [δ]
    rw [← Real.rpow_mul (div_pos hε (by positivity)).le, inv_mul_cancel₀ hp.ne', Real.rpow_one]
    field_simp [hV'_pos.ne']
  let K : ℝ := M' ^ p / δ
  have hK_pos : 0 < K := div_pos (Real.rpow_pos_of_pos hM'_pos p) hδ_pos
  filter_upwards [(Metric.tendsto_nhds.mp hl1) (ε / (2 * K))
    (div_pos hε (by positivity))] with i hi
  have hg_int : Integrable (fun x ↦ |g i x|) (μs i) :=
    .of_bound (hg i).norm M' (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_abs]; exact (hM i x).trans (le_max_left M 1))
  have hgp_int : Integrable (fun x ↦ |g i x| ^ p) (μs i) :=
    .of_bound (((Real.continuous_rpow_const hp.le).comp continuous_abs).comp_aestronglyMeasurable
      (hg i)) (M' ^ p) (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
        exact Real.rpow_le_rpow (abs_nonneg _) ((hM i x).trans (le_max_left M 1)) hp.le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x ↦ abs_nonneg _)] at hi
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) p)]
  have hpwise : ∀ x, |g i x| ^ p ≤ δ ^ p + K * |g i x| := fun x ↦ by
    rcases le_or_gt |g i x| δ with hx | hx
    · linarith [Real.rpow_le_rpow (abs_nonneg _) hx hp.le,
        mul_nonneg hK_pos.le (abs_nonneg (g i x))]
    · have h1 := Real.rpow_le_rpow (abs_nonneg _) ((hM i x).trans (le_max_left M 1)) hp.le
      have h2 : M' ^ p ≤ K * |g i x| :=
        (div_mul_cancel₀ (M' ^ p) hδ_pos.ne').symm.le.trans
          (mul_le_mul_of_nonneg_left hx.le hK_pos.le)
      linarith [Real.rpow_pos_of_pos hδ_pos p]
  have hint_le : ∫ x, |g i x| ^ p ∂(μs i) ≤
      δ ^ p * (μs i).real Set.univ + K * ∫ x, |g i x| ∂(μs i) := by
    calc ∫ x, |g i x| ^ p ∂(μs i)
        ≤ ∫ x, (δ ^ p + K * |g i x|) ∂(μs i) :=
          integral_mono hgp_int ((integrable_const _).add (hg_int.const_mul K)) hpwise
      _ = δ ^ p * (μs i).real Set.univ + K * ∫ x, |g i x| ∂(μs i) := by
          rw [integral_add (integrable_const _) (hg_int.const_mul K), integral_const,
            integral_const_mul, smul_eq_mul, mul_comm ((μs i).real Set.univ)]
  have hterm1 : δ ^ p * (μs i).real Set.univ ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left ((hV i).trans (le_max_left V 1))
      (Real.rpow_pos_of_pos hδ_pos p).le).trans_eq hδp
  have hterm2 : K * ∫ x, |g i x| ∂(μs i) < ε / 2 :=
    (mul_lt_mul_of_pos_left hi hK_pos).trans_eq (by field_simp [hK_pos.ne'])
  linarith

/-- **Uniform $L^\infty$ and mass $L^1 \leftrightarrow L^p$ interpolation** for a.e. strongly
measurable families along any filter `l`. -/
theorem tendsto_integral_rpow_iff_tendsto_integral_of_aestronglyMeasurable_of_bounded
    {μs : ι → Measure X} [∀ i, IsFiniteMeasure (μs i)]
    (hV : ∃ V, ∀ i, (μs i).real Set.univ ≤ V)
    {g : ι → X → ℝ} (hg : ∀ i, AEStronglyMeasurable (g i) (μs i))
    (hM : ∃ M, ∀ i x, |g i x| ≤ M) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun i ↦ ∫ x, |g i x| ∂(μs i)) l (𝓝 0) ↔
      Tendsto (fun i ↦ ∫ x, |g i x| ^ p ∂(μs i)) l (𝓝 0) := by
  refine ⟨tendsto_integral_rpow_of_tendsto_integral_of_aestronglyMeasurable_of_bounded hV hg hM hp,
    fun hlp ↦ ?_⟩
  obtain ⟨M, hM'⟩ := hM
  let g' : ι → X → ℝ := fun i x ↦ |g i x| ^ p
  have hg'_meas : ∀ i, AEStronglyMeasurable (g' i) (μs i) := fun i ↦
    ((Real.continuous_rpow_const hp.le).comp continuous_abs).comp_aestronglyMeasurable (hg i)
  have hg'_bdd : ∃ M₁, ∀ i x, |g' i x| ≤ M₁ := ⟨(max M 0) ^ p, fun i x ↦ by
    dsimp only [g']
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    exact Real.rpow_le_rpow (abs_nonneg _) ((hM' i x).trans (le_max_left M 0)) hp.le⟩
  have hlp' : Tendsto (fun i ↦ ∫ x, |g' i x| ∂(μs i)) l (𝓝 0) :=
    hlp.congr fun i ↦ integral_congr_ae (ae_of_all _ fun _ ↦
      (abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)).symm)
  refine (tendsto_integral_rpow_of_tendsto_integral_of_aestronglyMeasurable_of_bounded
    hV hg'_meas hg'_bdd (inv_pos.mpr hp) hlp').congr fun i ↦
    integral_congr_ae (ae_of_all _ fun _ ↦ ?_)
  dsimp only [g']
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
    ← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hp.ne', Real.rpow_one]

/-- Forward $L^1 \to L^p$ interpolation under uniform mass and $L^\infty$ bounds for measurable
functions. -/
theorem tendsto_integral_rpow_of_tendsto_integral_of_bounded
    {μs : ι → Measure X} [∀ i, IsFiniteMeasure (μs i)]
    (hV : ∃ V, ∀ i, (μs i).real Set.univ ≤ V)
    {g : ι → X → ℝ} (hg : ∀ i, Measurable (g i))
    (hM : ∃ M, ∀ i x, |g i x| ≤ M) {p : ℝ} (hp : 0 < p)
    (hl1 : Tendsto (fun i ↦ ∫ x, |g i x| ∂(μs i)) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ x, |g i x| ^ p ∂(μs i)) l (𝓝 0) :=
  tendsto_integral_rpow_of_tendsto_integral_of_aestronglyMeasurable_of_bounded hV
    (fun i ↦ (hg i).aestronglyMeasurable) hM hp hl1

/-- **Uniform $L^\infty$ and mass $L^1 \leftrightarrow L^p$ interpolation theorem.** Given finite
measures `μs` with uniformly bounded total mass `∃ V, ∀ i, (μs i).real Set.univ ≤ V`, measurable
functions `g : ι → X → ℝ` with `∃ M, ∀ i x, |g i x| ≤ M`, and any fixed exponent `0 < p`, one has
`∫ x, |g i x| ∂(μs i) → 0 ↔ ∫ x, |g i x| ^ p ∂(μs i) → 0`. -/
theorem tendsto_integral_rpow_iff_tendsto_integral_of_bounded
    {μs : ι → Measure X} [∀ i, IsFiniteMeasure (μs i)]
    (hV : ∃ V, ∀ i, (μs i).real Set.univ ≤ V)
    {g : ι → X → ℝ} (hg : ∀ i, Measurable (g i))
    (hM : ∃ M, ∀ i x, |g i x| ≤ M) {p : ℝ} (hp : 0 < p) :
    Tendsto (fun i ↦ ∫ x, |g i x| ∂(μs i)) l (𝓝 0) ↔
      Tendsto (fun i ↦ ∫ x, |g i x| ^ p ∂(μs i)) l (𝓝 0) :=
  tendsto_integral_rpow_iff_tendsto_integral_of_aestronglyMeasurable_of_bounded hV
    (fun i ↦ (hg i).aestronglyMeasurable) hM hp

end LpInterpolation

/-! ### Exact Dirac Evaluation and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- **Exact bounded-Lipschitz distance between Dirac point masses.** On any pseudometric space `Z`
with measurable open sets, $d_{\mathrm{BL}}(\delta_x, \delta_y) = \min(2, d(x, y))$. -/
@[simp, grind =]
theorem boundedLipDist_dirac_dirac {Z : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] (x y : Z) :
    boundedLipDist (Measure.dirac x) (Measure.dirac y) = min 2 (dist x y) := by
  refine le_antisymm (boundedLipDist_le_of_forall fun f hf ↦ ?_) ?_
  · have hf_sm : StronglyMeasurable f :=
      (Metric.continuous_of_mem_lipschitzSet hf.2).measurable.stronglyMeasurable
    rw [integral_dirac' f x hf_sm, integral_dirac' f y hf_sm]
    exact le_min ((abs_sub _ _).trans (by
      linarith [(Metric.mem_lipschitzUnitSet_iff.mp hf).1 x,
        (Metric.mem_lipschitzUnitSet_iff.mp hf).1 y]))
      ((Metric.mem_lipschitzUnitSet_iff.mp hf).2 x y)
  · let f : Z → ℝ := fun z ↦ min 2 (dist z y) - 1
    have hf : f ∈ Metric.lipschitzUnitSet Z := by
      rw [Metric.mem_lipschitzUnitSet_iff]
      refine ⟨fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
      · have h0 : 0 ≤ min 2 (dist z y) := le_min (by norm_num) dist_nonneg
        exact abs_le.mpr ⟨by linarith, by linarith [min_le_left 2 (dist z y)]⟩
      · dsimp only [f]; rw [sub_sub_sub_cancel_right]
        exact ((abs_min_sub_min_le_max 2 (dist z₁ y) 2 (dist z₂ y)).trans
          (max_le (by simp) le_rfl)).trans (abs_dist_sub_le z₁ z₂ y)
    have hf_sm : StronglyMeasurable f :=
      (Metric.continuous_of_mem_lipschitzSet hf.2).measurable.stronglyMeasurable
    have hpair := abs_integral_sub_le_boundedLipDist
      (μ := Measure.dirac x) (ν := Measure.dirac y) hf
    rw [integral_dirac' f x hf_sm, integral_dirac' f y hf_sm] at hpair
    rwa [show |f x - f y| = min 2 (dist x y) by
      dsimp only [f]
      rw [dist_self, min_eq_right (by norm_num : (0 : ℝ) ≤ 2), sub_sub_sub_cancel_right, sub_zero,
        abs_of_nonneg (le_min (by norm_num) dist_nonneg)]] at hpair

/-- Active non-saturated witness on `ℝ`: $d_{\mathrm{BL}}(\delta_0, \delta_1) = 1$. -/
theorem boundedLipDist_dirac_zero_dirac_one :
    boundedLipDist (Measure.dirac (0 : ℝ)) (Measure.dirac 1) = 1 := by simp [Real.dist_eq]

/-- Active amplitude-saturated witness on `ℝ`: $d_{\mathrm{BL}}(\delta_0, \delta_3) = 2 < d(0, 3)$.
-/
theorem boundedLipDist_dirac_zero_dirac_three :
    boundedLipDist (Measure.dirac (0 : ℝ)) (Measure.dirac 3) = 2 := by
  norm_num [boundedLipDist_dirac_dirac, Real.dist_eq]

/-- **Sharpness of the uniform $L^\infty$ hypothesis in $L^1 \leftrightarrow L^p$ interpolation.**
On `ℝ` with the fixed probability measure `volume.restrict (Set.Ioc 0 1)`, there exist measurable
functions `g : ℕ → ℝ → ℝ` such that `∫ |g i| → 0` while `∫ |g i| ^ 2 = 1` for every `i`. -/
theorem exists_bounded_measures_tendsto_l1_not_tendsto_rpow :
    ∃ (μs : ℕ → Measure ℝ) (_ : ∀ i, IsFiniteMeasure (μs i)) (g : ℕ → ℝ → ℝ),
      (∃ V, ∀ i, (μs i).real Set.univ ≤ V) ∧ (∀ i, Measurable (g i)) ∧
      Tendsto (fun i ↦ ∫ x, |g i x| ∂(μs i)) atTop (𝓝 0) ∧
      ¬ Tendsto (fun i ↦ ∫ x, |g i x| ^ (2 : ℝ) ∂(μs i)) atTop (𝓝 0) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)
  have hμ_fin : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let a : ℕ → ℝ := fun i ↦ (((i : ℝ) + 1)⁻¹) ^ 2
  let g : ℕ → ℝ → ℝ := fun i ↦ (Set.Ioc 0 (a i)).indicator fun _ ↦ (i : ℝ) + 1
  have hind : ∀ (i : ℕ) (c : ℝ),
      ∫ x, (Set.Ioc 0 (a i)).indicator (fun _ ↦ c) x ∂μ = a i * c := fun i c ↦ by
    have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    have hai_le : a i ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hi_pos.le)
      (inv_le_one_of_one_le₀ (by linarith))
    rw [integral_indicator measurableSet_Ioc, integral_const, Measure.restrict_restrict
      measurableSet_Ioc, Set.Ioc_inter_Ioc, max_self, min_eq_left hai_le, Measure.real_def,
      Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  refine ⟨fun _ ↦ μ, fun _ ↦ hμ_fin, g, ⟨μ.real Set.univ, fun _ ↦ le_rfl⟩,
    fun _ ↦ measurable_const.indicator measurableSet_Ioc, ?_, ?_⟩
  · have hl1_eq : ∀ i : ℕ, ∫ x, |g i x| ∂μ = ((i : ℝ) + 1)⁻¹ := fun i ↦ by
      have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have habs : (fun x ↦ |g i x|) = (Set.Ioc 0 (a i)).indicator fun _ ↦ (i : ℝ) + 1 := by
        ext x; by_cases hx : x ∈ Set.Ioc 0 (a i) <;> simp [g, hx, abs_of_pos hi_pos]
      rw [habs, hind]; dsimp only [a]; field_simp [hi_pos.ne']
    simp_rw [hl1_eq]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  · have hl2_eq : ∀ i : ℕ, ∫ x, |g i x| ^ (2 : ℝ) ∂μ = 1 := fun i ↦ by
      have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hrpow : (fun x ↦ |g i x| ^ (2 : ℝ)) =
          (Set.Ioc 0 (a i)).indicator fun _ ↦ ((i : ℝ) + 1) ^ 2 := by
        ext x; by_cases hx : x ∈ Set.Ioc 0 (a i) <;> simp [g, hx, abs_of_pos hi_pos]
      rw [hrpow, hind]; dsimp only [a]; field_simp [hi_pos.ne']
    simp_rw [hl2_eq]
    exact fun hlim ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- **Sharpness of the uniform total-mass hypothesis in $L^1 \leftrightarrow L^p$ interpolation.**
On `ℝ`, there exist finite measures `μs i = (i + 1) • δ_0` and uniformly unit-bounded measurable
functions `g : ℕ → ℝ → ℝ` (`|g i x| ≤ 1`) such that `∫ |g i| d(μs i) → 0` while
`∫ |g i| ^ (1 / 2) d(μs i) = 1` for every `i`. -/
theorem exists_bounded_functions_tendsto_l1_not_tendsto_rpow :
    ∃ (μs : ℕ → Measure ℝ) (_ : ∀ i, IsFiniteMeasure (μs i)) (g : ℕ → ℝ → ℝ),
      (∀ i, Measurable (g i)) ∧ (∃ M, ∀ i x, |g i x| ≤ M) ∧
      Tendsto (fun i ↦ ∫ x, |g i x| ∂(μs i)) atTop (𝓝 0) ∧
      ¬ Tendsto (fun i ↦ ∫ x, |g i x| ^ ((1 : ℝ) / 2) ∂(μs i)) atTop (𝓝 0) := by
  let μs : ℕ → Measure ℝ := fun i ↦ ((i : ℝ≥0) + 1) • Measure.dirac 0
  let g : ℕ → ℝ → ℝ := fun i _ ↦ (((i : ℝ) + 1)⁻¹) ^ 2
  have hint_const : ∀ (i : ℕ) (c : ℝ), ∫ _, c ∂(μs i) = ((i : ℝ) + 1) * c := fun i c ↦ by
    dsimp only [μs]
    rw [integral_smul_nnreal_measure, integral_dirac' _ 0 stronglyMeasurable_const,
      NNReal.smul_def, smul_eq_mul, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
  refine ⟨μs, fun _ ↦ inferInstance, g, fun _ ↦ measurable_const, ⟨1, fun i _ ↦ ?_⟩, ?_, ?_⟩
  · have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
    dsimp only [g]; rw [abs_of_pos (by positivity)]
    exact pow_le_one₀ (inv_nonneg.mpr hi_pos.le) (inv_le_one_of_one_le₀ (by linarith))
  · have hl1_eq : ∀ i : ℕ, ∫ x, |g i x| ∂(μs i) = ((i : ℝ) + 1)⁻¹ := fun i ↦ by
      have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      dsimp only [g]; rw [hint_const, abs_of_pos (sq_pos_of_pos (inv_pos.mpr hi_pos))]
      field_simp [hi_pos.ne']
    simp_rw [hl1_eq]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  · have hlp_eq : ∀ i : ℕ, ∫ x, |g i x| ^ ((1 : ℝ) / 2) ∂(μs i) = 1 := fun i ↦ by
      have hi_pos : (0 : ℝ) < (i : ℝ) + 1 := by positivity
      have hrpow : |(((i : ℝ) + 1)⁻¹) ^ 2| ^ ((1 : ℝ) / 2) = ((i : ℝ) + 1)⁻¹ := by
        rw [abs_of_pos (by positivity), ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (inv_nonneg.mpr hi_pos.le)]
        norm_num
      dsimp only [g]; rw [hint_const, hrpow]; exact mul_inv_cancel₀ hi_pos.ne'
    simp_rw [hlp_eq]
    exact fun hlim ↦ one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

end Witnesses

end MeasureTheory
